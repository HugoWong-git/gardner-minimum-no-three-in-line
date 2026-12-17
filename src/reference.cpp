// Alternate implementation for the unrestricted bound on a 13 x 13 board.
// Uses primitive steps, a distance-to-center tie key, deletion masks rather
// than singly-covered sets, and the weaker closed-form upper bound.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

constexpr int n = 13, N = n*n;
using Set = std::bitset<N>;
Set span[N][N];  // Excludes endpoints
int radius2[N];

int transform(int v, int turns, bool flip) {
    int x = v%n, y = v/n;
    if (flip) std::swap(x,y);
    while (turns-- > 0) {
        int old = x;
        x = n-1-y;
        y = old;
    }
    return x+n*y;
}

bool representative(int a, int b) {
    for (int i = 0; i < 4; ++i) for (bool flip : {false,true}) {
        int u = transform(a,i,flip), v = transform(b,i,flip);
        if (u > v) std::swap(u,v);
        if (u < a || (u == a && v < b)) return false;
    }
    return true;
}

struct Alternate {
    int budget = 0;
    int points[12]{};
    // without[d][i] is the set of sites on old lines when point i is removed.
    Set without[12][12];
    std::uint64_t calls[12]{};

    bool search(int d, Set blocked, Set dots) {
        ++calls[d];
        const int old_size = int(blocked.count());
        if (old_size+d == N) return true;
        if (d == budget) return false;
        for (int x = N-1; x >= 0; --x) {
            if (dots[x] || blocked[x]) continue;
            Set extra;
            for (int i = 0; i < d; ++i) extra |= span[x][points[i]];
            const Set next = blocked | extra;
            const int h = int(next.count());
            const int gain = h-old_size;
            const int m = d+1;
            const int need = N-budget-h;
            // Even replacing e by h must leave a chance of success.
            if (m*(m-1)*(N-budget) > h*budget*(budget-1)) continue;
            int sum = gain;
            bool keep = true;
            for (int i = 0; i < d; ++i) {
                // The new lines are disjoint once their common endpoint x is omitted.
                without[m][i] = without[d][i] | (extra & ~span[x][points[i]]);
                int removed = h-int(without[m][i].count());
                if (removed < gain || (removed == gain && radius2[points[i]] < radius2[x])) {
                    keep = false;
                    break;
                }
                sum += removed;
            }
            if (!keep) continue;
            if (sum%2) std::abort();
            if (m*(m-1)*need > (budget*(budget-1)-m*(m-1))*(sum/2)) continue;
            without[m][d] = blocked;
            points[d] = x;
            Set added = dots;
            added.set(x);
            if (search(m,next,added)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int k = std::stoi(argv[1]);
    if (k < 2 || k > 11) return 2;
    std::vector<std::pair<int,int>> starts;
    for (int a = 0; a < N; ++a) {
        int x = a%n-6, y = a/n-6;
        radius2[a] = x*x+y*y;
        for (int b = a+1; b < N; ++b) {
            int u = b%n-a%n, v = b/n-a/n;
            const int step = std::gcd(u,v);
            for (int t = 1-n; t < n; ++t) {
                int xx = a%n+t*(u/step), yy = a/n+t*(v/step);
                if (xx<0 || xx>=n || yy<0 || yy>=n) continue;
                if (t != 0 && t != step) span[a][b].set(xx+n*yy);
            }
            span[b][a] = span[a][b];
            if (int(span[a][b].count())*k*(k-1) >= 2*(N-k) && representative(a,b))
                starts.emplace_back(a,b);
        }
    }
    std::uint64_t visited = 0;
    int hits = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) reduction(+:hits,visited)
#endif
    for (int i = 0; i < int(starts.size()); ++i) {
        Alternate check;
        check.budget = k;
        auto [a,b] = starts[i];
        check.points[0] = a;
        check.points[1] = b;
        Set dots;
        dots.set(a).set(b);
        if (check.search(2,span[a][b],dots)) ++hits;
        for (auto v : check.calls) visited += v;
    }
    std::cout << "grid 13 budget " << k << "\nvisited " << visited << "\nroots with a witness " << hits << "\n";
    return hits ? 1 : 0;
}
