// Exhaustive search among sets fixed under a specified reflection or half turn.
// Sites on the axis are singletons. Off-axis sites occur in pairs.
#include <array>
#include <bitset>
#include <iostream>
#include <string>
#include <vector>

constexpr int maxN = 14*14;
int n = 13;
using Mask = std::bitset<maxN>;
Mask board;
Mask through[maxN][maxN];  // Includes both endpoints.
std::vector<int> fixed_sites;
std::vector<std::array<int,2>> pairs;
int chosen[12], used;
Mask covered[13];
long long legal, complete;
std::vector<Mask> witnesses;

bool push(int v) {
    if (covered[used][v]) return false;
    Mask next = covered[used];
    for (int i = 0; i < used; ++i) next |= through[v][chosen[i]];
    chosen[used++] = v;
    covered[used] = next;
    return true;
}

void choose_pairs(int first, int target) {
    if (used == target) {
        ++legal;
        if (covered[used] == board) {
            ++complete;
            if (used == 12) {
                Mask m;
                for (int i = 0; i < used; ++i) m.set(chosen[i]);
                witnesses.push_back(m);
            }
        }
        return;
    }
    int need = (target-used)/2;
    for (int i = first; i <= int(pairs.size())-need; ++i) {
        int previous = used;
        if (push(pairs[i][0]) && push(pairs[i][1]))
            choose_pairs(i+1, target);
        used = previous;
    }
}

void choose_fixed(int first, int remaining, int target) {
    if (remaining == 0) {
        choose_pairs(0, target);
        return;
    }
    for (int i = first; i < int(fixed_sites.size()); ++i) {
        if (push(fixed_sites[i])) {
            choose_fixed(i+1, remaining-1, target);
            --used;
        }
    }
}

int main(int argc, char** argv) {
    // The optional side selects a full census through twelve dots.
    if (argc > 2) return 2;
    if (argc == 2) n = std::stoi(argv[1]);
    if (n != 13 && n != 14) return 2;
    const int N = n*n, maximum = argc == 2 ? 12 : 11;
    for (int p = 0; p < N; ++p) board.set(p);
    for (int a = 0; a < N; ++a)
        for (int b = 0; b < N; ++b) if (a != b) {
            int dx = b%n-a%n, dy = b/n-a/n;
            for (int p = 0; p < N; ++p)
                if (dx*(p/n-a/n) == dy*(p%n-a%n)) through[a][b].set(p);
        }

    const char* labels[] = {"axis", "diagonal", "half_turn"};
    std::cout << "symmetry,size,legal,complete\n";
    for (int t = 0; t < 3; ++t) {
        fixed_sites.clear();
        pairs.clear();
        witnesses.clear();
        for (int v = 0; v < N; ++v) {
            int x = v%n, y = v/n;
            int w = t == 0 ? y*n+(n-1-x) : t == 1 ? x*n+y : N-1-v;
            if (w == v) fixed_sites.push_back(v);
            if (w > v) pairs.push_back({v,w});
        }
        for (int size = 2; size <= maximum; ++size) {
            legal = complete = 0;
            for (int singles = size%2; singles <= 2; singles += 2)
                choose_fixed(0, singles, size);
            std::cout << labels[t] << "," << size << "," << legal << "," << complete << "\n";
        }
        for (const auto& m : witnesses) {
            std::cout << "set," << labels[t];
            for (int v = 0; v < N; ++v) if (m.test(v)) std::cout << ',' << v;
            std::cout << '\n';
        }
    }
}
