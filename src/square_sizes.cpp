// Find all fully symmetric complete placements of 4 to 28 dots on *any*
// square grid. See docs/Square-sizes.md for the finite bound and proof.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

namespace {
using Point = std::pair<int, int>;
using Mask = std::uint64_t;         // first 64 site orbits, starting at the center
using Choices = std::bitset<160>;   // indices of four-dot orbits (at most 158)

struct Orbit {
    int side;  // smallest centered board containing this orbit
    std::vector<Point> points;
};

class Grid {
    int n;
    std::vector<Orbit> orbits;
    std::vector<int> label;          // map each site to its orbit index
    std::vector<int> eight, four;    // potential orbits of selected dots
    std::vector<Mask> need;          // central orbits present on each board
    std::vector<std::vector<Mask>> lines;
    std::vector<std::vector<unsigned char>> conflict;
    Choices all_four, diagonal;
    std::vector<Choices> compatible;
    std::vector<std::array<Choices, 64>> supplies;
    std::array<int, 4> pick{};
    std::vector<unsigned char> marked, covered;

    void build_orbits() {
        // All boards of one parity share a center. Traverse the shells
        // inside-out so that each smaller board is a prefix of this list.
        for (int side = (n%2 ? 1 : 2); side <= n; side += 2) {
            int y = (n-side)/2;
            for (int x = y; x <= (n-1)/2; ++x) {
                std::set<Point> part;
                for (int a : {x, n-1-x}) for (int b : {y, n-1-y}) {
                    part.emplace(a, b);
                    part.emplace(b, a);
                }
                int id = int(orbits.size());
                for (auto [a, b] : part) {
                    assert(label[a+n*b] == -1);
                    label[a+n*b] = id;
                }
                orbits.push_back({side, {part.begin(), part.end()}});
                if (part.size() == 8) eight.push_back(id);
                if (part.size() == 4) {
                    all_four.set(four.size());
                    if (x == y) diagonal.set(four.size());
                    four.push_back(id);
                }
            }
            need[side] = orbits.size() >= 64 ? ~Mask(0) : (Mask(1) << orbits.size())-1;
        }
        assert(std::find(label.begin(), label.end(), -1) == label.end());
    }

    template<class F>
    void trace(Point a, Point b, F visit) const {
        int dx = b.first-a.first, dy = b.second-a.second;
        int d = std::gcd(dx, dy);
        dx /= d;
        dy /= d;
        auto inside = [&](int x, int y) { return x >= 0 && x < n && y >= 0 && y < n; };
        auto [x, y] = a;
        while (inside(x-dx, y-dy)) { x -= dx; y -= dy; }
        for (; inside(x, y); x += dx, y += dy) visit(x, y);
    }

    void prepare() {
        int q = int(orbits.size());
        lines.assign(q, std::vector<Mask>(q));
        conflict.assign(q, std::vector<unsigned char>(q));
        for (int i = 0; i < q; ++i) for (int j = 0; j <= i; ++j) {
            // A symmetry takes any first endpoint in i to this fixed a,
            // leaving the orbit of the second endpoint unchanged.
            Point a = orbits[i].points[0];
            Mask seen = 0;
            for (Point b : orbits[j].points) if (a != b) {
                trace(a, b, [&](int x, int y) {
                    int t = label[x+n*y];
                    if (t < 64) seen |= Mask(1) << t;
                    if ((t == i || t == j) && Point(x,y) != a && Point(x,y) != b)
                        conflict[i][j] = conflict[j][i] = 1;
                });
            }
            lines[i][j] = lines[j][i] = seen;
        }
        compatible.resize(q);
        supplies.resize(q);
        for (int i = 0; i < q; ++i) for (int z = 0; z < int(four.size()); ++z) {
            int j = four[z];
            if (conflict[i][j]) continue;
            compatible[i].set(z);
            // The possible last orbit j can cover these sites either alone
            // or with a dot of the already selected orbit i.
            for (Mask w = lines[j][j] | lines[i][j]; w; w &= w-1)
                supplies[i][__builtin_ctzll(w)].set(z);
        }
    }

    // The final test uses the whole board and every actual pair of dots.
    // It does not rely on the central-orbit test being sufficient.
    void check(int count, int first) {
        std::fill(marked.begin(), marked.end(), 0);
        std::fill(covered.begin(), covered.end(), 0);
        std::vector<Point> dots, coordinates;
        for (int i = 0; i < count; ++i) {
            const auto& part = orbits[pick[i]].points;
            for (Point p : part) {
                dots.push_back(p);
                marked[p.first+n*p.second] = 1;
            }
            auto [x, y] = part[0];
            coordinates.emplace_back(n-1-2*x, n-1-2*y);
        }
        assert(dots.size() <= 28);
        for (int i = 0; i < int(dots.size()); ++i) for (int j = 0; j < i; ++j) {
            int on_line = 0;
            trace(dots[i], dots[j], [&](int x, int y) {
                on_line += marked[x+n*y];
                covered[x+n*y] = 1;
            });
            if (on_line > 2) return;
        }
        int last = n;
        for (int i = 0; i < n*n; ++i)
            if (!covered[i]) last = std::min(last, orbits[label[i]].side-2);
        if (last < first) return;

        std::sort(coordinates.begin(), coordinates.end());
        std::cout << dots.size() << ',' << first << ',' << last << ',';
        for (int i = 0; i < count; ++i) {
            auto [a, b] = coordinates[i];
            if (i) std::cout << ' ';
            std::cout << a << ':' << b;
        }
        std::cout << '\n';
    }

    template<int d>
    void add_four(int first, Mask seen, Choices options) {
        for (int r = 0; r < d; ++r) options &= compatible[pick[r]];
        // Only use sites that the board must already contain. A larger
        // last orbit can increase the side length, never decrease it.
        for (Mask w = need[first] & ~seen; w && options.any(); w &= w-1) {
            int t = __builtin_ctzll(w);
            Choices able;
            for (int r = 0; r < d; ++r) able |= supplies[pick[r]][t];
            options &= able;
        }
        if (options.none()) return;
        for (int z = 0; z < int(four.size()); ++z) if (options[z]) {
            int u = pick[d] = four[z];
            int size = std::max(first, orbits[u].side);
            Mask hit = seen | lines[u][u];
            for (int r = 0; r < d; ++r) hit |= lines[pick[r]][u];
            if ((need[size] & ~hit) == 0) check(d+1, size);
        }
    }

    // Try up to three eight-dot orbits, in strictly decreasing index
    // order. Then choose neither, one or both types of four-dot orbit.
    template<int d>
    void visit(int first, Mask seen, int end) {
        if constexpr (d > 0) {
            if ((need[first] & ~seen) == 0) check(d, first);
        }
        add_four<d>(first, seen, all_four);
        if constexpr (d < 3) {
            // Adding both four-dot types would exceed the budget at d=3.
            for (int z = 0; z < int(four.size()); ++z) if (!diagonal[z]) {
                int u = pick[d] = four[z];
                Mask hit = seen | lines[u][u];
                bool ok = true;
                for (int r = 0; r < d; ++r) {
                    int v = pick[r];
                    if (conflict[u][v]) { ok = false; break; }
                    hit |= lines[u][v];
                }
                if (ok) add_four<d+1>(std::max(first, orbits[u].side), hit, diagonal);
            }
            for (int z = 0; z < end; ++z) {
                int u = pick[d] = eight[z];
                Mask hit = seen | lines[u][u];
                bool ok = true;
                for (int r = 0; r < d; ++r) {
                    int v = pick[r];
                    if (conflict[u][v]) { ok = false; break; }
                    hit |= lines[u][v];
                }
                if (ok) visit<d+1>(std::max(first, orbits[u].side), hit, z);
            }
        }
    }

public:
    explicit Grid(int size) : n(size), label(n*n, -1), need(n+1), marked(n*n), covered(n*n) {}
    void run() {
        build_orbits();
        prepare();
        visit<0>(0, 0, int(eight.size()));
    }
};
}  // namespace

int main() {
    std::cout << "dots,first,last,orbits\n";
    for (int n : {159, 158}) Grid(n).run();
}
