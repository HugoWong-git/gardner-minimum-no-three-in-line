// Cross-check symmetry counts with primitive lattice steps, the other two
// reflection axes, and augmentation by whole orbits in one traversal.
#include <bitset>
#include <iostream>
#include <memory>
#include <string>
#include <numeric>
#include <vector>

constexpr int maxN = 14*14;
int n = 13, maximum = 11;
using Board = std::bitset<maxN>;

Board line(int a, int b) {
    Board result;
    int u = a%n-b%n, v = a/n-b/n;
    const int d = std::gcd(u,v);
    for (int j = 1-n; j < n; ++j) {
        int x = a%n + j*(u/d), y = a/n + j*(v/d);
        if (x >= 0 && x < n && y >= 0 && y < n) result.set(y*n+x);
    }
    return result;
}

struct Orbit {
    std::vector<int> points;
    Board members, internal;
};

struct Audit {
    std::vector<Orbit> orbits;
    Board cross[maxN][maxN];
    Board all;
    std::vector<Board> witnesses;
    int chosen[12]{};
    long long legal[13]{}, complete[13]{};

    void build(int t) {
        for (int p = 0; p < n*n; ++p) {
            all.set(p);
            int x = p%n, y = p/n;
            int q = t == 0 ? (n-1-y)*n+x : t == 1 ? (n-1-x)*n+n-1-y : n*n-1-p;
            if (p > q) continue;
            Orbit z;
            z.points.push_back(p);
            z.members.set(p);
            if (p != q) {
                z.points.push_back(q);
                z.members.set(q);
                z.internal = line(p,q) & ~z.members;
            }
            orbits.push_back(z);
        }
        for (int i = 0; i < int(orbits.size()); ++i) {
            for (int j = 0; j < i; ++j) {
                for (int x : orbits[i].points)
                    for (int y : orbits[j].points) cross[i][j] |= line(x,y);
                cross[i][j] &= ~(orbits[i].members | orbits[j].members);
            }
        }
    }

    void visit(int first, int depth, int count, Board dots, Board forbidden) {
        if (count >= 2) {
            ++legal[count];
            if ((forbidden | dots) == all) {
                ++complete[count];
                if (count == 12) witnesses.push_back(dots);
            }
            if (count == maximum) return;
        }
        for (int i = first; i < int(orbits.size()); ++i) {
            const auto& z = orbits[i];
            int next = count + int(z.points.size());
            if (next > maximum) continue;
            // Every newly created triple would have one or two new points.
            if ((z.members & forbidden).any() || (z.internal & dots).any()) continue;
            Board blocked = forbidden | z.internal;
            for (int j = 0; j < depth; ++j) blocked |= cross[i][chosen[j]];
            chosen[depth] = i;
            visit(i+1, depth+1, next, dots | z.members, blocked);
        }
    }
};

int main(int argc, char** argv) {
    if (argc > 2) return 2;
    if (argc == 2) {
        n = std::stoi(argv[1]);
        maximum = 12;
    }
    if (n != 13 && n != 14) return 2;
    const char* labels[] = {"axis", "diagonal", "half_turn"};
    std::cout << "symmetry,size,legal,complete\n";
    for (int t = 0; t < 3; ++t) {
        auto audit = std::make_unique<Audit>();
        Audit& check = *audit;
        check.build(t);
        check.visit(0,0,0,Board{},Board{});
        for (int s = 2; s <= maximum; ++s)
            std::cout << labels[t] << "," << s << "," << check.legal[s] << ","
                      << check.complete[s] << "\n";
        for (const auto& m : check.witnesses) {
            std::cout << "set," << labels[t];
            for (int v = 0; v < n*n; ++v) if (m.test(v)) std::cout << ',' << v;
            std::cout << '\n';
        }
    }
}
