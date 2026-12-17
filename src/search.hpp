#pragma once
// Exhaustive search for a small complete set in a square grid.
// See docs/Proof.md for the deletion order and the extension bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
constexpr int MaxSide = 14;
constexpr int MaxPoints = MaxSide * MaxSide;
constexpr int MaxBudget = 11;

struct Mask {
    Word a, b, c, d;
    Mask operator|(Mask t) const { return {a | t.a, b | t.b, c | t.c, d | t.d}; }
    Mask operator&(Mask t) const { return {a & t.a, b & t.b, c & t.c, d & t.d}; }
    Mask operator-(Mask t) const { return {a & ~t.a, b & ~t.b, c & ~t.c, d & ~t.d}; }
    int size() const {
        return __builtin_popcountll(a) + __builtin_popcountll(b)
             + __builtin_popcountll(c) + __builtin_popcountll(d);
    }
};

// Global geometry is immutable during the parallel phase.
int side, order, budget;
int holes = 0;  // At depth budget a census may allow a few remaining open sites.
Mask line[MaxPoints][MaxPoints], one[MaxPoints], grid;
int rank_key[MaxPoints];  // minimum index among the eight images
int image[8][MaxPoints];
int future[MaxBudget+1][MaxPoints+1];

void prepare() {
    for (int p = 0; p < order; ++p) {
        Word w = Word(1) << (p % 64);
        if (p < 64) one[p].a = w;
        else if (p < 128) one[p].b = w;
        else if (p < 192) one[p].c = w;
        else one[p].d = w;
        grid = grid | one[p];
        rank_key[p] = order;
        for (int t = 0; t < 8; ++t) {
            int x = p % side, y = p / side;
            if (t & 1) x = side - 1 - x;
            if (t & 2) y = side - 1 - y;
            if (t & 4) std::swap(x,y);
            image[t][p] = y * side + x;
            rank_key[p] = std::min(rank_key[p], image[t][p]);
        }
    }
    for (int a = 0; a < order; ++a) {
        for (int b = 0; b < a; ++b) {
            Mask m{};
            for (int p = 0; p < order; ++p) {
                if (p == a || p == b) continue;
                if ((a%side-b%side)*(p/side-b/side) == (a/side-b/side)*(p%side-b%side))
                    m = m | one[p];
            }
            line[a][b] = line[b][a] = m;
        }
    }
    // With s points and e singly covered sites, even the most generous
    // next step gains at most floor(2e/(s-1)) sites. Overlaps can only hurt.
    for (int s = budget-1; s >= 2; --s) {
        for (int e = 0; e <= order; ++e) {
            int gain = 2*e/(s-1);
            future[s][e] = gain + future[s+1][std::min(order, e+gain)];
        }
    }
}

bool canonical_pair(int a, int b) {
    for (int t = 0; t < 8; ++t) {
        int i = image[t][a], j = image[t][b];
        if (j < i) std::swap(i,j);
        if (i < a || (i == a && j < b)) return false;
    }
    return true;
}

std::vector<std::pair<int,int>> starting_pairs() {
    std::vector<std::pair<int,int>> roots;
    for (int a = 0; a < order; ++a)
        for (int b = a+1; b < order; ++b) {
            int e = line[a][b].size();
            if (canonical_pair(a,b) && e+future[2][e] >= order-budget-holes)
                roots.push_back({a,b});
        }
    return roots;
}

struct Search {
    int chosen[MaxBudget+1]{};
    // rays[s][i] contains the non-endpoint sites on all current
    // lines incident to chosen[i] in the prefix of length s.
    Mask rays[MaxBudget+1][MaxBudget+1]{};
    std::array<Word,MaxBudget+1> nodes{};
    std::vector<int> example;
    std::vector<std::vector<int>> solutions;

    template<int s, bool census = false>
    void visit(Mask covered, Mask single, Mask free, int h, int e) {
        ++nodes[s];
        if (s+h == order || (s == budget && s+h+holes >= order)) {
            if constexpr (census) solutions.emplace_back(chosen, chosen+s);
            else example.assign(chosen, chosen+s);
            return;
        }
        if constexpr (s < MaxBudget) {
            if (s >= budget) return;
            Word available[4] = {free.a,free.b,free.c,free.d};
            const int limit = 2*e/(s-1);
            const int missing = order - budget - holes - h;
            // Test a best case with no loss of singly covered sites.
            int least = 0;
            while (least <= limit &&
                   least + future[s+1][std::min(order,e+least)] < missing)
                ++least;
            for (int j = 0; j < 4; ++j) {
                for (Word w = available[j]; w; w &= w-1) {
                    const int x = 64*j + __builtin_ctzll(w);
                    // New lines only meet one another at x, excluded from all masks.
                    Mask add{};
                    for (int i = 0; i < s; ++i) add = add | line[chosen[i]][x];
                    const Mask fresh = add - covered;
                    const int gain = fresh.size();
                    if (gain < least || gain > limit) continue;
                    const Mask next_single = (single - add) | fresh;
                    const int e2 = next_single.size();
                    if (gain + future[s+1][e2] < missing || 2*e2 < (s+1)*gain)
                        continue;
                    // x must be a possible first deletion from the extended prefix.
                    bool ok = true;
                    for (int i = s-1; i >= 0; --i) {
                        Mask r = rays[s][i] | line[chosen[i]][x];
                        int cost = (r & next_single).size();
                        if (cost < gain || (cost == gain && rank_key[chosen[i]] < rank_key[x])) {
                            ok = false;
                            break;
                        }
                        rays[s+1][i] = r;
                    }
                    if (!ok) continue;
                    chosen[s] = x;
                    rays[s+1][s] = add;
                    visit<s+1, census>(covered | add, next_single, free - (add | one[x]), h+gain, e2);
                    if constexpr (!census) { if (!example.empty()) return; }
                }
            }
        }
    }
};
