#include "search.hpp"

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: bound SIDE BUDGET\n";
        return 2;
    }
    side = std::stoi(argv[1]);
    budget = std::stoi(argv[2]);
    if (side < 2 || side > MaxSide || budget < 2 || budget > MaxBudget) return 2;
    order = side * side;
    prepare();
    const auto roots = starting_pairs();

    std::vector<std::array<Word,MaxBudget+1>> counts(roots.size());
    std::vector<std::vector<int>> hits(roots.size());
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int id = 0; id < static_cast<int>(roots.size()); ++id) {
        auto [a,b] = roots[id];
        Mask h = line[a][b];
        Search test;
        test.chosen[0] = a;
        test.chosen[1] = b;
        test.rays[2][0] = test.rays[2][1] = h;
        test.visit<2>(h,h,grid-(h|one[a]|one[b]),h.size(),h.size());
        counts[id] = test.nodes;
        hits[id] = test.example;
    }
    std::cout << "grid " << side << " budget " << budget << "\n";
    for (const auto& p : hits) {
        if (p.empty()) continue;
        std::cout << "witness";
        for (int v : p) std::cout << " " << v%side+1 << "," << v/side+1;
        std::cout << "\n";
        return 0;
    }
    for (int i = 2; i <= budget; ++i) {
        Word sum = 0;
        for (auto& a : counts) sum += a[i];
        std::cout << "depth " << i << " visited " << sum << "\n";
    }
    std::cout << "none through " << budget << "\n";
}
