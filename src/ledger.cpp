#include "search.hpp"

int main(int argc, char** argv) {
    const bool census = argc >= 5 && std::string(argv[argc-2]) == "--census";
    if (census) {
        holes = std::stoi(argv[argc-1]);
        argc -= 2;
    }
    if (argc != 3 && argc != 5) {
        std::cerr << "Usage: ledger SIDE BUDGET [FIRST_ROOT END_ROOT] [--census HOLES]\n";
        return 2;
    }
    side = std::stoi(argv[1]);
    budget = std::stoi(argv[2]);
    if (side < 2 || side > MaxSide || budget < 2 || budget > MaxBudget) return 2;
    order = side * side;
    if (holes < 0 || holes > order) return 2;
    prepare();
    const auto roots = starting_pairs();

    const int total = int(roots.size());
    const int low = argc == 5 ? std::stoi(argv[3]) : 0;
    const int high = argc == 5 ? std::stoi(argv[4]) : total;
    if (low < 0 || low >= high || high > total) return 2;
    std::cerr << "side " << side << " budget " << budget << " roots " << total
              << " range [" << low << "," << high << ")\n";
    int witnesses = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) reduction(+:witnesses)
#endif
    for (int id = low; id < high; ++id) {
        auto [a,b] = roots[id];
        Mask h = line[a][b];
        Search test;
        test.chosen[0] = a;
        test.chosen[1] = b;
        test.rays[2][0] = test.rays[2][1] = h;
        Mask free = grid-(h|one[a]|one[b]);
        if (census) test.visit<2,true>(h,h,free,h.size(),h.size());
        else test.visit<2>(h,h,free,h.size(),h.size());
        bool hit = !test.example.empty();
        if (hit) ++witnesses;
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            for (const auto& points : test.solutions) {
                std::cout << "hit," << id;
                for (int v : points) std::cout << ',' << v;
                std::cout << '\n';
            }
            std::cout << id << ',' << a << ',' << b;
            for (int i = 2; i <= budget; ++i) std::cout << ',' << test.nodes[i];
            if (census) std::cout << ',' << test.solutions.size();
            else std::cout << ',' << (hit ? "witness" : "none");
            for (int v : test.example) std::cout << ' ' << v%side+1 << ':' << v/side+1;
            std::cout << std::endl;
        }
    }
    std::cerr << "processed " << high-low << " roots";
    if (!census) std::cerr << " with witness " << witnesses;
    std::cerr << std::endl;
    return witnesses ? 1 : 0;
}
