// Exclude small complete sets on a range of boards. See docs/Threshold.md.
// Roots are the same as in ledger.cpp. At every prefix we use the rounded
// integer growth bound for every size of projected group of old dots.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
constexpr int MaxK = 11;
constexpr int MaxSide = 32;
constexpr int MaxSites = MaxSide*MaxSide;
using Counts = std::array<Word, MaxK+1>;

template<int L> struct Bits {
    Word a[L]{};

    void put(int x) { a[x/64] |= Word(1) << (x%64); }
    int size() const {
        int r = 0;
        for (Word v : a) r += __builtin_popcountll(v);
        return r;
    }
    Bits operator|(const Bits& b) const {
        Bits v;
        for (int j=0; j<L; ++j) v.a[j] = a[j] | b.a[j];
        return v;
    }
    Bits operator&(const Bits& b) const {
        Bits v;
        for (int j=0; j<L; ++j) v.a[j] = a[j] & b.a[j];
        return v;
    }
    Bits operator-(const Bits& b) const {
        Bits v;
        for (int j=0; j<L; ++j) v.a[j] = a[j] & ~b.a[j];
        return v;
    }
};

// need[t][r][v] is the least W whose optimistic value after t steps
// reaches v. At group size r, one step sends W to W + 2*floor(W/(r-1)).
// Invert this nondecreasing function by scanning w in increasing order.
int need[MaxK+1][MaxK+1][2*MaxSites+1];
void bounds(int sites, int k) {
    for (int r=2; r<=k; ++r)
        for (int v=0; v<=2*sites; ++v) need[0][r][v] = v;
    for (int t=1; t<=k-2; ++t) for (int r=2; r+t<=k; ++r) {
        int w = 0;
        for (int v=0; v<=2*sites; ++v) {
            while (w + 2*(w/(r-1)) < need[t-1][r+1][v]) ++w;
            need[t][r][v] = w;
        }
    }
}

template<int L> struct Board {
    using Set = Bits<L>;
    int n, sites, k, goal;
    std::vector<std::array<int,8>> image;
    std::vector<int> key;
    std::vector<Set> one;
    Set all;
    std::vector<std::vector<Set>> line, enough;
    std::vector<std::pair<int,int>> roots;

    Board(int side, int cap) : n(side), sites(n*n), k(cap), goal(sites-k),
            image(sites), key(sites), one(sites),
            line(sites, std::vector<Set>(sites)), enough(sites, std::vector<Set>(n-1)) {
        bounds(sites, k);
        for (int p=0; p<sites; ++p) {
            one[p].put(p);
            all.put(p);
            const int a=p%n, b=p/n, A=n-1-a, B=n-1-b;
            image[p] = {p, A+n*b, a+n*B, A+n*B, b+n*a, B+n*a, b+n*A, B+n*A};
            key[p] = *std::min_element(image[p].begin(), image[p].end());
        }
        for (int a=0; a<sites; ++a) for (int b=a+1; b<sites; ++b) {
            int x=a%n, y=a/n, dx=b%n-x, dy=b/n-y;
            int d = std::gcd(dx,dy);
            dx /= d;
            dy /= d;
            Set ray;
            for (int sign : {-1,1})
                for (int i=x+sign*dx,j=y+sign*dy; i>=0 && i<n && j>=0 && j<n;
                     i+=sign*dx, j+=sign*dy)
                    if (i+n*j != b) ray.put(i+n*j);
            line[a][b] = line[b][a] = ray;
            int h = ray.size();

            // If an old dot a needs at least t extra units of cost, the
            // line to b must have that many other sites. At equality a
            // tie on cost is unavoidable and b must be deletable before a.
            for (int t=0; t<=h; ++t) {
                if (t<h || key[a]>=key[b]) enough[a][t].put(b);
                if (t<h || key[b]>=key[a]) enough[b][t].put(a);
            }
            if (2*h < need[k-2][2][2*goal]) continue;
            bool keep = true;
            for (int r=0; r<8; ++r) {
                int p=image[a][r], q=image[b][r];
                if (p>q) std::swap(p,q);
                if (p<a || (p==a && q<b)) { keep=false; break; }
            }
            if (keep) roots.emplace_back(a,b);
        }
    }
};

template<int L> struct Search {
    using Set = Bits<L>;
    const Board<L>& b;
    int dots[MaxK+1]{}, cost[MaxK+1][MaxK+1]{};
    Set rays[MaxK+1][MaxK+1]{};
    Counts nodes{};
    int found = 0;

    explicit Search(const Board<L>& board) : b(board) {}

    void start(int x, int y) {
        dots[0] = x;
        dots[1] = y;
        Set ray = b.line[x][y];
        int h = ray.size();
        rays[2][0] = rays[2][1] = ray;
        cost[2][0] = cost[2][1] = h;
        visit(2, b.all - (ray | b.one[x] | b.one[y]), ray, h);
    }

    void visit(int s, Set free, Set single, int h) {
        ++nodes[s];
        if (s+h == b.sites) { found=s; return; }
        if (s == b.k) return;

        // Sort a copy. The original costs must remain attached to their dots.
        int cheapest[MaxK];
        for (int i=0; i<s; ++i) {
            int c=cost[s][i], j=i;
            while (j && cheapest[j-1]>c) {
                cheapest[j] = cheapest[j-1];
                --j;
            }
            cheapest[j] = c;
        }
        int missing = std::max(0, b.goal-h);
        int lo=0, hi=b.sites, w=cheapest[0];
        for (int r=2; r<=s; ++r) {
            w += cheapest[r-1];
            // The deletion identity gives w <= 2*h, hence the last
            // subscript is at most 2*sites. Only positive deficits matter.
            int min_after = need[b.k-s-1][r+1][w+2*missing];
            if (min_after>w) lo = std::max(lo, (min_after-w+1)/2);
            hi = std::min(hi, w/(r-1));
            if (lo>hi) return;
        }
        Set candidates = free;
        for (int i=0; i<s; ++i) {
            int shortage = lo-cost[s][i];
            if (shortage>b.n-2) return;
            if (shortage>=0) candidates = candidates & b.enough[dots[i]][shortage];
        }
        for (int j=0; j<L; ++j) for (Word z=candidates.a[j]; z; z&=z-1) {
            const int x = 64*j+__builtin_ctzll(z);
            Set add = b.line[dots[0]][x];
            for (int i=1; i<s; ++i) add = add | b.line[dots[i]][x];
            Set fresh = add & free;
            int gain = fresh.size();
            if (gain<lo || gain>hi) continue;
            Set next = (single - add) | fresh;
            if (2*next.size() < (s+1)*gain) continue;
            bool passed = true;
            for (int i=s-1; i>=0; --i) {
                Set through = rays[s][i] | b.line[dots[i]][x];
                int c = (through & next).size();
                if (c<gain || (c==gain && b.key[dots[i]]<b.key[x])) {
                    passed = false;
                    break;
                }
                cost[s+1][i] = c;
                rays[s+1][i] = through;
            }
            if (!passed) continue;
            dots[s] = x;
            cost[s+1][s] = gain;
            rays[s+1][s] = add;
            visit(s+1, free - (add | b.one[x]), next, h+gain);
            if (found) return;
        }
    }
};

template<int L> int run(int n, int k, int first, int last, bool list) {
    Board<L> b(n,k);
    const int q = int(b.roots.size());
    if (last<0) last=q;
    if (first<0 || first>last || last>q) return 2;
    std::cerr << "side " << n << " budget " << k << " pairs " << q
              << " range [" << first << ',' << last << ")\n";
    if (list) {
        for (int j=0; j<q; ++j) {
            auto [a,c] = b.roots[j];
            std::cout << j << ',' << a << ',' << c << ',' << b.line[a][c].size() << '\n';
        }
        return 0;
    }
    int hits = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) reduction(+:hits)
#endif
    for (int j=first; j<last; ++j) {
        auto [a,c] = b.roots[j];
        Search<L> search(b);
        search.start(a,c);
        if (search.found) ++hits;
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            std::cout << j << ',' << a << ',' << c;
            for (int d=2; d<=k; ++d) std::cout << ',' << search.nodes[d];
            if (search.found) {
                std::cout << ",witness";
                for (int i=0; i<search.found; ++i) std::cout << ' ' << search.dots[i];
            } else std::cout << ",none";
            std::cout << std::endl;
        }
    }
    return hits ? 1 : 0;
}
}  // namespace

int main(int argc, char** argv) {
    bool list = argc==4 && std::string(argv[3])=="--pairs";
    if (argc!=3 && argc!=5 && !list) {
        std::cerr << "Usage: threshold SIDE BUDGET [FIRST END | --pairs]\n";
        return 2;
    }
    int n=std::stoi(argv[1]), k=std::stoi(argv[2]);
    if (n<2 || n>MaxSide || k<2 || k>MaxK || n*n<k) return 2;
    int a=argc==5 ? std::stoi(argv[3]) : 0, c=argc==5 ? std::stoi(argv[4]) : -1;
    if (argc==5 && (a<0 || a>=c)) return 2;
    if (n<=16) return run<4>(n,k,a,c,list);
    if (n<=19) return run<6>(n,k,a,c,list);
    if (n<=22) return run<8>(n,k,a,c,list);
    if (n<=27) return run<12>(n,k,a,c,list);
    return run<16>(n,k,a,c,list);
}
