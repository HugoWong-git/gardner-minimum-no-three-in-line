// One legal complete placement on every prefix square [1,n]^2.
// The output lists dots, in the order they are added, as one-based x y.
// The entire board uses one bit per site (200,000,000 bytes at side 40,000).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

struct Point { int x, y; };

class Greedy {
    int n;
    std::vector<std::uint64_t> covered;
    std::vector<Point> dots;

    bool inside(int x, int y) const {
        return x >= 0 && x < n && y >= 0 && y < n;
    }
    void mark(int x, int y) {
        const int i = y*n+x;
        covered[i/64] |= std::uint64_t{1} << (i%64);
    }
    bool open(int x, int y) const {
        const int i = y*n+x;
        return !(covered[i/64] & (std::uint64_t{1} << (i%64)));
    }
    void try_site(int x, int y) {
        if (!open(x,y)) return;
        for (Point q : dots) {
            int dx=x-q.x, dy=y-q.y;
            const int d = std::gcd(dx,dy);
            dx/=d;
            dy/=d;
            for (int a=x+dx, b=y+dy; inside(a,b); a+=dx,b+=dy) mark(a,b);
            for (int a=x-dx, b=y-dy; inside(a,b); a-=dx,b-=dy) mark(a,b);
        }
        mark(x,y);
        dots.push_back({x,y});
        std::cout << x+1 << ' ' << y+1 << '\n';
    }

public:
    explicit Greedy(int side) : n(side),covered((n*n+63)/64) {}
    int run() {
        for (int h=0; h<n; ++h) {
            // Right column from top to bottom, then bottom row from left
            // to right. Each previously visited site stays covered.
            for (int y=0; y<=h; ++y) try_site(h,y);
            for (int x=0; x<h; ++x) try_site(x,h);
            const int side=h+1;
            if (side>=3 && 20*dots.size()>39u*side) {
                std::cerr << "Too many dots on side " << side << '\n';
                return 1;
            }
            if (side%1000==0 || side==n)
                std::cerr << side << " sides, " << dots.size() << " dots\n";
        }
        if (n==40000 && dots.size()>57500) {
            std::cerr << "Too many dots to cover sides through 50000 by enlargement\n";
            return 1;
        }
        std::cout.flush();
        return std::cout ? 0 : 1;
    }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int side=std::stoi(argv[1]);
    if (side<1 || side>40000) return 2;
    return Greedy(side).run();
}
