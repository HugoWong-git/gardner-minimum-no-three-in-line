"""Exact arithmetic checks for the six-dot proof and finite shape reduction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Use Python with assertions enabled.')
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import aligned, assess
from tools.five import census, images
from tools.six import choices, equations, normalize, patterns, target

Q = ((-1, -1), (0, -1), (-1, 0), (1, 0), (0, 1), (1, 1))


def line_pairs():
    for points, small_height in [(Q, 2), ([(x+y, x-y) for x, y in Q], 3)]:
        eq = list(equations(points))
        assert len(set(eq)) == 15
        assert Counter(max(abs(a), abs(b)) for a, b, _ in eq) == {1: 11, small_height: 4}
        assert all(sum(a*x+b*y == c for x, y in points) == 2 for a, b, c in eq)
    sol = {}
    parallels = 0
    lines = list(equations(Q))
    for (a, b, c), (u, v, w) in combinations(lines, 2):
        d = a*v-b*u
        if not d:
            parallels += 1
            continue
        p = Fraction(c*v-b*w, d), Fraction(w*a-u*c, d)
        if p not in Q:
            sol.setdefault(p, set()).update(((a, b, c), (u, v, w)))
    assert parallels == 12
    assert len(sol.pop((0, 0))) == 3
    reps = [(2, 1), (3, 1), (3, 2), (2, -1), (1, -1),
            (Fraction(1, 3), Fraction(-1, 3)), (Fraction(2, 3), Fraction(1, 3)),
            (Fraction(1, 2), 0), (Fraction(1, 2), Fraction(1, 2))]
    assert set(sol) == {(s*x, s*y) for i, j in reps for x, y in ((i, j), (j, i)) for s in (-1, 1)}
    assert all(len(v) == 2 for v in sol.values())
    assert len(sol) == 30 and sum(int(x) == x and int(y) == y for x, y in sol) == 18


def grids():
    # Three paired rows and three paired columns. Test all patterns of
    # missing cells and all choices of four small positive gaps.
    for a, b, c, d in product(range(1, 6), repeat=4):
        for miss in permutations(range(3)):
            pts = [(x, y) for i, x in enumerate((0, a, a+b))
                   for j, y in enumerate((0, c, c+d)) if miss[i] != j]
            cross = sum(abs(x-u) == abs(y-v) for (x, y), (u, v) in combinations(pts, 2))
            assert cross == sum(h == w for h in (a, b, a+b) for w in (c, d, c+d))
            if cross >= 5 and not any(aligned(*t) for t in combinations(pts, 3)):
                assert a == b == c == d and miss[1] == 1
                assert normalize(pts) == normalize([(a*x, a*y) for x, y in Q])


def check_choices():
    # Compare the construction of all candidate positions to brute force.
    for s in combinations(list(product(range(3), repeat=2)), 3):
        if aligned(*s):
            continue
        s = normalize(s)
        for m in range(3):
            possible = set()
            for x, y in product(range(-3, 4), repeat=2):
                if (x, y) in s:
                    continue
                pts = s+((x, y),)
                if max(max(a)-min(a) for a in zip(*pts)) >= 4:
                    continue
                lines = {i for u, v in s for i, z in enumerate((x-u, y-v, x-y-u+v, x+y-u-v))
                         if z == 0}
                if len(lines) >= m:
                    possible.add((x, y))
            assert choices(s, m, 4) == possible


def check_winners():
    for n in range(13, 91):
        for s in patterns(n):
            assert all(0 <= x < n*n for x in s)
            assert len(assess([(i%n+1, i//n+1) for i in s], n)) == n*n-target(n)
    for n in range(50, 1000):
        assert 10*n+5*((n+1)//2)-26 < target(n)
        assert 11*n+4*((n+2)//3)-24 < target(n)
        for x, y in product(range(n//2-4, n//2+5), repeat=2):
            p, q = x-y, x+y+1-n
            loss = abs(p) + 2*max(1, abs(p)) + 2*max(1, abs(q))
            score = 13*n-44-loss+(n%2)*(2*(x%2+y%2)-2)
            offset = 1 if n%2 == 0 else 0 if n%4 == 3 else 2
            assert score <= target(n)
            assert (score == target(n)) == (x == y and abs(2*x+1-n) == offset)


if __name__ == '__main__':
    line_pairs()
    grids()
    check_choices()
    check_winners()
    print('Six-dot intersections, direction counts, candidate sites and constructions passed.')
    if '--extended' in sys.argv:
        for n in range(13, 21):
            expected = {min(images(n, p)): target(n) for p in patterns(n)}
            assert census(n, target(n), 6) == expected
            print(f'Separate coverage-based enumeration on side {n} passed.', flush=True)
