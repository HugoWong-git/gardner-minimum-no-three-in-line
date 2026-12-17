"""Check the all-side formulas by independent integer enumeration on small grids."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.verify_run import canonical, orbit

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def four_squares(n):
    """Predicted optimal sets, in zero-based coordinates."""
    for width in range(1, n):
        for a in range(n-width):
            for b in range(n-width):
                center = abs(2*a+width-(n-1)), abs(2*b+width-(n-1))
                if center == (0, 0) or (n % 2 and center == (1, 1)):
                    yield tuple(y*n+x for y in (b, b+width) for x in (a, a+width))


def formulas(n):
    p, m, odd = n*n//4, n//2, n%2
    return {2: (n, (2*n+2)*comb(n, 2), ((n+1)//2+1)*p),
            3: (3*n-3, 4*comb(n, 2)+2*(n-1)*odd, p+m*odd),
            4: (6*n-8-odd, m*(1+4*odd), m*(1+odd))}


def direct(n):
    board = range(n*n)
    point = list(product(range(n), repeat=2))
    line = [[0]*(n*n) for _ in board]
    for i, j in combinations(board, 2):
        x, y = point[i]
        u, v = point[j]
        for p, (a, b) in enumerate(point):
            if (a-x)*(v-y) == (b-y)*(u-x):
                line[i][j] |= 1 << p
    for k, goal in formulas(n).items():
        best, winners = 0, set()
        for s in combinations(board, k):
            if any(line[a][b] >> c & 1 for a, b, c in combinations(s, 3)):
                continue
            mask = 0
            for a, b in combinations(s, 2):
                mask |= line[a][b]
            h = mask.bit_count()
            if h > best:
                best, winners = h, set()
            if h == best:
                winners.add(s)
        classes = {canonical(s, n) for s in winners}
        assert (best, len(winners), len(classes)) == goal, (n, k, goal)
        if k == 4:
            assert winners == set(four_squares(n)), n


for n in range(2, 9):
    direct(n)
for n in range(2, 51):
    _, placements, classes = formulas(n)[4]
    squares = set(four_squares(n))
    reps = {canonical(s, n) for s in squares}
    assert len(reps) == classes and len(squares) == placements
    assert set.union(*(orbit(s, n) for s in reps)) == squares

print('All legal sets of two to four dots checked on sides 2–8. Square counts checked on sides 2–50.')
