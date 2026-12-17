"""Recompute the shape tables and intersections in the five-dot argument."""
from fractions import Fraction
from itertools import permutations, product, combinations
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.five import crosses, images

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def normalized(points):
    def shift(ps):
        xmin, ymin = map(min, zip(*ps))
        return tuple(sorted((x-xmin, y-ymin) for x, y in ps))
    return min(shift([(a*x, b*y) if s else (a*y, b*x) for x, y in points])
               for a, b, s in product((-1, 1), (-1, 1), (0, 1)))


def equations(points):
    # Primitive normal with a fixed sign and right-hand side.
    result = []
    for (x, y), (u, v) in combinations(points, 2):
        a, b = v-y, x-u
        k = gcd(a, b)*(1 if a > 0 or (a == 0 and b > 0) else -1)
        a, b = a//k, b//k
        result.append((a, b, a*x+b*y))
    return result


def data(s):
    lines = equations(s)
    assert len(set(lines)) == 10
    heights = sorted(max(abs(a), abs(b)) for a, b, _ in lines if max(abs(a), abs(b)) > 1)
    sums = [c for a, b, c in lines if a == b == 1]
    diffs = [c for a, b, c in lines if a == -b == 1]
    duplicates = []
    for (a, b, c), (u, v, w) in combinations(lines, 2):
        det = a*v-b*u
        if det:
            p = (Fraction(c*v-b*w, det), Fraction(a*w-c*u, det))
            if p not in s:
                duplicates.append(p)
    assert len(set(duplicates)) == len(duplicates)
    return heights, sorted(sums), sorted(diffs), set(duplicates)


def turn(s):
    return [(x+y, x-y) for x, y in s]


a_shape = [(-1, -1), (1, -1), (-1, 1), (1, 1), (0, 2)]
b_shape = [(-1, -1), (0, -1), (-1, 0), (0, 1), (1, 0)]
assert {(-1, 3), (1, 3), (-3, -1), (3, -1), (0, 0)} <= data(a_shape)[-1]
r = Fraction
crossings = {(0, 0), (-1, -2), (-2, -1), (-1, 2), (2, -1), (-3, -2), (-2, -3),
             (r(-2, 3), r(-1, 3)), (r(-1, 3), r(-2, 3)), (r(-1, 2), 0), (0, r(-1, 2))}
assert data(b_shape)[-1] == crossings

# Parse the six offset rows as printed. Check the direction constants,
# heights in both coordinate frames, and the first lower bounds on losses.
source = (Path(__file__).resolve().parents[1]/'docs'/'Five-dots.md').read_text()
rows = [line for line in source.splitlines() if ' | 00 01 ' in line]
assert len(rows) == 6
shapes = {}
turned = ['333', '333', '233', '335', '233', '235']
for i, row in enumerate(rows, start=1):
    fields = [col.strip().replace('−', '-') for col in row.strip('|').split('|')]
    num, pts, s, d, hs, lmin, fmin = fields
    shape = [tuple(map(int, p)) for p in pts.split()]
    h, sums, diffs, cross = data(shape)
    assert int(num) == i and normalized(shape) == tuple(shape)
    assert sums == [int(s)] and diffs == sorted(map(int, d.split(',')))
    assert ''.join(map(str, h)) == hs
    assert max(diffs)-min(diffs) == int(lmin[:-1] or '1')
    assert h.count(3)*2 == int(fmin)
    ht, st, dt, _ = data(turn(shape))
    assert ''.join(map(str, ht)) == turned[i-1]
    assert len(st) == len(dt) == 2 and min(st[1]-st[0], dt[1]-dt[0]) >= 2
    shapes[tuple(shape)] = i

matches = {}
for hx in sorted(set(permutations([1, 1, 2]))):
    for vy in product(range(1, 5), repeat=3):
        if sum(vy) != 2*max(vy):
            continue
        z = sum(hx[i] == vy[j] for i in range(3) for j in range(i+1))
        if z < 3:
            continue
        x, u, a = hx
        y, v, b = vy
        u = u if x+a == u else x-a
        v = v if y+b == v else y-b
        path = [(0, 0), (x, 0), (x, y), (u, y), (u, v)]
        if len(set(equations(path))) < 10:
            what = 'triple'
        elif z == 4:
            assert normalized(path) == normalized(b_shape)
            what = 'B'
        else:
            what = shapes[normalized(path)]
        matches[''.join(map(str, hx)), ''.join(map(str, vy))] = what
assert matches == {
    ('112', '112'): 'triple', ('112', '121'): 1, ('112', '123'): 4, ('112', '132'): 6,
    ('121', '112'): 2, ('121', '121'): 'triple', ('121', '123'): 3, ('121', '211'): 1,
    ('211', '112'): 'B', ('211', '121'): 2, ('211', '211'): 'triple', ('211', '213'): 5,
}

forced = [
    {(0, 2), (1, 1), (-1, 0), (-1, 2), (-2, 0), (0, -2)},
    {(0, 2), (1, 0), (-1, 0), (0, 4), (r(1, 2), 1), (r(3, 2), 1),
     (r(1, 2), r(3, 2)), (1, r(1, 2)), (r(2, 3), r(2, 3)),
     (r(4, 3), r(4, 3)), (r(2, 3), r(4, 3))},
    {(1, 0), (2, 1), (-1, 0), (0, 3)},
    {(0, 2), (2, 2), (2, 1), (0, -1)},
    {(1, 1), (2, 1), (0, -2)}, {(0, 2)},
]
for shape, i in shapes.items():
    assert forced[i-1] <= data(shape)[-1]

# For the only sides where a seven-pair loss budget is positive, allow
# even optimistic maximum lengths for the three shorter lines. The last
# parity case needs the actual number of sites on those lines.
for n in range(13, 22):
    b = (n+1)//2
    budget = 7*n+3*b-15-(9*n-26+(n%4 == 3))
    for s, i in shapes.items():
        heights, (s0,), (d1, d2), inter = data(s)
        miss = sum(b-(n+h-1)//h for h in heights)
        xmax, ymax = map(max, zip(*s))
        for t in range(1, (n-1)//max(xmax, ymax)+1):
            for u, v in product(range(n-t*xmax), range(n-t*ymax)):
                loss = abs(u+v+t*s0-n+1)+abs(u-v+t*d1)+abs(u-v+t*d2)
                if loss+miss > budget:
                    continue
                overlap = sum((x*t).denominator == (y*t).denominator == 1
                              and 0 <= u+t*x < n and 0 <= v+t*y < n for x, y in forced[i-1])
                parity = 2*(v%2)+u%2 if n == 13 and i == 2 and t == 1 else 0
                assert loss + miss + overlap + parity > budget, (n, i, t, u, v)

# Verify the predicted examples in the three residue cases and beyond.
for n in range(13, 51):
    boards = set(crosses(n))
    assert len(boards) == (4 if n%4 == 3 else 16)
    assert len({min(images(n, s)) for s in boards}) == (3 if not n%2 else 2 if n%4 == 1 else 1)
    for s in boards:
        lines = equations([(p%n, p//n) for p in s])
        assert len(set(lines)) == 10
        points = set()
        for a, b, c in lines:
            for k in range(n):
                if b:
                    y, rem = divmod(c-a*k, b)
                    if not rem and 0 <= y < n:
                        points.add((k, y))
                else:
                    points.add((c//a, k))
        assert len(points) == 9*n-26+(n%4 == 3)

print('Five-dot path table, intersections, seven-pair losses and winning shapes checked.')
