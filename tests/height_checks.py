#!/usr/bin/env python3
"""Alternative checks on the finite tables in Seven-eight.md.

Use an integer lattice 60 times as fine, no diameter choice for five dots,
no requirement that an added dot have largest long degree, and a direct
union of lattice walks for the translation table.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
import contextlib
import io
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import heights
from tools.six import normalize

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def step(p, q):
    x, y = q[0]-p[0], q[1]-p[1]
    g = gcd(x, y)
    if x < 0 or (x == 0 and y < 0):
        g = -g
    return x//g, y//g


def basic(p, q):
    return max(map(abs, step(p, q))) == 1


def small(p, q):
    return max(map(abs, step(p, q))) <= 2


def standard(s):
    z = normalize(s)
    d = gcd(*(u for p in z for u in p))
    return tuple((x//d, y//d) for x, y in z)


D = sorted({step((0, 0), p) for p in product(range(-2, 3), repeat=2) if p != (0, 0)})
# Every nonparallel determinant divides 60. Use the coefficients of the
# two directed steps to express the displacement between the anchors.
RAYS = []
for (a, b), (c, d) in combinations(D, 2):
    den = a*d-b*c
    assert 60 % den == 0
    RAYS.append((a*60//den, b*60//den, c, d))


def extend(s, need, max_long):
    main = sum(basic(p, q) for p, q in combinations(s, 2))
    long = sum(not small(p, q) for p, q in combinations(s, 2))
    cap = min(max_long-long, len(s)-max(0, need-main))
    assert cap <= len(s)-2
    r = tuple((x*60, y*60) for x, y in s)
    pts = Counter()
    # Try every ordered pair of anchors, so each pair of short
    # connections to a legal new site contributes exactly once.
    for i, j in combinations(range(len(s)), 2):
        for a, b in [(i, j), (j, i)]:
            x, y = r[a]
            dx, dy = s[b][0]-s[a][0], s[b][1]-s[a][1]
            for u, v, c, d in RAYS:
                t = dx*d-dy*c
                if t:
                    pts[x+u*t, y+v*t] += 1
    must = len(s)-cap
    for p, count in pts.items():
        if p in r or 2*count < must*(must-1):
            continue
        rays = set(step(a, p) for a in r)
        if len(rays) != len(s):
            continue
        if sum(max(map(abs, w)) == 1 for w in rays)+main < need:
            continue
        if sum(max(map(abs, w)) > 2 for w in rays)+long <= max_long:
            yield p, standard(r+(p,))


def check_shapes():
    a = {standard(((0, 0), p)) for p in D}
    for _ in range(2):
        a = {t for s in a for _, t in extend(s, 0, 0)}
    assert len(a) == 37
    b = {t for s in a for _, t in extend(s, 0, 0)}
    with contextlib.redirect_stdout(io.StringIO()):
        assert b == heights.small_tables()
    for p in b:
        z = {q for q, _ in extend(p, 0, 1)}
        assert z == {(x*60, y*60) for x, y in heights.candidates(p, 1)}
    for m, lim in [(4, 1), (8, 2), (12, 4)]:
        a = {t for s in a for _, t in extend(s, m, lim)}
    with contextlib.redirect_stdout(io.StringIO()):
        assert a == heights.near_maximum()


def trace(n, dots):
    seen = Counter()
    for p, q in combinations(dots, 2):
        x, y = p
        dx, dy = step(p, q)
        while 0 <= x-dx < n and 0 <= y-dy < n:
            x -= dx
            y -= dy
        while 0 <= x < n and 0 <= y < n:
            seen[x, y] += 1
            x += dx
            y += dy
    assert all(seen[p] == len(dots)-1 for p in dots)
    return seen


def check_coverage():
    for k in [7, 8]:
        with contextlib.redirect_stdout(io.StringIO()):
            winners = heights.winners(k)
        eqs, off = heights.setup(k)
        repeated = sum(len(through)-1 for through in off.values())
        for n in range(256, 268):
            actual = []
            for a, b in product(range(-6, 7), repeat=2):
                x, y = (n-1)//2+a, (n-1)//2+b
                s = {(x+i, y+j) for i, j in heights.Q[:k]}
                seen = trace(n, s)
                assert len(seen) == heights.covered(k, n, a, b, eqs, repeated)
                if a == b == 0:
                    assert {(i-x, j-y): v for (i, j), v in seen.items()
                            if v > 1 and (i, j) not in s} == {p: len(r) for p, r in off.items()}
                if len(seen) >= heights.target(n, k):
                    assert len(seen) == heights.target(n, k)
                    actual.append((a, b))
            assert actual == winners[n % 12]
            places = (8, 8, 24, 8, 8, 16, 8, 24, 24, 8, 8, 8) if k == 7 else (5, 12, 8, 4, 1, 4)*2
            reps = (1, 1, 3, 1, 1, 2, 1, 3, 3, 1, 1, 1) if k == 7 else (2, 2, 2, 1, 1, 1)*2
            # At side 256 and above the local 4 by 4 square has a unique
            # position, so using coordinate tuples checks actual placements.
            found = set()
            distinct = set()
            for a, b in actual:
                x, y = (n-1)//2+a, (n-1)//2+b
                s = [(x+i, y+j) for i, j in heights.Q[:k]]
                orbit = set()
                for _ in range(4):
                    orbit.add(tuple(sorted(s)))
                    orbit.add(tuple(sorted((u, n-1-v) for u, v in s)))
                    s = [(n-1-v, u) for u, v in s]
                found.update(orbit)
                distinct.add(min(orbit))
            assert len(found) == places[n % 12] and len(distinct) == reps[n % 12]


if __name__ == '__main__':
    check_shapes()
    print('Alternate shape enumeration passed.', flush=True)
    check_coverage()
    print('All 4,056 translation tests, intersection multiplicities and placement counts passed.')
