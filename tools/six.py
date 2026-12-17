#!/usr/bin/env python3
"""Check the finite part of the six-dot theorem with ordinary integer arithmetic.

Enumerate shapes up to translation and square symmetry, keeping a sufficient
number of horizontal, vertical, or slope +/-1 pairs. Then try every translation.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess
from tools.five import census, images

SIGNS = list(product((False, True), repeat=3))


def target(n):
    return 13*n-48+2*(n%4 == 3 or n in (13, 17))


def main_pair(dx, dy):
    return dx == 0 or dy == 0 or abs(dx) == abs(dy)


def normalize(s):
    """Translate the bounding box to the origin and choose one orientation."""
    left = min(x for x, _ in s)
    bottom = min(y for _, y in s)
    t = [(x-left, y-bottom) for x, y in s]
    w = max(x for x, _ in t)
    h = max(y for _, y in t)
    variants = []
    for horizontal, vertical, swap in SIGNS:
        points = ((w-x if horizontal else x, h-y if vertical else y) for x, y in t)
        variants.append(tuple(sorted((y, x) if swap else (x, y) for x, y in points)))
    return min(variants)


def choices(s, need, n):
    """All positions in range with enough incidences on main lines."""
    width, height = max(x for x, _ in s), max(y for _, y in s)
    if need <= 0:
        return set(product(range(width+1-n, n), range(height+1-n, n))) - set(s)
    if need == 1:
        points = {(x+d*i, y+d*j) for x, y in s for d in range(1-n, n)
                  for i, j in ((0, 1), (1, 0), (1, 1), (1, -1))}
    else:
        # Two main pairs must use different directions or they form a triple.
        vx, vy = {x for x, _ in s}, {y for _, y in s}
        add, sub = {x+y for x, y in s}, {x-y for x, y in s}
        points = set(product(vx, vy))
        points.update((x, a-x) for x in vx for a in add)
        points.update((x, x-b) for x in vx for b in sub)
        points.update((a-y, y) for y in vy for a in add)
        points.update((y+b, y) for y in vy for b in sub)
        points.update(((a+b)//2, (a-b)//2) for a in add for b in sub if (a+b)%2 == 0)
    return {(x, y) for x, y in points if width-n < x < n and height-n < y < n} - set(s)


def extend(parents, n, required):
    result = set()
    for s in parents:
        lines = [(x, y, u-x, v-y) for (x, y), (u, v) in combinations(s, 2)]
        need = required-sum(main_pair(dx, dy) for _, _, dx, dy in lines)
        degree = [sum(main_pair(x-u, y-v) for u, v in s if (x, y) != (u, v)) for x, y in s]
        for x, y in choices(s, need, n):
            edges = [main_pair(x-u, y-v) for u, v in s]
            new = sum(edges)
            if new < need or any(d+e < new for d, e in zip(degree, edges)):
                continue
            if any((x-u)*dy == (y-v)*dx for u, v, dx, dy in lines):
                continue
            result.add(normalize(s+((x, y),)))
    return result


def shapes(n, minimum):
    # Removing a vertex of minimum degree loses at most floor(2m/k) edges.
    bounds = [minimum]
    for k in range(6, 2, -1):
        m = bounds[0]
        bounds.insert(0, m-2*m//k)
    if bounds[0] != 1:
        raise ValueError('This search needs a starting main pair.')
    cases = {((0, 0), (a, b)) for a in range(1, n) for b in (0, a)}
    sizes = [len(cases)]
    for count in bounds[1:]:
        cases = extend(cases, n, count)
        sizes.append(len(cases))
    print('shape counts', n, minimum, *sizes, flush=True)
    return cases


def equations(s):
    """Lines ax + by = c in primitive form."""
    for (x, y), (u, v) in combinations(s, 2):
        a, b = y-v, u-x
        d = gcd(a, b)
        if a < 0 or (a == 0 and b < 0):
            d = -d
        a, b = a//d, b//d
        yield a, b, a*x+b*y


@lru_cache(65536)
def line(n, a, b, c):
    if b == 0:  # primitive vertical line, a = 1
        return sum(1 << (n*y+c) for y in range(n))
    mask = 0
    for x in range(n):
        y, rem = divmod(c-a*x, b)
        if rem == 0 and 0 <= y < n:
            mask |= 1 << (n*y+x)
    return mask


def translated(n, cases):
    goal = target(n)
    result = {}
    for s in cases:
        w, h = max(x for x, _ in s), max(y for _, y in s)
        if max(w, h) >= n:
            continue
        eqs = list(equations(s))
        upper = sum(1+(n-1)//max(abs(a), abs(b)) for a, b, c in eqs)-24
        if upper < goal:
            continue
        differences = [c for a, b, c in eqs if (a, b) == (1, -1)]
        sums = [c for a, b, c in eqs if (a, b) == (1, 1)]
        for x, y in product(range(n-w), range(n-h)):
            loss = sum(abs(c+x-y) for c in differences)
            loss += sum(abs(c+x+y+1-n) for c in sums)
            if upper-loss < goal:
                continue
            union = 0
            for a, b, c in eqs:
                union |= line(n, a, b, c+a*x+b*y)
            if union.bit_count() >= goal:
                dots = tuple(n*(y+v)+x+u for u, v in s)
                result[min(images(n, dots))] = union.bit_count()
    return result


def shape_of(n, s):
    return normalize([(p%n, p//n) for p in s])


def patterns(n):
    """Predicted classes. Each pair gives scale and twice the diagonal offset."""
    if n < 13:
        raise ValueError('The six-dot theorem starts at side 13.')
    usual = 1 if n%2 == 0 else 0 if n%4 == 3 else 2
    special = {13: [(5, 2)], 14: [(1, 1), (5, 1), (5, 3)],
               15: [(1, 0), (5, 0), (5, 4)], 16: [(1, 1), (5, 1), (5, 3)],
               17: [(5, 2)], 18: [(1, 1), (5, 1)], 19: [(1, 0), (5, 0)]}
    for scale, double_offset in special.get(n, [(1, usual)]):
        u = (n-1-double_offset)//2
        yield tuple(sorted((u+scale*x)+n*(u+scale*y)
                           for x, y in [(-1, -1), (0, -1), (-1, 0), (1, 0), (0, 1), (1, 1)]))


def report(n, solutions):
    if not solutions or set(solutions.values()) != {target(n)}:
        raise ValueError(f'Unexpected maximum on side {n}: {solutions}')
    expected = {min(images(n, s)) for s in patterns(n)}
    if set(solutions) != expected:
        raise ValueError(f'Unexpected extremizers on side {n}')
    scales = Counter()
    total = 0
    basic = [(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (2, 2)]
    for s in solutions:
        holes = assess([(p%n+1, p//n+1) for p in s], n)
        if n*n-len(holes) != target(n):
            raise ValueError(f'Wrong coverage at {n} for {s}')
        total += len(set(images(n, s)))
        shape = shape_of(n, s)
        t = max(x for x, _ in shape)//2
        if t not in (1, 5) or shape != normalize([(t*x, t*y) for x, y in basic]):
            raise ValueError(f'Unexpected shape at {n} for {s}')
        scales[t] += 1
    print(n, target(n), total, len(solutions), scales[1], scales[5], flush=True)


def main():
    print('side covered placements classes unit_classes scale_five_classes', flush=True)
    report(13, census(13, target(13), 6))
    for low, high, minimum in [(14, 17, 8), (18, 25, 9), (26, 49, 10)]:
        group = shapes(high, minimum)
        for n in range(low, high+1):
            m = minimum-1
            if m*n+(15-m)*((n+1)//2)-24 >= target(n):
                raise ValueError(f'Unsafe main-pair threshold for {n}')
            report(n, translated(n, group))


if __name__ == '__main__':
    main()
