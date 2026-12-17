#!/usr/bin/env python3
"""Finite check for the five-dot theorem. Only the Python standard library is used."""
from itertools import combinations, product
from math import gcd
import sys


def images(n, sites):
    for flip_x, flip_y, swap in product((False, True), repeat=3):
        image = []
        for v in sites:
            x, y = v%n, v//n
            if flip_x:
                x = n-1-x
            if flip_y:
                y = n-1-y
            image.append(n*x+y if swap else n*y+x)
        yield tuple(sorted(image))


def secant(n, i, j):
    """The full board line through i and j, omitting both endpoints."""
    x, y = i%n, i//n
    u, v = j%n-x, j//n-y
    d = gcd(u, v)
    u, v = u//d, v//d
    mask = 0
    for sign in (-1, 1):
        a, b = x+sign*u, y+sign*v
        while 0 <= a < n and 0 <= b < n:
            mask |= 1 << (a+n*b)
            a, b = a+sign*u, b+sign*v
    return mask ^ (1 << j)


def census(n, target, budget=5):
    """List all orbits of legal placements with the requested size and coverage."""
    if budget < 2:
        raise ValueError('The starting set is a pair.')
    pairs = budget*(budget-1)//2
    m = n*n
    line = [[0]*m for _ in range(m)]
    for i, j in combinations(range(m), 2):
        line[i][j] = line[j][i] = secant(n, i, j)
    results = {}
    seen = set()

    def extend(s, blocked, dots):
        k = len(s)
        # At least one order for every target set meets this test at every size.
        if 2*pairs*blocked.bit_count() < k*(k-1)*(target-budget):
            return
        key = tuple(sorted(s))
        if key in seen:
            return
        seen.add(key)
        if k == budget:
            results[min(images(n, s))] = budget + blocked.bit_count()
            return
        free = ((1 << m)-1) ^ (blocked | dots)
        while free:
            bit = free & -free
            free -= bit
            x = bit.bit_length()-1
            new = blocked
            for p in s:
                new |= line[x][p]
            extend(s+(x,), new, dots | bit)

    for i, j in combinations(range(m), 2):
        if pairs*line[i][j].bit_count() < target-budget:
            continue
        if (i, j) == min(images(n, (i, j))):
            extend((i, j), line[i][j], (1 << i) | (1 << j))
    return results


def crosses(n):
    """The predicted extremal placements for n >= 13."""
    c = (n-1)//2
    if n%2 == 0:
        centers = list(product((c, c+1), repeat=2))
    elif n%4 == 1:
        centers = [(c-1, c), (c+1, c), (c, c-1), (c, c+1)]
    else:
        centers = [(c, c)]
    for x, y in centers:
        for i, j in product((-1, 1), repeat=2):
            shape = [(1, 0), (0, 1), (-1, 0), (0, -1), (i, j)]
            yield tuple(sorted(x+a+n*(y+b) for a, b in shape))


def check(n):
    if n < 3:
        raise ValueError('A board with five dots needs side at least 3.')
    small = [9, 16, 24, 31, 41, 48, 56, 65, 75, 82]
    goal = small[n-3] if n <= 12 else 9*n-26+(n%4 == 3)
    winners = census(n, goal)
    if not winners or set(winners.values()) != {goal}:
        raise ValueError(f'Wrong maximum at side {n}. Found {winners}')
    boards = {t for s in winners for t in images(n, s)}
    if n >= 13 and boards != set(crosses(n)):
        raise ValueError(f'Unexpected maximizers at side {n}')
    print(n, goal, len(boards), len(winners), flush=True)


if __name__ == '__main__':
    print('side covered placements classes', flush=True)
    for size in (map(int, sys.argv[1:]) if sys.argv[1:] else range(3, 24)):
        check(size)
