"""Complete three nested legal placements. Column and row numbers start at one."""
from argparse import ArgumentParser
from itertools import product
from math import gcd
from pathlib import Path

from check_grid import assess, read


def extend(n, initial):
    """Scan the cells by row. A line through any two selected dots blocks forever."""
    chosen = []
    covered = set()

    def add(p):
        x, y = p
        for a, b in chosen:
            step = gcd(a-x, b-y)
            dx, dy = (a-x)//step, (b-y)//step
            for sign in (-1, 1):
                i, j = x, y
                while 1 <= i <= n and 1 <= j <= n:
                    covered.add((i, j))
                    i += sign*dx
                    j += sign*dy
        covered.add(p)
        chosen.append(p)

    for p in initial:
        if p in covered or any(x < 1 or x > n for x in p):
            raise ValueError(f'Illegal initial site {p}')
        add(p)
    for y,x in product(range(1,n+1),repeat=2):
        if (x,y) not in covered:
            add((x,y))
    return chosen


def chain(n, start=()):
    if n < 1:
        raise ValueError('The side must be positive')
    result = []
    for side in (n, 2*n, 4*n):
        dots = extend(side, start)
        result.append(dots)
        start = [(2*x,2*y) for x,y in dots]
    return result


def example():
    """The example on page 1. The six sites outside the main diagonal."""
    start = [(x,y) for x,y in product(range(1,4),repeat=2) if x != y]
    return chain(3,start)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('n', type=int, nargs='?', help='Starting side. Omit for the example in the paper.')
    ap.add_argument('--from-file', type=Path, help='A legal initial set in column, row order')
    ap.add_argument('--verify', action='store_true', help='Recheck the three placements with determinants')
    args = ap.parse_args()
    if args.n is None:
        if args.from_file:
            ap.error('Supply n with --from-file')
        n, sets = 3, example()
    else:
        n = args.n
        sets = chain(n, read(args.from_file) if args.from_file else [])
    for k,dots in enumerate(sets):
        side = (2**k)*n
        if args.verify and assess(dots,side):
            raise ValueError('An unblocked site remains')
        ok = 36*len(dots) <= 61*side
        print(f'Side {side} has {len(dots)} dots. 36 × {len(dots)} ≤ 61 × {side} is {ok}.')
        print(' '.join(f'({x},{y})' for x,y in dots))
    p,q,r = map(len, sets)
    if 8*p+8*q+3*r > 61*n:
        raise ValueError('The bound failed')
    print(f'8 × {p} + 8 × {q} + 3 × {r} = {8*p+8*q+3*r} ≤ {61*n}.')
