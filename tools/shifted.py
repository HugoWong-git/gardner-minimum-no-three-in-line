#!/usr/bin/env python3
"""A cap in two outer strips, followed by two completions on the same square.

All returned points use 1-based column and row numbers. Internally the
hyperbola uses representatives 1,...,p-1 on x and centered residues on y.
"""
from argparse import ArgumentParser
from itertools import product
from math import isqrt

from doubling import extend


def validate_prime(p):
    if p < 5 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError('Choose a prime p of at least 5.')


def omit(u, w, p):
    """The corner (i,j) to delete, or None. Here w = 3c/u modulo p."""
    plus = (w-u) % 3 == 0
    minus = (p-w-u) % 3 == 0
    if not (plus or minus):
        return None
    if not (plus and minus):
        # Choose the middle intercept of the conflicting diagonal,
        # taking the farther row of the two for the weighted count.
        return (int(u % 3 != 0), int(w % 3 == 0))
    # Both residues belong to the class -p modulo 3. For the opposite
    # halves the offending sign has the extreme intercept chosen here.
    return (int(2*u < p), int(2*w > p))


def seed(p, c):
    """Lift xy = c mod p to four sites per residue and delete marked corners."""
    validate_prime(p)
    if not 1 <= c < p:
        raise ValueError('The level c must lie between 1 and p-1.')
    dots = []
    h = p//2
    for u in range(1,p):
        v = c*pow(u, -1, p) % p
        w = 3*v % p
        v = (v+h) % p - h
        cut = omit(u, w, p)
        for i,j in product(range(2), repeat=2):
            if (i,j) != cut:
                dots.append((u+3*p*i+1, 2*(v+h+p*j)+1))
    return dots


def score(p, b, dots):
    """Value of a full seed before clipping, in the units of FarRows.v."""
    def weight(y):
        return sum(max(0, abs(y-14*b)-2*b*k) for k in range(2, 7))
    return (sum(152*b-weight(y) for x, y in dots) +
            2*sum(weight(y) for y in range(1, 4*p+1, 2)))


def select(p, side=None):
    """Choose the highest-scoring level. Ties use the least c."""
    validate_prime(p)
    n = 4*p if side is None else side
    if n < 2*p:
        raise ValueError('Side must be at least twice the prime.')
    even = n-n%2
    big = max(4*p, even)
    b = (big+27)//28
    candidates = ((c, seed(p, c)) for c in range(1, p))
    c, dots = max(candidates, key=lambda choice: score(p, b, choice[1]))
    if score(p, b, dots) < (528*(p-1)-87-4*(big-4*p))*b:
        raise ArithmeticError('No qualifying level found.')
    return c, dots


def construct(p, side=None):
    """Construct both completions. Use the even prefix for an odd side."""
    n = 4*p if side is None else side
    c, full = select(p, n)
    even = n-n%2
    initial = [(x,y) for x,y in full if max(x,y) <= even]
    first = extend(even, initial)
    width = min(even//2, 2*p)
    transferred = [(2*(x-p),y) for x,y in first if p < x <= p+width]
    second = extend(even, transferred)
    if n > even:
        first, second = extend(n, first), extend(n, second)
    return c, initial, first, transferred, second


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('p', type=int, nargs='?', default=7, help='Odd prime greater than 3')
    ap.add_argument('--side', type=int, help='Target side, at least 2p. The default is 4p.')
    ap.add_argument('--verify', action='store_true', help='Check the two completions by determinants')
    ap.add_argument('--points', action='store_true', help='Print the smaller complete set')
    args = ap.parse_args()
    p = args.p
    n = 4*p if args.side is None else args.side
    c,initial,first,transfer,second = construct(p, n)
    print(f'Side {n}, prime {p}, level t = {3*c % p} (c = {c}). Initial dots {len(initial)}. Transferred dots {len(transfer)}.')
    print(f'The two complete sets have {len(first)} and {len(second)} dots.')
    if args.verify:
        from check_grid import assess
        for pts in (first,second):
            if assess(pts,n):
                raise ArithmeticError('Incomplete placement.')
        print('Verified every triple and every empty site on both boards.')
    if args.points:
        for x,y in min((first,second),key=len):
            print(x,y)
