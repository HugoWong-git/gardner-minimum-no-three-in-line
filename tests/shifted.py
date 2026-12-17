"""Independent checks of the two-strip construction and four line weights."""
from argparse import ArgumentParser
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from check_grid import aligned, assess
from shifted import construct, score, seed, validate_prime

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def directions(pts):
    """At each dot, all primitive directions to later dots must be distinct."""
    assert len(pts) == len(set(pts))
    for i, (x, y) in enumerate(pts):
        seen = set()
        for a, b in pts[i+1:]:
            dx, dy = a-x, b-y
            step = gcd(dx, dy)
            if dx < 0 or (dx == 0 and dy < 0):
                step = -step
            key = dx//step, dy//step
            assert key not in seen
            seen.add(key)


def reference(p, t):
    """Independent parametrization by uw = t. No modular inverse needed."""
    def label(u):
        # Unique lift in the centered interval that is divisible by three.
        values = [k for k in (-2, -1, 0, 1) if
                  -3*p < 2*(u+k*p) < 3*p and (u+k*p) % 3 == 0]
        assert len(values) == 1
        return values[0]
    pts = set()
    for u, w in product(range(1, p), repeat=2):
        if (u*w) % p != t:
            continue
        a, b = label(u), label(w)
        ordinary = (-1, 0)
        cut = None
        if a in ordinary and b in ordinary:
            cut = (int(a == -1), int(b == 0))
        if a not in ordinary and b not in ordinary:
            cut = (int(a == 1), int(b == -2))
        for i, j in product(range(2), repeat=2):
            if (i, j) != cut:
                pts.add((1+u+3*p*i, p+2*((w+b*p)//3+p*j)))
    return pts


def check_seeds(p):
    total = 0
    boards = []
    for c in range(1, p):
        dots = seed(p, c)
        assert set(dots) == reference(p, 3*c % p)
        assert all((1 <= x <= p or 3*p < x <= 4*p) and
                   1 <= y <= 4*p and y % 2 for x, y in dots)
        directions(dots)
        if p <= 13:
            assert not any(aligned(*triple) for triple in combinations(dots, 3))
        total += len(dots)
        boards.append(dots)
    b = sum((u+p) % 3 == 0 for u in range(1, p))
    assert total == 4*(p-1)**2 - b*b - (p-1-b)**2
    assert 9*total >= 31*(p-1)**2
    for extra in (0, 2, 24, 50):
        big = 4*p+extra
        blocks = (big+27)//28
        values = [score(p, blocks, pts) for pts in boards]
        assert sum(values) >= (p-1)*(528*(p-1)-87-4*extra)*blocks
    return p-1


def check_transfer(p, n):
    c, initial, first, transferred, second = construct(p,n)
    m = n-n%2
    big = max(m,4*p)
    v = big-4*p
    b = (big+27)//28
    seed_all = reference(p, 3*c % p)
    assert set(initial) == {(x,y) for x,y in seed_all if max(x,y) <= m}
    assert set(initial) <= set(first)
    assert not assess(first, n) and not assess(second, n)
    left = [(x,y) for x,y in first if max(x,y) <= m]
    right = [(x,y) for x,y in second if max(x,y) <= m]
    if m != n:
        assert not assess(left,m) and not assess(right,m)
        assert len(first)-len(left) <= 4 and len(second)-len(right) <= 4
    band = {(x,y) for x,y in left if p < x <= p+min(2*p,m//2)}
    assert set(transferred) == {(2*(x-p), y) for x, y in band}
    assert set(transferred) <= set(right)
    odd = {pt for pt in band if pt[1] % 2}
    e = len(band)-len(odd)
    mono = sum((x+y) % 2 == 0 for x,y in right)
    def weight(y):
        return max(r*abs(y-14*b)-r*(r+3)*b for r in range(6))
    value = (152*b*len(seed_all)-sum(weight(y) for x,y in seed_all)
             +2*sum(weight(y) for y in range(1,4*p,2)))
    assert value == score(p,b,seed_all)
    assert value >= (528*(p-1)-87-4*v)*b
    assert len(left) <= m+v+len(band)
    assert mono >= 2*e+len(right)-2*m
    assert 76*b*mono+sum(weight(y) for x,y in right if (x+y)%2) <= 3360*b*b
    assert sum(152*b-weight(y) for x,y in odd)+value <= 152*b*big+304*b*(big-m)
    assert 76*b*(2*len(left)+len(right))+value <= 76*b*(6*big+2*v)+3360*b*b
    assert 19*min(len(left),len(right)) <= 37*big+24*v+312
    assert 19*min(len(first),len(second)) <= 37*max(4*p,n)+24*max(0,n-4*p)+400
    if n == 4*p and p in (7,13):
        sizes = (c, len(initial), len(first), len(transferred), len(second), len(odd), mono)
        assert sizes == {7:(2,22,42,15,45,2,23), 13:(2,44,81,33,75,5,45)}[p]


def weights():
    # Linear interpolation on the quarter square, with coordinates doubled.
    a = (0,0,0,1,3,6,10,15)
    b = (22,22,21,20,18,16,14,12,10,7,4,0,0,0,0)
    def pay(table, x):
        q, r = divmod(abs(x), 2)
        return table[q]+table[q+r]
    for x, y in product(range(15), repeat=2):
        if (x-y) % 2 == 0:
            assert pay(a,x)+pay(a,y)+pay(b,x+y)+pay(b,x-y) >= 76
    # The minimum table includes centers of the small squares.
    for r,row in enumerate(((44,43,40,38,38,38,38,38), (44,42,39,38,38,38,38))):
        for x,target in zip(range(r,15,2),row):
            assert min(pay(a,x)+pay(a,y)+pay(b,x+y)+pay(b,x-y)
                       for y in range(r,x+1,2)) == 2*target
    for t in range(2, 50, 2):
        def axis(x):
            return sum(max(0,abs(x)-k*t) for k in range(2,7))
        def diagonal(x):
            return 4*max(0,11*t-abs(x))-sum(max(0,k*t-abs(x)) for k in (10,8,3,1))
        assert all(axis(k*t) == v*t for k,v in enumerate(a))
        assert all(diagonal(k*t) == v*t for k,v in enumerate(b))
        assert sum(axis(i-7*t) for i in range(1,14*t+1)) == 55*t*t
        assert sum(diagonal(h) for h in range(-14*t,14*t+1,2)) == 155*t*t


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--extended', action='store_true')
    args = ap.parse_args()
    limit = 101 if args.extended else 31
    primes = [p for p in range(5,limit+1) if all(p % d for d in range(2,isqrt(p)+1))]
    for p in (-1,0,1,2,3,4,9,15,25,91):
        try:
            validate_prime(p)
        except ValueError:
            continue
        raise AssertionError('Not a prime above three')
    count = sum(check_seeds(p) for p in primes)
    weights()
    completed = 0
    for p in (5,7,11,13):
        for side in (2*p, 4*p-2, 4*p, 4*p+3) if args.extended else (4*p,):
            check_transfer(p,side)
            completed += 2
    for side in (0,1,13):
        try:
            construct(7,side)
        except ValueError:
            continue
        raise AssertionError('Side too short')
    print('Verified', count, 'seeds through prime', limit, 'and', completed, 'completions.')
