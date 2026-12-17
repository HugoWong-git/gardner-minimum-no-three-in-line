#!/usr/bin/env python3
"""Seven and eight dots. Exact, finite parts of the large-board proof.

All direction intersections are taken over the rationals. There is no
assumption about a maximum search box for the original set of dots.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm

SHORT = ((1, 0), (0, 1), (1, 1), (1, -1),
         (2, 1), (2, -1), (1, 2), (1, -2))
Q = ((0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2))
TOP = {7: Fraction(16), 8: Fraction(64, 3)}
CORRECTION = {7: (87, 87, 88, 87, 86, 87, 87, 88, 88, 87, 86, 86),
              8: (444, 448, 446, 444, 436, 440)*2}
LABELS = 'ABCDEFGHIJKLMNOP'


def require(ok, detail):
    if not ok:
        raise ValueError(str(detail))


def target(n, k):
    p, q = TOP[k].as_integer_ratio()
    val, rem = divmod(p*n-CORRECTION[k][n % 12], q)
    require(rem == 0, (k, n, rem))
    return val


def legal(s):
    return all((u-x)*(b-y) != (v-y)*(a-x)
               for (x, y), (u, v), (a, b) in combinations(s, 3))


def height(p, q):
    x, y = abs(p[0]-q[0]), abs(p[1]-q[1])
    if isinstance(x, Fraction) or isinstance(y, Fraction):
        d = lcm(x.denominator, y.denominator)
        x, y = int(d*x), int(d*y)
    return max(x, y)//gcd(x, y)


def score(s):
    return sum(Fraction(1, height(a, b)) for a, b in combinations(s, 2))


def normal(s):
    """Clear denominators and remove translation, scale and square symmetries."""
    den = lcm(*(z.denominator for p in s for z in p))
    left, bottom = (min(p[i] for p in s) for i in (0, 1))
    r = [(int((x-left)*den), int((y-bottom)*den)) for x, y in s]
    d = gcd(*(z for p in r for z in p))
    r = [(x//d, y//d) for x, y in r]
    w, h = (max(p[i] for p in r) for i in (0, 1))
    variants = []
    for dx, dy, swap in product((0, 1), repeat=3):
        pts = ((w-x if dx else x, h-y if dy else y) for x, y in r)
        variants.append(tuple(sorted((y, x) if swap else (x, y) for x, y in pts)))
    return min(variants)


def equation(p, q):
    x, y = p
    a, b = q[1]-y, x-q[0]
    d = gcd(a, b)
    if a < 0 or (a == 0 and b < 0):
        d = -d
    return a//d, b//d, (a*x+b*y)//d


def cross(l1, l2):
    a, b, c = l1
    d, e, f = l2
    det = a*e-b*d
    if det:
        return Fraction(c*e-b*f, det), Fraction(a*f-c*d, det)
    return None


def candidates(s, limit, pairs=None):
    """A new dot has at most 'limit' long pairs and at least two short ones."""
    require(0 <= limit <= len(s)-2, (limit, s))
    lines = {}
    for x, y in s:
        lines[x, y] = [(v, -u, x*v-y*u) for u, v in SHORT
                       if all((x, y) == p or (p[0]-x)*v != (p[1]-y)*u for p in s)]
    if pairs is None:
        # Among any limit+2 old dots at least two have short lines to the new dot.
        pairs = combinations(s[:limit+2], 2)
    pool = set()
    for p, q in pairs:
        for lhs, rhs in product(lines[p], lines[q]):
            z = cross(lhs, rhs)
            if z is not None and z not in s:
                pool.add(z)
    return sorted(z for z in pool if sum(height(p, z) > 2 for p in s) <= limit
                  and legal(s+(z,)))


def dist2(p, q):
    return (p[0]-q[0])**2+(p[1]-q[1])**2


def diameter(v):
    base = ((0, 0), v)
    d = dist2(*base)
    possible = [z for z in candidates(base, 0) if all(dist2(z, p) <= d for p in base)]
    edges = {(a, b) for a, b in combinations(range(len(possible)), 2)
             if height(possible[a], possible[b]) <= 2 and dist2(possible[a], possible[b]) <= d
             and legal(base+(possible[a], possible[b]))}
    triangles = [t for t in combinations(range(len(possible)), 3)
                 if all(e in edges for e in combinations(t, 2))]
    valid = [t for t in triangles if legal([possible[j] for j in t])]
    sets = {normal(base+tuple(possible[j] for j in t)) for t in valid}
    return possible, edges, triangles, valid, sets


def format_pts(s):
    return ' '.join(f'({x},{y})' for x, y in s)


def small_tables():
    print('Five dots with all pair heights at most two')
    sets = set()
    for v in [(1, 0), (1, 1), (2, 1)]:
        corners, pairs, tri, valid, classes = diameter(v)
        sets.update(classes)
        print('Diameter', v, 'sites, edges, triangles, valid triples, shapes',
              len(corners), len(pairs), len(tri), len(valid), len(classes))
        print('Sites', format_pts(corners))
        print('Edges', ' '.join(LABELS[a]+LABELS[b] for a, b in sorted(pairs)))
        print('Valid', ' '.join(''.join(LABELS[i] for i in t) for t in valid))
    require(len(sets) == 8, sets)
    print('Five-dot shapes followed by the possible extra dots')
    for s in sorted(sets):
        # One of two disjoint pairs necessarily has both connections short.
        more = candidates(s, 1, [s[:2], s[2:4]])
        require(all(not legal(s+(p, q)) for p, q in combinations(more, 2)), s)
        print(format_pts(s), '|', format_pts(more))
    return sets


def counts(s):
    """Number of main pairs, total long pairs, largest long degree."""
    degree = Counter()
    main = 0
    for p, q in combinations(s, 2):
        r = height(p, q)
        if r > 2:
            degree[p] += 1
            degree[q] += 1
        if r == 1:
            main += 1
    return main, sum(degree.values())//2, max(degree.values(), default=0)


def grow(s, bound, need):
    main, long, maxdeg = counts(s)
    cap = min(bound-long, len(s)-max(0, need-main))
    if cap < maxdeg:
        return
    for p in candidates(s, cap):
        a, b, d = counts(s+(p,))
        if a >= need and b <= bound and b-long == d:
            yield normal(s+(p,))


def near_maximum():
    print('Seven-dot reduction')
    cases = {normal(((0, 0), d)) for d in SHORT}
    print('2 dots', len(cases), 'shapes')
    for bound, need in [(0, 0), (0, 0), (1, 4), (2, 8), (4, 12)]:
        cases = {t for s in cases for t in grow(s, bound, need)}
        require(cases, (bound, need))
        print(len(next(iter(cases))), 'dots', len(cases), 'shapes')
    for s in sorted(cases):
        print(format_pts(s), 'score', score(s))
    require({s for s in cases if score(s) > Fraction(47, 3)} == {normal(Q[:7])}, cases)
    return cases


def setup(k):
    s = Q[:k]
    require(legal(s) and score(s) == TOP[k], (s, score(s)))
    lines = sorted(equation(p, q) for p, q in combinations(s, 2))
    require(len(set(lines)) == k*(k-1)//2, lines)
    sites = defaultdict(set)
    for a, b in combinations(lines, 2):
        p = cross(a, b)
        if p is not None and p not in s and all(z.denominator == 1 for z in p):
            sites[p].update((a, b))
    return lines, sites


def covered(k, n, i, j, lines, loss):
    """Coverage for spacing one and offset (i,j) in the central box."""
    require(n >= 256 and max(abs(i), abs(j)) <= 6, (k, n, i, j))
    x, y = (n-1)//2+i, (n-1)//2+j
    total = -k*(k-2)-loss
    for a, b, h in lines:
        c = h+a*x+b*y
        if not a*b:
            total += n
        elif a == 1 and abs(b) == 1:
            total += n-abs(c-(n-1 if b == 1 else 0))
        else:
            r = max(abs(a), abs(b))
            require(min(abs(a), abs(b)) == 1, (a, b))
            residue = c*(a if abs(a) == 1 else b) % r
            total += (n+r-1-residue)//r
    return total


def winners(k):
    lines, intersections = setup(k)
    count = Counter(map(len, intersections.values()))
    loss = sum(len(family)-1 for family in intersections.values())
    radius = max(abs(z-Fraction(3, 2)) for p in intersections for z in p)
    require((loss, radius) == (45 if k == 7 else 88, Fraction(15, 2)), (loss, radius))
    print(k, 'dots. Lines as (a,b,c) for ax+by=c')
    print(' '.join(f'({a},{b},{c})' for a, b, c in lines))
    print('Off-dot lattice intersections by multiplicity', dict(sorted(count.items())),
          'loss', loss, 'radius', radius)
    best = {}
    # Over 12 sides the chosen origin moves by 6 along each axis,
    # preserving residues for both heights 2 and 3.
    for r in range(12):
        n = 300+r
        scores = {(i, j): covered(k, n, i, j, lines, loss)
                  for i, j in product(range(-6, 7), repeat=2)}
        goal = target(n, k)
        require(max(scores.values()) == goal, (k, n, max(scores.values()), goal))
        best[r] = [p for p in scores if scores[p] == goal]
        print(n, 'maximum', goal, 'offsets', format_pts(best[r]))
    return best


def main():
    small_tables()
    near_maximum()
    for k in (7, 8):
        winners(k)


if __name__ == '__main__':
    main()
