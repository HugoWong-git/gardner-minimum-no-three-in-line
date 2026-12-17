"""Check every dash, directional test and witness in the hand proof of F(13) and F(14)."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Enable Python assertions to run the proof checks.')
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import aligned, assess, read


def images(a, b):
    return {(i*x, j*y) for i, j in product((-1, 1), repeat=2)
            for x, y in ((a, b), (b, a))}


def slopes(q, s):
    return {Fraction(y-q[1], x-q[0]) if x != q[0] else None for x, y in s}


def check(cell, points, illegal):
    triple = any(aligned(*t) for t in combinations(points, 3))
    assert (cell == '–') == triple == illegal, (cell, points)
    if illegal:
        return 0
    assert len(cell) == 2
    q = tuple(map(int, cell))
    assert q not in points and max(q) <= 6
    assert len(slopes(q, points)) == len(points)
    assert not any(aligned(q, p, v) for p, v in combinations(points, 2))
    return 1


def table(md, header, columns):
    lines = md[md.index(header):].split('\n\n')[0].splitlines()
    assert lines[0] == '| '+columns+' |'
    return [[c.strip() for c in line.split('|')[1:-1]] for line in lines[2:]]


def open_sites():
    md = Path('docs/Symmetry.md').read_text()
    small = table(md, '| r ∖ s |', 'r ∖ s | 1 | 2 | 3 | 4 | 5 | 6')
    assert len(small) == 6
    total = 0
    for r, (lab, *cells) in enumerate(small, 1):
        assert lab == str(r) and len(cells) == 6
        for s, value in enumerate(cells, 1):
            total += check(value, images(r, 0) | images(s, s), r in (s, 2*s))
    assert total == 27
    large = table(md, '| ab |', 'ab | '+' | '.join(f'{m}{v}' for m in 'AS' for v in range(1, 7)))
    labels = [(a, b) for a in range(2, 7) for b in range(1, a)]
    assert len(large) == len(labels)
    counts = [0, 0]
    for (a, b), (lab, *cells) in zip(labels, large):
        assert lab == f'{a}{b}' and len(cells) == 12 and set(cells) != {'–'}
        d = a*a+b*b
        g = images(a, b)
        for k, c in enumerate(cells):
            r = k%6+1
            if k < 6:
                forbidden = (a, b, a+b, a-b, Fraction(d, a+b), Fraction(d, a-b))
                extra = images(r, 0)
            else:
                forbidden = (a, b, Fraction(a+b, 2), Fraction(a-b, 2), Fraction(d, 2*a), Fraction(d, 2*b))
                extra = images(r, r)
            counts[k//6] += check(c, g | extra, r in forbidden)
    assert counts == [38, 48]


def constructions():
    a = images(6, 6) | images(5, 0) | images(4, 2)
    b = images(13, 13) | images(9, 5)
    for n, dots, name in [(13, a, 'full-13'), (14, b, 'fourteen')]:
        raw = read(Path('examples', name+'.txt'))
        assert not assess(raw, n)
        expected = {(2*x-n-1, 2*y-n-1) for x, y in raw}
        factor = 2 if n == 13 else 1
        assert {(factor*x, factor*y) for x, y in dots} == expected
    slopes5 = {6, 2, Fraction(4, 3), 1, Fraction(4, 7), Fraction(6, 11), Fraction(2, 9)}
    assert slopes((5, 0), a-{(5, 0)}) == {0} | slopes5 | {-x for x in slopes5}
    for q in [(1, 3), (3, 5)]:
        assert aligned(q, (-4, -2), (2, 4))
    assert aligned((1, 5), (2, 4), (4, 2))
    assert aligned((7, 1), (13, 13), (9, 5))
    assert aligned((11, 1), (-13, 13), (-5, 9))
    for small, big in combinations(range(1, 14, 2), 2):
        g = images(big, small)
        blocked = sum(any(aligned((x, x), p, v) for p, v in combinations(g, 2))
                      for x in range(-13, 14, 2))
        assert blocked <= 10


if __name__ == '__main__':
    open_sites()
    constructions()
    print('All 216 cells in the symmetry proof and both constructions passed.')
