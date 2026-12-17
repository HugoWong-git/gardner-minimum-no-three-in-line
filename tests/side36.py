#!/usr/bin/env python3
"""Check the printed hand proof, including every slope and representative."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_grid import assess, aligned
from tools.square_sizes import INTERVALS, load, expand, mass

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def points(text):
    return [tuple(map(int,m)) for m in re.findall(r'\((-?\d+),(-?\d+)\)',text)]


def images(a,b):
    return {(i*x,j*y) for i,j in product((1,-1),repeat=2)
            for x,y in ((a,b),(b,a))}


def representative(p):
    return tuple(sorted(map(abs,p),reverse=True))


def check(text):
    text = text.replace('−','-')
    patterns = [tuple(points(line)) for line in text.splitlines()
                if re.match(r'^\| [ABC] \|', line)]
    assert len(set(patterns)) == len(patterns) == 3
    for key in patterns:
        assert mass(key) == 28 and not assess(expand(36,key),36)
    key = patterns[2]
    dots = set().union(*(images(a,b) for a,b in key))
    assert len(dots) == 28

    # Exactly four lists, one for each orbit, each with one vertical line.
    slopes = [line for line in text.splitlines() if line.startswith('**(')]
    assert len(slopes) == 4
    for dot, line in zip(key,slopes):
        p, = points(line)
        assert p == dot
        entries = line.split('&nbsp; ')[1].removesuffix('.').split(', ')
        assert entries[-1] == '∞' and len(entries) == len(set(entries)) == 27
        x,y = dot
        values = [Fraction(b-y,a-x) for a,b in dots if a!=x]
        assert list(map(Fraction,entries[:-1])) == sorted(set(values))

    residual = set(range(1,36,2))-{abs(x) for x,_ in dots}
    assert sorted(residual) == [1,7,11,19,21,23,25,29,31,33,35]
    diagonals = {abs(x+y) for x,y in dots if x!=y and x!=-y}
    assert diagonals == {6,10,12,16,22,24}
    missing = {(a,b) for b,a in combinations(sorted(residual),2)
               if not {a+b,a-b} & diagonals}
    assert len(missing) == 30

    rows = [line for line in text.splitlines() if line.startswith('| (')]
    assert len(rows) == 14
    for line in rows:
        a,b,v,*hits = points(line)
        assert a in dots and b in dots and a!=b and hits and v[0]>0
        for x,y in [b]+hits:
            t,rem = divmod(x-a[0],v[0])
            assert rem == 0 and a[1]+t*v[1] == y and aligned(a,b,(x,y))
        for point in hits:
            missing.remove(representative(point))
    assert not missing
    return patterns


def check_tables(text, boards):
    summary = [line for line in text.split('## 2.')[0].splitlines()
               if re.match(r'^\| \d+ \|',line)]
    assert len(summary) == 7
    for k,line in zip(range(4,29,4),summary):
        size,side,at_end,total = map(int,line.replace(',','').strip('|').split('|'))
        counts = {n:sum(mass(key)==k for key in row) for n,row in boards.items()}
        assert size==k and side==max(n for n,c in counts.items() if c)
        assert counts[side]==at_end and total==sum(counts.values())
    page = text.split('## 6.')[1]
    table = {}
    for line in page.splitlines():
        if re.match(r'^\| \d+ \|',line):
            amount,sides = line.strip('| ').split(' | ')
            for entry in sides.split(', '):
                span = list(map(int,entry.split('–')))
                for n in range(span[0],span[-1]+1):
                    assert n not in table
                    table[n] = int(amount)
    assert set(table) == set(range(2,37))
    for n,k in table.items():
        if n in (33,35):
            line, = [s for s in page.splitlines() if s.startswith(f'**Side {n}.')]
            dots = expand(n,points(line))
            assert not boards.get(n) and k==len(dots)==32 and not assess(dots,n)
        else:
            assert min(map(mass,boards[n])) == k


if __name__ == '__main__':
    paper = (ROOT/'docs'/'Square-sizes.md').read_text(encoding='utf-8')
    boards = load(INTERVALS)
    assert sorted(boards[36]) == check(paper)
    check_tables(paper,boards)
    print('Side 36 checked. All 108 slopes, all 14 lines, and both size tables agree.')
