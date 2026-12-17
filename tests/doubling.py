"""Independent numerical checks on the hand proof. The general proof is in Coq."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from check_grid import assess,aligned
from doubling import chain,example

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def axis(n,i):
    base = (7,0,3,0)[i%4]
    return 2*n*base+max(0,2*abs(i-2*n)-2*n)


def diag(n,t):
    if t%2:
        return 0
    if t%4:
        return max(0,2*n-abs(t))
    return 6*n-abs(t)-2*max(0,abs(t)-3*n)


def reward(i,j):
    return 3+8*(i%2==j%2==0)+8*(i%4==j%4==0)


def check_weight(n):
    N = 4*n
    A = [axis(n,i) for i in range(1,N+1)]
    B = [diag(n,t) for t in range(-N,N+1)]
    d = n%4
    assert min(A+B) >= 0
    assert sum(A) == 22*n*n
    assert 2*sum(B) == 17*n*n-d*(4-d)-2*(n%2)
    for i,a in enumerate(A,1):
        for j,b in enumerate(A,1):
            assert a+b+B[i+j]+B[N+i-j] >= 2*n*reward(i,j)


def by_area(n, seed):
    taken = list(seed)
    for j,i in product(range(1,n+1),repeat=2):
        if (i,j) not in taken and not any(aligned(a,b,(i,j)) for a,b in combinations(taken,2)):
            taken.append((i,j))
    return taken


def check_chain(n, sets):
    p,q,r = map(len,sets)
    assert 8*p+8*q+3*r <= 61*n
    assert 4*p+3*q+r <= 24*n-2
    assert min(36*p,18*q,9*r) <= 61*n
    for i,s in enumerate(sets):
        side = n*2**i
        start = [(2*x,2*y) for x,y in sets[i-1]] if i else []
        assert set(start) <= set(s)
        if n <= 7:
            assert not assess(s,side)
            if i:
                assert by_area(side,start) == s
    last = sets[2]
    c = Counter(reward(x,y) for x,y in last)
    assert c[19] == p and c[11] == q-p and c[3] == r-q


if __name__ == '__main__':
    demo = example()
    assert list(map(len,demo)) == [6,7,16]
    check_chain(3,demo)
    for n in range(1,81):
        check_weight(n)
        if n <= 18:
            check_chain(n,chain(n))
    print('Checked 19 nested examples and every site inequality for parameters 1 to 80.')
