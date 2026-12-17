"""Small independent checks and negative tests for nested square certificates."""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from check_grid import aligned, assess, read

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def greedy(n):
    """Recompute a small instance by testing determinants only."""
    points = []
    for m in range(1,n+1):
        for a in [(m,y) for y in range(1,m+1)] + [(x,m) for x in range(1,m)]:
            if not any(aligned(a,b,c) for b,c in combinations(points,2)):
                points.append(a)
        assert not assess(points, m)
    return points


def check_file(path, n=40000):
    dots = read(path)
    size = 0
    record = (0,1)
    for m in range(1,n+1):
        while size < len(dots) and max(dots[size]) == m:
            x,y = dots[size]
            assert min(x,y) >= 1
            size += 1
        if m >= 3:
            assert 20*size <= 39*m
            if size*record[1] > record[0]*m:
                record = size,m
    assert size == len(dots)
    if n == 40000:
        assert size <= 57500
    return dots,record


def check(limit, path, error=None):
    proc = subprocess.run([ROOT/'build/prefix_check',str(limit),path], capture_output=True, text=True)
    if error:
        assert proc.returncode != 0 and error in proc.stderr, proc.stderr
    else:
        assert proc.returncode == 0, proc.stderr


def checks(stored):
    # This also exercises non-power-of-two side lengths.
    small = greedy(28)
    assert small == [p for p in stored if max(p) <= 28]
    with TemporaryDirectory(dir=ROOT/'build') as directory:
        path = Path(directory)/'test.txt'
        def write(pts):
            path.write_text(''.join(f'{x} {y}\n' for x,y in pts))
        out = subprocess.run([ROOT/'build/shells','1000'],check=True,capture_output=True)
        path.write_bytes(out.stdout)
        dots, record = check_file(path,1000)
        assert dots == [p for p in stored if max(p)<=1000]
        assert record == (8,5)
        check(1000,path)
        write(reversed(small))
        check(28,path)
        write(small[:4]+[(3,3)])
        check(3,path,'collinear triple')
        write(small[:4]+[(2,1)])
        check(2,path,'Repeated dot')
        write(small[:4])
        check(4,path,'Unblocked site')
        # Complete on side 3, missing the corner prefix on side 2.
        corners = [(1,1),(1,3),(3,1),(3,3)]
        assert not assess(corners,3)
        write(corners)
        check(3,path,'on side 2')
        write(small[:4]+[(0,3)])
        check(3,path,'Out of bounds')


if __name__ == '__main__':
    dots, record = check_file(ROOT/'results/all-sides.txt')
    checks(dots)
    print(f'{len(dots)} saved dots. Checked prefix counts, controls, and first 1,000 squares.')
    print('Maximum dot count divided by side from side 3 is', record)
