"""Optional decision tests with a local MiniSat executable, independent of C++."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit('Run with Python assertions enabled.')
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.export_cnf import emit, decode
from tools.check_grid import assess, read

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--extended', action='store_true',
                    help='Also test side 7 without fixing any dots.')
args = parser.parse_args()
known = json.loads(Path('tests/known.json').read_text())


def check(n, k, expected, fixed=(), full=False):
    with tempfile.TemporaryDirectory() as tmp:
        code = Path(tmp, 'board.cnf')
        model = Path(tmp, 'board.out')
        with code.open('w') as stream:
            emit(n, k, stream, [(y-1)*n+x for x,y in fixed], full=full)
        rv = subprocess.run([os.environ.get('MINISAT', 'minisat'), str(code), str(model)],
                            stdout=subprocess.DEVNULL, timeout=600 if args.extended else 120)
        assert rv.returncode == (10 if expected else 20), (n, k, rv.returncode)
        if expected:
            pts = decode(model, n)
            assert len(pts) <= k and not assess(pts, n)
            if full:
                assert all((y, x) in pts and (n+1-x, y) in pts for x, y in pts)
        print(n, k, 'symmetric' if full else 'fixed' if fixed else 'free', 'SAT' if expected else 'UNSAT', flush=True)


for size in range(2, 7):
    limit = len(known[str(size)])
    check(size, limit-1, False)
    check(size, limit, True)
if args.extended:
    check(7, 8, True)
    check(7, 7, False)
for size in range(7, 13):
    p = known[str(size)]
    check(size, len(p), True, p)
check(13, 12, True, read(Path('examples/twelve.txt')))
check(13, 11, False, read(Path('examples/eleven-open.txt')))
check(13, 12, True, read(Path('examples/ten-open.txt')))
check(13, 11, False, read(Path('examples/ten-open.txt')))
check(14, 12, True, read(Path('examples/fourteen.txt')))
check(13, 16, True, read(Path('examples/full-13.txt')))
for n, k in ((13, 16), (14, 12)):
    check(n, k-1, False, full=True)
    check(n, k, True, full=True)
