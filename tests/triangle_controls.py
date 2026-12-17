"""Run the separate triangle program at known positive and negative thresholds."""
import json
from pathlib import Path
import os
from subprocess import run
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import assess

if not __debug__:
    raise SystemExit('Run with Python assertions enabled.')

known = json.loads(Path('tests/known.json').read_text())
for n in range(2, 13 if '--extended' in sys.argv else 11):
    minimum = len(known[str(n)])
    for k in (minimum-1, minimum):
        if n > 10 and k == minimum:
            continue
        args = ['build/triangles', str(n), str(k), os.environ.get('OMP_NUM_THREADS', '2')]
        p = run(args, capture_output=True, text=True)
        if k == minimum:
            assert p.returncode == 1, (n, k, p.stderr)
            candidates = [line for line in p.stdout.splitlines() if line.startswith('witness ')]
            assert candidates
            for line in candidates:
                points = [tuple(map(int, pair.split(','))) for pair in line.split()[1:]]
                assert len(points) == minimum and not assess(points, n), (n, k, line)
        else:
            assert p.returncode == 0, (n, k, p.stderr)
            ids = [int(line.split(',')[0]) for line in p.stdout.splitlines()]
            assert sorted(ids) == list(range(512)), (n, k)
print('Both triangle decisions match known values through side 10.')
if '--extended' in sys.argv:
    print('The triangle code also excludes at most nine dots on sides 11 and 12.')
