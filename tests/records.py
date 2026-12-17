"""Negative tests for the safeguards used when a long computation is partitioned."""
import csv
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from copy import deepcopy

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.verify_run import read, result_path, compare

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def fails(fn, message):
    try:
        fn()
    except ValueError as exc:
        assert message in str(exc), exc
        return
    raise AssertionError(f'A damaged file passed a check for {message}')


with TemporaryDirectory() as tmp:
    path = Path(tmp)/'sample.csv'
    expected = read('pairs', 9, result_path('pairs', 9), stored=True)
    original = [expected[i] for i in range(4)]

    def parse(rows, stored=False):
        with path.open('w', newline='') as out:
            csv.writer(out).writerows(rows)
        return read('pairs', 9, path, 0, 4, stored=stored)

    compare(expected, parse(original[::-1]))
    fails(lambda: parse(original[1:]), 'missing')
    fails(lambda: parse(original+[original[0]]), 'repeated')
    fails(lambda: parse(original, True), 'column names')
    fails(lambda: parse([[]]), 'missing data')
    for pos, new, msg in [(0, '4', 'invalid'), (1, '1', 'calculated pair'),
                          (2, '02', 'nonnegative'), (3, '2', 'initial'),
                          (4, '-6', 'nonnegative'), (4, '168', 'too many'),
                          (-2, '1', 'terminal'), (-1, 'witness 7:7', 'candidate'),
                          (-1, 'partial', 'completed search')]:
        damaged = deepcopy(original)
        damaged[0][pos] = new
        fails(lambda: parse(damaged), msg)
    changed = deepcopy(original)
    changed[0][-3] = str(int(changed[0][-3])+1)
    fails(lambda: compare(expected, parse(changed)), 'differs')

    # Path totals in a census must match the number of coordinate records.
    with path.open('w', newline='') as out:
        csv.writer(out).writerow([0, 0, 1, 1, 1])
    fails(lambda: read('pairs', 2, path, 0, 1, allowance=156, paths={}), 'inconsistent totals')

print('Missing, duplicated, altered, incomplete and positive records rejected as expected.')
