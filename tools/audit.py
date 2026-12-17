"""Read-only structural checks on the complete set of stored results."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.verify_run import ROOT, verify
from tools.verify_census import census_index, verify_census
from tools.symmetric import audit as symmetry_check
from tools.board_data import inputs, update


def main():
    for n, k in [(13, 9), (13, 10), (13, 11), (14, 11)]:
        pairs = verify('pairs', k, n)
        verify('triangles', k, n)
        if k <= 10:
            saved = (ROOT/'results'/f'through-{k}.txt').read_text()
            if list(map(int, re.findall(r'visited (\d+)', saved))) != pairs:
                raise ValueError(f'Depth totals disagree for budget {k}')
    for n in range(15, 33):
        verify('pairs', 11, n)
    for k, row in census_index().items():
        verify_census(k, row, 'pairs')
        if k >= 3:
            verify_census(k, row, 'triangles')
    symmetry_check()
    update(inputs(), check=True)
    print('Stored results are internally consistent. This audit did not rerun the searches.')


if __name__ == '__main__':
    main()
