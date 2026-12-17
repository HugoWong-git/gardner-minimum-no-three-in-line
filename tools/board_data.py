"""Synchronize the example coordinates embedded in the offline HTML board."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_grid import read
from tools.symmetric import stored
from tools.full_square import read_full
from tools.verify_census import census_index, read_sets

root = Path(__file__).resolve().parents[1]


def inputs():
    examples = {k: read(root/'examples'/f'{k}.txt') for k in
                ('ten-open', 'eleven-open', 'twelve', 'fourteen')}
    examples['best'] = {k: {'holes': row[0], 'boards': read_sets(k, *row)}
                        for k, row in census_index().items()}
    examples['symmetric'] = {n: stored(n)[0] for n in (13, 14)}
    examples['full'] = {n: read_full(n) for n in (13, 14)}
    return examples


def update(data, check=False):
    path = root/'index.html'
    content = path.read_text(encoding='utf-8')
    tag = '<script id="examples" type="application/json">'
    before, rest = content.split(tag)
    _, after = rest.split('</script>', 1)
    result = before+tag+json.dumps(data, separators=(',', ':'))+'</script>'+after
    if check:
        if result != content:
            raise ValueError('The offline board disagrees with the stored examples')
        print('All board examples agree with the census and the coordinate files.')
    else:
        path.write_text(result, encoding='utf-8')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true', help='Report stale data without editing anything')
    update(inputs(), ap.parse_args().check)
