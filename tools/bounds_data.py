"""Embed counts and prime intervals in the offline explanation of the proof."""
import argparse
import json
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_grid import read
from tools.prime_cover import choose, verify


def calculate():
    starts = Counter(max(p) for p in read(ROOT/'results/all-sides.txt'))
    if max(starts) > 40000 or min(starts) < 1 or max(starts.values()) > 4:
        raise ValueError('Invalid square size or edge count')
    steps = ''.join(str(starts[i]) for i in range(1, 40001))
    k = 0
    for i, digit in enumerate(steps, 1):
        k += int(digit)
        if i >= 3 and 5*k > 8*i:
            raise ValueError(f'Invalid prefix count at side {i}')
    if k != 51628:
        raise ValueError('Unexpected count for the last square')
    primes = list(choose())
    verify(primes)
    examples = {n: len(dots) for n, dots in json.loads((ROOT/'tests/known.json').read_text()).items()}
    for n, name in [(13, 'twelve'), (14, 'fourteen')]:
        examples[str(n)] = len(read(ROOT/'examples'/f'{name}.txt'))
    for n in range(32, 101):
        examples[str(n)] = len(read(ROOT/'results/constructions'/f'{n}.txt'))
    return dict(steps=steps, primes=primes, examples=examples)


def update(check):
    file = ROOT/'bounds.html'
    original = file.read_text(encoding='utf-8')
    tag = '<script id="proof-data" type="application/json">'
    before, rest = original.split(tag)
    _, after = rest.split('</script>', 1)
    data = json.dumps(calculate(), separators=(',', ':'))
    result = before+tag+data+'</script>'+after
    if check:
        if result != original:
            raise ValueError('The proof guide has different values from the saved results')
        print('The offline proof guide agrees with the counts, examples and prime list.')
    else:
        file.write_text(result, encoding='utf-8')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true', help='Report any difference without writing')
    update(ap.parse_args().check)
