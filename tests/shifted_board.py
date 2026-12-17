#!/usr/bin/env python3
"""Compare the offline two-grid experiment with the algorithm in the note."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from check_grid import aligned, assess
from shifted import construct

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def check_state(page, expected, full):
    c, seed, a, transfer, b = expected
    obj = page.evaluate('state')
    p, n = obj['p'], obj['n']
    assert obj['initial']['t'] == 3*c % p
    assert list(map(tuple, obj['initial']['dots'])) == seed
    assert list(map(tuple, obj['transfer'])) == transfer
    assert [(2*(x-p), y) for x, y in obj['band']] == transfer
    for tag, start, points in [('A', seed, a), ('B', transfer, b if full else transfer)]:
        entry = obj[tag]
        assert entry['n'] == n and len(entry['cells']) == n*n
        assert list(map(tuple,entry['dots'])) == points and entry['start'] == len(start)
        assert page.locator(f'#{tag} .dot').count() == len(points)
        assert page.inner_text('#count'+tag) == str(len(points))+' dots'
        assert len(set(points)) == len(points)
        assert not any(aligned(*t) for t in combinations(points,3))
        open_cells, indices = set(), set()
        for j, cell in enumerate(entry['cells']):
            site = (j % n+1, j // n+1)
            if cell is None:
                open_cells.add(site)
            elif 'dot' in cell:
                assert site == points[cell['dot']]
                indices.add(cell['dot'])
            else:
                i,k = cell['pair']
                assert i != k and site not in points and aligned(points[i], points[k], site)
        assert len(indices) == len(points)
        if not full and tag == 'B':
            assert sorted(open_cells) == sorted(assess(points,n))
        else:
            assert not open_cells
    if full:
        assert str(min(len(a), len(b)))+' dots' in page.inner_text('#winner')
    return 2*n*n


def test(page, images):
    errors, requests = [], []
    page.on('pageerror',lambda err: errors.append(str(err)))
    page.on('request',lambda req: requests.append(req.url))
    page.goto((ROOT/'shifted.html').as_uri())
    page.set_default_timeout(9000)
    if images:
        images.mkdir(parents=True, exist_ok=True)
        page.screenshot(path=images/'two-grids.png',full_page=True)
    assert not errors,errors
    assert 'Row ' in page.inner_text('#site') and 'odd' in page.inner_text('#site')
    count = 0
    for p in (5,7,11,13):
        page.select_option('#prime',str(p))
        for n in (4*p-2,4*p,4*p+2):
            page.select_option('#side',str(n))
            reference = construct(p,n)
            count += check_state(page,reference,True)
            page.click('#show')
            count += check_state(page,reference,False)
            page.click('#show')
    page.click('#example')
    assert page.input_value('#side') == '28'
    msg = page.inner_text('#site')
    page.click('#next')
    assert page.inner_text('#site') != msg
    page.click('#prev')
    assert page.inner_text('#site') == msg
    for w in (320,375,665,768,1100):
        page.set_viewport_size({'width': w,'height': 800})
        assert page.evaluate('document.documentElement.scrollWidth') <= w
        if w == 375 and images:
            page.screenshot(path=images/'two-grids-mobile.png',full_page=True)
        for name in ['A','B']:
            grid = page.locator('#'+name)
            grid.scroll_into_view_if_needed()
            dim = grid.bounding_box()['width']*16/400
            grid.click(position={'x':dim,'y':dim})
            assert '(1, 1)' in page.inner_text('#site')
            grid.press('ArrowRight')
            assert '(2, 1)' in page.inner_text('#site')
        page.click('#next')
    assert not errors,errors
    assert requests and all(r.startswith('file:') for r in requests),requests
    print(f'Checked {count:,} sites over 12 grid choices with and without the second completion.')


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--browser',help='Path to Chromium')
    ap.add_argument('--screenshots',type=Path)
    args = ap.parse_args()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=args.browser,args=['--disable-gpu'])
        test(browser.new_page(offline=True,viewport={'width':1120,'height':950}),args.screenshots)
        browser.close()
