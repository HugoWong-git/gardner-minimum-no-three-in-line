#!/usr/bin/env python3
"""Check all sites in the three-grid demonstration without using a line walker."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from check_grid import aligned
from doubling import chain, example

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def check(page, expected=None):
    entries = page.evaluate('chain')
    counts = []
    n = int(page.input_value('#side'))
    qualified = 0
    last = []
    for k, entry in enumerate(entries):
        m, dots, cells = (entry[key] for key in ['m', 'dots', 'cells'])
        assert len(cells) == m*m and m == n*(2**k)
        assert dots[:len(last)] == [[2*x, 2*y, gen] for x, y, gen in last]
        assert all(z == k for _, _, z in dots[len(last):])
        last = dots.copy()
        pts = [(x, y) for x, y, stage in dots]
        if expected:
            assert pts == expected[k]
        assert len(set(pts)) == len(pts)
        assert not any(aligned(*triple) for triple in combinations(pts, 3))
        card = page.locator('figure').nth(k)
        assert card.locator('circle').count() == len(pts)
        assert card.locator('h2').inner_text() == f'{m} × {m}'
        assert (36*len(dots) <= 61*m) == bool(card.locator('.good').count())
        qualified += 36*len(dots) <= 61*m
        seen = set()
        for j, cell in enumerate(cells):
            pt = (j%m+1, j//m+1)
            if 'dot' in cell:
                assert pts[cell['dot']] == pt
                seen.add(cell['dot'])
            else:
                a, b = cell['pair']
                assert a != b and pt not in pts and aligned(pts[a], pts[b], pt)
        assert len(seen) == len(pts)
        counts.append(len(pts))
    assert qualified > 0
    p, q, r = counts
    assert 8*p + 8*q + 3*r <= 61*n
    assert page.inner_text('#sum') == f'8 × {p} + 8 × {q} + 3 × {r} = {8*p+8*q+3*r} ≤ {61*n}'
    return sum(len(entry['cells']) for entry in entries)


def test(page):
    errors, urls = [], []
    page.on('pageerror', lambda e: errors.append(str(e)))
    page.on('request', lambda request: urls.append(request.url))
    page.goto((ROOT/'doubling.html').as_uri())
    count = check(page, example())
    first = page.locator('.grid').first
    first.focus()
    page.keyboard.press('Enter')
    assert '(1, 1) is blocked' in page.inner_text('#site')
    page.keyboard.press('ArrowDown')
    assert '(1, 2) → (2, 4) → (4, 8)' in page.inner_text('#site')
    assert page.locator('.marks circle').count() == 3
    first.click()
    assert '(2, 2) is blocked' in page.inner_text('#site')
    for n in range(1, 13):
        page.select_option('#side', str(n))
        count += check(page, chain(n))
        page.click('#shuffle')
        count += check(page)
    page.click('#rows')
    count += check(page, chain(12))
    page.click('#example')
    count += check(page, example())
    for w in (320, 375, 674, 768, 1080):
        page.set_viewport_size({'width': w, 'height': 800})
        assert page.evaluate('document.documentElement.scrollWidth') <= w
        first.click()
        assert '(2, 2) is blocked' in page.inner_text('#site')
    assert not errors, errors
    assert urls and all(url.startswith('file:') for url in urls), urls
    print('Verified', count, 'sites in the offline three-grid demonstration.')


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--browser', help='Path to Chromium')
    args = ap.parse_args()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=args.browser, args=['--disable-gpu'])
        test(browser.new_page(offline=True))
        browser.close()
