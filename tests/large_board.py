#!/usr/bin/env python3
"""Optional offline-browser checks for every illustrated large square."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.large import FOLDER, boards
from tools.check_grid import aligned

if not __debug__:
    raise SystemExit('Enable Python assertions.')


def test(page, images, data):
    errors, requests = [], []
    page.on('pageerror', lambda err: errors.append(str(err)))
    page.on('request', lambda req: requests.append(req.url))
    page.goto((ROOT/'large.html').as_uri())
    page.set_default_timeout(7000)
    if images:
        images.mkdir(parents=True, exist_ok=True)

    def snap(name):
        if images:
            page.screenshot(path=images/f'{name}.png', full_page=True)

    def shown():
        return tuple(page.evaluate('unid(selected)'))

    def jump(x, y):
        page.fill('#x', str(x))
        page.fill('#y', str(y))
        page.click('#jump button')
        assert shown() == (x, y)

    def pointer(x, y):
        pos = page.evaluate('''([x,y])=>({
          x:view.margin+(x-view.left+.5)*view.step,
          y:view.margin+(y-view.top+.5)*view.step
        })''', [x, y])
        page.locator('#board').click(position=pos)
        assert shown() == (x, y)

    def inspect(n, trial):
        p = shown()
        assert 1 <= p[0] <= n and 1 <= p[1] <= n
        if p in data[n]:
            assert page.is_hidden('#equation')
            return
        pairs = {frozenset((a, b)) for a, b in combinations(data[n], 2) if aligned(a, b, p)}
        assert pairs
        found = page.evaluate('coverage[selected]')
        assert pairs == {frozenset(map(tuple, q)) for q in found}
        assert len(pairs) == len(found)
        assert page.is_disabled('#next') == (len(pairs) == 1)
        if trial:
            before = page.evaluate('pairIndex')
            if len(pairs) > 1:
                page.click('#next')
                assert page.evaluate('pairIndex') == (before+1) % len(pairs)
            a, b = found[page.evaluate('pairIndex')]
            assert all(str(tuple(q)) in page.inner_text('#pair') for q in (a, b))

    assert page.input_value('#side') == '96'
    assert len(data) == page.locator('#side option').count()
    snap('large')
    for n, dots in data.items():
        page.select_option('#side', str(n))
        assert page.evaluate('n') == n
        assert page.evaluate('dots') == [list(p) for p in dots]
        assert page.evaluate('coverage.filter(pairs=>!pairs.length).length') == len(dots)
        assert f'{n*n-len(dots):,}' in page.inner_text('#status')
        inspect(n, True)
        page.click('#another')
        inspect(n, False)
        assert page.is_disabled('#smaller') == (n == min(data))
        assert page.is_disabled('#larger') == (n == max(data))
    page.select_option('#side', '96')
    page.click('#smaller')
    assert page.input_value('#side') == '95'
    page.click('#larger')
    jump(*data[96][0])
    inspect(96, True)
    pointer(40, 33)
    page.focus('#board')
    page.keyboard.press('ArrowDown')
    page.keyboard.press('ArrowRight')
    assert shown() == (41, 34)
    page.click('#zoom')
    assert page.evaluate('view.k') == 13
    pointer(43, 36)
    snap('zoom')
    jump(1, 96)
    assert page.evaluate('view.left===1 && view.top===84')
    page.click('#zoom')
    assert page.evaluate('view.k') == 96
    pointer(96, 1)
    with TemporaryDirectory() as tmp, page.expect_download() as event:
        page.click('#download')
        download = event.value
        path = Path(tmp) / download.suggested_filename
        download.save_as(path)
        assert path.read_bytes() == (FOLDER/'96.txt').read_bytes()
    for width in (320, 350, 390, 540, 749, 755, 840, 1024, 1300):
        page.set_viewport_size({'width': width, 'height': 880})
        page.evaluate('new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)))')
        assert page.evaluate('document.documentElement.scrollWidth<=innerWidth'), width
        pointer(28, 64)
        if width == 390:
            snap('large-mobile')
    assert not errors, errors
    assert all(q.startswith(('file:', 'data:', 'blob:')) for q in requests), requests
    print(f'Verified {len(data)} grid sizes, pair lists, coordinates, zoom, keyboard, '
          'download and nine viewport widths without network requests.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--browser', type=str)
    parser.add_argument('--screenshots', type=Path)
    options = parser.parse_args()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=options.browser, args=['--disable-gpu'])
        try:
            test(browser.new_page(viewport={'width': 1120, 'height': 940}), options.screenshots, boards())
        finally:
            browser.close()
