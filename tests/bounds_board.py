"""Boundary, arithmetic, input and offline tests for the four ranges of the proof."""
from argparse import ArgumentParser
from itertools import accumulate
from pathlib import Path
import sys
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.bounds_data import calculate
from tools.prime_cover import first, last


def test(page, folder):
    errors, requests = [], []
    page.on('pageerror', lambda error: errors.append(str(error)))
    page.on('request', lambda request: requests.append(request.url))
    page.set_default_timeout(15000)
    page.goto((ROOT/'bounds.html').as_uri())
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    source = calculate()
    assert source == page.evaluate('data')
    totals = list(accumulate(map(int, source['steps']), initial=0))
    # Exercise all nested squares and every enlargement, using the browser's code.
    verified = page.evaluate("""() => Array.from({length:50000}, (_,i) => {
      const r = bound(BigInt(i+1));return [r.part,Number(r.limit)];
    })""")
    for n, (part, count) in enumerate(verified, 1):
        assert part == (0 if n < 3 else 1 if n <= 40000 else 2)
        expected = totals[n] if n <= 40000 else totals[-1]+4*(n-40000)
        assert count == expected
        if n >= 3:
            assert 20*count <= 39*n
    # Intervals are contiguous. On each one the expression is linear on
    # either side of 4p. Check the endpoints, the midpoint and the bend.
    probes, answers = [], []
    start = 50001
    for p in source['primes']:
        end = min(1599999, last(p))
        assert first(p) <= start <= end
        for n in sorted({start, end, (start+end)//2, max(start, min(4*p, end))}):
            probes.append(n)
            L = max(n, 4*p)
            exact = (37*L+24*(L-4*p)+400)//19
            assert 20*exact <= 39*n
            answers.append([3, p, L, exact])
        start = end+1
    assert start == 1600000
    got = page.evaluate("""points => points.map(n=>{
        const r=bound(BigInt(n));
        return [r.part, Number(r.p), Number(r.L), Number(r.limit)];
    })""", probes)
    assert got == answers
    for n in [1600000, 1600001, 10**9, 2**53+1, 10**40+1234]:
        code, k = page.evaluate("""n=>{const r=bound(BigInt(n));return [r.part,String(r.limit)]}""", str(n))
        assert code == 4 and int(k) == (18512*n+200000)//9500 and 20*int(k) <= 39*n
    for selector in ['.path', '.examples button']:
        for button in page.locator(selector).all():
            button.click()
            side = int(button.get_attribute('data-side'))
            assert page.input_value('#side') == f'{side:,}'
            assert page.inner_text('#answer') == f'At most {39*side//20:,} dots'
            assert page.locator('.path[aria-pressed=true]').count() == 1
    for text in ['0', '000', '3.5', '4,01', '1e6', '-2', '', 'one']:
        page.fill('#side', text)
        page.press('#side', 'Enter')
        assert page.inner_text('#problem')
    for n in [1, 2, 3, 12, 13, 14, 15, 32, 100, 40000, 40001, 50000, 50001, 1599999, 1600000]:
        page.fill('#side', f'{n:,}')
        page.press('#side', 'Enter')
        assert not page.inner_text('#problem')
        if n < 3:
            assert 'required' in page.inner_text('#answer')
            assert not page.locator('.path[aria-pressed=true]').count()
        else:
            assert page.inner_text('#answer') == f'At most {39*n//20:,} dots'
        if n in (3, 12, 13, 14, 32, 100):
            assert str(source['examples'][str(n)])+' dots' in page.inner_text('#example')
            assert ('Exact minimum' in page.inner_text('#example')) == (n <= 14)
        else:
            assert not page.is_visible('#example')
    for width in (320, 360, 414, 768, 1100):
        page.set_viewport_size(dict(width=width, height=920))
        for n in (40000, 123456, 10**40+1234, 13):
            page.fill('#side', str(n))
            page.press('#side', 'Enter')
            assert page.evaluate('document.documentElement.scrollWidth <= innerWidth'), (n, width)
            if folder and (width, n) in ((360, 13), (1100, 123456)):
                page.screenshot(path=folder/f'bounds-{width}.png', full_page=True)
    assert not errors, errors
    assert all(r.startswith('file:') for r in requests), requests
    print('Verified 50,000 small sides,', len(probes), 'prime interval probes, large integers, inputs and mobile layouts.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--browser', help='Path to Chromium')
    parser.add_argument('--screenshots', type=Path)
    args = parser.parse_args()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=args.browser,
                                     args=['--disable-gpu','--disable-software-rasterizer'])
        try:
            test(browser.new_page(), args.screenshots)
        finally:
            browser.close()
