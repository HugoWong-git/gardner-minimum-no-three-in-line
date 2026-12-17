#!/usr/bin/env python3
"""Optional browser checks for the offline board. Requires Playwright and Chromium."""
from pathlib import Path
import argparse
import sys
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.check_grid import assess
from tools.six import images, patterns


def test(page, folder):
    errors = []
    requests = []
    page.on('pageerror', lambda e: errors.append(str(e)))
    page.on('request', lambda r: requests.append(r.url))
    page.goto((ROOT/'index.html').as_uri())
    page.set_default_timeout(15000)
    if folder:
        folder.mkdir(parents=True, exist_ok=True)

    def snap(name):
        if folder:
            page.screenshot(path=folder/f'{name}.png', full_page=True)

    def total(n, count, holes):
        values = page.evaluate('[count, blocked, free].map(s => Number(s.textContent))')
        assert values == [count, n*n-count-holes, holes], values
        assert page.locator('#board .cell').count() == n*n
        assert page.locator('#board .free').count() == holes
        assert page.locator('#board .dot').count() == count

    def site(x, y):
        return page.locator(f'#board button[aria-label^="({x}, {y}) "]')

    def preset(label):
        page.click(f'[data-p={label}]')

    def tab(label):
        page.click(f'[data-tab={label}]')

    def load(data):
        page.fill('#entry', data)
        page.click('#load')

    total(13, 10, 2)
    snap('home')
    # Compare every preview with actually removing the dot, using Python.
    for key, side in [('loss', 5), ('ten', 13), ('sol', 13), ('large', 14)]:
        preset(key)
        assert page.locator('#lossBox').evaluate('e=>e.open')
        original = [tuple(x) for x in page.evaluate('dots')]
        opened = set(assess(original, side))
        if key == 'loss':
            total(5, 4, 4)
            assert '32 = 2 × 16' in page.inner_text('#tally')
            assert 'would reopen' not in site(3, 3).get_attribute('aria-label')
            snap('deletion')
        options = page.locator('#candidate option').all_text_contents()
        costs = []
        assert len(options) == len(original)
        for j, label in enumerate(options):
            page.select_option('#candidate', index=j)
            selected, affected = page.evaluate("""() => [
                document.querySelector('.cell.selectedDot').pos,
                Array.from(document.querySelectorAll('.cell.affected'), c=>c.pos)]""")
            q = tuple(selected)
            after = set(assess([x for x in original if x != q], side))
            lost = after - opened - {q}
            assert q in after and opened.issubset(after)
            assert label == f'{q} · {len(lost)}'
            assert {tuple(x) for x in affected} == lost
            costs.append(len(lost))
        assert costs == sorted(costs)
        assert f'{sum(costs)} = 2 × {sum(costs)//2}' in page.inner_text('#tally')
        page.click('#remove')
        total(side, len(original)-1, len(opened)+costs[-1]+1)
        page.click('#undo')
        total(side, len(original), len(opened))
    page.click('#empty')
    assert page.is_disabled('#remove') and page.is_disabled('#candidate')
    page.click('#lossBox summary')
    page.wait_for_selector('#remove', state='hidden')
    preset('ten')
    total(13, 10, 2)
    for x in [6, 7]:
        site(x, 1).click()
        total(13, 11, 1)
        assert 'open' in site(13-x, 1).get_attribute('aria-label')
        site(13-x, 1).click()
        total(13, 12, 0)
        page.click('#undo')
        total(13, 11, 1)
        page.click('#restart')
        total(13, 10, 2)
    preset('eight')
    for x in [4, 9]:
        total(13, 8, 15)
        site(x, 12).click()
        total(13, 9, 9)
        site(13-x, 12).click()
        total(13, 10, 2)
        assert 'best coverage' in page.inner_text('#msg')
        site(6, 1).click()
        total(13, 11, 1)
        site(7, 1).click()
        total(13, 12, 0)
        page.click('#restart')
    for x in [1, 2]:
        preset('trial')
        total(13, 11, 2)
        site(x, 5).click()
        total(13, 12, 0)
        site(3-x, 5).click()
        assert page.locator('#board .line').count() == 13
        assert page.locator('#guide line').get_attribute('visibility') == 'visible'
        assert 'blocked by' in page.inner_text('#msg')
        site(x, 5).click()
        total(13, 11, 2)
    preset('sol')
    total(13, 12, 0)
    page.click('#empty')
    total(13, 0, 169)
    assert page.is_disabled('#save')
    site(1, 1).focus()
    for key in ('ArrowUp', 'ArrowRight', 'ArrowDown', 'Enter'):
        page.keyboard.press(key)
    assert page.inner_text('#coords') == '(2, 2)'
    preset('warm')
    site(4, 4).click()
    total(4, 4, 0)
    preset('large')
    total(14, 12, 0)
    site(2, 7).click()
    assert page.locator('#board .line .dot').count() == 2
    snap('line')
    with page.expect_download() as downloaded:
        page.click('#save')
    assert downloaded.value.suggested_filename == 'grid-14-12-dots.txt'
    assert downloaded.value.path().read_text() == (ROOT/'examples/fourteen.txt').read_text()
    page.click('#inputBox summary')
    page.click('#copy')
    assert page.input_value('#entry') == (ROOT/'examples/fourteen.txt').read_text().strip()
    for data, why in [('1 1\n1 1', 'Repeated'), ('-3 2', 'whole'),
                      ('15 1', 'between'), ('1,1\n3 2\n5 3', 'one line')]:
        load(data)
        assert why in page.inner_text('#err')
        total(14, 12, 0)
    load(' 1, 1\n1  14\n\n14,1  ')
    assert page.inner_text('#coords') == '(1, 1) (1, 14) (14, 1)'
    page.click('#undo')
    total(14, 12, 0)
    tab('coverage')
    total(13, 8, 15)
    table = page.evaluate('data.best')
    for key, item in table.items():
        page.select_option('#size', key)
        k, holes = int(key), item['holes']
        total(13, k, holes)
        for move in ('rotate', 'reflect', 'undo', 'restart'):
            page.click('#'+move)
            total(13, k, holes)
        size = len(item['boards'])
        assert page.is_disabled('#next') == (size == 1)
        if size > 1:
            page.click('#prev')
            assert page.inner_text('#position') == f'Pattern {size} of {size}'
            page.click('#next')
        # Cycle through every representative, verifying its rendered coverage.
        page.evaluate('''([size,k,h]) => {
            for (let j=0;j<size;j++) {
              if (Number(el('free').textContent)!==h || Number(el('count').textContent)!==k ||
                  el('position').textContent!=='Pattern '+(j+1)+' of '+size)
                throw new Error('Pattern mismatch for '+k+' dots, row '+j);
              el('next').click();
            }
        }''', [size, k, holes])
    tab('sym')
    for n in (13, 14):
        page.select_option('#symSize', str(n))
        page.select_option('#symKind', '0')
        total(n, 12, 0)
        assert page.locator('#symIndex option').count() == (125 if n == 13 else 40)
        for w in range(6):
            if page.locator(f'#symKind option[value="{w}"]').is_disabled():
                assert w == 4 and n == 13
                continue
            page.select_option('#symKind', str(w))
            k = 16 if w == 5 and n == 13 else 12
            total(n, k, 0)
            amount = page.locator('#symIndex option').count()
            if w == 5:
                assert amount == (44 if n == 13 else 16)
            assert page.is_disabled('#back') == (amount == 1)
            if amount > 1:
                page.click('#back')
                assert page.input_value('#symIndex') == str(amount-1)
                page.click('#forward')
            page.evaluate('''([count,k]) => {
                for(let j=0;j<count;j++) {
                    if(dots.length!==k || Number(el('free').textContent)!==0 ||
                            Number(el('symIndex').value)!==j) throw new Error('Symmetry mismatch');
                    el('forward').click();
                }
            }''', [amount, k])
        snap('symmetric-'+str(n))
    page.select_option('#symSize', '13')
    total(13, 16, 0)
    tab('rules')
    for n in range(13, 26):
        page.select_option('#side', str(n))
        covered = 9*n-26+(n%4 == 3)
        total(n, 5, n*n-covered)
        assert page.is_disabled('#center') == (n%4 == 3)
        found = page.evaluate('''([n,target]) => {
          const seen=new Set();
          for (let i=0;i<4;i++) {
            for (let j=0;j<4;j++) {
              if (Number(el('free').textContent)!==n*n-target) throw new Error('Formula mismatch');
              seen.add(dots.map(([x,y])=>x+n*y).sort().join(','));
              el('corner').click();
            }
            el('center').click();
          }
          return seen.size;
        }''', [n, covered])
        assert found == (4 if n%4 == 3 else 16)
    snap('five')
    for k in (4, 6):
        page.select_option('#family', str(k))
        for n in range(13, 26):
            page.select_option('#side', str(n))
            if k == 4:
                covered = 6*n-8-n%2
                options = n-1 if n%2 else n//2
            else:
                covered = 13*n-48+2*(n in (13, 17) or n%4 == 3)
                options = len(list(patterns(n)))
            total(n, k, n*n-covered)
            assert page.is_disabled('#center') == (options == 1)
            sets = page.evaluate("""([steps,n,goal]) => {
              const out = [];
              for (let j=0;j<steps;j++) {
                for (let i=0;i<4;i++) {
                  if(Number(el('free').textContent)!==n*n-goal) throw Error('Coverage mismatch');
                  out.push(dots.map(([x,y])=>x-1+n*(y-1)).sort((a,b)=>a-b));
                  if(!el('corner').disabled) el('corner').click();
                }
                if(!el('center').disabled) el('center').click();
              }
              return out;
            }""", [options, n, covered])
            distinct = {tuple(s) for s in sets}
            if k == 4:
                assert len(distinct) == (5 if n%2 else 1)*(n//2)
            else:
                assert distinct == {s for p in patterns(n) for s in images(n, p)}
            for dots in distinct:
                points = [(p%n+1, p//n+1) for p in dots]
                assert len(assess(points, n)) == n*n-covered
            if n == 15:
                snap(f'rule-{k}')
    for width in (320, 360, 375, 414, 768, 771, 840, 1080, 1450):
        page.set_viewport_size({'width': width, 'height': 900})
        for mode in ('rules', 'coverage', 'sym', 'play'):
            tab(mode)
            sizes = page.evaluate('''() => [document.documentElement.scrollWidth,
                ...['square','board'].map(k=>el(k).getBoundingClientRect().width)]''')
            assert sizes[0] <= width and abs(sizes[1]-sizes[2]) < 1, (width, mode, sizes)
            if width == 360:
                snap('mobile-'+mode)
    # Direct links in the proof and the review guide must open the right puzzle.
    for anchor, size, count, holes in [('warm', 4, 3, 7), ('deletion', 5, 4, 4)]:
        page.goto((ROOT/'index.html').as_uri()+'#'+anchor)
        page.reload()
        total(size, count, holes)
        if size == 5:
            assert page.locator('.cell.affected').count() == 8
            assert page.evaluate('document.documentElement.scrollWidth<=innerWidth')
    assert not errors, errors
    assert all(url.startswith(('file:', 'blob:')) for url in requests), requests
    print('Offline board passed the puzzles, deletion previews, controls, symmetry filters, coordinate I/O, all three formulas,')
    print(f'{sum(len(r["boards"]) for r in table.values())} coverage representatives and nine viewport sizes.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--browser', type=str, help='Override the Chromium executable')
    parser.add_argument('--screenshots', type=Path, help='Optional directory for previews')
    opts = parser.parse_args()
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch(executable_path=opts.browser,
                                            args=['--disable-gpu', '--disable-software-rasterizer'])
        try:
            test(browser.new_page(viewport={'width': 1100, 'height': 950}), opts.screenshots)
        finally:
            browser.close()


if __name__ == '__main__':
    main()
