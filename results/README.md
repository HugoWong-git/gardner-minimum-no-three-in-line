# Reading and checking the results

All commands here are run from the repository root. The [research note](../docs/Proof.md) explains the two searches and their proof. Use `make audit` to check the saved data without rerunning the long enumerations. A reader who wants to check a negative search result should also inspect the code and repeat the corresponding calculation.

## Coordinates

Example text files use **column, row**, starting at 1 in the upper left. In the CSV files a site is a single integer starting at 0. On a board of side n, the conversion is

```python
site = n * (row - 1) + column - 1
column, row = site % n + 1, site // n + 1
```

A placement is a set of sites. A **class** comprises all its images under the eight symmetries of the square. A representative is the lexicographically smallest sorted list of site numbers in its class. The number of distinct images can be 1, 2, 4 or 8. An **ordered path** records additions after the initial pair or triangle. Several paths can lead to the same placement.

## Exclusion of small complete sets

- `pairs-K.csv` and `triangles-K.csv` in this directory use the 13 × 13 grid and budgets K of 9, 10 or 11. The corresponding side-14 calculation at budget eleven is in `side-14/`.
- Each C++ row begins with a consecutive zero-based ID and the two site numbers of a starting pair. It ends in `none` if the search finished without finding a complete set. A pair must be least among its images and pass the integer bound.
- Each Rust row begins with a block ID. Sort all representative legal triangles lexicographically, number them from 0 and assign triangle j to block j modulo 512. The decision program reports a witness separately and exits with status 1 if any worker finds one.
- The `depth_s` columns count visits to prefixes with s dots. They can include multiple construction orders or images of one set. The first count in a pair case is one. In a triangle block it is the number of assigned triangles.
- `through-K.txt` and `reference-K.txt` are controls at budgets 9 and 10. The first uses the same search as the pair program with aggregated counts. The reference implementation uses another bound.

### Check one case

These commands repeat only case zero of the pair search on side 13. Ranges are half-open. The upper limit is excluded. Run the commands in order and check for successful exits.

```sh
make all
build/ledger 13 11 0 1 > build/pair.raw
python3 tools/verify_run.py pairs 11 build/pair.raw --range 0 1
```

For a Rust block, the argument after the budget is the number of worker threads.

```sh
build/triangles 14 11 1 0 1 > build/block.raw
python3 tools/verify_run.py triangles 11 build/block.raw --side 14 --range 0 1
```

Verification reconstructs the initial cases independently and checks the IDs, column types, root and terminal counts, and elementary bounds on child counts. With a replay supplied it also compares every recorded depth with the new calculation. To see the totals without repeating the search, omit the raw file and the range.

## Maximum coverage on side 13

In [coverage/index.csv](coverage/index.csv), `maximum_covered` counts the selected dots and all sites on their pair lines. The two counts `maximum_covered` and `minimum_open` sum to 169. Each `sets-K.csv` row begins with the number of images, followed by the K sites of one representative. Summing these image counts gives the number of placements.

The search files `coverage/pairs-K.csv` and `coverage/triangles-K.csv` use the opening allowance in the index. Their last column counts successful paths. The raw output records each such path on a separate `hit` line. Stored representatives give a shorter way to specify these paths. The verifier expands all images and runs both tie rules backward, trying every allowed deletion. With fresh output it requires exact agreement of the ordered paths in each case, including multiplicities. At K = 2 there is only a pair search. At K = 3 the Rust search visits all starting triangles before testing their coverage.

For example, check the best eight-dot placements and repeat the pair calculation with at most fifteen openings.

```sh
python3 tools/verify_census.py --budget 8
build/ledger 13 8 --census 15 > build/eight.raw
python3 tools/verify_census.py --budget 8 --replay pairs build/eight.raw
```

## Longer replays

`make replay11` covers both boards and both exclusion programs. `make profile` reruns the whole coverage census. These are the expensive steps. Use the driver for a smaller job, for example

```sh
python3 tools/replay.py decisions --side 13 --method pairs --range 0 3 --workers 2
python3 tools/replay.py coverage --budget 8 --method triangles --workers 2
```

The driver checks each part before saving it in `build/replays/` under a directory named by the executable’s SHA-256 digest. It starts larger cases first. A later invocation validates and reuses finished files. Add `--fresh` to recompute the requested cases. A changed executable uses a different directory. The digest identifies the executable and does not certify the correctness of the program or the results. A clean checkout starts without saved replays.

A partial run can confirm the cases it covers. A negative conclusion needs the entire relevant case list. A program exit reporting a witness or failure warrants review even if some expected rows were already printed.

## Symmetries and shape tables

| File | What a row records |
|---|---|
| [symmetry.csv](symmetry.csv) | Counts of legal and complete sets up to eleven dots fixed by a specified transformation on side 13. |
| [symmetric/fixed.csv](symmetric/fixed.csv) | The analogous counts for twelve dots on both boards. These families overlap. |
| `symmetric/twelve-N.csv` | One twelve-dot class with a nonidentity symmetry. The metadata gives its number of images, the counts of horizontal or vertical mirrors and diagonal mirrors, and two flags for half and quarter turns. |
| `symmetric/full-N.csv` | One fully symmetric placement with the fewest possible dots under all eight symmetries. Each is a class by itself. |
| [five.txt](five.txt) | Finite checks on five-dot coverage. The [general proof](../docs/Five-dots.md) starts at side 13. |
| [six.txt](six.txt) | Winners found on sides 13–49. Lines beginning with `shape counts` give the side limit, main-pair threshold and counts of shapes at sizes 2–6. |
| [heights.txt](heights.txt) | Tables, rational scores, line equations and winning translations for the [seven- and eight-dot proof](../docs/Seven-eight.md). |

Run `make paper` to recover the finite shape calculations. Use `make symmetric` to generate all the twelve-dot fixed sets twice and compare their coordinates after aligning the axes. The [formal proof](../formal/README.md) verifies the two full-symmetry minima and counts independently of these files.

## Constructions and nested squares

[The constructions](constructions/) are an explicit example on each side 32 through 100. Run `python3 tests/large_grids.py --direct` for an all-slopes verification using determinants. The [large-grid explorer](../large.html) embeds the same examples for offline access.

[The prefix file](all-sides.txt) lists one-based column and row pairs in insertion order. To recover the placement on side m, retain precisely the points with both coordinates at most m. These are examples of complete sets. A smaller complete set may exist. The [Rust verifier](../src/prefix_check.rs) sorts the input by increasing side and then by column and row. It checks each new dot against all previously formed lines and checks coverage at every step. A line formed on a larger grid cannot fill a hole retroactively.

`make all-sides` regenerates this file, compares it with the saved version and verifies all prefixes through 40,000. It also checks the list in [Primes.v](../formal/shifted/Primes.v). Run `make proof-shifted` to prove the finite prime coverage separately. See the [uniform bound](../docs/Shifted.md).

The [offline guide](../bounds.html) uses the number of new dots at each step, the 1,126 primes and counts from smaller examples. Run `python3 tools/bounds_data.py --check` to compare its embedded data with the saved files. The guide uses integer arithmetic. Its ratio bound is a consequence of the [proof](../docs/Shifted.md). The guide does not check collinearity.

## Full square symmetry for at most 28 dots

[symmetric/intervals.csv](symmetric/intervals.csv) stores one centered pattern on its entire range of valid sides. Each token `a:b` represents all signed permutations of that coordinate pair, measured in doubled coordinates centered at the origin. Sides run from the first through the last inclusive in steps of two. [symmetric/by-size.csv](symmetric/by-size.csv) counts all placements for each side. The [classification](../docs/Square-sizes.md) explains the finite limit. Use `make square-sizes` to reproduce it.

## Excluding eleven dots on sides 15 through 32

Each [threshold file](threshold/) has the same pair and depth columns used in the small-grid decisions. Here the search uses a stronger rounded bound on every group size. C++ and Rust implement it separately and must match every entry. The [proof](../docs/Threshold.md) explains the two methods. Replay them with `make threshold` and `make forward`. For a single range, the endpoints below include pair 0 and exclude pair 3.

```sh
python3 tools/replay.py threshold --side 32 --range 0 3 --workers 1
python3 tools/replay.py forward --side 32 --range 0 3 --workers 1
```
