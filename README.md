# The Minimum Size of Maximal No-Three-in-Line Sets on Square Grids

**AI-generated mathematical research · Open for independent review**

*Uniform and asymptotic upper bounds, with exact values for n = 13 and 14*

[**Full manuscript (PDF, 31 pages)**](docs/gardner-minimum-no-three-in-line-all-slopes.pdf) · [Introduction and references](docs/Report.md) · [Formal proofs](formal/README.md) · [Reproduction guide](results/README.md)

## Abstract

Let $I(n)$ denote the minimum cardinality of an inclusion-maximal subset of the $n \times n$ integer grid with no three collinear points. The main bounds are

$$
\limsup_{n\to\infty} \frac{I(n)}{n} \le \frac{37}{19}, \qquad
I(n) \le \frac{39}{20} n \quad \text{for every } n \ge 3.
$$

The asymptotic bound improves the coefficient of approximately 1.9700522 in the [two-completion construction of lattice_lift_research, §6](https://rstation.ai/problems/no_three_in_line/papers/108). The proof modifies the lift of a modular hyperbola and transfers an entire band of columns between two completions. Accounting for the rows occupied by the transferred points yields the coefficient $37/19 \approx 1.9473684$. The uniform estimate also uses a finite computation and an explicit prime interval estimate.

A separate computer-assisted argument gives **I(13) = I(14) = 12** and **I(n) ≥ 12 for every n ≥ 13**. The calculation for n = 13 reproduces a [previously reported result](https://projectdiderot.com/papers/67de38bf-7575-4465-95f5-923251ebc8fe) by a different search.

**OpenAI Codex** developed the mathematical arguments, wrote the code and formal proofs, ran the computations, and drafted the manuscript. The repository owner shares this work and claims no research contribution or authorship. The results have not undergone independent peer review. No claim of priority is made.

## Introduction

In the classical no-three-in-line problem, one seeks the largest subset of the grid in general position. The minimum problem asks how few points suffice to make further selection impossible. A set in general position is inclusion-maximal precisely when every unselected site lies on a line through two selected points. Lines of all slopes count. Equivalently, $I(n)$ is the minimum size of a maximal independent set in the hypergraph whose edges are the collinear triples.

Each row contains at most two selected points, so $I(n) \le 2n$. [Aichholzer, Eppstein and Hainzl](https://arxiv.org/abs/2203.13170) asked whether the coefficient can be reduced for all sufficiently large grids. The [November 2026 manuscript](https://rstation.ai/problems/no_three_in_line/papers/108) answered this question affirmatively. The present argument gives a smaller asymptotic coefficient and a uniform bound with an explicit starting point.

| Part | Mathematical result | Proof |
|---|---|---|
| A | Uniform and asymptotic upper bounds | [Construction and analysis](docs/Shifted.md) · [PDF](docs/Shifted.pdf) |
| B | Exact minima on the 13 × 13 and 14 × 14 grids | [Search reductions and enumeration](docs/Proof.md) · [PDF](docs/Research-note.pdf) |
| C | A lower bound of twelve for all n ≥ 13 | [Threshold argument](docs/Threshold.md) · [PDF](docs/Threshold.pdf) |

## A. Upper bounds

**Finite theorem.** For every prime $p > 3$ and integer $n \ge 2p$, let $L = \max(n,4p)$. Then

$$
19 I(n) \le 37 L + 24(L-4p) + 400.
$$

The construction starts with points in two strips. Complete this set, then transfer the entire central band of the first completion to a second grid by doubling the horizontal spacing. All transferred points now occupy even columns. A checkerboard estimate bounds the number on one color. Points on the other color still occupy space in their rows. Retaining their contribution strengthens the estimate for the smaller of the two completions.

![Two completions on a 28 × 28 grid. An initial set of 22 points extends to 42. Transferring 15 points produces a second completion of 45.](docs/shifted.svg)

| Argument | Upper bound on the limit superior of I(n)/n |
|---|---:|
| Earlier two-strip construction | ≈ 1.9700522 |
| Centered lift and revised deletion rule, same checkerboard estimate | ≈ 1.9515337 |
| Entire band and weighted row count | 37/19 ≈ 1.9473684 |

The first two rows use the checkerboard estimate discussed by [Prellberg](https://arxiv.org/abs/2605.09215) and [Aujla, Prellberg and Sandhu](https://arxiv.org/abs/2609.12340). The improvement between them is exactly 1/54. The last row uses the explicit line weights in Part A, §§6–9.

**Asymptotic estimate.** By the prime number theorem, the largest prime at most n/4 satisfies n − 4p = o(n). Substitution into the finite theorem gives the limit superior bound without an exhaustive search. Whether I(n)/n converges remains open here.

**Uniform estimate.** A [single list of 51,628 points](results/all-sides.txt) provides a complete set on every grid of side 3 through 40,000. Enlargement covers the range through 50,000. Coq [checks 1,126 prime intervals](formal/shifted/Interval.v) through 1,600,000. [Dusart’s Proposition 6.8](https://arxiv.org/pdf/1002.0442#page=8) supplies the remaining primes. Side 2 requires all four points.

## B. Exact values on two grids

[Aichholzer et al., Table 2](https://arxiv.org/pdf/2203.13170#page=8) gave twelve-point upper bounds on both grids. A [December 8 preprint written by GPT-6.2 Astra](https://projectdiderot.com/papers/67de38bf-7575-4465-95f5-923251ebc8fe) reports I(13) = 12 and maximum coverage of 168 sites with eleven points. The present calculation reproduces both results and establishes a matching lower bound for side 14. The [variant permitting collinear triples](https://arxiv.org/pdf/2606.26399#page=25) has different minima.

![Complete twelve-point configurations on the 13 × 13 and 14 × 14 grids](docs/grids.svg)

The lower bounds follow from an exhaustive enumeration that reverses a sequence of minimum-cost deletions. The C++ implementation starts from pairs and the Rust implementation from triangles. Both use the same deletion argument. On the 13 × 13 grid, precisely **16 eleven-point configurations** leave one legal move. They form **two classes** under rotations and reflections. The [coverage table](results/coverage/index.csv) records the optima for two through eleven points.

## C. The threshold at side 13

Restricting a maximal set to a smaller grid can destroy maximality. The [proof](docs/Threshold.md) avoids a monotonicity assumption. Two implementations agree on all 57,473 cases for sides 15–32. For n ≥ 33, at most eleven points in general position cover at most $35n-79 < n^2$ sites, counting the selected points themselves.

## Scope of verification

Coq checks the [general finite inequality](formal/shifted/Band.v), the finite prime intervals, the two twelve-point constructions and the small-grid search reductions. The [formal statements of the two general bounds](formal/shifted/Bounds.v) expose their external inputs. These include the prime estimates and, for the uniform bound, the [coordinate-list verification](src/prefix_check.rs). The exhaustive eleven-point searches run outside Coq. The saved counts support comparisons between runs. Independent review of a negative result requires checking the search argument and implementations.

Two useful starting points for review are the diagonal conflicts in Part A, §3, and the row estimate after clipping the grid in Part A, §9. For the lower bounds, Part B, §§2–6, explains why the enumeration covers every possible solution.

## Additional results

| Topic | Result and supporting material |
|---|---|
| Three grid sizes | At least one of n, 2n and 4n admits a complete set of size at most **61/36** times its side length. [Proof](docs/Doubling.md) · [PDF](docs/Doubling.pdf) · [Coq](formal/doubling/ThreeSizes.v) |
| Full square symmetry | Under all eight symmetries, the minimum decreases from 16 on side 13 to 12 on side 14. [Proof](docs/Symmetry.pdf) · [Formal verification](formal/README.md) |
| Symmetric configurations of 28 points | The largest possible side is 36. Precisely the three patterns in [Aichholzer et al., Figure 5](https://arxiv.org/pdf/2203.13170#page=9) attain this bound. [Classification](docs/Square-sizes.md) · [PDF](docs/Square-sizes.pdf) |
| Explicit constructions | Every side 32–100 admits a complete placement with at most 0.9n points. On side 100, 84 suffice. [Coordinates](results/constructions/) · [PDF](docs/Large-grids.pdf) · [Coq](formal/large/Range.v) |
| Maximum coverage | For fixed k, the maximum number of sites covered by k points in general position is eventually linear plus a periodic correction. [Theorem](docs/Fixed-size.md) · [PDF](docs/Fixed-size.pdf) · Formulas for [2–4](docs/Four-dots.pdf), [5](docs/Five-dots.pdf), [6](docs/Six-dots.pdf) and [7–8](docs/Seven-eight.pdf) points |

## Reproducibility

The first three commands need only Python 3.10 or later. The input files use one column and row per line, starting at 1 in the upper left.

```sh
python3 tools/check_grid.py examples/twelve.txt
python3 tools/check_grid.py examples/fourteen.txt --side 14
python3 tools/shifted.py 7 --verify
```

For the compiled checks use GNU Make, a C++17 compiler with GCC built-ins and OpenMP, and Rust with the 2021 edition. The mathematical tests use the Python standard library. From a fresh checkout, the usual starting points are

```sh
make test audit
make proof-shifted
```

The proof targets need Coq 8.20.1 with its standard library. Run them one at a time. The other targets default to four workers where supported. Set `OMP_NUM_THREADS` to adjust the worker count.

| Target | What it checks |
|---|---|
| `make test audit` | Examples, small exhaustive controls, proof tables, smaller searches, and consistency of saved results. The audit does not repeat the long searches. |
| `make extended symmetric compare10 reference10` | Larger controls, symmetry enumeration and three unrestricted runs at budget ten on side 13. |
| `make proof-shifted proof-doubling proof-large` | General finite inequalities and the explicit placements for sides 32–100. |
| `make proof`, `make proof9` | Formal small-board arguments. The second adds the lengthy direct exclusion through eight dots on both boards. |
| `make all-sides`, `make square-sizes` | Regenerate and check the nested squares, or repeat the full-symmetry classification. |
| `make replay11 profile threshold forward` | Repeat the expensive decisions, coverage census and larger-side exclusions. See the [case-by-case instructions](results/README.md). |
| `make reproduce` | All non-Coq mathematical checks above. A fresh run can take days on a personal computer. |

The optional [Boolean formulation](docs/Decision-problem.md) gives a second way to express the question. The HTML tests use Playwright and Chromium. The [PDF renderer](tools/render_note.py) additionally uses Python Markdown and local Lato and Liberation Serif fonts.

To regenerate the combined manuscript, run `python3 tools/render_note.py --report` with the rendering dependencies and a local Playwright Chromium installation. The [overview](docs/Report.md) and the three proof texts supply the contents. Page and reference numbers restart in each part.

## Citation

Cite this draft by title and identify the revision used. The repository owner is the publisher only.

> *The Minimum Size of Maximal No-Three-in-Line Sets on Square Grids*. Research draft generated by OpenAI Codex, December 2026. [GitHub repository](https://github.com/HugoWong-git/gardner-minimum-no-three-in-line).

## Interactive supplements

[Download the repository](https://github.com/HugoWong-git/gardner-minimum-no-three-in-line/archive/refs/heads/main.zip), extract the archive and open the HTML files in a browser. The demonstrations run offline. GitHub displays their source code.

- [Grid-size bounds](bounds.html) distinguishes the uniform estimate, the explicit construction and any known exact minimum.
- [Two completions](shifted.html) shows the transfer of the central band on a 28 × 28 grid.
- [Small grids](index.html) displays the configurations and the effect of [deleting one point](index.html#deletion).
- [Doubling](doubling.html) and [larger grids](large.html) illustrate the supplementary constructions.

For an elementary introduction, see the [four-point problem](docs/Four-dots.pdf) and the [seven-point exclusion on side 13](docs/By-hand.pdf).
