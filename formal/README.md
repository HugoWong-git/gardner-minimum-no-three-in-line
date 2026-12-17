# Which results does Coq prove?

The formal development uses Coq 8.20.1 and its standard library. The proof checks collinearity by a determinant over mathematical integers. There are no imported search logs, extra axioms or admitted lemmas.

## The two proofs for arbitrary board sizes

Start with the geometric definitions in [LargeGrid.v](large/LargeGrid.v). A point is a pair of mathematical integers. Columns and rows run from 1 to the side length, inclusive. A set is represented by a list of distinct points. The predicate `legal` checks the board bounds and forbids every triple with zero determinant. The predicate `complete` requires each site to be a dot or to lie on a line through two distinct dots. Coordinate arithmetic is exact.

### Three board sizes

Run `make proof-doubling`. The [illustrated proof](../docs/Doubling.md) explains the line weights. The [final module](doubling/ThreeSizes.v) proves three statements with a variable positive integer n.

- `nested` proves the weighted inequality for any three legal sets related by coordinate doubling and inclusion.
- `chain` starts with any legal seed and gives successive complete placements. The [finite extension lemma](doubling/Fill.v) proves that a rejected site stays covered.
- `three_sizes` gives a complete placement with at most 61/36 times the side length on at least one of n, 2n or 4n. It has no search premise.

The lower density and two-size corollaries in the note are separate mathematical deductions.

### Two completions on the same board

Run `make proof-shifted`. The [paper](../docs/Shifted.md) follows the same proof in ordinary notation. This target also runs the kernel checker on the finite list of primes.

| Module | Checked statement |
|---|---|
| [Lift](shifted/Lift.v) | Coordinates of the lifted rectangles, the deletion rule and reflection. In the source `row` and `mate` denote u and w. |
| [Modular](shifted/Modular.v) and [Collisions](shifted/Collisions.v) | A collinear triple would repeat a rectangle. The corner rule prevents both diagonal conflicts. |
| [Average](shifted/Average.v) | `shifted_seed` constructs a legal seed in the specified strips of size at least 31(p − 1)/9 for every prime p > 3. |
| [Checker](shifted/Checker.v) | The 30/19 checkerboard bound on sides divisible by 28, and its padded form on arbitrary squares. |
| [Transfer](shifted/Transfer.v) | A baseline calculation that copies only the even rows of the middle band, plus an enlargement lemma. It gives the comparison in the note. |
| [FarRows](shifted/FarRows.v) | A weighted average over levels. The two ordinary residues for each r are 3r and p − 3r. |
| [Band](shifted/Band.v) | The stronger construction moves the entire band. `uniform_bound` proves 19 I(n) ≤ 37 L + 24(L − 4p) + 400 for every prime p > 3 and n ≥ 2p, with L the larger of n and 4p. The prime p and side n are variables. |
| [Interval](shifted/Interval.v) and [Primes](shifted/Primes.v) | `finite_bridge` proves the 39/20 upper bound for every side from 50,000 through 1,600,000. The proof checks the primality and coverage of 1,126 candidates. `prefix_extension` covers 40,000 through 50,000 given a complete placement on side 40,000 with at most 57,500 dots. `large_side` takes an explicit hypothesis about a nearby prime. |

[Bounds.v](shifted/Bounds.v) states both conclusions with their inputs visible.

- `prefixes_complete` proves that a single legal list suffices if every site has a dot or a blocking pair by the time its square first appears. This condition is `early_cover`. A blocking pair that arrives later cannot be used.
- `all_sides` proves the 39/20 bound for every n ≥ 3 from two inputs. The first is `list_certificate`, checked externally by [the coordinate verifier](../src/prefix_check.rs). It includes early coverage, legality, the 8/5 bound on prefix ratios starting at side 3, and at most 57,500 dots on side 40,000. The second is `prime_window`, the weakened inequality from Dusart on page 12.
- `eventual_ratio` uses only `relative_primes`, the consequence of the prime number theorem on page 10. For each positive integer r, it proves that 37/19 + 1/r suffices for every sufficiently large n. This implies the bound on the limit superior without using the list of dots.

The prime number theorem, Dusart’s prime interval result, the comparison with the sharper checkerboard bound from the literature and the prefix calculation through 40,000 are outside this Coq development. Neither proof for arbitrary n imports a result of the compiled grid searches.

### Explicit examples on sides 32 through 100

Run `make proof-large`. The [generator](../tools/large_proof.py) supplies the actual dots and pairs blocking empty sites to Coq. [Hints.v](large/Hints.v) justifies the checks. The final [range proof](large/Range.v) covers every integer in this interval. Generating a bad example or giving an incorrect pair would fail an obligation. These upper bounds have no matching lower bound asserted here.

## Full symmetry on sides 13 and 14

Run `make proof-square` at the repository root. This proves both minima **and the exact numbers of solutions** when the set of dots is invariant under every square symmetry.

| Side | Minimum | Number of placements | Proof |
|---:|---:|---:|---|
| 13 | 16 | 44 | [FullSquare13.v](FullSquare13.v) |
| 14 | 12 | 16 | [FullSquare14.v](FullSquare14.v) |

The predicate `full_symmetry` says that every image of every selected site is selected. The predicate `complete` still requires each **individual empty site** to be blocked. The [illustrated proof](../docs/Symmetry.md) uses small tables of open sites. Coq takes a separate route.

[FullSquare.v](FullSquare.v) constructs a partition of the grid into orbits. The proof checks coverage of the grid, absence of duplicates and the relation between any two sites in the same orbit. Every fully symmetric placement selects whole orbits. The recursive function `enumerate` tries omitting and including each orbit subject only to the size limit, then tests the placement. In particular, the proof needs no theorem about how many orbit shapes can occur in a legal set.

- `passes_spec` relates the finite test to the mathematical definition of a complete legal placement.
- `no_omissions` proves that every qualifying placement occurs up to a permutation of the selected sites.
- `classification` specifies a list of distinct placements, all of the stated size, which contains every fully symmetric solution up to that size. The normalization scans the grid in row order. `normalize_same` proves that reordering dots leaves this representation unchanged.
- `all_minimizers` proves the classification by finite evaluation. `fully_symmetric_minimum` derives both existence and the lower bound.

The separate [Python checker](../tools/full_square.py) regenerates and checks the [coordinate files](../results/symmetric/). The Coq proofs have no dependency on those files.

## The unrestricted problem

A complete legal placement here can have any symmetry, including none. The development covers the following parts of the argument.

| Files | Checked claims |
|---|---|
| [Board.v](Board.v), [Board14.v](Board14.v), [Grid.v](Grid.v) | Coordinates, legality, completeness, and an actual 12-dot complete placement on each board. `upper_bound` uses every site of the grid. |
| [Extension.v](Extension.v), [Examples.v](Examples.v) | Extension to a complete set, a coverage bound and its equality case. On side 13 the two openings of the ten-dot example can be filled in either order. In the eleven-dot trial either opening finishes the board. |
| [Counting.v](Counting.v), [Lines.v](Lines.v), [Updates.v](Updates.v) | Loss of coverage, disjointness of pairs blocking the same site, the deletion identity, and updates after a legal insertion. |
| [Paths.v](Paths.v), [Symmetry.v](Symmetry.v), [Square.v](Square.v) | Existence of a reverse deletion order and its compatibility with the eight transformations of the square. |
| [IntegerBound.v](IntegerBound.v), [Pairs.v](Pairs.v) | The integer bound, pair representatives and the implication from an empty pair search to a lower bound. |
| [Bounds.v](Bounds.v), [Reduction.v](Reduction.v), [Triangles.v](Triangles.v) | The bound for any subset of old dots, the admissible gain interval and the implication from an empty triangle search to a lower bound. |
| [Rounded.v](Rounded.v) | The integer growth bound for a group, its inverse, the next-gain interval and a necessary line-length test. This checks lemmas on each concrete instance. The runs on sides 15–32 are separate. |
| [Census.v](Census.v) | A fixed-size coverage target admits the same reduction. To rule out a missed class, the property describing a missing set must be unchanged by site reordering and square symmetries. |
| [Masks.v](Masks.v), [Scan.v](Scan.v), [CheckGrid.v](CheckGrid.v) | A separate executable search over binary natural numbers inside Coq, including the connection between the bit operations and the geometric definitions. |
| [Eight.v](Eight.v), [Split.v](Split.v), [Nine.v](Nine.v) | Direct lower bounds from Coq evaluation. The eight files `Part0.v` through `Part7.v` split budget eight by the second site index modulo eight. |

**Where external computation enters.** The two budget-eleven conclusions `minimum_if_pairs_empty` and `minimum_if_empty` are implications. Each has one explicit premise, respectively `empty_pair_search 11` and `empty_search 11`. The compiled C++ and Rust runs address these finite obligations. The proof assistant does not execute those programs, verify their compiled binaries or derive the premises from their CSV files. A statement reported as closed under the global context can still have an explicit premise. The same distinction applies to the external coverage census.

The full-symmetry result has **no such premise**. Coq evaluates its entire finite computation.

## Building and checking

Run one of the following targets at a time. Each invokes the compiler and `coqchk -silent -bytecode-compiler yes -o`. The output includes the assumption and safety report.

| Target | Scope |
|---|---|
| `make proof-doubling` | General inequality on three successive sizes. |
| `make proof-shifted` | Uniform upper bound and finite prime interval proof. |
| `make proof-large` | Examples for sides 32 through 100. Also requires Python 3. |
| `make proof-square` | Full-symmetry classification on both boards and the lemmas it imports. |
| `make proof` | The classifications, examples, reductions and executable search correctness on both boards. |
| `make proof8` | Also compute the unrestricted exclusion through seven dots. |
| `make proof9` | Also compute the unrestricted exclusion through eight dots. This can take hours. |

In the side-13 and side-14 proofs the shared files use a concrete module named `Board`. [The build script](../tools/proof.sh) selects the appropriate instance and keeps the proof objects under `build/coq13` and `build/coq14`. The short examples in `Examples.v` use side 13. To run a single side, use for example `sh tools/proof.sh 14 square` or `sh tools/proof.sh 13 9`. A fresh checkout avoids reuse of previously compiled objects.

The implementation uses `vm_compute` for finite reductions. Rechecking with Coq's bytecode evaluator enabled still requires trust in Coq, its evaluator and the underlying computer. Readers should also inspect the definitions in `Grid.v` and `FullSquare.v` to confirm that the statements match the intended questions.
