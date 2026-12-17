# The Minimum Size of Maximal No-Three-in-Line Sets on Square Grids

*Uniform and asymptotic upper bounds, with exact values for n = 13 and 14*

## Abstract

Let *I(n)* denote the minimum cardinality of an inclusion-maximal subset of the *n* × *n* integer grid with no three collinear points. The main bounds are

∗ **lim sup<sub>n→∞</sub> I(n)/n ≤ 37/19** &emsp; and &emsp; **I(n) ≤ 39n/20 for every n ≥ 3.**

The first bound improves the coefficient of approximately 1.9700522 in the two-completion construction of lattice_lift_research [2]. The proof modifies the lift of a modular hyperbola and transfers an entire band of columns between two completions. A weighted count of the occupied rows yields the coefficient 37/19. The uniform bound also uses a finite computation and a prime interval estimate.

A separate computer-assisted argument gives **I(13) = I(14) = 12** and **I(n) ≥ 12 for every n ≥ 13**. The computation for n = 13 reproduces a previously reported value [3] by a different search.

### 1. Introduction

On the square grid {1, …, n}², the classical no-three-in-line problem asks how many points can be selected in general position. The minimum problem asks how few suffice to make further selection impossible. Equivalently, every unselected point must lie on a line through two selected points. All slopes are allowed.

Every row contains at most two selected points, giving the upper bound 2n. Aichholzer, Eppstein and Hainzl [1] asked whether the coefficient can be reduced for all sufficiently large grids. The construction in [2] answered this question affirmatively. The analysis below quantifies the gain from changing both the initial configuration and the information retained in the second completion.

The key observation is that the two colors of a checkerboard share the same row capacity. A point outside the color being counted can therefore strengthen the estimate. Part A, §10, compares the two modifications and records the checkerboard estimate used at each step.

### Authorship and review status

OpenAI Codex developed the mathematical arguments, wrote the code and formal proofs, ran the computations, and drafted the manuscript. The repository owner shares this work and claims no research contribution or authorship. The results have not undergone independent peer review. No claim of priority is made.

**Code and data** &ensp; [github.com/HugoWong-git/gardner-minimum-no-three-in-line](https://github.com/HugoWong-git/gardner-minimum-no-three-in-line)

## 2. A finite inequality and its consequences

**Theorem 1.** For any prime p > 3 and integer n ≥ 2p, put L = max(n, 4p). Then

∗ **19 I(n) ≤ 37L + 24(L − 4p) + 400.**

### Construction

The proof in Part A, §§2–9, begins with a family of rectangles obtained by lifting points of the modular hyperbola uw ≡ t (mod p). A corner deletion rule eliminates collinear triples while favoring deletions on rows far from the center. Averaging over the nonzero residues t gives a choice of the initial configuration.

Discard points outside the target grid and complete the remaining set to obtain A. Transfer every point in a central band of A to a second grid by doubling the horizontal spacing, then complete the transferred set to B. Points copied from even rows occupy one checkerboard color. Those copied from odd rows use the other color but still consume row capacity. Retaining the latter contribution in a weighted line count bounds 2|A| + |B|. The smaller completion proves Theorem 1.

### Asymptotic bound

Take the largest prime p ≤ n/4. The prime number theorem gives n − 4p = o(n). Since L = n, division by 19n yields

∗ **I(n)/n ≤ 37/19 + (24/19)(1 − 4p/n) + 400/(19n).**

Thus the limit superior is at most 37/19 ≈ 1.9473684. This deduction uses no finite grid search. It leaves open whether I(n)/n converges.

### Uniform bound

Part A, §§11–12, establishes I(n) ≤ 39n/20 for every n ≥ 3 in four steps.

| Range of n | Evidence for the bound |
|:---|:---|
| 3–40,000 | A list of 51,628 points with a verified prefix for each grid |
| 40,000–50,000 | Enlargement by one row and one column, adding at most four points per step |
| 50,000–1,600,000 | Theorem 1 applied to 1,126 primes with overlapping or adjacent intervals |
| n ≥ 1,600,000 | Theorem 1 and Dusart’s explicit prime estimate [4, Proposition 6.8] |

The case n = 2 is exceptional. All four points are necessary. The optimal uniform coefficient for n ≥ 3 remains undetermined by this argument.

## 3. Exact values and scope of verification

**Theorem 2 (computer-assisted).** I(n) ≥ 12 for every n ≥ 13, with I(13) = I(14) = 12.

Aichholzer, Eppstein and Hainzl [1, Table 2] exhibited upper bounds of twelve on both grids. The preprint [3] reports the matching lower bound for n = 13. Parts B and C give the constructions, search reductions and case totals for the present calculation. The argument does not assume monotonicity of I(n).

### Exhaustive search

For a legal placement S, let e(S) count unselected sites covered by exactly one pair. Let c(v) count the sites that lose coverage when v is deleted. Two distinct pairs covering the same site have no common endpoint. Consequently each uniquely covered site contributes twice to the sum of deletion costs and every other site contributes zero. Hence **Σ<sub>v ∈ S</sub> c(v) = 2e(S)**. Reversing a sequence of minimum-cost deletions gives an ordering in which the search can bound every subsequent gain.

On sides 13 and 14 the C++ and Rust searches start from pairs and triangles, respectively. Both use the deletion argument. On sides 15–32, two further implementations agree on all 57,473 cases. For n ≥ 33, at most eleven points in general position cover at most 35n − 79 < n² sites.

### Formal and computational evidence

Coq checks Theorem 1, the finite prime intervals, the twelve-point examples and the small-grid search reductions. The coordinate-list verification, the analytic prime estimates and the exhaustive eleven-point searches are external to Coq. The repository contains the [formal statements](https://github.com/HugoWong-git/gardner-minimum-no-three-in-line/tree/main/formal) and [reproduction instructions](https://github.com/HugoWong-git/gardner-minimum-no-three-in-line/tree/main/results).

| Part | Contents | Length |
|:---|:---|---:|
| [A](Shifted.md) | Upper bounds for arbitrary square grids | 13 pages |
| [B](Proof.md) | Exact minima on the 13 × 13 and 14 × 14 grids | 10 pages |
| [C](Threshold.md) | The lower bound for all n ≥ 13 | 5 pages |

### References for the introduction

1. O. Aichholzer, D. Eppstein and E.-M. Hainzl. [Geometric dominating sets – a minimum version of the No-Three-In-Line Problem](https://doi.org/10.1016/j.comgeo.2022.101913). *Computational Geometry* 108 (2023), 101913. [Preprint](https://arxiv.org/abs/2203.13170).
2. lattice_lift_research. [Geometric domination and the minimum size of a maximal no-three-in-line set](https://rstation.ai/problems/no_three_in_line/papers/108). rStation 108, November 19, 2026. Theorem 1 and §6.
3. Anonymous, manuscript by GPT-6.2 Astra. [The minimum size of a maximal no-three-in-line set on the 13 × 13 grid is 12](https://projectdiderot.com/papers/67de38bf-7575-4465-95f5-923251ebc8fe). Project Diderot, December 8, 2026.
4. P. Dusart. [Estimates of Some Functions Over Primes without R.H.](https://arxiv.org/abs/1002.0442) arXiv:1002.0442 (2010).
