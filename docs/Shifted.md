# Fewer dots on every square grid

*A construction for the minimum size of a maximal no-three-in-line set*

## 1. The question and the answer

Place dots on an n × n grid of sites. No three dots may lie on a straight line, at any slope. The pattern is **complete** when every empty site lies on a line through two dots. Let I(n) be the fewest dots in a complete pattern.

A row holds at most two dots, so any legal placement uses at most 2n dots. Can we always finish with fewer?

∗ **For every integer n ≥ 3, &nbsp; I(n) ≤ 1.95 n.** &nbsp; Also, &nbsp; **lim sup I(n)/n ≤ 37/19.**

The second statement gives a slightly smaller ratio for large grids. For example, 1.948 works for all sufficiently large n. The first statement specifies the starting size and uses a finite computer check. The second has an ordinary mathematical proof that needs no search.

![The first completion has 42 dots. We move 15 of them to make a second completion of 45 dots.](shifted.svg)

### The key finite theorem

For a prime p > 3 and any integer n ≥ 2p, put L = max(n, 4p). Then

∗ **19 I(n) ≤ 37 L + 24(L − 4p) + 400.**

Pages 2–9 prove this inequality. The [Coq proof](../formal/shifted/Band.v) checks it for variable p and n. Page 10 derives the limiting bound by using primes near n/4. Pages 11–12 cover every side from 3 onward. Page 13 explains how to review the proof.

Our starting point is the two-completion method of lattice_lift_research [2]. The new steps are a different deletion rule, moving the entire middle band and keeping track of the rows that these extra dots occupy.

## 2. Build rectangles and remove one corner

Fix a prime p > 3. Start on side 4p. Number columns and rows from 1. We need a legal starting set in the first and last p columns, using only odd rows. The following rule produces a set for every choice of level t in {1,…,p − 1}. Page 4 chooses a large one.

### Each modular point gives four corners

For every u in {1,…,p − 1} let w be the unique number in the same range with **uw ≡ t modulo p**. It exists because p is prime. As u runs through these values, so does w.

For a number a from 1 to p − 1, choose the integer k(a) for which L(a) = a + k(a)p is divisible by 3 and lies strictly between −3p/2 and 3p/2. The table gives the unique choice. The last two rows describe the **special** class.

| Condition | k(a) | Class |
|:---|---:|:---|
| a ≡ 0 modulo 3 | 0 | Ordinary |
| a ≡ p modulo 3 | −1 | Ordinary |
| a ≡ −p modulo 3 and 2a < p | 1 | Special |
| a ≡ −p modulo 3 and 2a > p | −2 | Special |

For each pair (u,w) form four sites, with i and j independently 0 or 1.

∗ **x = 1 + u + 3pi, &nbsp; y = p + 2L(w)/3 + 2pj.**

The columns are in the required strips. Because −p/2 < L(w)/3 < p/2 and p is odd, the rows are odd integers from 1 through 4p − 1. Different rectangles have different column pairs. All sites within a rectangle are distinct.

### The deletion rule

Write a = k(u) and b = k(w). Use [P] for 1 when statement P holds and 0 otherwise. The table specifies the **corner indices** (i,j) to delete.

| Types of u and w | Corner to delete |
|:---|:---|
| Exactly one is special | None |
| Both ordinary | ([a = −1], [b = 0]) |
| Both special | ([a = 1], [b = −2]) |

The same table applies to every level. The next page proves legality. It is enough to understand the two diagonals of a single rectangle.

## 3. Why no three surviving dots line up

Change coordinates to **X = x − 1** and **Y = 3(y − p)/2**. This invertible affine map preserves lines. Within a rectangle, X = u + 3pi and Y = L(w) + 3pj. Its reduction modulo p is the single point (u,w).

Three different modular points cannot line up. A vertical line meets uw = t in at most one point. Substituting w = mu + b into uw = t gives a nonzero polynomial of degree at most two over the field of residues. Thus a zero determinant over the integers, which stays zero modulo p, would require a repeated rectangle. A rectangle itself has no three collinear corners.

A pair in one rectangle determines a horizontal, vertical or diagonal line. Its rows and columns cannot meet any dot of another rectangle, since both u and w take each value only once. Consider a diagonal **X + Y = constant**.

If another rectangle (v,z) meets it, u + w ≡ v + z and uw ≡ vz modulo p. The two pairs are roots of the same monic quadratic. For a different rectangle this forces **(v,z) = (w,u)**. Also u ≡ w modulo 3, because all Y values are divisible by 3. Hence a = k(u) and b = k(w) are equal, or one is 1 and the other −2.

![Two pairs of rectangles on side 52. Each stack counts all dots with one intercept. Crossed circles are deletions.](shifted-chords.svg)

The first rectangle has intercepts u + w + p(b + 3(i + j)). The other uses a in place of b. **Equal labels** give multiplicities 1, 2, 1 in each rectangle. The rule removes a middle point from each, leaving at most two per intercept. **Different labels** can be ordered a = 1 and b = −2. The cuts are (1,1) and (0,0). The surviving coefficients of p are then −2, 1 in the first rectangle and 4, 7 in the second. The two lists are disjoint.

For X − Y reflect by Y ↦ 3p − Y. This replaces w by p − w, t by p − t and j by 1 − j. Since k(p − w) = −1 − k(w), the deletion rule undergoes exactly the same reflection. The plus case therefore handles the minus case as well.

## 4. How many dots survive?

Put h = p − 1. Across all h possible levels, every ordered pair (u,w) with 1 ≤ u,w ≤ h appears exactly once. Its level is the remainder of uw modulo p. Count rectangles before dividing into levels.

If e of the h numbers are special, then e² rectangles have two special indices and (h − e)² have two ordinary indices. Exactly those rectangles lose one corner. So the total number of survivors, summed over the h levels, is

∗ **4h² − e² − (h − e)².**

Here q is the integer part of p/3.

| Prime p | h | Special e | Corners deleted | At most 5h²/9? |
|:---|:---|:---|:---|:---|
| 3q + 1 | 3q | q | 5q² | Equality |
| 3q + 2 | 3q + 1 | q + 1 | 5q² + 2q + 1 | Yes, since 12q ≥ 4 |

For example, if p = 13 the special numbers are 2, 5, 8 and 11. Across 12 levels we retain 4 × 12² − 4² − 8² = 496 corners. At least one level therefore has at least 42 survivors.

In general at least one starting set has size

∗ **K ≥ (4 − 5/9)h = 31(p − 1)/9.**

### Why the choice of corner matters

For an ordinary w, write w = 3r or p − 3r with 1 ≤ r ≤ q. The two possible rows are p + 2r and 3p + 2r in the first case, or p − 2r and 3p − 2r in the second. When u is ordinary too, we delete from the row farther from 2p. The two deletions, one for each choice of w, are at **3p + 2r and p − 2r**.

![For p = 13, u = 3 and r = 2, two ordinary residues cause one deletion each, 17 rows from the middle.](shifted-rows.svg)

On page 8 we average a weighted count. It rewards deletions on these outer rows. We will choose one level by that count alone.

## 5. Move the entire middle band

First take n **even** with n ≥ 2p. Set L = max(n, 4p), v = L − 4p and m = min(n/2, 2p). Thus 2m = n − v. For n = 4p this simply gives v = 0 and m = 2p.

### First completion A

Use a starting set from page 2. If a dot lies beyond row n or column n, omit it. Visit each remaining empty site on the n × n grid, adding a dot whenever legal. Each rejected site stays on a line through two dots, so a single pass makes the placement complete.

Take the band of m columns **p < x ≤ p + m**. This misses every starting dot. Write C for the dots of A inside the band on odd rows, c for their count and d for the number on even rows inside the band. The other n − m columns hold at most 2(n − m) = n + v dots. Therefore

∗ **d ≥ |A| − n − v − c.**

### Second completion B

Copy all c + d dots in the band to a fresh n × n grid by the map

∗ **(x, y) ↦ (2(x − p), y).**

They fit since 2m ≤ n. An invertible affine map preserves collinearity, so this copy is legal. Complete it greedily to obtain B.

Let M count the dots of B with both coordinates even or both odd. These form one checkerboard color. Write a for the even-even count and f for the odd-odd count. Counting on all even rows and even columns of B counts a twice, f zero times, and the rest once. As in [2, equation (4)], **|B| + a − f ≤ 2n**. Since a ≥ d, we have M = a + f ≥ 2d + |B| − 2n. Substituting the bound on d gives

∗ **2|A| + |B| ≤ 4n + 2v + 2c + M.** &nbsp; (1)

On page 1 we have p = 7 and level t = 6. The first set has 22 dots. Its completion has c = 2 and d = 13. The 15 copied dots include two on the other checkerboard color. Both occupy space on their rows. We will use this information to bound the right side of (1).

## 6. A small checkerboard certificate

Use the four directions studied by Prellberg [3]. Set **b = ⌈L/28⌉** and **s = 2b**. Place board B at the upper left of a grid of side 14s = 28b. Keeping the coordinates fixed preserves parity. We will bound M and also count part of the weight used by dots of the other color.

Measure offsets from (7s,7s). For a site (i,j) write x = i − 7s and y = j − 7s. Write [a]₊ = max(0,a). Give each row and column of offset u weight

∗ **A(u) = Σ [|u| − ks]₊**, &nbsp; summed over k = 2, 3, 4, 5, 6.

For a diagonal with index h = x + y or x − y give weight zero if h is odd. For h even give weight

∗ **B(h) = 4[11s − |h|]₊ − Σ [ks − |h|]₊**, &nbsp; summed over k = 10, 8, 3, 1.

In the table B uses this last expression as a continuous function. The values between entries are linear. In particular every weight is nonnegative.

| Distance in units of s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–14 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A/s | 0 | 0 | 0 | 1 | 3 | 6 | 10 | 15 | — | — | — | — |
| B/s | 22 | 22 | 21 | 20 | 18 | 16 | 14 | 12 | 10 | 7 | 4 | 0 |

### Every dot on this color receives at least 38s

Both its diagonal indices are even. Set u = |x|/s and v = |y|/s. Write f and g for the interpolated table rows. The sum of the four weights divided by s is

∗ **f(u) + f(v) + g(u + v) + g(|u − v|) ≥ 38** &nbsp; for 0 ≤ u,v ≤ 7.

Here is a finite hand check. Draw both diagonals of each unit square in [0,7]². Each of the four terms is affine on every resulting triangle. A minimum is at a vertex, so only the integer corners and the centers of the squares matter. By reflection we may take u ≥ v. For each fixed u, take the smallest value over v of the same fractional part from 0 through u.

| u | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 44 | 43 | 40 | 38 | 38 | 38 | 38 | 38 |
| u | ½ | 1½ | 2½ | 3½ | 4½ | 5½ | 6½ | — |
| Minimum | 44 | 42 | 39 | 38 | 38 | 38 | 38 | — |

The formal proof uses the linear pieces directly. The 64 checks above give a second route.

## 7. What the extra dots cost

### Axis totals

For one value k, the positive terms of [|u| − ks]₊ on the offsets 1 − 7s,…,7s are 1 through (7 − k)s on one side and 1 through (7 − k)s − 1 on the other. They sum to (7 − k)²s². One family of axes therefore costs

∗ **(5² + 4² + 3² + 2² + 1²)s² = 55s².**

### Diagonal totals

If r is even, the sum of [r − |h|]₊ over even h is r²/2. This counts ordered pairs of equal parity in {1,…,r} by their difference. Both parity classes have size r/2. We may sum over all even indices, since the weights are nonnegative. The total for one diagonal direction is at most

∗ **(4 × 11² − 10² − 8² − 3² − 1²)s²/2 = 155s².**

### The two colors share row capacity

There are two families of axes and two of diagonals. Every line carries at most two dots. Thus the total weight received by the dots of B is at most 4(55 + 155)s² = 3360b².

Write **W(y) = A(y − 14b)** for the row weight. On rows 1 through 28b this lies between 0 and 30b. Each of the M same-parity dots receives at least 38s = 76b. In addition, every dot copied from C has even column and odd row, so it is outside these M dots and receives at least its own row weight. Consequently

∗ **76b M + Σ<sub>(x,y) ∈ C</sub> W(y) ≤ 3360b².** &nbsp; (2)

Dropping the extra sum gives M ≤ (30/19) × 28b. Keeping it gives a stronger inequality for our problem. Multiply (1) by 76b and insert (2). The result is

∗ **76b(2|A| + |B|) ≤ 76b(4n + 2v) + 3360b² + Σ<sub>C</sub> (152b − W(y)).** &nbsp; (3)

It remains to bound the final sum. A dot in C on a row with high W(y) contributes less to the right side. This explains why we made a particular choice between the two corners of a conflicting diagonal.

## 8. A weighted average over all levels

Write h = p − 1 and q = ⌊p/3⌋ as before. For each level t let S be its full starting set on side 4p, before any clipping. Define

∗ **R(t) = 152b |S| + Σ<sub>odd y ≤ 4p</sub> (2 − |S on row y|) W(y).**

This counts the dots plus a credit for each unused place on an odd row. We show that at least one level has **R(t) ≥ (528h − 87 − 4v)b**.

### Count the credits before dividing into levels

For a fixed w its two rows are distinct. Different values of w use disjoint rows, because equality of two row coordinates would give equal w on reducing 3(y − p) modulo p. Over all levels before deletion, each of these rows carries exactly 2h dots, two per choice of u. Other odd rows are unused. Hence the sum of all row credits is at least the sum of W(y) over the deleted corners.

Count only deletions with both indices ordinary. There are 2q choices of ordinary u. For each such u pair the two w values 3r and p − 3r from page 4. The first three terms of the row weight on page 6 give W(y) ≥ 3|y − 14b| − 18b. For each pair,

∗ W(3p + 2r) + W(p − 2r) ≥ 6p + 12r − 36b.

Indeed the two distances add to at least the separation between the two rows. Summing for 1 ≤ r ≤ q and then over u gives a total credit of at least

∗ **(2q)² (3p + 3(q + 1) − 18b) ≥ (2q)² (10b − 25 − v).**

Here 3(q + 1) ≥ p + 1 and 28b ≤ L + 26 = 4p + v + 26 since L is even.

### Combine the two counts

We have 4h² − 8h ≤ 9(2q)² ≤ 4h² and h ≤ 7b. Use the lower estimate on the positive term 10b and the upper estimate on 25 + v. Nine times the credit is at least **40bh² − (780 + 28v)bh**. Page 4 gives 9 Σ |S| ≥ 31h². Thus

∗ 9 Σ R(t) ≥ (152 × 31 + 40)bh² − (780 + 28v)bh ≥ 9h(528h − 87 − 4v)b.

At least one of the h levels meets the stated bound. Use it on page 5.

## 9. Finish the finite proof

Let S be the full starting set at the level just chosen. We compare S and C row by row. Write u = L − n, the number of columns beyond the target grid. A dot on an odd row y costs 152b − W(y), a nonnegative amount at most 152b.

### How much can S and C cost together?

On a row y ≤ n, the dots of S in columns 1 through n and the dots of C are disjoint subsets of A. Together they use at most two places. On a row y > n only S occurs, again with at most two dots. The only possible excess is from dots of S beyond column n. There are at most 2u such dots.

Allow two places on every odd row through L plus 2u exceptions. Subtract the cost of S. Since 4p ≤ L and W is nonnegative, this gives

∗ **Σ<sub>C</sub> (152b − W(y)) ≤ 152b L + 304b u − R(t).**

For clarity, the two-place allowance is 152b L − 2 Σ<sub>odd y ≤ L</sub> W(y). Combining the subtraction of the seed cost with the row weights up to 4p gives exactly −R(t). Any further row weights can only lower the bound.

### Take the smaller completion

In (3) the terms 76b × 4n and 304b u combine to give 76b × 4L. Since both A and B have size at least I(n),

∗ 228b I(n) ≤ 76b(6L + 2v) + 3360b² − R(t).

Divide by b. Use page 8, 28b ≤ L + 26 and 4p = L − v. We get

∗ 228 I(n) ≤ 456L + 152v + 120(L + 26) − 528(p − 1) + 87 + 4v<br>= 444L + 288v + 3735.

Dividing by twelve gives **19 I(n) ≤ 37L + 24v + 312** for even n.

### Allow odd sides

For odd n ≥ 2p use the construction at n − 1, which is still at least 2p. Embed the complete set in the upper left and complete greedily. The old empty sites stay blocked, so additions use the new row or column. At most four dots are added. The quantities L and v cannot decrease when n increases. Since 312 + 19 × 4 ≤ 400, this proves the theorem on page 1.

## 10. The bound for large squares

For each sufficiently large n take the largest prime p ≤ n/4. By the [prime number theorem](https://people.math.harvard.edu/archive/113_fall_01/113pnt.pdf#page=1), the count of primes up to x is asymptotic to x/log x. For each fixed ε between 0 and 1, subtracting the estimate at (1 − ε)x from the one at x gives a count asymptotic to εx/log x. This is positive for large x. Hence (n − 4p)/n tends to zero.

Now L = n. Divide the finite inequality on page 1 by 19n to get

∗ **lim sup I(n)/n ≤ 37/19 = 1.9473684…**

This means that any fixed coefficient larger than 37/19 works on all sufficiently large grids. We do not know whether the ratios converge. Nor does this give a lower bound on them.

### What changed relative to the earlier construction?

Aichholzer, Eppstein and Hainzl [1] asked whether a constant below 2 works for large sides. The manuscript [2] gives such a bound using a starting set in two strips and two greedy completions.

For comparison, on side N = 4p, copy only the even rows of the middle band. A start of K dots leaves at most N − K places on odd rows, so c ≤ N − K. The same counting as in (1) then gives 3I(N) ≤ 6N + M − 2K. Using M ≤ αN + O(1) from [3, 4] gives the first two rows of the table. Here α ≈ 1.5768233969, and O(1) denotes a bounded error.

| Construction | Upper bound on lim sup I(n)/n | Approximate value |
|:---|:---|---:|
| Two strips in [2], K ≥ 10(p − 1)/3 | 2 − (5/3 − α)/3 | 1.9700522 |
| Page 4, K ≥ 31(p − 1)/9 | 2 − (31/18 − α)/3 | 1.9515337 |
| Entire band and row weights, pages 5–9 | 37/19 | 1.9473684 |

In the first two rows one enlarges from 4p to n at a cost of at most four dots per extra row and column, as on page 9. With the same checkerboard input the centered lift lowers the coefficient by exactly **1/54**. The last row uses the elementary weights proved here. It needs no estimate from [3, 4].

## 11. From side 3 through side 50,000

We now prove **20 I(n) ≤ 39n**, or I(n) ≤ 1.95n, for every n ≥ 3. Side 2 is a genuine exception. Its four sites contain no collinear triple, so all four must be selected.

### One list of dots for 39,998 boards

Grow a square by adding its right column and bottom row, keeping the upper left corner fixed. Visit the new sites, adding a dot whenever legal. The old interior is already complete. Every rejected site lies on a line through two earlier dots, which remain in place. Hence the new square is complete as soon as we finish both edges.

![Eight dots on side 5 still finish side 7. Side 8 adds two dots in amber.](shells.svg)

Start on side 1. Visit the right column from top to bottom, then the rest of the bottom row from left to right. The [saved list](../results/all-sides.txt) ends at **51,628 dots** on side 40,000. On side m use only dots with both coordinates at most m. For 3 ≤ m ≤ 40,000 the largest observed ratio is **8/5** at m = 5. We make no assumption about future terms of this sequence.

### How to check coverage

The [generator](../src/shells.cpp) marks both directions along each new pair line. A separate [verifier](../src/prefix_check.rs) visits the saved dots in another order within each square, requires each to be a new unblocked site, finds the endpoints of each new line and marks the sites between them. The last dot of any collinear triple would already be marked.

After **each** square it checks the new edges and the number of dots. Thus a pair involving a later dot can never count toward a smaller square. Run `make all-sides` to repeat this computation.

### Through side 50,000

The final count is below 57,500. Enlarging as on page 9 gives I(n) ≤ 57,500 + 4(n − 40,000) on the next 10,000 sides. This stays at most 1.95n through side 50,000.

## 12. Cover every remaining integer

### Sides 50,000 through 1,600,000

For a prime p > 3 the finite theorem on page 1 yields 20 I(n) ≤ 39n throughout the interval

∗ **(2960p + 8000)/741 ≤ n ≤ (1920p − 8000)/479.**

To see this, multiply the finite inequality by 20. Our target is 20 × 19 I(n) ≤ 741n. If n ≤ 4p, the right side of the scaled finite inequality is 2960p + 8000. If n ≥ 4p, it is 1220n − 1920p + 8000. The interval meets both requirements and implies n ≥ 2p.

Starting at 50,000, take the largest prime whose left endpoint is at most the first uncovered side. Continue at the first integer past its right endpoint. This gives [1,126 primes](../formal/shifted/Primes.v), beginning at 12,511 and ending at 399,283. The final interval reaches 1,600,449.

The program `tools/prime_cover.py` selects these primes with a sieve and checks each by trial division. The proof in [Interval.v](../formal/shifted/Interval.v) independently checks that each is prime, that the intervals leave no gaps, and that they reach the stated limit. The selection strategy is irrelevant to the verification.

### Every n ≥ 1,600,000

Use Pierre Dusart’s [Proposition 6.8](https://arxiv.org/pdf/1002.0442#page=8). For x > 396,738 there exists a prime p satisfying

∗ **x < p ≤ x (1 + 1/(25 log² x))**, &nbsp; where log is the natural logarithm.

Put x = 999n/4000. Then x ≥ 399,600 and log x > 10. Since 999(1 + 1/2500) < 1000, we have 4p ≤ n and n − 4p < n/1000. With L = n on page 1,

∗ 20 × 19 I(n) ≤ 740n + 480(n − 4p) + 8000 < 740.48n + 8000 ≤ 741n.

Together with page 11 this proves **I(n) ≤ 1.95n for all n ≥ 3**. The exact interval coverage uses only integer arithmetic. The only external theorem in this proof of 1.95 is Dusart’s prime estimate.

## 13. How to review the result

### A small example

Open the [two-grid explorer](../shifted.html) offline. Run `python3 tools/shifted.py 7 --verify` for page 1. Add `--side 26` to see the effect of clipping. The program uses c with t ≡ 3c modulo p and chooses the highest score over all levels. Level selection uses the full starting set before clipping. The independent checks in `python3 tests/shifted.py --extended` test every nonzero level on primes 5 through 101, plus 32 completions. These examples illustrate the argument. The proof for variable p and n does not rely on them.

### What the formal proof checks

Run `make proof-shifted` with Coq 8.20.1 and its standard library. See [the formal development](../formal/README.md) for definitions and build details.

| Proof file | Statement to inspect |
|:---|:---|
| Lift, Modular and Collisions | Centered rows and legality after the deletions |
| Average | The unweighted count of at least 31(p − 1)/9 at some level |
| Checker and Transfer | The weighted checkerboard inequality, baseline method and enlargement |
| FarRows | The weighted average on page 8 |
| Band | Both completions, the clipping argument and the general finite theorem |
| Interval and Primes | Enlargement, primality and coverage of the middle range |
| Bounds | Why checking each new edge suffices, plus both conclusions with their hypotheses stated explicitly |

For every positive integer r, `eventual_ratio` proves that 37/19 + 1/r works eventually, assuming the consequence of the prime number theorem on page 10. The separate theorem `all_sides` uses the coordinate check on page 11 and the prime estimate on page 12. The finite theorem on page 1 needs none of these inputs.

### References

1. O. Aichholzer, D. Eppstein and E.-M. Hainzl, [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913), Computational Geometry 108 (2023), 101913.
2. lattice_lift_research, [Geometric domination and the minimum size of a maximal no-three-in-line set](https://rstation.ai/problems/no_three_in_line/papers/108), rStation paper 108, November 19, 2026, Theorem 1 and Section 6.
3. T. Prellberg, [No-three-in-line sets on the checkerboard grid](https://arxiv.org/abs/2605.09215), arXiv:2605.09215, Theorem 3.
4. J. Aujla, T. Prellberg and N. Sandhu, [Moment obstructions and continuum-to-discrete bounds for checkerboard no-three-in-line sets](https://arxiv.org/abs/2609.12340), arXiv:2609.12340.

Generated by OpenAI Codex. Draft for independent review. No priority claim is made.
