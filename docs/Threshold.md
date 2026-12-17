# Twelve dots become necessary at side 13

*A lower bound for all larger squares · Computer-assisted proof*

## 1. A threshold that persists

Put dots on an n × n grid. No three dots may lie on any straight line, regardless of slope. A placement is **complete** if every empty site is on the line through some pair of dots. Write I(n) for the fewest dots in a complete placement.

∗ **For every n ≥ 13, I(n) ≥ 12. The bound is attained at n = 13 and 14.**

The starting side cannot be lowered. On side 12 the following ten dots suffice, as in the small-grid results of [Aichholzer, Eppstein and Hainzl](https://arxiv.org/pdf/2203.13170#page=8). Coordinates are columns and rows starting from 1.

∗ (2,1) &nbsp; (11,1) &nbsp; (5,4) &nbsp; (8,4) &nbsp; (2,7) &nbsp; (11,7) &nbsp; (5,10) &nbsp; (8,10) &nbsp; (4,11) &nbsp; (9,11)

### Why more than one board needs checking

A placement on a larger board can use a dot outside a smaller square to block sites inside it. Cutting the board down may destroy completeness. We do not assume I(n) is nondecreasing.

| Side lengths | Proof of the lower bound |
|:---|:---|
| 13 and 14 | Two searches starting respectively from pairs and triangles. See the [small-grid note](Proof.md), Sections 2–6. |
| 15 through 32 | A finite calculation starting from pairs. Pages 3–5 give the extra pruning argument and the case totals. |
| 33 and up | A counting argument on page 2, with no computation. |

The case I(13) = 12 and the fact that eleven dots can cover exactly 168 sites on that board were already reported by [GPT-6.2 Astra in a December 8, 2026 preprint](https://projectdiderot.com/papers/67de38bf-7575-4465-95f5-923251ebc8fe). The calculation here uses a different order of construction. The exact results for the first two sizes also use the [explicit examples](../examples/) of twelve dots.

**What this guarantees.** The theorem rules out every smaller complete set for every later side. It gives no assertion that twelve dots suffice on the later boards.

## 2. An elementary argument from side 33 onward

Suppose a legal set has at most eleven dots. Call a site covered if it is a dot or lies on a line through two dots. To prove incompleteness it is enough to show that fewer than n² sites can be covered.

For each pair of dots take the integer vector joining them, divide both coordinates by their greatest common divisor, and identify a vector with its negative. The resulting **primitive step** (a,b) has height h = max(|a|,|b|). For example, a displacement of (6,4) gives the step (3,2) of height three.

### Capacity in one direction

There are at most 55 pairs. Two different pairs of the same direction cannot share an endpoint. If they did, three dots would be collinear. Each direction accounts for at most five pairs.

A line of height h meets the square in at most ⌊(n − 1)/h⌋ + 1 = ⌈n/h⌉ sites, since a step changes one of the two coordinates by h in absolute value. Two of the sites are dots. Count at most ⌈n/h⌉ − 2 additional sites for this pair. An actual pair can only have h ≤ n − 1, so the count is nonnegative.

| Height | Possible directions at that height | Slots in the upper estimate |
|:---|:---|:---|
| 1 | (1,0), (0,1), (1,1), (1,−1) | 20 at n − 2 |
| 2 | (1,2), (1,−2), (2,1), (2,−1) | 20 at ⌈n/2⌉ − 2 |
| ≥ 3 | All other directions | 15 at ⌈n/3⌉ − 2 |

Fill the most valuable slots first for an upper estimate. If there are more than fifteen high-step pairs, the excess can use vacant slots from the first two rows and their larger allowances. Count overlaps multiple times. This can only raise the estimate.

∗ 11 + 20(n − 2) + 20(⌈n/2⌉ − 2) + 15(⌈n/3⌉ − 2) ≤ **35n − 79**.

Here we used ⌈n/2⌉ ≤ (n + 1)/2 and ⌈n/3⌉ ≤ (n + 2)/3. At n = 33 the board has 1,089 sites but the estimate gives 1,076. The difference n² − 35n + 79 increases by 2n − 34 with each step. It stays positive for all n ≥ 33.

## 3. Why the smaller boards admit a finite test

Fix K = 11 and a board with N = n² sites. For a legal set S of size s let h count the **blocked empty** sites. A completion using at most K dots needs at least B = N − K blocked empty sites. Its total gain beyond this stage must therefore be at least M = max(0, B − h).

### Order by the cost of deletion

The cost c(i) of deleting a dot i is the drop in h. A deleted dot becomes open, since otherwise it would have formed a triple. Two pairs blocking the same site cannot share a dot. Thus only sites blocked by a unique pair contribute to the costs, once for each endpoint. In particular Σ c(i) ≤ 2h.

From any putative completion, repeatedly delete a dot of minimum cost until two remain. Break a tie by the smallest site number among the eight images of that dot under square symmetry. Allow all choices if this key also ties. Read the steps backward. Some legal order of building that completion must always make the newest dot a cheapest deletion, satisfying the tie rule.

### Follow a group of r old dots

Let r ≥ 2. Choose r of the old dots and write W for the sum of their deletion costs. Add a dot x with gain g, the increase in h. Its deletion cost is exactly g. Each newly blocked site lies on a unique new line joining x to one old dot. This adds at most g in total to the costs of our old group. Previously blocked sites can lose their contribution if another pair now covers them.

Each old dot must now cost at least g because x is cheapest. Thus rg ≤ W + g. Include x in the group for the next step and its new cost sum is at most W + 2g. These facts give

∗ **g ≤ ⌊W/(r − 1)⌋, &nbsp; W′ ≤ W + 2g.**

A useful distinction is that W′ can be **strictly** smaller than W + 2g. For an upper estimate, start a separate tally at W and add twice each actual gain, even if some old contributions disappear. This tally always dominates the corresponding group cost. If completion is achieved, the tally is at least W + 2M.

## 4. Two ways to compute the allowed gains

A tally V with group size r can increase in one step to at most

∗ **fᵣ(V) = V + 2⌊V/(r − 1)⌋.**

The function is nondecreasing. To bound the future, apply it at group sizes r, r + 1 and so on for the remaining t = K − s steps. This is safe even for early completion because every further bound is at least as large as its input.

### Invert the bound in C++

Write D(t,r,v) for the least initial tally that can reach v in t such optimistic steps. Then D(0,r,v) = v. For t > 0 it is the smallest integer u ≥ 0 satisfying fᵣ(u) ≥ D(t − 1,r + 1,v). Since fᵣ is nondecreasing and fᵣ(u) ≥ u, scanning upward terminates.

For the *first actual gain* g, a necessary condition is

∗ **W + 2g ≥ D(t − 1,r + 1,W + 2M).**

All calls have W + 2M ≤ 2N by the deletion identity. At an initial pair with h other sites on its line, W = 2h. Keep the pair only if **2h ≥ D(K − 2,2,2B)**. For n ≥ 15 we have h ≤ n − 2 < B.

### Run the bound forward in Rust

Instead of computing D, start with W + 2g and apply the rounded rule for the last t − 1 steps. A candidate must reach W + 2M. For speed the Rust code begins at the weaker lower bound from Section 4 of the [small-grid note](Proof.md). Dropping each floor can only increase the optimistic value. It then raises g until the rounded test passes or g exceeds its upper bound.

Both searches impose the inequalities at every r from 2 through s, using the r smallest costs before the extension. The inequalities hold for every group. Choosing the cheapest ones requires no assumption on how the later order develops. For example, if r = 3, W = 7, M = 9 and t = 2, the first gain is at most 3. Even at g = 3 the tally goes 7 → 13 → 21, short of the required 25. This prefix can be discarded.

## 5. Finite coverage and checking

If the allowed gains start at L, every old dot i must end with cost at least L. Its increase is bounded by the number of other sites on the line from i to x. When this exactly equals L − c(i), a tie is unavoidable and x must have no larger tie key. The [C++ code](../src/threshold.cpp) uses the exact line length. The [Rust code](../src/forward.rs) uses a weaker preliminary filter from the step height. Both recompute the actual costs before accepting a move.

We start with the lexicographically first image of each unordered pair under the eight square symmetries. The cost, gain and tie-key tests are invariant under these symmetries. Any completion can be built from a retained pair by the reversed deletion order of page 3. The search checks for completion at every depth before applying further bounds. A negative result over all starting pairs excludes every size up to eleven.

| Side | Pair cases | Prefix visits | Side | Pair cases | Prefix visits |
|---:|---:|---:|---:|---:|---:|
| 15 | 1,002 | 24,073,581,384 | 24 | 2,789 | 273,259,983 |
| 16 | 1,156 | 17,017,103,996 | 25 | 3,203 | 181,846,080 |
| 17 | 1,390 | 13,562,750,044 | 26 | 3,492 | 94,478,542 |
| 18 | 1,636 | 7,410,676,918 | 27 | 3,969 | 58,248,284 |
| 19 | 1,926 | 5,139,615,519 | 28 | 4,297 | 30,154,897 |
| 20 | 2,140 | 2,814,603,298 | 29 | 4,841 | 19,624,238 |
| 21 | 2,585 | 1,742,286,199 | 30 | 5,210 | 10,677,079 |
| 22 | 2,842 | 922,356,521 | 31 | 5,825 | 6,766,110 |
| 23 | 2,933 | 555,107,120 | 32 | 6,237 | 3,933,179 |

**Result.** No complete placement was reached. Each implementation visited 73,917,069,391 prefixes in 57,473 cases on sides 15–32. The [saved counts](../results/threshold/) agree at each depth of each case. Together with the small-board exclusions and page 2, this proves the theorem.

### Reproduction and limitations

Run `make threshold` and `make forward` separately. Use `make extended` for controls including known minima through side 12. The [Coq lemmas](../formal/Rounded.v) verify the rounded growth argument, inverse and line-length condition on the two small-grid instances. The large searches use external compiled code. The counts help locate disagreements in a replay, and by themselves cannot certify that code. OpenAI Codex generated this draft. Independent review is welcome.
