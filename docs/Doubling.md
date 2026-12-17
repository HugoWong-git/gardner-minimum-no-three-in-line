# How few dots can finish a square grid?

*A theorem for three board sizes · Discrete geometry · Draft for independent review*

## 1. Start with any size

Place dots on an m × m grid of sites. No three dots may lie on a straight line. **All slopes count.** A placement is **complete** if adding any new dot would break this rule. Equivalently, every empty site must lie on the full line through some pair of dots. Let I(m) be the fewest dots in a complete placement.

**Theorem.** Choose any positive integer n. At least one of the boards with side lengths **n, 2n and 4n** has a complete placement using at most 61/36 times its side length.

∗ **min { I(n)/n, I(2n)/(2n), I(4n)/(4n) } ≤ 61/36 < 1.7.**

Why is this interesting? A row can hold at most two dots, giving the immediate bound 2m. The theorem saves more than 15% of that allowance on at least one of every three sizes related by doubling. In particular, it gives infinitely many such sizes.

![A complete set of six dots on side 3, extended to seven dots on side 6 and sixteen on side 12.](doubling.svg)

### A construction you can try

Begin with any complete placement on side n. Double both coordinates of each dot, counting columns and rows from 1. This preserves straight lines and introduces no triple. On the new board, add legal dots in any order until no move remains. Double and fill a second time. Each stage stops because its board is finite.

In the example the first six dots are green. The second board adds one amber dot. The last adds nine blue dots. The resulting ratios are 6/3, 7/6 and 16/12. The last two meet the bound.

The proof works for **every choice** made in these two extensions. The small illustration is the only example needed. The result for arbitrary n follows by counting on the last board.

## 2. What the final board remembers

Let p, q and r be the three dot counts in order. Every site of a completed board is either a dot or already blocked by a pair. After doubling, a blocked site stays blocked at its new coordinates because the same pair still covers it. Thus on the final board the dots with both coordinates even are exactly the q dots carried over from the second board. Among them, the dots with both coordinates divisible by four are exactly the p original dots.

### A shorter argument giving 12/7

On a board of even side m, write a for the number of dots whose coordinates are both even, d for the number with both odd, and s for the total. There are m/2 even rows, each with at most two dots. The same holds for even columns. Adding the two counts gives

∗ **s + a − d ≤ 2m**, &nbsp; so &nbsp; **d ≥ a + s − 2m**.

On side 2n this gives at least p + q − 4n dots with both coordinates odd. Together with the p even-even dots, at least 2p + q − 4n dots have coordinates of the same parity. On doubling again, each of those dots lies on **two** diagonals of the form

∗ **i + j divisible by 4** &nbsp; or &nbsp; **i − j divisible by 4**.

Indeed, if i and j have the same parity, both 2i + 2j and 2i − 2j are multiples of four. On side 4n at least q + r − 8n dots have both coordinates odd. Each of these lies on **one** of the special diagonals, because one of the sum and difference is divisible by four and the other leaves remainder two.

There are 2n possible sums divisible by four, from 4 to 8n. There are 2n − 1 possible differences, from −4n + 4 to 4n − 4. Each of these 4n − 1 lines contains at most two dots. Counting incidences gives

∗ 2(2p + q − 4n) + (q + r − 8n) ≤ 8n − 2, &nbsp; hence **4p + 3q + r ≤ 24n − 2**.

If all three ratios were at least 12/7, the left side would be at least (4 + 6 + 4)(12/7)n = 24n. This contradiction gives the weaker bound with very little calculation.

### The stronger target

We will prove **8p + 8q + 3r ≤ 61n**. The left side divided by n is 8(p/n) + 16(q/(2n)) + 12(r/(4n)). The weights 8, 16 and 12 add up to 36. The smallest ratio cannot exceed the weighted average, so this proves the theorem on page 1.

## 3. How to weigh the lines

Give every dot on the final board three points. Give it eight more if both its coordinates are even, and another eight if both are divisible by four. Thus the total score is exactly 3r + 8q + 8p.

![The score of a dot depends on the remainders of its coordinates. The diagram on the right shows the two special diagonal families.](rewards.svg)

We assign nonnegative weights to rows, columns and the two diagonal families. We need two facts. The four lines through any site together pay at least the score of a dot there. And twice the total weight of all lines is at most 61n. The factor two comes from allowing at most two dots per line. Pages 4 and 5 verify these facts.

### The weights

Index a site by (i,j), with both indices from 1 to 4n. Set x = (i − 2n)/(2n) and y = (j − 2n)/(2n). Each lies between −1 and 1. Write [z]₊ = max(0,z).

For a column i, use a base weight of **0 if odd, 3 if even but not divisible by four, and 7 if divisible by four**. Add F(|x|), where **F(t) = [2t − 1]₊**. Use the same rule for row j with y.

For a diagonal use its signed index h = i + j − 4n or h = i − j. Put t = |h|/(2n).

| Index h | Weight |
|:---|:---|
| Odd | 0 |
| Remainder 2 modulo 4 | [1 − t]₊ |
| Divisible by 4 | 3 − t − 2[t − 3/2]₊ |

At t = 2 the last expression is zero. All weights on the board are nonnegative.

## 4. Every dot gets its full score

![Axis and diagonal weights as functions of distance.](line-weights.svg)

If one coordinate is even and the other odd, the even line alone pays at least three. In every other case both diagonal indices are even. Put s = |x + y| and t = |x − y|. These are the two diagonal distances from the table.

### Why the distance adjustments work

Let a = max(|x|,|y|) and b = min(|x|,|y|). In some order, s and t are a + b and a − b. Hence s + t = 2a, and only a + b can exceed 3/2. Since a ≤ 1, we have 2[a + b − 3/2]₊ ≤ [2b − 1]₊. Also [2a − 1]₊ ≥ s + t − 1. Adding,

∗ F(|x|) + F(|y|) ≥ s + t − 1 + 2[s − 3/2]₊ + 2[t − 3/2]₊.

The diagonal with distance s pays at least C − s − 2[s − 3/2]₊, where C equals 3 for a multiple of four and 1 for the other even indices. The same holds for t. Therefore the combined payment is at least the two axis bases plus the two values of C, minus one.

| Coordinate types | Axis bases | Diagonal constants | Guaranteed | Needed |
|:---|---:|---:|---:|---:|
| Both odd | 0 + 0 | 3 + 1 | 3 | 3 |
| Both 2 modulo 4 | 3 + 3 | 3 + 3 | 11 | 11 |
| One 0, one 2 modulo 4 | 7 + 3 | 1 + 1 | 11 | 11 |
| Both 0 modulo 4 | 7 + 7 | 3 + 3 | 19 | 19 |

For example, at (4,2) the sum and difference both leave remainder two. The bases pay ten. The two diagonal constants and the adjustment guarantee at least one more. This completes the site check.

## 5. Adding all the weights

Multiply all weights by 2n. They now have integer values. We will show that one family of axis lines has total 22n², and one family of diagonal lines has total at most 17n²/2.

### Rows and columns

Among the 4n column indices there are n of each remainder modulo four. Their scaled base weights sum to 2n × n × (0 + 3 + 0 + 7) = 20n². The extra weights are [2|i − 2n| − 2n]₊. On the two sides the positive terms sum to

∗ 2(1 + ⋯ + n − 1) + 2(1 + ⋯ + n) = 2n².

This gives 22n². Rows give exactly the same total.

### A counting identity for the diagonals

Let Tₖ(m) be the sum of [m − |h|]₊ over all integers h divisible by k. This counts ordered pairs of numbers from 1 to m with equal remainders modulo k. Indeed, exactly [m − |h|]₊ pairs have difference h.

If the k remainder classes have sizes c₁,…,cₖ, then Tₖ(m) = Σ cᵢ² ≥ m²/k. Subtracting m²/k leaves the sum of the squares (cᵢ − m/k)². Equality holds whenever k divides m.

For h divisible by four, the scaled diagonal weight equals **3[4n − |h|]₊ − 2[3n − |h|]₊**. Expand it separately for |h| ≤ 3n and 3n ≤ |h| ≤ 4n to check this. The sum of these weights is at most

∗ 3T₄(4n) − 2T₄(3n) ≤ 12n² − 9n²/2 = 15n²/2.

For h even but not divisible by four, the scaled weight is [2n − |h|]₊. These weights contribute T₂(2n) − T₄(2n) ≤ 2n² − n². The odd indices contribute zero. Together this gives the claimed 17n²/2 for each diagonal family.

### Finish the proof

Each of the four families has at most two dots on any line. The total scaled score is therefore at most 2 × (2 × 22n² + 2 × 17n²/2) = 122n². Divide by 2n to get **8p + 8q + 3r ≤ 61n**. Page 2 converts this into the required bound. No search or estimate for large n is needed.

## 6. Consequences and limits

Write H(n) for the **largest** size of a legal placement, and R(n) = I(n)/n. A largest placement is automatically complete. Start the construction with such a placement. The two later placements have at least I(2n) and I(4n) dots respectively, so

∗ **8H(n) + 8I(2n) + 3I(4n) ≤ 61n.**

This connects two different problems. A larger possible starting set forces at least one of the next two boards to admit a relatively small complete set.

### At least one in seven sizes in the long run

Call m good if 36I(m) ≤ 61m. Among the integers through N take every n with N/8 < n ≤ N/4. The triples (n, 2n, 4n) are disjoint since the three positions occupy disjoint ranges. Each triple gives at least one good size.

Repeat below N/8, then below N/64, and so on. For any fixed number j of stages, dividing the resulting count by N and letting N grow gives a lower limit at least 1/8 + 1/64 + ⋯ + 1/8ʲ. Letting j grow gives **lower density at least 1/7**. This is a statement about proportions, with no assertion that exactly one size out of any seven consecutive sizes is good.

### Two sizes instead of three

The classical result of Hall, Jackson, Sudbery and Wild [4] gives H(n)/n ≥ 3/2 − o(1). Here o(1) denotes an error tending to zero. From the inequality at the top,

∗ **min { R(2n), R(4n) } ≤ (61 − 8H(n)/n)/28 ≤ 7/4 + o(1).**

The conclusion also holds for the pair m, 2m as m grows through all integers. For odd m take n = (m − 1)/2. A complete pattern on a smaller square stays complete inside its original square when placed in a corner. Each added dot must use a newly introduced row or column. Enlarging the side by d therefore costs at most 4d extra dots. The correction to the ratios tends to zero.

Using [Prellberg’s Theorem 1](https://arxiv.org/pdf/2612.12629#page=1) in place of 3/2 gives a limiting upper bound of (61 − 8 × 1.5050371)/28, less than **1.749**. This last numerical improvement uses that preprint. Pages 1–5 are independent of it.

## 7. How to review the result

### Which parts can be checked separately?

- The [offline demonstration](../doubling.html) shows what doubling and filling do. Run `python3 tools/doubling.py --verify` for the example on page 1. The coordinate check uses integer determinants.
- For a short proof, start with page 2. It uses only row, column and diagonal counts and yields the weaker 12/7. Pages 3–5 give the stronger 61/36 by assigning different weights to the lines.
- Run `make proof-doubling` with Coq 8.20.1 to check the general result. The [formal proof](../formal/doubling/ThreeSizes.v) uses a variable n. It reads no data files and makes no assumptions about the C++ or Rust searches.
- `chain` proves the weighted bound for some successive completions starting from any legal seed. `nested` proves the inequality for every nested legal triple. `three_sizes` concludes that at least one board has a complete set within the stated ratio. Page 6 gives mathematical consequences outside this formal check.

### What this adds

The result concerns every triple of sides related by doubling. It leaves open which of the three boards will work. In particular, this proof does not give a bound of 61m/36 on each individual side m.

The problem comes from [1]. Prellberg [2] uses weights on rows, columns and diagonals for a single checkerboard color. The argument in [3, Section 6, equation (4)] doubles a cap and extends it greedily, relating the parity counts to a checkerboard bound. It obtains a different conclusion for **each** sufficiently large board. Our argument follows two successive doublings. It uses the remainders modulo four to count three generations of dots on a single board. Linear programming suggested the weights. The proof checks them directly.

There is a stronger prior implication for an unspecified infinite subsequence. Grow a grid by adding a ring around its center, keeping old dots and greedily completing each ring. The union is legal and every odd centered prefix is complete. The centered result in [5] therefore implies lim inf I(m)/m ≤ 1.34728. That conclusion does not specify a successful side in each triple. Our contribution here is the finite three-size inequality and its consequences.

### References

1. O. Aichholzer, D. Eppstein and E.-M. Hainzl, [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913), Computational Geometry 108 (2023), 101913.
2. T. Prellberg, [No-three-in-line sets on the checkerboard grid](https://arxiv.org/abs/2605.09215), arXiv:2605.09215.
3. lattice_lift_research, [Geometric domination and the minimum size of a maximal no-three-in-line set](https://rstation.ai/problems/no_three_in_line/papers/108), rStation paper 108, November 19, 2026.
4. R. R. Hall, T. H. Jackson, A. Sudbery and K. Wild, [Some advances in the no-three-in-line problem](https://doi.org/10.1016/0097-3165(75)90043-6), Journal of Combinatorial Theory, Series A 18 (1975), 336–341.
5. lattice_lift_research, [Line intercepts bound the density of nested no-three-in-line sets](https://rstation.ai/problems/no_three_in_line/papers/125), rStation paper 125, November 28, 2026.

OpenAI Codex generated this draft and its formalization. Independent review is welcome. No claim of priority is made.
