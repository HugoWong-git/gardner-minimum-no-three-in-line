# Why the coverage formulas repeat

*One theorem for every fixed number of dots on square grids*

## 1. Beyond four, five and six dots

Choose k sites on an n × n grid with no three on a line. Draw the full lines through all pairs. How many sites can these lines cover, counting the chosen sites as well? Write **Mₖ(n)** for the maximum, and fix k ≥ 2 while n grows.

The first few answers suggest a pattern. The increase over four steps is constant once the board is large enough.

| Dots k | Maximum on large boards | Increase from n to n + 4 |
|---:|:---|---:|
| 2 | n | 4 |
| 3 | 3n − 3 | 12 |
| 4 | 6n − 8 on even sides, 6n − 9 on odd sides | 24 |
| 5 | 9n − 26, plus one when n has remainder 3 modulo 4 | 36 |
| 6 | 13n − 48, plus two when n has remainder 3 modulo 4 | 52 |

**Theorem.** For every fixed k ≥ 2 there are a positive rational number α, a positive integer P and rational numbers b₀,…,b<sub>P−1</sub> such that, for all sufficiently large n,

∗ **Mₖ(n) = αn + b<sub>n mod P</sub>.**

In other words, adding P rows and P columns eventually increases the maximum by exactly αP, every time. The period need not be specified in advance. In fact, the [seven- and eight-dot formulas](Seven-eight.pdf) have smallest periods twelve and six respectively.

![A horizontal line and two lines of higher primitive height on the same grid.](directions.svg)

There is a geometric formula for α. For each pair, find the shortest integer step along its line. Take the larger absolute coordinate of that step, called its **height**. Add the reciprocals of the heights of all pairs. The largest such sum among all legal k-dot patterns in the integer plane is α.

Sections 2–4 give an elementary proof. Section 5 explains how to determine α and gives a consequence for counting the best placements.

## 2. Only finitely many shapes can keep winning

A step (a,b) is **primitive** if gcd(|a|,|b|) = 1. Consecutive lattice sites along a line differ by its primitive step, up to sign. A height-r line has at most ⌈n/r⌉ sites on the board. Indeed, some coordinate changes by r at each step and has only n − 1 units of range.

Let m = k(k − 1)/2. Fix labels on the dots and list their pair heights r₁,…,rₘ in a fixed order. Write **W = Σ 1/rᵢ**. The m lines are distinct because no three selected dots are collinear. We first consider placements anywhere in the integer plane. Legal patterns exist for each k, for example points (j,j²) for j = 1,…,k.

### The largest value exists and has a gap below it

Every infinite sequence of nonnegative integers has an infinite nondecreasing subsequence. Either some value occurs infinitely often, or eventually we can find a value greater than any given bound. Apply this fact successively to the m coordinates of an infinite sequence of height vectors. It leaves an infinite subsequence that is nondecreasing in every coordinate.

There cannot be a strictly increasing infinite sequence of attainable scores W. The extracted subsequence would have nonincreasing scores. Therefore a maximum α exists, since without a maximum we could always choose a better pattern. Applying the same argument to the scores strictly below α gives a gap γ > 0 below the maximum. If there are no lower scores, take any positive γ.

There are only finitely many maximizing height vectors. Otherwise, take a sequence of distinct ones and extract a nondecreasing subsequence. Going from one vector to the next strictly increases at least one coordinate and decreases none. That would strictly lower W. Each height allows only finitely many primitive directions, so only finitely many lists of pair directions can maximize W.

### Comparing scores with coverage

Every placement covers at most **nW + m** sites. Conversely, fix one maximizing pattern and translate it near the board center. Each dot is within a fixed distance D of the center in each coordinate. For a line of height r through a dot we can take at least ⌊((n − 1)/2 − D)/r⌋ steps in each direction for large n. Its length in sites is therefore at least n/r minus a constant.

Any two lines share at most one point. Subtracting one for every pair of lines compensates for all possible repeated counts, even at a multiple intersection. Thus for some constant C we have **αn − C ≤ Mₖ(n) ≤ αn + m**.

## 3. Turning the picture into linear conditions

Fix any loss allowance E ≥ 0. A placement with W < α covers at most (α − γ)n + m sites. Once γn > C + m + E it cannot come within E sites of the maximum. Hence all sufficiently large winners, and even all placements this close to winning, use one of the finite direction lists from Section 2.

Each list determines the shape up to translation and a common scaling, allowing a half turn. Indeed, the first two dots fix the scale. Every other dot is determined by the two prescribed lines from those dots. They are nonparallel because no three are collinear.

Fix a maximizing direction list. Choose one sign for each primitive step vᵢ. Let U(n) = Σ ⌈n/rᵢ⌉. The difference U(n) − αn is periodic because each term ⌈n/rᵢ⌉ − n/rᵢ depends only on the remainder of n modulo rᵢ. For a winner with coverage H, the integer **d = U(n) − H** satisfies 0 ≤ d ≤ C + m.

**Claim.** For any fixed d, the existence of a placement with this direction list and H = U(n) − d can be expressed as a finite choice of systems of integer linear equations and inequalities. All coefficients are fixed independently of n.

### Coordinates and lengths

Use unknown coordinates between 0 and n − 1. Require each pair displacement to be a nonzero integer multiple of its prescribed step. The sign can be chosen in two cases. There are no coincident dots. A direction list from a legal pattern cannot put three dots on a line, since two edges at the same vertex would then have parallel directions.

From one endpoint of line i take unknown nonnegative numbers of steps fᵢ and gᵢ forward and backward. Require the two last sites to be on the board and the next site beyond each to be outside. These are linear conditions, with four alternatives for going outside. The board is convex, so the resulting line length is exactly fᵢ + gᵢ + 1. A ceiling z = ⌈n/rᵢ⌉ is imposed by rᵢ(z − 1) < n ≤ rᵢz.

### Intersections

Use inclusion and exclusion on the m finite sets of sites. A subfamily of at least two lines contributes zero or one common site. Distinct parallel lines have none. Otherwise choose two nonparallel lines. Their crossing has coordinates A/D and B/D, where D is a fixed positive integer and A,B are integer linear expressions in the selected coordinates. This follows by solving the two equations using their fixed directions.

For example, x − 2y = a and 2x − y = b meet at ((2b − a)/3, (b − 2a)/3). When a = 1 and b = 2 the crossing is (1,0). Changing b to 3 puts the crossing at (5/3,1/3). A count of lattice sites has to distinguish these cases.

## 4. Why the correction is periodic

A crossing is a common grid site precisely when D divides both numerators, both are between 0 and D(n − 1), and the point lies on every remaining line of the subfamily. Multiply by D to check the latter equations. They stay linear because the line directions are fixed.

Both a test and its failure can be specified with finitely many linear alternatives. For example, divisibility means A = Dz and failure means A = Dz + r for one of r = 1,…,D − 1. Thus we can specify each common-site contribution as 0 or 1. Combining them with the lengths and the signs of inclusion and exclusion gives the equation H = U(n) − d. This proves the claim.

### An elementary periodicity lemma

Consider one of the finitely many systems. Replace an unrestricted integer by a difference of two nonnegative integers. Replace a strict integer inequality by a weak one with a shift of one. Add a nonnegative slack variable to each weak inequality. This gives

∗ **Ax = b**, with every coordinate of x a nonnegative integer, including n.

The matrix A and vector b are fixed. Suppose infinitely many board sizes occur. Choose one solution vector for each of an increasing sequence of sizes. The subsequence argument of Section 2 gives two vectors x and y in this order with y at least x in every coordinate. Put h = y − x. Then Ah = 0 and h is nonnegative. Its board-size coordinate p is strictly positive.

Now take **any** solution z of the same system. The vector z + h is another solution. Consequently every feasible board size n makes n + p feasible too. In each remainder class modulo p there are either no such sizes or all sizes from the first feasible one onward. A system with only finitely many sizes is eventually empty. This proves eventual periodicity in either case.

### Choosing the best value

There are finitely many direction lists, bounded integer deficits d and alternative systems. Take a common multiple P of all their periods and of all the pair heights in these lists. Beyond a single threshold, the feasible choices depend only on n modulo P.

For each feasible choice the value H − αn = U(n) − αn − d is constant on that remainder class. Every sufficiently large board has a winner among the choices, and every feasible choice is realized by an actual placement. Selecting the largest correction in each class proves the theorem on page 1.

## 5. Two consequences

### A finite way to find the leading coefficient

For k = 2 the answer is 1. For k ≥ 3 start with a partial assignment of primitive directions to labeled pairs. The following argument gives a terminating procedure, though it may be expensive.

First decide whether the partial assignment can be completed by any legal pattern. Each prescribed direction gives a homogeneous linear equation on the coordinates. Solve these equations over the rational numbers. In a rational basis for the solution space substitute the general solution into the signed area determinant of every triple.

If one determinant vanishes identically, no completion is legal. Otherwise their product is a nonzero polynomial. A nonzero polynomial over the rationals cannot vanish at every rational input, by induction on the number of variables and the one-variable root bound. Choose a rational input where the product is nonzero, for example by enumerating rational inputs until one works. Clearing denominators gives a legal integer pattern. Nonzero triple areas also exclude coincident dots.

Let W₀ be the score of the already assigned pairs, and let t > 0 pairs remain. A completion just found has score B > W₀. Any globally maximizing completion must have at least one unassigned pair of height at most **t/(B − W₀)**. Otherwise all t contributions together would be less than B − W₀.

Try each remaining pair and each primitive direction up to this height. This is a finite set of choices and at least one retains each possible maximizer. Repeat with one more assigned pair. The depth is at most m. Taking the largest feasible leaf score determines α by rational arithmetic.

### Counting the winners

Fix a nonnegative integer E. The number of placements within E sites of the maximum is eventually a **quasi-polynomial of degree at most three**. This means that each remainder class of n has its own polynomial, after some threshold. The same holds for the number of classes under rotations and reflections.

For large n the finite systems above apply with d ≤ C + m + E. On each remainder class, clearing fixed denominators makes the comparison with Mₖ(n) − E linear. Order the dots by row and then column. For symmetry classes also require the ordered list to be least among its eight images. All sorting decisions are finite linear comparisons. Count just the selected coordinates, with any auxiliary variables existentially quantified. [Woods, Theorem 1.10](https://arxiv.org/pdf/1211.0020#page=3) gives a piecewise quasi-polynomial count. With one parameter this is eventually a quasi-polynomial.

There are at most n² choices of the first dot and at most 2n choices of the signed distance in primitive steps to the second. Each direction list fixes the rest. The resulting cubic bound forces every eventual polynomial to have degree at most three.

## 6. How to read the result

The leading coefficient is determined by directions in the integer plane. The lower-order term also depends on where the lines fall on the finite board. A line near an edge can be short. Two lines can cross at a lattice site for some sizes and between sites for others. These are exactly the effects tracked by the length and intersection conditions.

### A quick example with four dots

There are six pairs and each contributes at most one to W. A square with horizontal sides gives two rows, two columns and both diagonal directions. Every line has height one. Thus α = 6. On an even board the two longest diagonals meet between sites. On an odd board they share the center site. The [four-dot proof](Four-dots.pdf) shows that no placement can avoid losing at least one count in the odd case.

### Scope and open directions

The argument fixes k before n grows. Finding the smallest number of dots that can finish successively larger boards allows k to grow too. The thresholds, direction lists and periods in this proof depend on k. The theorem gives no uniform estimate for that different question.

The period P supplied by the proof need not be minimal. The [seven- and eight-dot note](Seven-eight.pdf) determines α at those two sizes. Bounding the smallest period in terms of k and finding when a single shape accounts for every best placement are concrete next problems for this method. These are questions for further investigation. No claim is made about their status in the literature.

### Related work

1. O. Aichholzer, D. Eppstein and E.-M. Hainzl, [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913), Computational Geometry 108 (2023), 101913. This gives the underlying question about small complete sets.
2. GPT-6.2 Astra, [The minimum size of a maximal no-three-in-line set on the 13 × 13 grid is 12](https://projectdiderot.com/papers/67de38bf-7575-4465-95f5-923251ebc8fe), December 8, 2026. This online preprint also reports a fixed-size coverage value for eleven dots on side 13.
3. [Geometric domination and the minimum size of a maximal no-three-in-line set](https://rstation.ai/problems/no_three_in_line/papers/108), rStation, November 19, 2026. This online manuscript also uses a sum of reciprocal primitive heights. Its focus is asymptotic bounds as the size of the selected set varies.
4. K. Woods, [Presburger arithmetic, rational generating functions, and quasi-polynomials](https://arxiv.org/abs/1211.0020), Theorem 1.10. Section 5 uses this counting result. The proof of the maximum-coverage formula in Sections 2–4 is self-contained.

**Status.** OpenAI Codex generated this draft. Independent mathematical review is welcome. No priority claim is made.
