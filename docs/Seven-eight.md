# The same square with one dot missing

*Seven and eight dots on large grids · An exact formula and all the best placements*

## 1. Two different periods

Choose k sites of an n × n square grid. No three chosen sites may be collinear. Draw the full straight lines through all pairs, in both directions. Write **Mₖ(n)** for the largest number of grid sites covered by these lines, including the chosen dots.

**Theorem.** For n ≥ 256, every best eight-dot placement consists of the eight noncorner boundary sites of a 4 × 4 square of adjacent sites. Every best seven-dot placement has the same shape with one of these dots missing. Their positions on the board are specified on page 8.

![A four by four square with seven or eight marked boundary sites.](seven-eight.svg)

To get the maximum, divide n by 12 and use its remainder r to look up A and B. Then

∗ **M₇(n) = 16n − A &nbsp;&nbsp;&nbsp; and &nbsp;&nbsp;&nbsp; M₈(n) = (64n − B)/3.**

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 87 | 87 | 88 | 87 | 86 | 87 | 87 | 88 | 88 | 87 | 86 | 86 |
| B | 444 | 448 | 446 | 444 | 436 | 440 | 444 | 448 | 446 | 444 | 436 | 440 |

For example, on a 300 × 300 board the two maxima are **4,713** and **6,252**. The seven-dot correction has smallest period 12. The eight-dot correction has smallest period 6. The table rules out every proper divisor of each period. If another period worked eventually, so would its greatest common divisor with the displayed period, by stepping around the remainder classes.

Sections 2–4 prove the leading coefficients by small geometric tables. Sections 5–8 use additional finite calculations to prove the exact formulas. The threshold 256 is sufficient. We have not determined the first side on which each formula holds permanently.

## 2. How much is a direction worth?

The **height** of a line through lattice sites is the larger absolute component of its shortest nonzero integer step. For example, a displacement of (6,4) has step (3,2) and height three. A line of height h has at most ⌈n/h⌉ sites on the board, because one coordinate changes by h per step.

For a legal pattern of k dots let **W** be the sum of 1/h over its pairs. A height-one pair is **main**. A pair of height one or two is **short**. A pair of height at least three is **long**. These terms refer to the primitive step. A pair can be far apart on a horizontal line and still be short.

### The key lemma

**Any seven dots with no three collinear determine at least three long pairs.** Pages 3 and 4 prove this statement. It also forces at least four long pairs among any eight dots. There are eight seven-dot subsets, each contributing at least three. Each pair occurs in six of the subsets, so there must be at least 8 × 3 / 6 = 4 long pairs.

### The two leading coefficients

Let m count main pairs and l count long pairs. There are four main directions. Within each direction the pairs are disjoint, since a shared dot would give three on a line. Thus m ≤ 12 for seven dots and m ≤ 16 for eight. With E = k(k − 1)/2 pairs we have

∗ **W ≤ m + (E − m − l)/2 + l/3 = (E + m)/2 − l/6.**

For seven dots this gives W ≤ 16. For eight it gives W ≤ 64/3. The two patterns below attain the respective bounds.

Use coordinates starting at zero. Let Q₈ consist of the following dots in the displayed order, and let Q₇ omit the last one.

∗ **(0,1), (0,2), (1,0), (1,3), (2,0), (2,3), (3,1), (3,2).**

A direct count gives 12, 6 and 3 pairs of heights one, two and three for Q₇. For Q₈ the counts are 16, 8 and 4. To see legality, any line through three boundary sites of the small square would have to be a side. Each side here contains at most two dots.

Each pattern translated near the board center covers nW sites up to a bounded error. Each line loses only a bounded number of sites compared with n/h, and every pair of lines meets in at most one site. Conversely any pattern covers at most nW + E. Thus **M₇(n)/n tends to 16 and M₈(n)/n tends to 64/3**. See the [general argument](Fixed-size.pdf) for more detail.

## 3. Five dots with every pair short

We need a small list of patterns. We count two shapes as the same when one can be translated, scaled uniformly, rotated by a multiple of 90 degrees or reflected in a square axis to give the other.

Choose a pair at greatest Euclidean distance in a five-dot pattern with all pairs short. After translating, scaling and applying a square symmetry, the pair is U = (0,0) and V = (1,0), (1,1) or (2,1). Every other dot comes from intersecting two different short directions, one through each endpoint. The eight allowed directions are

∗ **(1,0), (0,1), (1,±1), (1,±2), (2,±1).**

Keep intersections off the line UV at distance at most |UV| from each endpoint. The lists below label them A, B, C, … in order. Join two candidates by an edge when their mutual direction is short, their distance is at most |UV| and they form no triple with U or V. The last three dots must form a triangle in this graph and must themselves be noncollinear. Here is the entire check.

### V = (1,0)

**Sites.** (1/5,−2/5), (1/5,2/5), (1/3,−2/3), (1/3,−1/3), (1/3,1/3), (1/3,2/3), (1/2,−1/2), (1/2,−1/4), (1/2,1/4), (1/2,1/2), (2/3,−2/3), (2/3,−1/3), (2/3,1/3), (2/3,2/3), (4/5,−2/5), (4/5,2/5).

**Edges.** AB AO BP CD CE CK DE DF DL DM EF EL EM FN GH GI GJ HI HJ IJ KL KM LM LN MN OP

**Noncollinear triangles.** DEL DEM DLM ELM

### V = (1,1)

**Sites.** (−1/5,2/5), (0,1/2), (0,1), (1/3,2/3), (2/5,−1/5), (1/2,0), (1/2,1), (3/5,6/5), (2/3,1/3), (1,0), (1,1/2), (6/5,3/5).

**Edges.** AE AH BF BG BJ BK CD CF CI CJ CK DI DJ EL FG FK GJ GK HL IJ

**Noncollinear triangles.** BFG BFK BGJ BGK CFK FGK

### V = (2,1)

**Sites.** (0,1), (0,2), (1/2,−1/2), (1/2,1), (2/3,−1/3), (4/5,8/5), (1,−1), (1,0), (1,1), (1,2), (6/5,−3/5), (4/3,4/3), (3/2,0), (3/2,3/2), (2,−1), (2,0).

**Edges.** AE AG AH AJ AP BD BH BI BJ CD CM CN DH DM DN EG GH GI GO GP HI HJ HO IJ IM IO IP JL JP LP MN MO

**Noncollinear triangles.** AGH AGP AHJ AJP BHI BHJ BIJ CDM CDN CMN DMN GHO GIO GIP HIO IJP

There are 12, 10 and 22 graph triangles respectively before removing collinear ones. After adding U and V and identifying equivalent shapes, the three lists give one, two and five shapes.

## 4. Why two more dots cannot fit

The middle column gives all eight five-dot shapes from page 3. To match entries, clear denominators, translate the bounding box to start at (0,0) and divide all coordinates by their common factor. Take the lexicographically smallest sorted list over the eight orientations after translating each one again.

For each shape the last column contains every possible additional dot that makes **at least four short pairs** with the original five while keeping the six dots legal.

| Row | Original five | Possible additional dots |
|---:|:---|:---|
| 1 | (0,0) (0,1) (1,0) (1,2) (2,1) | (2,2) |
| 2 | (0,0) (0,1) (1,0) (1,2) (2,2) | (−1,1) (2,1) (3,1) |
| 3 | (0,0) (0,1) (1,1) (1,2) (2,0) | (−1,2) (2,−1) |
| 4 | (0,0) (0,1) (1,2) (2,0) (2,1) | (1,−1) |
| 5 | (0,0) (0,1) (1,2) (2,0) (2,2) | (1,−1) (3,1) |
| 6 | (0,0) (0,3) (2,1) (2,4) (3,3) | (−1,1) |
| 7 | (0,1) (0,2) (1,0) (1,3) (2,1) | (2,0) (2,2) (2,3) |
| 8 | (0,1) (1,0) (1,3) (3,4) (4,3) | (3,1) |

**Checking a row.** Pair the first two old dots and the next two. At least one such pair has both connections to the new dot short. At each old dot four of the eight short directions are already used. Intersect the four unused lines at one endpoint with the four unused lines at the other, for each of the two pairs. Reject any old dot, collinear triple, or point making fewer than four short pairs. This takes at most 32 intersections per row and includes rational coordinates.

![Two possible extension lists. All extra dots in each panel line up with an original dot.](extra-dots.svg)

No row allows two new dots together. In rows 2 and 3 any two candidates are collinear with (0,1). In row 5 they are collinear with (2,0), and in row 7 with (2,1).

**Proof of the key lemma.** If seven dots had at most two long pairs, remove one endpoint from each disjoint long pair. For two long pairs that share a dot, remove that shared dot and one of its two partners. With fewer than two long pairs, remove two dots covering every long pair. The remaining five now have all pairs short. Each removed dot has at most one long connection to those five. Both would have to fit together in the last column of the same row, which is impossible.

## 5. Separating the best shape from the others

We now prove that every seven-dot shape other than Q₇ has **W ≤ 47/3**. Suppose W > 47/3. Page 2 forces m = 12 and l ≤ 4. We can list all shapes meeting just these two conditions, without fixing a grid size.

### A small finite calculation

Connect each long pair by an edge. Remove a vertex of largest degree. From j vertices and e edges we remove at least ⌈2e/j⌉ edges, by averaging. The bound e − ⌈2e/j⌉ is nondecreasing in e. Also, a removed dot takes away at most four main pairs, one per direction. These facts give the following necessary counts. We use a zero lower bound whenever no main-pair test is needed.

| Number of dots | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|---:|---:|---:|---:|---:|---:|
| Long pairs at most | 0 | 0 | 0 | 1 | 2 | 4 |
| Main pairs at least | 0 | 0 | 0 | 4 | 8 | 12 |
| Shapes retained | 3 | 17 | 37 | 104 | 57 | 5 |

Reverse the deletions. Each new dot must be short to at least two old dots, even at the final step, since six older dots and at most four long pairs leave two. Try intersections of unused short directions from two old dots. If at most d new long pairs are allowed, any d + 2 old dots include two usable ones. Reject triples and test the two bounds in the table. The new dot must have largest long degree, allowing ties. Normalize as on page 4 and merge repetitions. Every test is unchanged by translation, uniform scaling and square symmetry.

Here are all five survivors and their scores. The complete finite calculation is in `tools/heights.py`. An alternative check in `tests/height_checks.py` drops the degree test during growth and uses an integer grid fine enough to contain all the intersections.

| Seven dots | W |
|:---|---:|
| (0,0) (0,3) (3,0) (3,6) (5,7) (6,3) (6,6) | 2133/140 |
| (0,0) (2,5) (2,6) (3,4) (3,6) (4,4) (4,5) | 929/60 |
| (0,0) (3,6) (3,7) (4,5) (4,7) (5,5) (5,6) | 1591/105 |
| (0,0) (4,7) (4,8) (5,6) (5,8) (6,6) (6,7) | 2533/168 |
| (0,1) (0,2) (1,0) (1,3) (2,0) (2,3) (3,1) | 16 |

Only Q₇ qualifies. For eight dots with W > 188/9, some seven-dot subset has score at least 3W/4 > 47/3 since each pair occurs in six of eight subsets. Thus it is Q₇. The extra dot contributes more than 44/9, requiring at least two main connections. For each main direction in Q₇ only one dot is unpaired. All four corresponding lines pass through the missing eighth site, so two connections already force Q₈.

## 6. Why other shapes cannot win on large grids

For the rest of the proof take n ≥ 256. Let T denote the proposed maximum for the relevant k on page 1. We show that every set covering at least T must have the listed form. Page 8 also verifies that T is attained.

### Discarding the other shapes

Each of the k selected dots occurs on k − 1 lines, costing k(k − 2) repeated counts. Ignoring all other overlaps and bounding each line by n/h + 1 gives, for any seven-dot shape other than Q₇,

∗ **coverage ≤ (47/3)n + 21 − 35 < 16n − 88 ≤ T.**

For eight dots with at most 15 main pairs, at least four pairs are long. Replacing shorter lines by more generous bounds if needed gives

∗ **coverage ≤ 15n + 9⌈n/2⌉ + 4⌈n/3⌉ − 48 < (64n − 448)/3 ≤ T.**

For a shape other than Q₈ with 16 main pairs, only twelve terms need rounding, since a main line has at most n sites. Its coverage is at most **(188/9)n + 12 − 48** by page 5. This too is strictly less than (64n − 448)/3 for n ≥ 256.

### Locating a copy of Q₇ or Q₈

After a rotation or reflection, take the dots of Qₖ translated and scaled by t. The spacing t is a positive integer since two dots differ by (0,1) before scaling. Let (u,v) be the center of the small square, c = (n − 1)/2 the center coordinate of the board, p = u − v and q = u + v − 2c.

For a diagonal x − y = d the loss in length from n is |d|. For x + y = d the loss is |d − 2c|. Let L be the sum of these losses. It is the sum of |p + at| and |q + bt| over the following lists.

| Shape | Values of a | Values of b | Minimum L |
|:---|:---|:---|---:|
| Q₇ | −2, −1, 2 | −2, −1, 1 | 7t |
| Q₈ | −2, −1, 1, 2 | −2, −1, 1, 2 | 12t |

For each list the sum of absolute distances is minimized at a median. This gives the last column. Let J count the repeated lattice sites away from the dots, counting a site on r lines as r − 1 repeats. If H is the actual coverage, then

∗ **H ≤ nW + R − k(k − 2) − L − J.**

Here R = 5 for seven dots and 20/3 for eight. This allows a gain from rounding of at most 1/2 on each height-two line and 2/3 on each height-three line.

## 7. Why the spacing has to be one

Since H ≥ T, page 6 gives **L + J ≤ 58** for seven dots and **L + J ≤ 108** for eight. Therefore t ≤ 8 and t ≤ 9 respectively. Using |p + at| ≥ |p| − |a|t, and similarly for q, the lists on page 6 give

∗ **L ≥ 3(|p| + |q|) − 9t** for Q₇<br>**L ≥ 4(|p| + |q|) − 12t** for Q₈.

Both coordinates of the square center lie within (|p| + |q|)/2 of c. This is at most 27 in either case. Thus every side of the board is at least 100 units from that center.

### Intersections away from the dots

For the unscaled shapes, the following table counts the intersections with integer coordinates, excluding the selected dots. Distance is the larger absolute coordinate difference from the small square’s center (3/2,3/2).

| Shape | On two lines | On three lines | On more | Repeats | Greatest distance |
|:---|---:|---:|---:|---:|---:|
| Q₇ | 43 | 1 | 0 | 45 | 15/2 |
| Q₈ | 80 | 4 | 0 | 88 | 15/2 |

To verify the table, form the distinct lines ax + by = d through pairs of dots. For every two nonparallel lines solve their equations over the rationals. Omit noninteger crossings and selected dots. At each remaining location collect the distinct lines through it. The line equations are in `results/heights.txt`. An independent test walks the lattice on each line and checks every location and multiplicity.

Each integer crossing stays integral after dilation and translation, since the lower corner of the bounding box has integer coordinates. All these crossings stay on the board because their distance from the small square center is at most 9 × 15/2. Further crossings can become integral after scaling. Thus J ≥ 45 or J ≥ 88, respectively.

For Q₇ this forces L ≤ 13. Since L ≥ 7t we get t = 1. For Q₈ we have L ≤ 20 and L ≥ 12t, again forcing **t = 1**. At spacing one the listed repeated counts are exact.

The inequalities at the top now put both coordinates of the small square center within four units of c. Its corner of lowest coordinates must therefore be of the form

∗ **(⌊c⌋ + i, ⌊c⌋ + j), &nbsp; −6 ≤ i,j ≤ 6.**

This deliberately oversized box leaves just 169 translations to test per orientation and board size. We only need the displayed orientation because the board admits all eight symmetries.

## 8. The last 169 translations and the period

For a line ax + by = d of height r = 2 or 3 in the translated pattern, the smaller of |a| and |b| is always one. If |a| = r, its possible rows satisfy y ≡ bd modulo r. If |b| = r, use x ≡ ad modulo r. In either case let z be the least nonnegative residue. The length is exactly **⌊(n + r − 1 − z)/r⌋**.

Indeed, each eligible row or column supplies one integral site. The other coordinate stays inside the board. Starting from a selected dot at most nine units from the board center in either coordinate, it deviates from c by at most 9 + (c + 9)/2 ≤ c. This bound holds throughout the box on page 7.

When n increases by 12 the origin of the box moves by six along both axes. Every residue modulo two and three is unchanged. Each height-r line gains 12/r sites. Each main line gains twelve since the diagonal losses stay the same. All repeated counts also stay the same. Thus, at each fixed offset, total coverage increases by **192 for Q₇** and **256 for Q₈**. It suffices to run through one set of twelve consecutive side lengths.

### All winning offsets

For Q₇ the table uses the orientation on page 2. Apply the eight board symmetries to each listed offset and its pattern. For Q₈ we list just one offset per class. Apply the same symmetries to recover all positions. Both count columns give the total placements on the original board.

| n mod 12 | Q₇ offsets | Count | Q₈ offsets | Count |
|---:|:---|---:|:---|---:|
| 0 | (0,−1) | 8 | (−1,−1), (−2,−1) | 5 |
| 1 | (0,−1) | 8 | (−2,−2), (−3,−2) | 12 |
| 2 | (0,−2), (0,−1), (0,0) | 24 | (−2,−2), (−2,−1) | 8 |
| 3 | (−1,−2) | 8 | (−2,−2) | 4 |
| 4 | (0,−1) | 8 | (−1,−1) | 1 |
| 5 | (−1,−1), (0,−1) | 16 | (−2,−2) | 4 |
| 6 | (0,−1) | 8 | (−1,−1), (−2,−1) | 5 |
| 7 | (−1,−2), (−1,0), (0,−2) | 24 | (−2,−2), (−3,−2) | 12 |
| 8 | (0,−2), (0,−1), (0,0) | 24 | (−2,−2), (−2,−1) | 8 |
| 9 | (0,−1) | 8 | (−2,−2) | 4 |
| 10 | (0,−1) | 8 | (−1,−1) | 1 |
| 11 | (−1,−2) | 8 | (−2,−2) | 4 |

The maximum of the line counts, after subtracting k(k − 2) and J, gives exactly the corrections on page 1. Each listed placement attains the bound. This proves the theorem.

### Reproduction

Run `python3 tools/heights.py` for the tables. Run `python3 tests/height_checks.py` for the independent enumeration and 4,056 direct translation checks on sides 256–267. The [general note](Fixed-size.pdf) discusses the related work on reciprocal primitive heights. OpenAI Codex generated this research draft. No priority claim is made.
