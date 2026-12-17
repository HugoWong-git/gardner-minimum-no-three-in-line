# Six dots at two different scales

*An exact coverage formula for every square grid of side at least 13*

## 1. Why a wider pattern can win

Place six dots on an n × n grid, with no three on a straight line. Extend the 15 lines through pairs of dots. Count each site on their union once, including the dots. Write **M₆(n)** for the maximum number of sites covered.

**Theorem.** For n ≥ 13, the answer is

∗ **13n − 46** if n is 13 or 17, or if n leaves remainder 3 on division by 4<br>**13n − 48** otherwise.

The shape is always the same up to scale and square symmetry. Take a 3 × 3 grid of equally spaced sites and remove its main diagonal. The remaining six sites form the pattern. On side 15, both shapes below cover **149 of 225 sites**.

![Two sizes of the winning six-dot configuration on the same board.](six-scales.svg)

A wider pattern can push some intersections of lines off the board. That can save more sites than are lost by moving the lines away from the center. On sides 13 and 17 the scale must be five. From side 20 onward, the six dots must occupy a 3 × 3 square of adjacent sites.

| Sides | Method |
|:---|:---|
| 50 and above | A pencil-and-paper proof in Sections 2–4 |
| 13 through 49 | A finite enumeration with a proved reduction in Sections 5–6 |

Section 6 gives all optimal positions. The uniform formula for n ≥ 20 has one bonus of two sites every four steps. The exceptions at 13 and 17 concern the maximum value. The larger scale can also tie the smaller one on other short boards.

## 2. Eleven pairs in the main directions

Use coordinates 0 through n − 1. For the next three sections take n ≥ 50. Let **T = 13n − 48 + 2ε**, with ε = 1 if n leaves remainder 3 on division by 4 and 0 otherwise. Suppose a placement covers at least T.

A **main pair** is horizontal, vertical or has slope 1 or −1. Every other pair has a primitive step whose larger absolute component is at least two, so at most b = ⌈n/2⌉ sites fit on its line. Each main line has at most n sites. Sum the 15 line lengths. Each of the six selected dots occurs five times, so we must subtract **24**, even before correcting overlaps at other sites.

At most three pairs have any one direction. If there are at most ten main pairs, coverage is at most **10n + 5b − 26**. With exactly ten, at least four are diagonal and only two diagonals can have length n, costing at least two more sites. With at most nine, replacing one main line by a shorter one costs at least n − b. The bound falls short of T for n ≥ 50. So at least three of the four main directions have three pairs each.

### A useful count on three rows and columns

Two of those three directions are perpendicular. Use them as rows and columns. If necessary change to diagonal coordinates (x + y, x − y), in which the other two main directions still appear as diagonals. The six dots occupy three rows and three columns, with two dots on each. The three missing intersections use one site in every row and column.

![Paired rows and columns, the equal-gap case, and a forbidden diagonal triple.](six-gaps.svg)

Write the column gaps as a,b and the row gaps as c,d. Between any two columns, the two pairs of occupied rows have one row in common. Of the four pairs joining the columns, one is horizontal. The other three use each unordered pair of rows once. Thus the number of diagonal pairs equals the number of matches, counting multiplicity, between

∗ **(a, b, a + b)** &nbsp; and &nbsp; **(c, d, c + d)**.

There must be at least five matches. If either triple has all distinct entries there are at most three. Hence a = b and c = d. Now unequal gaps between the two triples give at most two matches. All four gaps are equal, giving exactly five matches and **eleven main pairs**.

## 3. Counting the intersections

If the center of this equally spaced 3 × 3 array were occupied, two of the three missing intersections would lie in the middle row and column, away from the center. Only one missing corner would remain. One of the two long diagonals would contain three dots. Thus the center is missing. The other missing sites are opposite corners.

After a reflection if needed, the six offsets from the center U are

∗ **Q = { (−1,−1), (0,−1), (−1,0), (1,0), (0,1), (1,1) }**.

Multiply the offsets by a positive scale t. In the original board axes, the four nonmain lines have primitive steps of height two. If the pattern was obtained in diagonal coordinates, those steps transform into steps with absolute components 1 and 3. The tilted version covers at most **11n + 4⌈n/3⌉ − 24**, below T for n ≥ 50. For the remaining version t is an integer because two dots differ by (t,0).

### An exact list for Q

In coordinates relative to U at scale one, the lines have equations

∗ x, y or x − y in {−1,0,1} &nbsp; · &nbsp; x + y, x − 2y or 2x − y in {−1,1}.

Each line contains exactly two selected dots. The table lists intersections away from the selected dots. Generate the other points in each row by swapping coordinates and changing both signs together. Multiplicities count distinct locations before restricting to the board.

| Representative offsets | Locations | Lines per location |
|:---|---:|---:|
| (0,0) | 1 | 3 |
| (1,−1) | 2 | 2 |
| (2,1), (2,−1), (3,1), (3,2) | 16 | 2 |
| (½,½), (⅓,−⅓) | 4 | 2 |
| (½,0), (⅔,⅓) | 8 | 2 |

To verify completeness, substitute each entry in the equations. There are 3 × 15 = 45 ways to choose four of the dots and pair them. Twelve choices have parallel lines, from three families of three lines and three families of two. That leaves 33 intersecting pairs. The table accounts for all of them, since the triple point contributes three pairs and the other 30 locations one each.

The integer locations therefore cost 2 + 2 + 16 = **20 repeated counts** if they fit. At a larger scale some fractions can become integers as well. We next show that a contender on a large board cannot avoid the 20 losses.

## 4. Bringing the shape close to the center

Write U = (u,v), c = (n − 1)/2, p = u − v and q = u + v − 2c. A diagonal x − y = d loses |d| sites from n. A diagonal x + y = s loses |s − 2c|. Summing the losses of Q at scale t gives

∗ **L = |p| + 2 max(|p|,t) + 2 max(|q|,t) ≥ 4t**.

Write J for the excess counts at unselected lattice sites, so a site on three lines costs two. Coverage at least T implies L + J ≤ 11n + 4⌈n/2⌉ − 24 − T ≤ 26. The three lines through U give J ≥ 2. Thus t ≤ 6 and |p| + |q| ≤ L/2 ≤ 12. Each coordinate of U lies within six units of c. The distance to every edge is at least 18½, enough for all the integer offsets on page 3 since 3t ≤ 18. Consequently J ≥ 20, L ≤ 6 and **t = 1**. At this scale J = 20 exactly.

![The pair lines at scales one and two. Orange rings indicate repeated counts.](six-crossings.svg)

The two lines 2x − y = ±1 in relative coordinates meet exactly the board rows of parity opposite to v. Each eligible row yields one site on each line. The column stays inside because it differs from u by at most (c + 7)/2 and c ≥ 24½. The other two lines similarly use the columns of parity opposite to u.

**Even side.** The four short lines have 2n sites in total. Coverage is 13n − 44 − L. Equality at T requires L = 4, so p = 0 and q = ±1. This puts u = v = c ± ½.

**Odd side.** The short lines have 2n + δ(u) + δ(v) sites, with δ equal to 1 on odd integers and −1 on even ones. When c is odd, reaching T requires L = 4 and both coordinates odd. This forces U = (c,c). When c is even, opposite parities would require L ≤ 4 and hence p = 0, impossible. Two even coordinates also fall short. Two odd ones require L ≤ 6. Then p is even and must be zero, since |p| ≥ 2 costs at least eight. Thus q = ±2 and u = v = c ± 1.

All listed positions fit and attain T by this same count. This proves the theorem and the classification for n ≥ 50.

## 5. How the finite check works

For 14 ≤ n ≤ 49 the program `tools/six.py` enumerates shapes, then translates them. It uses only integer arithmetic. Suppose a legal set reaches the value T in the theorem on page 1. For m main pairs the basic line count gives

∗ **mn + (15 − m)⌈n/2⌉ − 24 ≥ T**.

Substitute one fewer main pair than in the middle column below. The inequality fails throughout that interval. Thus the last column gives necessary prefix counts, as explained below.

| Sides | Main pairs needed | Minimum counts at 2, 3, 4, 5 and 6 dots |
|:---|---:|:---|
| 14–17 | 8 | 1, 2, 4, 6, 8 |
| 18–25 | 9 | 1, 2, 4, 6, 9 |
| 26–49 | 10 | 1, 3, 5, 7, 10 |

### A graph with one vertex per dot

Join the two vertices of each main pair. At j vertices and e edges, some vertex has degree at most ⌊2e/j⌋, since the sum of the degrees is 2e. Remove a vertex of smallest degree. At least **e − ⌊2e/j⌋** edges remain. This bound is nondecreasing in e. Repeating it gives the prefix counts from right to left. Every target placement can be built in the reverse order.

Start from every possible horizontal or diagonal pair length, allowing a rotation or reflection. At each stage try every new position that can fit in a square as large as the last board of the interval after translation. If one new edge is needed, the position lies on a main line through an old dot. If two or more are needed, it lies at an intersection of two such lines in different directions. Equal directions would give a collinear triple. When no edge is needed all sites in range are considered.

Reject a triple or an insertion that would fail the minimum-degree deletion test. Merge shapes under translation and square symmetry. All these tests depend only on the current shape. A change of orientation or origin takes any future continuation to another valid continuation, so merging cannot lose a qualifying set.

Finally try every translation fitting the actual side n. Directional line-length bounds and the exact diagonal shortfalls can reject placements that cannot reach T. Otherwise compute the union of all 15 full lines. Every placement at or above T is retained up to square symmetry. A placement above T or a different class at T makes the check fail.

## 6. All winning placements

Use Q from page 3, scaled by t and centered at U = (c − d, c − d). Here c = (n − 1)/2. Every winning placement is a rotation or reflection of one in the table. A pair in the third column is **(scale t, offset d)**. The offset is per coordinate.

| Side | Maximum | Pairs (t,d) | Placements |
|---:|---:|:---|---:|
| 13 | 123 | (5,1) | 4 |
| 14 | 134 | (1,½), (5,½), (5,1½) | 12 |
| 15 | 149 | (1,0), (5,0), (5,2) | 8 |
| 16 | 160 | (1,½), (5,½), (5,1½) | 12 |
| 17 | 175 | (5,1) | 4 |
| 18 | 186 | (1,½), (5,½) | 8 |
| 19 | 201 | (1,0), (5,0) | 4 |
| Even n ≥ 20 | 13n − 48 | (1,½) | 4 |
| n ≥ 20, remainder 1 | 13n − 48 | (1,1) | 4 |
| n ≥ 20, remainder 3 | 13n − 46 | (1,0) | 2 |

Each pair with d = 0 gives two orientations. Each positive offset gives four placements, one in each quadrant. The bounding square determines both t and its center. Distinct entries therefore describe distinct classes.

### Checks and limits

The three shape searches in Section 5 produce **50,656**, **6,014** and **57** six-dot shapes respectively before translation and the final coverage tests. The small number in the last interval reflects the stronger requirement of ten main pairs. Run `python3 tools/six.py` and compare with `results/six.txt`.

For side 13 the program uses a different bound. If h sites are blocked apart from the j selected dots, the sum of the losses on deleting each dot is at most 2h. A blocked site can be lost only at an endpoint of any one pair that blocks it. Repeatedly removing a cheapest dot leaves h/[j(j − 1)] nondecreasing down to two dots. Thus a qualifying set has an order with **30h ≥ j(j − 1)(T − 6)** at every prefix. The search tries all pairs up to symmetry and every legal extension meeting that bound. It uses primitive lattice steps to trace the full lines.

This second method also checks sides 14–20 with `python3 tests/six_geometry.py --extended`. The [fixed-size note](Fixed-size.pdf) explains why periodic terms arise in general. OpenAI Codex generated this draft and the software. No priority is claimed.
