# Maximum coverage by five dots

*An elementary theorem on square grids · Proof and independent finite checks*

## 1. The best shape for every side from 13 onward

Select five sites of an n × n square grid, with no three collinear. Draw the ten full straight lines through pairs of selected sites. Count each grid site on their union once, including the five dots. Write **M₅(n)** for the largest possible count.

**Theorem.** For every n ≥ 13, the maximum is

∗ **9n − 25** if n leaves remainder 3 on division by 4<br>**9n − 26** otherwise.

Every maximizing placement has the same local shape. Pick a grid site U. Select its four immediate horizontal and vertical neighbors and one of its four diagonal neighbors. **Leave U empty.** The table specifies where to put U. Any choice of the diagonal neighbor works there.

![Five-dot patterns on a 13 by 13 grid and a magnified neighborhood showing which sites are selected.](cross-five.svg)

| Side n | Allowed locations of U | Placements | Classes |
|:---|:---|---:|---:|
| Even | The four sites closest to the board center | 16 | 3 |
| Remainder 1 | One horizontal or vertical step from the center | 16 | 2 |
| Remainder 3 | The board center | 4 | 1 |

A class identifies placements under rotations and reflections of the board. The maximum on a 13 × 13 grid is **91 sites**. On sides 14 and 15 it is 100 and 110.

The proof counts sites lost to short lines and intersections. Sections 2–5 handle the main argument. Sections 6–8 finish the case of seven main pairs. Section 9 gives a separate computational check and the small-board values.

## 2. What a contender must look like

Use coordinates 0 through n − 1. A **main pair** is horizontal, vertical or on a line of slope 1 or −1. Each of these four directions contains at most two pairs. Indeed, pairs in the same direction use different dots, since a shared dot would make three collinear. Let m be the number of main pairs. Thus m ≤ 8.

For a line through grid sites, divide a displacement vector by the greatest common divisor of its coordinates to obtain a primitive step. The **height** r of the line is the larger absolute coordinate of that step. Consecutive lattice sites are one primitive step apart. In particular, at most 1 + ⌊(n − 1)/r⌋ = ⌈n/r⌉ sites fit on the line. A main line has height 1. Write b = ⌈n/2⌉.

Call a covered site other than a selected dot a **blocked site**. Two pairs blocking the same site cannot share a dot, since two different lines meet only once. With five dots this gives at most two blocking pairs per site. If J blocked sites are counted twice, coverage equals the sum of the ten line lengths in grid sites, minus 15, minus J. Indeed, each line uses two dots, and the five dots are then counted just once.

### Six main pairs cannot suffice

Consider a placement with coverage at least **T = 9n − 26 + ε**, where ε is 1 for remainder 3 and 0 otherwise. If m ≤ 6, coverage is at most 6n + 4b − 15. This falls short for n ≥ 14. On side 13 it can tie only if six lines each have 13 sites and no blocked site is counted twice.

Those six lines must be two rows, two columns and both corner-to-corner diagonals. The four row-column intersections must be selected, as must the board center. Each long diagonal must have both its intersections with the paired rows selected. Thus the center must lie on one of those rows, or that diagonal has three dots. The other row would now need two distinct diagonal intersections and a third dot in the center column. This is impossible.

### The losses when m = 7

A diagonal x − y = d loses |d| sites from n. A diagonal x + y = s loses |s − (n − 1)|. Write L for the sum of all main-line losses. For m = 7 write F for the total shortfall of the other three lines from b sites each. Then

∗ **L + J + F ≤ 7n + 3b − 15 − T**, at most **6** for n = 13 and at most **4** for n ≥ 14.

The right side is nonpositive for n ≥ 22, while L ≥ 1 because at least three diagonal pairs occur. Sections 6–8 rule out seven main pairs for the smaller sides as well.

## 3. Classifying the main directions

At least three of the four main directions occur twice. Work first in coordinates in which there are two paired rows and two paired columns. When m = 8 this is already true. When m = 7 and both diagonal directions occur twice, we may need to use the **diagonal coordinates** (x + y, x − y), which rotate or reflect and rescale the picture. We will return to the original board before counting coverage.

Join each horizontal or vertical pair in these coordinates. The four edges alternate in direction at any shared vertex. Hence they form either a rectangle and an isolated dot, or a path through the five dots. Indeed, degrees are at most two, every cycle is even, and a forest with five vertices and four edges is connected.

**Rectangle.** The rectangle must be a square. Otherwise neither of its diagonals is a main pair, and the fifth dot can add only two diagonal pairs. To give eight main pairs, the fifth dot must lie on two of the unused diagonals through the corners. Their possible intersections are one half-side beyond a side midpoint. In suitable coordinates this gives shape A in Section 4.

**Path.** Write the signed horizontal and vertical steps in order as x, y, z, w. The vertices are (0,0), (x,0), (x,y), (x + z,y), (x + z,y + w). Form two triples of positive lengths

∗ **H = (|x|, |x + z|, |z|)** &nbsp; and &nbsp; **V = (|y|, |y + w|, |w|)**.

A diagonal pair corresponds to an equality Hᵢ = Vⱼ with j ≤ i. These six comparisons account for all pairs outside the path. We need at least three matches. If both triples have distinct entries, three matches must pair entry 1 with 1, 2 with 2, and 3 with 3. The first, third and fifth vertices would have all three joining lines diagonal, impossible for a legal triangle.

Thus one triple repeats a length. Reverse the path and interchange axes if necessary to put the repetition in H. In either triple the largest entry is the sum of the other two. After scaling, H is a permutation of 112, our shorthand for (1,1,2). At least two entries of V must be 1 or 2, since one entry alone gives at most two matches. Thus V is a permutation of 112, 123 or 224.

| H | V giving three matches, with shape from Section 7 | V giving four matches |
|:---:|:---|:---|
| 112 | 121 (1), 123 (4), 132 (6) | 112, collinear triple |
| 121 | 112 (2), 123 (3), 211 (1) | 121, collinear triple |
| 211 | 121 (2), 213 (5) | 112, shape B · 211, collinear triple |

To check the table, make the six comparisons. To recover coordinates take x and y positive by reflection. The middle entry of each triple determines the sign of its last step. Equal triples put vertices 1, 3 and 5 on a line.

## 4. Eight main pairs force a small neighborhood

Use the original board axes. The two eight-pair shapes in Section 3 have the following coordinates relative to a site U after a rotation or reflection. Multiply the displayed offsets by a positive integer t. For A, the fifth dot is in line with a side midpoint, so the side length must be even. For B, the path with H = 211 and V = 112 has vertices (0,0), (2,0), (2,1), (1,1), (1,−1) before scaling. Their bounding square has center (1,0), and a half turn gives the displayed orientation.

![The two possible shapes with eight main pairs. The central site is empty in both.](eight-main.svg)

**Shape A.** Four corners (±1,±1) and the point (0,2). The two other lines have height 3. Within each diagonal direction the two diagonal constants differ by 2t. Thus L ≥ 4t by the triangle inequality. The square center U is counted twice, so J ≥ 1.

For coverage at least T we would need L + J ≤ 11 + 2⌈n/3⌉ − n − ε ≤ 8. Hence t = 1 and L ≤ 7. Put U = (u,v), c = (n − 1)/2, p = u − v and q = u + v − 2c. Here L = |p| + |p − 2| + |q| + |q + 2|. Therefore 2(|p| + |q|) ≤ L + 4, so each of u and v is within 11/4 of c. The following four additional intersections are inside the board, since c ≥ 6.

∗ **(−1,3), (1,3), (−3,−1), (3,−1)** relative to U.

Each is on one side line and a diagonal through the fifth dot. Now L + J ≥ 4 + 5 = 9, excluding A.

**Shape B.** The four offsets (±1,0), (0,±1) and the corner (−1,−1). Two lines have height 2. In the same notation,

∗ **L = 2 max(|p|,t) + 2 max(|q|,t)**.

We have J ≥ 1 from U and L + J ≤ 11 + 2b − n − ε ≤ 12. Thus L is even and at most 10, t ≤ 2, and U is within L/4 ≤ 2½ of the center in both coordinates. If t = 2, two more double counts occur at offsets (−1,0) and (0,−1). At least one of (−2,±4) and at least one of (±4,−2) are also inside the board and counted twice. This gives L + J ≥ 8 + 5 = 13. Only **t = 1** remains.

## 5. Counting the last seven overlaps

For shape B with t = 1, the four axis lines have equations x = −1, x = 0, y = −1, y = 0 relative to U. The diagonal lines have x + y = ±1 or x − y = ±1. The remaining two lines have y = 2x + 1 and x = 2y + 1.

There are 15 ways to choose two disjoint pairs of dots, by leaving out one dot and pairing the other four in three ways. Four of these give parallel lines. The remaining eleven intersections are listed below. They come from solving pairs of the line equations above.

| Type | Intersection offsets relative to U |
|:---|:---|
| Axis lines | (0,0) |
| Axis and diagonal | (−1,−2), (−2,−1), (−1,2), (2,−1) |
| Diagonal and height 2 | (−2,−3), (−3,−2), (−⅔,−⅓), (−⅓,−⅔) |
| Axis and height 2 | (−½,0), (0,−½) |

All seven integer intersections are inside the grid by the margin proved in Section 4. Thus J = 7. Since L + J ≤ 12 and L is even with L ≥ 4, we have L = 4. Equivalently |p| and |q| are at most 1. This means **|u − c| + |v − c| ≤ 1**.

### Why the answer depends on the remainder

If the two shorter lines contain a total of r sites, coverage is now 8n − 26 + r. In board coordinates the first line has Y = v + 2(X − u) + 1. It contains one site for each row of parity opposite to v. Solving for X gives a column within the board since |u − c| and |v − c| are at most 1 and c ≥ 6. The second line gives the analogous count for columns of parity opposite to u.

For even n, each parity occurs n/2 times and r = n. For odd n, an even row index occurs one more time than an odd one. When c is odd, putting U at the center gives r = n + 1. Moving one step away gives n. When c is even, the center gives n − 1 and moving one step gives n. This proves the placement rule and the maximum among eight-pair shapes. These constructions are legal since each of their ten lines contains just two dots, as the equations above show.

For an even board the four nearest sites are equivalent, and the chosen corner can point inward, outward or across the center direction. For the one-step offset on an odd board the corner can point toward the center or away. At the center the four corners are equivalent. The site U is determined by the five dots as the center of their bounding square. Thus these counts give exactly the classes in Section 1.

## 6. Seven main pairs with a rectangle

It remains to show that m = 7 falls short. We keep the loss budget of Section 2. A height of at least 3, 4 or 5 costs at least 2, 3 or 4 units of F respectively, since b − ⌈n/r⌉ has these lower bounds for n ≥ 13.

In the rectangle case of Section 3, take the square to have corners (0,0), (a,0), (0,a), (a,a). The fifth dot must lie on one unused diagonal. Take it at (d,−d) by symmetry. Here a,d are positive coprime integers after removing a common scale t. We have d ≠ a and a ≠ 2d. If d = a, three dots share a column. If a = 2d, the fifth dot and (a,0) make an eighth main pair.

The three nonmain lines go from the fifth dot to the three corners other than (0,0). Their heights in these coordinates are

∗ **max(d, |a − d|), a + d, (a + d)/gcd(|a − d|, a + d)**.

The last denominator is at most two by coprimality.

**If the square is tilted on the board**, these coordinates are the diagonal coordinates of Section 3. The four vertices on the board have the form (±r,0), (0,±r) relative to their center, for an integer r ≥ 1. Hence L ≥ 4r and the center contributes to J. At least one nonmain line on the board has height at least three. Otherwise all three would have height two and would transform to height three in diagonal coordinates, since a step with components 1 and 2 becomes one with components 1 and 3 in absolute value. But the first of the three displayed heights is strictly smaller than the second. Thus L + J + F ≥ 7.

**If the square is horizontal**, L ≥ at because the two parallel diagonal constants differ by at. When a + d ≥ 5, the second and third heights cost at least 4 + 2, and L supplies at least one more.

If a + d = 4 the possibilities are (a,d) = (1,3) and (3,1). The heights are respectively (3,4,2) and (2,4,2). In each case L + F ≥ 6. To stay within budget requires t = 1 and L = a. The corner (0,0) then lies on a central diagonal within a/2 of the center in each coordinate. Indeed the line x − y = 0 must lose nothing, and the other two diagonals straddle the board center or pass through it. Thus (−a,a) is inside, on the row y = a and the diagonal x + y = 0. This is one extra loss.

If a + d = 3 only (1,2) remains. The heights (2,3,3) give F ≥ 4. Thus L ≤ 2 and t ≤ 2. The two diagonal lines through (0,0) put that corner within one unit of the center in each coordinate. Both offsets (−t,t) and (t,−t) are inside and covered twice. This again costs at least seven in total.

## 7. Seven main pairs on an alternating path

Here are the six shapes from Section 3. Each two-digit string ij denotes the offset (i,j). In the original board axes, multiply all offsets by a positive integer t and translate by (u,v). The labels S and D list the constants of x + y and x − y for the three diagonal lines before scaling or translation. A height entry such as 223 lists the three heights 2, 2 and 3. The heights of the remaining lines give lower bounds for F.

| Shape | Five offsets | S | D | Heights | L at least | F at least |
|:---:|:---|---:|:---|:---:|---:|---:|
| 1 | 00 01 10 12 22 | 1 | 0, −1 | 222 | t | 0 |
| 2 | 00 01 11 12 20 | 2 | 0, −1 | 222 | t | 0 |
| 3 | 00 01 11 12 30 | 3 | 0, −1 | 223 | t | 2 |
| 4 | 00 01 11 20 23 | 2 | 0, −1 | 223 | t | 2 |
| 5 | 00 01 20 22 31 | 4 | 0, 2 | 223 | 2t | 2 |
| 6 | 00 01 10 12 32 | 1 | −1, 1 | 233 | 2t | 4 |

**If these offsets are in diagonal coordinates**, transform them back using (x + y, x − y), up to scale and symmetry. The scale in the board axes is an integer since every row has offsets 00 and 01, which transform to points differing by (1,−1). The two lines in each diagonal direction now differ in their constants by at least two. Thus L ≥ 4. In rows 1 to 6, the resulting nonmain heights are respectively 333, 333, 233, 335, 233, 235, found by transforming the pair displacements and dividing out common factors. In every case F ≥ 4, already too much.

**Otherwise use the table directly.** Write e = u + v + tS − 2c and z = u − v. For D = (d₁,d₂) we have

∗ **L = |e| + |z + td₁| + |z + td₂|**.

The following double counts can be checked by drawing the ten lines or intersecting their equations. The middle column always lies in the bounding rectangle. The last column will be used only after checking that the listed sites fit on the board. All entries are offsets before scaling by t.

| Shape | Always inside | Additional intersections |
|:---:|:---|:---|
| 1 | (0,2), (1,1) | (−1,0), (−1,2), (−2,0), (0,−2) |
| 2 | (0,2), (1,0) | (−1,0), (0,4) |
| 3 | (1,0), (2,1) | (−1,0), (0,3) |
| 4 | (0,2), (2,2), (2,1) | (0,−1) |
| 5 | (1,1), (2,1) | (0,−2) |
| 6 | (0,2) | None needed |

Shape 6 already costs at least 2 + 1 + 4 = 7. We finish the other five next.

## 8. Checking the remaining losses

Use 2u = 2c − tS + e + z and 2v = 2c − tS + e − z. In each case suppose the loss budget of Section 2 holds. Recall that c ≥ 6.

![The first and second path shapes with additional intersections marked relative to their origins.](path-five.svg)

**Shape 1.** We start with J ≥ 2, so t ≤ L ≤ 4. Since |e| + |z − t| ≤ L, we have u ≥ c − L/2 ≥ 4. The two sites with offset (−1,0) and (−1,2) fit because u ≥ t and the y coordinates are already in the bounding rectangle. Now J ≥ 4, so t ≤ L ≤ 2. Thus u ≥ 5 and v ≥ c − (L + t)/2 ≥ 4. The two remaining sites in the table also fit. We have J ≥ 6 and L ≥ 1, a contradiction.

**Shape 2.** Again t ≤ L ≤ 4. If t is even, four further double counts occur inside the bounding rectangle at (½,1), (1½,1), (½,1½), (1,½), after multiplication by t. If t = 3 there are three at (⅔,⅔), (4/3,4/3), (⅔,4/3). These are intersections of lines through disjoint pairs. Either case gives L + J ≥ 7.

For t = 1, the bounds u ≥ c − (L + 1)/2 and v ≤ c + (L − 2)/2 put both additional intersections on the board. Hence J ≥ 4. This leaves only n = 13 with L + F ≤ 2. Here

∗ **L = |u + v − 10| + |u − v| + |u − v − 1|**.

The only possibilities are (u,v) = (5,5), (5,4) and (6,5), with L equal to 1, 2 and 2. Two short lines have vertical step two and pass through row v. The third has horizontal step two and passes through column u. An odd row or column gives at most six sites instead of seven. Thus F is at least 2, 1 and 2 respectively. None fits.

**Shapes 3–5.** Each has F ≥ 2 and J ≥ 2. Since L ≥ 1, only n = 13 remains and L ≤ 2.

- In shape 3, t ≤ 2 and |e| + |z| ≤ 2. Thus u ≥ (12 − 3t − 2)/2 ≥ t and v + 3t ≤ (12 + 3t + 2)/2 ≤ 12. Both extra intersections fit, giving J ≥ 4.
- In shape 4, J ≥ 3 leaves L = t = 1. We have v ≥ (12 − 2 − 1)/2 ≥ 1. This gives J ≥ 4.
- In shape 5, L = 2 and t = 1. We have v ≥ (12 − 4 − 2)/2 ≥ 2. This gives J ≥ 3.

All cases exceed the available budget. This finishes the exclusion of seven main pairs and proves the theorem.

## 9. A separate way to check the result

The proof above works for every n ≥ 13. The short Python program `tools/five.py` provides a second route for any specified finite side. It also computes the values below the theorem’s range.

For a legal set of s dots write h for the number of blocked sites, excluding the selected dots. Deleting one dot can unblock a site only if a unique pair blocks it. By the disjointness observation in Section 2 the sum of all deletion losses is at most 2h. A cheapest deletion leaves at least h × (s − 2)/s sites blocked. Thus the ratio h/[s(s − 1)] cannot decrease as we delete a cheapest dot, down to two dots.

For any target coverage C on five dots, there is consequently an insertion order for each qualifying set whose prefixes all satisfy

∗ **20h ≥ s(s − 1)(C − 5)**.

The program tries all initial pairs up to square symmetry and every legal extension satisfying this inequality. It merges repetitions of the same set because the next test depends only on the set. Every set reaching C has a surviving order. Using the values in the table as targets verifies that at least one arrangement reaches each target and none exceeds it. Lines are computed by primitive integer steps.

| Side n | Maximum coverage | Placements | Classes |
|---:|---:|---:|---:|
| 3 | 9 | 16 | 3 |
| 4 | 16 | 8 | 1 |
| 5 | 24 | 8 | 2 |
| 6 | 31 | 32 | 4 |
| 7 | 41 | 8 | 1 |
| 8 | 48 | 8 | 1 |
| 9 | 56 | 40 | 5 |
| 10 | 65 | 8 | 1 |
| 11 | 75 | 8 | 1 |
| 12 | 82 | 24 | 4 |

On sides 13 through 23 the same program recovers exactly the predicted placements, including every rotation and reflection. Its output also illustrates why the classification starts at 13. On side 12 the formula gives the maximum but misses eight placements.

**Context.** Maximizing coverage at a fixed size is related to the minimum complete set studied by Aichholzer, Eppstein and Hainzl in [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913). OpenAI Codex generated this proof and the software. Independent review is welcome. No priority claim is made.
