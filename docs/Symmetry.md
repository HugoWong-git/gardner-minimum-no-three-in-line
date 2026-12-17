# When a larger grid needs fewer dots

*The minimum under all eight symmetries of a square · Proof and exact counts*

## 1. A drop from sixteen to twelve

Choose sites on a square grid so that no three chosen dots lie on a straight line. A board is **complete** when adding a dot anywhere else would make three in a line. All slopes count, and lines extend in both directions.

Now add one condition. The finished pattern must look exactly the same after any rotation or reflection of the square. Write **F(n)** for the fewest dots in such a pattern on an n × n grid. When checking completeness we still test one new dot at a time, anywhere on the grid.

∗ **F(13) = 16** &nbsp; and &nbsp; **F(14) = 12**.

![Two complete patterns that respect all the symmetries of their boards.](full-square.svg)

The 14 × 14 board has 27 more sites, yet it needs four fewer dots. One reason the geometry changes is that the center of the odd board is a grid site. On the even board the center lies between sites.

| Side | Minimum with all eight symmetries | Placements at that minimum |
|---:|---:|---:|
| 13 | 16 | 44 |
| 14 | 12 | 16 |

Sections 2–5 give a hand-checkable proof of both minima. The longest step is a table with 15 rows. Section 6 gives a second proof in the Coq proof assistant, which also checks the two counts.

**Scope.** Without the symmetry requirement, 12 dots suffice on both boards. Excluding smaller, possibly asymmetric arrangements is a separate question. The results here concern the fully symmetric problem.

## 2. Symmetry leaves only three building blocks

Place the origin at the center, with x increasing rightward and y downward. On side 13 the coordinates run from −6 to 6. On side 14 double the coordinates so that each coordinate is an odd integer from −13 to 13. These choices preserve straight lines.

Each selected dot forces us to include all its images under changes of sign and interchange of the two coordinates. This collection is its **orbit**. The center, when available, cannot be selected. Any other dot and its opposite would then make three in a line, and a lone dot is never complete.

![The three types of noncentral orbit, illustrated on an odd grid.](square-pieces.svg)

For r > 0, let **A(r)** consist of (±r,0) and (0,±r), and let **S(r)** consist of (±r,±r). With a > b > 0, let **G(a,b)** consist of (±a,±b) and (±b,±a). All signs may be chosen independently. Two A orbits would put four dots on a central axis. Two S orbits would put four on a long diagonal. Only one of each is possible.

Four dots cover at most 4 + 6(n − 2) sites, too few here. Eight dots must be one G or the union of A and S. Twelve must be one G together with A or S.

### On an even board of side at least 12, eight cannot suffice

An A orbit is impossible, so consider G(a,b). Its eight points lie on a circle. No three are collinear. Count the sites its 28 pair lines can cover on x = y.

- The eight row and column lines meet this diagonal at just four sites, with coordinates ±a or ±b.
- Four diagonal lines are parallel to x = y. Four others meet it at coordinates ±(a + b)/2 and ±(a − b)/2. Only two of these are odd, since a and b are odd.
- The four lines joining opposite dots meet the diagonal at the origin, between sites.
- The eight remaining lines come in mirror pairs across x = y. None is parallel or perpendicular to that diagonal. Each pair contributes at most one site.

At most 4 + 2 + 4 = **10 sites** are covered on a diagonal of length at least 12. This proves the required lower bound on side 14.

## 3. Checking the two constructions

The two pictures on page 1 have short descriptions in the centered coordinates.

∗ **Side 13** &nbsp; S(6) + A(5) + G(4,2)<br>**Side 14** &nbsp; S(13) + G(9,5)

### No three dots are collinear

For G(a,b), put D = a² + b². Its eight lines in the last bullet on page 2 are obtained from **(a − b)x + (a + b)y = D** by interchanging x and y and changing signs. This line joins (a,b) to (−b,a). The eight images are distinct. The other twenty lines were described on page 2.

Thus a corner (r,r) of S(r) lies on a G line exactly when r is in this list

∗ a, &nbsp;b, &nbsp;(a + b)/2, &nbsp;(a − b)/2, &nbsp;D/(2a), &nbsp;D/(2b).

Conversely, G can meet an S pair line only at r = a or b. In our two constructions 6 and 13 respectively are absent from the list. This checks both unions of S and G. On side 13 it remains to check A. From (5,0) the slopes to the other fifteen dots are 0 and both signs of 6, 2, 4/3, 1, 4/7, 6/11 and 2/9. All are distinct. Symmetry checks the other three A dots.

### Every empty site is blocked

![Rows and columns used by pairs and the last few sites that need checking.](square-axes.svg)

**Side 13.** The paired rows and columns have coordinates 0, ±2, ±4 and ±6. The two long diagonals are covered. Reflecting any remaining site gives (1,3), (3,5) or (1,5). The first two lie on the line through (−4,−2) and (2,4). The third lies on the line through (2,4) and (4,2).

**Side 14.** Remove the paired rows and columns at ±5, ±9 and ±13, then the long diagonals. The remaining checks are x > y in {1,3,7,11}. Four pairs have x − y = 4 or x + y = 14, both G lines. The site (7,1) lies on the line through (13,13) and (9,5). The site (11,1) lies on the line through (−13,13) and (−5,9).

## 4. How to check the small cases on side 13

We still have to exclude eight and twelve dots on side 13. A site is **open** if it is empty and no line through it contains two selected dots. One open site is enough to disprove completeness.

There is a convenient test. Stand at the proposed opening and look at the other dots. Compute the slopes of the lines from that site to each dot. Count a vertical slope as ∞. If all slopes are different, the site is open. Slopes in opposite directions are equal, as required for full lines.

### Eight dots of type A + S

For A(r) + S(s), having r = s puts three dots on a row, and r = 2s puts (r,0), (s,s), (0,r) on a line. A dash records one of those failures. In every other cell, the two digits **xy** give an open site (x,y).

| r ∖ s | 1 | 2 | 3 | 4 | 5 | 6 |
|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 1 | – | 53 | 62 | 62 | 62 | 53 |
| 2 | – | – | 62 | 62 | 62 | 54 |
| 3 | 62 | 53 | – | 62 | 62 | 53 |
| 4 | 54 | – | 54 | – | 64 | 54 |
| 5 | 62 | 53 | 62 | 62 | – | 53 |
| 6 | 62 | 53 | – | 62 | 62 | – |

For example, the first row and second column give (5,3). The slopes to the four axis dots and four square corners are, in increasing order,

∗ **1/7, 1/3, 2/5, 1/2, 5/7, 3/4, 4/5, 5/3**.

No slope is repeated. The same test verifies every numbered entry.

### Twelve dots of type G + A or G + S

In the next table every row begins with a choice of G(a,b). The columns specify a second orbit. The test at the top of page 3 checks a dash in an S column. For A(r) the corresponding list of forbidden values is

∗ a, &nbsp;b, &nbsp;a + b, &nbsp;a − b, &nbsp;D/(a + b), &nbsp;D/(a − b).

Indeed, these are the positive horizontal intercepts of the lines through G pairs. A dot of G lies on an A pair line only at r = a + b or a − b. This also explains how to check each dash without drawing a diagram.

## 5. All fifteen choices for the eight-dot orbit

The row label **ab** denotes G(a,b). Under A or S, a column number denotes r. For example the entry in row 42 under A3 reports an opening at (6,1) for G(4,2) + A(3). Dashes certify a collinear triple using the lists on pages 3 and 4.

| ab | A1 | A2 | A3 | A4 | A5 | A6 | S1 | S2 | S3 | S4 | S5 | S6 |
|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|
| 21 | – | – | – | 66 | – | 66 | – | – | 40 | 53 | 40 | 40 |
| 31 | – | – | – | – | – | 66 | – | – | – | 60 | – | 54 |
| 32 | – | – | – | 66 | – | 66 | 40 | – | – | 60 | 40 | 40 |
| 41 | – | 66 | – | – | – | 55 | – | 53 | 20 | – | 20 | 20 |
| 42 | 66 | – | 61 | – | 66 | – | – | – | – | – | – | 10 |
| 43 | – | 55 | – | – | 66 | 66 | 20 | 60 | – | – | 20 | 50 |
| 51 | – | 66 | 66 | – | – | – | – | – | – | 20 | – | 20 |
| 52 | 66 | – | – | 66 | – | 66 | 40 | – | 40 | 10 | – | 40 |
| 53 | 66 | – | – | 61 | – | 66 | – | 61 | – | – | – | 10 |
| 54 | – | 66 | 61 | – | – | 61 | 20 | 61 | 61 | – | – | 20 |
| 61 | – | 33 | 33 | 33 | – | – | – | 40 | 40 | 30 | 40 | – |
| 62 | 33 | – | 33 | – | – | – | 30 | – | 10 | – | 10 | – |
| 63 | 55 | 55 | – | 55 | – | – | 40 | 40 | – | 20 | 40 | – |
| 64 | 33 | – | 33 | – | 33 | – | – | 30 | 10 | – | – | – |
| 65 | – | 33 | 33 | 33 | – | – | 40 | 40 | 40 | 30 | – | – |

### Two sample entries

For **42 under A3**, the slopes from (6,1) to the eight dots of G(4,2) and the four dots of A(3) are

∗ −3/4, −1/2, −3/8, −1/3, −1/10, 1/9, 3/10, 1/3, 5/8, 2/3, 5/4, 3/2.

For **21 under S3**, the site (4,0) gives both signs of 1/6, 2/5, 3/7, 1/2, 2/3 and 3. Again they are all different. A quick way to check entries on the horizontal axis is to use only the dots above it, then take both signs.

### Why this finishes the proof

All 15 choices with 1 ≤ b < a ≤ 6 occur. The two halves of the table give 38 and 48 numbered entries respectively. The 86 placements they describe are all incomplete. Each remaining case has a collinear triple.

Every row also has at least one numbered entry. Its open site for twelve dots stays open when the second orbit is removed. Thus no G orbit alone can finish the board with eight dots. Page 4 excluded A + S. Together with pages 2 and 3 this proves both minima. **The proof of the minima ends here.**

## 6. An independent proof and the exact counts

The formal proof uses a different finite argument. It can be read in `formal/FullSquare.v`. The files `FullSquare13.v` and `FullSquare14.v` specialize it to the two boards.

### What the proof assistant checks

1. Number sites by rows, starting at zero. Form the distinct images of a site under the eight coordinate transformations. Build a list of these groups. A finite check proves that every grid site occurs exactly once, and that any two sites in a group are related by one of the transformations.
2. Prove that a fully symmetric set takes all or none of each group. A recursive search considers both choices. It skips an inclusion only if the size would exceed 16 on side 13 or 12 on side 14. The theorem `no_omissions` proves that every complete, fully symmetric set up to this size occurs, allowing the dots to be listed in a different order.
3. Test straight lines by integer determinants. For each pair, mark every other grid site on that line. The union of the marks must avoid all selected dots and include all unselected sites. The lemma `passes_spec` proves this test equivalent to legality and completeness for a list of distinct board sites.
4. Compute the list of passing sets. Check each entry for size, completeness and all eight symmetries. Read each entry back in row order to check that no two rows describe the same set. Count the rows. There are **44 on side 13 and 16 on side 14**. Every one attains its board’s minimum.

A fully symmetric placement is unchanged by every board symmetry. Each of the 44 and 16 therefore represents a separate class even if rotations and reflections are identified.

### Reproducing the argument

Use `make proof` with Coq 8.20.1 and its standard library. The theorems `all_minimizers` and `fully_symmetric_minimum` are checked inside Coq. They use no external search output. The build also runs `coqchk` on the proof objects.

For a short, separate enumeration run `python3 tools/full_square.py`. To inspect each winner in the offline board, select **Symmetric solutions**, then **All eight, fewest dots**. Switch board sides to compare them.

**Context.** The underlying minimum problem is studied by Aichholzer, Eppstein and Hainzl in [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913). This note imposes the additional requirement of full square symmetry on the finished placement. OpenAI Codex generated this work. It is a draft for independent review, with no claim of priority.
