# How large a square can 28 dots finish?

*An exact classification with all eight symmetries of the square*

## 1. Three published pictures and a question

On an n × n grid, place dots with no three on a straight line. Call the pattern **complete** if every empty site lies on a line through two dots. All slopes count. Require the pattern to look the same after every rotation and reflection of the square. Completeness still tests each empty site individually.

[Aichholzer, Eppstein and Hainzl, Figure 5](https://arxiv.org/pdf/2203.13170#page=9) give three such examples using 28 dots on side 36. Could a fourth pattern work? Could the same number of dots finish a larger square?

![The three 28-dot patterns on side 36, with the diagonal dots in amber.](sizes-36.svg)

∗ **There are exactly three such patterns on side 36. No larger square admits a fully symmetric complete pattern with at most 28 dots.**

Here and throughout, n ≥ 2. A placement is a set of sites on a specified board. The table counts placements with **exactly** k dots, across all sides and on the last possible side. Each is already invariant under all eight symmetries.

| Dots k | Largest side | Placements on that side | Placements across all sides |
|---:|---:|---:|---:|
| 4 | 4 | 2 | 4 |
| 8 | 9 | 1 | 9 |
| 12 | 14 | 16 | 74 |
| 16 | 19 | 3 | 143 |
| 20 | 24 | 16 | 1,153 |
| 24 | 29 | 9 | 3,405 |
| 28 | 36 | 3 | 20,097 |

The largest side goes up by five in each of the first five jumps. The last jump is seven. Pages 2–3 give a hand check of pattern C. The **exhaustiveness** claim uses the finite enumeration proved sufficient on pages 4–5. Page 6 gives the minimum separately for each side through 36.

## 2. Check one example by hand

Center the board at the origin and double the coordinates. On side 36 each coordinate is an odd number from −35 to 35. For instance, site (1,1) in ordinary column and row numbers becomes (−35,−35). Changing signs or interchanging the coordinates gives the eight symmetries. All sites obtained from a starting pair (a,b) this way form its **orbit**.

Here is all the data for the pictures. The order in the published Figure 5 is B, C, A, reading left to right and then down. The drawings on page 1 were generated from the enumeration.

| Pattern | Four starting pairs in doubled coordinates |
|:---|:---|
| A | (7,5) (9,9) (15,11) (17,3) |
| B | (9,9) (11,1) (27,25) (31,15) |
| C | (13,3) (15,9) (17,5) (27,27) |

In pattern C, (27,27) generates four dots and each other starting pair generates eight. All four orbits are disjoint. Thus 4 + 3 × 8 = 28.

### No three of the 28 dots line up

A triple could be moved by symmetry so one of its dots was one of the four starting pairs. From each such dot, the slopes to the other 27 must all be distinct. Here are the lists in increasing order. The symbol ∞ means vertical. Check a slope by dividing the change in y by the change in x.

**(13,3)** &nbsp; −6, −3, −15/7, −2, −7/4, −1, −7/9, −5/8, −3/5, −6/11, −3/14, −1/15, 0, 3/13, 4/15, 3/7, 1/2, 3/4, 9/11, 1, 10/9, 8/5, 12/7, 5/2, 3, 9/2, ∞.

**(15,9)** &nbsp; −7, −3, −2, −1, −4/5, −3/7, −2/5, −1/3, −1/4, −2/9, 0, 1/8, 3/14, 3/7, 7/16, 3/5, 6/7, 1, 11/9, 13/10, 3/2, 11/6, 13/5, 3, 4, 6, ∞.

**(17,5)** &nbsp; −16/5, −2, −5/4, −1, −4/7, −6/11, −1/2, −2/5, −5/13, −1/8, 0, 1/15, 4/15, 5/17, 7/16, 1/2, 8/11, 10/13, 9/10, 1, 9/7, 11/6, 2, 11/5, 5/2, 7, ∞.

**(27,27)** &nbsp; 0, 5/16, 1/3, 3/7, 5/11, 7/15, 1/2, 7/12, 3/5, 2/3, 8/11, 3/4, 6/7, 1, 7/6, 4/3, 11/8, 3/2, 5/3, 12/7, 2, 15/7, 11/5, 7/3, 3, 16/5, ∞.

There is no repetition within any list. For example, the slope from (13,3) to (17,5) is 2/4 = 1/2. The slope back is also 1/2, in a different list.

## 3. Check that every empty site is blocked

Each coordinate value used by a dot in pattern C gives a full row and column with two dots each. These lines cover all sites on them. Both long diagonals are covered by the orbit of (27,27). By symmetry we only need to check pairs x > y drawn from the 11 unused positive coordinates

∗ **1, 7, 11, 19, 21, 23, 25, 29, 31, 33, 35.**

Of these 55 pairs, 25 have x − y or x + y in **{6, 10, 12, 16, 22, 24}**. Each is covered. Indeed, the dots (a,b) and (b,a) lie on x + y = a + b. Changing signs gives both diagonal directions and the constants ±(a + b) and ±(a − b). The first three orbits supply exactly these six positive constants.

### Fourteen lines finish the check

The last column lists sites on the line through the two dots in that row. To match them to the 30 remaining pairs, take absolute values and put the larger coordinate first. Each pair then occurs once.

| Dot P | Dot Q | Step v | Sites on the line P + tv |
|:---|:---|:---|:---|
| (15,9) | (13,−3) | (1,6) | (19,33) |
| (15,9) | (13,3) | (1,3) | (1,−33) (19,21) |
| (17,5) | (−3,13) | (5,−2) | (−33,25) (−23,21) |
| (17,5) | (3,−13) | (7,9) | (−11,−31) (31,23) |
| (17,5) | (3,13) | (7,−4) | (−25,29) |
| (17,5) | (9,−15) | (2,5) | (1,−35) |
| (17,5) | (9,15) | (4,−5) | (−7,35) |
| (17,5) | (13,−3) | (1,2) | (−1,−31) (11,−7) (25,21) (31,33) |
| (17,5) | (13,3) | (2,1) | (−35,−21) (21,7) (29,11) |
| (17,5) | (15,9) | (1,−2) | (7,25) (19,1) (25,−11) (35,−31) |
| (27,27) | (−9,−15) | (6,7) | (−21,−29) |
| (27,27) | (−3,−13) | (3,4) | (33,35) |
| (27,27) | (5,−17) | (1,2) | (−1,−29) (19,11) (23,19) (25,23) (29,31) |
| (27,27) | (15,−9) | (1,3) | (7,−33) (29,33) |

In the first row Q = P − 2v and (19,33) = P + 4v. Interchanging coordinates shows that (33,19) is covered as well. The step is a direction vector in the doubled coordinates, so a single step need not land on a grid site. Only the points displayed need to lie on the board.

This finishes the existence proof using only integer arithmetic. The [test of the printed tables](../tests/side36.py) recalculates all slopes and checks all lines and all 30 representatives.

## 4. Reducing infinitely many boards to two

### An upper limit on the side

On the original integer grid, reduce each pair displacement by its greatest common divisor. The larger absolute coordinate of the resulting step is the **height** h. A line with this step meets at most ⌈n/h⌉ sites. Let W be the sum of 1/h over all m = k(k − 1)/2 pairs of dots. Each line covers at most ⌈n/h⌉ − 2 empty sites. Hence a complete pattern needs

∗ **n² ≤ k + Σ (⌈n/h⌉ − 2) ≤ nW + k − m.**

The center cannot occur in a fully symmetric complete set. Another dot and its opposite would make a triple with it, and the center alone would leave sites open. Every other orbit has at least four dots. Thus k ≥ 4, giving m > k and n < W.

At any one dot all directions are different, identifying opposite directions. Heights 1, 2 and 3 have respectively 4, 4 and 8 directions. They come from the axes, the diagonals and the reduced steps with absolute coordinates (2,1), (3,1), (3,2) in either order. With at most 27 partners, the remaining 11 slots contribute at most 1/4 each. Summing over dots and dividing by two,

∗ **W ≤ 14(4 + 4/2 + 8/3 + 11/4) = 959/6 < 160.**

### Keep the center fixed

Embed all odd boards in side 159 and all even ones in side 158. Use doubled coordinates for both. For a fixed pattern the first board containing it has side one plus the largest absolute coordinate. If any empty site is open, it stays open on every larger board of the same parity. The dots and their lines stay fixed.

![Sixteen dots on three centered boards. The first extra openings appear on side 19.](sizes-interval.svg)

Thus the complete boards for this one pattern form an interval in steps of two, possibly empty. The diagram uses (4,2), (6,6) and (8,0). These sixteen dots finish exactly the odd sides from 9 to 17.

## 5. Why the enumeration misses no pattern

### Select entire orbits

Use starting pairs (a,b) with a ≥ b ≥ 0 and a > 0. Interchange coordinates and choose either sign independently. The sizes depend on which equalities hold.

| Condition | Orbit size | Maximum number of these orbits |
|:---|---:|:---|
| b = 0 | 4 | One. Two would put four dots on a central axis. |
| a = b | 4 | One. Two would put four dots on a long diagonal. |
| 0 < b < a | 8 | Three. Four would require 32 dots. |

The [enumerator](../src/square_sizes.cpp) chooses up to three eight-dot orbits in decreasing index order. It then tries no four-dot orbit, one of either type, or one of each when the budget permits. It rejects any selection already known to contain a collinear triple. Every eligible selection occurs in this order.

### Test a small central region first

List the site orbits starting at the center and proceeding to the edges. For speed, keep track of which of the first 64 are on lines through pairs of selected dots. These lines include their endpoints. The number 64 is only the size of one machine word.

For two selected orbits, we may fix the first endpoint and try every different second endpoint in the other orbit, or in the same one for an internal pair. A symmetry sends any first endpoint to the fixed one, keeps each orbit invariant and preserves lines. Thus we find every site orbit covered by these pairs. If a third selected dot occurs on a tested line, rejection is safe.

Suppose only the last four-dot orbit is left to choose. Any uncovered central orbit on the board already required must be covered by a line involving this last choice. For each such need, keep precisely the choices supplying it, by an internal pair or by a pair with an earlier orbit. Intersect these lists. A valid choice survives every test. When all choices are fixed, test central coverage again on the smallest board containing them.

### Test every surviving selection on the entire board

Trace every actual pair line from edge to edge in primitive integer steps. Reject a third selected dot on any line. Locate the smallest centered square containing an uncovered site. Its side minus two is the last possible side. If all sites are covered, use the host side. Record the interval only when its last side is at least its first.

These steps justify the finite calculation. The [interval file](../results/symmetric/intervals.csv) expands to **24,885 placements**. The counts depend on executing the enumeration. The examples on page 1 alone cannot establish a maximum.

## 6. What happens as the board grows?

Let F(n) be the **minimum** number of dots in a fully symmetric complete set. Reading the first positive column in each row of [the size table](../results/symmetric/by-size.csv) gives all but two of the following values.

![Minimum number of dots on each side. Orange bars mark the five decreases.](sizes-minima.svg)

| F(n) | Sides n |
|---:|:---|
| 4 | 2–4 |
| 8 | 5–7, 9 |
| 12 | 8, 10–12, 14 |
| 16 | 13, 15–19 |
| 20 | 20–24 |
| 24 | 25–27, 29 |
| 28 | 28, 30–32, 34, 36 |
| 32 | 33, 35 |

All orbit sizes are multiples of four. On sides 33 and 35 the enumeration excludes 28 or fewer dots. The following starting pairs give matching 32-dot examples.

**Side 33.** (2,0) (4,4) (10,6) (28,22) (30,12)

**Side 35.** (2,0) (4,4) (12,6) (22,18) (34,14)

### How to check the result

Run `make square-sizes` in the repository. It redoes the enumeration and runs a [second search](../tools/square_sizes.py) that works one side at a time, testing every legal union of orbits directly. The two lists agree placement by placement on sides 2–38. Only the host-board calculation covers the remaining sides up to 159. The [separate proof](Symmetry.pdf) treats sides 13 and 14 by hand and in Coq.

**Scope.** This is a classification under full square symmetry. Smaller asymmetric sets may exist. The three examples are due to Aichholzer, Eppstein and Hainzl, [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913). OpenAI Codex generated this draft. No claim of priority is made.
