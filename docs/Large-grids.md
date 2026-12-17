# Eighty-four dots can finish 10,000 sites

*Explicit complete sets on every square grid of side 32 through 100*

## 1. The result

On an n × n grid, place dots so that no three lie on one straight line. A pair of dots **blocks** every other site on its line, including sites beyond the dots. A placement is **complete** when it obeys the rule and every empty site is blocked. Let I(n) be the fewest dots that can achieve this.

∗ **For every integer n from 32 to 100, we have 10I(n) ≤ 9n.**

We prove this finite statement by giving coordinates for each side. For example, **84 dots suffice on both the 96 × 96 and 100 × 100 boards**.

![Two grids of 84 dots. The eleven orange dots in each wedge determine the entire placement by symmetry.](large-sets.svg)

On side 100 the 84 dots determine 3,486 lines. Together the lines reach all 10,000 sites. A line through only two nearby dots can do a great deal of work because it extends to both edges.

### What the examples improve

[Zhang, Zhuang, Wang and Kaplan, Figure 11](https://arxiv.org/pdf/2606.26399#page=29) illustrate a 92-dot complete set on side 96. The left example saves eight dots relative to that illustration. We make no claim that 84 is best or that this is the first improvement. The bound above concerns a finite interval. It does not predict what happens on arbitrarily large squares.

## 2. Reconstruct the two examples

Use coordinates (column, row), starting at (1,1) in the upper left. For each starting dot (x,y), take all images obtained by swapping the coordinates and replacing either or both coordinates t by n + 1 − t. Keep one copy of each site.

**Side 96.** (11,1), (47,2), (18,5), (41,6), (45,12), (37,13), (21,16), (26,17), (39,20), (46,31), (43,43).

**Side 100.** (1,1), (13,2), (26,5), (35,6), (47,12), (24,14), (17,15), (28,19), (25,21), (42,23), (40,33).

On each board one starting dot is on the diagonal, so it produces four different sites. Each other starting dot produces eight. The groups are disjoint because each has a different representative in the wedge on page 1. The total is 4 + 10 × 8 = 84.

### Check one of the lines on side 96

From (86,1) to (11,96) the change is (−75,95). Divide by the greatest common divisor, 5, to get (−15,19). This is the shortest integer step in that direction.

![Exact collinearity check at a blocked site on the 96 by 96 board.](large-line.svg)

For an empty site P let (a,b) and (c,d) be its displacements to two distinct dots. Then P is blocked by those dots precisely when **ad = bc**. The equality says that the two displacements are parallel. It also works for vertical and horizontal lines. Open the [offline explorer](../large.html) to try another site.

## 3. The full list of sizes

Each entry below gives the number of dots in the supplied construction. A range includes both ends. Each side has its own coordinate file in [results/constructions](../results/constructions/).

| Sides | Dots | Sides | Dots |
|:---|---:|:---|---:|
| 32–36 | 28 | 68–74 | 60 |
| 37–39 | 32 | 75, 77 | 64 |
| 40–46 | 36 | 76, 78–82 | 68 |
| 47–49 | 40 | 83–85 | 72 |
| 50–54 | 44 | 86–88, 90 | 76 |
| 55–59 | 48 | 89, 91–93 | 80 |
| 60–64 | 52 | 94–98, 100 | 84 |
| 65–67 | 56 | 99 | 88 |

### Proof by finite verification

First check that every dot is inside the board and no two entries coincide. For each unordered pair, divide the displacement by the greatest common divisor of its absolute components and walk in both directions up to the edges. Mark every visited site. Reject a placement if any walk meets a third dot.

This finds every lattice site of the line. Indeed, if the reduced displacement is (u,v), then gcd(|u|,|v|) = 1. There are integers r and s with ru + sv = 1. If both coordinates of t(u,v) are integers, then t = r(tu) + s(tv) is an integer too. Thus the walk misses no site between successive steps.

The calculation checks **118,290 pairs** on **69 boards** containing **327,934 sites** altogether. It finds no collinear triple and no unmarked site. These results can be reproduced with the integer checks on page 4. Every selected site belongs to at least one pair. Therefore all the placements are legal and complete.

Finally, for each dot count in the table multiply it by ten and compare with nine times the **smallest** side listed for it. Every comparison succeeds. For 36 dots the smallest side is 40, giving equality. This proves the stated bound throughout the interval.

## 4. How to check or extend the result

### Three ways to check the mathematics

1. **Use direct arithmetic.** Run <code>python3 tools/check_grid.py results/constructions/100.txt --side 100</code>. This checks every triple of dots and looks for a blocking pair at every empty site by the equality on page 2.
2. **Test the whole interval.** Run <code>python3 tests/large_grids.py --direct</code>. The test checks the walks from page 3, solves the line equations one column at a time and applies the direct test to all 69 boards. It also compares the explorer’s embedded examples with the coordinate files.
3. **Check a formal proof.** Run <code>make proof-large</code> with Coq 8.20.1. The mathematical statement in [Range.v](../formal/large/Range.v) quantifies over all sizes in the interval. The proof uses integer coordinates and determinants. Coq verifies legality and checks a proposed blocking pair at each site. The generator can suggest pairs but cannot make a false equality pass. The final step runs <code>coqchk</code>.

### Finding examples

We searched mostly with patterns that are unchanged under all eight square symmetries. A move can remove a few whole groups of related dots and try new groups in their place. We favored moves that reduced the number of unblocked groups of sites. We also sometimes accepted a worse move to try to escape a local minimum. This search can find examples. Failing to find one says nothing about impossibility.

There is another useful shortcut. Start from a complete placement on a larger square. Cut off outer rows or columns that contain no dots, leaving a smaller square. Every retained site keeps its blocking pair because both dots are still present. This also explains why some of the final examples have fewer symmetries than the original board.

### Context

[Geometry-Aware MCTS for Extremal Problems in Combinatorial Geometry, Table 1](https://arxiv.org/pdf/2606.26399#page=10) reports an empirical fit of about 0.95n for complete sets on sides 37–96. That fit is a trend across examples. A comparison at an individual size needs the specific construction, as on page 1.

OpenAI Codex generated this research draft. The data, checks and proof are provided for independent review.
