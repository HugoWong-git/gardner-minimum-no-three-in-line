# Why seven dots cannot finish the board

*An elementary lower bound for the all-slopes problem on a 13 × 13 grid*

Put dots on a 13 × 13 grid so no three dots lie on one straight line. A board is **complete** if every empty site lies on a line through two dots. We will prove with pencil and paper that a complete board needs **at least eight dots**.

## 1. Count the lines

Call rows, columns and the diagonals of slopes +1 and −1 the four **main directions**. A line in one of these directions contains at most 13 sites, so a pair of dots on it can block at most 11 empty sites.

Every other line through two grid sites can block at most **five** empty sites. To see why, move from one lattice site on the line to the next. At least one coordinate changes by two or more at every step. There are only 12 units to travel in that coordinate, so at most six steps, or seven sites, fit. Two sites are already occupied.

![A paired row and a line of slope one half. The solid green marks are dots.](lines.svg)

The solid dots in each diagram block the hollow circles. With six or fewer dots, there are at most 15 pairs. At most three pairs can point in each main direction because parallel lines use disjoint pairs. Thus at most 5 × 15 + 6 × 12 = 147 sites can be blocked. At least 163 are empty. This rules out six or fewer dots.

Now suppose **seven** dots suffice. There are 21 pairs and 162 empty sites. If m pairs point in the main directions, they and all the other pairs block at most 5 × 21 + 6m sites. This requires **m ≥ 10**. Each main direction still accounts for at most three pairs.

## 2. Cross out rows and columns that contain a pair

Let a rows and b columns contain two dots each. Rotate the board if needed so a ≥ b. Write d for the combined number of paired diagonals in the two main diagonal directions. Thus m = a + b + d and d ≤ 6. Since a + b ≥ 4, the table below covers every possibility.

![The green shading marks the three paired rows and columns. A compact 10 by 10 array remains.](crossout.svg)

After crossing out the paired rows and columns, the remaining array has R = 13 − a rows and C = 13 − b columns. At most 7 − 2a dots remain. Each of the 21 − m other lines can block at most five empty sites. For the diagonals, count every site they meet in this array, even if doing so counts a dot or some other site twice. All of these allowances favor the proposed solution.

| a | b | d | Sites left | Dots at most | Other lines at most | Diagonals at most | Total at most |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 6 | 120 | 1 | 55 | 60 | 116 |
| 2 | 2 | 6 | 121 | 3 | 55 | 62 | 120 |
| 3 | 2 | 5 | 110 | 1 | 55 | 50 | 106 |
| 3 | 2 | 6 | 110 | 1 | 50 | 58 | 109 |
| 3 | 3 | 4 | 100 | 1 | 55 | 40 | 96 |
| 3 | 3 | 5 | 100 | 1 | 50 | 47 | 98 |
| 3 | 3 | 6 | 100 | 1 | 45 | **53** | **99** |

Here is how to check the diagonal column. Number the surviving rows and columns in order, retaining their original relative positions. A diagonal visits at most R sites. When it visits all R rows, its first site has at most C − R + 1 possible columns, counting from the appropriate side. It must leave at least R − 1 columns for its later sites. Parallel diagonals cannot share a first site.

Consequently, on an 11 × 11 array three parallel diagonals cover at most 11 + 10 + 10 = 31 sites. On a 10 × 11 array the maximum allowed by this argument is 10 + 10 + 9 = 29. On a 10 × 10 array three cover at most 28 and two cover at most 19. These facts give all entries except the final 53.

## 3. The last case on the 10 × 10 array

The six diagonals consist of two families of three parallel lines. Each family covers at most 28 sites. If both cover at most 26, their union has at most 52 sites. Otherwise call a family covering at least 27 sites the first family. Read the columns in the direction that makes both row and column numbers increase along its lines.

For a line visiting nine sites, its j-th site is in row j or j + 1 and column j or j + 1. Thus it stays in the three central diagonals of the **numbered array**, where the two indices differ by at most one. Numbering can change the physical spacing of the lines. Only the order of the surviving rows and columns matters.

![Two rank diagrams showing the central diagonals and the limitation on lines of the opposite direction.](bands.svg)

Along an opposite line (orange), row numbers increase as column numbers decrease. At most four of its sites can have column at least two larger than row. Indeed, its fifth such site would have row at least 5 and column at most 6. Reverse the order for the other side.

**Case A. No first-family line visits ten sites.** All three then visit nine sites. Their 27 sites fill all but one of the 28 sites in the central band. Each opposite line adds at most eight sites outside that band. The union has at most 28 + 3 × 8 = **52** sites.

**Case B. One first-family line visits ten sites.** It occupies the whole central diagonal. At least one other line visits nine sites. It must occupy a whole neighboring diagonal. Its row and column indices differ by one, and switching sides would repeat a row or column between consecutive sites.

Swap rows and columns if necessary so the two occupied diagonals have column equal to row or row + 1. On one side of this strip, an opposite line adds at most four sites as above. On the other side, where row exceeds column, it adds at most five. To add five there it must visit **row 6, column 5**. The first of those five sites has row at most 6 and column at least 5. Only one of the three parallel lines can visit that site. They therefore add at most 9 + 8 + 8 = 25 sites in all. The union has at most 28 + 25 = **53** sites.

This proves the final table entry. In every row the total falls short of the number of sites left. At least one position must remain open, contradicting completeness. **Eight or more dots are necessary.**

The stronger lower bounds in the research note require computation.

*AI-generated draft by OpenAI Codex. Independent review is welcome.*
