# How far can four dots reach?

*A proof for every square grid, with no computer search*

## 1. An odd board loses one site

Put four dots on an n × n array of sites, with **no three dots on one line**. Extend a straight line through every pair, in both directions. Count every site on at least one of those lines, including the dots themselves. Call this the **coverage**.

**Theorem.** For every n ≥ 2, the largest possible coverage with four dots is

∗ **6n − 8** when n is even · **6n − 9** when n is odd.

Every best placement is a square with horizontal and vertical sides. Its center is the board center or, on an odd board only, half a unit away in each coordinate.

![A centered square on an even board, a centered square on an odd board, and a shifted square on an odd board.](parity.svg)

Dark dots are selected. Hollow circles are covered. The orange rings show where the two longest diagonals cross. On the even board this crossing falls between sites. On the centered odd board it uses the same site twice.

**The counting argument.** Four dots give six pairs. A line contains at most n sites. It uses two dots, leaving at most n − 2 other sites. This gives the upper bound 4 + 6(n − 2) = **6n − 8**. A loss of one occurs for each site by which a line falls short of n, and for each extra count of an empty site.

The only lines with n sites are rows, columns and the two corner-to-corner diagonals. Indeed, if one coordinate changes by at least two between consecutive lattice sites, fewer than n fit. A diagonal of slope 1 or −1 has n sites only if it reaches opposite corners. Call lines with n sites **full**.

## 2. Why every best placement is a square

Each row or column holds at most two dots. There can be at most two paired rows and two paired columns, since parallel pairs use different dots. If all six lines are full, all four of these rows and columns must occur together with both long diagonals.

**Six full lines.** The four dots must be the corners of a rectangle. One long diagonal through opposite corners makes it a square. Both long diagonals make the square centered. The only possible repeated empty site is their common center. On an even board this costs nothing. On an odd board it costs exactly one. The four board corners always realize these values. This proves both maxima.

**Five full lines.** An odd board can also attain its maximum if five lines are full, one has n − 1 sites, and no empty site is counted twice. We show that the five full lines cannot include both long diagonals.

![Two forced overlaps. The orange ring marks the empty site counted twice.](overlap.svg)

If the center is empty, the diagonals count it twice. If the center O is a dot, put O at (0,0). Each long diagonal has one further dot. The three other full lines must be two rows and one column, after an optional rotation. One row contains O and the fourth dot D. The other row holds both diagonal dots, say A = (a,a) and B = (−a,a), with a nonzero.

To pair a column, D must be (a,0) or (−a,0). Choose the first by reflection. The paired column and the line OB now both cover the empty site E = (a,−a). This is impossible under the no-overlap requirement.

Thus four of the five full lines are rows and columns. Again the dots form an axis-aligned square. One diagonal is full and the other misses by one site. The lines have equations y = x and x + y = n + 1 ± 1, up to reflection in the usual coordinates 1 through n. The square center is displaced by half a unit in each coordinate. Conversely these shifts make the diagonals cross between sites, with exactly the required lengths.

## 3. How many ways are there?

Write **m = ⌊n/2⌋**. Two placements belong to the same class if rotating or reflecting the board takes one to the other. We count positions on the original board as well as classes.

**Four dots.** There are m centered squares. For even n their side lengths are 1, 3, …, n − 1. For odd n the centered squares have side lengths 2, 4, …, n − 1. The odd board also has m odd side lengths 1, 3, …, n − 2, each allowing four equivalent shifts. We get m placements in m classes for even n and 5m placements in 2m classes for odd n.

**Two dots.** To cover n sites, choose a full line and two sites on it. There are 2n + 2 full lines and C = n(n − 1)/2 choices per line. Reversing a line fixes m of these pairs and matches the rest in twos. That gives P = (C + m)/2 = ⌊n²/4⌋ pairs up to reversal. Up to board symmetry there are ⌈n/2⌉ row or column positions and one kind of long diagonal. This gives (⌈n/2⌉ + 1)P classes.

![Two types of triangle with three full sides.](triads.svg)

**Three dots.** The maximum is 3 + 3(n − 2) = 3n − 3. The sides of a triangle meet only at the dots, so achieving the maximum means all three sides are full.

With one long diagonal, choose that diagonal, two sites on it, and either of the other two corners of their axis-aligned square. There are 4C placements. Reflection across the chosen diagonal exchanges the two corners. Reversing the diagonal is also possible, leaving P classes.

With both long diagonals, their common site must be a dot. This requires odd n. Any noncentral row or column supplies the other two dots, adding 2(n − 1) placements in m classes distinguished by distance to the center.

**On the 13 × 13 board**, the maxima for two, three and four dots are 13, 36 and 69. The respective counts are 2,184, 336 and 30 placements, or 336, 48 and 12 classes. All follow from the argument above.

*AI-generated draft by OpenAI Codex. Independent review is welcome.*
