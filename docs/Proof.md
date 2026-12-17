# How few dots finish Gardner’s grid?

*The all-slopes problem on 13 × 13 and 14 × 14 grids · Research draft for review*

## 1. The question and two constructions

Put dots on the sites of a square grid. A set is **legal** if no three dots lie on a straight line. A line can have any slope and extends in both directions. An empty site on a line through two dots is **blocked**. All other empty sites are **open**. A legal set is **complete** when no site is open.

Write **I(n)** for the fewest dots in a complete legal set on an n × n grid.

**Computer-assisted result.** We obtain **I(13) = I(14) = 12**. The examples below show that twelve suffice. To rule out eleven or fewer, Sections 2–6 give an exhaustive search with a proof of why it suffices. Sections 7–9 count best placements under several conditions.

![Complete twelve-dot solutions on the two boards.](grids.svg)

To check either example, test that the 220 triples have nonzero signed area. For every empty site, find a pair whose line passes through it. The files `examples/twelve.txt` and `examples/fourteen.txt` give the coordinates, starting at 1 in the upper left. The [checker](../tools/check_grid.py) implements these tests. The formal proof in `Grid.v` also checks the two upper bounds.

**What was already known?** Aichholzer, Eppstein and Hainzl [1] gave upper bounds of 12 on both boards. A December 8 preprint [2] reports I(13) = 12 and maximum coverage 168 with eleven dots. It orders pairs by line length and branches on how to cover an open site. We use a different ordering based on the effect of deleting a dot. The same argument also lets us count the best arrangements at smaller sizes.

## 2. The price of removing a dot

Let S be a legal set of s dots on a board of N sites. Write **h(S)** for the number of blocked sites, excluding the dots. Let **e(S)** count the sites blocked by exactly one pair. Define the **cost** of removing v from S by

∗ **c(v) = h(S) − h(S ∖ {v}).**

A removed dot becomes open. Otherwise the original set would have contained three collinear dots. Two different pairs blocking the same site cannot share an endpoint. The shared dot and the site would determine a single line containing at least three dots.

Consequently a multiply blocked site stays blocked no matter which one dot we remove. A singly blocked site is lost precisely when we remove one of the two dots of its unique pair. Sum over the possible deletions to get the **deletion identity**

∗ **Σ c(v) = 2e(S).**

![Removing one corner from a five by five board frees eight blocked sites.](loss.svg)

In the [interactive example](../index.html#deletion), four corners of a 5 × 5 board block 17 empty sites. The center lies on both diagonals. The other 16 blocked sites have just one pair each. Removing a corner loses three sites on its row, three on its column and two more on its diagonal. All four deletions cost eight. The sum is 32, exactly twice 16.

### Read the construction backward

Imagine that someone hands us a solution. Repeatedly delete a dot of least cost. In a tie prefer the smallest value of a key that stays the same under every board symmetry. Allow every choice if both cost and key tie. Stop at two dots for the first search or three for the second.

Read the sequence backward. At each stage the last dot added has to be a cheapest deletion under the tie rule. **Every solution has at least one such construction order.** This lets us ignore many other orders, including orders that add the most promising dot first.

## 3. How much can the next dot contribute?

Write h and e for the current counts, and h′ and e′ for the counts after adding a dot x at an open site. Set **g = h′ − h**. The new pair lines all pass through x and meet each other nowhere else. Thus every newly blocked site is singly blocked. Some old single sites may become multiply blocked. It follows that e′ ≤ e + g.

Along a reversed deletion order x is a cheapest deletion of the new set. Its cost is g. By the deletion identity,

∗ **(s + 1)g ≤ 2e′ ≤ 2(e + g),  so  g ≤ ⌊2e/(s − 1)⌋.**

We use this only for s ≥ 2. An arbitrary addition need not satisfy it.

### Two tasks, one target

Fix a budget K. A complete set of size at most K must have at least **B = N − K** blocked sites. If we want every legal set of exactly K dots that leaves at most A openings, the required count is **B = N − K − A**. Either task allows us to discard a prefix if even an optimistic continuation cannot reach B.

### The integer bound for the pair search

Let F(s,e) bound the total future increase in h along a reversed deletion order. Set F(K,e) = 0. For decreasing s from K − 1 down to 2 calculate

∗ **b = ⌊2e/(s − 1)⌋, &nbsp; F(s,e) = b + F(s + 1, min(N,e + b)).**

By backward induction F is nonnegative and nondecreasing in e. At the next step g ≤ b and e′ ≤ min(N,e + b). The recursion therefore bounds all remaining gains, even if we stop before reaching K. Reject a prefix when h + F(s,e) < B.

For instance, take N = 169 and K = 10. A hypothetical seven-dot prefix with h = 90 and e = 60 can gain at most 20, then 22, then 25 sites. Its optimistic final count is 157. Completion requires at least 159.

The C++ program also tests **h + g + F(s + 1, min(N,e + g)) ≥ B** before computing e′. This optimistic test is nondecreasing in g, so it gives a lower cutoff for g. After counting e′ the program repeats the test with the actual value. The exact deletion costs and the tie rule must still pass.

## 4. A bound from any group of old dots

The second search can use only a few of the deletion costs. Choose **any r ≥ 2** old dots and let W be the sum of their current costs. Keep following this group, adding each new dot to it.

After one legal addition of gain g, a previously blocked site cannot increase its contribution to the costs of the old dots. A new blocked site has a unique blocking pair with one old endpoint and one new endpoint. It raises the old group’s cost by at most one. Thus the old group’s new cost is at most W + g.

Since the new dot is a cheapest deletion, each old cost after this step is at least g. Including the new dot gives a group of size r + 1 and cost W′. Hence

∗ **rg ≤ W + g, &nbsp; (r − 1)g ≤ W, &nbsp; W′ ≤ W + 2g.**

### Several additions

The current group cost can grow by a factor of at most (r + 1)/(r − 1). Iterating, a future group of size j has cost at most Wj(j − 1)/[r(r − 1)]. The next gain is then at most Wj/[r(r − 1)]. Sum this arithmetic progression for j = r,…,q − 1. The total further gain G satisfies

∗ **2r(r − 1)G ≤ [q(q − 1) − r(r − 1)]W.**

Take q = r + K − s. All terms in the progression are nonnegative, so the same bound holds if completion comes early.

### Which next gains are worth trying?

Let M = B − h be the missing coverage. After the first gain g we still need M − g. Use the preceding bound starting with r + 1 dots and cost at most W + 2g. Put L = q(q − 1) and J = r(r + 1). This gives

∗ **2J(M − g) ≤ (L − J)(W + 2g),  so  2JM ≤ (L − J)W + 2Lg.**

This last inequality is a lower bound on g. The one-step inequality (r − 1)g ≤ W is an upper bound. For each r the strongest tests of this form use the r smallest current costs. The Rust program sorts the costs and intersects the allowed intervals. All comparisons use integers.

Taking the entire old set gives W = 2e. The sum bound then reduces to a simpler test used by a third program, `reference.cpp`, in the smaller control runs.

## 5. Why these searches cover every possibility

**Starting sets.** Sort sites in row order, then represent an unordered pair or triangle by its sorted site numbers. Among the eight rotations and reflections of this list, retain the lexicographically first. A triangle must be noncollinear. Pairs must pass the integer bound. A board of either size cannot be completed with fewer than three dots, since even a full line has only n sites.

**Search rule.** At a retained prefix, test for completion. Otherwise try every open site until the budget is reached. Require the deletion order from Section 2 and the relevant bounds from Sections 3–4. The fixed-size version reports qualifying prefixes at size K and flags any earlier completion for review. A complete prefix has no legal extension.

**Proof of exhaustiveness.** Suppose a desired set exists. Choose its deletion order and apply a single board symmetry to the entire sequence so that its first pair or triangle is the retained representative. We may freely reorder those initial dots. Every subsequent addition is legal. The blocked counts, deletion costs and tie keys are unchanged under the transformation. At each step our chosen continuation is one that reaches B, so no necessary condition can reject it. Induction along this path shows that the search must find the set up to symmetry. This proof also covers a set with no symmetry of its own.

### Two implementations

| Feature | Pair search in C++ | Triangle search in Rust |
|:---|:---|:---|
| Start | Unordered pairs | Unordered legal triangles |
| Construct lines | Test every site by signed area | Walk in primitive integer steps |
| Track deletions | Single sites and incident lines | Blocked sites with each dot absent |
| Tie key | Least site number over eight images | Squared distance to the center |
| Bound | Integer recursion | Costs of the r cheapest dots |

In C++, let C be the blocked sites, E the single sites and D the union of new lines excluding their endpoints. Then **E′ = (E ∖ D) ∪ (D ∖ C)**. Intersecting E′ with the lines incident to a dot counts exactly its deletion cost.

In Rust let Cᵢ be the sites blocked without old dot i. Its new version is Cᵢ together with D minus the sites on the new pair line through i. This works because the new lines, with endpoints removed, are disjoint. Omitting x simply recovers C. Comparing each partial union with the entire new union gives the costs.

The files `src/search.hpp`, `src/ledger.cpp` and `src/triangles.rs` implement these rules. The programs share the mathematical argument. Their different choices help detect programming errors.

## 6. The unrestricted calculation

The two tasks at budget eleven require **158** blocked sites on side 13 and **185** on side 14. In each case the pair program uses one case per retained pair. The Rust program sorts the representative triangles and distributes them cyclically among 512 blocks, starting with block zero.

| Side | Budget | Starting pairs | Pair visits | Triangle visits |
|---:|---:|---:|---:|---:|
| 13 | 9 | 550 | 22,374,866 | 24,811,474 |
| 13 | 10 | 634 | 985,186,200 | 953,357,716 |
| 13 | 11 | 732 | 35,367,998,024 | 29,050,138,374 |
| 14 | 11 | 780 | 27,291,409,436 | 26,064,607,302 |

There are **97,375** representative triangles on side 13 and **152,154** on side 14, before applying any gain tests. The visit counts above are totals over ordered prefixes. Different orders can reach the same placement. The counts need not match between programs.

**Result.** Neither search found a complete prefix in any of the cases, on either board. In particular, no extension survived all tests into depth eleven. By Section 5 a completion of size at most eleven would have been reached. Hence both minima are at least twelve. The examples on page 1 give the matching upper bounds.

### Controls

The tests compare with known minima through side 12 [1]. On the 4 × 4 grid a separate test enumerates all 65,536 subsets. For all 4,812 legal sets it checks deletion identities and the survival of complete sets under the ordering and coverage tests. Small coverage runs compare the returned sets with direct enumeration. A third implementation of the unrestricted bound visits 1,010,482,828 prefixes at budget ten on side 13, again without a completion.

### What is formally checked?

Coq checks the upper examples, the deletion and extension lemmas, and the reductions that make the pair and triangle searches sufficient. The files `Pairs.v` and `Triangles.v` display the remaining finite premises explicitly. **The budget-eleven searches run outside Coq.** The CSV files record their work. Reading the counts alone cannot prove that the programs explored all required branches.

For comparison, Coq directly proves that **at least nine dots** are necessary on each board. Run `make proof9` to repeat this smaller computation. The complete formal result with *all* square symmetries imposed is described on page 9.

For a structural check run `make audit`. To actually repeat both budget-eleven calculations use `make replay11`. Starting from a fresh checkout avoids reusing local cases. The [results guide](../results/README.md) explains how to repeat a single case and how the saved rows are checked.

## 7. How many sites can k dots cover?

On side 13 let **Mₖ** be the largest number of sites covered by exactly k legal dots. Coverage counts the dots themselves and all blocked sites. For each k, the search tests a proposed minimum number A of open sites. It retains **every** arrangement with at most A openings up to symmetry. If all returned arrangements have exactly A openings and the list is nonempty, the proposed minimum and the list of winners are both established.

| Dots k | Most covered | Fewest open | Classes | Placements |
|---:|---:|---:|---:|---:|
| 2 | 13 | 156 | 336 | 2,184 |
| 3 | 36 | 133 | 48 | 336 |
| 4 | 69 | 100 | 12 | 30 |
| 5 | 91 | 78 | 2 | 16 |
| 6 | 123 | 46 | 1 | 4 |
| 7 | 134 | 35 | 1 | 8 |
| 8 | 154 | 15 | 1 | 8 |
| 9 | 160 | 9 | 2 | 16 |
| 10 | 167 | 2 | 1 | 8 |
| 11 | 168 | 1 | 2 | 16 |

Two placements belong to the same **class** if a rotation or reflection of the whole board takes one to the other. Translations are counted separately unless a board symmetry also works. We use the pair search at every size and the triangle search starting at three dots. For each class the checker expands all distinct images, recomputes the open sites and reconstructs every allowed successful path backward. The forward searches have to match these paths case by case.

For example, the ten-dot result says that there is **only one best pattern** up to square symmetry. It has eight distinct orientations and covers all but two sites. The eight-dot and nine-dot results fit the same construction, as the next page shows.

### A second way to check the small rows

The separate proofs for [four dots](Four-dots.pdf), [five dots](Five-dots.pdf) and [six dots](Six-dots.pdf) give general formulas that include the first five rows. The four-dot note also handles two and three. The [fixed-size theorem](Fixed-size.pdf) explains why periodic corrections to a linear formula eventually suffice for any fixed k as n grows.

## 8. A sequence of best moves

Start on side 13 with the following eight dots in (column, row) coordinates.

∗ **(2,2), (11,2), (5,5), (8,5), (2,8), (11,8), (5,11), (8,11).**

They cover 154 of the 169 sites. Add (4,12) or (9,12). Either choice brings the total to 160. Add the other and the total rises to 167. The only remaining openings are now (6,1) and (7,1). Neither opening blocks the other because there is no dot yet in row 1.

![The common eight-dot core, two additions in row 12 and two final openings in row 1.](sequence.svg)

Adding either of these last two dots covers 168 sites. Adding both completes the board. The first choice, (6,1), gives the eleven-dot example in [2] up to symmetry. The two choices give inequivalent sets. For instance, the unique remaining opening is either on the central column or one site away from it. Its distance to the board center distinguishes the choices.

**Classification.** Up to board symmetry, these choices give every best placement at each size from eight through eleven. The two ninth moves give the two classes at nine and the two eleventh moves give the two classes at eleven. All these best ten- and eleven-dot placements finish in the very same twelve-dot class.

### Why two openings can behave so differently

Suppose every complete set has at least m dots. Any legal set can be extended by adding open sites until none remain. Every site already blocked stays blocked. Thus an s-dot set with a open sites satisfies **s + a ≥ m**. In the equality case, any completion must use all a openings. There is only one such completion, and since it is legal, the openings can be filled in any order.

The ten-dot example permits both additions. The eleven-dot trial in `examples/eleven-open.txt` also has two openings, (1,5) and (2,5), but (5,5) is already occupied. Filling either blocks the other. Both examples can be tried in the offline board. Their behavior can also be checked in `Examples.v`.

## 9. Two different questions about symmetry

A placement can have **some** symmetry, meaning at least one nonidentity rotation or reflection, or **full** symmetry, meaning it is unchanged under all eight transformations.

### Complete twelve-dot placements with some symmetry

A quarter turn implies a half turn. A horizontal mirror becomes a vertical one after a quarter turn, and the diagonal mirrors are similarly related. It is therefore enough to enumerate sets fixed by one specified axis mirror, one specified diagonal mirror or the half turn, then include rotations. Any fixed set is a union of orbits of the chosen transformation. Trying every such union of the required size and discarding a branch as soon as it contains a triple is exhaustive.

The programs `symmetry.cpp` and `orbits.cpp` insert individual dots and whole orbits respectively. They use different axes. After rotation the lists agree. Merging under square symmetry removes overlaps between the three families.

| Exact symmetries besides the identity | Images per class | Classes on 13 | Classes on 14 |
|:---|---:|---:|---:|
| One horizontal or vertical mirror | 4 | 1 | 8 |
| One diagonal mirror | 4 | 118 | 9 |
| Half turn only | 4 | 1 | 1 |
| Both diagonal mirrors and half turn | 2 | 5 | 5 |
| All rotations, no mirrors | 2 | 0 | 1 |
| All rotations and mirrors | 1 | 0 | 16 |
| **Total classes** | | **125** | **40** |

Multiplying each row by its number of images gives **490** placements on side 13 and **100** on side 14. Placements with no symmetry lie outside this count.

### Fewest dots with full symmetry

Require all eight symmetries, while still requiring every empty site to be blocked individually. The minimum is **16 on side 13** and **12 on side 14**. There are respectively **44 and 16** placements at these minima. The larger board needs fewer dots under this condition.

The [symmetry note](Symmetry.pdf) proves the minima by hand. A separate Coq proof in `FullSquare.v`, `FullSquare13.v` and `FullSquare14.v` proves both the minima and the exact counts. It carries out the finite computation itself, with no premise about external searches.

## 10. A guide for readers checking the result

### The eleven-dot mirror count on side 13

There is a short cross-check on the symmetric part of the unrestricted search. An odd set fixed by a half turn would contain the center and a pair of opposite dots. Those three would be collinear. A quarter turn would also give a half turn. In a legal eleven-dot placement a mirror must therefore fix exactly one dot, with five other pairs exchanged by reflection. There can be no second mirror, since the product of two distinct reflections in axes of the square is a nonidentity rotation.

For one specified vertical mirror there are 27,929,452 legal sets. For one specified diagonal mirror there are 44,536,854. No set is complete. The four mirror families are disjoint, giving **144,932,612** symmetric legal placements in **36,233,153** classes. The two implementations reproduce the counts in `results/symmetry.csv`.

### How to check the work

- **By hand.** Check the deletion identity on page 2. Work through the upper examples, the [seven-dot exclusion](By-hand.pdf), or the [full-symmetry proof](Symmetry.pdf).
- **With short programs.** Run `make test audit`. The test suite includes small exhaustive searches. The separate audit checks the saved records and reconstructs positive paths.
- **With the proof assistant.** Run `make proof` with Coq 8.20.1. See [the formal guide](../formal/README.md) for longer direct computations and the exact statements.
- **With full enumeration.** Run `make reproduce`. This includes `make profile` for the table on page 7. These computations can take many hours.

### References and status

1. O. Aichholzer, D. Eppstein and E.-M. Hainzl, [Geometric dominating sets](https://doi.org/10.1016/j.comgeo.2022.101913), Computational Geometry 108 (2023), 101913. [Tables 1 and 2](https://arxiv.org/pdf/2203.13170#page=8).
2. GPT-6.2 Astra, [The minimum size of a maximal no-three-in-line set on the 13 × 13 grid is 12](https://projectdiderot.com/papers/67de38bf-7575-4465-95f5-923251ebc8fe), Project Diderot preprint, December 8, 2026. [PDF with the construction](https://open-author-production.up.railway.app/files/58011f5b-84f2-478e-ab19-b38e454624fa.pdf).
3. L. Zhang, X. Zhuang, T. Wang and N. Kaplan, [Geometry-Aware MCTS for Extremal Problems in Combinatorial Geometry](https://arxiv.org/pdf/2606.26399#page=25), arXiv:2606.26399, Tables 5–7. The geometric domination problem allowing triples is different from the problem here.
4. OEIS Foundation, [A277433](https://oeis.org/A277433), the all-slopes sequence.

OpenAI Codex generated the proofs, code and text and ran the computations. This is a draft for independent review. No priority claim is made.
