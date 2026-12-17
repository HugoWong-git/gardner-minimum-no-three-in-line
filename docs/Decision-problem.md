# A Boolean formulation of Gardner’s grid

This is an optional way to check the rules with a SAT solver. The unrestricted question is whether a legal complete board of side n can use at most K dots. An extra switch imposes full square symmetry. The [research note](Proof.md) uses exhaustive geometric searches for the unrestricted lower bounds. There is no unrestricted SAT refutation at budget eleven in this repository.

## Variables and clauses

Give site (x, y) the Boolean variable with index 13(y − 1) + x. Coordinates run from 1 to 13. True means that a dot is present. For other board sizes, replace 13 by the side length.

Collect the sites of every distinct board line with at least three sites. A line is indexed by a primitive integer normal (a, b) of fixed sign and a constant c in the equation ax + by = c. Each pair of grid sites determines one line, so grouping pairs includes every relevant slope. Two-site lines cannot block any site outside their endpoints.

1. **Legality.** For each triple on a line, at least one of the three site variables must be false.
2. **Usable lines.** Give each line a flag. For every site on that line, the flag implies that at least one *other* site on the line is selected. Thus a flagged line has at least two selected sites. Rule 1 makes this exactly two.
3. **Coverage.** For each board site require either its own selection or a true flag on an incident line.
4. **Size.** Use one-way unary counters. If the first i − 1 sites contain at least j dots, force the corresponding flag for i. If site i is selected and the previous prefix reaches j − 1, force the flag for j. At j = 1, selection alone suffices. Forbid the final flag for K + 1.

**Equivalence.** Any satisfying assignment gives a legal set, covers every omitted site and cannot contain more than K dots. Conversely, given a complete legal set within the budget, mark exactly its two-dot lines and the true prefix thresholds. All clauses then hold. The forward implications suffice because setting superfluous counter flags can only make the size restriction harder to satisfy.

## Optional full square symmetry

With `--full-symmetry`, add two implications between each pair of site variables related by reflection in the vertical axis, and do the same for reflection in the main diagonal. These two reflections generate the eight symmetries, since their composition is a quarter turn. Equating the variables forces exactly the desired closure. The coverage clauses are unchanged. A site still has to be blocked even if adding a single dot there would break symmetry.

## Generate an instance

Run these commands in the repository root with Python 3. At budget eleven the unrestricted instance contains 3,347 variables and 23,870 clauses for side 13, or 4,064 variables and 31,925 clauses for side 14.

```sh
mkdir -p build
python3 tools/export_cnf.py 13 11 > build/eleven.cnf
python3 tools/export_cnf.py 14 11 > build/fourteen.cnf
python3 tools/export_cnf.py 13 15 --full-symmetry > build/symmetric.cnf
```

A DIMACS solver can read that file. If MiniSat produces a positive model in `build/answer.txt`, decode and independently check the coordinates as follows.

```sh
python3 tools/export_cnf.py 13 11 --decode build/answer.txt > build/candidate.txt
python3 tools/check_grid.py build/candidate.txt
```

Include `--full-symmetry` when decoding a symmetric instance. For a negative result, retain the exact input, a proof trace from a proof-producing solver, the solver and checker versions, and the successful verification output. A bare UNSAT message leaves a substantial trust requirement. The connection between the clauses and the intended geometry must also be reviewed.

## Validation

Run `python3 tests/sat.py` with MiniSat on the executable path, or set the `MINISAT` environment variable to its executable. Free tests make no assumptions about selected dots. Fixed tests force the coordinates of one supplied example. **Rejecting the fixed incomplete 11-dot trial says nothing about other 11-dot sets.** These tests check the translation. The lower bound in the research note comes from the two enumeration programs.

The default tests use free boards on sides 2–6, trying both the known minimum and one fewer dot. For sides 7–14 they also check supplied examples. Additional tests allow all fully symmetric placements at the claimed minimum and at one fewer dot for sides 13 and 14. The independent [formal proof](../formal/README.md) checks those two minima directly. The optional command `python3 tests/sat.py --extended` also tries 7 and 8 dots on side 7 without specifying any positions. This extra test allows up to ten minutes per instance. A timeout gives no mathematical conclusion.

A related use of line variables and sequential counters appears in [Aakar Desai’s project note](https://www.aakardesai.com/notes/gardners-pawns). The generator here leaves all symmetries available.

*AI-generated draft by OpenAI Codex. Independent review is welcome.*
