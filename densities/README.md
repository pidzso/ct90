# Supplementary programs for "The density of sets of maximum degree two in grids and in leaper graphs"

A pseudosnake of a graph is a set of vertices in which every vertex has at most two neighbours in the set. Theorem A gives sets of density above 1/2 for all skew free (p,q)-leapers with p >= 4 or q >= 8, among them 801 of 1600 cells for the (4,5)-leaper and 1171 of 2340 cells for the (1,8)-leaper (Example 3.4). Theorem B says that the largest density in Z^3 is 14/27; the lower bound is a set of 14 residues modulo 27, and the upper bound rests on a certificate of rational numbers (Proposition 7.2) that two programs verify here. A smaller certificate gives the weaker bound 35/67 (Remark 7.3). Theorem C bounds the largest density in Z^4 between 289/576 and 66/131 and relates it to that of the leapers; Theorem D bounds a pseudosnake of the knight on the M x N board by (M+6)(N+6)/2 cells. These two are proved by hand, and programs confirm the finite facts used (Lemma 2.2, Table 2, Lemma 5.1). For five further leapers Proposition 6.1, the statement that 60 finite systems have no solution, is decided by two solvers, and Proposition 6.2 derives the upper bounds in Table 3.

Requirements: Python 3 (the runs below used 3.14.11) with NumPy 2.5.5 for `leaper_sets.py`, OR-Tools 9.15 for `sixty_systems_cpsat.py` and PySAT (python-sat 1.9.dev25, solver name `cadical153`, which is CaDiCaL 1.5.3) for `sixty_systems_sat.py`; the other Python programs use the standard library only. Go 1.27 (1.27.5 was used), standard library only. Run every command from this folder; `go run -C folder .` compiles and runs the program in that folder, and the paths after the dot are relative to it. The programs compute in one thread; the runs below had the environment variables `GOMAXPROCS=1` and `GOGC=50`, and the times are those of a laptop. A command passes if its output has the expected text. The last line is `PASS` (exit status 0) or `FAIL` (exit status 1; `go run` adds the line `exit status 1`). The commands marked "control" must end with `FAIL`.

## Theorem A: leapers with density above 1/2

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A, Example 3.4, Proposition 6.4(a) for (4,5), (4,7), (5,6), (5,8), (6,7) by part (a) and (1,8), (2,9), (3,8), (5,8), (1,10), (7,8) by part (b) | the set is built as in the proof; that it has the stated period, and density, maximum degree and the number of cells in every cube, over a full period; the sets of (4,5) and (1,8) are compared with the stored ones on all cells of a period | `python leaper_sets.py` | `cells 801, density 801/1600`; `density 1171/2340`; for every leaper `maximum degree 2` and cubes with 8 or 9 cells only; twice `equal to the stored set: True`; `PASS` | 6 s |
| control: the construction outside its range | part (a) for (3,4) and (2,7), where p < 4, and part (b) with the boxes moved to the edge of the strip | `python leaper_sets.py control` | three times `maximum degree 4` and `WRONG`; `FAIL` | 1 s |
| Example 3.4, Figure 3, and the lower bound in Theorem B | the three sets in the folder `sets`, read from the files only; Figure 3 is read from the source of the paper | `python stored_sets.py` | `801 of 1600 cells`; `Figure 3 shows 801 cells, equal to the stored set: True`; `1171 of 2340 cells`; `density 14/27, maximum degree 2`; `residues without a neighbour: 22 25`; `cycle through 0: 0 1 11 7 6 16 20 19 9 13 14 4 ; sum of its 12 steps: 0 0 0`; `PASS` | 1 s |
| control: one cell or residue added to every set | the same | `python stored_sets.py control` | maximum degrees 8, 6, 5, each `WRONG`; `FAIL` | 1 s |

## Theorem B: the density 14/27 in dimension three

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 7.2 | Phi(S) <= 14/27 for every pseudosnake S of the 4x4x4 window; a search for a set above the bound | `go run -C verify_search . ../certificates/bound_14_27.txt` | `D = 4638564679680 bound 14 / 27 values of g: 4429 values of f: 11500`; `pseudosnakes of a subcube: 12008891`; `sets S reached with Phi(S) > bound: 0`; `PASS` | 74 s |
| control: one value of g changed by 1000/D | the same | `go run -C verify_search . ../certificates/bound_14_27.txt 85 362 1000` | `sets S reached with Phi(S) > bound: 12`; `FAIL` | 66 s |
| Proposition 7.2 | the same inequality; lists of boxes, slabs and windows with a large mean | `go run -C verify_means . 4 ../certificates/bound_14_27.txt` | `of a 3x3x3 box: 12008891 of a 3x3x4 box: 2173093805`; `that can occur in such a slab: 7737990`; `mean of at least the bound: 222163`; `tried in the fourth layer: 2348293888`; `mean of at least the bound: 4476`; `sets with Phi(S) > bound: 0`; `PASS` | 178 s |
| control: the same changed value | the same | `go run -C verify_means . 4 ../certificates/bound_14_27.txt 85 362 1000` | `sets with Phi(S) > bound: 60`; `FAIL` | 173 s |
| Remark 7.3 | the inequality with 35/67 for all pseudosnakes of the 3x3x3 window | `go run -C verify_means . 3 ../certificates/bound_35_67.txt` | `of a 3x3x3 box: 12008891`; `sets above the bound: 0 sets with equality: 161`; `PASS` | 37 s |
| control: one value of g changed | the same | `go run -C verify_means . 3 ../certificates/bound_35_67.txt 84 427 1000` | `sets above the bound: 6`; `FAIL` | 12 s |

The lower bound in Theorem B is checked by `stored_sets.py`, see above.

The two programs for Proposition 7.2 share no code. Both use the identity of Section 8 that Phi(S) is the mean of twelve values chi, one for each 3x3x4 box. `verify_search` fixes the box with the largest value and adds the other subcubes one by one; it cuts a branch if a value exceeds the assumed largest one or if the mean can no longer reach the bound. `verify_means` has no search tree: if the mean of the four parallel boxes is at least the bound, so is that of one of the two 3x4x4 slabs that they fill; it lists all such slabs and the boxes that can occur in them, tries every set of cells in the fourth layer, and computes Phi from its definition for the sets that remain. It also tests on 3000 random sets that Phi is invariant under the 48 symmetries of the window and is the mean of the twelve values. `verify_means` needs up to about 1430 MB of memory, `verify_search` about 620 MB.

Format of the certificates. The first line is `D p q`: all values have the denominator D, and the bound to verify is p/q. Every other line gives one value.

- `g a b n` means g(X,Y) = n/D, where X and Y are the subsets of the square {0,1,2}^2 with the numbers a and b. The number of a set is the sum of 2^(i+3j) over its points (i,j), so bit i+3j (bit 0 is the lowest) belongs to the point (i,j). X is the part S_0 in the layer at the face, and Y is the part S_1 in the middle layer.
- `f a b n` means f(X,Y) = n/D, where X and Y are the subsets of the rectangle {0,1,2} x {0,1,2,3} with the numbers a and b, and bit i+3j belongs to the point (i,j), 0 <= i <= 2, 0 <= j <= 3. X lies in the layer that is nearer to the face.

One pair is listed for each orbit. The values on the other pairs of the orbit follow from g(hX,hY) = g(X,Y) for the eight symmetries h of the square, g(Y,X) = -g(X,Y), and f(hX,hY) = f(X,Y) for the four symmetries h of the rectangle. On every orbit that is not listed the value is 0. The programs verify the functions as they read them: they stop with an error at a line that is not of this form, at a pair that receives two different values (an orbit listed twice, or an orbit of g that the exchange of the two sets maps to itself with a value other than 0), and at a set number out of range. The output must show 4429 values of g and 11500 of f for `bound_14_27.txt`.

## Theorem C and the five leapers of Section 6

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Lemma 2.2, used in Theorem C(a) and Theorem D | all 65536 subsets of the 4-cube | `python four_cube.py` | `largest size 9; with 9 vertices: 48`; `equal to the sets with 9 vertices: True`; `PASS` | 1 s |
| control: maximum degree 3 in place of 2 | the same | `python four_cube.py control` | `largest size 12`; `FAIL` | 1 s |
| Proposition 6.1 | the 60 systems, CP-SAT | `python sixty_systems_cpsat.py` | for each leaper `48 nine-sets in 12 orbits` and `systems with a solution: 0`; `systems: 60, with a solution: 0`; `PASS` | 84 s |
| control: smaller numbers rho (41, 90, 180, 260, 400) | the same; for each leaper some systems have a solution, which is checked | `python sixty_systems_cpsat.py control` | `systems with a solution:` 1, 2, 9, 7, 9; `systems: 60, with a solution: 28`; `FAIL` | 45 s |
| Proposition 6.1 | the 60 systems, clauses and CaDiCaL | `python sixty_systems_sat.py` | as for the first program; `PASS` | 355 s |
| control: the same smaller numbers rho | the same | `python sixty_systems_sat.py control` | the same numbers of systems with a solution; `FAIL` | 119 s |
| Proposition 6.2, Table 3, the decimals in Section 1 | the size of Omega, lambda, the bounds and their decimals, against the table in the source of the paper; the decimals of Section 1 and Remark 7.3 are only printed | `python upper_bounds.py` | five lines with `ok`, such as `lambda 55, bound 1811/3595 = 0.5037552...` for the (2,3)-leaper; `PASS` | 1 s |
| control: rho + 20 in place of rho | the same | `python upper_bounds.py control` | five lines with `WRONG`; `FAIL` | 1 s |

The two programs for the 60 systems are written separately; only the lines that list the centres d and print the result are the same. The first passes linear inequalities to a constraint programming solver; the second writes clauses, with a unary counter for each cube, for a satisfiability solver. Both check every solution that a solver returns. The answer "no solution" is that of the solver; no proof log is written.

## Theorem D: the knight

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Table 2, the table of the twelve types, Lemma 5.1 | every entry of the tables, read from the source of the paper; the count of cells for every row; the case distinction for every pattern of the inner cells; the pairs of 9-cubes that can send to one cube | `python knight_table.py` | `rows read: 12 with 93 reasons (ii)`; the twelve lines `row 1` to `row 12` end with `ok`; `the 12 rows and their quarter turns are the 48 nine-sets, each once: ok`; `only two of row 5 with opposite centres, and then at most 6 cells: ok`; `PASS` | 1 s |
| control: one reason in row 2 changed | the same | `python knight_table.py control` | the line of row 2 ends with `WRONG`; `FAIL` | 1 s |

## Folders and files

- `ct90-densities.tex`, `ct90-densities.pdf`: the paper. `stored_sets.py`, `upper_bounds.py` and `knight_table.py` read tables and a figure from the source.
- `certificates/bound_14_27.txt`: the functions g and f of Proposition 7.2. `certificates/bound_35_67.txt`: the function g of Remark 7.3.
- `sets/leaper_4_5.txt`, `sets/leaper_1_8.txt`: the sets of Example 3.4. The first line is `p q`, the second `N M s`; then M lines of N characters follow. Character x of line y, both counted from 0, is 1 if the cell (x,y) is in the set, and the set is invariant under the translations (N,0) and (s,M).
- `sets/residues27.txt`: the modulus 27, the coefficients 1, 4, 10, and the 14 residues of Theorem B.
- `verify_search`, `verify_means`: the Go programs. The Python programs are in this folder.

## Lean formalization

The folder `lean` holds four Lean 4 files (Lean 4.36.0 with Mathlib) that prove part of the results: `Grid3.lean` the lower bound in Theorem B; `Leaper.lean` Lemma 3.1, Theorem A(a) and the set for the (4,5)-leaper; `Knight.lean` Lemma 2.2, Table 2, Lemma 5.1 and Theorem D; `Four.lean` the kernel of the map of Section 2.2, Proposition 3.3 (the lower bound in Theorem C(a)), Proposition 6.5, and the arithmetic of Lemma 4.2 and of Table 3 from equation (2) and Lemma 4.1(d), which it takes as hypotheses. The upper bound in Theorem B, Theorem A(b), Lemma 4.1 and with it the upper bound in Theorem C(a), Theorem C(b) and the other results of Section 6 are not formalized. `lean/README.md` lists the theorems with the statements of the paper, the definitions, and how to compile the files.

## Exact arithmetic

The certificates are verified in 64-bit integers after multiplication by the common denominator, and densities and bounds are compared as integers or fractions. NumPy is used with integer and Boolean arrays only. Floating-point numbers occur in the measurement of run times and in a square root that gives the size of a list of candidates, each of which is then tested in integers; they decide no result.
