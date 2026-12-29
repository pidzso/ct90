# Supplementary programs for "Low-degree sets slightly larger than half of the hypercube"

This folder holds the programs of the paper `ct90-hypercube.tex`, `ct90-hypercube.pdf`. A set of (1/2 + eps) 2^N vertices of the N-dimensional hypercube has excess eps, and exc(N,n) is the largest excess of a set whose induced subgraph has maximum degree at most n. The paper proves that ln(1/exc(N,n)) has order (N/n) ln(N/n) for sqrt(N) <= n <= N/2 (Theorem A). The upper bound on the excess, Theorem A(a), comes from Lemma 3.1 on the eigenvectors of Huang's signed matrix that are supported on the set, and from Theorem 3.2; the weaker bound of Proposition 2.3 comes from traces of powers of that matrix. The lower bound, Theorem A(b), is the construction of Proposition 4.1. Corollary 1.1 gives the rate of the limit function D, Theorem B the consequence for the Fourier coefficients of Boolean functions of low sensitivity, and Proposition 6.1 the same order for sets of low degree in the infinite grid. All theorems are proved by hand, and no proof depends on a computation. The programs test exact statements on small cubes: Proposition 2.3, the bounds (8) and (9) in the proof of Lemma 3.1, Proposition 4.1, and also Lemma 2.2 and Figure 1.

**Requirements.** Python 3 with numpy; the commands were run with Python 3.14.11 and numpy 2.5.5. `check_figure_pairings.py` needs the standard library only. Run every command from this folder; the output goes to the screen. Every program does its work in one thread and needs less than 100 MB of memory. Run times are from a Windows laptop at low priority. A run passes when its output has the expected text and ends with the line `all checks passed`; a check that does not hold stops the program with an `AssertionError` whose message begins with `FAILED`. Rows marked "must fail" are controls: a hypothesis is dropped or the input is changed, and the program must report that the statement `FAILS`. The controls are part of the same runs, so every command ends with exit code 0. The random sets come from fixed seeds; the numbers of tests and of failures in the control rows may change with another version of Python or numpy, the other text does not.

**Two programs for one statement.** `check_trace_construction.py` and `check_trace_construction_walks.py` share no code. Both test (1), (2) and (3) of Proposition 2.3 and build the sets of Proposition 4.1, with the same choice h_i = i - 1 and Gamma = {0, ..., b-1} of the free parameters of the proof. The first cuts the matrix down to the rows and columns of the set, takes cubes up to N = 9, and decides for each point of the cube separately, from its blocks, to which class it belongs. The second keeps the full matrix with zeros outside the set, takes other random sets, and builds the classes as products of arrays over the blocks. The bounds (8) and (9) are tested by the second program only.

## Theorem A(a): the trace bound and the localisation lemma

Theorem A(a) and Theorem 3.2 have no command. Theorem A(a) says something only for J >= 2, and with n >= sqrt(N) this needs N >= 1024. The hypotheses (4) of Theorem 3.2 cannot hold for N <= 16 and n >= sqrt(N), because then 2 sqrt(Jn/N) >= 2 N^(-1/4) >= 1. The tests of (8) and (9) use a rational number lambda that need not be sqrt(N).

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 2.3, (1), (2), (3) | identity and both bounds for j = 1 to 5 on random sets and on sets of Proposition 4.1, N = 2 to 9 | `python check_trace_construction.py` | `1075 tests (set, j): identity (1) and bounds (2), (3) hold` | 23 s |
| Proposition 2.3, (1) | **Control, must fail.** the same without the signs of the matrix | `python check_trace_construction.py` | `control, identity (1) without the signs: FAILS in 638 of the 1075 tests, as it must` | same run |
| Proposition 2.3, (1), (2), (3) | second program, j = 1 to 4, random sets, N = 2 to 6 | `python check_trace_construction_walks.py` | `1188 tests (set, j): identity (1) and bounds (2), (3) hold` | 6 s |
| Proposition 2.3, last claim | n > N/(2 ln(2/eps)) for the sets of the previous row with eps > 0, as an inequality between fractions with a number above e; for N <= 7 the claim also follows from Huang's theorem, and the largest value of N/(2 n ln(2/eps)) in the run is 0.36, so this test is far from sharp | `python check_trace_construction_walks.py` | `the last claim of Proposition 2.3 holds for the 160 sets with eps > 0` | same run |
| Proposition 2.3, (1) | **Control, must fail.** second program without the signs of the matrix | `python check_trace_construction_walks.py` | `control, identity (1) without the signs: FAILS in 564 of the 1188 tests, as it must` | same run |
| Proposition 2.3, (3) | **Control, must fail.** second program with the constant 1 in place of ((2j-1)!!+1)/2 | `python check_trace_construction_walks.py` | `control, bound (3) with the constant 1: FAILS in 42 of the 1188 tests, as it must` | same run |
| Lemma 3.1, (8) | the bound on the sum of the abs(z(y)), on random sets of low degree around a random point, N <= 8 and J = 2 to 5, with rational lambda; also for the total weight of the walks, which is at least that sum; in 42 of the tests no walk in S joins x to the level J and both sums are 0 | `python check_trace_construction_walks.py` | `bound (8) holds in 243 tests; largest value of (left side/right side)^2: 0.40` | same run |
| Lemma 3.1, (9) | the bound on the largest abs(z(y)), on those of the same cases in which both hypotheses (4) hold; in 62 of them, among these all 18 with J = 5, every z(y) is 0 | `python check_trace_construction_walks.py` | `bound (9) holds in 162 tests; largest value of left side/right side: 0.19` | same run |
| Lemma 3.1, (8) | **Control, must fail.** n - 1 in place of n | `python check_trace_construction_walks.py` | `control, bound (8) with n - 1 in place of n: FAILS in 47 of the 243 tests, as it must` | same run |
| Lemma 3.1, (9) | **Control, must fail.** the matrix without its signs, S the whole cube Q^J, for J = 3, 4, 5 | `python check_trace_construction_walks.py` | `FAILS as it must, 6.00 > 5.33`; `FAILS as it must, 24.00 > 16.69`; `FAILS as it must, 120.00 > 59.51` | same run |
| Lemma 2.2 | the number of pairings with an even number of crossings for j = 1 to 6, and the exchange of the proof on every pairing | `python check_figure_pairings.py` | `j=6: 10395 pairings, 5198 with an even number of crossings` | 1 s |
| Lemma 2.2 | **Control, must fail.** pairs that cross or are nested counted in place of pairs that cross | `python check_figure_pairings.py` | `control, pairs that cross or are nested: the count FAILS for 5 of the 6 values of j, as it must` | same run |

## Theorem A(b): the construction

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 4.1 | all 86 pairs (N,n) with n^2 >= N > n and N <= 16: the density (10) of every piece, the size and the maximum degree of both classes, counted on the set itself, and both lower bounds for the excess | `python check_trace_construction_walks.py` | `86 pairs (N, n), all with n^2 >= N > n and N <= 16: sizes and maximum degrees of both classes as stated` | 6 s |
| Proposition 4.1, powers of two | the excess (2m)^(-m) for N = mn and m <= n; the example N = 16, n = 4 of the introduction has 2^15 + 16 vertices | `python check_trace_construction_walks.py` | `N=16 n=4 m=4: excess (2m)^-m = 1/4096, larger class 2^15 + 16 vertices` | same run |
| Proposition 2.3 on these sets | (2) for j = 1 to 8 and the last claim | `python check_trace_construction_walks.py` | `bound (2) for j <= 8 and the last claim of Proposition 2.3 hold for these 86 sets` | same run |
| Proposition 4.1 | **Control, must fail.** the classes for N = 9, n = 5 tested against degree 4 | `python check_trace_construction_walks.py` | `control, the classes for N=9 n=5 tested against degree 4: FAILS as it must, maximum degrees [5, 5]` | same run |
| Proposition 4.1 | first program, 56 pairs: all with N <= 13, and N = 16 with n = 4, 5, 8 | `python check_trace_construction.py` | `56 pairs (N, n): sizes and maximum degrees of both classes as stated`; `N=16 n=4 m=4 blocks [4, 4, 4, 4] excess 1/4096 vertices 32784 maximum degrees [4, 4]` | 23 s |
| Proposition 4.1 | **Control, must fail.** first program, the pieces without the condition that the number of ones is even | `python check_trace_construction.py` | `control, pieces without the parity condition, N=8 n=4: excess 0, stated 1/16: FAILS as it must` | same run |
| Figure 1 | vertices and thick edges are read from the drawing in `ct90-hypercube.tex` and compared with the set of Proposition 4.1 for N = 4, n = m = 2; the seven statements of the caption, as written in the program (the text of the caption is not read) | `python check_figure_pairings.py` | `9 black and 7 white vertices, 8 thick edges`; `all 7 statements about the figure hold` | 1 s |
| Figure 1 | **Control, must fail.** one black and one white vertex exchanged; one thick edge left out | `python check_figure_pairings.py` | `one black and one white vertex exchanged: FAILS as it must`; `one thick edge left out: FAILS as it must` | same run |

## Theorem B

Theorem B has no command. It follows by hand from Theorem A and Lemma 5.1, and so do Corollary 1.1 and Proposition 6.1.

## Folders and files

- `ct90-hypercube.tex`, `ct90-hypercube.pdf`: the paper. The first is also read by `check_figure_pairings.py`.
- `check_trace_construction.py`: Propositions 2.3 and 4.1.
- `check_trace_construction_walks.py`: Propositions 2.3 and 4.1 and the bounds (8) and (9) in the proof of Lemma 3.1.
- `check_figure_pairings.py`: Figure 1 and Lemma 2.2.

## Lean formalization

The folder `lean` holds five Lean 4 files (Lean 4.36.0 with Mathlib): `Definitions.lean` ties the definitions to the hypercube graph of Mathlib; `Trace.lean` proves the identities of Lemma 2.1 and Proposition 2.3; `Pairings.lean` Lemma 2.2; `Localisation.lean` the norm and the multiplicities of Lemma 2.1, Lemma 3.1, Theorem 3.2, Theorem A(a), the upper bound on the order of the excess, also for exc(N,n), and the upper bounds in Theorem B; `Construction.lean` Proposition 4.1, Theorem A(b), the lower bound on the order, also for exc(N,n), and the lower bound in Theorem B. Corollary 1.1, Proposition 6.1 and the statements on g(N,k) are not formalized. `lean/README.md` lists the theorems with the statements of the paper, the definitions, and how to compile the files.

## Exact arithmetic

Every test compares integers or fractions. Square roots and the number e are replaced by rational numbers on the side that makes the test stricter: in (9) a number below sqrt(J), in its control and in the hypotheses (4) a number above, and in the last claim of Proposition 2.3 a number above e. Bound (8) is compared in its squared form. Matrices are arrays of 64-bit integers; their entries stay below 10^10, so nothing overflows. Floating-point numbers appear only as the densities with which random sets are drawn, which decide no test. The numbers with two decimals in the output are fractions rounded for printing.
