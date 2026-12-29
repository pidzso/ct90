# Lean files: sets of maximum degree two in grids and in leaper graphs

Sets of maximum degree two in grids and in leaper graphs: the set of density 14/27 in the grid Z^3, a set of density above one half for every skew free (p,q)-leaper with p >= 4, the pseudosnakes of the 4-cube with nine vertices, the bound (M+6)(N+6)/2 for the knight on the M x N board, the set of density 289/576 in the grid Z^4, and the arithmetic of the upper bounds in dimension four.

## Files

- `Grid3.lean`: the 14 residues modulo 27 and the set of density 14/27.
- `Leaper.lean`: the exchange of the two colours on a set C; the sets for the leapers with p >= 4, with the (4,5)-leaper as an example.
- `Knight.lean`: the nine-sets of the 4-cube, the table of the rule for the knight, and the bound on every board. Written by `gen/knight.py` from the template `gen/Knight.in` and from the table in the source of the paper.
- `Four.lean`: the arithmetic of Lemma 4.2 and of Table 3; the kernel of the map from Z^4 to the plane of a leaper; the set of density 289/576 in Z^4; the set of Proposition 6.5.
- `gen/knight.py`, `gen/Knight.in`: generator and template of `Knight.lean`.
- `gen/mutate.py`: the mutation tests.

Each Lean file imports Mathlib only and compiles on its own. `MaxDeg`, `grid`, `leaper`, `box`, `HasDensity`, `exchange` and `paritySign` have the same definition wherever they occur. `Four.lean` repeats the lemmas on periodic sets of `Grid3.lean` and the exchange lemma of `Leaper.lean` word for word.

The column Paper names the statement of the paper.

## The central definitions

- `MaxDeg G S n`, "every vertex of S has at most n neighbours in S": for every x in S the set of the neighbours of x that lie in S has at most n elements. The count is `Set.encard`, which is infinite for an infinite set, so the statement has no exceptional case. A pseudosnake is a set S with `MaxDeg G S 2`.
- `grid k`, "the integer points, two points are neighbours if their distance is 1": the vertices are the functions from {0, ..., k-1} to the integers; y is a neighbour of x if in one coordinate i it is x i + 1 or x i - 1 and all other coordinates agree.
- `leaper p q`, "from (x,y) to the cells (x +- p, y +- q) and (x +- q, y +- p)": different cells whose coordinates differ by p and q in absolute value, in one of the two orders. "Different" matters only for p = q = 0. The knight is `leaper 1 2`.
- `cube4`: the vertices are the functions from {0,1,2,3} to {false, true}; two are neighbours if exactly one coordinate differs. `anti v` is the antipode, `cdist` the distance.
- `HasDensity S d`: the number of points of S in the box [0,T)^k, divided by T^k, tends to d for T to infinity. `HasDensity2` is the same for sets of cells and the boards [0,T) x [0,T). The paper defines the largest density by the limit of a_T / T^r, where a_T is the largest size of a set of maximum degree at most n in the box [0,T)^r. A set of density d and maximum degree at most n shows that this limit is at least d; the theorems `delta3_lower_boxes` and `leaper_ge4_boards` state this for the finite boxes.
- `exchange s C`: the vertices outside C with the sign 1 and the vertices of C with the sign -1. `paritySign x` is (-1)^(x_1 + ... + x_k), `cellSign` the same for cells.
- `W`: the 16 listed cells of the cube of the knight. `trace P b` is the set of the w in W for which b + w is in P, so its number of elements is the number of cells of P in the cube with the centre b (`trace_card`).
- `nineW h t`: W without -h, t, -t and the four neighbours of h. `nineSet h t` is the same in the 4-cube.
- `Row`, `table`, `placements`: a row of the printed table, with the centre a of the sending cube, h, t, and the four lists of cells; an entry (c, d) of the third list is the printed c <- d. `placements` are the twelve rows and their quarter turns.
- `Sends P a b`, "the cube with the centre a sends to the cube with the centre b": for one of the 48 placements the part of P in the cube of a is the nine-set of the placement, and b lies relative to a as in the placement.
- `boxes`: the cells (a,b) of the plane with |a - (4i+5j)| <= 1 and |b - (4i-j)| <= 1 for some integers i, j; these are the 3 x 3 squares around the points of the lattice of Proposition 3.3. `C576` is the set of the points x of Z^4 for which (x_1, x_3) or (x_2, x_4) is in `boxes`, and `S576` is `exchange paritySign C576`. In the Lean text the four coordinates are numbered 0, 1, 2, 3.
- `Cone`: the points of Z^4 for which (x_1, x_3) or (x_2, x_4) has no negative coordinate; `Sone` is `exchange paritySign Cone`. `ucube z` is the unit cube z + {0,1}^4.

## Grid3.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `residues27` | Theorem B, the residues | there are 14 residues and six different steps +-1, +-4, +-10 modulo 27, and for each of the 14 residues at most two of the steps lead to another one |
| `periodic_density` | tool for Theorem B | a set of Z^k that is given by residues modulo N has the density (number of residue vectors) / N^k |
| `period_count` | tool for Theorem B | every box with side N, at any position, holds this number of points |
| `delta3_lower` | Theorem B, lower bound | the set of the (x,y,z) for which x + 4y + 10z has one of the 14 residues has maximum degree at most 2 and density 14/27; every box with side 27 holds 14 * 27^2 of its 27^3 points |
| `delta3_lower_boxes` | Theorem B, lower bound | for every e > 0 and all large T the box [0,T)^3 has a subset of maximum degree at most 2 with at least (14/27 - e) T^3 points |

## Leaper.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `sides_lemma_graph` | Lemma 3.1 | the first statement of the exchange lemma for every graph with a sign that changes along every edge |
| `sides_lemma` | Lemma 3.1 | the exchange lemma in Z^k: if every point has at most n neighbours on the other side of C, the exchanged set has maximum degree at most n; if s 1_C has the mean m over the boxes [0,T)^k, its density is 1/2 - m |
| `leaper_ge4` | Theorem A(a) | for 4 <= p < q, p and q coprime, p + q odd: the set `leaperSet p q` is a pseudosnake with period 2pq in both directions, every square with side 2pq holds 2p^2q^2 + 1 of its 4p^2q^2 cells, and the density is 1/2 + 1/(4p^2q^2) |
| `leaper_ge4_boards` | Theorem A(a) | for every e > 0 and all large T the board [0,T) x [0,T) has a pseudosnake with at least (1/2 + 1/(4p^2q^2) - e) T^2 cells |
| `leaper45` | Example 3.4, (4,5) | the case p = 4, q = 5: period 40, 801 of the 1600 cells |

The set `leaperSet p q` is written down in the plane, without the map from Z^4. It is the class of the cells with an even coordinate sum with the colours exchanged on the cells a(p,q) + m(q,p) + b(-p,q) + n(-q,p) with a, b in {-1,0,1} or with m, n in {-1,0,1}. This is the image of the set C of the paper: the boxes are {-1,0,1}^2 around the lattice points, and a translation by a lattice point does not change the image.

## Knight.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `nine_sets` | Lemma 2.2 | a pseudosnake of the 4-cube has at most nine vertices; it has nine exactly if it is the complement of {-h, t, -t} and the four neighbours of h, for a vertex h and a vertex t at distance two from h |
| `nine_structure` | Lemma 2.2 | in such a set h has no neighbour, and the other eight vertices are those of an induced cycle of length eight with edges in all four directions |
| `nine_sets_count` | Lemma 2.2, the number of the sets | there are exactly 48 pseudosnakes with nine vertices |
| `knight_rows` | Table 2 | the table has 12 rows and 48 placements; every entry of every placement is right (`Row.Right`): h and t are as they should be, the cells in P and the cells empty by (i) are the listed ones, every entry c <- d has the stated property, and the four lists are a partition of W; every pseudosnake of nine cells in W belongs to exactly one placement |
| `forced` | Table 2, reasons (i) and (ii) | if a placement applies, its cells in P are in P and its cells empty by (i) and (ii) are not |
| `knight_receives` | Lemma 5.1 | a cube that receives from j >= 1 cubes holds at most 8 - j cells of P, and j <= 2; so a receiving cube holds at most 7 cells, and one that receives 2 at most 6 |
| `knight_bound` | Theorem D | a pseudosnake of the knight on the M x N board has at most (M+6)(N+6)/2 cells |

The structure of the proof is that of the paper; the finite steps are evaluated by the kernel instead of the case distinctions of the text. `search_eq` is a search through the subsets of the 16 points, from the highest label to the lowest; it leaves out a branch if fewer than eight points are possible or if a point has three neighbours, and `search_sound` proves that nothing is lost. For every pseudosnake with eight or nine points it checks that it has eight points or is one of the 48 nine-sets, and that no placement allows it in the receiving cube. `masks_pairs` goes through the pairs and triples of placements. The labels of the vertices of the 4-cube and of the cells of W are chosen so that two points are neighbours exactly if their labels differ in one bit.

## Four.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `lambda_bound` | Lemma 4.2, first statement | for real numbers with 16 d - 8 = v - e and d >= (33/4) v - e: if L >= 1 and v <= L e, then d <= (66 L - 8)/(131 L - 15) |
| `lambda_bound_all` | Lemma 4.2, second statement | with the same two relations and e >= 0: d <= 66/131 |
| `lambda_value` | Proposition 6.2, last sentences of the proof | for 1 <= L < L': (66 L - 8)/(131 L - 15) is smaller than 66/131 and smaller than the value at L' |
| `table3_values` | Table 3 | the integer parts of 441/8, 853/8, 1577/8, 2257/8, 6761/8 are 55, 106, 197, 282, 845; the value (66 L - 8)/(131 L - 15) for these L is 1811/3595, 6988/13871, 6497/12896, 18604/36927, 27881/55340; each is smaller than 66/131 |
| `table3_bounds` | Proposition 6.2, the arithmetic | from the two relations and v <= L e for these five L: d is at most the value of the table |
| `leaper_kernel` | Section 2.2, equation (1) | for coprime non-zero p, q with p + q odd: x_1 (p,q) + x_2 (q,p) + x_3 (-p,q) + x_4 (-q,p) = 0 exactly if x = i (q,-p,-q,p) + j (p,-q,p,-q) for integers i, j |
| `leaper_onto` | Section 2.2 | for coprime p, q with p + q odd every cell is x_1 (p,q) + x_2 (q,p) + x_3 (-p,q) + x_4 (-q,p) for some integers x_1, ..., x_4 |
| `mem_boxes` | Proposition 3.3, the lattice | (a,b) is in `boxes` exactly if a + 5b has one of the residues 0, 1, 4, 5, 6, 18, 19, 20, 23 modulo 24 |
| `steps8_check` | Lemma 3.2 for this lattice, and the condition of Lemma 3.1 | for all pairs of residues: of the eight steps to the neighbours in Z^4 at most two lead to the other side of `C576` |
| `delta4_lower` | Proposition 3.3; Theorem C(a), lower bound | the set `S576` has maximum degree at most 2 and density 289/576 = 1/2 + 1/24^2; every box with side 24 holds 289 * 576 of its 24^4 points |
| `delta4_lower_boxes` | Proposition 3.3; Theorem C(a), lower bound | for every e > 0 and all large T the box [0,T)^4 has a subset of maximum degree at most 2 with at least (289/576 - e) T^4 points |
| `ucube_check` | Proposition 6.5, the count | the sums over the unit cube at the origin for the 81 vectors with entries -2, -1, 0, evaluated by the kernel |
| `single_cube` | Proposition 6.5 | the set `Sone` has maximum degree at most 2; it has 9 points in the unit cube (-1,-1,-1,-1) + {0,1}^4 and 8 points in every other unit cube |

In `lambda_bound`, `lambda_bound_all` and `table3_bounds` the letters d, v, e stand for the density of a periodic pseudosnake of Z^4, the density of the unit cubes with nine points and the mean deficit. The set `S576` is the set S(C) of the proof of Proposition 3.3: `mem_boxes` turns the boxes into residues, the kernel checks the condition of the exchange lemma on the 576 pairs of residues (`steps8_check`), and the number of points in a period follows from the sums of the signs over a period of the plane, which are 0 for all cells and -24 for the cells outside the boxes (`F_sums`). The proof of `single_cube` replaces each coordinate of z by -2, -1 or 0, which does not change which points of the unit cube lie in C.

## Hypotheses that stand for unformalized steps

In `Grid3.lean`, `Leaper.lean` and `Knight.lean`: none; all hypotheses of the theorems belong to the statements.

In `Four.lean`, three theorems have hypotheses that are results of the paper and are not proved in Lean:

- `h1`, the equation 16 d - 8 = v - e, which is equation (2) of Section 4.1, in `lambda_bound`, `lambda_bound_all`, `table3_bounds`;
- `h2`, the inequality d >= (33/4) v - e, which is Lemma 4.1(d), in the same three theorems;
- the inequality v <= L e in `lambda_bound` and `table3_bounds`; in Proposition 6.2 it comes from Proposition 6.1, which is computed, and from Lemma 6.3.

So these theorems are the arithmetic of Lemma 4.2 and of Proposition 6.2 and no more. `lambda_bound_all` also assumes e >= 0, which holds because e is a mean of non-negative numbers; without it the conclusion is false (v = 0, e = -8/15, d = 8/15).

## Not formalized

- The upper bound 14/27 in Theorem B, which rests on the certificate; the statement of Theorem B on products of three cycles; that the set of Theorem B consists of cycles of length 12 and single points.
- Theorem A(b) and the set for the (1,8)-leaper in Example 3.4.
- That the limit defining the largest density exists and is the supremum over the periodic sets (Lemma 2.1); the existence of the mean m for periodic C (in `sides_lemma` the mean is a hypothesis of the second statement, as in the paper it is a value). So the theorems on the sets of density 14/27, 289/576 and 1/2 + 1/(4p^2q^2) are stated for the sets and for large finite boxes, not for the limits.
- Lemma 3.2 in its general form; the files check the condition on the boxes for the sets they use.
- The upper bound 66/131 in Theorem C(a): equation (2) and Lemma 4.1 are not formalized, only the arithmetic of Lemma 4.2 that follows from them.
- Theorem C(b), Lemma 4.3, the transfer between Z^k and its quotients (Proposition 4.4), Proposition 4.5 and Remark 4.6.
- The lower bound 1/2 for the knight.
- Section 6 except Proposition 6.5 and the arithmetic of Table 3: Proposition 6.1 (computed), Lemma 6.3, Proposition 6.4, and the numbers |Omega| of Table 3.

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy the four `.lean` files into a folder `R/densities` of a Lake project with these versions. From the root of that project run `lake env lean R/densities/Grid3.lean`, and the same for `Leaper.lean`, `Knight.lean` and `Four.lean`. Each must end with exit status 0 and print nothing but one line for each `#print axioms` at its end, with axioms among propext, Classical.choice, Quot.sound. Run times on a laptop at low priority: about 50 seconds for `Grid3.lean`, 45 seconds for `Leaper.lean` and 85 seconds for `Knight.lean`, which needs about 4 GB of memory; `Four.lean` takes about as long as `Leaper.lean`. No file contains `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque`, and `axiom` occurs only in the commands `#print axioms`.

To write `Knight.lean` again from the table, run in this folder: `python gen/knight.py ../ct90-densities.tex gen/Knight.in Knight.lean`; the program checks every entry in integer arithmetic before it writes. The mutation tests: `python gen/mutate.py <folder>` writes eight changed copies into the existing folder `<folder>`: one residue changed in `Grid3.lean`; the box condition weakened to 3 and one more cell per period in `Leaper.lean`; one entry of row 1, the sending centre of row 2 and the bound (M+5)(N+6) in place of (M+6)(N+6) in `Knight.lean`; one residue of the boxes changed and the coefficient 33/4 weakened to 32/4 in `Four.lean`. None of them may compile.
