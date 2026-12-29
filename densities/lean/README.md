# Lean files: sets of maximum degree two in grids and in leaper graphs

Sets of maximum degree two in grids and in leaper graphs: the set of density 14/27 in the grid Z^3, a set of density above one half for every skew free (p,q)-leaper with p >= 4, the pseudosnakes of the 4-cube with nine vertices, and the bound (M+6)(N+6)/2 for the knight on the M x N board.

## Files

- `Grid3.lean`: the 14 residues modulo 27 and the set of density 14/27.
- `Leaper.lean`: the exchange of the two colours on a set C; the sets for the leapers with p >= 4, with the (4,5)-leaper as an example.
- `Knight.lean`: the nine-sets of the 4-cube, the table of the rule for the knight, and the bound on every board. Written by `gen/knight.py` from the template `gen/Knight.in` and from the table in the source of the paper.
- `gen/knight.py`, `gen/Knight.in`: generator and template of `Knight.lean`.
- `gen/mutate.py`: the mutation tests.

Each Lean file imports Mathlib only and compiles on its own. The definitions `MaxDeg`, `grid`, `leaper`, `box` and `HasDensity` have the same text wherever they occur.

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

## Hypotheses that stand for unformalized steps

None. All hypotheses of the theorems belong to the statements.

## Not formalized

- The upper bound 14/27 in Theorem B, which rests on the certificate.
- Theorem A(b) and the set for the (1,8)-leaper in Example 3.4.
- That the limit defining the largest density exists and is the supremum over the periodic sets (Lemma 2.1); the existence of the mean m for periodic C (in `sides_lemma` the mean is a hypothesis of the second statement, as in the paper it is a value).
- The lower bound 1/2 for the knight, Theorem C with the bounds in dimension four, the transfer between Z^k and its quotients (Proposition 4.4), Proposition 4.5, and the five leapers of Section 6.

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy the three `.lean` files into a folder `R/densities` of a Lake project with these versions. From the root of that project run `lake env lean R/densities/Grid3.lean`, and the same for `Leaper.lean` and `Knight.lean`. Each must end with exit status 0 and print nothing but one line for each `#print axioms` at its end, with axioms among propext, Classical.choice, Quot.sound. Run times on a laptop at low priority: about 50 seconds for `Grid3.lean`, 45 seconds for `Leaper.lean` and 85 seconds for `Knight.lean`, which needs about 4 GB of memory. No file contains `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque`, and `axiom` occurs only in the commands `#print axioms`.

To write `Knight.lean` again from the table, run in this folder: `python gen/knight.py ../ct90-densities.tex gen/Knight.in Knight.lean`; the program checks every entry in integer arithmetic before it writes. The mutation tests: `python gen/mutate.py <folder>` writes five changed copies into the existing folder `<folder>`: one residue changed in `Grid3.lean`; the box condition weakened to 3 and one more cell per period in `Leaper.lean`; one entry of row 1 and the sending centre of row 2 changed in `Knight.lean`. None of them may compile.
