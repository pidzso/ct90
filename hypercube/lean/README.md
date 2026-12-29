# Lean files: low-degree sets slightly larger than half of the hypercube

Sets of slightly more than half of the vertices of the hypercube whose induced subgraph has low maximum degree: the trace identity and the bounds from it, the localisation of eigenvectors of Huang's signed matrix and the upper bound on the excess, the construction, and the bounds for Fourier coefficients of Boolean functions of low sensitivity.

## Files

- `Definitions.lean`: the definitions by coordinates agree with the hypercube graph of Mathlib's `SimpleGraph`.
- `Trace.lean`: the signed matrix, the trace identity, the bound for every power, the exponential form.
- `Pairings.lean`: the number of pairings and of the pairings with an even number of crossings.
- `Localisation.lean`: the localisation lemma, the upper bounds on the excess, the bounds on Fourier coefficients.
- `Construction.lean`: the sets of low degree in the lower bound, and a Boolean function with a large coefficient.
- `gen/mutate.py`: the mutation tests.

No Lean file is the output of a script. Each imports Mathlib only and compiles on its own. A definition that occurs in more than one file has the same text in each, up to the declaration of N as a variable.

The column Paper names the statement of the paper.

## The central definitions

- `Cube N`: the points of {0,1}^N, as functions from `Fin N` to `Bool`; `true` is 1. The coordinates 1, ..., N of the paper are 0, ..., N-1.
- `flipAt x i`: the point that arises from x by changing coordinate i. The neighbours of x are the points `flipAt x i`, one for each i (`adj_iff` in `Definitions.lean`).
- `degIn S x`: the number of coordinates i with `flipAt x i` in S. This is the number of neighbours of x in S (`degIn_eq`).
- `MaxDeg S n`, "the subgraph induced by S has maximum degree at most n": `degIn S x <= n` for every x in S. `maxDeg_iff` proves that this is the statement on the degrees of the induced subgraph of the graph in which two points are adjacent if their Hamming distance is 1. The empty set satisfies it.
- Excess: no name of its own. It is written out as `|S| / 2^N - 1/2`, and the density p = 1/2 + excess as `|S| / 2^N`.
- `sgn i x`, `dirMat i`, `signed Y`: the sign (-1)^(number of ones before coordinate i), the matrix A_i, and A_Y = sum of A_i over i in Y. `signed univ` is A. `abs_signed`: its entries have the absolute values of the adjacency matrix.
- `restr S M`: the matrix that agrees with M if both indices are in S and is zero elsewhere, so `restr S (signed univ)` is A_S.
- `tau N n J theta`: the bound tau of the localisation lemma.
- `chi T x`: (-1)^(number of ones of x in T). `sens f x`: the number of coordinates whose change alters f(x). `fourier f T`: the average of f times `chi T`. A Boolean function is a real function f with "f x = 1 or f x = -1 for all x" as a hypothesis. In `Construction.lean` the character of all coordinates is also written `par`, for points over any finite index set.
- The number of pairings (2j-1)!! is `Nat.doubleFactorial (2*j-1)`.
- `maxSize N n`, `exc N n` (in `Localisation.lean` and `Construction.lean`): the largest number of vertices of a set S with `MaxDeg S n`, and exc(N,n) = `maxSize N n / 2^N - 1/2`. `excess_le_exc` and `exists_excess_eq_exc`: this is the largest excess of such a set.
- `IsPairing π`, `pairings j`, `cross π` (in `Pairings.lean`): a pairing of the points 0, ..., 2j-1 is the permutation π that exchanges the two points of every pair, so π(π(x)) = x and π(x) is not x; `cross π` is the number of pairs (a, c) with a < c < π(a) < π(c), which counts every crossing pair of pairs once. That such permutations correspond to the partitions into pairs is not a Lean statement.

## Definitions.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `degIn_eq` | definitions | `degIn S x` is the number of points of S adjacent to x in the hypercube graph |
| `maxDeg_iff` | definitions | `MaxDeg S n` holds if and only if every vertex of the induced subgraph has degree at most n |
| `abs_signed` | definitions | the entries of the signed matrix are 1 or -1 on the edges and 0 elsewhere |

## Trace.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `signed_sq` | Lemma 2.1 | A_i^2 = I, A_i A_j = -A_j A_i for different i and j, A_Y^2 = abs(Y) I |
| `trace_identity` | Proposition 2.3, (1) | (2 abs(S) - 2^N) N^j = tr A_S^(2j) - tr A_(S^c)^(2j) for every set S and j >= 1 |
| `trace_pow_le` | Proposition 2.3, (3) | for S of maximum degree at most n: tr A_S^(2j) <= abs(S) n^j ((2j-1)!! + 1)/2 |
| `trace_bound` | Proposition 2.3, (2) times p 2^N N^j | for every j >= 1: (2 abs(S) - 2^N) N^j <= abs(S) n^j ((2j-1)!! + 1)/2 |
| `trace_bound_density` | Proposition 2.3, (2) | the same as (2p - 1)/p <= ((2j-1)!! + 1)/2 (n/N)^j for non-empty S of density p and N >= 1 |
| `degree_gt` | Proposition 2.3, the last claim | if the excess eps is positive and n >= 1, then n > N/(2 ln(2/eps)) |

## Pairings.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `pairings_card` | before Lemma 2.2 | there are (2j-1)!! pairings of 2j points |
| `sum_sign_crossings` | proof of Lemma 2.2 | the sum of (-1)^cr over all pairings is 1 |
| `even_crossings_card` | Lemma 2.2 | twice the number of pairings with an even number of crossings is (2j-1)!! + 1 |
| `even_crossings_card'` | Lemma 2.2 | the same number is ((2j-1)!! + 1)/2, with the division of natural numbers |

## Localisation.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `localisation` | Lemma 3.1 | for N, n, J >= 1 and 0 < theta < 1 with 2 sqrt(Jn/N) <= theta and theta + sqrt(J/N) < 1: an eigenvector v of A for sqrt N that vanishes outside S satisfies v(x)^2 <= tau times the square of its norm at every x in S |
| `finrank_eigen` | Lemma 2.1, the multiplicity | the eigenspace of A for sqrt N has dimension 2^(N-1), for N >= 1 |
| `finrank_eigen_neg` | Lemma 2.1, the multiplicity | the eigenspace of A for -sqrt N has dimension 2^(N-1), for N >= 1 |
| `nrm_signed` | Lemma 2.1, the norm | the Euclidean norm of A_Y g is sqrt(abs(Y)) times that of g, for every vector g |
| `excess_upper` | Theorem 3.2 | under the same conditions eps <= (1/2 + eps) tau |
| `excess_upper_explicit` | Theorem A(a) | if J = floor(N/(16n)) >= 1, then eps <= 4 (1/2 + eps) (48 J)^(-J/2) |
| `order_upper` | Theorem A, upper bound; Lemma 5.1 | for r = N/n >= 2: 2 eps <= r^(-r/128) for every set of maximum degree at most n |
| `excess_le_exc`, `exists_excess_eq_exc` | definition of exc(N,n) | every set of maximum degree at most n has excess at most `exc N n`, and some such set has this excess |
| `exc_upper_explicit` | Theorem A(a) for exc | if J = floor(N/(16n)) >= 1, then exc(N,n) <= 4 (1/2 + exc(N,n)) (48 J)^(-J/2) |
| `exc_upper` | Theorem A, upper bound; Lemma 5.1 | for r = N/n >= 2: 2 exc(N,n) <= r^(-r/128) |
| `sensitivity_degree` | proof of Theorem B | for S = {f = chi}: the degree of x in S is the sensitivity of f at x for x in S, the same in the complement, and the top coefficient of f is 2 eps |
| `top_coefficient` | Theorem B(a), T = [N] | if f has sensitivity at most s where f = chi, and J = floor(N/(16s)) >= 1, then the top coefficient is at most 8 (48 J)^(-J/2) |
| `top_coefficient_order` | (11), second bound | the same with the bound (N/s)^(-N/(128 s)) for N >= 2s |
| `coefficient_bound` | Theorem B(a) | if f has sensitivity at most s everywhere and J = floor(abs(T)/(16s)) >= 1, then the coefficient at T is at most 8 (48 J)^(-J/2) in absolute value |
| `coefficient_order` | Theorem B(b), upper bound | the same with the bound (abs(T)/s)^(-abs(T)/(128 s)) for abs(T) >= 2s |

## Construction.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `boolean_step` | proof of Proposition 4.1 | from sets of even points in the blocks, such that every point of a block has at most b neighbours in the set of its block, a set S is built; S and its complement have maximum degree at most n if m b <= n and all blocks have at most n coordinates; the excess is the product of the densities of the pieces |
| `exists_piece` | proof of Proposition 4.1 | the pieces: for a + 1 <= K <= 2^a and b <= 2^a a union of b cosets of a shortened extended Hamming code, of density b/2^(a+1) |
| `construction_exact` | Proposition 4.1, Theorem A(b), powers of two | for powers of two 2 <= m <= K some S in the cube of dimension mK has maximum degree at most K, its complement too, and excess exactly (2m)^(-m) |
| `construction` | Proposition 4.1 | for n^2 >= N > n >= 1 and m = ceil(N/n) some S has maximum degree at most n, its complement too, and excess at least (floor(n/m)/(4 ceil(N/m)))^m |
| `construction_lower` | Theorem A(b) | in the same range the excess is at least (8m)^(-m) |
| `order_lower` | Theorem A, lower bound | for n^2 >= N >= 2n and r = N/n such an S has excess at least r^(-(15/2) r) |
| `excess_le_exc` | definition of exc(N,n) | every set of maximum degree at most n has excess at most `exc N n` |
| `exc_lower_explicit` | Theorem A(b) for exc | for n^2 >= N > n and m = ceil(N/n): exc(N,n) >= (8m)^(-m) |
| `exc_lower` | Theorem A, lower bound | for n^2 >= N >= 2n and r = N/n: exc(N,n) >= r^(-(15/2) r) |
| `coefficient_lower` | Theorem B(b), lower bound | for 2s <= abs(T) <= s^2 some f with values 1 and -1 on the cube of any dimension N has sensitivity at most s everywhere and coefficient at least r^(-(15/2) r) at T, r = abs(T)/s |

`order_upper` and `order_lower` together are the first statement of Theorem A with the constants c = 1/128 and C = 15/2, for sets; `exc_upper` and `exc_lower` are the same for exc(N,n). The two halves are in two files, because each file imports Mathlib only. `construction_exact` is a statement of existence on its own, as in Theorem A(b); it does not say that the set is the one of `construction`.

## Hypotheses that stand for unformalized steps

None.

## Where the Lean proofs differ from the paper

- `trace_pow_le`: the closed walks are not sorted by pairings. A recursion follows a walk step by step with the ordered list of the directions that occurred an odd number of times so far; its solution is n^j ((2j-1)!! + 1)/2. The number of pairings with an even number of crossings (Lemma 2.2) is not used; it is proved in `Pairings.lean`, by the exchange of the paper.
- `localisation`: the sum over the walks from x to the sphere of radius J is replaced by a recursion for the sums of the absolute values of the resolvent row over the levels, and the expansion into words by J - 1 steps of the resolvent equation. Bounds and constants are those of the paper.
- `finrank_eigen`: the dimension is the trace of the projection.
- `excess_upper`: an orthonormal basis of the space of eigenvectors in place of the projection onto it.

## Not formalized

- The limit function D(p) with its bounds (Corollary 1.1).
- The proposition on the infinite grid (Proposition 6.1).
- The name g(N,k) and the statements on g(N,k).
- In Lemma 2.1: that A has no eigenvalue other than sqrt N and -sqrt N (the two dimensions add up to 2^N).

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy the files into a folder of a Lake project with these versions, for example `R/hypercube`, and run in the root of the project, one file at a time:

    lake env lean R/hypercube/Definitions.lean
    lake env lean R/hypercube/Trace.lean
    lake env lean R/hypercube/Pairings.lean
    lake env lean R/hypercube/Localisation.lean
    lake env lean R/hypercube/Construction.lean

Expected output of each: exit status 0, no error, and one line for each theorem of the tables, "'Hypercube.name' depends on axioms: [propext, Classical.choice, Quot.sound]" (the order of the three may differ). Compile times on a laptop with four threads, the start of Mathlib included: about 40 seconds for `Definitions.lean`, 70 seconds for `Trace.lean`, `Pairings.lean` and `Construction.lean`, 100 seconds for `Localisation.lean`.

`python gen/mutate.py FOLDER` writes eight changed copies of the files, `M1.lean` to `M8.lean`, into FOLDER, each with one sign or constant altered. Each of them must fail to compile; the script does not run Lean. M1 and M3 are the same change, the matrix without its signs, in two files.
