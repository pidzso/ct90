"""Exact tests of Propositions 2.3 and 4.1 on small cubes. Integers and fractions only.

Part 1  Proposition 4.1: the sets are built for 56 pairs (N, n); size and maximum degree of both
        classes are counted. Control: the pieces without the parity condition.
Part 2  Proposition 2.3: the identity (1) and the bounds (2) and (3) for j = 1, ..., 5 and N = 2, ..., 9,
        on the sets of part 1 and on random sets. Control: the matrix without its signs.

Points of the cube are the integers 0, ..., 2^N - 1; bit i is coordinate i + 1.
A failed check stops the program with an error; the last line is printed only if every check holds.
"""
import random
from fractions import Fraction

import numpy as np

random.seed(9)


def ones(x):
    return bin(x).count("1")


def check(name, ok):
    if not ok:
        raise AssertionError("FAILED: " + name)


def signed_matrix(N):
    """Huang's matrix A: the sign of the edge in direction i is the parity of the bits before i."""
    A = np.zeros((1 << N, 1 << N), dtype=np.int64)
    for x in range(1 << N):
        for i in range(N):
            A[x, x ^ (1 << i)] = (-1) ** ones(x & ((1 << i) - 1))
    return A


def piece(K, b, parity=True):
    """The set P_j in {0,1}^K with h_i = i and Gamma = {0, ..., b-1}, and the exponent a."""
    a = 0
    while (1 << a) < K:
        a += 1
    P = set()
    for u in range(1 << K):
        if parity and ones(u) % 2:
            continue
        s = 0
        for i in range(K):
            if u >> i & 1:
                s ^= i
        if s < b:
            P.add(u)
    return P, a


def construction(N, n, parity=True):
    """Builds both classes of Proposition 4.1 and counts their sizes and degrees point by point."""
    m = -(-N // n)
    b = n // m
    sizes = [N // m + (1 if j < N % m else 0) for j in range(m)]
    pieces = [piece(K, b, parity) for K in sizes]
    claimed = Fraction(1)
    for P, a in pieces:
        claimed *= Fraction(b, 2 ** (a + 1))
    side = bytearray(1 << N)
    for x in range(1 << N):
        y, F = x, 1
        for (P, a), K in zip(pieces, sizes):
            if (y & ((1 << K) - 1)) in P:
                F = 0
                break
            y >>= K
        side[x] = (ones(x) + F) & 1
    size = sum(side)
    degree = [0, 0]
    for x in range(1 << N):
        c = side[x]
        d = sum(1 for i in range(N) if side[x ^ (1 << i)] == c)
        degree[c] = max(degree[c], d)
    larger = 1 if 2 * size > (1 << N) else 0
    excess = abs(Fraction(size, 1 << N) - Fraction(1, 2))
    S = [x for x in range(1 << N) if side[x] == larger]
    return m, sizes, claimed, excess, degree, S


print("Part 1: Proposition 4.1")
sets = {}
pairs = [(N, n) for N in range(2, 14) for n in range(1, N) if n * n >= N] + [(16, 4), (16, 5), (16, 8)]
for N, n in pairs:
    m, sizes, claimed, excess, degree, S = construction(N, n)
    check(f"size, N={N}, n={n}", excess == claimed)
    check(f"degrees, N={N}, n={n}", max(degree) <= n)
    check(f"lower bound (8m)^-m, N={N}, n={n}", excess >= Fraction(1, (8 * m) ** m))
    if N == m * n and m <= n and ones(m) == 1 and ones(n) == 1:
        check(f"excess (2m)^-m, N={N}, n={n}", excess == Fraction(1, (2 * m) ** m))
    if N <= 9:
        sets[N, n] = S
    if N in (4, 8, 16):
        print(f"  N={N} n={n} m={m} blocks {sizes} excess {excess} vertices {len(S)} maximum degrees {degree}")
print(f"  {len(pairs)} pairs (N, n): sizes and maximum degrees of both classes as stated")
m, sizes, claimed, excess, degree, S = construction(8, 4, parity=False)
check("control of part 1", excess != claimed)
print(f"  control, pieces without the parity condition, N=8 n=4: excess {excess}, stated {claimed}: FAILS as it must")

print("Part 2: Proposition 2.3")
tests = unsigned_fails = 0
for N in range(2, 10):
    A = signed_matrix(N)
    check(f"A^2 = N I, N={N}", (A @ A == N * np.eye(1 << N, dtype=np.int64)).all())
    pool = [S for (M, n), S in sets.items() if M == N]
    for _ in range(12):
        p = random.uniform(0.5, 0.8)
        pool.append([x for x in range(1 << N) if random.random() < p])
        pool.append([x for x in range(1 << N) if ones(x) % 2 == 0 or random.random() < 0.15])
    for S in pool:
        if not S:
            continue
        inside = np.array(S)
        outside = np.array(sorted(set(range(1 << N)) - set(S)), dtype=int)
        B, C = A[np.ix_(inside, inside)], A[np.ix_(outside, outside)]
        n = max(1, int(np.abs(B).sum(axis=1).max()))
        double_excess = 2 * len(S) - (1 << N)  # 2 eps 2^N
        B2, C2, U2, V2 = B @ B, C @ C, np.abs(B) @ np.abs(B), np.abs(C) @ np.abs(C)
        P, Q, U, V = B2, C2, U2, V2
        odd = 1  # (2j-1)!!
        for j in range(1, 6):
            odd *= 2 * j - 1
            trace_in, trace_out = int(np.trace(P)), int(np.trace(Q))
            check(f"identity (1), N={N}, j={j}", trace_in - trace_out == double_excess * N ** j)
            check(f"bound (3), N={N}, j={j}", 2 * trace_in <= len(S) * n ** j * (odd + 1))
            # (2p-1)/p = double_excess / |S|
            check(f"bound (2), N={N}, j={j}",
                  Fraction(double_excess, len(S)) <= Fraction(odd + 1, 2) * Fraction(n, N) ** j)
            unsigned_fails += int(np.trace(U)) - int(np.trace(V)) != double_excess * N ** j
            tests += 1
            P, Q, U, V = P @ B2, Q @ C2, U @ U2, V @ V2
print(f"  {tests} tests (set, j): identity (1) and bounds (2), (3) hold")
check("control of part 2", unsigned_fails > 0)
print(f"  control, identity (1) without the signs: FAILS in {unsigned_fails} of the {tests} tests, as it must")
print("all checks passed")
