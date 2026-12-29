"""Exact tests of Proposition 2.3, of the bounds (8) and (9) in the proof of Lemma 3.1, and of
Proposition 4.1, on small cubes. Integers and fractions only.

Part 1  Proposition 2.3: the identity (1) and the bounds (2) and (3) for j = 1, ..., 4 on random sets,
        N = 2, ..., 6, and the last claim n > N/(2 ln(2/eps)) for those with eps > 0.
        Controls: no signs; the constant 1 in place of ((2j-1)!!+1)/2 in (3).
Part 2  Bounds (8) and (9): random sets S of maximum degree at most n around a random point x. The number
        lambda is rational here, and N = lambda^2 in the hypotheses (4). The values z(y) are computed
        exactly from the linear system behind (6). For (8) also the total weight of the walks, that is the
        sum without signs, is compared with the bound, as in the proof.
        Controls: n - 1 in place of n in (8); the sums without signs in (9), for J = 3, 4, 5.
Part 3  Proposition 4.1: the sets are built for all 86 pairs with n^2 >= N > n and N <= 16; size and maximum
        degree of both classes are counted, and (2) for j = 1, ..., 8 and the last claim of
        Proposition 2.3 are tested on them. Control: a set tested against a smaller degree.

Points of the cube are the integers 0, ..., 2^N - 1; bit i is coordinate i + 1.
A failed check stops the program with an error; the last line is printed only if every check holds.
"""
import random
from fractions import Fraction as F
from math import factorial, isqrt

import numpy as np

random.seed(11)


def require(ok, *what):
    if not ok:
        raise AssertionError("FAILED: " + " ".join(map(str, what)))


def weight(x):
    return bin(x).count("1")


def sign(x, i):
    """Sign of the edge between x and x ^ 2^i: the parity of the bits below i."""
    return -1 if weight(x & ((1 << i) - 1)) & 1 else 1


def odd_product(j):
    """(2j-1)!!"""
    r = 1
    for i in range(1, 2 * j, 2):
        r *= i
    return r


E_UPPER = sum(F(1, factorial(k)) for k in range(20)) + F(1, factorial(19))  # a rational number above e


def last_claim(N, n, eps):
    """n > N/(2 ln(2/eps)), that is (eps/2)^(2n) e^N < 1; tested with a number above e."""
    return (eps / 2) ** (2 * n) * E_UPPER ** N < 1


# ---- Part 1
def part1():
    tests = positive = unsigned_fails = constant_fails = 0
    for N in range(2, 7):
        A = np.zeros((1 << N, 1 << N), dtype=np.int64)
        for x in range(1 << N):
            for i in range(N):
                A[x, x ^ (1 << i)] = sign(x, i)
        require((A @ A == N * np.eye(1 << N, dtype=np.int64)).all(), "A^2 = N I", N)
        for trial in range(60):
            q = random.choice([.3, .5, .55, .7, .9])
            s = np.array([random.random() < q for _ in range(1 << N)])
            if trial % 3 == 0:  # close to the set of the even points
                s = np.array([weight(x) % 2 == 0 for x in range(1 << N)])
                for _ in range(random.randint(1, 4)):
                    s[random.randrange(1 << N)] ^= True
                s |= np.array([random.random() < .03 for _ in range(1 << N)])
            if not s.any():
                continue
            AS, AC = A * np.outer(s, s), A * np.outer(~s, ~s)
            n, size = max(1, int(abs(AS).sum(1).max())), int(s.sum())
            double_excess = 2 * size - (1 << N)  # 2 eps 2^N
            if double_excess > 0:
                require(last_claim(N, n, F(double_excess, 2 << N)), "last claim", N, n)
                positive += 1
            squares = [M @ M for M in (AS, AC, abs(AS), abs(AC))]
            powers = squares
            for j in range(1, 5):
                inside, outside, u_inside, u_outside = (int(np.trace(M)) for M in powers)
                count = (odd_product(j) + 1) // 2
                require(inside - outside == double_excess * N ** j, "identity (1)", N, j)
                require(inside <= size * n ** j * count, "bound (3)", N, j)
                require(double_excess * N ** j <= size * n ** j * count, "bound (2)", N, j)
                unsigned_fails += u_inside - u_outside != double_excess * N ** j
                constant_fails += inside > size * n ** j
                tests += 1
                powers = [M @ M2 for M, M2 in zip(powers, squares)]
    require(unsigned_fails > 0 and constant_fails > 0, "controls of part 1")
    print("Part 1: Proposition 2.3")
    print(f"  {tests} tests (set, j): identity (1) and bounds (2), (3) hold")
    print(f"  the last claim of Proposition 2.3 holds for the {positive} sets with eps > 0")
    print(f"  control, identity (1) without the signs: FAILS in {unsigned_fails} of the {tests} tests, as it must")
    print(f"  control, bound (3) with the constant 1: FAILS in {constant_fails} of the {tests} tests, as it must")


# ---- Part 2
def random_ball_set(N, J, n, density):
    """A random centre x and a random set S of points at distance at most J from x, of degree at most n."""
    centre = random.randrange(1 << N)
    order = sorted((y for y in range(1, 1 << N) if weight(y) <= J), key=lambda y: (weight(y), random.random()))
    degree = {centre: 0}
    for y in order:
        if random.random() > density:
            continue
        p = centre ^ y
        near = [p ^ (1 << i) for i in range(N) if (p ^ (1 << i)) in degree]
        if len(near) <= n and all(degree[u] < n for u in near):
            degree[p] = len(near)
            for u in near:
                degree[u] += 1
    return centre, sorted(degree), max(degree.values())


def solve_z(N, S, centre, J, lam, signs=True):
    """z(y) for the points y of S at distance J: solves w (lambda I - H) = e_x exactly, then z = w K."""
    s = sign if signs else (lambda x, i: 1)
    W = [p for p in S if weight(p ^ centre) < J]
    index = {p: k for k, p in enumerate(W)}
    m = len(W)
    M = [[F(0)] * (m + 1) for _ in range(m)]  # H is symmetric
    for p in W:
        M[index[p]][index[p]] = F(lam)
        for i in range(N):
            if p ^ (1 << i) in index:
                M[index[p]][index[p ^ (1 << i)]] -= s(p, i)
    M[index[centre]][m] = F(1)
    for c in range(m):
        r0 = next(r for r in range(c, m) if M[r][c] != 0)
        M[c], M[r0] = M[r0], M[c]
        inverse = 1 / M[c][c]
        M[c] = [v * inverse if v else v for v in M[c]]
        for r in range(m):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * b if b else a for a, b in zip(M[r], M[c])]
    w = {p: M[index[p]][m] for p in W}
    return {y: sum(w[y ^ (1 << i)] * s(y, i) for i in range(N) if (y ^ (1 << i)) in w)
            for y in S if weight(y ^ centre) == J}


def root_below(k):
    """A rational number at most sqrt(k)."""
    return F(isqrt(k * 10 ** 12), 10 ** 6)


def root_above(k):
    """A rational number at least sqrt(k)."""
    r = isqrt(k * 10 ** 12)
    return F(r if r * r == k * 10 ** 12 else r + 1, 10 ** 6)


def bound8_squared(n, J, lam, theta):
    return (F(n) / lam) ** (2 * J) / (1 - theta * theta) ** J


def bound9(root, J, lam, theta):
    """The right side of (9) with the number root in place of sqrt(J); it increases with root."""
    k = root / lam
    return (k / (1 - theta)) ** J / (1 - theta - k)


def hundredths(q):
    """q rounded to two decimals, as text."""
    c = int(q * 100 + F(1, 2))
    return f"{c // 100}.{c % 100:02d}"


def part2():
    tests8 = tests9 = n_fails = 0
    ratio8 = ratio9 = F(0)
    for N, J, n0, density in [(5, 2, 2, .9), (6, 2, 3, .9), (8, 2, 3, .8), (5, 3, 2, 1), (6, 3, 2, 1), (6, 3, 3, 1),
                              (7, 3, 2, .8), (5, 4, 2, 1), (6, 4, 2, 1), (6, 4, 3, 1), (5, 5, 2, 1), (5, 5, 3, 1),
                              (6, 5, 2, 1), (4, 4, 4, 1), (5, 5, 5, 1), (6, 3, 6, 1), (6, 4, 6, .9)]:
        for _ in range(6 if J < 5 and n0 < 6 else 3):
            centre, S, n = random_ball_set(N, J, n0, density)
            if n == 0 or not any(weight(y ^ centre) == J for y in S):
                continue
            for factor in (F(21, 20), F(3, 2), F(4)):
                lam = factor * root_above(4 * J * n)
                theta = 1 / factor
                require(4 * J * n <= (theta * lam) ** 2, "first hypothesis (4)")
                z = solve_z(N, S, centre, J, lam)
                total = sum(abs(v) for v in z.values())
                walks = sum(solve_z(N, S, centre, J, lam, signs=False).values())
                b8 = bound8_squared(n, J, lam, theta)
                require(total <= walks and walks ** 2 <= b8, "bound (8)", N, J, n, factor)
                ratio8 = max(ratio8, walks ** 2 / b8)
                tests8 += 1
                n_fails += n > 1 and walks ** 2 > bound8_squared(n - 1, J, lam, theta)
                if theta + root_above(J) / lam < 1:  # second hypothesis (4)
                    largest = max(abs(v) for v in z.values())
                    b9 = bound9(root_below(J), J, lam, theta)
                    require(largest <= b9, "bound (9)", N, J, n, factor)
                    ratio9 = max(ratio9, largest / b9)
                    tests9 += 1
    require(tests9 > 0 and n_fails > 0, "tests and control of part 2")
    print("Part 2: bounds (8) and (9) in the proof of Lemma 3.1")
    print(f"  bound (8) holds in {tests8} tests; largest value of (left side/right side)^2: {hundredths(ratio8)}")
    print(f"  bound (9) holds in {tests9} tests; largest value of left side/right side: {hundredths(ratio9)}")
    print(f"  control, bound (8) with n - 1 in place of n: FAILS in {n_fails} of the {tests8} tests, as it must")
    for J in (3, 4, 5):  # S is the whole cube Q^J, so n = J
        S, lam, far = range(1 << J), F(1000), (1 << J) - 1
        theta = root_above(4 * J * J) / lam
        require(theta + root_above(J) / lam < 1, "hypotheses (4)")
        require(abs(solve_z(J, S, 0, J, lam)[far]) <= bound9(root_below(J), J, lam, theta), "bound (9), cube", J)
        unsigned, above = solve_z(J, S, 0, J, lam, signs=False)[far], bound9(root_above(J), J, lam, theta)
        require(unsigned > above, "control without signs", J)
        print(f"  control, bound (9) without the signs, J={J}, S the cube Q^{J}, lambda=1000: FAILS as it must, "
              f"{hundredths(unsigned * lam ** J)} > {hundredths(above * lam ** J)} (both sides times lambda^{J})")


# ---- Part 3
def exponent(K):
    a = 0
    while (1 << a) < K:
        a += 1
    return a


def signs_of_classes(N, n):
    """The function chi (-1)^F as an array, as a product over the blocks, and the stated excess."""
    m = -(-N // n)
    q, r = divmod(N, m)
    blocks = [q + 1] * r + [q] * (m - r)
    b = n // m
    require(max(blocks) <= n and 1 <= b <= min(blocks), "block sizes", N, n)
    outside_all = np.ones(1, dtype=np.int64)
    chi = np.ones(1, dtype=np.int64)
    excess = F(1)
    for K in blocks:
        member = []
        for u in range(1 << K):
            s = parity = 0
            for i in range(K):
                if u >> i & 1:
                    s ^= i
                    parity ^= 1
            member.append(parity == 0 and s < b)
        density = F(b, 2 << exponent(K))
        require(F(sum(member), 1 << K) == density, "density (10)", N, n, K)
        excess *= density
        outside_all = np.kron(outside_all, np.array([0 if v else 1 for v in member], dtype=np.int64))
        chi = np.kron(chi, np.array([1 - 2 * (weight(u) & 1) for u in range(1 << K)], dtype=np.int64))
    return m, b, excess, chi * (1 - 2 * outside_all)


def class_degrees(N, g):
    """The maximum degrees of the two classes g = 1 and g = -1."""
    points = np.arange(1 << N)
    degree = sum((g[points ^ (1 << i)] == g).astype(np.int64) for i in range(N))
    return int(degree[g == 1].max()), int(degree[g == -1].max())


def part3():
    print("Part 3: Proposition 4.1")
    pairs = 0
    for N in range(2, 17):
        for n in range(1, N):
            if n * n < N:
                continue
            m, b, excess, g = signs_of_classes(N, n)
            surplus = abs(int(g.sum()))  # difference of the sizes of the classes, 2 eps 2^N
            require(F(surplus, 2 << N) == excess, "size", N, n)
            require(max(class_degrees(N, g)) <= n, "degrees", N, n)
            require(excess >= F(b, 4 * -(-N // m)) ** m >= F(1, (8 * m) ** m), "lower bounds", N, n)
            if N == m * n and m <= n and weight(m) == 1 and weight(n) == 1:
                require(excess == F(1, (2 * m) ** m), "excess (2m)^-m", N, n)
                print(f"  N={N} n={n} m={m}: excess (2m)^-m = {excess}, larger class 2^{N - 1} + {surplus // 2} vertices")
            p = F(1, 2) + excess
            for j in range(1, 9):
                require((2 * p - 1) / p <= F(odd_product(j) + 1, 2) * F(n, N) ** j, "bound (2)", N, n, j)
            require(last_claim(N, n, excess), "last claim of Proposition 2.3", N, n)
            pairs += 1
    print(f"  {pairs} pairs (N, n), all with n^2 >= N > n and N <= 16: sizes and maximum degrees of both classes as stated")
    print(f"  bound (2) for j <= 8 and the last claim of Proposition 2.3 hold for these {pairs} sets")
    degrees = class_degrees(9, signs_of_classes(9, 5)[3])
    require(max(degrees) > 4, "control of part 3")
    print(f"  control, the classes for N=9 n=5 tested against degree 4: FAILS as it must, maximum degrees {list(degrees)}")


part1()
part2()
part3()
print("all checks passed")
