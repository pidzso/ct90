"""The sets pi(S(C)) of the proof of Theorem A, built from the construction in the text and checked on a full period.

For some small p, q the program builds the set of part (a) (p >= 4, period 2pq in both directions) or of part (b) (q >= 8, period
6(p^2+q^2)) and checks: the set is invariant under the translations by the period; the density is the one of Theorem A; every cell
of the set has at most two neighbours in it; every cube of the leaper holds 8 or 9 cells (Proposition 6.4(a)), and the cubes with
9 cells have density 16(density - 1/2). The sets for the (4,5)- and the (1,8)-leaper (Example 3.4) are compared with the files in
the folder sets, on all cells of a period.

usage: python leaper_sets.py            the checks
       python leaper_sets.py control    the same constructions outside their range; must end with FAIL
"""
import itertools
import sys
from fractions import Fraction

import numpy as np


def moves(p, q):
    return [(s * a, t * b) for a, b in ((p, q), (q, p)) for s in (1, -1) for t in (1, -1)]


def cube(p, q):
    """the 16 cells of W, the image of {0,1}^4 under pi moved by -(0,p+q)"""
    v = [(p, q), (q, p), (-p, q), (-q, p)]
    return [(sum(e[i] * v[i][0] for i in range(4)), sum(e[i] * v[i][1] for i in range(4)) - p - q)
            for e in itertools.product((0, 1), repeat=4)]


def preimages(p, q):
    """points of Z^4 over (1,0) and (0,1), by a breadth first search over the moves"""
    v = [(p, q), (q, p), (-p, q), (-q, p)]
    seen = {(0, 0): (0, 0, 0, 0)}
    todo = [(0, 0)]
    for c in todo:
        if (1, 0) in seen and (0, 1) in seen:
            return seen[1, 0], seen[0, 1]
        for i in range(4):
            for s in (1, -1):
                n = (c[0] + s * v[i][0], c[1] + s * v[i][1])
                if n not in seen:
                    seen[n] = tuple(seen[c][k] + (s if k == i else 0) for k in range(4))
                    todo.append(n)


def boxes(m, centres):
    """indicator of the union of the 3 x 3 boxes with the given centres, coordinates modulo m"""
    b = np.zeros((m, m), bool)
    for a, c in centres:
        for i, j in itertools.product((-1, 0, 1), repeat=2):
            b[(a + i) % m, (c + j) % m] = True
    return b


def build(p, q, part, shift=0, origin=(0, 0)):
    """the set as an array over one period, entry [x, y] for the cell origin + (x, y); shift moves the boxes of part (b)"""
    e, f = preimages(p, q)
    m = 2 * p * q if part == "a" else 6 * (p * p + q * q)
    cx, cy = np.meshgrid(origin[0] + np.arange(m), origin[1] + np.arange(m), indexing="ij")
    x = [cx * e[i] + cy * f[i] for i in range(4)]
    even = (x[0] + x[1] + x[2] + x[3]) % 2 == 0
    if part == "a":
        ij = list(itertools.product(range(2 * q), range(2 * p)))
        in_v = boxes(m, [(i * p + j * q, i * p - j * q) for i, j in ij])
        in_f = boxes(m, [(i * p + j * q, -i * p + j * q) for i, j in ij])
        c = in_v[x[0] % m, x[2] % m] | in_f[x[1] % m, x[3] % m]
    else:
        n = p * p + q * q
        c = np.ones(cx.shape, bool)
        hits = np.zeros(cx.shape, int)
        i0, j0 = (x[0] * q + x[3] * p) // n, (x[0] * p - x[3] * q) // n
        for di, dj in itertools.product(range(-2, 3), repeat=2):
            i, j = i0 + di, j0 + dj  # subtract i u + j w
            y1, y2, y3, y4 = x[0] - i * q - j * p, x[1] + i * p + j * q, x[2] + i * q - j * p, x[3] - i * p + j * q
            inside = (y1 >= 0) & (y1 <= 6) & (y4 >= 0) & (y4 <= 6)
            hits += inside

            def in_v(a, b):
                return (a >= 2 + shift) & (a <= 4 + shift) & ((b + 1) % 6 <= 2)
            c = np.where(inside, in_v(y1, y3) | in_v(y4, y2), c)
        assert hits.max() == 1 and hits.sum() * n == 49 * m * m
    return even != c


def check(p, q, part, shift=0):
    s = build(p, q, part, shift)
    m = len(s)
    periodic = all(bool((build(p, q, part, shift, origin) == s).all()) for origin in ((m, 0), (0, m)))  # m is a period
    degree = sum(np.roll(s, d, (0, 1)).astype(np.int16) for d in moves(p, q))
    cubes = sum(np.roll(s, (-a, -b), (0, 1)).astype(np.int16) for a, b in cube(p, q))
    want = Fraction(1, 2) + (Fraction(1, 4 * p * p * q * q) if part == "a" else Fraction(1, 36 * (p * p + q * q)))
    size, top = int(s.sum()), int(degree[s].max())
    count = {int(k): int((cubes == k).sum()) for k in np.unique(cubes)}
    good = (periodic and Fraction(size, m * m) == want and top <= 2 and set(count) == {8, 9}
            and Fraction(count[9], m * m) == 16 * (want - Fraction(1, 2)))
    print("part (%s), leaper (%d,%d): period %d, cells %d, density %s, wanted %s, maximum degree %d, cubes by number of cells %s: %s"
          % (part, p, q, m, size, Fraction(size, m * m), want, top, count, "ok" if good else "WRONG"), flush=True)
    return good, s, cubes


def stored(name, m):
    """the set of a file of the folder sets on the cells [0,m) x [0,m): the file has the line "N M s" and M rows of N characters,
    row y, column x, and the set is invariant under the translations (N,0) and (s,M)"""
    data = open("sets/" + name).read().split()
    n, height, shift = map(int, data[2:5])
    rows = data[5:]
    return np.array([[rows[y % height][(x - (y // height) * shift) % n] == "1" for y in range(m)] for x in range(m)])


if __name__ == "__main__":
    ok = True
    if sys.argv[1:] == ["control"]:
        for args in ((3, 4, "a"), (2, 7, "a"), (1, 8, "b", -2)):
            print("boxes moved to the edge of the strip:" if len(args) == 4 else "p < 4:", end=" ")
            ok &= check(*args)[0]
    else:
        for p, q, part in ((4, 5, "a"), (4, 7, "a"), (5, 6, "a"), (5, 8, "a"), (6, 7, "a"),
                           (1, 8, "b"), (2, 9, "b"), (3, 8, "b"), (5, 8, "b"), (1, 10, "b"), (7, 8, "b")):
            good, s, cubes = check(p, q, part)
            ok &= good
            if (p, q) in ((4, 5), (1, 8)):
                t = stored("leaper_%d_%d.txt" % (p, q), len(s))
                same = bool((s == t).all())
                ok &= same
                print("  equal to the stored set:", same)
            if (p, q) == (4, 5):
                print("  centres of the cubes with 9 cells:", " ".join("%d/%d" % (a, b) for a, b in np.argwhere(cubes == 9)))
    print("PASS" if ok else "FAIL")
    sys.exit(not ok)
