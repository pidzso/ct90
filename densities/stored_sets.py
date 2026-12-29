"""Checks the three sets in the folder sets. It reads only these files and, for the drawing, Figure 3 in ct90-densities.tex.

leaper_P_Q.txt: the line "p q", the line "N M s", then M lines of N characters 0 or 1. Line y (from 0), character x (from 0) is 1 if
the cell (x,y) is in the set. The set is invariant under the translations (N,0) and (s,M), so it is given by N*M cells.
residues27.txt: the line "27 1 4 10", then the 14 residues; the set is that of the (x,y,z) with x + 4y + 10z mod 27 among them.

usage: python stored_sets.py            the checks
       python stored_sets.py control    one cell or residue is added to every set; must end with FAIL
"""
import re
import sys
from fractions import Fraction
from math import gcd

control = sys.argv[1:] == ["control"]
ok = True
for name in ("leaper_4_5.txt", "leaper_1_8.txt"):
    data = open("sets/" + name).read().split()
    p, q, n, m, s = map(int, data[:5])
    rows = [list(r) for r in data[5:]]
    assert len(rows) == m and all(len(r) == n and set(r) <= {"0", "1"} for r in rows)
    assert 0 < p < q and gcd(p, q) == 1 and (p + q) % 2 == 1
    if control:
        y, x = next((y, x) for y in range(m) for x in range(n) if rows[y][x] == "0")
        rows[y][x] = "1"

    def member(x, y):
        k, r = divmod(y, m)
        return rows[r][(x - k * s) % n] == "1"
    jumps = [(a, b) for a in range(-q, q + 1) for b in range(-q, q + 1) if {abs(a), abs(b)} == {p, q}]
    assert len(jumps) == 8
    cells = [(x, y) for y in range(m) for x in range(n) if member(x, y)]
    degree = max(sum(member(x + a, y + b) for a, b in jumps) for x, y in cells)
    good = degree <= 2 and 2 * len(cells) > n * m
    print("leaper (%d,%d): %d of %d cells, density %s, maximum degree %d: %s"
          % (p, q, len(cells), n * m, Fraction(len(cells), n * m), degree, "ok" if good else "WRONG"))
    ok &= good
    if (p, q) == (4, 5):
        tex = open("ct90-densities.tex", encoding="utf-8").read()
        drawn = tex[tex.index("\\foreach \\y/\\a/\\b in {%"):tex.index("}{\\fill[black!70]")]
        drawn = {(x, int(y)) for y, a, b in re.findall(r"(\d+)/(\d+)/(\d+)", drawn) for x in range(int(a), int(b))}
        print("  Figure 3 shows %d cells, equal to the stored set: %s" % (len(drawn), drawn == set(cells)))
        ok &= drawn == set(cells)

head, tail = open("sets/residues27.txt").read().split("\n")[:2]
n, *steps = map(int, head.split())
residues = set(map(int, tail.split()))
if control:
    residues.add(5)
near = {v: [d for g in steps for d in (g, -g) if (v + d) % n in residues] for v in sorted(residues)}
degree = max(map(len, near.values()))
good = (n, steps) == (27, [1, 4, 10]) and len(residues) == 14 and degree <= 2
print("residues modulo %d: %d, density %s, maximum degree %d: %s"
      % (n, len(residues), Fraction(len(residues), n), degree, "ok" if good else "WRONG"))
ok &= good
if good:
    print("  residues without a neighbour:", *[v for v in near if not near[v]])
    walk, place, step = [0], [0, 0, 0], near[0][0]
    while True:
        place[[1, 4, 10].index(abs(step))] += 1 if step > 0 else -1
        v = (walk[-1] + step) % n
        if v == 0:
            break
        walk.append(v)
        step = next(d for d in near[v] if d != -step)
    print("  cycle through 0:", *walk, "; sum of its %d steps:" % len(walk), *place)
    ok &= len(walk) == 12 and place == [0, 0, 0]
print("PASS" if ok else "FAIL")
sys.exit(not ok)
