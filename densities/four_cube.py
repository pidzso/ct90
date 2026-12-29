"""Lemma 2.2: the pseudosnakes of the 4-cube with 9 vertices, by an enumeration of the 65536 subsets.

The vertices are the numbers 0 to 15; two are neighbours if they differ in one bit, and the antipode of v is 15 - v.

usage: python four_cube.py            maximum degree 2
       python four_cube.py control    maximum degree 3 instead; must end with FAIL
"""
import sys

limit = 3 if sys.argv[1:] == ["control"] else 2
near = [sum(1 << (v ^ 1 << i) for i in range(4)) for v in range(16)]
sizes = {}
nine = set()
for s in range(1 << 16):
    if all(not s >> v & 1 or (s & near[v]).bit_count() <= limit for v in range(16)):
        k = s.bit_count()
        sizes[k] = sizes.get(k, 0) + 1
        if k == 9:
            nine.add(s)
print("subsets with maximum degree at most %d: %d; largest size %d; with 9 vertices: %d"
      % (limit, sum(sizes.values()), max(sizes), len(nine)))

# the sets of the lemma: without -h, t, -t and the four neighbours of h, where t is at distance 2 from h
lemma = {}
for h in range(16):
    for t in range(16):
        if (h ^ t).bit_count() == 2:
            lemma.setdefault(65535 & ~(1 << 15 - h | 1 << t | 1 << 15 - t | near[h]), set()).add(h)
print("sets described in the lemma: %d, equal to the sets with 9 vertices: %s" % (len(lemma), set(lemma) == nine))

shape = True
for s, lone in lemma.items():
    shape &= len(lone) == 1
    h = min(lone)
    shape &= s & near[h] == 0
    rest = s & ~(1 << h)
    walk = [next(v for v in range(16) if rest >> v & 1)]
    directions = set()
    while True:  # follow the cycle
        n = [v for v in range(16) if rest & near[walk[-1]] & 1 << v]
        shape &= len(n) == 2
        v = n[0] if len(walk) < 2 or n[0] != walk[-2] else n[1]
        directions.add(v ^ walk[-1])
        if v == walk[0]:
            break
        walk.append(v)
    shape &= len(walk) == 8 and directions == {1, 2, 4, 8}
print("h is the only vertex without a neighbour, the other 8 form a cycle with edges in all four directions:", shape)
ok = max(sizes) == 9 and len(nine) == 48 and set(lemma) == nine and shape
print("PASS" if ok else "FAIL")
sys.exit(not ok)
