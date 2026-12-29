# Writes Knight.lean from the template Knight.in and from the table of the paper's source.
# usage: python knight.py <paper source .tex> <Knight.in> <Knight.lean>
# The twelve rows are read from the printed table; every entry is checked here in exact integer
# arithmetic before it is written, and the kernel of Lean checks it again.
import itertools
import re
import sys

MOVES = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if x * x + y * y == 5]
V = [(1, 2), (2, 1), (-1, 2), (-2, 1)]
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
neg = lambda a: (-a[0], -a[1])
rot = lambda a: (-a[1], a[0])
adj = lambda a, b: sub(a, b) in MOVES
cell = [(sum(V[j][0] for j in range(4) if i >> j & 1), sum(V[j][1] for j in range(4) if i >> j & 1) - 3) for i in range(16)]
W = set(cell)
assert len(W) == 16
for i in range(16):
    for j in range(16):
        assert adj(cell[i], cell[j]) == ((i ^ j) in (1, 2, 4, 8))
        assert (cell[i] == neg(cell[j])) == (i ^ j == 15)
mask = lambda s: sum(1 << i for i in range(16) if cell[i] in s)


def nine(h, t):
    return {c for c in W if c not in (neg(h), t, neg(t)) and not adj(h, c)}


def cells(s):
    s = re.sub(r"\\n(\d)", r"-\1", s.replace("$", " ").replace("\\ ", " "))
    if "none" in s:
        return []
    out = []
    for z in s.split():
        m = re.fullmatch(r"(-?\d)(-?\d)", z)
        assert m, z
        out.append((int(m.group(1)), int(m.group(2))))
    return out


rows = []
for line in open(sys.argv[1], encoding="utf-8"):
    m = re.match(r"(\d+)&(\$[^&]*)&(\$[^&]*)&(\$[^&]*)&(.*)\\\\\s*$", line)
    if not m:
        continue
    n = int(m.group(1))
    a, h, t = (cells(m.group(k))[0] for k in (2, 3, 4))
    rest = m.group(5)
    same = re.search(r"same entries as in row \$(\d+)\$", rest)
    if same:
        inp, e1, e2, op = rows[int(same.group(1)) - 1][3:]
    else:
        f = rest.split("&")
        assert len(f) == 4, line
        inp, e1, op = cells(f[0]), cells(f[1]), cells(f[3])
        e2 = []
        for z in f[2].replace("$", " ").replace("\\ ", " ").split():
            c, d = z.split("{\\la}")
            e2.append((cells(c)[0], cells(d)[0]))
    assert n == len(rows) + 1
    rows.append((a, h, t, inp, e1, e2, op))
assert len(rows) == 12
place = []
for a, h, t, inp, e1, e2, op in rows:
    X = nine(h, t)
    A = {add(a, c) for c in X}
    Q = {add(a, c) for c in W}
    assert len(X) == 9 and set(inp) == A & W and set(e1) == (Q - A) & W
    for c, d in e2:
        assert c in W - A and d in A and d != add(a, h) and adj(c, d)
    assert sorted(inp + e1 + [c for c, _ in e2] + op) == sorted(W)
r4 = [[tuple(map(lambda z: z, r)) for r in rows]]
turn = lambda r: (rot(r[0]), rot(r[1]), rot(r[2]), [rot(c) for c in r[3]], [rot(c) for c in r[4]], [(rot(c), rot(d)) for c, d in r[5]], [rot(c) for c in r[6]])
for _ in range(3):
    r4.append([turn(r) for r in r4[-1]])
place = sum(r4, [])
assert len({mask(nine(r[1], r[2])) for r in place}) == 48

P = lambda c: "(%d, %d)" % c
L = lambda l: "[" + ", ".join(P(c) for c in l) + "]"
LL = lambda l: "[" + ", ".join("(%s, %s)" % (P(c), P(d)) for c, d in l) + "]"


def wrap(items, ind="  ", width=98):
    out, cur = [], ind
    for k, z in enumerate(items):
        z += "," if k + 1 < len(items) else "]"
        if len(cur) + len(z) + 1 > width:
            out.append(cur.rstrip())
            cur = ind
        cur += z + " "
    out.append(cur.rstrip())
    return "\n".join(out)


def rowtext(r):
    a, h, t, inp, e1, e2, op = r
    s = "  { a := %s, h := %s, t := %s\n    inP := %s\n    empty1 := %s\n" % (P(a), P(h), P(t), L(inp), L(e1))
    s += "    empty2 := [\n" + wrap(["(%s, %s)" % (P(c), P(d)) for c, d in e2], "      ") + "\n    rest := %s }" % L(op)
    return s


stars = []
for i in range(16):
    for j, k, l in itertools.combinations([i ^ 1, i ^ 2, i ^ 4, i ^ 8], 3):
        stars.append("(%d, %d, %d, %d, %d)" % (1 << i | 1 << j | 1 << k | 1 << l, i, j, k, l))
low = [[] for _ in range(16)]
for i in range(16):
    for j, k, l in itertools.combinations([i ^ 1, i ^ 2, i ^ 4, i ^ 8], 3):
        low[min(i, j, k, l)].append(1 << i | 1 << j | 1 << k | 1 << l)
nines = {}
for r in place:
    nines[mask(nine(r[1], r[2]))] = (cell.index(r[1]), cell.index(r[2]))
sub_ = {
    "--ROWS--": ",\n".join(rowtext(r) for r in rows) + "]",
    "--STARS--": wrap(stars),
    "--LOWSTARS--": wrap(["[" + ", ".join(map(str, l)) + "]" for l in low]),
    "--NINES--": wrap(["(%d, %d, %d)" % (m, h, t) for m, (h, t) in nines.items()]),
    "--MASKS--": wrap(["(%d, %d, %s)" % (mask(r[3]), mask(r[4] + [c for c, _ in r[5]]), P(r[0])) for r in place]),
    "--NINEMASKS--": wrap(["%d" % mask(nine(r[1], r[2])) for r in place]),
}
text = open(sys.argv[2], encoding="utf-8").read()
for k, v in sub_.items():
    assert text.count(k + "\n") == 1, k
    text = text.replace(k + "\n", v + "\n")
open(sys.argv[3], "w", encoding="utf-8", newline="\n").write(text)
print("12 rows read and checked, 48 placements, 48 nine-sets;", len(stars), "stars; written")
