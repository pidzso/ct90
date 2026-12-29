"""The finite part of the proof of Theorem D: Table 2, the table of the twelve types, and the case distinction in Lemma 5.1.

The program reads the three tables of Section 5 from ct90-densities.tex and checks every entry against the definitions.

usage: python knight_table.py            the checks
       python knight_table.py control    one reason in row 2 is changed after reading; must end with FAIL
"""
import itertools
import re
import sys

TEX = open("ct90-densities.tex", encoding="utf-8").read()
MOVES = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if x * x + y * y == 5]
W = {(3, 0), (-3, 0), (0, 3), (0, -3), (1, 0), (-1, 0), (0, 1), (0, -1)} | {(s * k, t * k) for s in (1, -1) for t in (1, -1) for k in (1, 2)}
AXIS = [(1, 0), (0, 1), (-1, 0), (0, -1)]
DIAGONAL = [(1, 1), (-1, 1), (-1, -1), (1, -1)]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def turn(a):
    return -a[1], a[0]


def near(c):
    return {add(c, m) for m in MOVES}


def nine_set(h, t):
    assert h in W and t in W and t not in (h, neg(h)) and t not in near(h) | near(neg(h))
    return frozenset(W - {neg(h), t, neg(t)} - near(h))


def pseudosnake(s):
    return all(len(near(c) & s) <= 2 for c in s)


def cell(s):
    """a cell in the shorthand of Table 2"""
    m = re.fullmatch(r"(\\n)?(\d)(\\n)?(\d)", s)
    return (-1 if m[1] else 1) * int(m[2]), (-1 if m[3] else 1) * int(m[4])


def entries(s):
    return [] if s.strip() == "none" else s.replace("$", " ").replace("\\ ", " ").split()


def cells(s):
    return [(int(a), int(b)) for a, b in re.findall(r"\((-?\d),(-?\d)\)", s)]


ok = True


def report(text, good):
    global ok
    ok &= good
    print(text + ":", "ok" if good else "WRONG")


# the cube W and its graph
v = [(1, 2), (2, 1), (-1, 2), (-2, 1)]
image = {e: (sum(e[i] * v[i][0] for i in range(4)) // 2, sum(e[i] * v[i][1] for i in range(4)) // 2) for e in itertools.product((1, -1), repeat=4)}
edges = [(e, f) for e, f in itertools.combinations(image, 2) if sum(a != b for a, b in zip(e, f)) == 1]
report("W has the 16 printed cells, its %d edges are those of the 4-cube, the quarter turn preserves it" % len(edges),
       set(image.values()) == W and {turn(c) for c in W} == W
       and {frozenset((image[e], image[f])) for e, f in edges} == {frozenset((c, d)) for c in W for d in near(c) & W})
order = sorted(W)
mask = [sum(1 << j for j, d in enumerate(order) if d in near(c)) for c in order]
nine = {frozenset(order[i] for i in range(16) if s >> i & 1) for s in range(1 << 16)
        if s.bit_count() == 9 and all(not s >> i & 1 or (s & mask[i]).bit_count() <= 2 for i in range(16))}
print("nine-sets of W:", len(nine))

# Table 2
rows = {}
for line in TEX[TEX.index("row&$a$&$h$&$t$"):TEX.index("The twelve types of $9$-cubes")].splitlines():
    if re.match(r"\d+&", line):
        f = line.rstrip("\\").split("&")
        same = re.search(r"same entries as in row \$(\d+)", line)
        lists = rows[int(same[1])][3:] if same else (
            [cell(x) for x in entries(f[4])], [cell(x) for x in entries(f[5])],
            [tuple(cell(y) for y in x.split("{\\la}")) for x in entries(f[6])], [cell(x) for x in entries(f[7])])
        rows[int(f[0])] = tuple(cell(x.strip("$")) for x in f[1:4]) + tuple(lists)
if sys.argv[1:] == ["control"]:
    c, d = rows[2][5][-1]
    print("control: the reason of the cell", c, "in row 2 is changed from", d, "to (1, 0)")
    rows[2] = rows[2][:5] + (rows[2][5][:-1] + [(c, (1, 0))],) + rows[2][6:]
print("rows read:", len(rows), "with", sum(len(r[5]) for r in rows.values()), "reasons (ii)")
places = []  # the 48 placements: row, centre a, the nine cells, the cells of W that the row gives as in P and as empty
largest = {}
for k, (a, h, t, in_p, empty1, empty2, free) in rows.items():
    x = nine_set(h, t)
    nine_cells = {add(a, c) for c in x}
    other = {add(a, c) for c in W - x}
    cycle = nine_cells - {add(a, h)}
    good = x in nine and sorted(in_p) == sorted(nine_cells & W) and sorted(empty1) == sorted(other & W)
    good &= all(c in W and c not in nine_cells and d in cycle and c in near(d) for c, d in empty2)
    listed = in_p + empty1 + [c for c, d in empty2] + free
    good &= len(listed) == 16 and set(listed) == W and not any(near(c) & cycle for c in free)
    largest[k] = max(len(in_p) + r for r in range(len(free) + 1) for s in itertools.combinations(free, r) if pseudosnake(set(in_p) | set(s)))
    report("row %d: %d in P, %d empty by (i), %d by (ii), %d open; the receiving cube holds at most %d cells"
           % (k, len(in_p), len(empty1), len(empty2), len(free), largest[k]), good and largest[k] <= 7)
    p, e = nine_cells, empty1 + [c for c, d in empty2]
    for _ in range(4):
        places.append((k, a, frozenset(p), frozenset(in_p), frozenset(e)))
        a, p, in_p, e = turn(a), {turn(c) for c in p}, [turn(c) for c in in_p], [turn(c) for c in e]
patterns = [frozenset(add(c, neg(a)) for c in p) for k, a, p, _, _ in places]
report("the 12 rows and their quarter turns are the 48 nine-sets, each once", len(rows) == 12 and len(set(patterns)) == 48 and set(patterns) == nine)

# the table of the types
count = 0
good = True
for line in TEX[TEX.index("row: one cell of the pair"):TEX.index("\\paragraph{Empty cells.}")].splitlines():
    m = re.match(r"\$(\(.*?\))\$&(.*)", line)
    for row, c in re.findall(r"\$(\d+)\$: \$(\(.*?\))\$", m[2]) if m else ():
        want = nine_set(cells(m[1])[0], cells(c)[0])
        good &= int(row) in {places[i][0] for i in range(48) if patterns[i] == want}
        count += 1
report("table of the types: %d entries" % count, good and count == 12)

# the table of the third case of Lemma 5.1
third = []
for line in TEX[TEX.index("centre&rows&$Y$"):TEX.index("No set $Y$ satisfies two lines")].splitlines():
    f = line.split("&")
    if len(f) == 3 and f[1].strip("$")[0].isdigit():
        if "contains" in f[2]:
            allowed = [set(c) for r in range(5) for c in itertools.combinations(DIAGONAL, r) if set(cells(f[2])) <= set(c)]
        else:
            allowed = [set(cells(x)) for x in f[2].split(" or ")]
        third.append((cells(f[0])[0], set(map(int, f[1].strip("$").split(","))), allowed))
both = {Y for Y in (frozenset(c) for r in range(5) for c in itertools.combinations(DIAGONAL, r))
        if sum(Y in allowed for _, _, allowed in third) > 1}
report("third case: %d lines; only the set of all four cells satisfies two of them, the last two" % len(third),
       len(third) == 6 and both == {frozenset(DIAGONAL)} and [frozenset(DIAGONAL) in x[2] for x in third] == [False] * 4 + [True] * 2)

# every placement, with every choice of the inner cells that the row leaves open, is found by the case distinction
tried = 0
good = True
for k, a, _, in_p, empty in places:
    inner = AXIS + DIAGONAL
    free = [c for c in inner if c not in in_p and c not in empty]
    for r in range(len(free) + 1):
        for s in itertools.combinations(free, r):
            tried += 1
            p = {c for c in inner if c in in_p} | set(s)
            z, y, b = p & set(AXIS), p & set(DIAGONAL), a
            pairs = sum(c in z and neg(c) in z for c in AXIS) // 2
            goal = [{(1, 0)}, {(1, 0), (0, 1)}] if pairs == 0 else None
            for _ in range(4):
                if (z in goal if goal else {(1, 0), (-1, 0)} <= z):
                    break
                z, y, b = {turn(c) for c in z}, {turn(c) for c in y}, turn(b)
            if pairs == 0 and z == goal[0]:
                good &= (k, b) == ((2, (2, 0)) if (1, 1) in y else (1, (2, -1)))
            elif pairs == 0 and z == goal[1]:
                good &= (k, b) == ((3, (1, 1)) if (-1, -1) in y else (4, (2, -1)))
            else:
                good &= pairs == 1 and sum(b == c and k in ks and y in allowed for c, ks, allowed in third) == 1
report("case distinction of Lemma 5.1: %d patterns of the inner cells, each leads to the row and the centre it comes from" % tried, good)

# which two cubes can send to the same cube, without the case distinction
two = []
for i, j in itertools.combinations(places, 2):
    p = i[2] | j[2]
    empty = [{add(c, x[1]) for c in W} - x[2] | {n for c in x[2] if len(near(c) & x[2]) == 2 for n in near(c) - x[2]} for x in (i, j)]
    if i[1] != j[1] and pseudosnake(p) and not (p & (empty[0] | empty[1])):
        free = sorted(W - p - empty[0] - empty[1])
        top = max(len(p & W) + r for r in range(len(free) + 1) for s in itertools.combinations(free, r) if pseudosnake(p | set(s)))
        two.append((i[0], i[1], j[0], j[1], top))
print("pairs of 9-cubes that can send to the same cube (row, centre, row, centre, most cells in the receiving cube):", *two)
report("only two of row 5 with opposite centres, and then at most 6 cells",
       len(two) == 2 and all(x[0] == x[2] == 5 and x[1] == neg(x[3]) and x[4] <= 6 for x in two))
print("PASS" if ok else "FAIL")
sys.exit(not ok)
