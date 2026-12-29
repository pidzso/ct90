"""Exact checks of Figure 1 and of Lemma 2.2. Integers and fractions only.

Part 1  Figure 1: the black and white vertices and the thick edges are read from the drawing in
        ct90-hypercube.tex and compared with the set of Proposition 4.1 for N = 4, n = m = 2,
        P_1 = P_2 = {00}; every statement of the caption is tested. Controls: the drawing with one black
        and one white vertex exchanged, and with one thick edge left out.
Part 2  Lemma 2.2: all pairings of 2j points are listed for j <= 6 and those with an even number of crossings
        counted; the exchange of the points 2i-1 and 2i in the proof is tested on every pairing.
        Control: pairs that cross or are nested counted in place of pairs that cross.

A failed check stops the program with an error; the last line is printed only if every check holds.
"""
import itertools
import os
import re
from fractions import Fraction

PAPER = "ct90-hypercube.tex"
GRID = list(itertools.product(range(4), repeat=2))


def require(ok, *what):
    if not ok:
        raise AssertionError("FAILED: " + " ".join(map(str, what)))


# ---- Part 1
def read_drawing(path):
    """Black vertices, white vertices, axis labels and thick edges of the first tikzpicture of the file."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    text = text[text.index(r"\begin{tikzpicture}"):text.index(r"\end{tikzpicture}")]

    def vertices(pattern):
        return {tuple(map(int, p.split("/"))) for p in re.search(pattern, text).group(1).split(",")}

    white = vertices(r"foreach \\i/\\j in \{([^}]*)\} \\draw\[fill=white\]")
    black = vertices(r"foreach \\i/\\j in \{([^}]*)\} \\fill")
    labels = dict(p.split("/") for p in re.search(r"foreach \\i/\\l in \{([^}]*)\}", text).group(1).split(","))
    thick, leaving = set(), {}
    for line in text.split("\n"):
        if "line width=1.4pt" not in line:
            continue
        for line_path in re.findall(r"\([^()]*\)(?:--\([^()]*\))+", line[line.index("]") + 1:]):
            corners = [tuple(Fraction(t) for t in p.split(",")) for p in re.findall(r"\(([^()]*)\)", line_path)]
            for p, q in zip(corners, corners[1:]):
                inner = [t for t in (p, q) if all(v in (0, 1, 2, 3) for v in t)]
                if len(inner) == 2:
                    thick.add(frozenset(tuple(map(int, t)) for t in inner))
                else:  # half an edge, which leaves the picture: remember the axis and the side
                    start = inner[0]
                    end = q if p == start else p
                    axis = 0 if end[0] != start[0] else 1
                    leaving[axis, tuple(map(int, start))] = end[axis] > 3
    for (axis, start), above in leaving.items():  # the other half is on the opposite side
        other = tuple(3 - v if k == axis else v for k, v in enumerate(start))
        require(start[axis] == (3 if above else 0) and leaving.get((axis, other)) == (not above), "half edges match")
        thick.add(frozenset((start, other)))
    return black, white, labels, thick


def false_statements(black, white, labels, thick):
    """The statements about the figure that are false for the given data, and the number of statements."""
    def bits(v):
        return labels[str(v[0])] + labels[str(v[1])]

    def adjacent(v, w):
        return sum(p != q for p, q in zip(bits(v), bits(w))) == 1

    def grid_neighbours(v, w):
        return sorted(min((a - b) % 4, (b - a) % 4) for a, b in zip(v, w)) == [0, 1]

    def degrees(vertices):
        return sorted(sum(adjacent(v, w) for w in vertices) for v in vertices)

    def larger_class():
        classes = [set(), set()]
        for v in GRID:
            F = 0 if labels[str(v[0])] == "00" or labels[str(v[1])] == "00" else 1
            classes[(bits(v).count("1") + F) % 2].add(v)
        return max(classes, key=len)

    def component(start):
        seen, todo = {start}, [start]
        while todo:
            v = todo.pop()
            for w in black - seen:
                if adjacent(v, w):
                    seen.add(w)
                    todo.append(w)
        return seen

    statements = {
        "nine black and seven white vertices":
            len(black) == 9 and len(white) == 7 and black | white == set(GRID),
        "the edges of Q^4 are the edges of the grid with opposite sides glued":
            all(adjacent(v, w) == grid_neighbours(v, w) for v in GRID for w in GRID),
        "the black vertices are the larger class":
            black == larger_class(),
        "the excess is 1/16":
            Fraction(len(black), 16) - Fraction(1, 2) == Fraction(1, 16),
        "the thick edges are the edges between black vertices":
            thick == {frozenset((v, w)) for v in black for w in black if adjacent(v, w)},
        "the black vertices induce a cycle of length eight and an isolated vertex":
            degrees(black) == [0] + [2] * 8 and sorted({len(component(v)) for v in black}) == [1, 8],
        "the white vertices induce maximum degree two":
            max(degrees(white)) == 2,
    }
    return [name for name, ok in statements.items() if not ok], len(statements)


black, white, labels, thick = read_drawing(os.path.join(os.path.dirname(os.path.abspath(__file__)), PAPER))
wrong, number = false_statements(black, white, labels, thick)
require(not wrong, *wrong)
print("Part 1: Figure 1")
print(f"  drawing in {PAPER}: {len(black)} black and {len(white)} white vertices, {len(thick)} thick edges")
print(f"  all {number} statements about the figure hold")
wrong, _ = false_statements(black - {(0, 1)} | {(0, 0)}, white - {(0, 0)} | {(0, 1)}, labels, thick)
require("the black vertices are the larger class" in wrong, "control: exchanged vertices")
print(f"  control, one black and one white vertex exchanged: FAILS as it must, {len(wrong)} of the statements are false")
wrong, _ = false_statements(black, white, labels, set(sorted(thick, key=sorted)[1:]))
require("the thick edges are the edges between black vertices" in wrong, "control: missing edge")
print(f"  control, one thick edge left out: FAILS as it must, {len(wrong)} of the statements is false")


# ---- Part 2
def pairings(points):
    if not points:
        yield []
        return
    for k in range(1, len(points)):
        for rest in pairings(points[1:k] + points[k + 1:]):
            yield [(points[0], points[k])] + rest


def crossings(pairing):
    return sum(a < c < b < d or c < a < d < b for (a, b), (c, d) in itertools.combinations(pairing, 2))


def nestings(pairing):
    return sum(a < c < d < b or c < a < b < d for (a, b), (c, d) in itertools.combinations(pairing, 2))


def exchange(pairing):
    """The pairing pi' of the proof, or None for the pairing {1,2}, {3,4}, ..."""
    for i in range(1, 2 * len(pairing), 2):
        if (i, i + 1) not in pairing:
            swap = {i: i + 1, i + 1: i}
            return sorted(tuple(sorted(swap.get(u, u) for u in pair)) for pair in pairing)
    return None


print("Part 2: Lemma 2.2")
control_fails = 0
double_factorial = 1
for j in range(1, 7):
    double_factorial *= 2 * j - 1
    total = even = fixed = other = 0
    for pairing in pairings(list(range(1, 2 * j + 1))):
        pairing.sort()
        c = crossings(pairing)
        total += 1
        even += c % 2 == 0
        other += (c + nestings(pairing)) % 2 == 0
        image = exchange(pairing)
        if image is None:
            fixed += 1
            require(c == 0, "pairing without exchange has no crossing", j)
        else:
            require(image != pairing and exchange(image) == pairing, "exchange has order two", j)
            require((crossings(image) - c) % 2 == 1, "exchange changes the parity", j)
    require(total == double_factorial and fixed == 1 and 2 * even == total + 1, "Lemma 2.2", j)
    control_fails += 2 * other != total + 1
    print(f"  j={j}: {total} pairings, {even} with an even number of crossings")
require(control_fails > 0, "control of part 2")
print(f"  control, pairs that cross or are nested: the count FAILS for {control_fails} of the 6 values of j, as it must")
print("all checks passed")
