# Mutation tests: writes changed copies of the Lean files; none of them may compile.
# usage: python mutate.py <existing output folder>      (reads the .lean files next to this folder)
import os
import sys

here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
out = sys.argv[1]
MUT = [
    # one residue changed: 25 becomes 24
    ("Grid3.lean", "MutGrid3.lean", "19, 20, 22, 25}", "19, 20, 22, 24}"),
    # the box condition weakened from 4 to 3
    ("Leaper.lean", "MutLeaper1.lean", "theorem cell_zero {p q : \u2124} (hp : 4 \u2264 p)", "theorem cell_zero {p q : \u2124} (hp : 3 \u2264 p)"),
    # one cell more in a period
    ("Leaper.lean", "MutLeaper2.lean", "Finset (\u2124 \u00d7 \u2124)) : Set (\u2124 \u00d7 \u2124)) \u2229 leaperSet 4 5).ncard = 801", "Finset (\u2124 \u00d7 \u2124)) : Set (\u2124 \u00d7 \u2124)) \u2229 leaperSet 4 5).ncard = 802"),
    # row 1: another source for the first cell that is empty by (ii)
    ("Knight.lean", "MutKnight1.lean", "((1, 1), (3, 0))", "((1, 1), (1, 0))"),
    # row 2: another sending centre
    ("Knight.lean", "MutKnight2.lean", "{ a := (2, 0), h := (3, 0), t := (0, 1)", "{ a := (1, 0), h := (3, 0), t := (0, 1)"),
    # the bound of the knight with M + 5 in place of M + 6
    ("Knight.lean", "MutKnight3.lean", "    2 * P.card \u2264 (M + 6) * (N + 6) := by", "    2 * P.card \u2264 (M + 5) * (N + 6) := by"),
    # one residue of the boxes changed: 23 becomes 22
    ("Four.lean", "MutFour1.lean", "{0, 1, 4, 5, 6, 18, 19, 20, 23}", "{0, 1, 4, 5, 6, 18, 19, 20, 22}"),
    # the condition 1 <= lambda weakened to 0 <= lambda in the first bound for the density
    ("Four.lean", "MutFour2.lean", "(hl : 1 \u2264 lam) (h3 : \u03bd \u2264 lam * \u03b5)", "(hl : 0 \u2264 lam) (h3 : \u03bd \u2264 lam * \u03b5)"),
]
for src, dst, old, new in MUT:
    text = open(os.path.join(here, src), encoding="utf-8").read()
    assert old in text, (src, old)
    with open(os.path.join(out, dst), "w", encoding="utf-8", newline="\n") as f:
        f.write(text.replace(old, new, 1))
    print("written:", dst)
