"""Mutation tests: writes copies of the Lean files with one sign or constant changed.

usage: python mutate.py FOLDER
Every copy must fail to compile.
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MUTANTS = [
    # the signed matrix without its signs
    ("M1", "Trace.lean",
     "  \u220f k \u2208 univ.filter (fun k => k < i), if x k then -1 else 1",
     "  \u220f k \u2208 univ.filter (fun k => k < i), if x k then 1 else 1"),
    # the bound of the traces with one pairing less
    ("M2", "Trace.lean",
     "S.card * ((n : \u211d) ^ j * ((((2 * j - 1).doubleFactorial : \u211d) + 1) / 2)) := by\n"
     "  unfold Matrix.trace",
     "S.card * ((n : \u211d) ^ j * ((((2 * j - 1).doubleFactorial : \u211d) - 1) / 2)) := by\n"
     "  unfold Matrix.trace"),
    # the signed matrix without its signs, in the localisation
    ("M3", "Localisation.lean",
     "  \u220f k \u2208 univ.filter (fun k => k < i), if x k then -1 else 1",
     "  \u220f k \u2208 univ.filter (fun k => k < i), if x k then 1 else 1"),
    # the exact construction with a larger excess
    ("M4", "Construction.lean",
     "(S.card : \u211d) / 2 ^ (m * K) - 1 / 2 = 1 / (2 * m : \u211d) ^ m",
     "(S.card : \u211d) / 2 ^ (m * K) - 1 / 2 = 1 / (m : \u211d) ^ m"),
]


def main():
    out = sys.argv[1]
    for name, src, old, new in MUTANTS:
        with open(os.path.join(HERE, src), encoding="utf-8") as f:
            text = f.read()
        if text.count(old) != 1:
            print(name, src, "pattern found", text.count(old), "times: FAILED")
            continue
        path = os.path.join(out, name + ".lean")
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text.replace(old, new))
        print(name, src, "written")


if __name__ == "__main__":
    main()
