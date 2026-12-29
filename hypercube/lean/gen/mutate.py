"""Mutation tests: writes copies of the Lean files with one sign or constant changed.

usage: python mutate.py FOLDER
Every copy must fail to compile; the script writes the copies and does not run Lean.
It ends with exit status 1 if a pattern is not found exactly once.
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
    # Theorem A(a) with 96 in place of 48
    ("M5", "Localisation.lean",
     "(48 * J : \u211d) ^ (-(J : \u211d) / 2) := by\n  have hJN",
     "(96 * J : \u211d) ^ (-(J : \u211d) / 2) := by\n  have hJN"),
    # the upper bound on the order with the constant 1/64 in place of 1/128
    ("M6", "Localisation.lean",
     "(-((N : \u211d) / n) / 128) := by\n  have hn0",
     "(-((N : \u211d) / n) / 64) := by\n  have hn0"),
    # the lower bound on the order with the constant 1/2 in place of 15/2
    ("M7", "Construction.lean",
     "(-(15 / 2) * ((N : \u211d) / n)) \u2264 (S.card : \u211d)",
     "(-(1 / 2) * ((N : \u211d) / n)) \u2264 (S.card : \u211d)"),
    # Lemma 2.2 with the sum of the signs equal to 0
    ("M8", "Pairings.lean",
     "(-1 : \u2124) ^ cross \u03c0 = 1 := by",
     "(-1 : \u2124) ^ cross \u03c0 = 0 := by"),
]


def main():
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    missing = 0
    for name, src, old, new in MUTANTS:
        with open(os.path.join(HERE, src), encoding="utf-8") as f:
            text = f.read()
        if text.count(old) != 1:
            print(name, src, "pattern found", text.count(old), "times: FAILED")
            missing += 1
            continue
        path = os.path.join(out, name + ".lean")
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text.replace(old, new))
        print(name, src, "written")
    sys.exit(1 if missing else 0)


if __name__ == "__main__":
    main()
