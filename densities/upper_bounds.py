"""The numbers of Table 3 (Proposition 6.2) and the decimals of the bounds in Section 1 and Remark 7.3, in exact fractions.

The program reads Table 3 from ct90-densities.tex. For each row it lists the set Omega = D + W, where D is the set of the d with
0 < |d|^2 <= rho, and recomputes |Omega|, lambda, the bound (66 lambda - 8)/(131 lambda - 15) and its printed decimals, which are cut off
and not rounded.

usage: python upper_bounds.py            the checks
       python upper_bounds.py control    rho is replaced by rho + 20 after reading; must end with FAIL
"""
import itertools
import re
import sys
from fractions import Fraction


def digits(x, n):
    """the decimals of x, cut off after n places"""
    return "0." + str(x.numerator * 10 ** n // x.denominator).zfill(n)


TEX = open("ct90-densities.tex", encoding="utf-8").read()
limit = Fraction(66, 131)
ok = True
count = 0
for m in re.finditer(r"\$\((\d),(\d)\)\$&\$(\d+)\$&\$(\d+)\$&\$(\d+)\$&\$(\d+)/(\d+)\$&\$=([\d.]+)", TEX):
    p, q, rho, size, factor, a, b = map(int, m.groups()[:7])
    if sys.argv[1:] == ["control"]:
        rho += 20
    v = [(p, q), (q, p), (-p, q), (-q, p)]
    w = [(sum(e[i] * v[i][0] for i in range(4)), sum(e[i] * v[i][1] for i in range(4)) - p - q) for e in itertools.product((0, 1), repeat=4)]
    r = int(rho ** 0.5) + 1
    d = [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1) if 0 < x * x + y * y <= rho]
    omega = {(x + s, y + t) for x, y in d for s, t in w}
    lam = len(omega) // 8
    theta = Fraction(4 * (lam - 1), 33 * lam - 4)  # as in the proof of Lemma 4.2
    bound = Fraction(66 * lam - 8, 131 * lam - 15)
    good = (len(omega), lam, bound) == (size, factor, Fraction(a, b)) and bound == 8 / (16 - theta) < limit and digits(bound, len(m[8]) - 2) == m[8]
    ok &= good
    count += 1
    print("leaper (%d,%d): rho %d, |Omega| %d, lambda %d, bound %s = %s..., below 66/131: %s" % (p, q, rho, len(omega), lam, bound, digits(bound, 7), "ok" if good else "WRONG"))
ok &= count == 5
print("66/131 =", digits(limit, 7), " 289/576 =", digits(Fraction(289, 576), 5), " 649/1296 =", digits(Fraction(649, 1296), 5),
      " 20/39 =", digits(Fraction(20, 39), 5), " 35/67 =", digits(Fraction(35, 67), 5))
ok &= Fraction(1, 2) + Fraction(1, 24 ** 2) == Fraction(289, 576) and Fraction(110, 216) < Fraction(14, 27) < Fraction(35, 67) < Fraction(36, 67)
print("PASS" if ok else "FAIL")
sys.exit(not ok)
