"""Proposition 6.1, second program: the 60 systems as propositional clauses, decided by the satisfiability solver CaDiCaL 1.5.3 (PySAT).

There is one variable for every cell of the cubes Q_d, |d|^2 <= rho. A cell and three of its neighbours are never all in the set. "At least
8 of the 16 cells of a cube are in the set" is written with a counter of the missing cells in unary notation. The nine-sets are found
among the subsets of the 16 cells of W, and one is taken from each orbit under the symmetries of the square. A solution is checked.

usage: python sixty_systems_sat.py            the five leapers with the numbers rho of Table 3; no system has a solution
       python sixty_systems_sat.py control    smaller numbers rho; some systems have solutions, must end with FAIL
"""
import sys
import time
from itertools import combinations, product

from pysat.solvers import Solver

RUNS = {"table": [(2, 3, 52), (1, 4, 125), (3, 4, 260), (2, 5, 400), (1, 6, 1500)],
        "control": [(2, 3, 41), (1, 4, 90), (3, 4, 180), (2, 5, 260), (1, 6, 400)]}


class Leaper:
    def __init__(self, p, q):
        self.moves = [(a, b) for a in range(-q, q + 1) for b in range(-q, q + 1) if {abs(a), abs(b)} == {p, q}]
        self.cube = sorted((e[0] * p + e[1] * q - e[2] * p - e[3] * q, e[0] * q + e[1] * p + e[2] * q + e[3] * p - p - q)
                           for e in product((0, 1), repeat=4))
        number = {c: i for i, c in enumerate(self.cube)}
        near = [sum(1 << number[n] for n in self.around(c) if n in number) for c in self.cube]
        nine = [frozenset(self.cube[i] for i in range(16) if s >> i & 1) for s in range(1 << 16)
                if s.bit_count() == 9 and all(not s >> i & 1 or (s & near[i]).bit_count() <= 2 for i in range(16))]
        self.count = len(nine)
        orbits = {}
        for n in nine:
            images = [frozenset(f) for a, b in ((1, 1), (1, -1), (-1, 1), (-1, -1))
                      for f in ([(a * x, b * y) for x, y in n], [(a * y, b * x) for x, y in n])]
            orbits.setdefault(min(tuple(sorted(i)) for i in images), n)
        self.systems = list(orbits.values())

    def around(self, c):
        return [(c[0] + a, c[1] + b) for a, b in self.moves]

    def at(self, d):
        return [(c[0] + d[0], c[1] + d[1]) for c in self.cube]


def solvable(leaper, nine, centres):
    cells = sorted(set(leaper.cube).union(*(leaper.at(d) for d in centres)))
    var = {c: i + 1 for i, c in enumerate(cells)}
    top = len(cells)
    solver = Solver(name="cadical153")
    for c in leaper.cube:
        solver.add_clause([var[c] if c in nine else -var[c]])
    for c in cells:
        for three in combinations([n for n in leaper.around(c) if n in var], 3):
            solver.add_clause([-var[c]] + [-var[n] for n in three])
    for d in centres:
        before = []  # before[j]: more than j of the cells seen so far are missing
        for i, c in enumerate(leaper.at(d)):
            now = list(range(top + 1, top + 1 + min(i + 1, 9)))
            top += len(now)
            for j in range(len(now)):
                if j < len(before):
                    solver.add_clause([-before[j], now[j]])
                if j == 0:
                    solver.add_clause([var[c], now[0]])
                elif j - 1 < len(before):
                    solver.add_clause([var[c], -before[j - 1], now[j]])
            if len(now) == 9:
                solver.add_clause([-now[8]])
            before = now
    answer = solver.solve()
    if answer:
        model = solver.get_model()
        found = {c for c in cells if model[var[c] - 1] > 0}
        assert found & set(leaper.cube) == nine and all(sum(n in found for n in leaper.around(c)) <= 2 for c in found)
        assert all(sum(c in found for c in leaper.at(d)) >= 8 for d in centres)
    solver.delete()
    return answer


total = yes = 0
for p, q, rho in RUNS["control" if sys.argv[1:] == ["control"] else "table"]:
    start = time.time()
    leaper = Leaper(p, q)
    r = int(rho ** 0.5) + 1
    centres = [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1) if 0 < a * a + b * b <= rho]
    answers = [solvable(leaper, n, centres) for n in leaper.systems]
    total += len(answers)
    yes += sum(answers)
    print("leaper (%d,%d), rho %d: %d nine-sets in %d orbits, %d cubes, systems with a solution: %d (%.0f s)"
          % (p, q, rho, leaper.count, len(answers), len(centres), sum(answers), time.time() - start), flush=True)
print("systems: %d, with a solution: %d" % (total, yes))
ok = total == 60 and yes == 0
print("PASS" if ok else "FAIL")
sys.exit(not ok)
