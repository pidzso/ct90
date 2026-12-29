"""Proposition 6.1, first program: the 60 systems as linear inequalities in 0-1 variables, decided by the solver CP-SAT of OR-Tools.

For a leaper and rho there is one variable for every cell of the cubes Q_d, |d|^2 <= rho. The conditions: a cell of the set has at most two
neighbours in the set; the set meets Q_0 in the given nine-set; every cube Q_d with 0 < |d|^2 <= rho holds at least 8 cells of the set.
One nine-set is taken from each of the 12 orbits under the eight symmetries of the square. A solution found by the solver is checked.

usage: python sixty_systems_cpsat.py            the five leapers with the numbers rho of Table 3; no system has a solution
       python sixty_systems_cpsat.py control    smaller numbers rho; some systems have solutions, must end with FAIL
"""
import sys
import time
from itertools import combinations

from ortools.sat.python import cp_model

TABLE = [(2, 3, 52), (1, 4, 125), (3, 4, 260), (2, 5, 400), (1, 6, 1500)]
SMALLER = [(2, 3, 41), (1, 4, 90), (3, 4, 180), (2, 5, 260), (1, 6, 400)]
SYMMETRIES = [lambda x, y, f=f, s=s, t=t: (s * y, t * x) if f else (s * x, t * y) for f in (0, 1) for s in (1, -1) for t in (1, -1)]
# the nine-sets of the 4-cube; its vertices are the numbers 0 to 15
NINE = [frozenset(c) for c in combinations(range(16), 9) if all(sum(v ^ 1 << i in c for i in range(4)) <= 2 for v in c)]


def representatives(w):
    """one nine-set of W from each orbit; w[m] is the cell of the vertex m"""
    seen, out = set(), []
    for n in NINE:
        cells = frozenset(w[m] for m in n)
        if cells not in seen:
            out.append(cells)
            seen |= {frozenset(g(*c) for c in cells) for g in SYMMETRIES}
    return out


def solve(p, q, w, nine, centres):
    """a solution as a set of cells, or None"""
    jumps = [(s * a, t * b) for a, b in ((p, q), (q, p)) for s in (1, -1) for t in (1, -1)]
    cubes = {d: [(c[0] + d[0], c[1] + d[1]) for c in w] for d in centres}
    cells = set(w).union(*cubes.values())
    model = cp_model.CpModel()
    x = {c: model.new_bool_var("") for c in sorted(cells)}
    near = {c: [n for n in ((c[0] + a, c[1] + b) for a, b in jumps) if n in cells] for c in cells}
    for c in w:
        model.add(x[c] == (c in nine))
    for c in x:
        if len(near[c]) > 2:
            model.add(sum(x[n] for n in near[c]) <= 2).only_enforce_if(x[c])
    for d in centres:
        model.add(sum(x[c] for c in cubes[d]) >= 8)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.linearization_level = 0
    status = solver.solve(model)
    if status == cp_model.INFEASIBLE:
        return None
    assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    found = {c for c in x if solver.value(x[c])}
    assert found & set(w) == nine and all(sum(n in found for n in near[c]) <= 2 for c in found)
    assert all(sum(c in found for c in cubes[d]) >= 8 for d in centres)
    return found


total = solvable = 0
for p, q, rho in SMALLER if sys.argv[1:] == ["control"] else TABLE:
    start = time.time()
    v = [(q, p), (p, q), (-p, q), (-q, p)]
    w = [(sum(v[i][0] for i in range(4) if m >> i & 1), sum(v[i][1] for i in range(4) if m >> i & 1) - p - q) for m in range(16)]
    r = int(rho ** 0.5) + 1
    centres = [(a, b) for a in range(-r, r + 1) for b in range(-r, r + 1) if 0 < a * a + b * b <= rho]
    systems = representatives(w)
    yes = sum(solve(p, q, w, n, centres) is not None for n in systems)
    total += len(systems)
    solvable += yes
    print("leaper (%d,%d), rho %d: %d nine-sets in %d orbits, %d cubes, systems with a solution: %d (%.0f s)"
          % (p, q, rho, len(NINE), len(systems), len(centres), yes, time.time() - start), flush=True)
print("systems: %d, with a solution: %d" % (total, solvable))
ok = total == 60 and solvable == 0
print("PASS" if ok else "FAIL")
sys.exit(not ok)
