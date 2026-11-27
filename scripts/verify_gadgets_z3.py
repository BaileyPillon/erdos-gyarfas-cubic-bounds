"""Z3 CEGAR verification script for Proposition 7.1 (small vertex-gadget exclusions).

Requires z3-solver (tested with Z3 5.3.1) and local scripts/graph_tools.py.
Reproduces:
  1. No connected {4, 8}-free vertex gadget on 13 vertices has pairwise
     attachment distances at least (3, 3, 5).
  2. No C4-free vertex gadget on 15 vertices has pairwise attachment distances
     at least (3, 3, 7).
"""
from __future__ import annotations

import sys
import time
from collections import deque
from pathlib import Path
import z3

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

from graph_tools import adjacency, cycles_of_length


def check_gadget_obstruction(m: int, min_dists: tuple[int, int, int], timeout_s: float = 60.0):
    """Return ('unsat', rounds, elapsed) or ('sat', rounds, elapsed) or ('timeout', ...)."""
    t0 = time.monotonic()
    solver = z3.Solver()
    solver.set("timeout", int(timeout_s * 1000))

    edges = {(u, v): z3.Bool(f"e_{u}_{v}") for u in range(m) for v in range(u + 1, m)}

    def edge(u: int, v: int):
        return edges[(u, v)] if u < v else edges[(v, u)]

    # Degrees: attachments 0, 1, 2 have degree 2; all remaining vertices have degree 3.
    for u in range(m):
        deg = 2 if u < 3 else 3
        inc = [(edge(u, v), 1) for v in range(m) if v != u]
        solver.add(z3.PbEq(inc, deg))

    # Forbid 4-cycles: every pair of distinct vertices has at most one common neighbor.
    for u in range(m):
        for v in range(u + 1, m):
            common = []
            for w in range(m):
                if w != u and w != v:
                    c = z3.Bool(f"cn_{u}_{v}_{w}")
                    solver.add(c == z3.And(edge(u, w), edge(v, w)))
                    common.append((c, 1))
            solver.add(z3.PbLe(common, 1))

    # Lossless symmetry breaking: since pairwise attachment distances >= 3,
    # the three 2-element attachment neighborhoods are pairwise disjoint and disjoint from {0, 1, 2}.
    d01, d02, d12 = min_dists
    assert min(d01, d02, d12) >= 3 and m >= 9
    fixed_nbrs = {0: {3, 4}, 1: {5, 6}, 2: {7, 8}}
    for p, nbrs in fixed_nbrs.items():
        for v in range(m):
            if v == p:
                continue
            solver.add(edge(p, v) if v in nbrs else z3.Not(edge(p, v)))

    # Shortest-path distance lower bounds via reachability layers (sound over-approximation).
    max_d = max(d01, d02, d12) - 1
    reach = {}
    for p in range(3):
        for v in range(m):
            reach[(p, 0, v)] = z3.BoolVal(v == p)
        for k in range(1, max_d + 1):
            for v in range(m):
                r = z3.Bool(f"r_{p}_{k}_{v}")
                reach[(p, k, v)] = r
                solver.add(z3.Implies(reach[(p, k - 1, v)], r))
                for u in range(m):
                    if u != v:
                        solver.add(z3.Implies(z3.And(reach[(p, k - 1, u)], edge(u, v)), r))

    solver.add(z3.Not(reach[(0, d01 - 1, 1)]))
    solver.add(z3.Not(reach[(0, d02 - 1, 2)]))
    solver.add(z3.Not(reach[(1, d12 - 1, 2)]))

    rounds = 0
    while time.monotonic() - t0 < timeout_s:
        rounds += 1
        res = solver.check()
        elapsed = time.monotonic() - t0
        if res == z3.unsat:
            return "unsat", rounds, elapsed
        if res != z3.sat:
            return "timeout", rounds, elapsed

        model = solver.model()
        ed = [(u, v) for (u, v), var in edges.items() if z3.is_true(model.eval(var))]
        adj = adjacency(m, ed)

        blocked = 0
        for cyc in cycles_of_length(adj, 8, limit=80):
            solver.add(z3.Or([z3.Not(edge(cyc[i], cyc[(i + 1) % 8])) for i in range(8)]))
            blocked += 1
        if blocked > 0:
            continue

        # Check connectivity.
        seen = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        if len(seen) < m:
            comp = sorted(seen)
            cut = [edge(u, v) for u in comp for v in range(m) if v not in seen]
            solver.add(z3.Or(cut))
            continue

        return "sat", rounds, elapsed

    return "timeout", rounds, time.monotonic() - t0


def main():
    cases = [
        (13, (3, 3, 5)),
        (15, (3, 3, 7)),
    ]
    for m, dists in cases:
        status, rounds, elapsed = check_gadget_obstruction(m, dists)
        print(f"[z3] m={m}, d>={dists}: {status} in {rounds} rounds ({elapsed:.2f}s)", flush=True)
        assert status == "unsat", f"Expected unsat for m={m}, d>={dists}, got {status}"
    print("Proposition 7.1 obstructions verified.", flush=True)


if __name__ == "__main__":
    main()
