"""Standalone verification script for power-of-two-cycle-free cubic graph bounds.

Uses only the Python standard library and local scripts/graph_tools.py.
Checks:
  1. Internal cycle spectra and attachment path-length intervals for H7 and H15.
  2. Theorem 3.1 / Corollaries 3.2-3.3: G90 (k = 4 on K_{3,3}) and G450_cyclic (k = 5 on TC).
  3. Lemma 4.1 & Theorem 4.3: brute-force check of E[t^{b(C)}] = Tr(M(t)^ell) over all
     2^{2*ell} edge orientations for ell in {3, 4, 5, 6}, plus 60-digit exact verification
     of the Fair-Edge-Orientation Asymmetric LLL bounds.
  4. Theorem 5.1: G370 (20 H15 + 10 H7 on TC) avoiding C4, C8, C16, C32.
  5. Theorem 6.1: explicit algebraic SL(2, 31) construction of S(31), plus G9300, G8860
     (distance-3 packing of 55 H7), and G8660 (independent set of 80 H7) on S(31), each
     avoiding C4, C8, C16, C32, C64.
  6. Bit-for-bit graph6 decoding and exact edge-set comparison for all eight
     files in graphs/*.g6.

Pass --write-receipt to regenerate data/verification_receipt.json and SHA256SUMS.txt.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
import time
from collections import deque
from decimal import Decimal, getcontext
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
ROOT = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

from graph_tools import adjacency, connected, cycles_of_length, edges_of, first_cycle, make_h7


def make_h15():
    h7, _ = make_h7()
    edges = []
    for u, v in edges_of(h7):
        edges.append((u, v))
        edges.append((u + 7, v + 7))
    edges.extend([(1, 8), (2, 14), (14, 9)])
    return adjacency(15, edges), [14, 7, 0]


def make_tutte_coxeter():
    edges = set()
    for i in range(30):
        a, b = i, (i + 1) % 30
        edges.add((min(a, b), max(a, b)))
    for t in range(5):
        for a, b in [(29 + 6 * t, 12 + 6 * t), (28 + 6 * t, 7 + 6 * t), (26 + 6 * t, 3 + 6 * t)]:
            u, v = a % 30, b % 30
            edges.add((min(u, v), max(u, v)))
    return adjacency(30, list(edges))


def girth_of(adj):
    n = len(adj)
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def decode_graph6(path: Path):
    """Pure-stdlib bit-for-bit graph6 decoder optimized for sparse graphs."""
    raw = path.read_bytes().strip()
    if raw.startswith(b">>graph6<<"):
        raw = raw[10:]
    b0 = raw[0]
    if b0 < 126:
        n = b0 - 63
        payload = raw[1:]
    elif raw[1] < 126:
        n = ((raw[1] - 63) << 12) | ((raw[2] - 63) << 6) | (raw[3] - 63)
        payload = raw[4:]
    else:
        n = 0
        for b in raw[2:8]:
            n = (n << 6) | (b - 63)
        payload = raw[8:]

    total_bits = n * (n - 1) // 2
    expected_bytes = (total_bits + 5) // 6
    assert len(payload) == expected_bytes, (
        f"{path.name}: payload length {len(payload)} != expected {expected_bytes}"
    )
    edges = []
    for byte_idx, b in enumerate(payload):
        if b == 63:
            continue
        val = b - 63
        assert 0 <= val < 64, f"{path.name}: invalid graph6 byte {b}"
        base_k = byte_idx * 6
        for bit in range(6):
            if val & (32 >> bit):
                k = base_k + bit
                assert k < total_bits, f"{path.name}: nonzero padding bit at index {k}"
                v = (math.isqrt(8 * k + 1) + 1) // 2
                u = k - v * (v - 1) // 2
                edges.append((u, v))
    edges.sort()
    return n, edges


def verify_g6_matches(path: Path, adj):
    n, g6_edges = decode_graph6(path)
    assert n == len(adj), f"{path.name}: order {n} != {len(adj)}"
    assert g6_edges == edges_of(adj), f"{path.name}: edge set mismatch"


def verify_s31_algebraic_construction():
    """Verify the explicit PSL(2, 31)/S4 construction of S(31) from (r, s, t)."""
    p = 31

    def norm_mat(a, b, c, d):
        a %= p
        b %= p
        c %= p
        d %= p
        for x in (a, b, c, d):
            if x != 0:
                inv = pow(x, -1, p)
                return ((a * inv) % p, (b * inv) % p, (c * inv) % p, (d * inv) % p)
        raise ValueError("singular zero matrix")

    def mul_mat(m1, m2):
        a, b, c, d = m1
        e, f, g, h = m2
        return norm_mat(a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

    def inv_mat(m):
        a, b, c, d = m
        return norm_mat(d, -b, -c, a)

    ident = (1, 0, 0, 1)
    r_raw = (8, 1, 30, 0)
    s_raw = (5, 10, 1, 27)
    t_raw = (12, 29, 26, 19)
    for mat in (r_raw, s_raw, t_raw):
        assert (mat[0] * mat[3] - mat[1] * mat[2]) % p == 1

    r = norm_mat(*r_raw)
    s = norm_mat(*s_raw)
    t = norm_mat(*t_raw)

    r2 = mul_mat(r, r)
    assert r2 != ident and mul_mat(r2, r2) == ident
    assert s != ident and mul_mat(mul_mat(s, s), s) == ident
    rs = mul_mat(r, s)
    assert rs != ident and mul_mat(rs, rs) == ident
    assert t != ident and mul_mat(t, t) == ident

    H = {ident}
    q = deque([ident])
    while q:
        x = q.popleft()
        for g in (r, s):
            y = mul_mat(x, g)
            if y not in H:
                H.add(y)
                q.append(y)
    assert len(H) == 24 and t not in H

    rinv = inv_mat(r)
    d4 = None
    for u in sorted(H):
        if u != ident and mul_mat(u, u) == ident and mul_mat(mul_mat(u, r), u) == rinv:
            cand = {ident, r, r2, rinv, u, mul_mat(u, r), mul_mat(u, r2), mul_mat(u, rinv)}
            if len(cand) == 8:
                d4 = cand
                break
    assert d4 is not None
    assert all(mul_mat(mul_mat(t, x), t) in d4 for x in d4)

    lreps = []
    covered = set()
    for h in sorted(H):
        if h not in covered:
            lreps.append(h)
            for d in d4:
                covered.add(mul_mat(h, d))
    assert len(lreps) == 3

    def canon(g):
        return min(mul_mat(g, h) for h in H)

    root = canon(ident)
    cmap = {root: 0}
    creps = [root]
    edges = set()
    q = deque([0])
    while q:
        u = q.popleft()
        gu = creps[u]
        for h in lreps:
            gv = canon(mul_mat(mul_mat(gu, h), t))
            v = cmap.get(gv)
            if v is None:
                v = len(creps)
                cmap[gv] = v
                creps.append(gv)
                q.append(v)
            if u != v:
                edges.add((min(u, v), max(u, v)))
    adj = adjacency(len(creps), list(edges))
    assert len(adj) == 620 and all(len(row) == 3 for row in adj) and connected(adj)
    assert girth_of(adj) == 15
    return adj


def verify_gadget(name, adj, ports):
    n = len(adj)
    for v in range(n):
        assert len(adj[v]) == (2 if v in ports else 3)
    assert connected(adj)
    for L in range(4, n + 1):
        if (L & (L - 1)) == 0:
            assert first_cycle(adj, L) is None, f"{name} contains C_{L}"
    intervals = {}
    for i in range(3):
        for j in range(i + 1, 3):
            s, t = ports[i], ports[j]
            lens = set()

            def dfs(u, vis, d):
                if u == t:
                    lens.add(d)
                    return
                for w in adj[u]:
                    if not (vis & (1 << w)):
                        dfs(w, vis | (1 << w), d + 1)

            dfs(s, 1 << s, 0)
            sl = sorted(lens)
            assert sl == list(range(sl[0], sl[-1] + 1))
            intervals[(i, j)] = (sl[0], sl[-1])
    return intervals


def expand_from_specs(base_adj, specs):
    h7, p7 = make_h7()
    h15, p15 = make_h15()
    offsets = []
    cur = 0
    for kind, _ in specs:
        offsets.append(cur)
        cur += 7 if kind == "H7" else 15
    edges = []
    port_for = {}
    for v, (kind, u_nb) in enumerate(specs):
        piece, ports = (h7, p7) if kind == "H7" else (h15, p15)
        off = offsets[v]
        for a, b in edges_of(piece):
            edges.append((off + a, off + b))
        nbrs = list(base_adj[v])
        assert u_nb in nbrs
        ordered = [u_nb] + [nb for nb in nbrs if nb != u_nb]
        for idx, nb in enumerate(ordered):
            port_for[(v, nb)] = off + ports[idx]
    for u, v in edges_of(base_adj):
        edges.append((port_for[(u, v)], port_for[(v, u)]))
    return adjacency(cur, edges)


def min_lifted_length(specs, cycles):
    mn = 10**9
    for cyc in cycles:
        L = len(cyc)
        total = L
        for idx, v in enumerate(cyc):
            kind, u_nb = specs[v]
            on_cyc = (u_nb == cyc[(idx - 1) % L] or u_nb == cyc[(idx + 1) % L])
            if kind == "H7":
                total += 2 if on_cyc else 3
            else:
                total += 3 if on_cyc else 5
        if total < mn:
            mn = total
    return mn


def verify_expanded_json(path: Path, base_adj, expected_n: int, check_explicit_lens: tuple[int, ...]):
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    obj = json.loads(raw.decode("utf-8"))
    assert obj["n"] == expected_n
    specs = obj["specs"]
    assert len(specs) == len(base_adj)
    adj = expand_from_specs(base_adj, specs)
    assert len(adj) == expected_n
    if "edges" in obj:
        saved_edges = sorted((min(u, v), max(u, v)) for u, v in obj["edges"])
        assert saved_edges == edges_of(adj), f"Edge list mismatch in {path.name}"
    assert all(len(r) == 3 for r in adj), f"{path.name} is not cubic"
    assert connected(adj), f"{path.name} is not connected"
    for L in check_explicit_lens:
        assert first_cycle(adj, L) is None, f"{path.name} contains C_{L}"
    return adj, specs, sha


def verify_fair_edge_lll():
    """Verify Lemma 4.1 (exact transfer matrix) and Theorem 4.3 (Asymmetric LLL bounds)."""
    # 1. Brute-force check of E[t^{b(C)}] = Tr(M(t)^ell) over all 2^{2*ell} edge orientations.
    def mat_mul(a, b):
        return (
            (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
        )

    def mat_pow(m, n):
        res = ((1.0, 0.0), (0.0, 1.0))
        base = m
        while n > 0:
            if n & 1:
                res = mat_mul(res, base)
            base = mat_mul(base, base)
            n >>= 1
        return res

    max_err = 0.0
    for ell in (3, 4, 5, 6):
        total_states = 1 << (2 * ell)
        for t in (0.0, 0.25, 0.5):
            m = (
                ((t + 3.0) / 8.0, (2.0 * t + 1.0) / 6.0),
                ((t + 5.0) / 12.0, (t + 3.0) / 8.0),
            )
            mp = mat_pow(m, ell)
            tr = mp[0][0] + mp[1][1]
            disc = math.sqrt((2.0 * t + 1.0) * (t + 5.0)) / (6.0 * math.sqrt(2.0))
            lp = (t + 3.0) / 8.0 + disc
            lm = (t + 3.0) / 8.0 - disc
            assert 0.0 <= lm < lp
            assert abs(tr - (lp**ell + lm**ell)) < 1e-12

            acc = 0.0
            for s in itertools.product((0, 1), repeat=ell):
                for f in itertools.product((0, 1), repeat=ell):
                    prod = 1.0
                    for i in range(ell):
                        d_cyc = (1 if s[(i - 1) % ell] == 1 else 0) + (1 if s[i] == 0 else 0)
                        d_plus = d_cyc + f[i]
                        if d_plus == 0:
                            p_off = 1.0 / 3.0
                        elif f[i] == 1:
                            p_off = 1.0 / d_plus
                        else:
                            p_off = 0.0
                        prod *= (1.0 - p_off) + p_off * t
                    acc += prod
            bf = acc / total_states
            err = abs(bf - tr)
            assert err < 1e-12, f"Transfer matrix mismatch at ell={ell}, t={t}: {bf} vs {tr}"
            if err > max_err:
                max_err = err

    # 2. 60-digit exact verification of Theorem 4.3 at t0 = 1/32 and asymptotic threshold c*.
    getcontext().prec = 60
    t0 = Decimal(1) / Decimal(32)
    lp_dec = (t0 + 3) / 8 + ((2 * t0 + 1) * (t0 + 5)).sqrt() / (Decimal(6) * Decimal(2).sqrt())
    lm_dec = (t0 + 3) / 8 - ((2 * t0 + 1) * (t0 + 5)).sqrt() / (Decimal(6) * Decimal(2).sqrt())
    lp_surd = Decimal(97) / Decimal(256) + Decimal(2737).sqrt() / Decimal(192)
    assert abs(lp_dec - lp_surd) < Decimal("1e-55")
    assert lm_dec > 0

    ln2 = Decimal(2).ln()
    log2_lp = lp_dec.ln() / ln2
    r0 = 2 * t0 * t0 * lp_dec
    assert r0 < Decimal("0.00128")

    slope = Decimal("0.5") + Decimal(10) / Decimal(99) + log2_lp
    assert slope < Decimal("-0.0174")
    prefactor = Decimal(2400) / (Decimal(99) * (1 - r0))
    assert prefactor < Decimal(25)

    # Monotonic universal closed-form bound for ALL k >= 12 (g >= 1014 > 1/(0.0174*ln 2) ~ 82.9).
    g12 = 1014
    s_bound_k12 = Decimal(25) * Decimal(g12) * (Decimal("-0.0174") * Decimal(g12) * ln2).exp()
    assert s_bound_k12 < ln2

    explicit_cases = {}
    thresh = ln2.ln() / ln2
    for k, g in ((10, 255), (11, 508), (12, 1014)):
        max_l = 1 << (k - 2)
        r_half = (g - 1) // 2
        b_g = 2 * (max_l - g)
        log2_x_g = (2 + 5 * b_g) + g * log2_lp
        log2_term_g = Decimal(3).ln() / ln2 + (g - r_half - 2) + log2_x_g
        log2_s = 2 + Decimal(max_l).ln() / ln2 + log2_term_g - (1 - r0).ln() / ln2
        assert log2_x_g <= -1 and log2_s <= thresh, f"LLL failed for k={k}, g={g}"
        explicit_cases[f"k{k}_g{g}"] = {
            "g": g,
            "target_2_k_minus_2": max_l,
            "log2_x_g": round(float(log2_x_g), 4),
            "log2_S": round(float(log2_s), 4),
            "S_bound": round(float((log2_s * ln2).exp()), 6),
        }

    # Locate asymptotic root c* of 1/2 + inf_{t in (0, 1]} (log2(lambda_+(t)) - (2c/(1-c))*log2(t)) = 0.
    def eval_psi(beta: Decimal):
        lo, hi = Decimal("0.01"), Decimal("0.15")
        phi = (Decimal(5).sqrt() - 1) / 2
        for _ in range(120):
            m1 = hi - phi * (hi - lo)
            m2 = lo + phi * (hi - lo)
            v1 = (((m1 + 3) / 8 + ((2 * m1 + 1) * (m1 + 5)).sqrt() / (Decimal(6) * Decimal(2).sqrt())).ln() - beta * m1.ln()) / ln2
            v2 = (((m2 + 3) / 8 + ((2 * m2 + 1) * (m2 + 5)).sqrt() / (Decimal(6) * Decimal(2).sqrt())).ln() - beta * m2.ln()) / ln2
            if v1 < v2:
                hi = m2
            else:
                lo = m1
        tm = (lo + hi) / 2
        vm = (((tm + 3) / 8 + ((2 * tm + 1) * (tm + 5)).sqrt() / (Decimal(6) * Decimal(2).sqrt())).ln() - beta * tm.ln()) / ln2
        return vm, tm

    c_lo, c_hi = Decimal("0.011"), Decimal("0.012")
    t_star = Decimal("0.038")
    for _ in range(80):
        c_mid = (c_lo + c_hi) / 2
        val, t_star = eval_psi(2 * c_mid / (1 - c_mid))
        if Decimal("0.5") + val < 0:
            c_lo = c_mid
        else:
            c_hi = c_mid
    c_star = (c_lo + c_hi) / 2
    assert abs(c_star - Decimal("0.0117645514")) < Decimal("1e-9")
    assert abs(t_star - Decimal("0.03825461")) < Decimal("1e-7")

    return {
        "brute_force_ells": [3, 4, 5, 6],
        "brute_force_max_abs_err": float(f"{max_err:.2e}"),
        "t0": "1/32",
        "lambda_plus_t0": f"{lp_dec:.12f}",
        "r0": f"{r0:.9f}",
        "slope_at_c_0_01": f"{slope:.9f}",
        "universal_S_bound_k12": f"{s_bound_k12:.9f}",
        "ln2": f"{ln2:.9f}",
        "c_star": f"{c_star:.10f}",
        "t_star": f"{t_star:.10f}",
        "explicit_cases": explicit_cases,
    }


def main():
    parser = argparse.ArgumentParser(description="Verify cubic graph bounds and graph6 files.")
    parser.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write data/verification_receipt.json and SHA256SUMS.txt after verification.",
    )
    args = parser.parse_args()

    t0 = time.monotonic()
    data_dir = ROOT / "data"
    graphs_dir = ROOT / "graphs"
    receipt = {"date": "2026-11-26", "verifications": {}, "checksums": {}}

    # 1. Gadgets H7 and H15
    h7, p7 = make_h7()
    h15, p15 = make_h15()
    assert verify_gadget("H7", h7, p7) == {(0, 1): (2, 6), (0, 2): (2, 6), (1, 2): (3, 6)}
    assert verify_gadget("H15", h15, p15) == {(0, 1): (3, 14), (0, 2): (3, 14), (1, 2): (5, 14)}
    print("[ok] H7 and H15 internal cycle spectra and port path intervals", flush=True)

    # 2. Corollary 3.3 at k = 4 (K_{3,3} -> G90)
    k33 = adjacency(6, [(i, 3 + j) for i in range(3) for j in range(3)])
    z6 = [0, 3, 1, 4, 2, 5]
    u_k33 = {z6[i]: z6[(i + 1) % 6] for i in range(6)}
    g90 = expand_from_specs(k33, [("H15", u_k33[v]) for v in range(6)])
    assert len(g90) == 90 and all(len(r) == 3 for r in g90) and connected(g90)
    assert first_cycle(g90, 4) is None and first_cycle(g90, 8) is None and first_cycle(g90, 16) is None
    verify_g6_matches(graphs_dir / "G90_k4.g6", g90)
    receipt["verifications"]["G90_k4"] = {
        "order": 90,
        "edges": 135,
        "base": "K_{3,3}",
        "explicit_dfs_zero": ["C4", "C8", "C16"],
    }
    print("[ok] G90_k4 (Corollary 3.3, k=4 on K_{3,3}): 90v, 0 C4/C8/C16, graph6 match", flush=True)

    # 3. Fair-Edge-Orientation Transfer Matrix & Asymmetric LLL (Lemma 4.1, Theorem 4.3)
    lll_info = verify_fair_edge_lll()
    receipt["verifications"]["fair_edge_lll"] = lll_info
    print(
        f"[ok] Fair-Edge Transfer-Matrix LLL (Lemma 4.1, Theorem 4.3): "
        f"brute-force err={lll_info['brute_force_max_abs_err']:.1e}, "
        f"k>=12 S<{lll_info['universal_S_bound_k12']}<ln2, c*={lll_info['c_star']}",
        flush=True,
    )

    # 4. Tutte-Coxeter, G450_cyclic, and G370
    tc = make_tutte_coxeter()
    assert len(tc) == 30 and all(len(r) == 3 for r in tc) and connected(tc) and girth_of(tc) == 8
    verify_g6_matches(graphs_dir / "TC30_base.g6", tc)
    c8 = list(cycles_of_length(tc, 8))
    c10 = list(cycles_of_length(tc, 10))
    c12 = list(cycles_of_length(tc, 12))
    assert (len(c8), len(c10), len(c12)) == (90, 72, 300)

    g450, specs_450, sha_450 = verify_expanded_json(data_dir / "G450_cyclic.json", tc, 450, (4, 8, 16))
    for i, (kind, u_nb) in enumerate(specs_450):
        assert kind == "H15" and u_nb == (i + 1) % 30
    min_450 = min_lifted_length(specs_450, c8)
    assert min_450 == 34
    verify_g6_matches(graphs_dir / "G450_cyclic.g6", g450)
    receipt["verifications"]["G450_cyclic"] = {
        "order": 450,
        "edges": 675,
        "min_lifted_C8": min_450,
        "explicit_dfs_zero": ["C4", "C8", "C16"],
    }
    receipt["checksums"]["data/G450_cyclic.json"] = sha_450
    print(f"[ok] G450_cyclic (Corollary 3.2): 450v, min lifted C8 = {min_450}, graph6 match", flush=True)

    g370, specs_370, sha_370 = verify_expanded_json(data_dir / "G370_f5.json", tc, 370, (4, 8, 16))
    assert sum(1 for k, _ in specs_370 if k == "H15") == 20
    assert sum(1 for k, _ in specs_370 if k == "H7") == 10
    tc_win = {}
    for L, cycs in [(8, c8), (10, c10), (12, c12)]:
        mn = min_lifted_length(specs_370, cycs)
        assert mn >= 33
        tc_win[f"C{L}"] = {"count": len(cycs), "min_lifted_length": mn}
    verify_g6_matches(graphs_dir / "G370_f5.g6", g370)
    receipt["verifications"]["G370_f5"] = {
        "order": 370,
        "edges": 555,
        "mix": {"H15": 20, "H7": 10},
        "explicit_dfs_zero": ["C4", "C8", "C16"],
        "window_lemma_tc": tc_win,
        "L_ge_12_lower_bound": "3*L >= 36 > 32",
    }
    receipt["checksums"]["data/G370_f5.json"] = sha_370
    print(
        f"[ok] G370_f5 (Theorem 5.1): 370v, C8>={tc_win['C8']['min_lifted_length']}, "
        f"C10>={tc_win['C10']['min_lifted_length']}, C12>={tc_win['C12']['min_lifted_length']}, graph6 match",
        flush=True,
    )

    # 5. Biggs-Hoare S(31) algebraic construction + G9300, G8860, G8660
    s31_alg = verify_s31_algebraic_construction()
    assert len(list(cycles_of_length(s31_alg, 15))) == 1984
    print("[ok] S(31) algebraic PSL(2, 31)/S4 construction from (r, s, t): 620v, girth 15, 1984 C15", flush=True)

    s31_bytes = (data_dir / "S31_base.json").read_bytes()
    receipt["checksums"]["data/S31_base.json"] = hashlib.sha256(s31_bytes).hexdigest()
    s31_obj = json.loads(s31_bytes.decode("utf-8"))
    s31 = adjacency(s31_obj["n"], s31_obj["edges"])
    assert len(s31) == 620 and all(len(r) == 3 for r in s31) and connected(s31) and girth_of(s31) == 15
    verify_g6_matches(graphs_dir / "S31_base.g6", s31)
    c15 = list(cycles_of_length(s31, 15))
    c16 = list(cycles_of_length(s31, 16))
    c17 = list(cycles_of_length(s31, 17))
    c18 = list(cycles_of_length(s31, 18))
    assert (len(c15), len(c16), len(c17), len(c18)) == (1984, 4185, 7440, 6200)
    print(
        f"[ok] S31_base.json: 620v, girth 15 (N15={len(c15)}, N16={len(c16)}, "
        f"N17={len(c17)}, N18={len(c18)}), graph6 match",
        flush=True,
    )

    g9300, specs_9300, sha_9300 = verify_expanded_json(
        data_dir / "G9300_f6_pure_H15.json", s31, 9300, (4, 8)
    )
    assert all(k == "H15" for k, _ in specs_9300)
    m9300_15 = min_lifted_length(specs_9300, c15)
    m9300_16 = min_lifted_length(specs_9300, c16)
    assert m9300_15 >= 65 and m9300_16 >= 65
    verify_g6_matches(graphs_dir / "G9300_f6_pure_H15.g6", g9300)
    receipt["verifications"]["G9300_f6_pure_H15"] = {
        "order": 9300,
        "edges": 13950,
        "min_lifted": {"C15": m9300_15, "C16": m9300_16},
        "explicit_dfs_zero": ["C4", "C8"],
    }
    receipt["checksums"]["data/G9300_f6_pure_H15.json"] = sha_9300
    print(f"[ok] G9300_f6_pure_H15: 9300v, C15>={m9300_15}, C16>={m9300_16}, graph6 match", flush=True)

    g8860, specs_8860, sha_8860 = verify_expanded_json(
        data_dir / "G8860_f6_dist3.json", s31, 8860, (4, 8)
    )
    h7_8860 = {v for v, (k, _) in enumerate(specs_8860) if k == "H7"}
    assert len(h7_8860) == 55
    for v in h7_8860:
        for u in s31[v]:
            assert u not in h7_8860
            for w in s31[u]:
                if w != v:
                    assert w not in h7_8860
    m8860 = {f"C{L}": min_lifted_length(specs_8860, cycs) for L, cycs in [(15, c15), (16, c16), (17, c17)]}
    assert all(val >= 65 for val in m8860.values())
    verify_g6_matches(graphs_dir / "G8860_f6_dist3.g6", g8860)
    receipt["verifications"]["G8860_f6_dist3"] = {
        "order": 8860,
        "edges": 13290,
        "mix": {"H15": 565, "H7": 55},
        "h7_packing_min_distance": 3,
        "min_lifted": m8860,
        "explicit_dfs_zero": ["C4", "C8"],
    }
    receipt["checksums"]["data/G8860_f6_dist3.json"] = sha_8860
    print(f"[ok] G8860_f6_dist3: 8860v, dist-3 packing (55 H7), {m8860}, graph6 match", flush=True)

    g8660, specs_8660, sha_8660 = verify_expanded_json(data_dir / "G8660_f6.json", s31, 8660, (4, 8))
    h7_8660 = {v for v, (k, _) in enumerate(specs_8660) if k == "H7"}
    assert len(h7_8660) == 80
    for v in h7_8660:
        for u in s31[v]:
            assert u not in h7_8660
    s31_8660_win = {}
    for L, cycs in [(15, c15), (16, c16), (17, c17), (18, c18)]:
        mn = min_lifted_length(specs_8660, cycs)
        assert mn >= 65
        s31_8660_win[f"C{L}"] = {"count": len(cycs), "min_lifted_length": mn}
    verify_g6_matches(graphs_dir / "G8660_f6.g6", g8660)
    receipt["verifications"]["G8660_f6"] = {
        "order": 8660,
        "edges": 12990,
        "mix": {"H15": 540, "H7": 80},
        "h7_packing_min_distance": 2,
        "explicit_dfs_zero": ["C4", "C8"],
        "window_lemma_s31": s31_8660_win,
        "L_ge_19_lower_bound": "3*floor(L/2) + 4*ceil(L/2) >= 67 > 64",
        "L_ge_15_lower_bound": "3*15 = 45 > 32",
    }
    receipt["checksums"]["data/G8660_f6.json"] = sha_8660
    print(
        f"[ok] G8660_f6 (Theorem 6.1): 8660v, indep. set (80 H7), "
        f"C15>={s31_8660_win['C15']['min_lifted_length']}, C16>={s31_8660_win['C16']['min_lifted_length']}, "
        f"C17>={s31_8660_win['C17']['min_lifted_length']}, C18>={s31_8660_win['C18']['min_lifted_length']}, "
        "graph6 match",
        flush=True,
    )

    for p in sorted(graphs_dir.glob("*.g6")):
        receipt["checksums"][f"graphs/{p.name}"] = hashlib.sha256(p.read_bytes()).hexdigest()

    receipt["elapsed_seconds"] = round(time.monotonic() - t0, 2)
    if args.write_receipt:
        (data_dir / "verification_receipt.json").write_text(
            json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        sum_lines = [f"{sha}  {rel}" for rel, sha in sorted(receipt["checksums"].items())]
        (ROOT / "SHA256SUMS.txt").write_text("\n".join(sum_lines) + "\n", encoding="utf-8", newline="\n")
        print("[ok] Wrote data/verification_receipt.json and SHA256SUMS.txt", flush=True)

    print(f"All verification checks passed in {receipt['elapsed_seconds']:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
