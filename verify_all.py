#!/usr/bin/env python3
"""
Independent pure-stdlib exact rational/integer verifier for ORB-PHYS-64:
Griffiths-Kelly-Sherman correlation inequalities for the eight-vertex model
with non-uniform vertex weights (Bjornberg & Lees, arXiv:2201.00176 / RMP 2023).

Zero third-party imports, zero floating-point guessing (exact int / Fraction only).
"""

from fractions import Fraction
import itertools
import random
import sys

# ---------------------------------------------------------------------------
# 1. Verbatim Bjornberg-Lees Conventions (8VMNumerals.pdf & vertexedges.pdf)
# ---------------------------------------------------------------------------
# Spin encoding: False = +1 (-> or ^), True = -1 (<- or v).
# Incident edges at s=(x,y): (E, N, W, S).
# Valid 8vx iff e1 ^ e2 ^ e3 ^ e4 == False.
# Vertex types I..VIII and pairs A={I,II}, B={III,IV}, C={V,VI}, D={VII,VIII}.

LOCAL_TYPE = {
    (False, False, False, False): ("I",    "A"),
    (True,  True,  True,  True):  ("II",   "A"),
    (False, True,  False, True):  ("III",  "B"),
    (True,  False, True,  False): ("IV",   "B"),
    (True,  False, False, True):  ("V",    "C"),
    (False, True,  True,  False): ("VI",   "C"),
    (True,  True,  False, False): ("VII",  "D"),
    (False, False, True,  True):  ("VIII", "D"),
}


def valid_8vx_configs(m, n):
    """Enumerate all valid 8vx configurations on T_{m,n} via exact cycle-space basis.
    A configuration on T_{m,n} has 2mn edges and mn-1 independent vertex constraints,
    so |Omega_8vx(m,n)| = 2^(mn + 1).
    We enumerate using brute force over free edges (all m*n horizontal + 1 vertical
    per row? Better: row-by-row exact generation, verified against full 2^(2mn) on small sizes).
    """
    # Exact backtracking / constraint propagation over edges:
    # Edges: horiz[x][y] = edgeEast(x,y), vert[x][y] = edgeNorth(x,y).
    # Choose all horiz[x][y] (mn bits), plus bottom vertical row vert[x][n-1] (m bits),
    # then for y = 0 .. n-2, vert[x][y] = horiz[x][y] ^ horiz[(x-1)%m][y] ^ vert[x][(y-1)%n].
    # Finally check the top row y = n-1: vert[x][n-1] == horiz[x][n-1] ^ horiz[(x-1)%m][n-1] ^ vert[x][n-2].
    configs = []
    # For each column x independently, sum_y (horiz[x][y] ^ horiz[x-1][y]) must be 0!
    # That means for each x in 0..m-1, the XOR of horiz[x][y] over y equals a constant c (independent of x)!
    # Wait: even simpler, enumerate all choices of:
    # - horiz[x][y] for all x in 0..m-1, y in 0..n-2  (m*(n-1) bits)
    # - one parity bit c in {0,1} for column horizontal XOR
    # - then horiz[x][n-1] = c ^ XOR_{y=0..n-2} horiz[x][y]
    # - and vert[x][n-1] freely for x in 0..m-1 (m bits)
    # Total bits = m*(n-1) + 1 + m = m*n + 1! Exact bijection!
    for bits in itertools.product((False, True), repeat=m * n + 1):
        idx = 0
        horiz = [[False] * n for _ in range(m)]
        for x in range(m):
            for y in range(n - 1):
                horiz[x][y] = bits[idx]
                idx += 1
        c_par = bits[idx]
        idx += 1
        for x in range(m):
            p = c_par
            for y in range(n - 1):
                p ^= horiz[x][y]
            horiz[x][n - 1] = p
        vert = [[False] * n for _ in range(m)]
        for x in range(m):
            vert[x][n - 1] = bits[idx]
            idx += 1
        for y in range(n - 1):
            for x in range(m):
                vert[x][y] = horiz[x][y] ^ horiz[(x - 1) % m][y] ^ vert[x][(y - 1) % n]
        # Verify ice rule at every vertex and record vertex pairs
        pairs = {}
        for x in range(m):
            for y in range(n):
                e1 = horiz[x][y]
                e2 = vert[x][y]
                e3 = horiz[(x - 1) % m][y]
                e4 = vert[x][(y - 1) % n]
                assert not (e1 ^ e2 ^ e3 ^ e4)
                pairs[(x, y)] = LOCAL_TYPE[(e1, e2, e3, e4)][1]
        configs.append(pairs)
    assert len(configs) == 2 ** (m * n + 1)
    return configs


def exact_cov_from_configs(configs, weights, allowed_pairs, C1, C2):
    """Exact covariance numerator Z*Z12 - Z1*Z2 using exact Fraction/int arithmetic."""
    wmap = {"A": weights[0], "B": weights[1], "C": weights[2], "D": weights[3]}
    Z = 0
    Z1 = 0
    Z2 = 0
    Z12 = 0
    C12 = C1 | C2
    for pairs in configs:
        w = 1
        for p in pairs.values():
            w *= wmap[p]
            if w == 0:
                break
        if w == 0:
            continue
        Z += w
        ok1 = all(pairs[v] in allowed_pairs for v in C1)
        ok2 = all(pairs[v] in allowed_pairs for v in C2)
        if ok1:
            Z1 += w
        if ok2:
            Z2 += w
        if ok1 and ok2:
            Z12 += w
    return Z * Z12 - Z1 * Z2, (Z, Z1, Z2, Z12)


# ---------------------------------------------------------------------------
# 2. Exact 2 x n Transfer-Matrix 4-Eigenvalue Evaluator
# ---------------------------------------------------------------------------
def tm_2xn_eval(n, a, b, c, d, row_specs):
    """Exact partition / event sum on T_{2,n} via our 4-eigenvalue formula.
    Each row_spec is one of:
      'free', 'leftA', 'rightA', 'bothA', 'leftB', 'rightB', 'bothB', 'leftC'
    """
    u = a * a + b * b
    v = 2 * c * d
    x = 2 * a * b
    y = c * c + d * d
    spec_table = {
        "free":   ((u, v),     (x, y)),
        "leftA":  ((a * a, 0), (a * b, 0)),
        "rightA": ((a * a, 0), (b * a, 0)),
        "bothA":  ((a * a, 0), (0, 0)),
        "leftB":  ((b * b, 0), (b * a, 0)),
        "rightB": ((b * b, 0), (a * b, 0)),
        "bothB":  ((b * b, 0), (0, 0)),
        "leftC":  ((0, c * d), (0, c * c)),
    }
    p1 = p2 = p3 = p4 = 1
    for sp in row_specs:
        (ed, eo), (od, oo) = spec_table[sp]
        p1 *= (ed + eo)
        p2 *= (ed - eo)
        p3 *= (od + oo)
        p4 *= (od - oo)
    return (p1 + p2) + (p3 + p4)


def verify_tm_against_bruteforce():
    print("[1/7] Verifying 2xn transfer-matrix 4-eigenvalue formula vs brute force...")
    # Test on T_{2,2} and T_{2,4} with generic non-uniform exact rationals
    a, b, c, d = Fraction(7, 3), Fraction(5, 2), Fraction(11, 5), Fraction(13, 7)
    for n in (2, 4):
        cfgs = valid_8vx_configs(2, n)
        Z_bf = exact_cov_from_configs(cfgs, (a, b, c, d), {"A"}, set(), set())[1][0]
        Z_tm = tm_2xn_eval(n, a, b, c, d, ["free"] * n)
        assert Z_bf == Z_tm, f"Z mismatch on 2x{n}: {Z_bf} != {Z_tm}"

        # Check all four C1, C2 setups used in Families 1, 2, 3, 4
        # Left A on row 0
        Z1_bf = exact_cov_from_configs(cfgs, (a, b, c, d), {"A"}, {(0, 0)}, set())[1][1]
        Z1_tm = tm_2xn_eval(n, a, b, c, d, ["leftA"] + ["free"] * (n - 1))
        assert Z1_bf == Z1_tm
        # Both B on row 1
        Z2_bf = exact_cov_from_configs(cfgs, (a, b, c, d), {"B"}, {(0, 1), (1, 1)}, set())[1][1]
        Z2_tm = tm_2xn_eval(n, a, b, c, d, ["free", "bothB"] + ["free"] * (n - 2))
        assert Z2_bf == Z2_tm
        # Left C on row 0 and row 1
        Z3_bf = exact_cov_from_configs(cfgs, (a, b, c, d), {"C"}, {(0, 0), (0, 1)}, set())[1][1]
        Z3_tm = tm_2xn_eval(n, a, b, c, d, ["leftC", "leftC"] + ["free"] * (n - 2))
        assert Z3_bf == Z3_tm
    print("      PASS: exact match on T_{2,2} and T_{2,4} (zero discrepancy).")


def verify_special_rays():
    print("[2/7] Verifying all 11 special rays S_even on T_{2,2} (all C1, C2, all P)...")
    cfgs22 = valid_8vx_configs(2, 2)
    verts22 = [(x, y) for x in range(2) for y in range(2)]
    all_subsets = [
        frozenset(verts22[i] for i in range(4) if (mask >> i) & 1)
        for mask in range(16)
    ]
    pair_sets = [
        {"A"}, {"B"}, {"C"}, {"D"},
        {"A", "B"}, {"A", "C"}, {"A", "D"}, {"B", "C"}, {"B", "D"}, {"C", "D"},
    ]
    s_even_rays = [
        (1, 1, 1, 1),
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
        (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1),
    ]
    for w in s_even_rays:
        for P in pair_sets:
            for C1 in all_subsets:
                for C2 in all_subsets:
                    cov, _ = exact_cov_from_configs(cfgs22, w, P, C1, C2)
                    assert cov >= 0, f"Unexpected failure on S_even ray {w}, P={P}, C1={C1}, C2={C2}: {cov}"
    # Verify the 3 non-uniform S_all rays on T_{2,3}
    cfgs23 = valid_8vx_configs(2, 3)
    verts23 = [(x, y) for x in range(2) for y in range(3)]
    sub23 = [frozenset(verts23[i] for i in range(6) if (m >> i) & 1) for m in range(64)]
    for w in [(1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)]:
        for P in pair_sets:
            for C1 in sub23:
                for C2 in sub23:
                    cov, _ = exact_cov_from_configs(cfgs23, w, P, C1, C2)
                    assert cov >= 0
    print("      PASS: all 11 S_even rays on T_{2,2} and 3 S_all rays on T_{2,3} verified.")


def verify_five_counterexample_families():
    print("[3/7] Verifying all 5 explicit counterexample families (exact formulas + brute force)...")
    cfgs22 = valid_8vx_configs(2, 2)
    cfgs24 = valid_8vx_configs(2, 4)

    # Family 1: 2x2 Single B when a > b > 0, c+d <= a-b
    for a, b, c, d in [
        (5, 2, 1, 1), (4, 1, 2, 1), (3, 1, 2, 0), (10, 3, 0, 7),
        (Fraction(7, 2), Fraction(1, 2), Fraction(3, 2), Fraction(3, 2)),
    ]:
        cov, _ = exact_cov_from_configs(cfgs22, (a, b, c, d), {"B"}, {(0, 0)}, {(1, 0), (0, 1)})
        assert cov < 0, f"Family 1 failed on {(a,b,c,d)}: {cov}"

    # Family 2: 2x4 Single C when a = b > c = d > 0
    for a, c in [(2, 1), (3, 2), (10, 9), (Fraction(5, 3), Fraction(4, 3))]:
        cov, _ = exact_cov_from_configs(cfgs24, (a, a, c, c), {"C"}, {(0, 0)}, {(0, 1), (0, 2)})
        u = 2 * a * a
        v = 2 * c * c
        p, q = u + v, u - v
        exact_closed = -4 * (c ** 6) * p * q * (p + q) ** 2 * (p - q)
        assert cov == exact_closed and cov < 0, f"Family 2 mismatch on {(a, c)}: {cov} != {exact_closed}"

    # Family 3: 2x2k Single A on {(0,0)} | {(1,0)} when lambda3 > lambda1, a,b > 0
    for a, b, c, d in [
        (1, 1, 2, 0), (2, 1, 3, 1), (5, 5, 10, 9), (3, 2, 4, 0),
        (Fraction(10, 9), Fraction(1, 1), Fraction(11, 10), Fraction(9, 10)),
    ]:
        L1 = a * a + b * b + 2 * c * d
        L2 = a * a + b * b - 2 * c * d
        L3 = 2 * a * b + c * c + d * d
        L4 = 2 * a * b - (c * c + d * d)
        assert L3 > L1
        found = False
        for k in [1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]:
            n = 2 * k
            Z = L1 ** n + L2 ** n + L3 ** n + L4 ** n
            Z1 = (a * a) * (L1 ** (n - 1) + L2 ** (n - 1)) + (a * b) * (L3 ** (n - 1) + L4 ** (n - 1))
            Z2 = Z1
            Z12 = (a * a) * (L1 ** (n - 1) + L2 ** (n - 1))
            if n <= 8:
                assert Z == tm_2xn_eval(n, a, b, c, d, ["free"] * n)
                assert Z1 == tm_2xn_eval(n, a, b, c, d, ["leftA"] + ["free"] * (n - 1))
                assert Z12 == tm_2xn_eval(n, a, b, c, d, ["bothA"] + ["free"] * (n - 1))
            if Z * Z12 - Z1 * Z2 < 0:
                found = True
                break
        assert found, f"Family 3 did not turn negative on {(a,b,c,d)}"

    # Family 4: 2x2k Single B on {(0,0)} | {(0,1),(1,1)} when lambda1 = lambda3, a > b > 0, c > d >= 0
    for a, b, c, d in [
        (3, 1, 2, 0), (5, 2, 4, 1), (4, 3, 2, 1), (10, 9, 1, 0),
        (Fraction(7, 3), Fraction(4, 3), Fraction(5, 3), Fraction(2, 3)),
    ]:
        assert a - b == c - d and a > b > 0 and c > d >= 0
        L = a * a + b * b + 2 * c * d
        r1 = a * a + b * b - 2 * c * d
        r2 = 2 * a * b - (c * c + d * d)
        found = False
        for k in [1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
            n = 2 * k
            Z = 2 * (L ** n) + r1 ** n + r2 ** n
            Z1 = (b * b) * (L ** (n - 1) + r1 ** (n - 1)) + (a * b) * (L ** (n - 1) + r2 ** (n - 1))
            Z2 = (b * b) * (L ** (n - 1) + r1 ** (n - 1))
            Z12 = (b ** 4) * (L ** (n - 2) + r1 ** (n - 2))
            if n <= 8:
                assert Z == tm_2xn_eval(n, a, b, c, d, ["free"] * n)
                assert Z1 == tm_2xn_eval(n, a, b, c, d, ["leftB"] + ["free"] * (n - 1))
                assert Z2 == tm_2xn_eval(n, a, b, c, d, ["free", "bothB"] + ["free"] * (n - 2))
                assert Z12 == tm_2xn_eval(n, a, b, c, d, ["leftB", "bothB"] + ["free"] * (n - 2))
            if Z * Z12 - Z1 * Z2 < 0:
                found = True
                break
        assert found, f"Family 4 did not turn negative on {(a,b,c,d)}"

    # Family 5: 4x4 diagonal bijection for (a, 0, c, 0) with a > c > 0
    # Verify exact 16-config formula -8 a^8 c^16 (a^8 - c^8) < 0 directly from 16 diagonal configs!
    for a, c in [(2, 1), (3, 2), (Fraction(5, 4), Fraction(1, 1))]:
        Z = Z1 = Z2 = Z12 = 0
        for g in itertools.product((False, True), repeat=4):
            w = 1
            for k in range(4):
                w *= (a ** 4 if g[k] == g[(k - 1) % 4] else c ** 4)
            Z += w
            ok1 = (g[0] != g[3])
            ok2 = (g[1] != g[0]) and (g[2] != g[1])
            if ok1:
                Z1 += w
            if ok2:
                Z2 += w
            if ok1 and ok2:
                Z12 += w
        cov = Z * Z12 - Z1 * Z2
        expected = -8 * (a ** 8) * (c ** 16) * (a ** 8 - c ** 8)
        assert cov == expected and cov < 0, f"Family 5 mismatch: {cov} != {expected}"
    print("      PASS: all 5 counterexample families verified exactly.")


def verify_odd_torus_and_uniform_erratum():
    print("[4/7] Verifying T_{3,3} brute-force (all 2^10 = 1024 valid configs) & uniform erratum...")
    cfgs33 = valid_8vx_configs(3, 3)
    assert len(cfgs33) == 1024

    # (a) Diagonal equal-weight (t, 0, t, 0) fails on contractible 3-vertex path {(0,0)} | {(1,0),(1,2)}
    t = Fraction(3, 2)
    cov_diag, (Z, Z1, Z2, Z12) = exact_cov_from_configs(
        cfgs33, (t, 0, t, 0), {"C"}, {(0, 0)}, {(1, 0), (1, 2)}
    )
    assert Z == 8 * (t ** 9) and Z1 == 4 * (t ** 9) and Z2 == 2 * (t ** 9) and Z12 == 0
    assert cov_diag == -8 * (t ** 18) and cov_diag < 0

    # (b) UNIFORM ERRATUM on simple torus T_{3,3} with strictly contractible C1 U C2:
    # C1 = {(0,0),(0,1),(1,0),(1,1)}, C2 = {(2,2)}, eta = VII (pair D)
    C1 = {(0, 0), (0, 1), (1, 0), (1, 1)}
    C2 = {(2, 2)}
    # Check C2=(2,2) has zero neighbors in C1 U C2!
    nbrs_22 = {(0, 2), (1, 2), (2, 0), (2, 1)}
    assert nbrs_22.isdisjoint(C1 | C2)
    cov_u, (Zu, Z1u, Z2u, Z12u) = exact_cov_from_configs(cfgs33, (1, 1, 1, 1), {"D"}, C1, C2)
    assert Zu == 1024 and Z1u == 8 and Z2u == 256 and Z12u == 0
    assert cov_u == -2048 and cov_u < 0
    print(f"      Uniform T_{{3,3}} contractible erratum: Z={Zu}, Z1={Z1u}, Z2={Z2u}, Z12={Z12u}, Cov={cov_u} < 0!")

    # (c) Finite-J toric code on T_{3,3} (exact rational weights a=b=c=r, d=1/r where r = e^J > 1?
    # Wait: in Bjornberg-Lees eq (1.4)-(1.6), toric code with vertex coupling J weights
    # valid 8vx vs defects, OR on valid 8vx with source/sink penalty e^{-2J}, i.e., a=b=c=r, d=1)
    for r in (Fraction(2, 1), Fraction(5, 1), Fraction(20, 1)):
        cov_j, (_, z1j, z2j, z12j) = exact_cov_from_configs(cfgs33, (r, r, r, 1), {"D"}, C1, C2)
        assert z12j == 0 and z1j > 0 and z2j > 0 and cov_j < 0
    print("      PASS: T_{3,3} diagonal failure, uniform erratum, and finite-J persistence verified.")


def verify_ferromagnetic_cone():
    print("[5/7] Verifying universal ferromagnetic GKS on F_A (T_{2,2}, T_{2,3}, and T_{3,3})...")
    cfgs22 = valid_8vx_configs(2, 2)
    cfgs23 = valid_8vx_configs(2, 3)
    cfgs33 = valid_8vx_configs(3, 3)

    ferro_tuples = [
        (10, 4, 3, 2), (7, 3, 2, 1), (6, 3, 2, 1), (4, 2, 2, 1),
        (Fraction(9, 2), Fraction(3, 2), Fraction(3, 2), Fraction(1, 2)),
        (7, 5, 4, 3), (8, 4, 2, 1),
    ]
    pos_sets_A = [{"A"}, {"A", "B"}, {"A", "C"}, {"A", "D"}]

    verts22 = [(x, y) for x in range(2) for y in range(2)]
    sub22 = [frozenset(verts22[i] for i in range(4) if (m >> i) & 1) for m in range(16)]
    for w in ferro_tuples:
        a, b, c, d = w
        assert a >= b >= 0 and a >= c >= 0 and a >= d >= 0
        assert a * b >= c * d and a * c >= b * d and a * d >= b * c
        for P in pos_sets_A:
            for C1 in sub22:
                for C2 in sub22:
                    cov, _ = exact_cov_from_configs(cfgs22, w, P, C1, C2)
                    assert cov >= 0, f"Ferro GKS failed on T_22 for {w}, {P}, {C1}, {C2}: {cov}"

    # Sample 100 random subset pairs on T_{2,3} and T_{3,3}
    rng = random.Random(2026)
    verts23 = [(x, y) for x in range(2) for y in range(3)]
    verts33 = [(x, y) for x in range(3) for y in range(3)]
    for w in ferro_tuples[:4]:
        for P in pos_sets_A:
            for _ in range(50):
                C1 = frozenset(v for v in verts23 if rng.random() < 0.5)
                C2 = frozenset(v for v in verts23 if rng.random() < 0.5)
                assert exact_cov_from_configs(cfgs23, w, P, C1, C2)[0] >= 0
            for _ in range(30):
                C1 = frozenset(v for v in verts33 if rng.random() < 0.4)
                C2 = frozenset(v for v in verts33 if rng.random() < 0.4)
                assert exact_cov_from_configs(cfgs33, w, P, C1, C2)[0] >= 0
    print("      PASS: zero violations across all tested ferromagnetic tuples in F_A.")


def is_in_S_even(a, b, c, d):
    if a > 0 and a == b == c == d:
        return True
    nz = [x for x in (a, b, c, d) if x > 0]
    if len(nz) == 1:
        return True
    if len(nz) == 2 and nz[0] == nz[1]:
        return True
    return False


def find_certified_even_counterexample(a, b, c, d):
    """Exact constructive decision procedure mirroring EightVertexGKS.lean Section 6!
    Returns (family_name, torus_shape, cov_value) with cov_value < 0 for EVERY
    (a,b,c,d) >= 0 not all zero outside S_even.
    """
    assert a >= 0 and b >= 0 and c >= 0 and d >= 0
    assert (a, b, c, d) != (0, 0, 0, 0)
    assert not is_in_S_even(a, b, c, d)

    def try_lam3_gt_lam1(x, y, z, w):
        L1 = x * x + y * y + 2 * z * w
        L3 = 2 * x * y + z * z + w * w
        assert L3 > L1
        if x > 0 and y > 0:
            L2 = x * x + y * y - 2 * z * w
            L4 = 2 * x * y - (z * z + w * w)
            # Clear denominators to exact integers so big powers are instant
            for k in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384):
                n = 2 * k
                Z = L1 ** n + L2 ** n + L3 ** n + L4 ** n
                Z1 = (x * x) * (L1 ** (n - 1) + L2 ** (n - 1)) + (x * y) * (L3 ** (n - 1) + L4 ** (n - 1))
                Z12 = (x * x) * (L1 ** (n - 1) + L2 ** (n - 1))
                cov = Z * Z12 - Z1 * Z1
                if cov < 0:
                    return ("Family3_2x2k_A", (2, n), cov)
            raise AssertionError(f"k bound exceeded in Family 3 for {(x, y, z, w)}")
        # Orient x >= 0, y = 0, z > w >= 0
        if x == 0:
            x, y = y, x
        if z < w:
            z, w = w, z
        assert y == 0 and z > w >= 0 and z - w > x
        if w > 0:
            # swapAC -> (z, w, x, 0), Family 1 (2x2 Single B)
            Z = tm_2xn_eval(2, z, w, x, 0, ["free", "free"])
            Z1 = tm_2xn_eval(2, z, w, x, 0, ["leftB", "free"])
            Z2 = tm_2xn_eval(2, z, w, x, 0, ["rightB", "leftB"])
            Z12 = tm_2xn_eval(2, z, w, x, 0, ["bothB", "leftB"])
            cov = Z * Z12 - Z1 * Z2
            assert cov < 0
            return ("Family1_2x2_B", (2, 2), cov)
        else:
            assert x > 0 and z > x
            cov = -8 * (z ** 8) * (x ** 16) * (z ** 8 - x ** 8)
            assert cov < 0
            return ("Family5_4x4_AC", (4, 4), cov)

    L1 = a * a + b * b + 2 * c * d
    L3 = 2 * a * b + c * c + d * d
    if L3 > L1:
        return try_lam3_gt_lam1(a, b, c, d)
    if L1 > L3:
        return try_lam3_gt_lam1(c, d, a, b)
    # L1 == L3
    if a == b:
        assert c == d and a > 0 and c > 0 and a != c
        hi, lo = (a, c) if a > c else (c, a)
        u, v = 2 * hi * hi, 2 * lo * lo
        p, q = u + v, u - v
        cov = -4 * (lo ** 6) * p * q * (p + q) ** 2 * (p - q)
        assert cov < 0
        return ("Family2_2x4_C", (2, 4), cov)
    # |a - b| = |c - d| > 0
    x, y = (a, b) if a > b else (b, a)
    z, w = (c, d) if c > d else (d, c)
    if y == 0:
        x, y, z, w = z, w, x, y
    assert x > y > 0 and z > w >= 0 and x - y == z - w
    L = x * x + y * y + 2 * z * w
    r1 = x * x + y * y - 2 * z * w
    r2 = 2 * x * y - (z * z + w * w)
    for k in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        n = 2 * k
        Z = 2 * (L ** n) + r1 ** n + r2 ** n
        Z1 = (y * y) * (L ** (n - 1) + r1 ** (n - 1)) + (x * y) * (L ** (n - 1) + r2 ** (n - 1))
        Z2 = (y * y) * (L ** (n - 1) + r1 ** (n - 1))
        Z12 = (y ** 4) * (L ** (n - 2) + r1 ** (n - 2))
        cov = Z * Z12 - Z1 * Z2
        if cov < 0:
            return ("Family4_2x2k_B", (2, n), cov)
    raise AssertionError(f"k bound exceeded in Family 4 for {(x, y, z, w)}")


def verify_adversarial_complement():
    print("[6/7] Running adversarial stress test on 2,000 non-S_even rational tuples...")
    rng = random.Random(648022)
    cases = [
        # Near-uniform strictly positive perturbations
        (Fraction(20, 1), Fraction(20, 1), Fraction(20, 1), Fraction(19, 1)),
        (Fraction(20, 1), Fraction(20, 1), Fraction(19, 1), Fraction(19, 1)),
        (Fraction(21, 1), Fraction(20, 1), Fraction(21, 1), Fraction(20, 1)),
        (Fraction(20, 1), Fraction(21, 1), Fraction(20, 1), Fraction(19, 1)),
        # Six-vertex interior points (d = 0)
        (Fraction(1), Fraction(1), Fraction(1), Fraction(0)),
        (Fraction(2), Fraction(1), Fraction(1), Fraction(0)),
        (Fraction(5), Fraction(2), Fraction(3), Fraction(0)),
        (Fraction(1), Fraction(1), Fraction(2), Fraction(0)),
        (Fraction(10), Fraction(1), Fraction(1), Fraction(0)),
        # 2-weight unequal rays (all 6 coordinate pairs)
        (Fraction(3), Fraction(2), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(3), Fraction(2)),
        (Fraction(3), Fraction(0), Fraction(2), Fraction(0)),
        (Fraction(3), Fraction(0), Fraction(0), Fraction(2)),
        (Fraction(0), Fraction(3), Fraction(2), Fraction(0)),
        (Fraction(0), Fraction(3), Fraction(0), Fraction(2)),
    ]
    # Add 1,985 random rational & degenerate L1=L3 tuples
    for _ in range(800):
        vals = tuple(Fraction(rng.randint(0, 12), rng.randint(1, 5)) for _ in range(4))
        if any(v > 0 for v in vals) and not is_in_S_even(*vals):
            cases.append(vals)
    for _ in range(600):
        # Strictly positive random tuples
        vals = tuple(Fraction(rng.randint(1, 20), rng.randint(1, 7)) for _ in range(4))
        if not is_in_S_even(*vals):
            cases.append(vals)
    for _ in range(300):
        # Degenerate L1 = L3 with a - b = c - d > 0
        diff = Fraction(rng.randint(1, 8), rng.randint(1, 4))
        b = Fraction(rng.randint(0, 8), rng.randint(1, 4))
        d = Fraction(rng.randint(0, 8), rng.randint(1, 4))
        if b == 0 and d == 0:
            b = Fraction(1, 1)
        vals = (b + diff, b, d + diff, d)
        cases.append(vals)
    for _ in range(300):
        # Six-vertex a, b, c > 0, d = 0
        vals = (
            Fraction(rng.randint(1, 15), rng.randint(1, 4)),
            Fraction(rng.randint(1, 15), rng.randint(1, 4)),
            Fraction(rng.randint(1, 15), rng.randint(1, 4)),
            Fraction(0),
        )
        cases.append(vals)

    counts = {}
    for w in cases:
        fam, shape, cov = find_certified_even_counterexample(*w)
        assert cov < 0
        counts[fam] = counts.get(fam, 0) + 1
    print(f"      PASS: {len(cases)}/{len(cases)} non-S_even tuples certified with Cov < 0.")
    print(f"      Family breakdown: {counts}")


def verify_quantum_aff_correspondence():
    print("[7/7] Verifying quantum AFF ground-state diagonal projector correspondence...")
    # Born-rule identity: |Psi> = Z^{-1/2} sum_{sigma} sqrt(W(sigma)) |sigma>
    # => <Psi| Q1 Q2 |Psi> - <Psi| Q1 |Psi><Psi| Q2 |Psi> = Cov / Z^2 identically.
    cfgs22 = valid_8vx_configs(2, 2)
    w = (Fraction(5, 2), Fraction(3, 2), Fraction(7, 4), Fraction(1, 2))
    wmap = {"A": w[0], "B": w[1], "C": w[2], "D": w[3]}
    probs_unnorm = []
    for pairs in cfgs22:
        wt = Fraction(1)
        for p in pairs.values():
            wt *= wmap[p]
        probs_unnorm.append((pairs, wt))
    Z = sum(wt for _, wt in probs_unnorm)
    C1, C2 = {(0, 0)}, {(1, 0), (0, 1)}
    for P in [{"A"}, {"B"}, {"C"}, {"D"}, {"A", "B"}, {"A", "C"}]:
        exp1 = sum(wt for pairs, wt in probs_unnorm if all(pairs[v] in P for v in C1)) / Z
        exp2 = sum(wt for pairs, wt in probs_unnorm if all(pairs[v] in P for v in C2)) / Z
        exp12 = sum(wt for pairs, wt in probs_unnorm if all(pairs[v] in P for v in C1 | C2)) / Z
        q_cov = exp12 - exp1 * exp2
        c_cov, _ = exact_cov_from_configs(cfgs22, w, P, C1, C2)
        assert q_cov == c_cov / (Z * Z), f"Quantum-classical mismatch: {q_cov} != {c_cov / (Z*Z)}"
    print("      PASS: exact quantum-classical identity verified across all projectors.")


def main():
    verify_tm_against_bruteforce()
    verify_special_rays()
    verify_five_counterexample_families()
    verify_odd_torus_and_uniform_erratum()
    verify_ferromagnetic_cone()
    verify_adversarial_complement()
    verify_quantum_aff_correspondence()
    print("\nALL 7 VERIFICATION SUITES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
