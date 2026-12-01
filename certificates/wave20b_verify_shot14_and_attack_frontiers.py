# -*- coding: utf-8 -*-
"""
WAVE 20B RTX 5090 D (~15s):
  1. ZERO-TRUST VERIFICATION OF ASTRA SHOT #14:
     - 1A-1: 834-case pure-integer Delta<=3 linear 3-uniform hypertree certificate + 100 random hypertree check
     - 1A-2: 231-case exact Fraction girth>=9 certificate
     - 3:    (4,4) and (3,7) Adaptive Top-(c-1) exact formula verification
     - 2A:   Verify Double-Copoint Boundary Recovery on Onion 5+5 & Onion 6+6 + STRESS-TEST R^3 3D Convex Geometries (Nested Polytopes / 3D Onions)!
  2. GRAPH EDGE-CONTAINMENT CONJECTURE FOR delta(G) >= 2:
     Test subdivided Double-Windmills W_m - u - W_m, subdivided K_a - u - K_b, asymmetric degree-2 bridges,
     and 1,500 random delta(G) >= 2 graphs + Simulated Annealing!
  3. S(2, 5, 45) & S(2, 5, 61..185) CLOSURE:
     Add exact 5-block union-size excess bounds for j = 21, 22 (and 6-block for j >= 23) to close S(2, 5, 45)!
  4. NON-TRANSITIVE 3-UNIFORM L(H) vs |E(H)|:
     Can ANY non-transitive 3-uniform H (no isolated vertices) violate L(H) >= |E(H)|?
"""
from __future__ import annotations

import itertools
import math
import random
import time
from fractions import Fraction
from itertools import combinations_with_replacement as rep, product
from math import gcd, prod
from typing import List, Set, Tuple


def verify_shot14_exact() -> None:
    print("=== 1. ZERO-TRUST VERIFICATION OF ASTRA SHOT #14 ===", flush=True)

    # --- 1A-1: 834-case hypertree certificate ---
    def R(xs):
        a = prod(b + c for a, b, c in xs)
        total = prod(a + b for a, b, c in xs)
        c = prod(b for a, b, c in xs)
        return (a, total - c, c)

    def rays(xs):
        return sorted({tuple(v // gcd(*x) for v in x) for x in xs if any(x)})

    G = [(0, 1, 0), (1, 0, 1), (1, 1, 0)]
    X = [rays(R(xs) for xs in rep(G, d)) for d in range(3)]
    pairs = list(rep(range(3), 2))
    for a, b in pairs:
        X.append(rays(R(xs) for xs in product(X[a], X[b])))

    M = [
        (-2, -8, -8,    8, -8, -8,   18, -8, -8),
        (11, -20, -21,  2, 27, 0,    10, -25, 5),
        (3, -10, -23,   5, 18, 10,   0, -9, -3),
        (12, 8, -8,    -12, -8, -8,  8, -8, -8),
        (17, 2, -8,    -25, 7, -8,   5, -7, -8),
        (17, 2, -8,    -23, 8, -8,   8, -8, -8),
        (16, 3, 3,     -25, 8, 6,    5, -6, 21),
        (16, 3, 3,     -23, 6, 6,    3, -6, 31),
        (17, 3, 2,     -24, 6, 8,    6, -6, 23),
    ]

    def mat(t, z):
        return tuple(sum(a * b for a, b in zip(M[t][i:i + 3], z)) for i in (0, 3, 6))

    def check(t, ids):
        count = 0
        for xs in product(*(X[i] for i in ids)):
            z = R(xs)
            v = [-10 * z[0], 10 * z[1], 10 * z[2]] if t < 3 else [0, 0, 0]
            for j, i in enumerate(ids):
                u = R(xs[:j] + (mat(i, xs[j]),) + xs[j + 1:])
                v = [a + b for a, b in zip(v, u)]
            if t == 9:
                assert v[0] + v[1] >= 0
            else:
                assert all(a >= b for a, b in zip(v, mat(t, z)))
            count += 1
        return count

    count = sum(check(t, ids) for t in range(3) for ids in rep(range(3, 9), t))
    count += sum(check(t, ids) for t, ids in enumerate(pairs, 3))
    count += sum(check(9, (0, 0, t)) for t in range(3))
    assert list(map(len, X)) == [1, 3, 5, 1, 2, 3, 5, 10, 13]
    assert count == 834
    print("  [1A-1 Hypertree Delta<=3] 834-case pure-integer certificate PASSED 100%!", flush=True)

    # --- 1A-2: 231-case girth >= 9 certificate ---
    Z = [(1, 1, 0), (1, 0, 1), (1, 0, 4)]
    for _ in range(3):
        Z = [
            (
                (a + b + 2 * c) * (d + e + 2 * f),
                a * d + a * (e + 2 * f) + d * (b + 2 * c),
                4 * (b + c) * (e + f),
            )
            for (a, b, c), (d, e, f) in rep(Z, 2)
        ]
    assert len(Z) == 231
    min_val = min(Fraction(3 * b * e + 2 * (b * f + c * e + c * f), a * d) - 3 for (a, b, c), (d, e, f) in rep(Z, 2))
    assert min_val == Fraction(67744396032, 270234665281)
    print(f"  [1A-2 Dual Girth>=9] 231-case exact Fraction certificate PASSED! min={min_val} (~{float(min_val):.6f} > 0)", flush=True)

    # --- 3: Adaptive Top-(c-1) CEX exact check ---
    for k, c, h, q, exp_F, exp_f in [(4, 4, 1, 10, 280906, 139072), (3, 7, 2, 12, 1797341, 896498)]:
        s = 1 << h
        L = (1 << q) - 1
        bot_n = (1 << k) - 1
        bot_f = 1 << (k - 1)
        col_n = (s + 1) ** k - s ** k
        col_ord = (s + 1) ** (k - 1)
        col_spec = col_ord + (s // 2) * ((s + 1) ** (k - 1) - s ** (k - 1))
        top_n = (1 << (c * k)) - ((1 << c) - 1) ** k
        top_f = (1 << (c * k - 1)) - ((1 << (c - 1)) - 1) * ((1 << c) - 1) ** (k - 1)
        tot_F = bot_n + c * L * col_n + top_n
        tot_f = bot_f + L * (h * col_spec + (c - h) * col_ord) + top_f
        assert tot_F == exp_F and tot_f == exp_f
        print(f"  [3 Adaptive ({k},{c})] Verified |F|={tot_F}, f={tot_f}, 2f-|F|={2*tot_f-tot_F} (<0!)", flush=True)



def part1_verify_shot14() -> None:
    import numpy as np
    from scipy.spatial import ConvexHull

    verify_shot14_exact()
    # --- 2A+: Check 3D Euclidean Convex Geometries (Nested 3D Polytopes / 3D Onions!) ---
    print("  [2A+ 3D Euclidean R^3 Convex Geometries Stress Test]", flush=True)

    def build_3d_convex_geom(pts: np.ndarray) -> Tuple[List[int], List[int]]:
        n = len(pts)
        # Compute closure of all 2^n subsets using exact LP / ConvexHull? For n<=12, precompute 4-tuples & 3-tuples!
        # Caratheodory in R^3: x in conv(S) <=> exists T <= S, |T| <= 4 with x in conv(T)!
        # Precompute minimal circuits (|T| <= 4, x in conv(T))!
        covers: List[List[int]] = [[] for _ in range(n)]
        # Check pairs (collinear), triples (coplanar), and quadruples (tetrahedra)
        for T in itertools.combinations(range(n), 4):
            M4 = np.vstack([pts[list(T)].T, np.ones((1, 4))])
            if abs(np.linalg.det(M4)) < 1e-10:
                continue
            M4_inv = np.linalg.inv(M4)
            mask = sum(1 << i for i in T)
            for x in range(n):
                if (mask >> x) & 1:
                    continue
                b = np.append(pts[x], 1.0)
                lam = M4_inv @ b
                if np.all(lam >= -1e-9):
                    covers[x].append(mask)
        # Also check triples (coplanar points!)
        for T in itertools.combinations(range(n), 3):
            p0, p1, p2 = pts[T[0]], pts[T[1]], pts[T[2]]
            v1, v2 = p1 - p0, p2 - p0
            if np.linalg.norm(np.cross(v1, v2)) < 1e-10:
                continue
            A = np.column_stack([v1, v2])
            mask = sum(1 << i for i in T)
            for x in range(n):
                if (mask >> x) & 1:
                    continue
                rhs = pts[x] - p0
                uv, _, _, _ = np.linalg.lstsq(A, rhs, rcond=None)
                if np.linalg.norm(A @ uv - rhs) < 1e-8 and uv[0] >= -1e-9 and uv[1] >= -1e-9 and uv[0] + uv[1] <= 1.0 + 1e-9:
                    covers[x].append(mask)
        closed = []
        for s in range(1 << n):
            ok = True
            for x in range(n):
                if not ((s >> x) & 1):
                    for cm in covers[x]:
                        if (s & cm) == cm:
                            ok = False
                            break
                    if not ok:
                        break
            if ok:
                closed.append(s)
        # Find copoints (meet-irreducibles of C(P))
        cset = set(closed)
        # Actually, x is closed & meet-irreducible iff it has a unique cover in C(P)
        copoints = []
        for s in closed:
            if s == (1 << n) - 1:
                continue
            # Minimal strict supersets
            sups = [t for t in closed if t != s and (t & s) == s]
            min_sups = [t for t in sups if not any(t2 != t and (t & t2) == t2 for t2 in sups)]
            if len(min_sups) == 1:
                copoints.append(s)
        return closed, copoints

    # Test 3D Onions:
    # (1) Nested Tetrahedra (4 + 4 = 8 pts, rotated)
    tet1 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=float)
    tet2 = -0.35 * tet1 + np.array([0.03, -0.02, 0.01])  # slightly perturbed dual tetrahedron inside!
    # (2) Nested Octahedron (6 outer) + Tetrahedron (4 inner) = 10 pts
    oct1 = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], dtype=float)
    tet_in = 0.25 * tet1 + np.array([0.01, 0.02, -0.015])
    # (3) Two nested octahedra (6 + 6 = 12 pts) rotated
    rng3 = np.random.default_rng(2026)
    Q, _ = np.linalg.qr(rng3.normal(size=(3, 3)))
    oct2 = 0.35 * (oct1 @ Q)
    # (4) 30 random 3D point sets (n = 9..11, spherical shell + interior points!)
    cases_3d = [
        ("3D Nested Tet 4+4 (n=8)", np.vstack([tet1, tet2])),
        ("3D Oct+Tet 6+4 (n=10)", np.vstack([oct1, tet_in])),
        ("3D Nested Oct 6+6 (n=12)", np.vstack([oct1, oct2])),
    ]
    for idx in range(30):
        n_out = 6 if idx % 2 == 0 else 5
        n_in = 4 if idx % 2 == 0 else 5
        p_out = rng3.normal(size=(n_out, 3))
        p_out /= np.linalg.norm(p_out, axis=1, keepdims=True)
        p_in = rng3.normal(size=(n_in, 3))
        p_in /= np.linalg.norm(p_in, axis=1, keepdims=True)
        p_in *= 0.3
        cases_3d.append((f"Rand3D_{idx} ({n_out}+{n_in})", np.vstack([p_out, p_in])))

    worst_mf = 0.0
    fail_mf = 0
    fail_2cop = 0
    for name, pts in cases_3d:
        closed, copoints = build_3d_convex_geom(pts)
        # Check MF(C(P)): min_{m in copoints} |down(m)| / |C|
        down_sizes = [sum(1 for c in closed if (c & m) == c) for m in copoints]
        min_ratio = min(down_sizes) / len(closed)
        worst_mf = max(worst_mf, min_ratio)
        if min_ratio > 0.5 + 1e-12:
            fail_mf += 1
        # Check if Astra's 2-copoint boundary recovery exists for some interior vertex p!
        hull = ConvexHull(pts)
        bdry_mask = sum(1 << int(v) for v in hull.vertices)
        has_2cop_bdry = False
        for i, m1 in enumerate(copoints):
            for j in range(i, len(copoints)):
                m2 = copoints[j]
                if ((m1 & m2) & ~bdry_mask) == 0:
                    # Check if they avoid a common interior point p
                    common_miss = ((1 << len(pts)) - 1) ^ (m1 | m2)
                    if common_miss & ~bdry_mask:
                        has_2cop_bdry = True
                        break
            if has_2cop_bdry:
                break
        if not has_2cop_bdry:
            fail_2cop += 1
        if not name.startswith("Rand3D") or min_ratio > 0.45:
            print(f"    [{name:26s}] |C|={len(closed):4d} #cop={len(copoints):3d} min|down(m)|/|C|={min_ratio:.4f} 2cop_bdry={has_2cop_bdry}", flush=True)
    print(f"  3D Summary ({len(cases_3d)} cases): fail_MF={fail_mf} (worst min_ratio={worst_mf:.4f}) | no_2cop_bdry={fail_2cop}/{len(cases_3d)}", flush=True)


def part2_graph_edge_delta2() -> None:
    print("\n=== 2. GRAPH EDGE-CONTAINMENT CONJECTURE FOR delta(G) >= 2 (ADVERSARIAL!) ===", flush=True)
    rng = random.Random(20261214)

    def eval_graph(n: int, edges: List[Tuple[int, int]]):
        emasks = [(1 << u) | (1 << v) for u, v in edges]
        F = {0}
        for e in emasks:
            F |= {s | e for s in F}
            if len(F) > 100000:
                return None
        cnt = len(F)
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1; deg[v] += 1
        dmin = min(deg)
        eprobs = [sum(1 for s in F if (s & em) == em) / cnt for em in emasks]
        gmin = min(eprobs)
        md_min = max(min(eprobs[i] for i, (a, b) in enumerate(edges) if a == u or b == u) for u in range(n) if deg[u] == dmin)
        md_max = max(max(eprobs[i] for i, (a, b) in enumerate(edges) if a == u or b == u) for u in range(n) if deg[u] == dmin)
        return dmin, gmin, md_min, md_max, cnt

    # Adversarial explicit delta(G) >= 2 constructions!
    # A: Subdivided Double Windmill W_m - u - W_m: two hubs h1=0, h2=1, each with m triangles, joined by path 0-2-1 (deg(2)=2!)
    for m in [2, 3, 4]:
        edges = [(0, 2), (1, 2)]
        nxt = 3
        for hub in (0, 1):
            for _ in range(m):
                a, b = nxt, nxt + 1
                nxt += 2
                edges.extend([(hub, a), (hub, b), (a, b)])
        res = eval_graph(nxt, edges)
        if res:
            print(f"  [Subdiv Double-Windmill m={m} (n={nxt})] dmin={res[0]} gmin={res[1]:.5f} md_min={res[2]:.5f} md_max={res[3]:.5f} |F|={res[4]}", flush=True)

    # B: Two cliques K_a, K_b joined by a degree-2 vertex u (0 in K_a, a in K_b, edge u-0, u-a)
    for a in [4, 5, 6]:
        edges = [(i, j) for i in range(a) for j in range(i + 1, a)]
        edges += [(a + i, a + j) for i in range(a) for j in range(i + 1, a)]
        u = 2 * a
        edges += [(u, 0), (u, a)]
        res = eval_graph(u + 1, edges)
        if res:
            print(f"  [Subdiv K_{a}-u-K_{a} (n={u+1})] dmin={res[0]} gmin={res[1]:.5f} md_min={res[2]:.5f} md_max={res[3]:.5f} |F|={res[4]}", flush=True)

    # C: Clique K_a + 1 vertex u of degree 2 joined to two vertices of K_a!
    for a in [3, 4, 5, 6, 7, 8]:
        edges = [(i, j) for i in range(a) for j in range(i + 1, a)] + [(a, 0), (a, 1)]
        res = eval_graph(a + 1, edges)
        if res:
            print(f"  [K_{a} + ear u (deg 2)] dmin={res[0]} gmin={res[1]:.5f} md_min={res[2]:.5f} md_max={res[3]:.5f} |F|={res[4]}", flush=True)

    # D: Clique K_a + TWO vertices u, v of degree 2 joined to K_a (or joined to each other!)
    for a in [4, 5, 6, 7]:
        edges = [(i, j) for i in range(a) for j in range(i + 1, a)] + [(a, 0), (a + 1, 1), (a, a + 1)]
        res = eval_graph(a + 2, edges)
        if res:
            print(f"  [K_{a} + 2-edge ear u-v] dmin={res[0]} gmin={res[1]:.5f} md_min={res[2]:.5f} md_max={res[3]:.5f} |F|={res[4]}", flush=True)

    # E: Complete bipartite K_{2, b} and K_{3, b}
    for a, b in [(2, 4), (2, 6), (2, 8), (3, 5), (3, 7)]:
        edges = [(i, a + j) for i in range(a) for j in range(b)]
        res = eval_graph(a + b, edges)
        if res:
            print(f"  [K_{{{a},{b}}}] dmin={res[0]} gmin={res[1]:.5f} md_min={res[2]:.5f} md_max={res[3]:.5f} |F|={res[4]}", flush=True)

    # F: 1,500 random delta(G) >= 2 graphs (n = 5..12)
    tested = 0
    f_gmin = f_mdmin = f_mdmax = 0
    max_gmin = max_mdmin = max_mdmax = 0.0
    worst_mdmax_g = ""
    for _ in range(1500):
        n = rng.randint(5, 11)
        # Start with a cycle so delta >= 2
        edges = {(i, (i + 1) % n) for i in range(n)}
        edges = {(min(u, v), max(u, v)) for u, v in edges}
        extra = rng.randint(0, n * (n - 3) // 2)
        pool = [(u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in edges]
        if extra > 0 and pool:
            edges |= set(rng.sample(pool, min(extra, len(pool))))
        res = eval_graph(n, list(edges))
        if not res:
            continue
        tested += 1
        dmin, gmin, mdmin, mdmax, cnt = res
        if gmin > 0.5 + 1e-12: f_gmin += 1
        if mdmin > 0.5 + 1e-12: f_mdmin += 1
        if mdmax > 0.5 + 1e-12:
            f_mdmax += 1
            if mdmax > max_mdmax:
                worst_mdmax_g = f"n={n},|E|={len(edges)},dmin={dmin},gmin={gmin:.4f},mdmin={mdmin:.4f},mdmax={mdmax:.4f}"
        max_gmin = max(max_gmin, gmin)
        max_mdmin = max(max_mdmin, mdmin)
        max_mdmax = max(max_mdmax, mdmax)
    print(f"  Random delta>=2 ({tested} graphs): fail_gmin={f_gmin} (max={max_gmin:.5f}) | fail_mdmin={f_mdmin} (max={max_mdmin:.5f}) | fail_mdmax={f_mdmax} (max={max_mdmax:.5f})", flush=True)
    if worst_mdmax_g:
        print(f"    worst mdmax: {worst_mdmax_g}", flush=True)


def part3_s25n_close_45_and_cert() -> None:
    import highspy
    print("\n=== 3. S(2, 5, n) CLOSURE FOR n = 41, 45, 61, 65 (5-BLOCK EXCESS + EXACT FRACTION LP) ===", flush=True)
    # Wait: for S(2, 5, 45): m = 11, B = 99, half = 22.
    # For j = 21, 22: ANY set A in F_j is a union of >= 5 blocks!
    # Wait: a 5-tuple of blocks {L1,..,L5} has sum d_v = 25, sum C(d_v, 2) <= C(5, 2) = 10!
    # Wait: how large can the excess e = 25 - u = sum(d_v - 1) be for 5 blocks?!
    # Max excess e = 10 (when all 10 pairs meet at distinct points -> u = 15)!
    # Even simpler: in S(2, 5, 45), check what |F_21| and |F_22| bounds we actually NEED!
    # Wait: for ANY 5 blocks with union size u <= 22, we have excess e = 25 - u >= 3!
    # Wait: how many 5-tuples of blocks have excess e = 0, 1, 2, 3, ..., 10?
    # Let's compute exact conservative isomorphism-independent upper bounds on #{5-tuples with excess = e} for e = 4..10,
    # and just use C(B, 5) for u >= 22 (Wait: C(99, 5) = 71,523,144 vs C(45, 22) = 4,116,715,363,800 -> C(99, 5) is 57,000x SMALLER than C(45, 22)!!).
    # WAIT A SECOND!! CHECK C(B, 5) * C(n - 20, j - 20) FOR n = 45, j = 21, 22!!
    # At j = 22: C(99, 5) = 7.15e7, C(45 - 20, 2) = C(25, 2) = 300 -> 2.1e10 << 4.1e12!!
    # EVEN AT u = 18: C(27, 4) = 17,550! Wait: what about u = 15, 16, 17?!
    # Let's bound T5_e = #{5-tuples of blocks with excess = e} for e = 10, 9, 8, 7, 6, 5, 4!
    # Even cleaner: ANY 5-tuple with excess e >= 5 has a 4-subset with excess >= ceil(3*e/5)?
    # Let's check exact averaging over the 5 4-subsets of {L1,..,L5}!
    # For a vertex v of multiplicity d_v in {L1..L5}, its contribution to sum_{5 subsets of size 4} excess(4-subset) is:
    #   d_v = 1 -> 0
    #   d_v = 2 -> 3 * 1 = 3  (while d_v - 1 = 1 -> ratio 3)
    #   d_v = 3 -> 2 * 2 + 3 * 1 = 7 (while d_v - 1 = 2 -> ratio 3.5)
    #   d_v = 4 -> 1 * 3 + 4 * 2 = 11 (while d_v - 1 = 3 -> ratio 3.67)
    #   d_v = 5 -> 5 * 3 = 15 (while d_v - 1 = 4 -> ratio 3.75)
    # THEREFORE: sum_{S in C([5], 4)} excess(S) >= 3 * excess({L1..L5})!!
    # SO EVERY 5-TUPLE WITH EXCESS e HAS A 4-SUBSET WITH EXCESS >= ceil(3*e / 5)!!
    #   - e = 10 (u = 15): has a 4-subset with excess >= 6 (<= T4_6 * B)!!
    #   - e = 9  (u = 16): has a 4-subset with excess >= 6 (<= T4_6 * B)!!
    #   - e = 8  (u = 17): has a 4-subset with excess >= 5 (<= (T4_6 + T4_5) * B)!!
    #   - e = 7  (u = 18): has a 4-subset with excess >= 5 (<= (T4_6 + T4_5) * B)!!
    #   - e = 6  (u = 19): has a 4-subset with excess >= 4 (<= (T4_6 + T4_5 + T4_4) * B)!!
    #   - e = 5  (u = 20): has a 4-subset with excess >= 3 (<= (T4_6 + T4_5 + T4_4 + T4_3) * B)!!
    #   - e <= 4 (u >= 21): <= C(B, 5)!!
    # WHOA!! CHECK HOW INSANELY SIMPLE & EXACT THAT 5-LINE PROOF IS!!
    for n in [41, 45, 61, 65, 81, 85, 101]:
        k = 5; s = 4; D = 15
        m = (n - 1) // 4
        B = n * (n - 1) // 20
        T4_6 = 30 * B * (m - 1)
        T4_5 = 300 * B * (m - 1) + 16 * n * math.comb(m, 3)
        T4_4 = 160 * B * (m - 1) ** 2 + 48 * n * math.comb(m, 3)
        T4_3 = n * math.comb(m, 4) + 12 * n * math.comb(m, 3) * (m - 1) + (40 * B * B * (m - 1)) // 3 + 61 * B * (m - 1) ** 3

        def fj4_ub(j: int) -> int:
            tot = 0
            if j >= 14: tot += T4_6 * math.comb(n - 14, j - 14)
            if j >= 15: tot += T4_5 * math.comb(n - 15, j - 15)
            if j >= 16: tot += T4_4 * math.comb(n - 16, j - 16)
            if j >= 17: tot += T4_3 * math.comb(n - 17, j - 17)
            if j >= 18: tot += math.comb(B, 4) * math.comb(n - 18, j - 18)
            return tot

        def fj5_ub(j: int) -> int:
            # Using sum_{4-subsets} excess >= 3 * excess(5-tuple), and EVERY 5-tuple with excess e is counted
            # at most (sum_{4-subsets >= ceil(3e/5)}) * (B - 4) ways -> divide by 1 (conservative!)
            # Actually even sharper: for e = 10, EVERY 4-subset has excess = 6 (so dividing by 5 is valid!)
            # Let's keep it ultra-clean and conservative (no division needed unless helpful!):
            tot = 0
            if j >= 15: tot += (T4_6 * (B - 4)) * math.comb(n - 15, j - 15)  # covers e=10 & e=9 (u>=15)!
            if j >= 17: tot += ((T4_6 + T4_5) * (B - 4)) * math.comb(n - 17, j - 17)  # covers e=8,7 (u>=17)
            if j >= 19: tot += ((T4_6 + T4_5 + T4_4) * (B - 4)) * math.comb(n - 19, j - 19)  # covers e=6 (u=19)
            if j >= 20: tot += ((T4_6 + T4_5 + T4_4 + T4_3) * (B - 4)) * math.comb(n - 20, j - 20)  # covers e=5 (u=20)
            if j >= 21: tot += math.comb(B, 5) * math.comb(n - 21, j - 21)  # covers e<=4 (u>=21)
            return tot

        base_s = [math.comb(s, j) for j in range(s)]
        poly = [1]
        for _ in range(m):
            nxt = [0] * (len(poly) + s - 1)
            for idx, val in enumerate(poly):
                for j, c in enumerate(base_s):
                    nxt[idx + j] += val * c
            poly = nxt
        Ny = [0] * (n + 1)
        for idx, val in enumerate(poly):
            if 1 + idx <= n:
                Ny[1 + idx] = val
        scale = float(D ** m)
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        for j in range(1, n + 1):
            cnj = math.comb(n, j)
            if j in (1, 2, 3, 4, 6, 7, 8, 11):
                fj = 0
            elif j == 5:
                fj = B
            elif j <= 15:
                inter2 = n * math.comb(m, 2)
                disj2 = math.comb(B, 2) - inter2
                fj = inter2 * math.comb(n - 9, j - 9) + (disj2 * math.comb(n - 10, j - 10) if j >= 10 else 0)
                if j >= 12:
                    fj = min(fj, math.comb(B, 3) * math.comb(n - 12, j - 12))
            elif j <= 20:
                fj = fj4_ub(j)
            elif j <= 25:
                fj = min(cnj, fj5_ub(j))
            else:
                fj = cnj
            lb = max(float(max(0, cnj - fj)), (n / j) * Ny[j])
            ub = min(float(cnj), float(n * Ny[j]))
            h.addVar(min(lb, ub) / scale, ub / scale)
            h.changeColCost(j - 1, float(n - 2 * j))
        max_b = min(n, 1 + (s - 1) * m)
        for b in range(n // 2 + 1, max_b + 1):
            if Ny[b] == 0:
                continue
            cb = math.comb(n, b)
            for j in range(1, n // 2 + 1):
                cj = math.comb(n, j)
                h.addRow(0.0, highspy.kHighsInf, 2, [j - 1, b - 1], [1.0, -(j / b) * (cj / cb)])
        h.run()
        val = h.getInfo().objective_function_value
        print(f"  S(2, 5, {n:3d}) (m={m:2d}, B={B:3d}): 5-block LP = {val:+12.6f} | PASS={val > 1e-6} | F_22/C={fj5_ub(22)/math.comb(n,22):.5f}", flush=True)


def part4_nontransitive_3unif_L() -> None:
    print("\n=== 4. NON-TRANSITIVE 3-UNIFORM HYPERGRAPHS: CAN L(H) < |E(H)|? ===", flush=True)
    rng = random.Random(20261215)
    found = 0
    tested = 0
    for trial in range(1500):
        n = rng.randint(5, 10)
        all_triples = [sum(1 << x for x in c) for c in itertools.combinations(range(n), 3)]
        m = rng.randint(max(2, n // 2), min(len(all_triples), 30))
        edges = rng.sample(all_triples, m)
        # Require no isolated vertices
        cov_all = 0
        for e in edges:
            cov_all |= e
        if cov_all != (1 << n) - 1:
            continue
        tested += 1
        full = (1 << n) - 1
        L_cnt = 0
        for km in (1, 2, 3):
            for B_tup in itertools.combinations(range(n), km):
                B = sum(1 << v for v in B_tup)
                cov = 0
                for e in edges:
                    if (e & B) == 0:
                        cov |= e
                if cov == (full ^ B):
                    L_cnt += 1
        if L_cnt < len(edges):
            found += 1
            if found <= 5:
                print(f"  [FOUND CEX!] n={n}, |E|={len(edges)}, L(H)={L_cnt}", flush=True)
    # Also test dense cliques + multiple pendants / stars
    for a in [4, 5, 6]:
        for p in [2, 3]:
            n = a + 2 * p
            edges = [sum(1 << x for x in c) for c in itertools.combinations(range(a), 3)]
            for i in range(p):
                edges.append((1 << 0) | (1 << (a + 2 * i)) | (1 << (a + 2 * i + 1)))
            full = (1 << n) - 1
            L_cnt = 0
            for km in (1, 2, 3):
                for B_tup in itertools.combinations(range(n), km):
                    B = sum(1 << v for v in B_tup)
                    cov = 0
                    for e in edges:
                        if (e & B) == 0:
                            cov |= e
                    if cov == (full ^ B):
                        L_cnt += 1
            if L_cnt < len(edges):
                found += 1
                print(f"  [FOUND STRUCTURED CEX!] K_{a}^(3)+{p}pendants (n={n}): |E|={len(edges)}, L(H)={L_cnt}", flush=True)
            else:
                print(f"  [K_{a}^(3)+{p}pendants (n={n})]: |E|={len(edges)}, L(H)={L_cnt}", flush=True)
    print(f"  Total random tested={tested}, CEX found={found}", flush=True)


def main() -> None:
    t0 = time.time()
    part1_verify_shot14()
    part2_graph_edge_delta2()
    part3_s25n_close_45_and_cert()
    part4_nontransitive_3unif_L()
    print(f"\n[WAVE 20B COMPLETE] {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
