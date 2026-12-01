# -*- coding: utf-8 -*-
"""
WAVE 21A RTX 5090 D (~8s):
  1. Verify Commander's TWO hand counterexamples:
     - (a) Non-transitive 3-uniform L(H) < |E(H)|: K_8^(3) + 2 pendants {0,8,9},{1,10,11} (n=12)!
     - (b) Global edge average (H3) > 1/2 for delta(G) >= 2: K_k of windmill hubs + m triangles each!
  2. Test Transitive k = 4 Size-Dominance:
     L_4(H) = #{B : 1 <= |B| <= 4, [n]\B in <H>_u} >= |E(H)| for vertex-transitive 4-uniform H on Z_8..Z_13!
  3. Test Non-Uniform Linear Delta(H) <= 2 WITH private vertices:
     Does EVERY minimum-size edge e of H have AVG frequency >= 1/2 (not just exists x in e)?
     Check on 1,200 random + adversarial hypergraphs (including private vertices)!
  4. Test 3D Adv Tet+3-tri+p:
     Even though m1 & m2 <= partial K failed, DOES there exist p and two copoints m1, m2 avoiding p
     such that C -> cl(C u {p}) IS INJECTIVE on down(m1 & m2)?!
"""
from __future__ import annotations

import itertools
import math
import random
import time
from typing import List, Set, Tuple


def part1_verify_hand_cexs() -> None:
    print("=== 1. VERIFY COMMANDER'S TWO HAND COUNTEREXAMPLES ===", flush=True)
    # 1a. Non-transitive 3-uniform K_8^(3) + {0,8,9} + {1,10,11} (n=12)
    n = 12
    edges = [sum(1 << x for x in c) for c in itertools.combinations(range(8), 3)]
    edges.append((1 << 0) | (1 << 8) | (1 << 9))
    edges.append((1 << 1) | (1 << 10) | (1 << 11))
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
    assert (len(edges), L_cnt) == (58, 57)
    print(f"  [1a K_8^(3)+2 pendants (n=12)] |E|={len(edges)}, L(H)={L_cnt} (L - |E| = {L_cnt - len(edges):+d}) -> CEX VERIFIED: {L_cnt < len(edges)}", flush=True)

    # 1b. Global edge average (H3) > 1/2 for delta(G) >= 2: K_k of hubs + m triangles per hub (exact analytic DP!)
    # Notice: by symmetry of K_k + m triangles per hub:
    #   If j hubs are in Y (0 <= j <= k):
    #     - If j == 0: each hub has 2^m choices for its m triangles -> (2^m)^k!
    #     - If j == 1: the 1 selected hub has NO other selected hub, so (4^m - 1) choices; remaining k-1 hubs have 2^m each!
    #     - If j >= 2: every selected hub is ALREADY covered by the other selected hubs in K_k, so 4^m choices each!
    #   WAIT A SECOND!! Exact closed-form count for ANY (k, m)!!
    for k, m in [(6, 2), (8, 2), (10, 2), (10, 3), (12, 3), (15, 3)]:
        # Count |F(G)| and sum over edges of #{Y : e <= Y}!
        # Let f0 = 2^m, f1 = 4^m, f1_iso = 4^m - 1.
        f0 = 2 ** m
        f1 = 4 ** m
        f1_iso = f1 - 1
        # Total sets by j = #hubs in Y
        tot = 0
        # For a fixed clique edge h1-h2 (both hubs in Y): j >= 2, choose j-2 other hubs!
        cnt_clique = 0
        # For a fixed spoke h-a (hub in Y AND a in Y):
        #   - j == 1 (only h in Y): a in Y means that triangle has 2 choices ({a} or {a,b}), remaining m-1 triangles have 4^(m-1) choices! (No all-empty risk since a in Y!)
        #   - j >= 2 (h in Y + >=1 other hub): 2 * 4^(m-1) for h, 4^m for other j-1 hubs, 2^m for k-j hubs!
        cnt_spoke = 0
        # For a fixed triangle base a-b (both a and b in Y):
        #   - h NOT in Y: that triangle has 1 choice ({a,b}), other m-1 triangles have 2^(m-1) choices!
        #     Subcase j == 0: 1 * 2^(m-1) * (2^m)^(k-1)
        #     Subcase j == 1 (1 other hub in Y): (k-1) * 2^(m-1) * (4^m - 1) * (2^m)^(k-2)
        #     Subcase j >= 2 (j other hubs in Y): C(k-1, j) * 2^(m-1) * (4^m)^j * (2^m)^(k-1-j)
        #   - h IN Y: that triangle has 1 choice ({a,b}), other m-1 triangles have 4^(m-1) choices (no all-empty risk since a,b in Y!)
        #     For any j >= 1 (h + j-1 other hubs): C(k-1, j-1) * 4^(m-1) * (4^m)^(j-1) * (2^m)^(k-j)
        cnt_base = 0
        for j in range(k + 1):
            c = math.comb(k, j)
            if j == 0:
                tot += f0 ** k
            elif j == 1:
                tot += k * f1_iso * (f0 ** (k - 1))
            else:
                tot += c * (f1 ** j) * (f0 ** (k - j))
                cnt_clique += math.comb(k - 2, j - 2) * (f1 ** j) * (f0 ** (k - j))
            if j >= 1:
                cnt_spoke += math.comb(k - 1, j - 1) * (2 * (4 ** (m - 1))) * (f1 ** (j - 1)) * (f0 ** (k - j))
                cnt_base += math.comb(k - 1, j - 1) * (4 ** (m - 1)) * (f1 ** (j - 1)) * (f0 ** (k - j))
            if j <= k - 1:
                if j == 0:
                    cnt_base += (2 ** (m - 1)) * (f0 ** (k - 1))
                elif j == 1:
                    cnt_base += (k - 1) * (2 ** (m - 1)) * f1_iso * (f0 ** (k - 2))
                else:
                    cnt_base += math.comb(k - 1, j) * (2 ** (m - 1)) * (f1 ** j) * (f0 ** (k - 1 - j))
        p_cl = cnt_clique / tot
        p_sp = cnt_spoke / tot
        p_ba = cnt_base / tot
        n_cl = k * (k - 1) // 2
        n_sp = 2 * m * k
        n_ba = m * k
        gavg = (n_cl * p_cl + n_sp * p_sp + n_ba * p_ba) / (n_cl + n_sp + n_ba)
        if (k, m) in ((10, 3), (15, 3)):
            assert 2 * (n_cl * cnt_clique + n_sp * cnt_spoke + n_ba * cnt_base) > (n_cl + n_sp + n_ba) * tot
        md_avg = (p_sp + p_ba) / 2
        print(f"  [1b K_{k:2d}+{m}tri (n={k*(1+2*m):3d}, |E|={n_cl+n_sp+n_ba:3d})] p_cl={p_cl:.4f} p_sp={p_sp:.4f} p_ba={p_ba:.4f} | gavg={gavg:.5f} (>0.5: {gavg>0.5}) | md_avg={md_avg:.4f}", flush=True)


def part2_transitive_k4_L4() -> None:
    print("\n=== 2. TRANSITIVE k=4 SIZE-DOMINANCE: L_4(H) >= |E(H)| ON Z_8..Z_12 ===", flush=True)
    # Test random vertex-transitive (cyclic Z_n) 4-uniform hypergraphs H on n = 8..12!
    rng = random.Random(20261220)
    tested = 0
    fails = 0
    eq_cases = 0
    for n in [8, 9, 10, 11, 12]:
        # All orbits of 4-subsets under Z_n
        seen = set()
        orbits = []
        for comb in itertools.combinations(range(n), 4):
            m0 = sum(1 << x for x in comb)
            orb = frozenset(sum(1 << ((x + s) % n) for x in comb) for s in range(n))
            if orb not in seen:
                seen.add(orb)
                orbits.append(list(orb))
        # Test single orbits AND random unions of 2..4 orbits
        samples = [[o] for o in orbits] + [rng.sample(orbits, rng.randint(2, min(4, len(orbits)))) for _ in range(30)]
        full = (1 << n) - 1
        for chosen in samples:
            edges = list({e for o in chosen for e in o})
            # Compute L_4(H) = #{B : 1 <= |B| <= 4, [n]\B in <H>_u}
            L4 = 0
            for km in (1, 2, 3, 4):
                for B_tup in itertools.combinations(range(n), km):
                    B = sum(1 << v for v in B_tup)
                    cov = 0
                    for e in edges:
                        if (e & B) == 0:
                            cov |= e
                    if cov == (full ^ B):
                        L4 += 1
            tested += 1
            if L4 < len(edges):
                fails += 1
                print(f"  [FAIL!] n={n}, |E|={len(edges)}, L4={L4}", flush=True)
            elif L4 == len(edges):
                eq_cases += 1
    print(f"  Tested {tested} Z_n 4-uniform hypergraphs (n=8..12): fails(L4 < |E|)={fails} | equalities={eq_cases}", flush=True)


def part3_nonuniform_delta2_minedge_avg() -> None:
    print("\n=== 3. NON-UNIFORM LINEAR Delta(H) <= 2 (WITH PRIVATE VERTICES): MIN-EDGE AVG FREQ >= 1/2? ===", flush=True)
    # Build arbitrary non-uniform linear Delta <= 2 hypergraphs via dual (G, a_v >= 0 private vertices)
    # Require every hyperedge v has size s_v = deg_G(v) + a_v >= 2!
    rng = random.Random(20261221)
    tested = 0
    fail_exists = 0
    fail_avg = 0
    fail_global = 0
    min_avg = 1.0
    min_exists = 1.0
    worst_desc = ""
    for trial in range(1200):
        nv = rng.randint(3, 10)  # number of hyperedges
        p = rng.uniform(0.15, 0.75)
        edges = [(u, v) for u in range(nv) for v in range(u + 1, nv) if rng.random() < p]
        deg = [0] * nv
        for u, v in edges:
            deg[u] += 1; deg[v] += 1
        # Assign private vertices a_v >= max(0, 2 - deg[v])
        a = [max(0, 2 - deg[v]) + (rng.choice([0, 0, 0, 1, 2]) if rng.random() < 0.6 else 0) for v in range(nv)]
        sizes = [deg[v] + a[v] for v in range(nv)]
        # Valid Y <= [nv]: every v in Y with a[v] == 0 must have a neighbor in Y!
        adj = [0] * nv
        for u, v in edges:
            adj[u] |= 1 << v; adj[v] |= 1 << u
        E0_mask = sum((1 << v) for v in range(nv) if a[v] == 0)
        valid_Y = []
        for y in range(1 << nv):
            ok = True
            m_check = y & E0_mask
            while m_check:
                lsb = m_check & -m_check
                v = lsb.bit_length() - 1
                if (adj[v] & y) == 0:
                    ok = False
                    break
                m_check ^= lsb
            if ok:
                valid_Y.append(y)
        cnt = len(valid_Y)
        # Vertex frequencies in H:
        #   - private vertex of v: freq = 1 - Pr(v in Y)
        #   - degree-2 vertex uv:  freq = 1 - Pr({u, v} <= Y)
        v_prob = [sum(1 for y in valid_Y if (y >> v) & 1) / cnt for v in range(nv)]
        e_prob = {(u, v): sum(1 for y in valid_Y if ((y >> u) & 1) and ((y >> v) & 1)) / cnt for u, v in edges}
        # Global max freq in H
        all_freqs = []
        for v in range(nv):
            if a[v] > 0:
                all_freqs.append(1.0 - v_prob[v])
        for e, ep in e_prob.items():
            all_freqs.append(1.0 - ep)
        if max(all_freqs) < 0.5 - 1e-12:
            fail_global += 1
        smin = min(sizes)
        # Check every minimum-size edge v (sizes[v] == smin)
        worst_e_max = 1.0
        worst_e_avg = 1.0
        for v in range(nv):
            if sizes[v] != smin:
                continue
            freqs = [1.0 - v_prob[v]] * a[v]
            for u in range(nv):
                if (adj[v] >> u) & 1:
                    key = (min(u, v), max(u, v))
                    freqs.append(1.0 - e_prob[key])
            worst_e_max = min(worst_e_max, max(freqs))
            worst_e_avg = min(worst_e_avg, sum(freqs) / len(freqs))
        tested += 1
        if worst_e_max < 0.5 - 1e-12:
            fail_exists += 1
        if worst_e_avg < 0.5 - 1e-12:
            fail_avg += 1
            if worst_e_avg < min_avg:
                worst_desc = f"nv={nv}, |E|={len(edges)}, smin={smin}, a={a}, deg={deg}, avg={worst_e_avg:.4f}, max={worst_e_max:.4f}"
        min_exists = min(min_exists, worst_e_max)
        min_avg = min(min_avg, worst_e_avg)
    print(f"  Tested {tested} non-uniform linear Delta<=2 hypergraphs: fail_Frankl={fail_global} | fail(min-edge exists>=1/2)={fail_exists} (min={min_exists:.5f}) | fail(min-edge avg>=1/2)={fail_avg} (min={min_avg:.5f})", flush=True)
    if worst_desc:
        print(f"    worst min-edge avg: {worst_desc}", flush=True)


def part4_3d_relaxed_2cop_injectivity() -> None:
    import numpy as np
    print("\n=== 4. 3D Adv Tet+3-tri+p: DOES RELAXED 2-COPOINT INJECTIVITY STILL HOLD? ===", flush=True)
    s2 = math.sqrt(8 / 9)
    s3 = math.sqrt(2 / 3)
    tet_reg = np.array([
        [0.0, 0.0, -1.0],
        [s2, 0.0, 1 / 3],
        [-s2 / 2, s3, 1 / 3],
        [-s2 / 2, -s3, 1 / 3],
    ], dtype=float)
    in_adv1 = np.array([
        [0.0, 0.0, 0.0],
        [0.12, 0.0, 0.10],
        [-0.06, 0.104, 0.10],
        [-0.06, -0.104, 0.10],
    ], dtype=float)
    pts = np.vstack([tet_reg, in_adv1])
    n = len(pts)
    covers: List[List[int]] = [[] for _ in range(n)]
    for T in itertools.combinations(range(n), 4):
        M4 = np.vstack([pts[list(T)].T, np.ones((1, 4))])
        if abs(np.linalg.det(M4)) < 1e-10:
            continue
        M4_inv = np.linalg.inv(M4)
        mask = sum(1 << i for i in T)
        for x in range(n):
            if (mask >> x) & 1:
                continue
            lam = M4_inv @ np.append(pts[x], 1.0)
            if np.all(lam >= -1e-9):
                covers[x].append(mask)
    def cl(s: int) -> int:
        changed = True
        while changed:
            changed = False
            for x in range(n):
                if not ((s >> x) & 1):
                    for cm in covers[x]:
                        if (s & cm) == cm:
                            s |= 1 << x
                            changed = True
                            break
        return s
    closed = sorted({cl(s) for s in range(1 << n)})
    full = (1 << n) - 1
    copoints = []
    for s in closed:
        if s == full:
            continue
        sups = [t for t in closed if t != s and (t & s) == s]
        min_sups = [t for t in sups if not any(t2 != t and (t & t2) == t2 for t2 in sups)]
        if len(min_sups) == 1:
            copoints.append(s)
    # Check for EVERY point p (0..7), whether ANY pair (m1, m2) of copoints avoiding p has C -> cl(C u {p}) INJECTIVE on down(m1 & m2)!
    for p in range(n):
        cops_p = [m for m in copoints if not ((m >> p) & 1)]
        ok_pairs = 0
        ok_self = 0
        for i, m1 in enumerate(cops_p):
            for j in range(i, len(cops_p)):
                m2 = cops_p[j]
                inter = m1 & m2
                downs = [c for c in closed if (c & inter) == c]
                imgs = {cl(c | (1 << p)) for c in downs}
                if len(imgs) == len(downs):
                    ok_pairs += 1
                    if i == j:
                        ok_self += 1
        print(f"  p={p} ({'bdry' if p < 4 else 'int '}): #cops_avoid_p={len(cops_p):2d} | injective (m1,m2) pairs={ok_pairs:3d} (self/del-inj={ok_self})", flush=True)


def main() -> None:
    t0 = time.time()
    part1_verify_hand_cexs()
    part2_transitive_k4_L4()
    part3_nonuniform_delta2_minedge_avg()
    part4_3d_relaxed_2cop_injectivity()
    print(f"\n[WAVE 21A COMPLETE] {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
