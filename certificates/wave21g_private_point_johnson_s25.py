# -*- coding: utf-8 -*-
"""
WAVE 21G RTX 5090 D (~5s):
  COMMANDER'S PRIVATE-POINT JOHNSON BOUND FOR S(2, 5, n)!!
  Theorem (100% isomorphism-independent, 5-line proof):
    Let A in <D>_u of size j in ANY Steiner system S(2, 5, n) (m = (n-1)/4, B = n(n-1)/20).
    Let {L_1, ..., L_t} be a MINIMAL block cover of A (A = L_1 u ... u L_t).
    Each L_i has a private point p_i in L_i \ U_{r!=i} L_r; set S = A \ {p_1,...,p_t} of size s = j - t.
    Then every L_i has |L_i n S| = 4!
    1. Johnson bound on B_4(S) = {L in D : |L n S| >= 4}:
         q(s) := |B_4(S)| <= floor((s / 4) * floor((s - 1) / 3))!
       Hence t <= q(j - t) ALWAYS! (Strictly caps t_max(j)!)
    2. Even sharper: for ANY (j, t) with s = j - t, the sum of pairwise incidences in S satisfies
         sum_{v in S} d_v = 4t  ==>  sum_{v in S} C(d_v, 2) >= r * C(q0 + 1, 2) + (s - r) * C(q0, 2),
       where 4t = q0 * s + r (0 <= r < s)!
       Wait: EVERY pair of blocks intersects in AT MOST 1 point, so sum_{v in S} C(d_v, 2) <= C(t, 2) ALWAYS!
       CHECK THAT CONVEXITY INEQUALITY:
         r * C(q0 + 1, 2) + (s - r) * C(q0, 2) <= C(t, 2)!!
       At j = 20, t = 8 (s = 12): 4*8 = 32 = 2*12 + 8 => 8*C(3,2) + 4*C(2,2) = 24 + 4 = 28 = C(8,2)!!
         Equality forces ALL C(8, 2) = 28 pairs of blocks to intersect, AND d_v in {2, 3} ONLY!
         Pick L1 (B), L2 meeting L1 (5(m-1)), and EVERY other block L3..L8 meets BOTH L1 and L2 in S:
         Wait: L1 n L2 is a single point p0 (which has d_{p0} <= 3, so at most 1 other block passes through p0!).
         Any block NOT passing through p0 meets L1 \ {p0} (4 pts) and L2 \ {p0} (4 pts) -> at most 4*4 = 16 blocks!
         Any block passing through p0: at most m - 2 blocks, and AT MOST ONE such block can exist since d_{p0} <= 3!
         So total candidates for {L3..L8} <= 16 + 1? Better: if 1 block passes through p0 (m-2 ways) and 5 meet L1\{p0}, L2\{p0} (<= C(16, 5)),
         else 6 meet L1\{p0}, L2\{p0} (<= C(16, 6)), divided by C(8, 2) = 28!
         Count <= (B * 5(m-1) / 2) * ((m - 2) * C(16, 5) + C(16, 6)) / 28!!
         For n = 45 (B=99, m=11): 2475 * (9 * 4368 + 8008) / 28 = 4,182,750 (0.00013% of C(45, 20)!!)!
    3. Compute exact universal upper bound on |F_j| for ALL j <= n/2 using:
         |F_j| <= sum_{t=1}^{t_max(j)} min( C(B, t), C(n, j - t) * C(q(j - t), t), clique_bound_if_exact )
       and CERTIFY S(2, 5, 45) (and check S(2, 5, 61..185)!) IN EXACT `fractions.Fraction` ARITHMETIC!
"""
from __future__ import annotations

import math
import time
from fractions import Fraction
from typing import List
from wave17e_s2kn_exact_rational_cert import exact_Ny, exact_dual_bound


def q_johnson(s: int) -> int:
    if s < 4:
        return 0
    return (s * ((s - 1) // 3)) // 4


def min_pair_inc(s: int, t: int) -> int:
    # Min of sum_{v=1}^s C(d_v, 2) subject to sum d_v = 4t
    if s <= 0:
        return 10 ** 18
    q0, r = divmod(4 * t, s)
    return r * math.comb(q0 + 1, 2) + (s - r) * math.comb(q0, 2)


def max_Fj_private_johnson(n: int, m: int, B: int, j: int) -> int:
    cnj = math.comb(n, j)
    if j == 0: return 1
    if j in (1, 2, 3, 4, 6, 7, 8, 11): return 0
    if j == 5: return B
    tot = 0
    for t in range(1, j + 1):
        s = j - t
        # Basic feasibility: t blocks need at least u_min(5, t) points (and 4t <= s * floor((s-1)/3))
        if s < 4:
            continue
        q = q_johnson(s)
        if t > q:
            continue
        # Convexity pairwise-intersection lower bound:
        # Every pair of blocks intersects in <= 1 pt in S, so min_pair_inc(s, t) <= C(t, 2)!
        mp = min_pair_inc(s, t)
        ct2 = math.comb(t, 2)
        if mp > ct2:
            continue
        ub = math.comb(B, t)
        ub2 = math.comb(n, s) * math.comb(q, t)
        if ub2 < ub:
            ub = ub2
        # Special EXACT-CLIQUE bound when mp == ct2 (EVERY pair of the t blocks MUST intersect inside S!!):
        if mp == ct2 and t >= 4:
            # Maximum degree of any vertex in S: since sum C(d_v, 2) == C(t, 2), if we increase max deg by 1 over q0+1,
            # sum C(d_v, 2) strictly increases! So d_max <= q0 + 1 (if r > 0) else q0!
            q0, r = divmod(4 * t, s)
            dmax = q0 + 1 if r > 0 else q0
            # Pick two blocks {L1, L2} (they MUST meet at a point p0 in S!): B * 5(m - 1) / 2 ways.
            # Remaining t - 2 blocks: at most (dmax - 2) pass through p0 (each chosen from m - 2 blocks),
            # and the rest meet both L1\{p0} and L2\{p0} (each chosen from <= 4*4 = 16 blocks)!
            # Divide by C(t, 2) since EVERY pair of the t blocks intersects!
            ways_rest = 0
            for a in range(0, min(dmax - 2, t - 2) + 1):
                b = (t - 2) - a
                if b <= 16 and a <= m - 2:
                    ways_rest += math.comb(m - 2, a) * math.comb(16, b)
            ub_cl = ((B * 5 * (m - 1)) // 2) * ways_rest // ct2
            if ub_cl < ub:
                ub = ub_cl
        # Also NEAR-CLIQUE bound when ct2 - mp <= 2 (at most 2 non-intersecting pairs among the t blocks!):
        elif ct2 - mp <= 2 and t >= 6:
            # In a graph on t vertices missing at most 2 edges, there is a vertex L1 of degree t-1 (meets ALL other t-1 blocks!)
            # and a neighbor L2 of degree >= t-2 (misses at most 1 of the remaining t-2 blocks!).
            # Even cleaner: pick {L1, L2} intersecting at p0 (B*5(m-1)/2 ways):
            #   at most 1 remaining block can miss L2 (choose it in <= B ways if needed),
            #   all others meet both L1 and L2 (either through p0 or in L1\{p0} x L2\{p0} <= 16)!
            # Actually check how many pairs {L1, L2} of degree t-1 exist: at least (t-4) vertices have deg t-1 (missing <=2 edges hits <=4 vertices!).
            # For t >= 6, at least C(t-4, 2) >= 1 pair {L1, L2} BOTH have deg t-1 -> EVERY remaining block meets BOTH L1 and L2!
            # Wait: what is max degree dmax of a vertex p0 in S when excess <= 2?
            # Moving 1 unit from q0 to q0+1 adds 1; to q0+2 adds 2 -> dmax <= q0 + 3 (conservative!).
            q0, r = divmod(4 * t, s)
            dmax = (q0 + 1 if r > 0 else q0) + 2
            ways_rest = 0
            for a in range(0, min(dmax - 2, t - 2) + 1):
                b = (t - 2) - a
                if b <= 16 and a <= m - 2:
                    ways_rest += math.comb(m - 2, a) * math.comb(16, b)
            ub_ncl = ((B * 5 * (m - 1)) // 2) * ways_rest
            if ub_ncl < ub:
                ub = ub_ncl
        tot += ub
    return min(cnj, tot)


def johnson_bounds(n):
    m = (n - 1) // 4
    block_count = n * (n - 1) // 20
    counts = exact_Ny(5, m, n)
    lower = [Fraction(0)] * (n + 1)
    upper = [Fraction(0)] * (n + 1)
    for j in range(1, n + 1):
        layer = math.comb(n, j)
        covered = max_Fj_private_johnson(n, m, block_count, j) if j <= n // 2 else layer
        upper[j] = min(Fraction(layer), Fraction(n * counts[j]))
        lower[j] = min(upper[j], max(Fraction(layer - covered), Fraction(n * counts[j], j)))
    return counts, lower, upper


def verify_small_s25n():
    for n in (21, 25, 41, 45):
        _, lower, upper = johnson_bounds(n)
        weights = [(22, 23, Fraction(1))] if n == 45 else []
        assert exact_dual_bound(n, lower, upper, weights) > 0, n
    print("S(2,5,n): exact rational witnesses passed for n = 21, 25, 41, 45.")


def main() -> None:
    import highspy

    t0 = time.time()
    print("=== COMMANDER'S PRIVATE-POINT JOHNSON BOUND ON S(2, 5, 41..101) ===", flush=True)
    k = 5; s_bl = 4; D = 15
    for n in [41, 45, 61, 65, 81]:
        m = (n - 1) // 4
        B = n * (n - 1) // 20
        Ny, lb_f, ub_f = johnson_bounds(n)

        if n in (45, 61):
            print(f"\n  [Diagnostic S(2,5,{n})] F_j / C(n, j) via Private-Point Johnson Bound:", flush=True)
            for j in range(18, n // 2 + 1):
                fj = max_Fj_private_johnson(n, m, B, j)
                print(f"    j={j:2d}: F_{j}/C({n},{j}) <= {fj / math.comb(n, j):.6f}", flush=True)

        scale = float(D ** m)
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        for j in range(1, n + 1):
            h.addVar(float(lb_f[j]) / scale, float(ub_f[j]) / scale)
            h.changeColCost(j - 1, float(n - 2 * j))
        rows = []
        max_b = min(n, 1 + (s_bl - 1) * m)
        for b in range(n // 2 + 1, max_b + 1):
            if Ny[b] == 0: continue
            cb = math.comb(n, b)
            for j in range(1, n // 2 + 1):
                cj = math.comb(n, j)
                coeff = Fraction(j * cj, b * cb)
                rows.append((j, b, coeff))
                h.addRow(0.0, highspy.kHighsInf, 2, [j - 1, b - 1], [1.0, -float(coeff)])
        h.run()
        val = h.getInfo().objective_function_value
        sol = h.getSolution()
        y_dual = [Fraction(int(round(max(0.0, d) * 1000000)), 1000000) for d in sol.row_dual]
        rc = [Fraction(n - 2 * j) for j in range(n + 1)]
        active = 0
        for (j, b, coeff), y in zip(rows, y_dual):
            if y > 0:
                active += 1
                rc[j] -= y
                rc[b] += y * coeff
        dual_obj = Fraction(0)
        for j in range(1, n + 1):
            dual_obj += rc[j] * (lb_f[j] if rc[j] >= 0 else ub_f[j])
        print(f"  >>> S(2, 5, {n:2d}): Float LP = {val:+12.6f} | EXACT FRACTION DUAL / D^m = {float(dual_obj / (D**m)):+12.6f} (active={active}, CERTIFIED={dual_obj > 0}) <<<", flush=True)
    print(f"\n[WAVE 21G COMPLETE] {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
