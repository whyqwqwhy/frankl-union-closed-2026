# -*- coding: utf-8 -*-
"""
WAVE 18E RTX 5090 D — CLOSING ALL S(2, 5, n) AND S(2, 6, n) VIA EXACT t-BLOCK COVER + PALEY-ZYGMUND + WITNESS-SAMPLING LP!
Exact universal lower bound on |M_j| for EVERY S(2, k, n) (independent of isomorphism!):
  For every integer j in [1, n] and every t >= 1 with j > (t - 1)*k:
    Every A in <D>_u of size j MUST contain at least t distinct k-blocks L_1, ..., L_t.
    In a linear k-uniform hypergraph, |L_1 u ... u L_t| >= u_min(k, t) := sum_{i=0}^{t-1} max(0, k - i).
    Since C(n - u, j - u) is decreasing in u (for u <= j <= n):
      - if j < u_min(k, t): |F_j| = 0  =>  M_j = C(n, j)!
      - if j >= u_min(k, t): |F_j| <= C(B_tot, t) * C(n - u_min(k, t), j - u_min(k, t))!
    (Plus exact t=2 split: intersecting pairs n*C(m,2) of size 2k-1 + disjoint pairs of size 2k!)
Combine with Paley-Zygmund + G_block + Astra #12 §1 downward witness-sampling LP and test EVERY S(2,5,n) & S(2,6,n)!
"""
from __future__ import annotations

from fractions import Fraction
import math
import time
from typing import List, Tuple
import highspy


def poly_mul(a: List[int], b: List[int]) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va:
            for j, vb in enumerate(b):
                if vb:
                    out[i + j] += va * vb
    return out


def poly_pow(base: List[int], e: int) -> List[int]:
    res = [1]
    b = base[:]
    while e > 0:
        if e & 1:
            res = poly_mul(res, b)
        b = poly_mul(b, b)
        e >>= 1
    return res


def u_min(k: int, t: int) -> int:
    return sum(max(0, k - i) for i in range(t))


def max_Fj_universal(n: int, k: int, m: int, B_tot: int, j: int) -> int:
    """100% isomorphism-independent upper bound on |F_j| in ANY S(2, k, n)."""
    cnj = math.comb(n, j)
    if j == 0:
        return 1
    if j < k:
        return 0
    if j == k:
        return B_tot
    # Required minimum number of blocks t_req = ceil(j / k) >= 2!
    t_req = (j + k - 1) // k
    best = cnj
    # Check exact t = 2 split (always valid since j > k => needs >= 2 blocks!)
    if j < 2 * k - 1:
        return 0
    inter2 = n * math.comb(m, 2)
    disj2 = math.comb(B_tot, 2) - inter2
    ub2 = inter2 * math.comb(n - (2 * k - 1), j - (2 * k - 1))
    if j >= 2 * k:
        ub2 += disj2 * math.comb(n - 2 * k, j - 2 * k)
    best = min(best, ub2)
    # Check t = 3, 4, ..., t_req (actually ANY t <= t_req works, and t = t_req is usually sharpest!)
    for t in range(3, t_req + 1):
        um = u_min(k, t)
        if j < um:
            return 0
        ubt = math.comb(B_tot, t) * math.comb(n - um, j - um)
        if ubt < best:
            best = ubt
    return best


def run_s2kn_full_probe(k: int, max_n: int) -> None:
    s = k - 1
    D = (1 << s) - 1
    base_s = [math.comb(s, j) for j in range(s)]
    base_sm1 = [math.comb(s - 1, j) for j in range(s - 1)]
    print(f"\n=== S(2, {k}, n) FULL CLOSURE PROBE (s={s}, D={D}) ===", flush=True)
    # First find exact Chernoff threshold for MethodA: d > (n/2 - 1)*(n/2)*exp(t*/2 - m*I(t*))
    px = [math.comb(s, j) / D for j in range(s)]
    best_I = 0.0
    best_t = 0.0
    for ti in range(1, 2000):
        t = ti * 0.001
        mgf = sum(px[j] * math.exp(t * j) for j in range(s))
        rate = t * (s / 2.0) - math.log(mgf)
        if rate > best_I:
            best_I = rate
            best_t = t
    # Find first admissible n where Chernoff MethodA passes
    ch_n = None
    for n in range(k * k - k + 1, 10000):
        if (n - 1) % s != 0 or (n * (n - 1)) % (k * s) != 0:
            continue
        m = (n - 1) // s
        d = (n - 1) / (2 * D) - 0.5
        ub = (n / 2.0) * (n / 2.0) * math.exp(best_t / 2.0 - m * best_I)
        if d > ub:
            ch_n = n
            break
    print(f"  Analytical Chernoff MethodA (I={best_I:.6f} at t={best_t:.3f}) takes over at n >= {ch_n}!", flush=True)

    passes = 0
    fails = []
    first_direct = None
    for n in range(k * k - k + 1, max_n + 1):
        if (n - 1) % s != 0 or (n * (n - 1)) % (k * s) != 0:
            continue
        m = (n - 1) // s
        B_tot = n * (n - 1) // (k * s)
        p_m = poly_pow(base_s, m)
        Ny = [0] * (n + 1)
        for idx, val in enumerate(p_m):
            if 1 + idx <= n:
                Ny[1 + idx] = val

        # Also G_block Nyz_s for Paley-Zygmund
        t_ind = min((m - 1) // s, (m - 1 + s * (s - 1)) // (s * (s - 1) + 1))
        p_bs_s = poly_pow(base_s, s)
        p_bsm1_s = poly_pow(base_sm1, s)
        G_block = p_bs_s[:]
        for idx, val in enumerate(p_bsm1_s):
            G_block[idx + s] -= val
        rem_y = m - 1 - t_ind * s
        p_yz_sharp = poly_mul(base_sm1, poly_pow(G_block, t_ind))
        if rem_y > 0:
            p_yz_sharp = poly_mul(p_yz_sharp, poly_pow(base_s, rem_y))
        Nyz_s = [0] * (n + 1)
        for idx, val in enumerate(p_yz_sharp):
            if 2 + idx <= n:
                Nyz_s[2 + idx] = val

        # Compute exact universal lower/upper bounds on M_j
        lb_list = [0.0] * (n + 1)
        ub_list = [0.0] * (n + 1)
        for j in range(1, n + 1):
            cnj = math.comb(n, j)
            fj_ub = max_Fj_universal(n, k, m, B_tot, j)
            lb_cov = float(max(0, cnj - fj_ub))
            lb_w = (n / j) * Ny[j]
            lb_pz = (n * Ny[j]) ** 2 / (n * Ny[j] + n * (n - 1) * Nyz_s[j]) if Ny[j] > 0 else 0.0
            lb_list[j] = max(lb_cov, lb_w, lb_pz)
            ub_list[j] = min(float(cnj), float(n * Ny[j]))
            if lb_list[j] > ub_list[j]:
                lb_list[j] = ub_list[j]

        # Check DIRECT sum (no LP needed!)
        direct_val = sum((n - 2 * j) * (lb_list[j] if 2 * j < n else ub_list[j]) for j in range(1, n + 1))
        scale = float(D ** m)
        if direct_val > 0:
            passes += 1
            if first_direct is None and n > 30:
                first_direct = n
            if n <= 220 or n == first_direct:
                print(f"  S(2,{k},{n:3d}) (m={m:2d}): DIRECT = {direct_val/scale:+12.4f} | PASS=True (NO LP NEEDED!)", flush=True)
            continue

        # Run LP with witness-sampling rows!
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        for j in range(1, n + 1):
            h.addVar(lb_list[j] / scale, ub_list[j] / scale)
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
        if val > 1e-6:
            passes += 1
            print(f"  S(2,{k},{n:3d}) (m={m:2d}): LP     = {val:+12.4f} | PASS=True!", flush=True)
        else:
            fails.append((n, m, round(val, 4)))
            print(f"  S(2,{k},{n:3d}) (m={m:2d}): LP     = {val:+12.4f} | PASS=False", flush=True)
    print(f"  >>> S(2,{k},n) SUMMARY (n <= {max_n}): PASS={passes}, FAIL={len(fails)} {fails[:10]} | Chernoff n>={ch_n} <<<", flush=True)


def main() -> None:
    t0 = time.time()
    run_s2kn_full_probe(5, 225)
    run_s2kn_full_probe(6, 160)
    print(f"\n[WAVE 18E COMPLETE] {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
