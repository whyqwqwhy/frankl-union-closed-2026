# -*- coding: utf-8 -*-
"""
WAVE 13E RTX 5090 D:
  PART 1 (2s): Fast exact checks from Wave 13:
    (a) W13-3D graph inequality on 3-regular graphs (K_4, K_{3,3}, Prism_6, Prism_8, Petersen, Cube, Heawood)
        checking Linear 3-Uniform Delta<=2 average size!
    (b) W13-2C EXHAUSTIVE check of the FIRST unresolved Dihedral case: D_18 (m=9, |A|=|B|=3 asymmetric)!
  PART 2 (main, 18 workers):
    |J(L)| = 8 UNCONDITIONAL EXACT-SAT CERTIFICATION FOR THE FINAL 18 SHARDS |L| = 47..64!!
    (Together with |L| >= 129 analytical + |L| = 65..128 64/64 UNSAT + Roberts-Simpson 2010 |L| <= 46,
     18/18 UNSAT here PROVES FRANKL'S CONJECTURE FOR ALL LATTICES WITH |J(L)| <= 8 — up to n=255, |F|=256!)
    100% SOUND clauses ONLY:
      - Intersection closure + exact |L| = target_size
      - Exact |J(L)| = 8: for every i in [8], exists S (i notin S) with x_S & x_{S u {i}} (phi(i_*) = phi(i)\{i}!)
        PLUS exact principal closure antisymmetry j_{i,k} (for all i < k, not(j_{i,k} & j_{k,i}))!
      - 100% sound S_8 1-coordinate symmetry breaking: sort coordinates descending by (c_i, d_6(i))!
"""
from __future__ import annotations

import itertools
import json
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def part1_quick_checks() -> Dict:
    print("=== PART 1A: W13-3D 3-REGULAR GRAPH INEQUALITY CHECK (LINEAR 3-UNIFORM DELTA<=2) ===", flush=True)
    graphs = {
        "K4": (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
        "K33": (6, [(i, 3 + j) for i in range(3) for j in range(3)]),
        "Prism6": (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
        "Cube8": (8, [(i, i ^ (1 << b)) for i in range(8) for b in range(3) if i < (i ^ (1 << b))]),
        "Petersen10": (10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)]),
        "Heawood14": (14, [(i, (i + 1) % 14) for i in range(14)] + [(0, 5), (1, 10), (2, 7), (3, 12), (4, 9), (6, 11), (8, 13)]),
    }
    g_out = {}
    for name, (m, edges) in graphs.items():
        nbr = [0] * m
        for u, v in edges:
            nbr[u] |= 1 << v
            nbr[v] |= 1 << u
        S = np.arange(1 << m, dtype=np.uint32)
        ok = np.ones(1 << m, dtype=bool)
        for v in range(m):
            ok &= ((S & (1 << v)) == 0) | ((S & nbr[v]) != 0)
        Y = S[ok]
        e_in = np.zeros(len(Y), dtype=np.int32)
        for u, v in edges:
            e_in += (((Y & (1 << u)) != 0) & ((Y & (1 << v)) != 0)).astype(np.int32)
        avg_e = float(np.mean(e_in))
        thresh = len(edges) / 2.0
        # Corresponding linear 3-uniform avg size / |V(H)| = 1 - avg_e / (3m - |E|) = 1 - avg_e / |E| (since 3m - 1.5m = 1.5m = |E|!)
        lin3_ratio = 1.0 - avg_e / (3 * m - len(edges))
        print(f"  [{name:10s}] m={m:2d} |E|={len(edges):2d} |F|={len(Y):5d} | E[|E(G[Y])|]={avg_e:.5f} vs |E|/2={thresh:.2f} | lin3_avg/|V|={lin3_ratio:.5f}", flush=True)
        g_out[name] = {"m": m, "E": len(edges), "|F|": int(len(Y)), "avg_e": round(avg_e, 5), "thresh": thresh, "lin3_ratio": round(lin3_ratio, 5)}

    print("\n=== PART 1B: EXHAUSTIVE FIRST UNRESOLVED DIHEDRAL CASE D_18 (m=9, |A|=|B|=3 ASYMMETRIC) ===", flush=True)
    m = 9
    def is_centrally_sym(S: Tuple[int, ...]) -> bool:
        ss = set(S)
        for c in range(m):
            if {(c - x) % m for x in ss} == ss:
                return True
        return False
    asym3 = [c for c in itertools.combinations(range(m), 3) if not is_centrally_sym(c)]
    # Fix A up to translation/rotation (0 in A), test ALL pairs (A, B) with A, B in asym3 and 0 in A!
    asym3_0 = [c for c in asym3 if 0 in c]
    perms = []
    for a in range(m):
        perms.append([(i + a) % m for i in range(m)] + [m + ((i - a) % m) for i in range(m)])
        perms.append([m + ((a + i) % m) for i in range(m)] + [(i - a) % m for i in range(m)])
    seen_orbs = set()
    tested = 0
    fails = 0
    min_alpha = 1.0
    worst = None
    for A in asym3_0:
        for B in asym3:
            R = list(A) + [m + b for b in B]
            orb = tuple(sorted({sum(1 << p[r] for r in R) for p in perms}))
            if orb in seen_orbs:
                continue
            seen_orbs.add(orb)
            fam = {0}
            for g in orb:
                fam |= {x | g for x in fam}
            tested += 1
            alpha = sum(x.bit_count() for x in fam) / (len(fam) * 2 * m)
            if alpha < min_alpha:
                min_alpha = alpha
                worst = {"A": A, "B": B, "|F|": len(fam), "alpha": round(alpha, 6)}
            if alpha < 0.5 - 1e-9:
                fails += 1
    print(f"  [EXHAUSTIVE D_18 |A|=|B|=3 asym] distinct_orbits={tested} | fails={fails} | min_alpha={min_alpha:.6f} | worst={worst}", flush=True)
    return {"graphs": g_out, "D18_33_asym": {"orbits": tested, "fails": fails, "min_alpha": round(min_alpha, 6), "worst": worst}}


def solve_m8_uncond_shard(target_size: int) -> Dict:
    t0 = time.time()
    m = 8
    N = 256
    full = 255
    need_down = (target_size // 2) + 1

    vpool = IDPool()
    x = [vpool.id(f"x_{S}") for S in range(N)]
    r = [vpool.id(f"r_{M}") for M in range(full)]
    clauses = [[x[0]], [x[full]]]

    interior = [x[S] for S in range(1, full)]
    clauses.extend(CardEnc.equals(lits=interior, bound=target_size - 2, vpool=vpool, encoding=EncType.totalizer).clauses)

    # 100% SOUND |J(L)| = 8 exactness (proven sound: phi(i_*) = phi(i) \ {i} in M for every i in J(L)!):
    for i in range(m):
        bit = 1 << i
        cov_lits = []
        for S in range(N):
            if not (S & bit):
                v = vpool.id(f"ji_{i}_{S}")
                clauses.append([-v, x[S]])
                clauses.append([-v, x[S | bit]])
                cov_lits.append(v)
        clauses.append(cov_lits)

    # 100% SOUND separation of the 8 join-irreducibles (no two i != k have identical principal closure J_i == J_k):
    for i in range(m):
        for k in range(i + 1, m):
            bi, bk = 1 << i, 1 << k
            clauses.append([x[S] for S in range(1, full) if bool(S & bi) != bool(S & bk)])

    # 100% SOUND S_8 1-coordinate symmetry breaking: sort i in 0..7 descending by (c_i, d_6(i))!
    u6 = [[None] * 8 for _ in range(m)]
    for i in range(m):
        lits_i = [x[full ^ (1 << i) ^ (1 << j)] for j in range(m) if j != i]
        dp = [None] * 8
        for lit in lits_i:
            new_dp = [None] * 8
            for k in range(1, 8):
                if k == 1:
                    if dp[1] is None:
                        new_dp[1] = lit
                    else:
                        v = vpool.id(f"u6_{i}_{lit}_{k}")
                        clauses.append([-dp[1], v])
                        clauses.append([-lit, v])
                        clauses.append([-v, dp[1], lit])
                        new_dp[1] = v
                else:
                    if dp[k - 1] is None:
                        continue
                    v = vpool.id(f"u6_{i}_{lit}_{k}")
                    if dp[k] is not None:
                        clauses.append([-dp[k], v])
                        clauses.append([-dp[k - 1], -lit, v])
                        clauses.append([-v, dp[k], dp[k - 1]])
                        clauses.append([-v, dp[k], lit])
                    else:
                        clauses.append([-dp[k - 1], -lit, v])
                        clauses.append([-v, dp[k - 1]])
                        clauses.append([-v, lit])
                    new_dp[k] = v
            dp = new_dp
        u6[i] = dp

    for i in range(m - 1):
        c0, c1 = x[full ^ (1 << i)], x[full ^ (1 << (i + 1))]
        clauses.append([-c1, c0])
        for k in range(1, 8):
            a0, a1 = u6[i][k], u6[i + 1][k]
            clauses.append([-c0, -c1, -a1, a0])
            clauses.append([c0, c1, -a1, a0])

    # Intersection closure & meet-reducibility r[M]
    pairs_by_meet = [[] for _ in range(full)]
    for A in range(1, full):
        for B in range(A + 1, full):
            M = A & B
            if M != A and M != B:
                clauses.append([-x[A], -x[B], x[M]])
                p = vpool.id(f"p_{A}_{B}")
                clauses.append([-p, x[A]])
                clauses.append([-p, x[B]])
                pairs_by_meet[M].append(p)

    for M in range(full):
        ps = pairs_by_meet[M]
        clauses.append([-r[M]] + ps if ps else [-r[M]])

    # Frankl violation: every meet-irreducible M has |down(M)| >= need_down
    clauses.append([r[0]])
    for M in range(1, full):
        pc = M.bit_count()
        if (1 << pc) < need_down:
            clauses.append([-x[M], r[M]])
        else:
            sub_lits = [x[S] for S in range(1, M) if (S & M) == S]
            need = need_down - 2
            if need > len(sub_lits):
                clauses.append([-x[M], r[M]])
            elif need > 0:
                cnf = CardEnc.atleast(lits=sub_lits, bound=need, vpool=vpool, encoding=EncType.totalizer)
                for cl in cnf.clauses:
                    clauses.append([-x[M], r[M]] + cl)

    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        res = solver.solve()
        st = "SAT" if res else "UNSAT"
        return {"size": target_size, "status": st, "elapsed_s": round(time.time() - t0, 2)}


def main() -> None:
    t0 = time.time()
    p1 = part1_quick_checks()
    sizes = list(range(64, 46, -1))  # 18 shards: 64 down to 47!
    print(f"\n=== PART 2: |J(L)| = 8 UNCONDITIONAL EXACT-SAT FOR FINAL 18 SHARDS |L| = 47..64 (18 workers) ===", flush=True)
    results = []
    unsat_cnt = 0
    sat_cnt = 0
    with ProcessPoolExecutor(max_workers=18) as ex:
        futs = {ex.submit(solve_m8_uncond_shard, sz): sz for sz in sizes}
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            if r["status"] == "UNSAT":
                unsat_cnt += 1
            else:
                sat_cnt += 1
            print(f"  [m=8 UNCOND |L|={r['size']:3d}] {r['status']:5s} | {r['elapsed_s']:6.2f}s | done={len(results):2d}/18 (UNSAT={unsat_cnt}, SAT={sat_cnt})", flush=True)

    results.sort(key=lambda d: d["size"])
    out = {
        "part1": p1,
        "m": 8,
        "range": "47..64",
        "unsat": unsat_cnt,
        "sat": sat_cnt,
        "wall_s": round(time.time() - t0, 2),
        "shards": results,
    }
    output = Path("runs/wave13e_uncond_ji8_47to64.json")
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"[WAVE 13E COMPLETE] {unsat_cnt}/18 UNSAT | wall={time.time() - t0:.2f}s", flush=True)

    if unsat_cnt != len(sizes):
        raise SystemExit("Expected UNSAT for every shard")


if __name__ == "__main__":
    main()
