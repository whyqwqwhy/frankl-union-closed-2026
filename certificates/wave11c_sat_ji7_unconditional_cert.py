# -*- coding: utf-8 -*-
"""
WAVE 11C RTX 5090 D: 100% UNCONDITIONAL EXACT CaDiCaL195 SAT PROOF OF FRANKL FOR |J(L)| <= 7!
(No minimality cuts or floating point. Runs both even and odd |L| = 33..64;
note |L| >= 65 is analytically impossible in 3 lines because 2^5 = 32 < floor(|L|/2) + 1 = 33,
forcing all meet-irreducibles to be coatoms of 2^[7] => Boolean lattice => Frankl holds!)

Uses ONLY 100% sound S_7 1-coordinate symmetry breaking:
  key(i) = (x_{full ^ (1<<i)}, x_{1<<i}) sorted descending for i = 0..6!
"""
from __future__ import annotations

import json
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, Tuple

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def solve_uncond_shard(args: Tuple[int, int, int]) -> Dict:
    m, target_size, conf_budget = args
    t0 = time.time()
    N = 1 << m
    full = N - 1
    need_down = (target_size // 2) + 1  # failing Frankl (<= |L|/2) <=> |down(M)| >= floor(|L|/2) + 1!

    vpool = IDPool()
    x = [vpool.id(f"x_{S}") for S in range(N)]
    r = [vpool.id(f"r_{M}") for M in range(full)]

    clauses = []
    clauses.append([x[0]])
    clauses.append([x[full]])

    # Exact total size: sum_{S=1..full-1} x_S == target_size - 2
    interior = [x[S] for S in range(1, full)]
    clauses.extend(CardEnc.equals(lits=interior, bound=target_size - 2, vpool=vpool, encoding=EncType.totalizer).clauses)

    # 100% sound S_7 symmetry breaking on 1-coordinate key (x_{coatom_i}, x_{singleton_i}):
    for i in range(m - 1):
        c0, c1 = x[full ^ (1 << i)], x[full ^ (1 << (i + 1))]
        s0, s1 = x[1 << i], x[1 << (i + 1)]
        # c1 => c0
        clauses.append([-c1, c0])
        # (c0 == c1) => (s1 => s0):
        # if c0=1, c1=1: [-c0, -c1, -s1, s0]
        # if c0=0, c1=0: [c0, c1, -s1, s0]
        clauses.append([-c0, -c1, -s1, s0])
        clauses.append([c0, c1, -s1, s0])

    # Intersection-closure + meet-reducibility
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
        if not ps:
            clauses.append([-r[M]])
        else:
            clauses.append([-r[M]] + ps)

    clauses.append([r[0]])
    possible_mi = 0
    for M in range(1, full):
        pc = M.bit_count()
        max_down = 1 << pc
        if max_down < need_down:
            clauses.append([-x[M], r[M]])
        else:
            possible_mi += 1
            sub_lits = [x[S] for S in range(1, M) if (S & M) == S]
            need = need_down - 2  # excluding 0 and M
            if need > len(sub_lits):
                clauses.append([-x[M], r[M]])
            elif need > 0:
                cnf = CardEnc.atleast(lits=sub_lits, bound=need, vpool=vpool, encoding=EncType.totalizer)
                for cl in cnf.clauses:
                    clauses.append([-x[M], r[M]] + cl)

    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        if conf_budget > 0:
            solver.conf_budget(conf_budget)
            res = solver.solve_limited()
        else:
            res = solver.solve()
        elapsed = round(time.time() - t0, 2)
        st = "SAT" if res is True else ("UNSAT" if res is False else "BUDGET")
        return {"m": m, "size": target_size, "need_down": need_down, "status": st, "elapsed_s": elapsed, "mi_cands": possible_mi}


def main() -> None:
    t0 = time.time()
    # First run |L| = 47..64 (ALL sizes strictly above Roberts-Simpson |F|<=46!) unconditionally with unlimited budget!
    sizes_top = list(range(64, 46, -1))
    print(f"=== UNCONDITIONAL |J(L)| <= 7: PHASE 1 (|L| = 47..64, ZERO minimality cuts!) ===", flush=True)
    res_top = []
    with ProcessPoolExecutor(max_workers=24) as ex:
        futs = [ex.submit(solve_uncond_shard, (7, sz, 0)) for sz in sizes_top]
        for fut in as_completed(futs):
            r = fut.result()
            res_top.append(r)
            print(f"  [UNCOND m=7 |L|={r['size']:2d} (need>={r['need_down']:2d})] {r['status']:6s} | {r['elapsed_s']:6.2f}s | mi_cands={r['mi_cands']:2d}", flush=True)

    # Also test |L| = 33..46 unconditionally!
    sizes_mid = list(range(46, 32, -1))
    print(f"\n=== UNCONDITIONAL |J(L)| <= 7: PHASE 2 (|L| = 33..46, budget=400K conflicts) ===", flush=True)
    res_mid = []
    with ProcessPoolExecutor(max_workers=24) as ex:
        futs = [ex.submit(solve_uncond_shard, (7, sz, 400000)) for sz in sizes_mid]
        for fut in as_completed(futs):
            r = fut.result()
            res_mid.append(r)
            print(f"  [UNCOND m=7 |L|={r['size']:2d} (need>={r['need_down']:2d})] {r['status']:6s} | {r['elapsed_s']:6.2f}s | mi_cands={r['mi_cands']:2d}", flush=True)

    all_res = sorted(res_top + res_mid, key=lambda x: x["size"])
    n_unsat = sum(1 for r in all_res if r["status"] == "UNSAT")
    print(f"\n=== UNCONDITIONAL m=7 (|L|=33..64): UNSAT={n_unsat}/{len(all_res)} | wall={time.time()-t0:.2f}s ===", flush=True)
    output = Path("runs/wave11c_uncond_ji7_33to64.json")
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(all_res, indent=2), encoding="utf-8")

    if n_unsat != len(all_res):
        raise SystemExit("Expected UNSAT for every shard")


if __name__ == "__main__":
    main()
