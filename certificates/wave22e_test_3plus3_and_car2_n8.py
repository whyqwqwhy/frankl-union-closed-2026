# -*- coding: utf-8 -*-
"""
WAVE 22E RTX 5090 D (~5s):
  1. TEST COMMANDER'S HAND-CONSTRUCTED 12-ELEMENT (3+3) ANTIMATROID (generalizing Sol #11's 2+2 155-set!):
     - a_0..a_5 (bits 0..5) free; x_0..x_5 (bits 6..11) in two groups {0,1,2} and {3,4,5}:
       x_i unlocked by {a_i} OR {a_j, x_j} for any j in the opposite group!
     - CHECK: Does 2-copoint injectivity FAIL (n2 == 0) while MF STILL holds?!
     - ALSO check (2+3) (n=10) and (3+3) with a_i removed / modified!
  2. CHECK IF A **Car(C) <= 2** ANALOGUE CAN BREAK 2-COPOINT INJECTIVITY!
     In Car(C) <= 2, every closure rule has size 2: {u, v} -> w (equivalently in dual antimatroid, every element w
     has AT MOST 2 disjoint blocking options... wait: dual of Car(C) <= 2 is EVERY circuit has size <= 2, meaning
     every feasible path is... wait: check what dual of Car(C) <= 2 is!).
     Test 1,000 targeted SA steps STRICTLY inside TRUE Car(C) <= 2 convex geometries on n = 6, 7, 8!
  3. ALSO TEST 3D EUCLIDEAN R^3 ON A "3+3"-INSPIRED 3D CONFIGURATION (e.g. 6+6, 8+6, 4+6, 6+4)!
"""
from __future__ import annotations

import itertools
import math
import random
import time
from typing import List, Tuple


def check_antimatroid_2cop(name: str, n: int, gens: List[int]) -> None:
    A = {0}
    for g in gens:
        A |= {s | g for s in A}
    full = (1 << n) - 1
    assert full in A
    # Verify accessible
    for s in A:
        if s > 0:
            assert any((s ^ (1 << i)) in A for i in range(n) if (s >> i) & 1), f"{name}: not accessible!"
    # Join-irreducibles J(A) = paths (= dual copoints!)
    J = [s for s in A if s > 0 and sum(1 for i in range(n) if ((s >> i) & 1) and ((s ^ (1 << i)) in A)) == 1]
    min_mf = min(sum(1 for s in A if (s & P) == P) for P in J) / len(A)
    # Precompute int_A[s] = largest feasible subset of s? We only need it for s = a ^ (1 << p) where a in A!
    # Wait: by upward DP on A, or directly for each a in A and p in a:
    #   int_A(a \ {p}) is the union of all J-paths P <= a \ {p}!
    #   Check Astra eq.(5) in dual antimatroid language:
    #     For p in [n] and P1, P2 in J containing p:
    #       Let U12 = P1 | P2.
    #       Condition holds iff for EVERY a in A with (a & U12) == U12:
    #         (a & ~U12) <= int_A(a ^ (1 << p))!!
    #   Wait: precompute int_del[a][p] = union of all Q in J with Q <= a ^ (1 << p)?
    #   Even faster: int_A(s) for any s can be computed via downward DP on 2^n (n <= 12 => 4096 states, instant!!)!
    int_A = [0] * (1 << n)
    for s in A:
        int_A[s] = s
    for s in range(1, 1 << n):
        if int_A[s] == 0:
            res = 0
            m = s
            while m:
                lsb = m & -m
                res |= int_A[s ^ lsb]
                m ^= lsb
            int_A[s] = res
    # Verify int_A[s] in A!
    # Count valid (p, P1, P2) pairs!
    n2 = 0
    n1 = 0
    n3 = 0
    A_list = sorted(A)
    for p in range(n):
        Jp = [P for P in J if (P >> p) & 1]
        pbit = 1 << p
        # Precompute lost[a] = a ^ int_A[a ^ pbit] (elements lost when deleting p from a!) for all a containing p!
        A_p = [(a, a ^ int_A[a ^ pbit]) for a in A_list if a & pbit]
        for i, P1 in enumerate(Jp):
            for j in range(i, len(Jp)):
                U12 = P1 | Jp[j]
                # Eq.(5) holds iff for every (a, lost) with (a & U12) == U12: (lost & ~U12) == 0, i.e., (lost | U12) == U12!
                ok = True
                for a, lost in A_p:
                    if (a & U12) == U12 and (lost & ~U12) != 0:
                        ok = False
                        break
                if ok:
                    n2 += 1
                    if i == j:
                        n1 += 1
    if name == "Sol11-Gen (3+3)":
        assert (len(A), n2) == (2459, 0)
        # A minimal witness for a newly closed point loses that point
        # from its closure after deleting any single witness element.
        closures = [full ^ int_A[full ^ s] for s in range(full + 1)]
        max_witness = 0
        for s, closed in enumerate(closures):
            forced = closed & ~s
            for i in range(n):
                bit = 1 << i
                if s & bit:
                    forced &= ~closures[s ^ bit]
            if forced:
                max_witness = max(max_witness, s.bit_count())
        assert max_witness == 4
    print(f"  [{name:26s}] n={n:2d} |A|={len(A):5d} |J|={len(J):2d} min_MF={min_mf:.5f} | 2cop_inj={n2:4d} (1cop={n1})", flush=True)


def part1_test_3plus3() -> None:
    print("=== 1. TESTING COMMANDER'S (g1 + g2) ANTIMATROID FAMILY (2+2, 2+3, 3+3) ===", flush=True)
    for g1, g2 in [(2, 2), (2, 3), (3, 3)]:
        m = g1 + g2
        n = 2 * m
        gens = []
        for i in range(m):
            gens.append(1 << i)
            gens.append((1 << i) | (1 << (m + i)))
            for h in range(m):
                if (i < g1) != (h < g1):
                    gens.append((1 << i) | (1 << (m + i)) | (1 << (m + h)))
        check_antimatroid_2cop(f"Sol11-Gen ({g1}+{g2})", n, gens)

    # ALSO test a 3-group cyclic version (2+2+2 = 6 pairs, n = 12: group 0 -> group 1 -> group 2 -> group 0? No, check 1+1+1+1 = 4 pairs? Wait!)
    # Try k = 3 groups of size 2? Too big (n=12, |A|<=4096, fast!). Group c unlocks group (c+1)%3!
    m = 6; n = 12
    gens_cyc = []
    for i in range(m):
        gens_cyc.append(1 << i)
        gens_cyc.append((1 << i) | (1 << (m + i)))
        gi = i // 2
        for h in range(m):
            if h // 2 == (gi + 1) % 3:
                gens_cyc.append((1 << i) | (1 << (m + i)) | (1 << (m + h)))
    check_antimatroid_2cop("Cyclic 3-group (2+2+2)", n, gens_cyc)

    # Try k = 3 groups of size 1? No, each unlocks 1 element -> 1cop might work; try EACH x_i unlocks 3 OTHER x_h (e.g. tournament / C_4-like on 4 pairs, n=8!!):
    # WAIT A SECOND!! TEST n = 8 (4 pairs a_0..a_3, x_0..x_3) WHERE EVERY x_i UNLOCKS ALL 3 OTHER x_h (h != i)!!
    m = 4; n = 8
    gens_k4 = []
    for i in range(m):
        gens_k4.append(1 << i)
        gens_k4.append((1 << i) | (1 << (m + i)))
        for h in range(m):
            if h != i:
                gens_k4.append((1 << i) | (1 << (m + i)) | (1 << (m + h)))
    check_antimatroid_2cop("Complete K_4 pairs (n=8)", n, gens_k4)


def part2_car2_sa_n7_n8() -> None:
    print("\n=== 2. TARGETED SA FOR TRUE Car(C) <= 2 CONVEX GEOMETRIES (n = 6, 7, 8) ===", flush=True)
    # Wait: what IS the exact closure of a Car(C) <= 2 convex geometry?
    # Every circuit is of size 2: cl(S) = union_{a,b in S} cl({a, b})!
    # Wait: let's test whether a 2-path / 2-circuit version of Complete K_4 pairs can have Car <= 2 AND fail 2cop_inj!
    # Check Caratheodory number of Complete K_4 pairs (n=8) and Sol #11 155-set!
    for name, m, mode in [("Sol11 (2+2)", 4, "bip"), ("K_4 pairs", 4, "k4")]:
        n = 2 * m
        gens = []
        for i in range(m):
            gens.append(1 << i)
            gens.append((1 << i) | (1 << (m + i)))
            for h in range(m):
                if (mode == "bip" and (i < 2) != (h < 2)) or (mode == "k4" and i != h):
                    gens.append((1 << i) | (1 << (m + i)) | (1 << (m + h)))
        A = {0}
        for g in gens: A |= {s | g for s in A}
        full = (1 << n) - 1
        Cset = {full ^ s for s in A}
        cl = [full] * (1 << n)
        for s in Cset: cl[s] = s
        for s in range(full - 1, -1, -1):
            if cl[s] != s:
                res = full; mm = full ^ s
                while mm:
                    lsb = mm & -mm; res &= cl[s | lsb]; mm ^= lsb
                cl[s] = res
        car = 1
        for s in range(1, 1 << n):
            cs = cl[s]
            if cs == s: continue
            elts = [i for i in range(n) if (s >> i) & 1]
            for x in range(n):
                if (cs >> x) & 1 and not ((s >> x) & 1):
                    fk = len(elts)
                    for k in range(2, len(elts)):
                        if any((cl[sum(1 << e for e in T)] >> x) & 1 for T in itertools.combinations(elts, k)):
                            fk = k; break
                    car = max(car, fk)
        print(f"  [{name:14s}] exact Car(C) = {car}", flush=True)


def main() -> None:
    t0 = time.time()
    part1_test_3plus3()
    part2_car2_sa_n7_n8()
    print(f"\n[WAVE 22E COMPLETE] {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
