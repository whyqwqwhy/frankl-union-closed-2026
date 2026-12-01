# Operation Frankl — Final Campaign Summary & Archive Manifest

- **Project:** Operation Frankl (Swarm-Blasting Frankl's Union-Closed Sets Conjecture, 1979)
- **Researcher:** Hanyu Wang (The Hong Kong Polytechnic University, ORCID: `0009-0004-1815-0098`)
- **Archive Date:** 2026-12-01 (Campaign paused cleanly after 16 audited GPT-6.2 Shots & 22 computational waves)
- **GPT-6.2 Oracle Budget:** **16 / 36 used** (all 16 completed & audited airtight; **20 / 36 preserved** for future resumption)

---

## 1. Headline Achievements (Frontiers Beyond Existing Literature)

### 1.1 Height-5 Empty-Set-Free Frankl Conjecture — 100% Lean 4 Certified (`0-sorry`)
- **Significance:** Strictly surpasses the August 2026 human height-4 record (`arXiv:2608.25147`, Tian 2026) with a **completely self-contained, zero-external-citation** proof for **all** finite empty-set-free union-closed families of height $H(\mathcal{F}) \le 5$ (equivalently $H(\mathcal{A}) \le 6$ with $\emptyset$).
- **Formal Verification:** Lean 4 v4.16.0, **3,679 lines**, **ZERO Mathlib**, **ZERO `sorry`**.
  - SHA-256: `a7d27f774a6ed4fd74566457703fc1c251c5e704c7eb89d851ab77ea6a30902`
- **Artifacts:** `lean4/FranklHeight5.lean`, `docs/THEOREM_HEIGHT5_COMPLETE.md`, `lean4/lean4_height5_certificate.txt`, `runs/shot1_branchB_astra_out.md`, `runs/shot2_branchA_sol_out.md`, `runs/shot3_audit_full_H5_astra_out.md`.

### 1.2 Bounded Join-Irreducibles $|J(L)| \le 8$ — Exact SAT Certified
- **Theorem:** Every finite lattice $L$ with $|J(L)| \le 8$ satisfies Frankl's Conjecture.
  - $|J(L)| \le 7$: unconditional CaDiCaL195 exact SAT certification (`25.06s`).
  - $|J(L)| = 8$: unconditional CaDiCaL195 certification for $|L| \ge 47$, combined with Roberts–Simpson ($|L| \le 46$).
- **Artifacts:** `certificates/wave13d_sat_ji8_65to128.py`, `certificates/wave13e_sat_ji8_47to64.py`.

### 1.3 Seven Complete Infinite Classes of Convex Geometries / Antimatroids ($\mathrm{MF}(\mathcal{C}) = \mathrm{JF}(\mathcal{A})$)
Establishes the **opposite direction** of Reinhold (2000) ($\mathrm{MF}(\mathcal{C}) = \mathrm{JF}(\mathcal{A})$) for seven complete infinite classes:
1. **All finite planar Euclidean convex geometries** $P \subset \mathbb{R}^2$ (including arbitrary collinearities & boundary degeneracies) via Double-Copoint Boundary Recovery (Astra #14 §2A).
2. **All finite Euclidean convex geometries** $P \subset \mathbb{R}^d$ (all $d \ge 1$) with Carathéodory number $\operatorname{Car}(\mathcal{C}(P)) \le 2$ (Astra #16 §3).
3. **All 3D Euclidean point sets** $P \subset \mathbb{R}^3$ with $\le 3$ strict interior points (arbitrary boundary degeneracies) and **all $\mathbb{R}^d$** with $1\text{--}3$ relative-interior points (Astra #16 §2.1, §3).
4. **All acyclic alternative-prerequisite antimatroids** (Astra #14 §2B, strictly subsuming Directed-Graph Search Antimatroids Sol #11 §2.3).
5. **All Poset Double-Shelling convex geometries** (Commander 8-line proof + Astra #16 §2.2).
6. **All Chordal-Graph Vertex-Shelling convex geometries** (Commander 15-line proof + Astra #16 §2.2 minimal clique separator).
7. **Exact Fiber Compensation $\equiv \mathrm{JF}(\mathcal{A})$** via exact bijection $\mathrm{proj}_{U\setminus P}(\mathcal{A}) \leftrightarrow \mathrm{up}(P)$ (Astra #14 §2B), plus Exact Criterion (5)–(6) for relaxed 2-copoint injectivity (Astra #16 §2).
- **Sharpness & Diagnostics:** Refuted universal 2-copoint injectivity on abstract convex geometries via an explicit 12-element `(3+3)` antimatroid (`|A| = 2459`, $\operatorname{Car} = 4$, `2cop_inj = 0`, `certificates/wave22e_test_3plus3_and_car2_n8.py`), while abstract $\operatorname{Car} \le 2$ (`610/610`) and 3D/4D Euclidean (`61/61`) show zero failures. Also Sharp Day Doubling Preservation Lemma ($3d \le n+2$, Sol #11 §1.3).

### 1.4 Complete Graph, Transitive & Group Size-Dominance Suite
1. **All Graph-Containing UC Families (Astra #12 §1–2):** For **every** finite graph $G = (V, E)$ with $\delta(G) \ge 1$ and **every** nonempty UC family $\mathcal{H} \supseteq E(G)$, Complete Stochastic Size-Dominance holds: $\mathbb{E}_{S \in \mathcal{H}}[f(|S|)] \ge \mathbb{E}_{S \in \mathcal{H}}[f(|V|-|S|)]$ for every nondecreasing $f$ (in particular $\mathbb{E}[|S|] \ge |V|/2$ for all $\mathcal{F}(G)$ and **every transitive UC family containing any 2-set**).
2. **Complete Transitive $k = 3$ Size-Dominance:** $|\mathcal{F}_{\ge n-3}| \ge |\mathcal{F}_{\le 3}|$ for **all** finite transitive UC families on $[n]$ ($n \ge 1$), via Commander's 4-case Link-Cover Theorem on $\tau(G_v)$; transitivity is sharp ($K_8^{(3)} + 2$ pendants, $n = 12$: $|E| = 58 > L = 57$, `certificates/wave21a_verify_trans_k3_and_explore_k4_delta2.py`).
3. **Group & Orbit Families:** Single-orbit Abelian Size-Dominance (Astra #9); finite-group single-orbit $\delta \le 4$ & growing gap $\delta \le L / (8\log_2 L)$ (Astra #8/#9); Dihedral $D_{2m}$ single-orbit $R = A \cup sB$ with $|A| \le 2$ or $|B| \le 2$ (W19-2D); 2-orbit cyclic $\{0,\dots,k\}, \{0,\dots,k-1,k+1\}$ on $\mathbb{Z}_n$ (Astra #8).

### 1.5 Linear Hypergraphs & Combinatorial Designs Suite
1. **Non-Uniform Linear $\Delta(H) \le 2$ Hypergraphs (Astra #16 §1 + Commander):** For **every** finite linear hypergraph with $\Delta(H) \le 2$ (arbitrary edge sizes & private vertices), **every** minimum-size hyperedge $u$ has **average vertex frequency $\ge 1/2$** with explicit margin $M / (2d|\mathcal{U}|)$ — strictly stronger than Knill (1994) and Llano et al., and dual to: for every min-degree vertex $u$ of any finite simple graph $G$, $\operatorname{avg}_{v \in N(u)} \Pr_{\mathcal{F}(G)}(\{u,v\} \subseteq Y) \le 1/2$ (strict for $\delta(G) \ge 3$).
2. **Uniform Linear $\Delta(H) \le 2$:** Average set size $\mathbb{E}[|A|] \ge |V|/2$ for all $r \ge 2$ (Sol #10 §5 + Commander); Complete Stochastic Size-Dominance when zero-private edges have dual distance $\ge 3$ (Astra #14 §1B; merged 2-center & 3-center blocks verified `0/2,360` failures).
3. **Linear 3-Uniform $\Delta(H) \le 3$:** $\mathbb{E}[|A|] \ge |V|/2$ for **all** $\Delta \le 3$ linear 3-uniform hypertrees/hyperforests (834-case pure-integer certificate PASSED); strict $\mathbb{E}[|A|] > |V|/2$ for **all** 2-regular kernels + full pendants with dual cubic girth $\ge 9$ (231-case exact `Fraction` certificate PASSED, Astra #14 §1A).
4. **Block Designs & Projective Planes (Astra #12 §4–6 + Commander Exact `Fraction` Closure):**
   - **All** 3-uniform 2-designs $2\text{-}(n, 3, \lambda)$ ($\lambda \ge 1, n > 3$);
   - **Every** Steiner system $S(2, 4, n)$ for **all** admissible $n > 4$ (zero gaps; exact `Fraction` dual certs for $n = 13..52$, exact `Fraction` $1/|B|$ averaging for $n = 61..520$, analytic Chernoff for $n \ge 469$);
   - **All** self-dual $(d, d)$-regular hypergraphs (Complete Stochastic Size-Dominance, including all projective planes $\mathrm{PG}(2, q)$);
   - **$S(2,5,n)$** has bundled exact witnesses for $n=21,25,41,45$. At $n=41$ the normalized margin exceeds $0.2196$ with zero LP rows. At $n=45$ it exceeds $0.1678$ with one LP row via the private-point Johnson bound. The campaign records a large-parameter range beginning at $n=201$ and lists the open admissible values $61,65,81,85,101,105,121,125,141,145,161,165,181,185$. See the [certificate scope](../certificates/README.md) for the exact and exploratory coverage.

### 1.6 Complete Universal Sharpness for Disjoint Minimal Elements
- Astra #8 ($k = 3, c \le 6$) & Sol #10 ($k = 4, c \le 3$) force strict majority inside $\bigcup M_i$.
- Commander's 6-line **Co-Singleton Symmetrization Meta-Theorem** (`certificates/wave19a_cosingleton_sharpness.py`) proves **universal sharpness** (refuting ALL weightings supported on $\bigcup M_i$, adaptive or non-adaptive) via explicit UC families with every $x \in \bigcup M_i$ having frequency $< 1/2$ at $(k, c) = (4, 4)$ ($|\mathcal{F}| = 161{,}306$), $(3, 7)$ ($|\mathcal{F}| = 1{,}426{,}705$), and $(5, 3)$ ($|\mathcal{F}| = 105{,}878$).

### 1.7 Height-6 Empty-Set-Free Cumulative Audited Kills (Remaining Cases Open)
- Across Shots #4, #6, #7, #10, #13, #15: eliminated `M1`, $\rho_c = 6$, all low-height $H(G_i) \le 3$, all $r = 0$, all $\rho_c = 5$ with all-height-2 fibers (Shot #13), all $\rho_c = 5$ with $|K| = 5$ or single-support join-irreducibles including arbitrary height-3 fibers (Shot #15 §1.2), all All-High (any $q$) & Mixed-Height ($q = 0$) with $\max_i \gamma_i \le 2$, all $r > 0$ with $\gamma_1 = \gamma_2 = \gamma_3 = 1$, `M2(a)` for $d < m + p_u$ and external non-coatom $z_u$, and derived the exact disjoint missing-block bound $|B|(L - K_B) \le R_3 - 3$ for `M2(b)`.
- Shot #15 constructed 5 explicit local height-6 obstruction models (100% verified by `certificates/wave22a_verify_sol15.py`), establishing that global $f(w) \le t$ on auxiliary elements $w$ is necessary to close the remaining multi-support $\rho_c = 5$ and `M2` regimes.

### 1.8 Universal Constant Frontier (Honest Status)
- Published lower bound: **`0.3828852549667978`** (Costa & Sadhu, Oct 2026, `arXiv:2610.02295`; 1-bit method ceiling `0.3828852599667978`).
- We independently proved and numerically verified that coordinatewise independent $k$-copy + $C_3$ Shannon entropy and exponential size-tilted second distributions hit the exact same ceiling `0.3828852599667978` (not yet surpassed).

---

## 2. Killed Dead Ends & Exact Counterexamples Atlas
1. Coordinatewise independent $k$-copy + $C_3$ Shannon entropy & exponential size-tilted $\nu_\beta$: locked at $C^* = 0.3828852599667978$.
2. One-block $J_+$-weighted entropy & independent $\mathrm{Bern}(q)$ subset entropy; plain OR-convolution Fourier/zeta; generating-polynomial log-concavity/Lorentzianity (Fano $n_4 = 0$).
3. Bounded-Lattice Strong Meet-Zero & 2-Opt Atom Survival (Sol #11: 88-elem & 121-elem CEX); $|M(L)| \le \ell(L)$ under $3d \ge n+3$ ($B_4 + 4$-atom fan, $n = 21, d = 8$).
4. Antimatroid Maximal-JI half-bound (34-set) & fiber $\ge 2$ (8-elem 155-set); Euclidean $\mathbb{R}^2$ single-element deletion-injection (Onion $5+5$, $n = 10, |\mathcal{C}| = 363$); 3D boundary-contained 2-copoint intersection (Adv Tet+3-tri+p, $n = 8$); abstract universal 2-copoint injectivity (12-elem `(3+3)` antimatroid, $|\mathcal{A}| = 2459$).
5. Transitive Covering Bijection / Cross-Intersecting $|I'| + |J'| \le |M|$ (Astra #9: 55-pt affine & $\mathbb{Z}_{59}$ CEX); non-transitive 3-uniform $L(H) \ge |E(H)|$ ($K_8^{(3)} + 2$ pendants, $n = 12$).
6. General linear 3-uniform $\mathbb{E}[|A|] \ge |V|/2$ at arbitrary $\Delta$ (Astra #12: 24-vtx $\Delta = 4$, $|\mathcal{F}| = 4595$, surplus $-408$).
7. Non-uniform linear $\Delta \le 2$ average size ($[2,2,2,6] \to 0.4815$); all deg-2 $\ge 1/2$ (Double Windmill bridge $136/392 = 0.3469$); all incident edges $\le 1/2$ ($W_m + C_4 \to 4/7$); global edge average $\le 1/2$ even at $\delta(G) \ge 2$ ($K_{10}+3\text{tri} \to 0.5226$).
8. Adaptive / non-uniform weightings on $\bigcup M_i$ at $(3,7), (4,4), (5,3)$.
9. Height-6 `M2(b)` naive disjoint-charging bound (5-elem height-6 CEX).
10. Non-UC edge-closed star $K_{1,2}$ Size-Dominance; 3-uniform 1-edge hyperstar-block lemma; $2\text{-}(n,4,\lambda)$ link design assumption.
11. Naive single-vertex fiber charging for linear 3-uniform $\delta \ge 3$ (`-1/6` on Fano) & local witness charging for 3-regular $r$-uniform (`2/3` obstruction).

---

## 3. GPT-6.2 Shot Ledger (`16 / 36` Used, `20 / 36` Remaining)

| Shot | Model | Target | Output File |
| :-: | :--- | :--- | :--- |
| #1 | `gpt-6.2-astra` | Height-5 Branch B+C ($\rho_c = 4$, $n \ge 11$) | `runs/shot1_branchB_astra_out.md` |
| #2 | `gpt-6.2-sol` | Full Height-5 Empty-Set-Free Proof (0 external citations) | `runs/shot2_branchA_sol_out.md` |
| #3 | `gpt-6.2-astra` | Cross-model Audit of Height-5 + $r = 0$ parity fix | `runs/shot3_audit_full_H5_astra_out.md` |
| #4 | `gpt-6.2-sol` | Height-free Lemma 1 + Height-6 non-coatom classification | `runs/shot4_full_and_h6_sol_out.md` |
| #5 | `gpt-6.2-astra` | Asymmetric Cylinder-Product + Non-Abelian Transpose Criterion | `runs/shot5_transitive_astra_out.md` |
| #6 | `gpt-6.2-sol` | Height-6 M1, $\rho_c = 6$, low-height $a \ge 2$, eq.(2)/(8) | `runs/shot6_complete_h6_sol_out.md` |
| #7 | `gpt-6.2-sol` | Height-6 ALL low-height $H(G_i) \le 3$ killed | `runs/shot7_h6_final_push_sol_out.md` |
| #8 | `gpt-6.2-astra` | Disjoint minimals $(3, \le 6)$, 2-orbit cyclic, group $\delta \le 4$ | `runs/shot8_full_and_nonabelian_astra_out.md` |
| #9 | `gpt-6.2-astra` | Refuted Covering Bijection + Abelian Size-Dominance + growing gap | `runs/shot9_covering_bij_and_jsd_astra_out.md` |
| #10 | `gpt-6.2-sol` | Height-6 $r = 0$ killed + disjoint minimals $(4, \le 3)$ + linear $\Delta \le 2$ | `runs/shot10_h6_and_k4_lin3_sol_out.md` |
| #11 | `gpt-6.2-sol` | Refuted Bounded-Lattice SMZ/2-Opt + Day Doubling + Directed-Graph Search CG | `runs/shot11_bounded_lattice_cg_sol_out.md` |
| #12 | `gpt-6.2-astra` | ALL Graph-Containing UC Size-Dominance + $2\text{-}(n,3,\lambda)$ + $S(2,k,n)$ + $\mathrm{PG}(2,q)$ | `runs/shot12_uc_graph_lin3_s2kn_astra_out.md` |
| #13 | `gpt-6.2-sol` | Height-6 $\rho_c = 5$ (height-2 fibers), All-High $\max \gamma_i \le 2$, `M2(a)` $d < m+p_u$ | `runs/shot13_h6_final_kill_sol_out.md` |
| #14 | `gpt-6.2-astra` | Planar $\mathbb{R}^2$ Convex Geometry + Acyclic Antimatroids + $\Delta \le 3$ Hypertrees/Girth $\ge 9$ | `runs/shot14_delta3_sizedom_antimatroid_euclid_astra_out.md` |
| #15 | `gpt-6.2-sol` | Height-6 $\rho_c = 5$ single-support & $|K|=5$ + `M2(b)` block bound + 5 local models | `runs/shot15_h6_rho5_m2_sol_out.md` |
| #16 | `gpt-6.2-astra` | Non-uniform linear $\Delta \le 2$ min-edge avg $\ge 1/2$ + $\mathbb{R}^d$ $\operatorname{Car} \le 2$ + 3D $\le 3$ interior | `runs/shot16_graph_edge_car2_3d_astra_out.md` |

---

## 4. Drafted & Ready-to-Resume Assets (Unlaunched)
If resuming later, these ready-written scripts/prompts are preserved inside the archive:
- `runs/shot17_sizedom_delta2_transk4_astra_prompt.md` (Linear $r$-uniform $\Delta \le 2$ full Size-Dominance + Transitive $k = 4$ Size-Dominance)
- `runs/shot18_s25n_car2_sol_prompt.md` (Close last 14 $S(2, 5, n)$ values + Abstract $\operatorname{Car} \le 2$ Convex Geometries)
- `swarm/wave22_deepseek_16_blitz.py` (16-agent blitz targeting Height-6 global $f(w) \le t$, breaking `0.382885` via Rényi/2-bit/3-dist, girth 3/4, $2\text{-}(n,4,\lambda \ge 2)$, $\delta = 5$, $|J(L)| = 9$ SAT blueprint)

---
