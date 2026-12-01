# Theorem and counterexample index

**Paper 1** is [Height Five in Lean 4, Bounded Join-Irreducibles, and Structural Reductions at Height Six](papers/paper1_frankl_height5_lean4_and_height6.pdf). **Paper 2** is [Stochastic Size-Dominance, Convex Geometries, Linear Hypergraphs, and Sharp Thresholds](papers/paper2_frankl_sizedom_cg_hypergraphs.pdf). Section numbers follow the manuscript outlines. The [campaign report](docs/OPERATION_FRANKL_FINAL_REPORT.md) and [knowledge graph](kg/frankl_kg.json) give the research references for proofs and auxiliary claims. Evidence labeled “archived” refers to those references.

## Main results

| Statement | Manuscript locator | Verification status and artifact |
| --- | --- | --- |
| Height-free private-coordinate lemma $p_v\ge 3+2(t-f(z_v))$ and non-coatom classification | Paper 1 §2; §6 | Analytic reduction, Shot 4 |
| Strict majority at empty-set-free height five; majority at height six with the empty set | Paper 1 §§3–4, Theorem 1 | Lean kernel record. [`frankl_height5`](lean4/FranklHeight5.lean#L3607), [`frankl_height6_with_empty`](lean4/FranklHeight5.lean#L3627), [proof notes](docs/THEOREM_HEIGHT5_COMPLETE.md) |
| Branches B and C at $\rho_c=4$ and the $r=0$ parity correction at height five | Paper 1 §§3–4 | Included in the main proof. [Branch C source](lean4/FranklBranchC.lean), [Branch C notes](docs/THEOREM_H5_BRANCH_C.md) |
| At most eight join-irreducibles | Paper 1 §5, Theorem 2 | Archived exact UNSAT runs plus the small-lattice theorem. [Seven-coordinate script](certificates/wave11c_sat_ji7_unconditional_cert.py), [eight coordinates, 47–64](certificates/wave13e_sat_ji8_47to64.py), [65–128](certificates/wave13d_sat_ji8_65to128.py) |
| Height-six eliminations of M1, $\rho_c=6$, low-height fibers $H(G_i)\le3$, and $r=0$ | Paper 1 §6, Theorem 3 | Partial analytic reductions, Shots 4, 6, 7, and 10 |
| Height-six $\rho_c=5$ with height-two fibers, single-support join-irreducibles, or $\lvert K\rvert=5$; noncritical coatoms and $N_5^+\ge \lvert U\rvert-5$ | Paper 1 §6, Theorem 3 | Partial analytic reductions, Shots 13 and 15; archived small-parameter SAT probes, Waves 18f and 18g |
| Height-six all-high and mixed-height $q=0$ with $\max_i\gamma_i\le2$; $r>0$ with all $\gamma_i=1$; $a\le1$ with at least two nonempty high fibers | Paper 1 §6, Theorem 3 | Partial analytic reductions, Shot 13 and campaign notes |
| Height-six M2(a) frequency bound, exclusion of external non-coatoms, disjoint $Q(z)$; M2(b) frequency and missing-block bounds | Paper 1 §6, Theorem 3 | Partial analytic reductions, Shots 13 and 15 |
| Five height-six local models for the remaining multi-support and M2 cases | Paper 1 §6, Theorem 3 | Exact finite checks, [Wave 22a](certificates/wave22a_verify_sol15.py). Global auxiliary frequencies are needed in the remaining arguments |
| Universal constant and independent-copy or size-tilted one-coordinate entropy ceiling | Paper 1 §§1 and 7 | Published lower bound; archived analytic and numerical ceiling analysis, Wave 19e. [Costa–Sadhu](https://arxiv.org/abs/2610.02295) |
| Graph-containing families and transitive families containing a 2-set; layer-by-layer deficit | Paper 2 §2, Theorem 2.1 | Analytic proof, Shot 12 §§1–2 |
| Transitive $k=2$ and $k=3$ size-dominance, with link-cover cases at $k=3$ | Paper 2 §2, Theorem 2.2 | Analytic result; [Wave 21a](certificates/wave21a_verify_trans_k3_and_explore_k4_delta2.py) checks sharpness |
| Single-orbit abelian, finite-group gap $\delta\le4$ and $\delta\le L/(8\log_2 L)$, dihedral $\min(\lvert A\rvert,\lvert B\rvert)\le2$, and the two specified cyclic orbits | Paper 2 §2, Theorem 2.3 | Analytic proofs, Shots 8–9 and Wave 19-2D |
| Finite planar Euclidean geometries, including collinearities and boundary degeneracies | Paper 2 §3(i) | Analytic double-copoint boundary recovery, Shot 14 §2A |
| Euclidean Carathéodory number at most two in every dimension | Paper 2 §3(ii) | Analytic proof, Shot 16 §3. Abstract analogues remain exploratory. [Wave 22e](certificates/wave22e_test_3plus3_and_car2_n8.py) |
| At most three strict interior points in dimension three; one to three relative-interior points in all dimensions | Paper 2 §3(iii) | Analytic proof, Shot 16 §§2.1 and 3 |
| Acyclic alternative-prerequisite and directed-graph search antimatroids | Paper 2 §3(iv) | Analytic proofs, Shot 14 §2B and Shot 11 §2.3 |
| Poset double shelling and chordal-graph vertex shelling | Paper 2 §3(v)–(vi) | Analytic arguments, Shot 16 §2.2 |
| Fiber compensation equivalence and relaxed two-copoint criterion | Paper 2 §3(vii) | Exact bijection and analytic criterion, Shots 14 and 16 |
| Sharp Day doubling preservation $3d\le n+2$; bounded-lattice estimate $\lvert M(L)\rvert\le n-d\le2d-3$ at $3d\ge n+3$ | Paper 2 §3, sharpness and refutations | Archived analytic proofs, Shot 11 §1.3 and Wave 20-3D |
| Non-uniform linear maximum degree two, mean frequency in each minimum-size edge, and graph-dual minimum-degree neighbor bound | Paper 2 §4, Theorem 4.1 | Analytic proof, Shot 16 §1. [Wave 21a](certificates/wave21a_verify_trans_k3_and_explore_k4_delta2.py) also probes related cases |
| Uniform linear maximum degree two and stochastic size-dominance for zero-private edges at dual distance at least three | Paper 2 §4, Theorem 4.2 | Analytic results, Shots 10 and 14. [Wave 20b](certificates/wave20b_verify_shot14_and_attack_frontiers.py) and archived merged-block check Wave 21b |
| Linear 3-uniform maximum degree three hyperforests, and full-pendant kernels with dual cubic girth at least nine | Paper 2 §4, Theorem 4.2 | Exact 834-case integer and 231-case rational checks. [Wave 20b](certificates/wave20b_verify_shot14_and_attack_frontiers.py) |
| All 3-uniform 2-designs with $n>3$; self-dual regular hypergraphs and projective planes | Paper 2 §4, Theorem 4.3 | Analytic proofs, Shot 12 §§4–6 |
| $S(2,4,n)$ at all admissible $n>4$ | Paper 2 §4, Theorem 4.3 | Exact rational finite and tail checks. [Wave 17e](certificates/wave17e_s2kn_exact_rational_cert.py) |
| $S(2,5,n)$ at 21, 25, 41, and 45; reported large-parameter range from 201; general $S(2,k,n)$ for sufficiently large admissible $n$ | Paper 2 §4, Theorem 4.3; §6 | Four exact witnesses in [Wave 21g](certificates/wave21g_private_point_johnson_s25.py). Large-parameter claim recorded in the archive; [Wave 18e](certificates/wave18e_close_all_s25n_s26n.py) gives a finite numerical probe. Shot 12 supplies the general asymptotic argument |
| Disjoint-minimal strict majority for three blocks of size at most six or four blocks of size at most three | Paper 2 §5 | Analytic, Shots 8 and 10. Sharpness is checked separately |

## Counterexamples and ruled-out approaches

References to Paper 2 §6 or Paper 1 §7 indicate the related discussion for campaign items beyond the main theorem sections. The last column gives the available evidence and identifies cases retained only in the archive.

| Refuted statement or limited approach | Manuscript locator | Verification status and artifact |
| --- | --- | --- |
| Independent $k$-copy and $C_3$ Shannon entropy, and exponential second-distribution tilts, exceed the one-coordinate ceiling | Paper 1 §7 | Archived analytic and numerical method limit, Wave 19e |
| One-block $J_+$ weighting; independent Bernoulli subset entropy | Paper 1 §7, related frontier | Archived dead ends, Wave 14-4A |
| Plain OR-convolution Fourier or zeta strategy; automatic log-concavity or Lorentzianity, with a Fano layer gap | Paper 1 §7, related frontier | Archived dead ends, Wave 14-4D and Fano example |
| Strong Meet-Zero and 2-Opt Atom Survival (88 and 121 elements); average meet-irreducible down-set bound ($8/3>5/2$); balanced up/down witness ($F_5$); $\lvert M(L)\rvert\le\ell(L)$ ($B_4$ plus four-atom fan) | Paper 2 §3, bounded-lattice sharpness | Archived explicit counterexamples, Shot 11 and Wave 20-3D |
| Maximal-JI half-bound (34 feasible sets); minimum fiber two at every maximal JI (8 elements, 155 sets) | Paper 2 §3, antimatroid sharpness | Archived explicit constructions, Shot 11 |
| Planar one-element deletion injection (onion $5+5$, 363 closed sets) | Paper 2 §3, planar sharpness | Archived finite counterexample, Waves 18b and 18c |
| Boundary-contained pairwise copoint intersection (8-point tetrahedral example) | Paper 2 §3, relaxed criterion | Archived symbolic example, Shot 16 and Wave 20c. [Wave 21a](certificates/wave21a_verify_trans_k3_and_explore_k4_delta2.py) explores relaxed injectivity numerically |
| Universal abstract two-copoint injectivity (12-element $3+3$, 2459 feasible sets, Carathéodory number four) | Paper 2 §3, abstract sharpness | Exact finite check, [Wave 22e](certificates/wave22e_test_3plus3_and_car2_n8.py) |
| Transitive covering bijection and cross-intersection bound ($55$-point affine and $\mathbb Z_{59}$ examples) | Paper 2 §2, Theorem 2.3 sharpness | Archived explicit counterexamples, Shot 9 |
| Three-uniform $L(H)\ge \lvert E(H)\rvert$ without transitivity ($K_8^{(3)}$ with two pendants) | Paper 2 §2, Theorem 2.2 sharpness | Exact finite check, [Wave 21a](certificates/wave21a_verify_trans_k3_and_explore_k4_delta2.py) |
| Arbitrary-degree 3-uniform linear mean bound and the toggling inequality with $B_e$ dropped | Paper 2 §4, Theorem 4.2 sharpness | Exact degree-four mean counterexample: 24 vertices, 4595 sets, surplus $-408$. [Enumeration](certificates/verify_delta4_counterexample.py). Toggling refutation archived, Shot 12 |
| Non-uniform degree-two global mean; elementwise bound on all degree-two vertices; all edges incident to a minimum-degree vertex | Paper 2 §4, Theorem 4.1 sharpness | Archived explicit examples: edge sizes $[2,2,2,6]$, double windmill bridge, and $W_m+C_4$ |
| Global graph edge average at most one half, even at minimum degree two | Paper 2 §4, Theorem 4.1 sharpness | Exact clique-with-triangles counts, [Wave 21a](certificates/wave21a_verify_trans_k3_and_explore_k4_delta2.py) |
| Arbitrary or adaptive weightings supported on the disjoint minimals at $(3,7),(4,4),(5,3)$ | Paper 2 §5 | Exact co-singleton counts and toy closure check, [Wave 19a](certificates/wave19a_cosingleton_sharpness.py). Two further adaptive examples in [Wave 20b](certificates/wave20b_verify_shot14_and_attack_frontiers.py) |
| Naive disjoint charging in height-six M2(b) | Paper 1 §6, M2(b) | Archived five-coordinate counterexample, Wave 20-1C. [Wave 22a](certificates/wave22a_verify_sol15.py) checks five distinct local models |
| Stochastic size-dominance for non-union-closed edge-closed stars; one-edge hyperstar-block lemma; assumed 2-design structure of links in $2$-$(n,4,\lambda)$ designs | Paper 2 §6, related frontier | Archived counterexamples, including $K_{1,2}$ and the family $\{\varnothing,\{1\},\{1,2,3\}\}$; link example in Wave 18-1D |
| Single-vertex charging at linear 3-uniform minimum degree three, and local witness charging in 3-regular uniform families | Paper 2 §6, related frontier | Archived Fano value $-1/6$ and $2/3$ obstruction, Wave 17-1A |
