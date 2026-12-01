# Theorem (Complete Elimination of Branch C / Problem 8.1 of Tian 2026)

**Status:** Proof complete; passed adversarial line-by-line audit by `RedTeam-Claude` (`runs/phase1_branchC_proof_audit.md`) with all citation tightenings integrated; awaiting independent DeepSeek referee confirmation and Lean 4 (`0-sorry`) formalization.
**Target:** Chenxiao Tian, *Height Four, Critical Coverings, and Matching-Defect Witnesses for the Union-Closed Sets Conjecture*, `arXiv:2608.25147` (August 2026), **Theorem 7.8 / Open Problem 8.1** (Branch C of Height 5).

---

## Statement

**Theorem (No Branch-C 5-Minimal Counterexample).**
Let $\mathcal{F}$ be a finite, nonempty, union-closed, separating family with $\emptyset \notin \mathcal{F}$, universe $U = \bigcup \mathcal{F}$, height $H(\mathcal{F}) \le 5$ (no strict chain of 6 members in $\mathcal{F}$), cardinality $|\mathcal{F}| = 2t$, and maximum element frequency $f(u) := |\mathcal{F}_u| \le t$ for all $u \in U$. Let $K = \{x \in U : f(x) = t\}$ be the set of critical elements, and suppose $\mathcal{F}$ is $5$-minimal (so by Tian Theorem 4.1, $C_x := U \setminus \{x\} \in \mathcal{F}$ for every $x \in K$).

Then $\mathcal{F}$ **cannot** have critical covering number $\rho_c(\mathcal{F}) = 4$ with a minimal critical $4$-cover $B_1, B_2, B_3, B_4 \in J(\mathcal{F})$ whose union $V := B_1 \cup B_2 \cup B_3 \cup B_4$ is a proper subset of $U$.

Consequently, **Branch C of Theorem 7.9** (and the Height-5 instance of **Problem 8.1**) in Tian (`arXiv:2608.25147`) is empty: every hypothetical $5$-minimal counterexample satisfies either
- **Branch A:** $\rho_c(\mathcal{F}) = 3$, or
- **Branch B:** $\rho_c(\mathcal{F}) = 4$ and every minimal critical $4$-cover satisfies $B_1 \cup B_2 \cup B_3 \cup B_4 = U$.

---

## Proof

Assume for contradiction that $\mathcal{F}$ satisfies the Branch-C hypotheses. By Tian Theorem 7.8:
1. $U \setminus V = \{w\}$ for a single noncritical element $w$ (so $f(w) < t$).
2. $\mathcal{F}$ decomposes as the disjoint union
   $$\mathcal{F} = \mathcal{A} \;\sqcup\; \{D \cup \{w\} : D \in \mathcal{B}\},$$
   where $\mathcal{A}, \mathcal{B} \subseteq 2^V$ satisfy $\mathcal{A} \vee \mathcal{A} \subseteq \mathcal{A}$, $\mathcal{B} \vee \mathcal{B} \subseteq \mathcal{B}$, $\mathcal{A} \vee \mathcal{B} \subseteq \mathcal{B}$, and $|\mathcal{A}| > |\mathcal{B}|$ (since $|\mathcal{B}| = f(w) < t = (|\mathcal{A}| + |\mathcal{B}|)/2$, hence $|\mathcal{A}| > t$). Note that $U = V \cup \{w\} \in \mathcal{F}$ gives $V \in \mathcal{B}$.
3. By minimality of the critical $4$-cover $B_1, B_2, B_3, B_4$, pick private critical elements $x_i \in (B_i \cap K) \setminus \bigcup_{j \neq i} B_j$ for $i \in [4]$, and set
   $$X := \{x_1, x_2, x_3, x_4\}, \qquad R_V := V \setminus X, \qquad R := |R_V| \ge 0.$$
   For each $S \subseteq V$, define its private-support index set $I(S) := \{i \in [4] : x_i \in S\} \subseteq [4]$. For nonempty $I \subseteq [4]$, set $S_I := \bigcup_{i \in I} B_i \in \mathcal{A}$.
4. By Theorem 7.8, every $A_0 \in \mathcal{A}$ satisfies $I(A_0) \neq \emptyset$ and $A_0 \subseteq S_{I(A_0)}$. Thus the fiber $\mathcal{A}_I := \{A_0 \in \mathcal{A} : I(A_0) = I\}$ is empty for $I = \emptyset$, has maximum $S_I$ and height $H(\mathcal{A}_I) \le |I|$ for every nonempty $I \subseteq [4]$, and satisfies $\mathcal{A}_{\{i\}} = \{B_i\}$ for each $i \in [4]$.

### Step 1. Fiber Notation
For each $I \subseteq [4]$, put $a_I := |\mathcal{A}_I|$ (with $a_\emptyset = 0$ and $a_{\{i\}} = 1$), $q^{\mathcal{A}}_I := a_I - 1 \ge 0$ for $I \neq \emptyset$, and $\mathcal{B}_I := \{D \in \mathcal{B} : I(D) = I\}$ with $b_I := |\mathcal{B}_I|$. For $k \in \{0,1,2,3,4\}$, define
$$b_k := \sum_{|I|=k} b_I, \qquad Q^{\mathcal{A}}_k := \sum_{|I|=k} q^{\mathcal{A}}_I \quad (Q^{\mathcal{A}}_1 = 0), \qquad m_i := b_{\{i\}} \quad (i \in [4]),$$
so $b_1 = m_1 + m_2 + m_3 + m_4$.

### Step 2. Exact Criticality Balance Identity
Each $x_i$ ($i \in [4]$) is critical ($f(x_i) = t$), so $\sum_{I \ni i} (a_I + b_I) = t$. Summing over $i = 1, 2, 3, 4$ and using $\sum_{I \subseteq [4]} (a_I + b_I) = |\mathcal{A}| + |\mathcal{B}| = 2t$ yields
$$\sum_{I \subseteq [4]} |I|\,(a_I + b_I) = 4t = 2 \sum_{I \subseteq [4]} (a_I + b_I) \implies \sum_{I \subseteq [4]} (|I| - 2)(a_I + b_I) = 0.$$
Using $a_\emptyset = 0$, $\sum_{|I|=1} a_I = 4$, $\sum_{|I|=3} a_I = 4 + Q^{\mathcal{A}}_3$, and $a_{[4]} = 1 + Q^{\mathcal{A}}_4$:
$$2 b_0 + (4 + b_1) = (4 + Q^{\mathcal{A}}_3 + b_3) + 2(1 + Q^{\mathcal{A}}_4 + b_4),$$
which simplifies to
$$2 b_0 + b_1 = 2 + Q^{\mathcal{A}}_3 + b_3 + 2 Q^{\mathcal{A}}_4 + 2 b_4. \tag{1}$$

### Step 3. Elementary Fiber and Coatom Bounds
- **(3a) $b_0 \le 1$.** The fiber $\mathcal{B}_\emptyset$ is union-closed. If $D_1 \neq D_2$ lie in $\mathcal{B}_\emptyset$, then setting $D' := D_1 \cup D_2 \in \mathcal{B}_\emptyset$, at least one of $D_1, D_2$ (say $D_1$) satisfies $D_1 \subsetneq D'$. Then
  $$D_1 \cup \{w\} \subsetneq D' \cup \{w\} \subsetneq (D' \cup B_1) \cup \{w\} \subsetneq (D' \cup B_1 \cup B_2) \cup \{w\} \subsetneq (D' \cup B_1 \cup B_2 \cup B_3) \cup \{w\} \subsetneq U$$
  is a strict $6$-chain in $\mathcal{F}$ (every intermediate term lies in $\mathcal{B} + \{w\}$ by $\mathcal{A} \vee \mathcal{B} \subseteq \mathcal{B}$; the first inclusion is strict because $D_1 \subsetneq D' \subseteq V$ and $w \notin V$; the last four inclusions strictly add $x_1, x_2, x_3, x_4$ in turn, as $D' \cap X = \emptyset$ and $x_j$ is private to $B_j$). This contradicts $H(\mathcal{F}) \le 5$, so $b_0 = |\mathcal{B}_\emptyset| \le 1$.
- **(3b) Four critical coatoms in $\mathcal{B}_3$ covering $R_V$.** By Theorem 4.1, for each $i \in [4]$, $C_{x_i} = U \setminus \{x_i\} = (V \setminus \{x_i\}) \cup \{w\} \in \mathcal{F}$. Hence $V \setminus \{x_i\} \in \mathcal{B}_{[4] \setminus \{i\}}$ for each $i \in [4]$. These four sets lie in four distinct size-$3$ fibers (so $b_3 \ge 4$), and **each of them contains every element $u \in R_V$**.
- **(3c) Top fiber and $R$ distinct coatoms in support $[4]$.** Since $U = V \cup \{w\} \in \mathcal{F}$, we have $V \in \mathcal{B}_{[4]}$ (so $b_4 \ge 1$), and **$V$ contains every $u \in R_V$**.
  Now consider any $u \in R_V$, and let $C_u := \bigcup \{S \in \mathcal{F} : u \notin S\} \in \mathcal{F}$ (nonempty since $u$ cannot belong to all members of $\mathcal{F}$ when $|\mathcal{F}| = 2t$ and $f(u) \le t$). For every $i \in [4]$, we must have $x_i \in C_u$: otherwise every $S \in \mathcal{F}$ with $x_i \in S$ also satisfies $u \in S$, so $\mathcal{F}_{x_i} \subseteq \mathcal{F}_u$, forcing $t = f(x_i) \le f(u) \le t$ and hence $\mathcal{F}_u = \mathcal{F}_{x_i}$, contradicting separation ($u \neq x_i$). Thus $I(C_u \cap V) = [4]$, so $C_u \in \mathcal{A}_{[4]} \sqcup (\mathcal{B}_{[4]} + \{w\})$.
  Moreover, $C_u \notin \{V, U\}$ because $u \notin C_u$ whereas $u \in V \subset U$; and for distinct $u, v \in R_V$, $C_u \neq C_v$ (for if $C_u = C_v$, then $u \notin S \iff S \subseteq C_u = C_v \iff v \notin S$, giving $\mathcal{F}_u = \mathcal{F}_v$, contradicting separation). Hence the $R$ sets $\{C_u : u \in R_V\}$ are pairwise distinct elements of $(\mathcal{A}_{[4]} \setminus \{V\}) \sqcup ((\mathcal{B}_{[4]} \setminus \{V\}) + \{w\})$, yielding
  $$Q^{\mathcal{A}}_4 + (b_4 - 1) \ge R \implies Q^{\mathcal{A}}_4 + b_4 \ge R + 1.$$

### Step 4. Zero-Slack Singleton-Fiber Cap Lemma
Fix $i \in [4]$ and let $\{j, k, l\} = [4] \setminus \{i\}$, and set $\beta_i := |B_i \cap R_V|$. We claim:
$$m_i \le \beta_i + 1, \qquad \text{and} \qquad f_{\mathcal{B}_{\{i\}}}(u) := |\{D \in \mathcal{B}_{\{i\}} : u \in D\}| \ge m_i - 1 \quad \forall\, u \in B_i \cap R_V. \tag{2}$$

*Proof of (2).* If $m_i = 0$, both inequalities hold trivially ($0 \le \beta_i + 1$ and $0 \ge -1$). Assume $m_i \ge 1$.
1. $\mathcal{B}_{\{i\}}$ is union-closed and has height $H(\mathcal{B}_{\{i\}}) \le 2$: any strict $3$-chain $D_1 \subsetneq D_2 \subsetneq D_3$ in $\mathcal{B}_{\{i\}}$ extends via $B_j, B_k, B_l$ to the strict $6$-chain
   $$D_1 \cup \{w\} \subsetneq D_2 \cup \{w\} \subsetneq D_3 \cup \{w\} \subsetneq (D_3 \cup B_j) \cup \{w\} \subsetneq (D_3 \cup B_j \cup B_k) \cup \{w\} \subsetneq U$$
   in $\mathcal{F}$, contradicting $H(\mathcal{F}) \le 5$.
2. Let $M_i := \bigcup \mathcal{B}_{\{i\}} \in \mathcal{B}_{\{i\}}$ be its unique maximum. Since $B_i \in \mathcal{A}$ and $\mathcal{A} \vee \mathcal{B} \subseteq \mathcal{B}$ with $I(M_i \cup B_i) = \{i\}$, we have $M_i \cup B_i \in \mathcal{B}_{\{i\}}$, hence $B_i \subseteq M_i$.
3. **No proper $D \in \mathcal{B}_{\{i\}} \setminus \{M_i\}$ satisfies $B_i \subseteq D$.** Indeed, if $B_i \subseteq D \subsetneq M_i$, then
   $$B_i \subsetneq D \cup \{w\} \subsetneq M_i \cup \{w\} \subsetneq (M_i \cup B_j) \cup \{w\} \subsetneq (M_i \cup B_j \cup B_k) \cup \{w\} \subsetneq U$$
   is a strict $6$-chain in $\mathcal{F}$ (the first inclusion is strict because $w \in (D \cup \{w\}) \setminus B_i$; the second because $D \subsetneq M_i \subseteq V$ and $w \notin V$; the last three because $M_i \cap X = \{x_i\}$ and each step strictly adds $x_j, x_k, x_l$), contradicting $H(\mathcal{F}) \le 5$.
4. Because $\mathcal{B}_{\{i\}}$ is union-closed of height $\le 2$ with maximum $M_i$, the complements $\{M_i \setminus D : D \in \mathcal{B}_{\{i\}} \setminus \{M_i\}\}$ are pairwise disjoint nonempty subsets of $M_i \setminus \{x_i\} \subseteq R_V$: if $z \in (M_i \setminus D_1) \cap (M_i \setminus D_2)$ for distinct $D_1, D_2 \in \mathcal{B}_{\{i\}} \setminus \{M_i\}$, then $D_1 \cup D_2 \in \mathcal{B}_{\{i\}}$ omits $z$, so $D_1 \cup D_2 \subsetneq M_i$, yielding a strict $3$-chain in $\mathcal{B}_{\{i\}}$ (either $D_1 \subsetneq D_2 \subsetneq M_i$, $D_2 \subsetneq D_1 \subsetneq M_i$, or $D_1 \subsetneq D_1 \cup D_2 \subsetneq M_i$), impossible.
5. By item 3, for every $D \in \mathcal{B}_{\{i\}} \setminus \{M_i\}$, $B_i \not\subseteq D$, while $B_i \subseteq M_i$ and $x_i \in D$. Hence $(M_i \setminus D) \cap (B_i \cap R_V) \neq \emptyset$. Since these $m_i - 1$ sets are pairwise disjoint subsets of $M_i \setminus \{x_i\}$, we immediately obtain $m_i - 1 \le |B_i \cap R_V| = \beta_i$, and every $u \in B_i \cap R_V$ lies in $M_i$ and in at most one complement $M_i \setminus D$, hence $f_{\mathcal{B}_{\{i\}}}(u) \ge m_i - 1$. $\blacksquare$

### Step 5. Existence of a High-Multiplicity Element $u^* \in R_V$
For each $u \in R_V$, let $\sigma(u) := \{i \in [4] : u \in B_i\}$. Since $V = B_1 \cup B_2 \cup B_3 \cup B_4$, $|\sigma(u)| \in \{1, 2, 3, 4\}$. Put $R_s := |\{u \in R_V : |\sigma(u)| = s\}|$, so $R = R_1 + R_2 + R_3 + R_4$ and $\sum_{i=1}^4 \beta_i = R_1 + 2 R_2 + 3 R_3 + 4 R_4$.

From (1) and Step 3 ($b_0 \le 1$, $Q^{\mathcal{A}}_3 \ge 0$, $b_3 \ge 4$, $Q^{\mathcal{A}}_4 + b_4 \ge R + 1$):
$$b_1 = 2 - 2 b_0 + Q^{\mathcal{A}}_3 + b_3 + 2(Q^{\mathcal{A}}_4 + b_4) \ge 2 - 2 + 0 + 4 + 2(R + 1) = 6 + 2R.$$
Combining with (2), $b_1 = \sum_{i=1}^4 m_i \le 4 + \sum_{i=1}^4 \beta_i$:
$$6 + 2(R_1 + R_2 + R_3 + R_4) \le b_1 \le 4 + R_1 + 2 R_2 + 3 R_3 + 4 R_4,$$
which rearranges to
$$R_3 + 2 R_4 \ge R_1 + 2 \ge 2. \tag{3}$$
(Note that (3) rules out $R \in \{0, 1\}$ immediately.) Therefore there exists an element $u^* \in R_V$ with $|\sigma(u^*)| \in \{3, 4\}$.

### Step 6. Frequency Overflow $f(u^*) > |\mathcal{A}| > t$
For any $u \in R_V$, let $d_{\mathcal{A}}(u) := |\{A_0 \in \mathcal{A} : u \notin A_0\}|$ and $f_{\mathcal{B}}(u) := |\{D \in \mathcal{B} : u \in D\}|$, so $f(u) = |\mathcal{A}| - d_{\mathcal{A}}(u) + f_{\mathcal{B}}(u)$.

Notice that for every pair $\{i, j\} \subseteq [4]$, the fiber $\mathcal{A}_{\{i,j\}}$ is union-closed of height $\le 2$ with maximum $S_{\{i,j\}} = B_i \cup B_j$. By the exact same disjoint-complement argument as Step 4(4), any element $u \in S_{\{i,j\}}$ is omitted by at most one member of $\mathcal{A}_{\{i,j\}}$.

Also, in $\mathcal{B}$, because the four critical coatoms $V \setminus \{x_i\} \in \mathcal{B}_{[4]\setminus\{i\}}$ ($i \in [4]$, Step 3b) and the top set $V \in \mathcal{B}_{[4]}$ (Step 3c) all contain every element of $R_V$, and lie in fibers of support size $3$ and $4$ respectively (disjoint from $\mathcal{B}_1$), we always have
$$f_{\mathcal{B}_3}(u^*) \ge 4 \qquad \text{and} \qquad f_{\mathcal{B}_4}(u^*) \ge 1.$$

We finish by two cases on $|\sigma(u^*)|$:

- **Case 6a: $|\sigma(u^*)| = 4$** (so $u^* \in B_1 \cap B_2 \cap B_3 \cap B_4$).
  - In $\mathcal{A}$: $u^*$ belongs to all $15$ fiber maxima $S_I$ ($I \neq \emptyset$). In $\mathcal{A}_1 = \{B_1,B_2,B_3,B_4\}$, $u^*$ has $0$ omissions. In each of the $6$ height-$2$ fibers $\mathcal{A}_{\{i,j\}}$, $u^* \in S_{\{i,j\}}$ has at most $1$ omission (at most $6$ total in $\mathcal{A}_2$). In $\mathcal{A}_3$ and $\mathcal{A}_4$, all omissions occur among non-maxima, contributing at most $Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4$. Thus
    $$d_{\mathcal{A}}(u^*) \le 6 + Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4.$$
  - In $\mathcal{B}$: by (2), $f_{\mathcal{B}_1}(u^*) = \sum_{i=1}^4 f_{\mathcal{B}_{\{i\}}}(u^*) \ge \sum_{i=1}^4 (m_i - 1) = b_1 - 4$. Together with $f_{\mathcal{B}_3}(u^*) \ge 4$ and $f_{\mathcal{B}_4}(u^*) \ge 1$ over pairwise disjoint fibers:
    $$f_{\mathcal{B}}(u^*) \ge (b_1 - 4) + 4 + 1 = b_1 + 1.$$
  - Substituting (1) and using $b_0 \le 1$, $b_3 \ge 4$, $Q^{\mathcal{A}}_4 + b_4 \ge R + 1$, $b_4 \ge 1$:
    $$\begin{aligned}
    d_{\mathcal{A}}(u^*) - f_{\mathcal{B}}(u^*) &\le (6 + Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4) - (b_1 + 1) \\
    &= 5 + Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4 - (2 - 2 b_0 + Q^{\mathcal{A}}_3 + b_3 + 2 Q^{\mathcal{A}}_4 + 2 b_4) \\
    &= 3 + 2 b_0 - b_3 - (Q^{\mathcal{A}}_4 + b_4) - b_4 \\
    &\le 3 + 2 - 4 - (R + 1) - 1 = -R - 1 < 0.
    \end{aligned}$$
  - Hence $f(u^*) \ge |\mathcal{A}| + R + 1 > |\mathcal{A}| > t$, contradicting $f(u^*) \le t$.

- **Case 6b: $|\sigma(u^*)| = 3$** (say $\sigma(u^*) = [4] \setminus \{k\}$, so $u^* \in B_i$ for all $i \neq k$, and $u^* \notin B_k$).
  - In $\mathcal{A}$: Among the $15$ maxima $S_I$ ($I \neq \emptyset$), *only* $S_{\{k\}} = B_k$ omits $u^*$, and $\mathcal{A}_{\{k\}} = \{B_k\}$ has no residual members ($1$ omission in $\mathcal{A}_1$). For *every* pair $\{i, j\} \subseteq [4]$ (all $6$ pairs), $\{i,j\} \cap ([4]\setminus\{k\}) \neq \emptyset$, so $u^* \in S_{\{i,j\}}$, giving at most $1$ omission per pair ($\le 6$ in $\mathcal{A}_2$). Every $S_I$ with $|I| \ge 3$ contains $u^*$, leaving at most $Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4$ omissions among residuals. Thus
    $$d_{\mathcal{A}}(u^*) \le 1 + 6 + Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4 = 7 + Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4.$$
  - In $\mathcal{B}$: For the three indices $i \in [4] \setminus \{k\}$, $u^* \in B_i \cap R_V$ gives $f_{\mathcal{B}_{\{i\}}}(u^*) \ge m_i - 1$ by (2), so $f_{\mathcal{B}_1}(u^*) \ge (b_1 - m_k) - 3$. Adding $f_{\mathcal{B}_3}(u^*) \ge 4$ and $f_{\mathcal{B}_4}(u^*) \ge 1$ over pairwise disjoint fibers yields
    $$f_{\mathcal{B}}(u^*) \ge b_1 - m_k + 2.$$
  - Substituting (1) and the Step 3 bounds as above:
    $$\begin{aligned}
    d_{\mathcal{A}}(u^*) - f_{\mathcal{B}}(u^*) &\le (7 + Q^{\mathcal{A}}_3 + Q^{\mathcal{A}}_4) - (b_1 - m_k + 2) \\
    &= 3 + 2 b_0 + m_k - b_3 - (Q^{\mathcal{A}}_4 + b_4) - b_4 \\
    &\le 3 + 2 + m_k - 4 - (R + 1) - 1 = m_k - R - 1.
    \end{aligned}$$
  - Since $u^* \in R_V \setminus B_k$, we have $\beta_k = |B_k \cap R_V| \le R - 1$, and hence by (2), $m_k \le \beta_k + 1 \le R$.
  - Therefore $d_{\mathcal{A}}(u^*) - f_{\mathcal{B}}(u^*) \le R - R - 1 = -1 < 0$, giving $f(u^*) \ge |\mathcal{A}| + 1 > |\mathcal{A}| > t$, again contradicting $f(u^*) \le t$.

In both cases we obtain a contradiction. Hence no Branch-C $5$-minimal counterexample exists. $\square$
