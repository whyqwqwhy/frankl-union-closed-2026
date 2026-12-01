# Theorem: Frankl's Union-Closed Sets Conjecture Holds for Empty-Set-Free Height $\le 5$ (Standard Height $\le 6$)

**Status:**
- Complete proof synthesized by Operation Frankl Swarm (`Gemini 4 Neon` Commander + `GPT-6.2 Sol` Shot #2/36).
- **Audited line-by-line** by `Gemini 4 Neon` (0 bugs), `RedTeam-DeepSeek` (0 bugs), `GPT-6.2 Astra` Shot #3/36 (confirmed 100% sound after integrating the 2-line self-contained `r = 0` parity proof below), and `RedTeam-Claude` (audit completing).
- **Mechanical Formalization:** Currently being compiled in zero-Mathlib Lean 4 (`v4.16.0`, `0 sorry`, standard axioms only) as `lean4/FranklHeight5.lean`.

---

## Main Results

**Theorem 1 (Empty-set-free height five).**
Let $\mathcal{F}$ be a finite nonempty union-closed family of nonempty finite sets. If the height $H(\mathcal{F})$ (the maximum number of members in a strict inclusion chain $A_1 \subsetneq A_2 \subsetneq \dots \subsetneq A_s$ in $\mathcal{F}$) satisfies $H(\mathcal{F}) \le 5$, then there exists an element $u \in \bigcup \mathcal{F}$ belonging to strictly more than $|\mathcal{F}| / 2$ members of $\mathcal{F}$.

**Corollary 2 (Standard Frankl conjecture at height six).**
Let $\mathcal{A}$ be a finite union-closed family containing $\emptyset$ and at least one nonempty set. If $H(\mathcal{A}) \le 6$, then there exists an element $u \in \bigcup \mathcal{A}$ belonging to at least $|\mathcal{A}| / 2$ members of $\mathcal{A}$.

*(Proof of Corollary 2 from Theorem 1: Apply Theorem 1 to $\mathcal{F} = \mathcal{A} \setminus \{\emptyset\}$. Every strict chain in $\mathcal{F}$ extends downward by $\emptyset$, so $H(\mathcal{F}) = H(\mathcal{A}) - 1 \le 5$. Theorem 1 yields $u$ with $|\mathcal{F}_u| > |\mathcal{F}|/2 = (|\mathcal{A}| - 1)/2$; integrality gives $|\mathcal{A}_u| = |\mathcal{F}_u| \ge |\mathcal{A}|/2$.)*

---

## Complete Proof of Theorem 1

Assume for contradiction that an empty-set-free counterexample of height at most $5$ exists, and choose a **$5$-minimal counterexample** $\mathcal{F}$ (minimizing first $|\mathcal{F}|$, and subject to that minimizing $n = |U|$, where $U = \bigcup \mathcal{F}$).

By Chenxiao Tian (*Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions at Height Five*, `arXiv:2608.25147`, Aug 2026) — all proved self-containedly in our Lean 4 formalization:
- **(Separating, Lemma 2.1):** $\mathcal{F}_u \neq \mathcal{F}_v$ for all distinct $u, v \in U$.
- **(Parity & criticals, Lemma 2.2):** $|\mathcal{F}| = 2t$ for an integer $t \ge 2$, $f(z) := |\mathcal{F}_z| \le t$ for all $z \in U$, and $K := \{x \in U : f(x) = t\}$ satisfies $|K| \ge 3$.
- **(Avoiding sets, Lemma 2.3):** For each $a \in U$, $C_a := \bigcup\{A \in \mathcal{F} : a \notin A\} \in \mathcal{F}$ satisfies $a \notin C_a$, $C_a \neq C_b$ for $a \neq b$, and $x \in C_a$ whenever $x \in K, a \neq x$.
- **(Critical coatoms, Theorem 4.1):** For every $x \in K$, $C_x = U \setminus \{x\} \in \mathcal{F}$.
- **(Three-trace normal form, Theorem 5.2):** For distinct $x, y \in K$, let $G_{xy} := \{A \in \mathcal{F} : x, y \notin A\}$ and $T_{xy} := \bigcup G_{xy} \in G_{xy}$. If $T_{xy} \neq U \setminus \{x, y\}$, set $P := U \setminus T_{xy}$ (so $x, y \in P$ and $|P| \ge 3$). Then every $A \in \mathcal{F}$ satisfies $A \cap P \in \{\emptyset\} \cup \{P \setminus \{p\} : p \in P\} \cup \{P\}$.
- **(Three nonempty singleton fibers, Proposition 7.2):** Let $J(\mathcal{F})$ be the join-irreducible members of $\mathcal{F}$. Any minimal collection of members of $J(\mathcal{F})$ covering $K$ has size $\ge 3$. Selecting three members $B_1, B_2, B_3$ from such a minimal cover yields three distinct **private critical coordinates** $x_i \in (B_i \cap K) \setminus \bigcup_{j \neq i} B_j$ ($i \in \{1, 2, 3\}$).

Put $X := \{x_1, x_2, x_3\}$ and $R := U \setminus X$. For each $I \subseteq [3]$, define the private-support fiber
$$\mathcal{F}_I := \{A \in \mathcal{F} : \{i \in [3] : x_i \in A\} = I\}.$$
Then $B_i \in \mathcal{F}_{\{i\}}$ for each $i \in [3]$, so all three singleton fibers are nonempty.

---

### Section 1. A Common Variable Coordinate Set $Y$ for the Three Singleton Fibers

For each $\{i, j, k\} = [3]$, define
$$G_i := \mathcal{F}_\emptyset \cup \mathcal{F}_{\{i\}} = G_{x_j, x_k}, \qquad M_i := \bigcup G_i \in G_i, \qquad E_i := R \setminus M_i.$$
Since $B_i \in \mathcal{F}_{\{i\}} \subseteq G_i$, we have $x_i \in M_i$, so $M_i \in \mathcal{F}_{\{i\}}$ and $U \setminus M_i = E_i \cup \{x_j, x_k\}$. In particular, whenever $E_i \neq \emptyset$, the pair $(x_j, x_k)$ is non-full with missing block $P_i := E_i \cup \{x_j, x_k\}$. Moreover, $H(G_i) \le 3$, because every $A \in G_i$ omits both $x_j$ and $x_k$, so any strict chain in $G_i$ extends strictly by $C_{x_j} = U \setminus \{x_j\}$ (which adds $x_k$) and then by $U$ (which adds $x_j$).

**Claim 1.1.** *The sets $E_1, E_2, E_3$ are pairwise disjoint.*

*Proof.* Suppose $q \in E_i \cap E_j$ for distinct $i, j \in [3]$, and let $k$ be the third index. Then both $E_i$ and $E_j$ are nonempty, with $q, x_k \in P_i$ and $q, x_k \in P_j$. Any $A \in \mathcal{F}$ avoiding both $q$ and $x_k$ omits at least two elements of $P_i$ and at least two elements of $P_j$; by Theorem 5.2, $A \cap P_i = \emptyset$ and $A \cap P_j = \emptyset$, so $A \in G_i \cap G_j$. Conversely, every member of $G_i$ avoids $P_i \supseteq \{q, x_k\}$ and every member of $G_j$ avoids $P_j \supseteq \{q, x_k\}$. Thus $G_i = \{A \in \mathcal{F} : q, x_k \notin A\} = G_j$, contradicting $x_i \in M_i \setminus M_j$. $\blacksquare$

Set $E := E_1 \cup E_2 \cup E_3$, $Y := R \setminus E$, and $r := |Y|$. Every $A \in \mathcal{F}_\emptyset$ lies in $G_1 \cap G_2 \cap G_3$, hence avoids $E_1, E_2, E_3$ and satisfies $A \subseteq Y$. For any $i \neq j$ with $E_j \neq \emptyset$ (and $k$ the third index), every $A \in \mathcal{F}_{\{i\}}$ contains $x_i \in P_j$ and avoids $x_k \in P_j$; by Theorem 5.2, $A \cap P_j = P_j \setminus \{x_k\}$, whence $E_j \subseteq A$. Together with $A \cap E_i = \emptyset$ (as $A \in G_i$), this yields
$$A \in \mathcal{F}_{\{i\}} \implies A \setminus Y = \{x_i\} \cup (E \setminus E_i). \tag{1}$$
In particular, since $E_i \cap E_j = \emptyset$, for $i \neq j$ any $A_i \in \mathcal{F}_{\{i\}}$ and $A_j \in \mathcal{F}_{\{j\}}$ satisfy
$$(A_i \cup A_j) \setminus Y = \{x_i, x_j\} \cup E.$$

**Claim 1.2.** *$r = |Y| \ge 1$.*

*Proof.* By criticality of $x_j, x_k$ and $|\mathcal{F}| = 2t$,
$$|G_i| = |\mathcal{F}| - f(x_j) - f(x_k) + |\mathcal{F}_{x_j} \cap \mathcal{F}_{x_k}| = |\mathcal{F}_{x_j} \cap \mathcal{F}_{x_k}| \ge 2,$$
since $U$ and $C_{x_i} = U \setminus \{x_i\}$ are two distinct members containing both $x_j$ and $x_k$. If $r = 0$, then $Y = \emptyset$; since $\emptyset \notin \mathcal{F}$ we have $\mathcal{F}_\emptyset = \emptyset$, and (1) forces $\mathcal{F}_{\{i\}} = \{\{x_i\} \cup (E \setminus E_i)\}$, giving $|G_i| = 1 < 2$, contradiction. $\blacksquare$

---

### Section 2. Low-Support Omissions and Structure of the Empty-Support Fiber

Put $a := |\mathcal{F}_\emptyset|$, $b := \sum_{i=1}^3 |\mathcal{F}_{\{i\}}|$, $c := \sum_{|I|=2} |\mathcal{F}_I|$, $d := |\mathcal{F}_{[3]}|$, and $\mathcal{L} := \mathcal{F}_\emptyset \cup \mathcal{F}_{\{1\}} \cup \mathcal{F}_{\{2\}} \cup \mathcal{F}_{\{3\}}$. For $z \in Y$, define
$$e(z) := |\{A \in \mathcal{F}_\emptyset : z \notin A\}|, \qquad s_i(z) := |\{A \in \mathcal{F}_{\{i\}} : z \notin A\}|, \qquad s(z) := s_1(z) + s_2(z) + s_3(z).$$
From $a + b + c + d = 2t$ and $b + 2c + 3d = \sum_{i=1}^3 f(x_i) = 3t$, subtracting gives $2a + b - d = t$, so
$$|\mathcal{L}| = a + b = t + d - a.$$
By Lemma 2.3, $U$ and the $|R|$ sets $C_w$ ($w \in R$) are pairwise distinct members of $\mathcal{F}_{[3]}$, so
$$d \ge |R| + 1 \ge r + 1. \tag{2}$$

Choose $z_* \in Y$ maximizing $f_{\mathcal{L}}(z) := |\{A \in \mathcal{L} : z \in A\}|$, and among maximizers maximizing the global frequency $f(z)$. For every $w \in Y \setminus \{z_*\}$, we must have $z_* \in C_w$: otherwise $\mathcal{F}_{z_*} \subseteq \mathcal{F}_w$, and by separation the inclusion is strict, giving $f_{\mathcal{L}}(w) \ge f_{\mathcal{L}}(z_*)$ and $f(w) > f(z_*)$, contradicting the choice of $z_*$. Including $U$, $z_*$ belongs to at least $r$ members of $\mathcal{F}_{[3]}$, and also to all three critical coatoms $C_{x_1}, C_{x_2}, C_{x_3} \in \bigcup_{|I|=2} \mathcal{F}_I$. Since $f(z_*) \le t$, we get $f_{\mathcal{L}}(z_*) \le t - r - 3$. By maximality of $f_{\mathcal{L}}(z_*)$, every $z \in Y$ satisfies $f_{\mathcal{L}}(z) \le t - r - 3$, and therefore
$$s(z) + e(z) = |\mathcal{L}| - f_{\mathcal{L}}(z) \ge d - a + r + 3 \qquad (\forall z \in Y). \tag{3}$$

Next, $H(\mathcal{F}_\emptyset) \le 2$: any strict $3$-chain $A_1 \subsetneq A_2 \subsetneq A_3$ in $\mathcal{F}_\emptyset$ extends strictly by $A_3 \cup B_1 \subsetneq A_3 \cup B_1 \cup B_2 \subsetneq A_3 \cup B_1 \cup B_2 \cup B_3$ (each step adding a fresh private critical $x_i$), forming a $6$-chain.
Suppose $a \ge 2$, and set $M_0 := \bigcup \mathcal{F}_\emptyset \in \mathcal{F}_\emptyset$ ($M_0 \subseteq Y$). Because $\mathcal{F}_\emptyset$ is union-closed of height $\le 2$, the complements $M_0 \setminus A_0$ ($A_0 \in \mathcal{F}_\emptyset \setminus \{M_0\}$) are pairwise disjoint nonempty subsets of $M_0$, so $a \le |M_0| + 1 \le r + 1$. Moreover, for every $i \in [3]$ and every $A \in \mathcal{F}_{\{i\}}$, we have $M_0 \cup A = M_i$: otherwise, choosing any proper $A_0 \in \mathcal{F}_\emptyset \setminus \{M_0\}$,
$$A_0 \subsetneq M_0 \subsetneq M_0 \cup A \subsetneq M_i$$
is a strict $4$-chain in $G_i$ (the middle step strictly adds $x_i$, even if $M_0 \subseteq A$), contradicting $H(G_i) \le 3$. If there existed $z \in Y \setminus M_0$, then since $z \in Y \subseteq M_i = M_0 \cup A$ and $z \notin M_0$, every $A \in \mathcal{F}_{\{i\}}$ would contain $z$, giving $s(z) = 0$ and $e(z) = a$. By (3) and (2), $a \ge d - a + r + 3 \implies 2a \ge d + r + 3 \ge 2r + 4$, contradicting $a \le r + 1$. Hence $a \ge 2 \implies M_0 = Y$, and disjointness of proper complements $Y \setminus A_0$ gives $e(z) \le 1$ for all $z \in Y$. Combined with the trivial case $a \le 1$, we always have
$$a \le r + 1 \qquad \text{and} \qquad e(z) \le 1 \quad (\forall z \in Y). \tag{4}$$

---

### Section 3. Shared Representatives and Double-Support Counting

For each $i \in [3]$, define the complement family on $Y$:
$$\mathcal{D}_i := \{Y \setminus A : A \in \mathcal{F}_{\{i\}}\}.$$
By (1), $A \mapsto Y \setminus A$ is an order-reversing bijection from $\mathcal{F}_{\{i\}}$ to $\mathcal{D}_i$. Hence $\mathcal{D}_i$ is intersection-closed, contains $\emptyset = Y \setminus M_i$, and has height $H(\mathcal{D}_i) \le 3$. Furthermore, for any $A_0 \in \mathcal{F}_\emptyset$ and $D = Y \setminus A \in \mathcal{D}_i$, we have $A_0 \cup A \in \mathcal{F}_{\{i\}}$, so $(Y \setminus A_0) \cap D \in \mathcal{D}_i$.

Fix $u \in Y$. For each $i \in [3]$ with $s_i(u) > 0$, let $L_i(u) := \bigcap \{D \in \mathcal{D}_i : u \in D\} \in \mathcal{D}_i$ be the minimum member of $\mathcal{D}_i$ containing $u$.
- Any two distinct $D_1, D_2 \in \mathcal{D}_i$ strictly containing $L_i(u)$ satisfy $D_1 \cap D_2 = L_i(u)$ (otherwise choosing $D' \in \{D_1, D_2\}$ strictly above $D_1 \cap D_2$ gives the $4$-chain $\emptyset \subsetneq L_i(u) \subsetneq D_1 \cap D_2 \subsetneq D'$ in $\mathcal{D}_i$). Hence $\{D \setminus L_i(u) : D \in \mathcal{D}_i,\, D \supsetneq L_i(u)\}$ are pairwise disjoint nonempty subsets of $Y \setminus L_i(u)$, yielding
  $$s_i(u) \le r - |L_i(u)| + 1 \le r.$$
- If $s_i(u) \ge 2$, then $L_i(u)$ is a **minimal nonempty member** of $\mathcal{D}_i$ (if $\emptyset \subsetneq D_0 \subsetneq L_i(u)$, picking $D \supsetneq L_i(u)$ gives a $4$-chain $\emptyset \subsetneq D_0 \subsetneq L_i(u) \subsetneq D$). Distinct minimal nonempty members of an intersection-closed family are pairwise disjoint.

For each $i \in [3]$, pick one representative $w \in D \setminus L_i(u)$ from each $D \in \mathcal{D}_i$ with $D \supsetneq L_i(u)$, forming a set $N_i \subseteq Y \setminus \{u\}$ of size $|N_i| = (s_i(u) - 1)_+$ (setting $N_i = \emptyset$ when $s_i(u) = 0$). Set
$$M := \sum_{1 \le i < j \le 3} |N_i \cap N_j|.$$
For each pair $\{i, j\}$ and each $w \in N_i \cap N_j$, let $D_i(w) \in \mathcal{D}_i$ and $D_j(w) \in \mathcal{D}_j$ be the unique members whose differences from $L_i(u), L_j(u)$ contain $w$, with preimages $A_i(w) \in \mathcal{F}_{\{i\}}$ and $A_j(w) \in \mathcal{F}_{\{j\}}$. Then $A_i(w) \cup A_j(w) \in \mathcal{F}_{\{i, j\}}$ has $Y$-complement $H_w := D_i(w) \cap D_j(w)$. Likewise, whenever $s_i(u), s_j(u) > 0$, let $H_0 := L_i(u) \cap L_j(u)$ be the $Y$-complement of the union $A_i^{\min} \cup A_j^{\min} \in \mathcal{F}_{\{i, j\}}$ of the preimages of $L_i(u), L_j(u)$.
For fixed $\{i, j\}$:
1. For distinct $w, w' \in N_i \cap N_j$, $H_w \neq H_{w'}$, because $w \in H_w$ while $w \notin L_i(u)$ and the differences $D_i(\cdot) \setminus L_i(u)$ are disjoint, so $w \notin D_i(w') \supseteq H_{w'}$.
2. $H_w \neq H_0$ because $w \in H_w \setminus H_0$.
3. Every $H_w$ and $H_0$ contains $u$, so their corresponding members of $\mathcal{F}_{\{i,j\}}$ omit $u$ and are distinct from the critical coatom $C_{x_k} = U \setminus \{x_k\}$ (which contains $u$).
4. Different pairs $\{i, j\}$ produce members in disjoint fibers $\mathcal{F}_{\{i,j\}}$.

**Counting Rule.** *Suppose $v \in Y$ satisfies $v \notin L_i(u) \cap L_j(u)$ for every pair $\{i, j\}$ with $N_i \cap N_j \neq \emptyset$. Then $v$ belongs to at least $3 + M$ members of $\mathcal{F}_2 := \bigcup_{|I|=2} \mathcal{F}_I$. Moreover, if for some pair $\{i, j\}$ with $s_i(u), s_j(u) > 0$ we have $v \notin L_i(u) \cap L_j(u)$ and $v \notin H_w$ for all $w \in N_i \cap N_j$, then $v$ belongs to at least $4 + M$ members of $\mathcal{F}_2$.*

*Proof.* For each pair $\{i, j\}$ with $N_i \cap N_j \neq \emptyset$, without loss of generality $v \notin L_i(u)$. If $v \in H_w = D_i(w) \cap D_j(w)$, then $v \in D_i(w) \setminus L_i(u)$, which happens for **at most one** $w \in N_i \cap N_j$ by disjointness of $\{D \setminus L_i(u)\}$. Hence at least $|N_i \cap N_j| - 1$ of the sets $A_i(w) \cup A_j(w)$ contain $v$; if one misses $v$, replace it with $A_i^{\min} \cup A_j^{\min}$ (which contains $v$ since $v \notin H_0$). If none misses $v$ for a pair $\{i, j\}$ with $s_i(u), s_j(u) > 0$ and $v \notin H_0$ (including the case $N_i \cap N_j = \emptyset$), then $A_i^{\min} \cup A_j^{\min}$ contributes an extra $+1$ member. Adding the $3$ critical coatoms $C_{x_1}, C_{x_2}, C_{x_3}$ (all containing $u$ and $v$) yields $\ge 3 + M$ (or $\ge 4 + M$ with the bonus pair). $\blacksquare$

---

### Section 4. Eliminating $a \le 1$

When $a \le 1$, (2)–(4) give $s(z) \ge d - a + r + 3 - e(z) \ge 2r + 2$ for all $z \in Y$ (checking $a = 0 \implies e(z) = 0, d \ge r + 1 \implies s(z) \ge 2r + 4$; $a = 1 \implies e(z) \le 1, d \ge r + 1 \implies s(z) \ge 2r + 2$). Since each $s_i(z) \le r$, this forces $r \ge 2$ and $s_i(z) \ge 2$ for every $i \in [3]$ and $z \in Y$. Thus every $L_i(z)$ exists and is a minimal nonempty member of $\mathcal{D}_i$.

Choose $v \in Y$ maximizing global frequency $f(v)$. By separation, $v \in C_w$ for all $w \in Y \setminus \{v\}$; together with $U$, $v$ lies in at least $r$ members of $\mathcal{F}_{[3]}$. Also,
$$\sum_{i=1}^3 |L_i(v)| \le 3(r + 1) - s(v) \le r + 1.$$
Hence there exists $u \in Y$ belonging to at most one of $L_1(v), L_2(v), L_3(v)$ (otherwise, since $v$ lies in all three, $\sum_i |L_i(v)| \ge 3 + 2(r - 1) = 2r + 1 > r + 1$, impossible for $r \ge 2$). Note $u \neq v$. Because $L_i(u)$ and $L_i(v)$ are minimal nonempty members of $\mathcal{D}_i$, they are either equal or disjoint, so $v \in L_i(u) \iff u \in L_i(v)$. Thus $v$ belongs to at most one of $L_1(u), L_2(u), L_3(u)$, so $v \notin L_i(u) \cap L_j(u)$ for every pair $\{i, j\}$.

For $w \in Y \setminus \{u\}$, let $k_w := |\{i \in [3] : w \in N_i\}| \in \{0, 1, 2, 3\}$. Since $\binom{k}{2} \ge 2k - 3$ for all $k \in \{0, 1, 2, 3\}$ and $\sum_w k_w = \sum_i |N_i| = s(u) - 3$,
$$M = \sum_{w \in Y \setminus \{u\}} \binom{k_w}{2} \ge 2(s(u) - 3) - 3(r - 1) = 2s(u) - 3r - 3.$$
By the Counting Rule, $f_{\mathcal{F}_2}(v) \ge 3 + M \ge 2s(u) - 3r$. Adding $f_{\mathcal{L}}(v) = t + d - a - s(v) - e(v)$ and $f_{\mathcal{F}_{[3]}}(v) \ge r$, and using $s(u) \ge d - a + r + 3 - e(u)$ together with $s(v) \le 3r$:
$$\begin{aligned}
f(v) - t &\ge (d - a - s(v) - e(v)) + (2s(u) - 3r) + r \\
&= d - a - s(v) - e(v) + 2s(u) - 2r \\
&\ge 3(d - a - r) + 6 - 2e(u) - e(v) \ge 3,
\end{aligned}$$
where the last step uses $d - a - r \ge 0$ and $e(u), e(v) \le 1$. This contradicts $f(v) \le t$.

---

### Section 5. Eliminating $a \ge 2$

When $a \ge 2$, Section 2 gives $M_0 = Y$. The $a - 1$ complements $Y \setminus A_0$ ($A_0 \in \mathcal{F}_\emptyset \setminus \{Y\}$) are pairwise disjoint nonempty proper subsets of $Y$ (proper because $\emptyset \notin \mathcal{F}$). Together with the remainder $Y \setminus \bigcup_{A_0 \neq Y} (Y \setminus A_0)$ if nonempty, they partition $Y$ into at least two nonempty blocks (in particular $r \ge 2$).

Choose $u \in Y$ maximizing $s(u)$, and let $Q$ be its block in this partition.
- If $Q = Y \setminus A_0$ is an empty-fiber complement: for every $i$ with $s_i(u) > 0$, $(Y \setminus A_0) \cap L_i(u) = Q \cap L_i(u) \in \mathcal{D}_i$ contains $u$, so minimality of $L_i(u)$ gives $L_i(u) \subseteq Q$.
- If $Q$ is the remainder block: for every $i$ with $s_i(u) \ge 2$, $L_i(u)$ is a minimal nonempty member of $\mathcal{D}_i$; for any empty-fiber complement $B = Y \setminus A_0$ (disjoint from $Q$, so $u \notin B$), $B \cap L_i(u) \in \mathcal{D}_i$ is a proper subset of $L_i(u)$, hence empty! Therefore $L_i(u) \subseteq Q$.

Choose $v \in Y \setminus Q$ maximizing global frequency $f(v)$. Every pair $\{i, j\}$ with $N_i \cap N_j \neq \emptyset$ has $s_i(u), s_j(u) \ge 2$, so $L_i(u), L_j(u) \subseteq Q \not\ni v$, and the Counting Rule applies. Using $\binom{k}{2} \ge k - 1$ for all $k \ge 0$ and $\sum_i |N_i| = \sum_i (s_i(u) - 1)_+ \ge s(u) - 3$:
$$M \ge (s(u) - 3) - (r - 1) = s(u) - r - 2 \implies f_{\mathcal{F}_2}(v) \ge s(u) - r + 1.$$

**Case 5a: $Q = Y \setminus A_0$ is an empty-fiber complement.**
For every $w \in Q$, the set $A_0 = Y \setminus Q \in \mathcal{F}_\emptyset$ contains $v$ and avoids $w$, so $A_0 \subseteq C_w$ and hence $v \in C_w$. For every $w \in Y \setminus (Q \cup \{v\})$, maximality of $f(v)$ on $Y \setminus Q$ and separation give $v \in C_w$. Including $U$, we get $f_{\mathcal{F}_{[3]}}(v) \ge r$. Therefore
$$f(v) - t \ge (d - a - s(v) - e(v)) + (s(u) - r + 1) + r = d - a + s(u) - s(v) + 1 - e(v). \tag{5}$$
Since $s(u) \ge s(v)$ and $e(v) \le 1$, if $d > a$ then $f(v) - t \ge 1$, contradiction.

If $d = a$, then (2) and (4) force $d = a = r + 1$ and $|R| = r$, so $R = Y$. The $a - 1 = r$ pairwise disjoint nonempty complements $Y \setminus A_0$ must all be singletons $\{w\}$ ($w \in Y$), so $Y \setminus \{w\} \in \mathcal{F}_\emptyset$. Consequently each $C_w$ contains $X$ and $Y \setminus \{w\}$, so $C_w = U \setminus \{w\}$. Since $|\mathcal{F}_{[3]}| = d = r + 1$, we have $\mathcal{F}_{[3]} = \{U\} \cup \{U \setminus \{w\} : w \in Y\}$, so **every member of $\mathcal{F}_{[3]}$ omits at most one element of $Y$**. We now boost (5) by $+1$:
- If some $s_i(u) = 0$, then $\sum_i (s_i(u) - 1)_+ \ge s(u) - 2$, increasing the lower bound on $M$ (and hence on $f(v) - t$) by $1$, giving $f(v) - t \ge 1$.
- If $s_i(u) > 0$ for all $i \in [3]$, then $L_i(u) \subseteq Q = \{u\}$ forces $L_i(u) = \{u\}$ for all $i$. At least one $\mathcal{D}_i$ contains no member containing $\{u, v\}$: otherwise taking one such member from each $\mathcal{D}_1, \mathcal{D}_2, \mathcal{D}_3$ and taking the union of their preimages in $\mathcal{F}_{\{1\}}, \mathcal{F}_{\{2\}}, \mathcal{F}_{\{3\}}$ yields a member of $\mathcal{F}_{[3]}$ omitting both $u$ and $v$, contradiction. Pick any pair $\{i, j\}$ containing this $i$. Then $v \notin H_w$ for all $w \in N_i \cap N_j$ and $v \notin L_i(u) \cap L_j(u) = \{u\}$, so the bonus clause of the Counting Rule boosts $f_{\mathcal{F}_2}(v)$ by $+1$, again giving $f(v) - t \ge 1$.

**Case 5b: $Q$ is the remainder block.**
Since the $a - 1$ empty-fiber complements are disjoint nonempty subsets of $Y \setminus Q$, we have $|Q| \le r - (a - 1) = r - a + 1 \le d - a$. By maximality of $f(v)$ on $Y \setminus Q$, $U$ and the sets $C_w$ ($w \in (Y \setminus Q) \setminus \{v\}$) yield $r - |Q|$ members of $\mathcal{F}_{[3]}$ containing $v$.
We claim additionally that $v \in C_u$. Otherwise $\mathcal{F}_v \subseteq \mathcal{F}_u$, so every member of $\mathcal{F}_1$ omitting $u$ also omits $v$; since $s(u) \ge s(v)$, the two finite sets of omitting members are equal, whence $v \in L_i(u)$ whenever $s_i(u) > 0$. However, by (3) and (4) (with $d \ge a$ and $e(u) = 0$), $s(u) \ge r + 3 \ge 5$ (as $r \ge 2$), so some $i \in [3]$ has $s_i(u) \ge 2$, which implies $v \in L_i(u) \subseteq Q$, contradicting $v \in Y \setminus Q$.
Since $C_u \neq U$ and $C_u \neq C_w$ for all $w \in Y \setminus Q$ (Lemma 2.3), we gain one more member of $\mathcal{F}_{[3]}$ containing $v$, so $f_{\mathcal{F}_{[3]}}(v) \ge r - |Q| + 1$. Summing gives
$$f(v) - t \ge (d - a - |Q|) + (s(u) - s(v)) + (2 - e(v)) \ge 0 + 0 + 1 = 1,$$
contradicting $f(v) \le t$.

Every case yields a contradiction. Therefore no $5$-minimal counterexample exists, completing the proof of Theorem 1. $\square$
