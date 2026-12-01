/-!
  PART II: Complete Formalization of Sections 1–5 of the Height-5 Contradiction
  and Top-Level Theorems `frankl_height5` & `frankl_height6_with_empty`.
-/

namespace FranklH5
namespace MinH5

/-- Fix a 5-minimal counterexample together with 3 private criticals `x : Fin 3 → Fin n`
    and their singleton-support witnesses `B : Fin 3 → SetV n` (extracted via `exists_three_private_crits`). -/
structure H5Setup (n : Nat) where
  M : MinH5 n
  x : Fin 3 → Fin n
  B : Fin 3 → SetV n
  hx_crit : ∀ i, M.isCrit (x i)
  hx_inj : ∀ i j, x i = x j → i = j
  hB_mem : ∀ i, B i ∈ M.F
  hB_priv : ∀ i j, B i (x j) = decide (i = j)

namespace H5Setup

/-- Helper: other two indices in `Fin 3`. -/
def oth1 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def oth2 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

theorem oth_distinct (i : Fin 3) :
    i ≠ oth1 i ∧ i ≠ oth2 i ∧ oth1 i ≠ oth2 i ∧
    (∀ j : Fin 3, j = i ∨ j = oth1 i ∨ j = oth2 i) := by
  refine fin3_cases (P := fun idx => idx ≠ oth1 idx ∧ idx ≠ oth2 idx ∧ oth1 idx ≠ oth2 idx ∧
      ∀ j : Fin 3, j = idx ∨ j = oth1 idx ∨ j = oth2 idx) ?_ ?_ ?_ i
  · exact ⟨by decide, by decide, by decide, fin3_cases (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩
  · exact ⟨by decide, by decide, by decide, fin3_cases (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))⟩
  · exact ⟨by decide, by decide, by decide, fin3_cases (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩

theorem third_idx {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
  have hall : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, k ≠ a ∧ k ≠ b ∧ ∀ m : Fin 3, m = a ∨ m = b ∨ m = k :=
    fin3_cases
      (fin3_cases (fun h => absurd rfl h)
        (fun _ => ⟨2, by decide, by decide, fin3_cases (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩)
        (fun _ => ⟨1, by decide, by decide, fin3_cases (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))⟩))
      (fin3_cases
        (fun _ => ⟨2, by decide, by decide, fin3_cases (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))⟩)
        (fun h => absurd rfl h)
        (fun _ => ⟨0, by decide, by decide, fin3_cases (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))⟩))
      (fin3_cases
        (fun _ => ⟨1, by decide, by decide, fin3_cases (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩)
        (fun _ => ⟨0, by decide, by decide, fin3_cases (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)⟩)
        (fun h => absurd rfl h))
  exact hall i j hij

/-! ### Section 1: Fibers `F_0, F_{i}, F_2, F_3`, Tops `M_i`, Disjoint `E_i`, and Common Set `Y` -/

def supp3 {n : Nat} (S : H5Setup n) (A : SetV n) : Nat :=
  (if A (S.x 0) then 1 else 0) + (if A (S.x 1) then 1 else 0) + (if A (S.x 2) then 1 else 0)

def F0 {n : Nat} (S : H5Setup n) : List (SetV n) :=
  S.M.F.filter (fun A => !A (S.x 0) && !A (S.x 1) && !A (S.x 2))

def Fi {n : Nat} (S : H5Setup n) (i : Fin 3) : List (SetV n) :=
  S.M.F.filter (fun A =>
    A (S.x 0) == decide ((0 : Fin 3) = i) &&
    A (S.x 1) == decide ((1 : Fin 3) = i) &&
    A (S.x 2) == decide ((2 : Fin 3) = i))

def F1 {n : Nat} (S : H5Setup n) : List (SetV n) :=
  S.M.F.filter (fun A => S.supp3 A == 1)

def F2 {n : Nat} (S : H5Setup n) : List (SetV n) :=
  S.M.F.filter (fun A => S.supp3 A == 2)

def Fij {n : Nat} (S : H5Setup n) (i j : Fin 3) : List (SetV n) :=
  S.M.F.filter (fun A =>
    A (S.x 0) == decide ((0 : Fin 3) = i ∨ (0 : Fin 3) = j) &&
    A (S.x 1) == decide ((1 : Fin 3) = i ∨ (1 : Fin 3) = j) &&
    A (S.x 2) == decide ((2 : Fin 3) = i ∨ (2 : Fin 3) = j))

def F3 {n : Nat} (S : H5Setup n) : List (SetV n) :=
  S.M.F.filter (fun A => A (S.x 0) && A (S.x 1) && A (S.x 2))

def Low {n : Nat} (S : H5Setup n) : List (SetV n) :=
  S.M.F.filter (fun A => S.supp3 A <= 1)

def Gi {n : Nat} (S : H5Setup n) (i : Fin 3) : List (SetV n) :=
  S.M.Gxy (S.x (oth1 i)) (S.x (oth2 i))

theorem mem_F0_iff {n : Nat} (S : H5Setup n) (A : SetV n) :
    A ∈ S.F0 ↔ A ∈ S.M.F ∧ ∀ j : Fin 3, A (S.x j) = false := by
  unfold F0; rw [List.mem_filter]
  constructor
  · intro ⟨hA, hp⟩; simp at hp; exact ⟨hA, fin3_cases hp.1.1 hp.1.2 hp.2⟩
  · intro ⟨hA, h⟩; exact ⟨hA, by simp [h 0, h 1, h 2]⟩

theorem mem_Fi_iff {n : Nat} (S : H5Setup n) (i : Fin 3) (A : SetV n) :
    A ∈ S.Fi i ↔ A ∈ S.M.F ∧ ∀ j : Fin 3, A (S.x j) = decide (j = i) := by
  unfold Fi; rw [List.mem_filter]
  constructor
  · intro ⟨hA, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hA, fin3_cases (P := fun j => A (S.x j) = decide (j = i)) hp.1.1 hp.1.2 hp.2⟩
  · intro ⟨hA, h⟩
    exact ⟨hA, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨h 0, h 1⟩, h 2⟩⟩

theorem mem_Fij_iff {n : Nat} (S : H5Setup n) (i j : Fin 3) (A : SetV n) :
    A ∈ S.Fij i j ↔ A ∈ S.M.F ∧ ∀ m : Fin 3, A (S.x m) = decide (m = i ∨ m = j) := by
  unfold Fij; rw [List.mem_filter]
  constructor
  · intro ⟨hA, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hA, fin3_cases (P := fun m => A (S.x m) = decide (m = i ∨ m = j)) hp.1.1 hp.1.2 hp.2⟩
  · intro ⟨hA, h⟩
    exact ⟨hA, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨h 0, h 1⟩, h 2⟩⟩

theorem mem_F3_iff {n : Nat} (S : H5Setup n) (A : SetV n) :
    A ∈ S.F3 ↔ A ∈ S.M.F ∧ ∀ j : Fin 3, A (S.x j) = true := by
  unfold F3; rw [List.mem_filter]
  constructor
  · intro ⟨hA, hp⟩; simp at hp; exact ⟨hA, fin3_cases hp.1.1 hp.1.2 hp.2⟩
  · intro ⟨hA, h⟩; exact ⟨hA, by simp [h 0, h 1, h 2]⟩

theorem B_mem_Fi {n : Nat} (S : H5Setup n) (i : Fin 3) : S.B i ∈ S.Fi i := by
  rw [S.mem_Fi_iff]
  refine ⟨S.hB_mem i, fun j => ?_⟩
  rw [S.hB_priv i j]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem Fi_sub_Gi {n : Nat} (S : H5Setup n) (i : Fin 3) {A : SetV n} (hA : A ∈ S.Fi i) : A ∈ S.Gi i := by
  rw [S.mem_Fi_iff] at hA
  unfold Gi Gxy; rw [List.mem_filter]
  have ⟨h1, h2, _, _⟩ := oth_distinct i
  exact ⟨hA.1, by simp [hA.2 (oth1 i), hA.2 (oth2 i), Ne.symm h1, Ne.symm h2]⟩

theorem F0_sub_Gi {n : Nat} (S : H5Setup n) (i : Fin 3) {A : SetV n} (hA : A ∈ S.F0) : A ∈ S.Gi i := by
  rw [S.mem_F0_iff] at hA
  unfold Gi Gxy; rw [List.mem_filter]
  exact ⟨hA.1, by simp [hA.2 (oth1 i), hA.2 (oth2 i)]⟩

theorem Gi_mem_iff {n : Nat} (S : H5Setup n) (i : Fin 3) (A : SetV n) :
    A ∈ S.Gi i ↔ A ∈ S.F0 ∨ A ∈ S.Fi i := by
  unfold Gi Gxy
  rw [List.mem_filter, S.mem_F0_iff, S.mem_Fi_iff]
  have ⟨h1, h2, _, hcov⟩ := oth_distinct i
  constructor
  · intro ⟨hA, hp⟩
    simp at hp
    cases hAi : A (S.x i)
    · left; refine ⟨hA, fun j => ?_⟩
      rcases hcov j with rfl | rfl | rfl
      · exact hAi
      · exact hp.1
      · exact hp.2
    · right; refine ⟨hA, fun j => ?_⟩
      rcases hcov j with rfl | rfl | rfl
      · simp [hAi]
      · simp [hp.1, Ne.symm h1]
      · simp [hp.2, Ne.symm h2]
  · intro h
    cases h with
    | inl h0 => exact ⟨h0.1, by simp [h0.2 (oth1 i), h0.2 (oth2 i)]⟩
    | inr hi => exact ⟨hi.1, by simp [hi.2 (oth1 i), hi.2 (oth2 i), Ne.symm h1, Ne.symm h2]⟩

theorem Gi_nonempty {n : Nat} (S : H5Setup n) (i : Fin 3) : S.Gi i ≠ [] := by
  intro h; have := S.Fi_sub_Gi i (S.B_mem_Fi i); rw [h] at this; simp at this

theorem Gi_uc {n : Nat} (S : H5Setup n) (i : Fin 3) :
    ∀ A ∈ S.Gi i, ∀ B ∈ S.Gi i, cup A B ∈ S.Gi i :=
  S.M.Gxy_uc (S.x (oth1 i)) (S.x (oth2 i))

theorem Gi_no4 {n : Nat} (S : H5Setup n) (i : Fin 3) : NoChain4 (S.Gi i) := by
  have ⟨_, _, h12, _⟩ := oth_distinct i
  exact S.M.Gxy_no4 (S.hx_crit (oth1 i)) (S.hx_crit (oth2 i)) (fun h => h12 (S.hx_inj _ _ h))

/-- Top `M_i = ⋃ G_i ∈ Fi i`. -/
theorem exists_Mi {n : Nat} (S : H5Setup n) (i : Fin 3) :
    ∃ Mi ∈ S.Gi i, (∀ A ∈ S.Gi i, sub A Mi) ∧ (∀ u : Fin n, Mi u = true → ∃ A ∈ S.Gi i, A u = true) :=
  list_union_mem (S.Gi i) (S.Gi_uc i) (S.Gi i) (fun _ h => h) (S.Gi_nonempty i)

noncomputable def Mi {n : Nat} (S : H5Setup n) (i : Fin 3) : SetV n :=
  Classical.choose (S.exists_Mi i)

theorem Mi_mem_Gi {n : Nat} (S : H5Setup n) (i : Fin 3) : S.Mi i ∈ S.Gi i :=
  (Classical.choose_spec (S.exists_Mi i)).1

theorem Mi_ub {n : Nat} (S : H5Setup n) (i : Fin 3) {A : SetV n} (hA : A ∈ S.Gi i) : sub A (S.Mi i) :=
  (Classical.choose_spec (S.exists_Mi i)).2.1 A hA

theorem Mi_mem_Fi {n : Nat} (S : H5Setup n) (i : Fin 3) : S.Mi i ∈ S.Fi i := by
  have hG := S.Mi_mem_Gi i
  rw [S.Gi_mem_iff] at hG
  rcases hG with h0 | hi
  · exfalso
    have hBi := S.Mi_ub i (S.Fi_sub_Gi i (S.B_mem_Fi i)) (S.x i) (by rw [S.hB_priv i i]; simp)
    rw [S.mem_F0_iff] at h0
    rw [h0.2 i] at hBi; contradiction
  · exact hi

theorem Mi_mem_F {n : Nat} (S : H5Setup n) (i : Fin 3) : S.Mi i ∈ S.M.F :=
  ((S.mem_Fi_iff i _).mp (S.Mi_mem_Fi i)).1

theorem Mi_x {n : Nat} (S : H5Setup n) (i j : Fin 3) : S.Mi i (S.x j) = decide (j = i) :=
  ((S.mem_Fi_iff i _).mp (S.Mi_mem_Fi i)).2 j

/-- Active non-X coordinates `RList` and `E_i`, `YList`. -/
def isR {n : Nat} (S : H5Setup n) (u : Fin n) : Bool :=
  S.M.Uset u && !(u == S.x 0) && !(u == S.x 1) && !(u == S.x 2)

def RList {n : Nat} (S : H5Setup n) : List (Fin n) :=
  (finList n).filter S.isR

theorem mem_RList_iff {n : Nat} (S : H5Setup n) (u : Fin n) :
    u ∈ S.RList ↔ isActive S.M.F u ∧ ∀ i : Fin 3, u ≠ S.x i := by
  unfold RList isR
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hp⟩
    simp at hp
    exact ⟨(S.M.Uset_eq_true_iff u).mp hp.1.1.1, fin3_cases hp.1.1.2 hp.1.2 hp.2⟩
  · intro ⟨hact, hne⟩
    refine ⟨mem_finList u, ?_⟩
    simp [(S.M.Uset_eq_true_iff u).mpr hact, hne 0, hne 1, hne 2]

/-- Claim 1.1: `E_1, E_2, E_3` are pairwise disjoint: no `q ∈ R` is omitted by two distinct `M_i, M_j`! -/
theorem Ei_disjoint {n : Nat} (S : H5Setup n) {i j : Fin 3} (hij : i ≠ j) {q : Fin n}
    (hq : q ∈ S.RList) (hqi : S.Mi i q = false) (hqj : S.Mi j q = false) : False := by
  rcases (S.mem_RList_iff q).mp hq with ⟨hq_act, hq_neX⟩
  rcases third_idx hij with ⟨k, hki, hkj, hcov⟩
  have h1i : oth1 i ≠ oth2 i := (oth_distinct i).2.2.1
  have h1j : oth1 j ≠ oth2 j := (oth_distinct j).2.2.1
  have h3t_i := S.M.three_trace_normal_form (S.hx_crit (oth1 i)) (S.hx_crit (oth2 i))
    (fun h => h1i (S.hx_inj _ _ h)) (S.Mi_mem_Gi i) (fun A hA => S.Mi_ub i hA)
    hq_act (hq_neX (oth1 i)) (hq_neX (oth2 i)) hqi
  have h3t_j := S.M.three_trace_normal_form (S.hx_crit (oth1 j)) (S.hx_crit (oth2 j))
    (fun h => h1j (S.hx_inj _ _ h)) (S.Mi_mem_Gi j) (fun A hA => S.Mi_ub j hA)
    hq_act (hq_neX (oth1 j)) (hq_neX (oth2 j)) hqj
  -- Consider A = Mi i ∈ F: it avoids q and avoids x_k (since k ≠ i)!
  -- In P_j (missing block of M_j), BOTH q and x_k are active and omitted by M_j (since k ≠ j)!
  -- And x_i is active, omitted by M_j (since i ≠ j), AND contained in Mi i!
  -- Wait: h3t_j says if S omits p (= x_k) and contains r (= x_i), then S contains q! Contradicting Mi i q = false!
  have hMik : S.Mi i (S.x k) = false := by rw [S.Mi_x i k]; simp [hki]
  have hMii : S.Mi i (S.x i) = true := by rw [S.Mi_x i i]; simp
  have hMjk : S.Mi j (S.x k) = false := by rw [S.Mi_x j k]; simp [hkj]
  have hMji : S.Mi j (S.x i) = false := by rw [S.Mi_x j i]; simp [hij]
  have hMiq := h3t_j.2 (S.Mi i) (S.Mi_mem_F i) (S.x k) (S.x i)
    (S.M.crit_active (S.hx_crit k)) hMjk (S.M.crit_active (S.hx_crit i)) hMji
    hMik hMii q hq_act hqj (hq_neX k)
  rw [hqi] at hMiq; contradiction

/-- Eq. (1): Every `A ∈ Fi i` agrees with `Mi i` on `R \ Y` (specifically: omits `E_i`, contains `E_j` for `j ≠ i`)! -/
theorem Fi_outside_Y {n : Nat} (S : H5Setup n) {i : Fin 3} {A : SetV n} (hA : A ∈ S.Fi i)
    {q : Fin n} (hq : q ∈ S.RList) :
    (S.Mi i q = false → A q = false) ∧
    (∀ j : Fin 3, j ≠ i → S.Mi j q = false → A q = true) := by
  rcases (S.mem_RList_iff q).mp hq with ⟨hq_act, hq_neX⟩
  have hAF : A ∈ S.M.F := ((S.mem_Fi_iff i A).mp hA).1
  have hAx : ∀ m : Fin 3, A (S.x m) = decide (m = i) := ((S.mem_Fi_iff i A).mp hA).2
  constructor
  · intro hqi
    cases hAq : A q
    · rfl
    · have := S.Mi_ub i (S.Fi_sub_Gi i hA) q hAq; rw [hqi] at this; contradiction
  · intro j hji hqj
    rcases third_idx (Ne.symm hji) with ⟨k, hki, hkj, _⟩
    have h1j : oth1 j ≠ oth2 j := (oth_distinct j).2.2.1
    have h3t_j := S.M.three_trace_normal_form (S.hx_crit (oth1 j)) (S.hx_crit (oth2 j))
      (fun h => h1j (S.hx_inj _ _ h)) (S.Mi_mem_Gi j) (fun X hX => S.Mi_ub j hX)
      hq_act (hq_neX (oth1 j)) (hq_neX (oth2 j)) hqj
    have hMjk : S.Mi j (S.x k) = false := by rw [S.Mi_x j k]; simp [hkj]
    have hMji : S.Mi j (S.x i) = false := by rw [S.Mi_x j i]; simp [Ne.symm hji]
    have hAk : A (S.x k) = false := by rw [hAx k]; simp [hki]
    have hAi : A (S.x i) = true := by rw [hAx i]; simp
    exact h3t_j.2 A hAF (S.x k) (S.x i)
      (S.M.crit_active (S.hx_crit k)) hMjk (S.M.crit_active (S.hx_crit i)) hMji
      hAk hAi q hq_act hqj (hq_neX k)

/-- Common variable set `YList = {u ∈ RList : Mi 0 u ∧ Mi 1 u ∧ Mi 2 u}`. -/
noncomputable def isY {n : Nat} (S : H5Setup n) (u : Fin n) : Bool :=
  S.isR u && S.Mi 0 u && S.Mi 1 u && S.Mi 2 u

noncomputable def YList {n : Nat} (S : H5Setup n) : List (Fin n) :=
  (finList n).filter S.isY

noncomputable def rY {n : Nat} (S : H5Setup n) : Nat := S.YList.length

theorem mem_YList_iff {n : Nat} (S : H5Setup n) (u : Fin n) :
    u ∈ S.YList ↔ u ∈ S.RList ∧ ∀ i : Fin 3, S.Mi i u = true := by
  unfold YList isY RList
  rw [List.mem_filter, List.mem_filter]
  constructor
  · intro ⟨hu, hp⟩
    simp at hp
    exact ⟨⟨hu, hp.1.1.1⟩, fin3_cases hp.1.1.2 hp.1.2 hp.2⟩
  · intro ⟨⟨hu, hR⟩, hM⟩
    exact ⟨hu, by simp [hR, hM 0, hM 1, hM 2]⟩

theorem YList_nodup {n : Nat} (S : H5Setup n) : S.YList.Nodup :=
  (nodup_finList n).filter _

theorem YList_len_le_RList {n : Nat} (S : H5Setup n) : S.rY ≤ S.RList.length := by
  unfold rY YList RList isY
  apply length_filter_mono (finList n)
  intro u _ hp; simp at hp; exact hp.1.1.1

/-- `F0` members are supported ONLY inside `Y`! -/
theorem F0_sub_Y {n : Nat} (S : H5Setup n) {A : SetV n} (hA : A ∈ S.F0) {u : Fin n} (hu : A u = true) :
    u ∈ S.YList := by
  rw [S.mem_F0_iff] at hA
  rw [S.mem_YList_iff, S.mem_RList_iff]
  refine ⟨⟨⟨A, hA.1, hu⟩, fun i he => by subst he; rw [hA.2 i] at hu; contradiction⟩, fun i => ?_⟩
  exact S.Mi_ub i (S.F0_sub_Gi i ((S.mem_F0_iff A).mpr hA)) u hu

/-- Two members of `Fi i` are equal iff they agree on `YList`! (Consequence of Eq. (1)) -/
theorem Fi_eq_of_agree_on_Y {n : Nat} (S : H5Setup n) {i : Fin 3} {A B : SetV n}
    (hA : A ∈ S.Fi i) (hB : B ∈ S.Fi i) (hY : ∀ u ∈ S.YList, A u = B u) : A = B := by
  have hAF := ((S.mem_Fi_iff i A).mp hA).1
  have hBF := ((S.mem_Fi_iff i B).mp hB).1
  have hAx := ((S.mem_Fi_iff i A).mp hA).2
  have hBx := ((S.mem_Fi_iff i B).mp hB).2
  funext u
  by_cases hact : isActive S.M.F u
  · by_cases hX : ∃ j : Fin 3, u = S.x j
    · rcases hX with ⟨j, rfl⟩; rw [hAx j, hBx j]
    · have huR : u ∈ S.RList := (S.mem_RList_iff u).mpr ⟨hact, fun j he => hX ⟨j, he⟩⟩
      by_cases huY : u ∈ S.YList
      · exact hY u huY
      · -- u ∈ R \ Y, so Mi j u = false for some j!
        have hex : ∃ j : Fin 3, S.Mi j u = false := by
          apply Classical.byContradiction; intro hno
          apply huY; rw [S.mem_YList_iff]; refine ⟨huR, fun j => ?_⟩
          cases h : S.Mi j u
          · exfalso; exact hno ⟨j, h⟩
          · rfl
        rcases hex with ⟨j, hju⟩
        by_cases hji : j = i
        · subst hji
          rw [(S.Fi_outside_Y hA huR).1 hju, (S.Fi_outside_Y hB huR).1 hju]
        · rw [(S.Fi_outside_Y hA huR).2 j hji hju, (S.Fi_outside_Y hB huR).2 j hji hju]
  · cases hAu : A u <;> cases hBu : B u
    · rfl
    · exfalso; exact hact ⟨B, hBF, hBu⟩
    · exfalso; exact hact ⟨A, hAF, hAu⟩
    · rfl

/-- Claim 1.2: `rY ≥ 1` (using Astra's clean 2-line proof `|G_i| = N_{11} ≥ 2`!). -/
theorem rY_pos {n : Nat} (S : H5Setup n) : 1 ≤ S.rY := by
  have by_contra_r0 : S.rY = 0 → False := by
    intro hr0
    have hYnil : S.YList = [] := List.eq_nil_of_length_eq_zero hr0
    -- F0 is empty (every A ∈ F0 is nonempty and supported in YList)
    have hF0_nil : S.F0 = [] := by
      cases h : S.F0 with
      | nil => rfl
      | cons A _ =>
        have hA : A ∈ S.F0 := by rw [h]; simp
        rcases S.M.no_empty A ((S.mem_F0_iff A).mp hA).1 with ⟨u, hu⟩
        have huY := S.F0_sub_Y hA hu
        rw [hYnil] at huY; simp at huY
    -- Fi 0 has at most 1 element (all agree vacuously on YList = [])
    have hFi0_le1 : (S.Fi 0).length ≤ 1 := by
      apply nodup_le_one_of_eq _ (S.M.nodup.filter _)
      intro A hA B hB
      exact S.Fi_eq_of_agree_on_Y hA hB (fun u hu => by rw [hYnil] at hu; simp at hu)
    -- Therefore |Gi 0| ≤ 1!
    have hGi0_le1 : (S.Gi 0).length ≤ 1 := by
      have hsub : ∀ A ∈ S.Gi 0, A ∈ S.Fi 0 := by
        intro A hA; rw [S.Gi_mem_iff] at hA
        rcases hA with h0 | hi
        · rw [hF0_nil] at h0; simp at h0
        · exact hi
      have hle := nodup_length_le_of_inj (S.Gi 0) (S.Fi 0) (S.M.Gxy_nodup _ _) id hsub (fun _ _ _ _ h => h)
      omega
    -- On the other hand, |Gi 0| = N_{11}(x1, x2) ≥ 2 (witnessed by Uset and avoidSet (x 0))!
    have hN11 := S.M.Gxy_eq_N11 (S.hx_crit 1) (S.hx_crit 2)
    have hU_in : S.M.Uset ∈ S.M.F.filter (fun A => A (S.x 1) && A (S.x 2)) := by
      rw [List.mem_filter]
      exact ⟨S.M.Uset_mem, by simp [(S.M.Uset_eq_true_iff _).mpr (S.M.crit_active (S.hx_crit 1)),
        (S.M.Uset_eq_true_iff _).mpr (S.M.crit_active (S.hx_crit 2))]⟩
    have hC0_in : S.M.avoidSet (S.x 0) ∈ S.M.F.filter (fun A => A (S.x 1) && A (S.x 2)) := by
      rw [List.mem_filter]
      exact ⟨S.M.avoidSet_mem (S.x 0), by simp [
        S.M.crit_mem_avoidSet (S.hx_crit 1) (S.M.crit_active (S.hx_crit 0)) (fun h => by have := S.hx_inj 0 1 h; contradiction),
        S.M.crit_mem_avoidSet (S.hx_crit 2) (S.M.crit_active (S.hx_crit 0)) (fun h => by have := S.hx_inj 0 2 h; contradiction)]⟩
    have hne : S.M.avoidSet (S.x 0) ≠ S.M.Uset := S.M.avoidSet_ne_Uset (S.M.crit_active (S.hx_crit 0))
    have hge2 : 2 ≤ (S.M.F.filter (fun A => A (S.x 1) && A (S.x 2))).length := by
      have h1 := length_erase_of_mem hU_in
      have h2 := length_erase_of_mem (mem_erase_of_ne hne hC0_in)
      omega
    change (S.M.Gxy (S.x 1) (S.x 2)).length ≤ 1 at hGi0_le1
    omega
  apply Classical.byContradiction
  intro h; exact by_contra_r0 (by omega)

end H5Setup
end MinH5
end FranklH5
