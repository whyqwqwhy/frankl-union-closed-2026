/-
  Operation Frankl — Lean 4 (v4.16.0, Core Init ONLY — ZERO Mathlib, ZERO sorry, ZERO custom axioms)
  Formal Mechanical Verification of THEOREM_H5_BRANCH_C:
    Complete Elimination of Branch C (Theorem 7.8 / Open Problem 8.1) of
    Chenxiao Tian, arXiv:2608.25147 (Aug 2026) — Height-5 Frankl Conjecture.

  Author: Operation Frankl Swarm (Hanyu Wang, The Hong Kong Polytechnic University)
-/

set_option linter.unusedVariables false

namespace FranklBranchC

/-! ### Pure Core `Init` Helpers for `Fin n` and `List` -/

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem mem_finList {n : Nat} (u : Fin n) : u ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ k ih =>
    cases u using Fin.cases with
    | zero => exact List.mem_cons_self _ _
    | succ j => exact List.mem_cons_of_mem _ (List.mem_map_of_mem Fin.succ (ih j))

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj f hf hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hxa : x = a := hf x a hfx
    subst hxa
    exact hnd.1 hx

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [finList, List.nodup_cons]
    refine ⟨?_, nodup_map_inj Fin.succ (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) ih⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
    exact Fin.succ_ne_zero x hx

theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem filter_const_true {α : Type} (L : List α) : L.filter (fun _ => true) = L := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp [List.filter, ih]

/-! ### Finite Sets on `V = Fin n` -/

abbrev SetV (n : Nat) := Fin n → Bool

def sub {n : Nat} (S T : SetV n) : Prop :=
  ∀ u : Fin n, S u = true → T u = true

def ssub {n : Nat} (S T : SetV n) : Prop :=
  sub S T ∧ S ≠ T

def cup {n : Nat} (S T : SetV n) : SetV n :=
  fun u => S u || T u

def fullV (n : Nat) : SetV n :=
  fun _ => true

def beqSet {n : Nat} (S T : SetV n) : Bool :=
  (finList n).all (fun u => S u == T u)

theorem beqSet_eq_true_iff {n : Nat} (S T : SetV n) : beqSet S T = true ↔ S = T := by
  unfold beqSet
  rw [List.all_eq_true]
  constructor
  · intro h
    funext u
    exact eq_of_beq (h u (mem_finList u))
  · intro h u _
    rw [h]
    exact beq_self_eq_true (T u)

instance instDecidableEqSetV (n : Nat) : DecidableEq (SetV n) := fun S T =>
  if h : beqSet S T = true then
    isTrue ((beqSet_eq_true_iff S T).mp h)
  else
    isFalse (fun heq => h ((beqSet_eq_true_iff S T).mpr heq))

theorem sub_refl {n : Nat} (S : SetV n) : sub S S := fun _ h => h

theorem sub_trans {n : Nat} {A B C : SetV n} (h1 : sub A B) (h2 : sub B C) : sub A C :=
  fun u hu => h2 u (h1 u hu)

theorem sub_antisymm {n : Nat} {A B : SetV n} (h1 : sub A B) (h2 : sub B A) : A = B := by
  funext u
  cases hA : A u <;> cases hB : B u
  · rfl
  · have := h2 u hB; rw [hA] at this; contradiction
  · have := h1 u hA; rw [hB] at this; contradiction
  · rfl

theorem sub_cup_left {n : Nat} (A B : SetV n) : sub A (cup A B) := by
  intro u hu; simp [cup, hu]

theorem sub_cup_right {n : Nat} (A B : SetV n) : sub B (cup A B) := by
  intro u hu; simp [cup, hu]

theorem cup_sub {n : Nat} {A B C : SetV n} (hA : sub A C) (hB : sub B C) : sub (cup A B) C := by
  intro u hu
  simp [cup] at hu
  cases hu with
  | inl h => exact hA u h
  | inr h => exact hB u h

theorem sub_fullV {n : Nat} (S : SetV n) : sub S (fullV n) := fun _ _ => rfl

theorem ssub_of_sub_witness {n : Nat} {A B : SetV n} (hsub : sub A B) (u : Fin n)
    (hAu : A u = false) (hBu : B u = true) : ssub A B := by
  refine ⟨hsub, ?_⟩
  intro hEq
  rw [hEq] at hAu
  rw [hBu] at hAu
  contradiction

/-! ### Exact Partial Order on `F = A ⊔ (B + {w})` (where `w ∉ V`) -/

def ltF {n : Nat} : Sum (SetV n) (SetV n) → Sum (SetV n) (SetV n) → Prop
  | .inl S, .inl T => ssub S T
  | .inl S, .inr D => sub S D
  | .inr _, .inl _ => False
  | .inr D, .inr E => ssub D E

def memF {n : Nat} (A B : List (SetV n)) : Sum (SetV n) (SetV n) → Prop
  | .inl S => S ∈ A
  | .inr D => D ∈ B

def NoSixChain {n : Nat} (A B : List (SetV n)) : Prop :=
  ∀ c1 c2 c3 c4 c5 c6 : Sum (SetV n) (SetV n),
    memF A B c1 → memF A B c2 → memF A B c3 → memF A B c4 → memF A B c5 → memF A B c6 →
    ltF c1 c2 → ltF c2 c3 → ltF c3 c4 → ltF c4 c5 → ltF c5 c6 → False

def freq {n : Nat} (L : List (SetV n)) (u : Fin n) : Nat :=
  (L.filter (fun S => S u)).length

def omitCnt {n : Nat} (L : List (SetV n)) (u : Fin n) : Nat :=
  (L.filter (fun S => !S u)).length

theorem freq_add_omitCnt {n : Nat} (L : List (SetV n)) (u : Fin n) :
    freq L u + omitCnt L u = L.length := by
  unfold freq omitCnt
  induction L with
  | nil => rfl
  | cons S tl ih =>
    cases hSu : S u <;> simp [List.filter, hSu] <;> omega

/-! ### Pure List Combinatorics Helpers -/

theorem length_filter_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ a ∈ L, p a = true → q a = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
    · have hq : q a = true := h a (List.mem_cons_self a tl) hp
      simp [List.filter, hp, hq]
      omega

theorem length_filter_and_split {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun a => p a && q a)).length + (L.filter (fun a => p a && !q a)).length =
      (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] <;> omega

theorem length_erase_of_mem {α : Type} [DecidableEq α] {a : α} {L : List α} (h : a ∈ L) :
    (L.erase a).length + 1 = L.length := by
  induction L with
  | nil => contradiction
  | cons b tl ih =>
    by_cases hab : b = a
    · subst hab
      simp [List.erase_cons_head]
    · have hba : (b == a) = false := beq_false_of_ne hab
      simp [List.erase, hba]
      have htl : a ∈ tl := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hab
        · exact h'
      have := ih htl
      omega

theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x a : α} {L : List α}
    (hne : x ≠ a) (hmem : x ∈ L) : x ∈ L.erase a := by
  induction L with
  | nil => contradiction
  | cons b tl ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head]
      rcases List.mem_cons.mp hmem with rfl | h'
      · exact absurd rfl hne
      · exact h'
    · have hba' : (b == a) = false := beq_false_of_ne hba
      simp [List.erase, hba']
      rcases List.mem_cons.mp hmem with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (ih h')

theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    (L1 : List α) (L2 : List β) (hnd : L1.Nodup) (f : α → β)
    (hmem : ∀ a ∈ L1, f a ∈ L2)
    (hinj : ∀ a ∈ L1, ∀ b ∈ L1, f a = f b → a = b) :
    L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not_tl, htl_nd⟩
    have hfa_mem : f a ∈ L2 := hmem a (List.mem_cons_self a tl)
    have htl_mem : ∀ x ∈ tl, f x ∈ L2.erase (f a) := by
      intro x hx
      apply mem_erase_of_ne
      · intro hfx
        have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self a tl) hfx
        subst hxa
        exact ha_not_tl hx
      · exact hmem x (List.mem_cons_of_mem a hx)
    have htl_inj : ∀ x ∈ tl, ∀ y ∈ tl, f x = f y → x = y :=
      fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    have hle := ih (L2.erase (f a)) htl_nd htl_mem htl_inj
    have her := length_erase_of_mem hfa_mem
    simp
    omega

theorem nodup_le_one_of_eq {α : Type} (L : List α) (hnd : L.Nodup)
    (heq : ∀ a ∈ L, ∀ b ∈ L, a = b) : L.length ≤ 1 := by
  cases L with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      exfalso
      rw [List.nodup_cons] at hnd
      have hab : a = b := heq a (by simp) b (by simp)
      subst hab
      exact hnd.1 (by simp)

theorem nodup_filter_ge_one_of_mem {α : Type} (L : List α) (p : α → Bool) (a : α)
    (hmem : a ∈ L) (hp : p a = true) : 1 ≤ (L.filter p).length := by
  have : a ∈ L.filter p := List.mem_filter.mpr ⟨hmem, hp⟩
  cases h : L.filter p with
  | nil => rw [h] at this; simp at this
  | cons _ _ => simp

theorem list_union_mem {n : Nat} (L : List (SetV n)) (huc : ∀ S ∈ L, ∀ T ∈ L, cup S T ∈ L) :
    ∀ (subL : List (SetV n)), (∀ S ∈ subL, S ∈ L) → subL ≠ [] →
      ∃ M ∈ L, (∀ S ∈ subL, sub S M) ∧ (∀ u : Fin n, M u = true → ∃ S ∈ subL, S u = true) := by
  intro subL
  induction subL with
  | nil => intro _ hne; exact absurd rfl hne
  | cons S tl ih =>
    intro hsub _
    cases tl with
    | nil =>
      refine ⟨S, hsub S (by simp), ?_, ?_⟩
      · intro T hT; simp at hT; rw [hT]; exact sub_refl S
      · intro u hu; exact ⟨S, by simp, hu⟩
    | cons T tl2 =>
      have htl_sub : ∀ X ∈ T :: tl2, X ∈ L := fun X hX => hsub X (List.mem_cons_of_mem S hX)
      rcases ih htl_sub (by simp) with ⟨M0, hM0_mem, hM0_ub, hM0_wit⟩
      refine ⟨cup S M0, huc S (hsub S (by simp)) M0 hM0_mem, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with hXS | hX'
        · rw [hXS]; exact sub_cup_left S M0
        · exact sub_trans (hM0_ub X hX') (sub_cup_right S M0)
      · intro u hu
        simp [cup] at hu
        cases hu with
        | inl hSu => exact ⟨S, by simp, hSu⟩
        | inr hM0u =>
          rcases hM0_wit u hM0u with ⟨X, hX, hXu⟩
          exact ⟨X, List.mem_cons_of_mem S hX, hXu⟩

/-! ### Branch C Hypotheses (Faithful to Tian arXiv:2608.25147 Theorem 7.8 & §2, §4) -/

structure BranchCHyp (n t : Nat) where
  A : List (SetV n)
  B : List (SetV n)
  A_nodup : A.Nodup
  B_nodup : B.Nodup
  card_eq : A.length + B.length = 2 * t
  B_lt_A : B.length < A.length
  A_uc : ∀ S ∈ A, ∀ T ∈ A, cup S T ∈ A
  B_uc : ∀ S ∈ B, ∀ T ∈ B, cup S T ∈ B
  AB_uc : ∀ S ∈ A, ∀ D ∈ B, cup S D ∈ B
  x : Fin 4 → Fin n
  x_inj : ∀ i j : Fin 4, x i = x j → i = j
  Bcov : Fin 4 → SetV n
  Bcov_mem : ∀ i : Fin 4, Bcov i ∈ A
  Bcov_priv : ∀ i j : Fin 4, Bcov i (x j) = decide (i = j)
  Bcov_cover : ∀ u : Fin n, ∃ i : Fin 4, Bcov i u = true
  full_mem_B : fullV n ∈ B
  crit_x : ∀ i : Fin 4, freq A (x i) + freq B (x i) = t
  max_freq : ∀ u : Fin n, freq A u + freq B u ≤ t
  crit_coatom : ∀ i : Fin 4, (fun u => !(u == x i)) ∈ B
  sep : ∀ u v : Fin n, u ≠ v →
    (∃ S ∈ A, S u ≠ S v) ∨ (∃ D ∈ B, D u ≠ D v)
  no6 : NoSixChain A B

namespace BranchCHyp

def suppCount {n t : Nat} (H : BranchCHyp n t) (S : SetV n) : Nat :=
  (if S (H.x 0) then 1 else 0) +
  (if S (H.x 1) then 1 else 0) +
  (if S (H.x 2) then 1 else 0) +
  (if S (H.x 3) then 1 else 0)

def isRV {n t : Nat} (H : BranchCHyp n t) (u : Fin n) : Bool :=
  !(u == H.x 0) && !(u == H.x 1) && !(u == H.x 2) && !(u == H.x 3)

def RVList {n t : Nat} (H : BranchCHyp n t) : List (Fin n) :=
  (finList n).filter H.isRV

def R {n t : Nat} (H : BranchCHyp n t) : Nat := H.RVList.length

def sigmaCount {n t : Nat} (H : BranchCHyp n t) (u : Fin n) : Nat :=
  (if H.Bcov 0 u then 1 else 0) +
  (if H.Bcov 1 u then 1 else 0) +
  (if H.Bcov 2 u then 1 else 0) +
  (if H.Bcov 3 u then 1 else 0)

theorem fullV_eq_Bcov_union {n t : Nat} (H : BranchCHyp n t) :
    cup (cup (cup (H.Bcov 0) (H.Bcov 1)) (H.Bcov 2)) (H.Bcov 3) = fullV n := by
  funext u
  rcases H.Bcov_cover u with ⟨i, hi⟩
  refine fin4_cases (P := fun j => H.Bcov j u = true →
      cup (cup (cup (H.Bcov 0) (H.Bcov 1)) (H.Bcov 2)) (H.Bcov 3) u = fullV n u) ?_ ?_ ?_ ?_ i hi
  · intro h; simp [cup, fullV, h]
  · intro h; simp [cup, fullV, h]
  · intro h; simp [cup, fullV, h]
  · intro h; simp [cup, fullV, h]

theorem fullV_mem_A {n t : Nat} (H : BranchCHyp n t) : fullV n ∈ H.A := by
  rw [← H.fullV_eq_Bcov_union]
  exact H.A_uc _ (H.A_uc _ (H.A_uc _ (H.Bcov_mem 0) _ (H.Bcov_mem 1)) _ (H.Bcov_mem 2)) _ (H.Bcov_mem 3)

theorem Bcov_priv_self {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) : H.Bcov i (H.x i) = true := by
  rw [H.Bcov_priv i i]; simp

theorem Bcov_priv_ne {n t : Nat} (H : BranchCHyp n t) {i j : Fin 4} (hne : i ≠ j) :
    H.Bcov i (H.x j) = false := by
  rw [H.Bcov_priv i j]; simp [hne]

theorem isRV_iff {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    H.isRV u = true ↔ ∀ i : Fin 4, u ≠ H.x i := by
  unfold isRV
  constructor
  · intro h i
    simp at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact fin4_cases (P := fun j => u ≠ H.x j) h0 h1 h2 h3 i
  · intro h
    simp
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

theorem RVList_nodup {n t : Nat} (H : BranchCHyp n t) : H.RVList.Nodup :=
  (nodup_finList n).filter H.isRV

theorem mem_RVList_iff {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    u ∈ H.RVList ↔ ∀ i : Fin 4, u ≠ H.x i := by
  unfold RVList
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩; exact (H.isRV_iff u).mp h
  · intro h; exact ⟨mem_finList u, (H.isRV_iff u).mpr h⟩

theorem cup_Bcov_mem_A {n t : Nat} (H : BranchCHyp n t) (S : SetV n) (hS : S ∈ H.A) (i : Fin 4) :
    cup S (H.Bcov i) ∈ H.A :=
  H.A_uc S hS (H.Bcov i) (H.Bcov_mem i)

theorem cup_Bcov_mem_B {n t : Nat} (H : BranchCHyp n t) (D : SetV n) (hD : D ∈ H.B) (i : Fin 4) :
    cup D (H.Bcov i) ∈ H.B := by
  have hcomm : cup (H.Bcov i) D = cup D (H.Bcov i) := by
    funext u; simp [cup, Bool.or_comm]
  rw [← hcomm]
  exact H.AB_uc (H.Bcov i) (H.Bcov_mem i) D hD

theorem add_three_Bcov_chain_B {n t : Nat} (H : BranchCHyp n t) {D : SetV n} (hD : D ∈ H.B)
    {j k l : Fin 4}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : D (H.x j) = false) (hk : D (H.x k) = false) (hl : D (H.x l) = false) :
    let E1 := cup D (H.Bcov j)
    let E2 := cup E1 (H.Bcov k)
    E1 ∈ H.B ∧ E2 ∈ H.B ∧
    ssub D E1 ∧ ssub E1 E2 ∧ ssub E2 (fullV n) := by
  dsimp only
  refine ⟨H.cup_Bcov_mem_B D hD j, H.cup_Bcov_mem_B _ (H.cup_Bcov_mem_B D hD j) k, ?_, ?_, ?_⟩
  · exact ssub_of_sub_witness (sub_cup_left D _) (H.x j) hj (by simp [cup, H.Bcov_priv_self j])
  · exact ssub_of_sub_witness (sub_cup_left _ _) (H.x k)
      (by simp [cup, hk, H.Bcov_priv_ne hjk]) (by simp [cup, H.Bcov_priv_self k])
  · exact ssub_of_sub_witness (sub_fullV _) (H.x l)
      (by simp [cup, hl, H.Bcov_priv_ne hjl, H.Bcov_priv_ne hkl]) rfl

/-! ### Step 0: Tian Theorem 7.8 Fiber Properties of `A` Derived Directly from `NoSixChain` -/

theorem A_supp_pos {n t : Nat} (H : BranchCHyp n t) {S : SetV n} (hS : S ∈ H.A) :
    1 ≤ H.suppCount S := by
  apply Classical.byContradiction
  intro h0
  have hz : H.suppCount S = 0 := by omega
  unfold suppCount at hz
  have h0' : S (H.x 0) = false := by cases h : S (H.x 0) <;> simp [h] at hz ⊢ <;> omega
  have h1' : S (H.x 1) = false := by cases h : S (H.x 1) <;> simp [h] at hz ⊢ <;> omega
  have h2' : S (H.x 2) = false := by cases h : S (H.x 2) <;> simp [h] at hz ⊢ <;> omega
  have h3' : S (H.x 3) = false := by cases h : S (H.x 3) <;> simp [h] at hz ⊢ <;> omega
  let S1 := cup S (H.Bcov 0)
  let S2 := cup S1 (H.Bcov 1)
  let S3 := cup S2 (H.Bcov 2)
  have hS1 : S1 ∈ H.A := H.cup_Bcov_mem_A S hS 0
  have hS2 : S2 ∈ H.A := H.cup_Bcov_mem_A S1 hS1 1
  have hS3 : S3 ∈ H.A := H.cup_Bcov_mem_A S2 hS2 2
  have hlt1 : ssub S S1 := ssub_of_sub_witness (sub_cup_left _ _) (H.x 0) h0' (by simp [S1, cup, H.Bcov_priv_self])
  have hlt2 : ssub S1 S2 := ssub_of_sub_witness (sub_cup_left _ _) (H.x 1)
    (by simp [S1, cup, h1', H.Bcov_priv_ne (by decide : (0 : Fin 4) ≠ 1)]) (by simp [S2, cup, H.Bcov_priv_self])
  have hlt3 : ssub S2 S3 := ssub_of_sub_witness (sub_cup_left _ _) (H.x 2)
    (by simp [S2, S1, cup, h2', H.Bcov_priv_ne (by decide : (0 : Fin 4) ≠ 2), H.Bcov_priv_ne (by decide : (1 : Fin 4) ≠ 2)])
    (by simp [S3, cup, H.Bcov_priv_self])
  have hlt4 : ssub S3 (fullV n) := ssub_of_sub_witness (sub_fullV _) (H.x 3)
    (by simp [S3, S2, S1, cup, h3',
      H.Bcov_priv_ne (by decide : (0 : Fin 4) ≠ 3),
      H.Bcov_priv_ne (by decide : (1 : Fin 4) ≠ 3),
      H.Bcov_priv_ne (by decide : (2 : Fin 4) ≠ 3)]) rfl
  exact H.no6 (.inl S) (.inl S1) (.inl S2) (.inl S3) (.inl (fullV n)) (.inr (fullV n))
    hS hS1 hS2 hS3 H.fullV_mem_A H.full_mem_B
    hlt1 hlt2 hlt3 hlt4 (sub_refl (fullV n))

theorem A_singleton_eq {n t : Nat} (H : BranchCHyp n t) {S : SetV n} (hS : S ∈ H.A) (i : Fin 4)
    (hsupp : ∀ j : Fin 4, S (H.x j) = decide (j = i)) : S = H.Bcov i := by
  apply Classical.byContradiction
  intro hne
  have hpair : ∃ C1 C2 : SetV n, C1 ∈ H.A ∧ C2 ∈ H.A ∧ ssub C1 C2 ∧
      (∀ j : Fin 4, C2 (H.x j) = decide (j = i)) := by
    let U0 := cup S (H.Bcov i)
    have hU0_mem : U0 ∈ H.A := H.cup_Bcov_mem_A S hS i
    have hU0_supp : ∀ j : Fin 4, U0 (H.x j) = decide (j = i) := by
      intro j; simp [U0, cup, hsupp j, H.Bcov_priv i j]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    by_cases hSU : S = U0
    · refine ⟨H.Bcov i, U0, H.Bcov_mem i, hU0_mem, ⟨sub_cup_right S (H.Bcov i), ?_⟩, hU0_supp⟩
      intro hBU; exact hne (hSU.trans hBU.symm)
    · exact ⟨S, U0, hS, hU0_mem, ⟨sub_cup_left S (H.Bcov i), hSU⟩, hU0_supp⟩
  rcases hpair with ⟨C1, C2, hC1, hC2, hlt12, hC2_supp⟩
  have hkill : ∀ (j k l : Fin 4),
      j ≠ i → k ≠ i → l ≠ i → j ≠ k → j ≠ l → k ≠ l → False := by
    intro j k l hji hki hli hjk hjl hkl
    let C3 := cup C2 (H.Bcov j)
    let C4 := cup C3 (H.Bcov k)
    have hC3 : C3 ∈ H.A := H.cup_Bcov_mem_A C2 hC2 j
    have hC4 : C4 ∈ H.A := H.cup_Bcov_mem_A C3 hC3 k
    have h23 : ssub C2 C3 := ssub_of_sub_witness (sub_cup_left _ _) (H.x j)
      (by simp [hC2_supp j, hji]) (by simp [C3, cup, H.Bcov_priv_self])
    have h34 : ssub C3 C4 := ssub_of_sub_witness (sub_cup_left _ _) (H.x k)
      (by simp [C3, cup, hC2_supp k, hki, H.Bcov_priv_ne hjk]) (by simp [C4, cup, H.Bcov_priv_self])
    have h45 : ssub C4 (fullV n) := ssub_of_sub_witness (sub_fullV _) (H.x l)
      (by simp [C4, C3, cup, hC2_supp l, hli, H.Bcov_priv_ne hjl, H.Bcov_priv_ne hkl]) rfl
    exact H.no6 (.inl C1) (.inl C2) (.inl C3) (.inl C4) (.inl (fullV n)) (.inr (fullV n))
      hC1 hC2 hC3 hC4 H.fullV_mem_A H.full_mem_B hlt12 h23 h34 h45 (sub_refl _)
  revert hkill
  refine fin4_cases (P := fun idx =>
      (∀ j k l : Fin 4, j ≠ idx → k ≠ idx → l ≠ idx → j ≠ k → j ≠ l → k ≠ l → False) → False)
      ?_ ?_ ?_ ?_ i
  · intro hk; exact hk 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hk; exact hk 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hk; exact hk 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hk; exact hk 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem exists_other_two {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  have hall : ∀ a b : Fin 4, a ≠ b → ∃ k l : Fin 4, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ k ≠ l :=
    fin4_cases
      (fin4_cases (fun h => absurd rfl h) (fun _ => ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩)
        (fun _ => ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩)
        (fun _ => ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩))
      (fin4_cases (fun _ => ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩) (fun h => absurd rfl h)
        (fun _ => ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩)
        (fun _ => ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩))
      (fin4_cases (fun _ => ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩)
        (fun _ => ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩) (fun h => absurd rfl h)
        (fun _ => ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩))
      (fin4_cases (fun _ => ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩)
        (fun _ => ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩)
        (fun _ => ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩) (fun h => absurd rfl h))
  exact hall i j hij

theorem exists_other_three (i : Fin 4) :
    ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  refine fin4_cases (P := fun a => ∃ j k l : Fin 4, a ≠ j ∧ a ≠ k ∧ a ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    ?_ ?_ ?_ ?_ i
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem A_pair_no_3chain {n t : Nat} (H : BranchCHyp n t) {i j : Fin 4} (hij : i ≠ j)
    {C1 C2 C3 : SetV n} (hC1 : C1 ∈ H.A) (hC2 : C2 ∈ H.A) (hC3 : C3 ∈ H.A)
    (h12 : ssub C1 C2) (h23 : ssub C2 C3)
    (hC3_supp : ∀ m : Fin 4, C3 (H.x m) = decide (m = i ∨ m = j)) : False := by
  rcases exists_other_two hij with ⟨k, l, hki, hkj, hli, hlj, hkl⟩
  let C4 := cup C3 (H.Bcov k)
  have hC4 : C4 ∈ H.A := H.cup_Bcov_mem_A C3 hC3 k
  have h34 : ssub C3 C4 := ssub_of_sub_witness (sub_cup_left _ _) (H.x k)
    (by simp [hC3_supp k, hki, hkj]) (by simp [C4, cup, H.Bcov_priv_self])
  have h45 : ssub C4 (fullV n) := ssub_of_sub_witness (sub_fullV _) (H.x l)
    (by simp [C4, cup, hC3_supp l, hli, hlj, H.Bcov_priv_ne hkl]) rfl
  exact H.no6 (.inl C1) (.inl C2) (.inl C3) (.inl C4) (.inl (fullV n)) (.inr (fullV n))
    hC1 hC2 hC3 hC4 H.fullV_mem_A H.full_mem_B h12 h23 h34 h45 (sub_refl _)

theorem A_pair_le_max {n t : Nat} (H : BranchCHyp n t) {i j : Fin 4} (hij : i ≠ j)
    {S : SetV n} (hS : S ∈ H.A)
    (hsupp : ∀ m : Fin 4, S (H.x m) = decide (m = i ∨ m = j)) :
    sub S (cup (H.Bcov i) (H.Bcov j)) := by
  apply Classical.byContradiction
  intro hnsub
  let Sij := cup (H.Bcov i) (H.Bcov j)
  let U0 := cup S Sij
  have hSij : Sij ∈ H.A := H.A_uc _ (H.Bcov_mem i) _ (H.Bcov_mem j)
  have hU0 : U0 ∈ H.A := H.A_uc S hS Sij hSij
  have h12 : ssub (H.Bcov i) Sij := ssub_of_sub_witness (sub_cup_left _ _) (H.x j)
    (H.Bcov_priv_ne hij) (by simp [Sij, cup, H.Bcov_priv_self])
  have h23 : ssub Sij U0 := by
    refine ⟨sub_cup_right S Sij, ?_⟩
    intro hEq
    apply hnsub
    change sub S Sij
    rw [hEq]
    exact sub_cup_left S Sij
  have hU0_supp : ∀ m : Fin 4, U0 (H.x m) = decide (m = i ∨ m = j) := by
    intro m
    simp [U0, Sij, cup, hsupp m, H.Bcov_priv i m, H.Bcov_priv j m]
    by_cases hmi : m = i
    · subst hmi; simp
    · by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmi, hmj, Ne.symm hmi, Ne.symm hmj]
  exact H.A_pair_no_3chain hij (H.Bcov_mem i) hSij hU0 h12 h23 hU0_supp

theorem A_pair_omit_le_one {n t : Nat} (H : BranchCHyp n t) {i j : Fin 4} (hij : i ≠ j)
    (u : Fin n) (hu : (cup (H.Bcov i) (H.Bcov j)) u = true) :
    (H.A.filter (fun S =>
      (S (H.x 0) == decide ((0 : Fin 4) = i ∨ (0 : Fin 4) = j)) &&
      (S (H.x 1) == decide ((1 : Fin 4) = i ∨ (1 : Fin 4) = j)) &&
      (S (H.x 2) == decide ((2 : Fin 4) = i ∨ (2 : Fin 4) = j)) &&
      (S (H.x 3) == decide ((3 : Fin 4) = i ∨ (3 : Fin 4) = j)) &&
      !S u)).length ≤ 1 := by
  let p : SetV n → Bool := fun S =>
    (S (H.x 0) == decide ((0 : Fin 4) = i ∨ (0 : Fin 4) = j)) &&
    (S (H.x 1) == decide ((1 : Fin 4) = i ∨ (1 : Fin 4) = j)) &&
    (S (H.x 2) == decide ((2 : Fin 4) = i ∨ (2 : Fin 4) = j)) &&
    (S (H.x 3) == decide ((3 : Fin 4) = i ∨ (3 : Fin 4) = j)) &&
    !S u
  apply nodup_le_one_of_eq (H.A.filter p) (H.A_nodup.filter p)
  intro S1 hS1 S2 hS2
  rw [List.mem_filter] at hS1 hS2
  rcases hS1 with ⟨hS1A, hp1⟩
  rcases hS2 with ⟨hS2A, hp2⟩
  have hsupp1 : ∀ m : Fin 4, S1 (H.x m) = decide (m = i ∨ m = j) := by
    simp only [p, Bool.and_eq_true, beq_iff_eq] at hp1
    exact fin4_cases (P := fun m => S1 (H.x m) = decide (m = i ∨ m = j))
      hp1.1.1.1.1 hp1.1.1.1.2 hp1.1.1.2 hp1.1.2
  have hsupp2 : ∀ m : Fin 4, S2 (H.x m) = decide (m = i ∨ m = j) := by
    simp only [p, Bool.and_eq_true, beq_iff_eq] at hp2
    exact fin4_cases (P := fun m => S2 (H.x m) = decide (m = i ∨ m = j))
      hp2.1.1.1.1 hp2.1.1.1.2 hp2.1.1.2 hp2.1.2
  have hu1 : S1 u = false := by simp [p] at hp1; exact hp1.2
  have hu2 : S2 u = false := by simp [p] at hp2; exact hp2.2
  apply Classical.byContradiction
  intro hne
  let Sij := cup (H.Bcov i) (H.Bcov j)
  have hSijA : Sij ∈ H.A := H.A_uc _ (H.Bcov_mem i) _ (H.Bcov_mem j)
  have hSij_supp : ∀ m : Fin 4, Sij (H.x m) = decide (m = i ∨ m = j) := by
    intro m; simp [Sij, cup, H.Bcov_priv i m, H.Bcov_priv j m]
    by_cases hmi : m = i
    · subst hmi; simp
    · by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmi, hmj, Ne.symm hmi, Ne.symm hmj]
  let U12 := cup S1 S2
  have hU12A : U12 ∈ H.A := H.A_uc S1 hS1A S2 hS2A
  have hU12_sub : sub U12 Sij := cup_sub (H.A_pair_le_max hij hS1A hsupp1) (H.A_pair_le_max hij hS2A hsupp2)
  have hU12_lt : ssub U12 Sij := ssub_of_sub_witness hU12_sub u (by simp [U12, cup, hu1, hu2]) hu
  by_cases h1U : S1 = U12
  · have h21 : ssub S2 S1 := ⟨by rw [h1U]; exact sub_cup_right S1 S2, Ne.symm hne⟩
    have h1top : ssub S1 Sij := by rw [h1U]; exact hU12_lt
    exact H.A_pair_no_3chain hij hS2A hS1A hSijA h21 h1top hSij_supp
  · have h1U' : ssub S1 U12 := ⟨sub_cup_left S1 S2, h1U⟩
    exact H.A_pair_no_3chain hij hS1A hU12A hSijA h1U' hU12_lt hSij_supp

/-! ### Step 1–2: Fiber Counts & Exact Criticality Balance Identity -/

def b0 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.B.filter (fun D => H.suppCount D == 0)).length
def b1 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.B.filter (fun D => H.suppCount D == 1)).length
def b3 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.B.filter (fun D => H.suppCount D == 3)).length
def b4 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.B.filter (fun D => H.suppCount D == 4)).length

def a1 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.A.filter (fun S => H.suppCount S == 1)).length
def a3 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.A.filter (fun S => H.suppCount S == 3)).length
def a4 {n t : Nat} (H : BranchCHyp n t) : Nat := (H.A.filter (fun S => H.suppCount S == 4)).length

def mFib {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) : List (SetV n) :=
  H.B.filter (fun D =>
    D (H.x 0) == decide ((0 : Fin 4) = i) &&
    D (H.x 1) == decide ((1 : Fin 4) = i) &&
    D (H.x 2) == decide ((2 : Fin 4) = i) &&
    D (H.x 3) == decide ((3 : Fin 4) = i))

def mi {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) : Nat := (H.mFib i).length

theorem list_supp_balance {n t : Nat} (H : BranchCHyp n t) (L : List (SetV n)) :
    (freq L (H.x 0) + freq L (H.x 1) + freq L (H.x 2) + freq L (H.x 3)) +
      2 * (L.filter (fun S => H.suppCount S == 0)).length +
      (L.filter (fun S => H.suppCount S == 1)).length =
    2 * L.length +
      (L.filter (fun S => H.suppCount S == 3)).length +
      2 * (L.filter (fun S => H.suppCount S == 4)).length := by
  unfold freq
  induction L with
  | nil => simp
  | cons S tl ih =>
    unfold suppCount at *
    cases h0 : S (H.x 0) <;> cases h1 : S (H.x 1) <;>
    cases h2 : S (H.x 2) <;> cases h3 : S (H.x 3) <;>
    simp [List.filter, h0, h1, h2, h3] at * <;> omega

theorem a0_eq_zero {n t : Nat} (H : BranchCHyp n t) :
    (H.A.filter (fun S => H.suppCount S == 0)).length = 0 := by
  cases h : H.A.filter (fun S => H.suppCount S == 0) with
  | nil => rfl
  | cons S tl =>
    exfalso
    have hmem : S ∈ H.A.filter (fun S => H.suppCount S == 0) := by rw [h]; simp
    rw [List.mem_filter] at hmem
    have hpos := H.A_supp_pos hmem.1
    have hz : H.suppCount S = 0 := eq_of_beq hmem.2
    omega

theorem a1_eq_four {n t : Nat} (H : BranchCHyp n t) : H.a1 = 4 := by
  unfold a1
  have hle : (H.A.filter (fun S => H.suppCount S == 1)).length ≤ 4 := by
    have hinj := nodup_length_le_of_inj
      (H.A.filter (fun S => H.suppCount S == 1))
      (finList 4)
      (H.A_nodup.filter _)
      (fun S => if S (H.x 0) then 0 else if S (H.x 1) then 1 else if S (H.x 2) then 2 else 3)
      (fun _ _ => mem_finList _)
    have hinj' : ∀ S ∈ H.A.filter (fun S => H.suppCount S == 1),
        ∀ T ∈ H.A.filter (fun S => H.suppCount S == 1),
        (if S (H.x 0) then (0 : Fin 4) else if S (H.x 1) then 1 else if S (H.x 2) then 2 else 3) =
        (if T (H.x 0) then (0 : Fin 4) else if T (H.x 1) then 1 else if T (H.x 2) then 2 else 3) → S = T := by
      intro S hS T hT heq
      rw [List.mem_filter] at hS hT
      have hSc : H.suppCount S = 1 := eq_of_beq hS.2
      have hTc : H.suppCount T = 1 := eq_of_beq hT.2
      unfold suppCount at hSc hTc
      have hS_ex : ∃ i : Fin 4, ∀ j : Fin 4, S (H.x j) = decide (j = i) := by
        cases h0 : S (H.x 0) <;> cases h1 : S (H.x 1) <;>
        cases h2 : S (H.x 2) <;> cases h3 : S (H.x 3) <;>
        simp [h0, h1, h2, h3] at hSc
        · exact ⟨3, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
        · exact ⟨2, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
        · exact ⟨1, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
        · exact ⟨0, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
      have hT_ex : ∃ i : Fin 4, ∀ j : Fin 4, T (H.x j) = decide (j = i) := by
        cases h0 : T (H.x 0) <;> cases h1 : T (H.x 1) <;>
        cases h2 : T (H.x 2) <;> cases h3 : T (H.x 3) <;>
        simp [h0, h1, h2, h3] at hTc
        · exact ⟨3, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
        · exact ⟨2, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
        · exact ⟨1, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
        · exact ⟨0, fin4_cases (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])⟩
      rcases hS_ex with ⟨i, hi⟩
      rcases hT_ex with ⟨j, hj⟩
      have hi' : (if S (H.x 0) then (0 : Fin 4) else if S (H.x 1) then 1 else if S (H.x 2) then 2 else 3) = i := by
        revert hi
        refine fin4_cases (P := fun idx => (∀ k : Fin 4, S (H.x k) = decide (k = idx)) → _) ?_ ?_ ?_ ?_ i
        · intro h; simp [h 0, h 1, h 2, h 3]
        · intro h; simp [h 0, h 1, h 2, h 3]
        · intro h; simp [h 0, h 1, h 2, h 3]
        · intro h; simp [h 0, h 1, h 2, h 3]
      have hj' : (if T (H.x 0) then (0 : Fin 4) else if T (H.x 1) then 1 else if T (H.x 2) then 2 else 3) = j := by
        revert hj
        refine fin4_cases (P := fun idx => (∀ k : Fin 4, T (H.x k) = decide (k = idx)) → _) ?_ ?_ ?_ ?_ j
        · intro h; simp [h 0, h 1, h 2, h 3]
        · intro h; simp [h 0, h 1, h 2, h 3]
        · intro h; simp [h 0, h 1, h 2, h 3]
        · intro h; simp [h 0, h 1, h 2, h 3]
      rw [hi', hj'] at heq
      subst heq
      rw [H.A_singleton_eq hS.1 i hi, H.A_singleton_eq hT.1 i hj]
    have h4 := hinj hinj'
    simpa [length_finList] using h4
  have hge : 4 ≤ (H.A.filter (fun S => H.suppCount S == 1)).length := by
    have hinj := nodup_length_le_of_inj
      (finList 4)
      (H.A.filter (fun S => H.suppCount S == 1))
      (nodup_finList 4)
      H.Bcov
      (fun i _ => by
        rw [List.mem_filter]
        refine ⟨H.Bcov_mem i, ?_⟩
        refine fin4_cases (P := fun idx => (H.suppCount (H.Bcov idx) == 1) = true) ?_ ?_ ?_ ?_ i
        · simp [suppCount, H.Bcov_priv]
        · simp [suppCount, H.Bcov_priv]
        · simp [suppCount, H.Bcov_priv]
        · simp [suppCount, H.Bcov_priv])
      (fun i _ j _ heq => by
        have h1 := congrFun heq (H.x i)
        rw [H.Bcov_priv_self i, H.Bcov_priv j i] at h1
        exact (of_decide_eq_true h1.symm).symm)
    simpa [length_finList] using hinj
  omega

def tripleOf {n t : Nat} (H : BranchCHyp n t) (miss : Fin 4) : SetV n :=
  match miss with
  | ⟨0, _⟩ => cup (cup (H.Bcov 1) (H.Bcov 2)) (H.Bcov 3)
  | ⟨1, _⟩ => cup (cup (H.Bcov 0) (H.Bcov 2)) (H.Bcov 3)
  | ⟨2, _⟩ => cup (cup (H.Bcov 0) (H.Bcov 1)) (H.Bcov 3)
  | ⟨3, _⟩ => cup (cup (H.Bcov 0) (H.Bcov 1)) (H.Bcov 2)

theorem tripleOf_mem_A {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) : H.tripleOf i ∈ H.A := by
  refine fin4_cases (P := fun idx => H.tripleOf idx ∈ H.A) ?_ ?_ ?_ ?_ i
  · exact H.A_uc _ (H.A_uc _ (H.Bcov_mem 1) _ (H.Bcov_mem 2)) _ (H.Bcov_mem 3)
  · exact H.A_uc _ (H.A_uc _ (H.Bcov_mem 0) _ (H.Bcov_mem 2)) _ (H.Bcov_mem 3)
  · exact H.A_uc _ (H.A_uc _ (H.Bcov_mem 0) _ (H.Bcov_mem 1)) _ (H.Bcov_mem 3)
  · exact H.A_uc _ (H.A_uc _ (H.Bcov_mem 0) _ (H.Bcov_mem 1)) _ (H.Bcov_mem 2)

theorem tripleOf_suppCount {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) :
    H.suppCount (H.tripleOf i) = 3 := by
  refine fin4_cases (P := fun idx => H.suppCount (H.tripleOf idx) = 3) ?_ ?_ ?_ ?_ i <;>
    simp [tripleOf, suppCount, cup, H.Bcov_priv]

theorem tripleOf_inj {n t : Nat} (H : BranchCHyp n t) (i j : Fin 4)
    (heq : H.tripleOf i = H.tripleOf j) : i = j := by
  have hval := congrFun heq (H.x i)
  revert hval
  refine fin4_cases (P := fun a => H.tripleOf a (H.x a) = H.tripleOf j (H.x a) → a = j) ?_ ?_ ?_ ?_ i
  · refine fin4_cases (P := fun b => H.tripleOf 0 (H.x 0) = H.tripleOf b (H.x 0) → (0 : Fin 4) = b) ?_ ?_ ?_ ?_ j <;>
      simp [tripleOf, cup, H.Bcov_priv]
  · refine fin4_cases (P := fun b => H.tripleOf 1 (H.x 1) = H.tripleOf b (H.x 1) → (1 : Fin 4) = b) ?_ ?_ ?_ ?_ j <;>
      simp [tripleOf, cup, H.Bcov_priv]
  · refine fin4_cases (P := fun b => H.tripleOf 2 (H.x 2) = H.tripleOf b (H.x 2) → (2 : Fin 4) = b) ?_ ?_ ?_ ?_ j <;>
      simp [tripleOf, cup, H.Bcov_priv]
  · refine fin4_cases (P := fun b => H.tripleOf 3 (H.x 3) = H.tripleOf b (H.x 3) → (3 : Fin 4) = b) ?_ ?_ ?_ ?_ j <;>
      simp [tripleOf, cup, H.Bcov_priv]

theorem a3_ge_four {n t : Nat} (H : BranchCHyp n t) : 4 ≤ H.a3 := by
  unfold a3
  have h4 := nodup_length_le_of_inj (finList 4) (H.A.filter (fun S => H.suppCount S == 3))
    (nodup_finList 4) H.tripleOf
    (fun i _ => List.mem_filter.mpr ⟨H.tripleOf_mem_A i, by simp [H.tripleOf_suppCount i]⟩)
    (fun i _ j _ h => H.tripleOf_inj i j h)
  simpa [length_finList] using h4

theorem a4_ge_one {n t : Nat} (H : BranchCHyp n t) : 1 ≤ H.a4 := by
  unfold a4
  apply nodup_filter_ge_one_of_mem H.A _ (fullV n) H.fullV_mem_A
  simp [suppCount, fullV]

theorem eq1_balance {n t : Nat} (H : BranchCHyp n t) :
    2 * H.b0 + H.b1 + 4 = H.a3 + H.b3 + 2 * H.a4 + 2 * H.b4 := by
  have hA := H.list_supp_balance H.A
  have hB := H.list_supp_balance H.B
  have hc0 := H.crit_x 0
  have hc1 := H.crit_x 1
  have hc2 := H.crit_x 2
  have hc3 := H.crit_x 3
  have hcard := H.card_eq
  have ha0 := H.a0_eq_zero
  have ha1 := H.a1_eq_four
  unfold b0 b1 b3 b4 a1 a3 a4 at *
  omega

theorem b1_eq_sum_mi {n t : Nat} (H : BranchCHyp n t) :
    H.b1 = H.mi 0 + H.mi 1 + H.mi 2 + H.mi 3 := by
  unfold b1 mi mFib
  have hgen : ∀ (L : List (SetV n)),
      (L.filter (fun D => H.suppCount D == 1)).length =
      (L.filter (fun D => D (H.x 0) == true && D (H.x 1) == false && D (H.x 2) == false && D (H.x 3) == false)).length +
      (L.filter (fun D => D (H.x 0) == false && D (H.x 1) == true && D (H.x 2) == false && D (H.x 3) == false)).length +
      (L.filter (fun D => D (H.x 0) == false && D (H.x 1) == false && D (H.x 2) == true && D (H.x 3) == false)).length +
      (L.filter (fun D => D (H.x 0) == false && D (H.x 1) == false && D (H.x 2) == false && D (H.x 3) == true)).length := by
    intro L
    induction L with
    | nil => simp
    | cons D tl ih =>
      simp only [List.filter_cons]
      have hsc : H.suppCount D =
        (if D (H.x 0) then 1 else 0) + (if D (H.x 1) then 1 else 0) +
        (if D (H.x 2) then 1 else 0) + (if D (H.x 3) then 1 else 0) := rfl
      rw [hsc]
      cases h0 : D (H.x 0) <;> cases h1 : D (H.x 1) <;>
      cases h2 : D (H.x 2) <;> cases h3 : D (H.x 3) <;>
      simp [h0, h1, h2, h3] at * <;> omega
  simpa using hgen H.B

/-! ### Step 3: Elementary Fiber & Coatom Bounds -/

theorem step3a_b0_le_one {n t : Nat} (H : BranchCHyp n t) : H.b0 ≤ 1 := by
  unfold b0
  apply nodup_le_one_of_eq _ (H.B_nodup.filter _)
  intro D1 hD1 D2 hD2
  rw [List.mem_filter] at hD1 hD2
  apply Classical.byContradiction
  intro hne
  let D' := cup D1 D2
  have hD'B : D' ∈ H.B := H.B_uc D1 hD1.1 D2 hD2.1
  have hD1z : H.suppCount D1 = 0 := eq_of_beq hD1.2
  have hD2z : H.suppCount D2 = 0 := eq_of_beq hD2.2
  have hD1x : ∀ i : Fin 4, D1 (H.x i) = false := by
    unfold suppCount at hD1z
    have h0 : D1 (H.x 0) = false := by cases h : D1 (H.x 0) <;> simp [h] at hD1z ⊢ <;> omega
    have h1 : D1 (H.x 1) = false := by cases h : D1 (H.x 1) <;> simp [h] at hD1z ⊢ <;> omega
    have h2 : D1 (H.x 2) = false := by cases h : D1 (H.x 2) <;> simp [h] at hD1z ⊢ <;> omega
    have h3 : D1 (H.x 3) = false := by cases h : D1 (H.x 3) <;> simp [h] at hD1z ⊢ <;> omega
    exact fin4_cases h0 h1 h2 h3
  have hD2x : ∀ i : Fin 4, D2 (H.x i) = false := by
    unfold suppCount at hD2z
    have h0 : D2 (H.x 0) = false := by cases h : D2 (H.x 0) <;> simp [h] at hD2z ⊢ <;> omega
    have h1 : D2 (H.x 1) = false := by cases h : D2 (H.x 1) <;> simp [h] at hD2z ⊢ <;> omega
    have h2 : D2 (H.x 2) = false := by cases h : D2 (H.x 2) <;> simp [h] at hD2z ⊢ <;> omega
    have h3 : D2 (H.x 3) = false := by cases h : D2 (H.x 3) <;> simp [h] at hD2z ⊢ <;> omega
    exact fin4_cases h0 h1 h2 h3
  have hD'x : ∀ i : Fin 4, D' (H.x i) = false := by
    intro i; simp [D', cup, hD1x i, hD2x i]
  have hstrict : ∃ E1 E2 : SetV n, E1 ∈ H.B ∧ E2 ∈ H.B ∧ ssub E1 E2 ∧ ∀ i : Fin 4, E2 (H.x i) = false := by
    by_cases h1 : D1 = D'
    · refine ⟨D2, D', hD2.1, hD'B, ⟨sub_cup_right D1 D2, ?_⟩, hD'x⟩
      intro h2; exact hne (h1.trans h2.symm)
    · exact ⟨D1, D', hD1.1, hD'B, ⟨sub_cup_left D1 D2, h1⟩, hD'x⟩
  rcases hstrict with ⟨E1, E2, hE1, hE2, h12, hE2x⟩
  let E3 := cup E2 (H.Bcov 0)
  let E4 := cup E3 (H.Bcov 1)
  let E5 := cup E4 (H.Bcov 2)
  have hE3 : E3 ∈ H.B := H.cup_Bcov_mem_B E2 hE2 0
  have hE4 : E4 ∈ H.B := H.cup_Bcov_mem_B E3 hE3 1
  have hE5 : E5 ∈ H.B := H.cup_Bcov_mem_B E4 hE4 2
  have h23 : ssub E2 E3 := ssub_of_sub_witness (sub_cup_left _ _) (H.x 0) (hE2x 0) (by simp [E3, cup, H.Bcov_priv_self])
  have h34 : ssub E3 E4 := ssub_of_sub_witness (sub_cup_left _ _) (H.x 1)
    (by simp [E3, cup, hE2x 1, H.Bcov_priv_ne (by decide : (0 : Fin 4) ≠ 1)]) (by simp [E4, cup, H.Bcov_priv_self])
  have h45 : ssub E4 E5 := ssub_of_sub_witness (sub_cup_left _ _) (H.x 2)
    (by simp [E4, E3, cup, hE2x 2, H.Bcov_priv_ne (by decide : (0 : Fin 4) ≠ 2), H.Bcov_priv_ne (by decide : (1 : Fin 4) ≠ 2)])
    (by simp [E5, cup, H.Bcov_priv_self])
  have h56 : ssub E5 (fullV n) := ssub_of_sub_witness (sub_fullV _) (H.x 3)
    (by simp [E5, E4, E3, cup, hE2x 3,
      H.Bcov_priv_ne (by decide : (0 : Fin 4) ≠ 3),
      H.Bcov_priv_ne (by decide : (1 : Fin 4) ≠ 3),
      H.Bcov_priv_ne (by decide : (2 : Fin 4) ≠ 3)]) rfl
  exact H.no6 (.inr E1) (.inr E2) (.inr E3) (.inr E4) (.inr E5) (.inr (fullV n))
    hE1 hE2 hE3 hE4 hE5 H.full_mem_B h12 h23 h34 h45 h56

theorem crit_coatom_suppCount {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) :
    H.suppCount (fun v => !(v == H.x i)) = 3 := by
  have h01 : H.x 0 ≠ H.x 1 := fun h => by have := H.x_inj 0 1 h; contradiction
  have h02 : H.x 0 ≠ H.x 2 := fun h => by have := H.x_inj 0 2 h; contradiction
  have h03 : H.x 0 ≠ H.x 3 := fun h => by have := H.x_inj 0 3 h; contradiction
  have h12 : H.x 1 ≠ H.x 2 := fun h => by have := H.x_inj 1 2 h; contradiction
  have h13 : H.x 1 ≠ H.x 3 := fun h => by have := H.x_inj 1 3 h; contradiction
  have h23 : H.x 2 ≠ H.x 3 := fun h => by have := H.x_inj 2 3 h; contradiction
  refine fin4_cases (P := fun idx => H.suppCount (fun v => !(v == H.x idx)) = 3) ?_ ?_ ?_ ?_ i <;>
    simp [suppCount, h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]

theorem step3b_b3_freq_ge_four {n t : Nat} (H : BranchCHyp n t) (u : Fin n)
    (hu : ∀ i : Fin 4, u ≠ H.x i) :
    4 ≤ (H.B.filter (fun D => (H.suppCount D == 3) && D u)).length := by
  let f : Fin 4 → SetV n := fun i => fun v => !(v == H.x i)
  have hmem : ∀ i ∈ finList 4, f i ∈ H.B.filter (fun D => (H.suppCount D == 3) && D u) := by
    intro i _
    rw [List.mem_filter]
    refine ⟨H.crit_coatom i, ?_⟩
    have hdu : f i u = true := by simp [f, hu i]
    have hsc := H.crit_coatom_suppCount i
    simp [f, hdu, hsc]
  have hinj : ∀ i ∈ finList 4, ∀ j ∈ finList 4, f i = f j → i = j := by
    intro i _ j _ heq
    have hv := congrFun heq (H.x i)
    simp [f] at hv
    exact H.x_inj i j hv
  have h4 := nodup_length_le_of_inj (finList 4) _ (nodup_finList 4) f hmem hinj
  simpa [length_finList] using h4

theorem step3b_b3_ge_four {n t : Nat} (H : BranchCHyp n t) : 4 ≤ H.b3 := by
  unfold b3
  let f : Fin 4 → SetV n := fun i => fun v => !(v == H.x i)
  have hmem : ∀ i ∈ finList 4, f i ∈ H.B.filter (fun D => H.suppCount D == 3) := by
    intro i _
    rw [List.mem_filter]
    exact ⟨H.crit_coatom i, by simp [f, H.crit_coatom_suppCount i]⟩
  have hinj : ∀ i ∈ finList 4, ∀ j ∈ finList 4, f i = f j → i = j := by
    intro i _ j _ heq
    have hv := congrFun heq (H.x i)
    simp [f] at hv
    exact H.x_inj i j hv
  have h4 := nodup_length_le_of_inj (finList 4) _ (nodup_finList 4) f hmem hinj
  simpa [length_finList] using h4

theorem step3c_b4_freq_ge_one {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    1 ≤ (H.B.filter (fun D => (H.suppCount D == 4) && D u)).length := by
  apply nodup_filter_ge_one_of_mem H.B _ (fullV n) H.full_mem_B
  simp [suppCount, fullV]

theorem step3c_b4_ge_one {n t : Nat} (H : BranchCHyp n t) : 1 ≤ H.b4 := by
  unfold b4
  apply nodup_filter_ge_one_of_mem H.B _ (fullV n) H.full_mem_B
  simp [suppCount, fullV]

theorem exists_avoiding_with_crit {n t : Nat} (H : BranchCHyp n t) (u : Fin n) (i : Fin 4)
    (hne : u ≠ H.x i) :
    (∃ S ∈ H.A, S u = false ∧ S (H.x i) = true) ∨
    (∃ D ∈ H.B, D u = false ∧ D (H.x i) = true) := by
  apply Classical.byContradiction
  intro hno
  have hA_imp : ∀ S ∈ H.A, S (H.x i) = true → S u = true := by
    intro S hS hx
    cases hu : S u
    · exfalso; exact hno (Or.inl ⟨S, hS, hu, hx⟩)
    · rfl
  have hB_imp : ∀ D ∈ H.B, D (H.x i) = true → D u = true := by
    intro D hD hx
    cases hu : D u
    · exfalso; exact hno (Or.inr ⟨D, hD, hu, hx⟩)
    · rfl
  have hfA : freq H.A (H.x i) ≤ freq H.A u := length_filter_mono H.A _ _ hA_imp
  have hfB : freq H.B (H.x i) ≤ freq H.B u := length_filter_mono H.B _ _ hB_imp
  have hcrit := H.crit_x i
  have hmax := H.max_freq u
  have heqA : freq H.A (H.x i) = freq H.A u := by omega
  have heqB : freq H.B (H.x i) = freq H.B u := by omega
  have h_eq_of_imp : ∀ (L : List (SetV n)),
      (∀ S ∈ L, S (H.x i) = true → S u = true) →
      freq L (H.x i) = freq L u →
      ∀ S ∈ L, S u = S (H.x i) := by
    intro L himp heq
    induction L with
    | nil => intro S hS; simp at hS
    | cons S tl ih =>
      have himp_tl : ∀ X ∈ tl, X (H.x i) = true → X u = true := fun X hX => himp X (List.mem_cons_of_mem S hX)
      have hle_tl : freq tl (H.x i) ≤ freq tl u := length_filter_mono tl _ _ himp_tl
      have hS_imp := himp S (List.mem_cons_self S tl)
      unfold freq at heq hle_tl
      cases hSx : S (H.x i) <;> cases hSu : S u
      · simp [List.filter, hSx, hSu] at heq
        intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
        · rw [hSu, hSx]
        · exact ih himp_tl heq X hX'
      · simp [List.filter, hSx, hSu] at heq; omega
      · have := hS_imp hSx; rw [hSu] at this; contradiction
      · simp [List.filter, hSx, hSu] at heq
        intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
        · rw [hSu, hSx]
        · exact ih himp_tl heq X hX'
  have hA_eq := h_eq_of_imp H.A hA_imp heqA
  have hB_eq := h_eq_of_imp H.B hB_imp heqB
  rcases H.sep u (H.x i) hne with ⟨S, hS, hneq⟩ | ⟨D, hD, hneq⟩
  · exact hneq (hA_eq S hS)
  · exact hneq (hB_eq D hD)

theorem exists_coatom_RV {n t : Nat} (H : BranchCHyp n t) (u : Fin n)
    (hu : ∀ i : Fin 4, u ≠ H.x i) :
    ∃ C : Sum (SetV n) (SetV n),
      (match C with
       | .inl S => S ∈ H.A ∧ H.suppCount S = 4 ∧ S ≠ fullV n ∧ S u = false ∧
                   (∀ S' ∈ H.A, S' u = false → sub S' S) ∧ (∀ D' ∈ H.B, D' u = true)
       | .inr D => D ∈ H.B ∧ H.suppCount D = 4 ∧ D ≠ fullV n ∧ D u = false ∧
                   (∀ S' ∈ H.A, S' u = false → sub S' D) ∧ (∀ D' ∈ H.B, D' u = false → sub D' D)) := by
  let A_av := H.A.filter (fun S => !S u)
  let B_av := H.B.filter (fun D => !D u)
  have hA_av_sub : ∀ S ∈ A_av, S ∈ H.A := fun S hS => (List.mem_filter.mp hS).1
  have hB_av_sub : ∀ D ∈ B_av, D ∈ H.B := fun D hD => (List.mem_filter.mp hD).1
  have hcrit_wit : ∀ i : Fin 4, (∃ S ∈ A_av, S (H.x i) = true) ∨ (∃ D ∈ B_av, D (H.x i) = true) := by
    intro i
    rcases H.exists_avoiding_with_crit u i (hu i) with ⟨S, hS, hSu, hSx⟩ | ⟨D, hD, hDu, hDx⟩
    · exact Or.inl ⟨S, List.mem_filter.mpr ⟨hS, by simp [hSu]⟩, hSx⟩
    · exact Or.inr ⟨D, List.mem_filter.mpr ⟨hD, by simp [hDu]⟩, hDx⟩
  by_cases hBnil : B_av = []
  · have hAne : A_av ≠ [] := by
      rcases hcrit_wit 0 with ⟨S, hS, _⟩ | ⟨D, hD, _⟩
      · intro h; rw [h] at hS; simp at hS
      · rw [hBnil] at hD; simp at hD
    rcases list_union_mem H.A H.A_uc A_av hA_av_sub hAne with ⟨MA, hMA_A, hMA_ub, hMA_wit⟩
    have hMA_u : MA u = false := by
      cases h : MA u
      · rfl
      · rcases hMA_wit u h with ⟨S, hS, hSu⟩
        have hS' := (List.mem_filter.mp hS).2
        simp [hSu] at hS'
    have hMA_x : ∀ i : Fin 4, MA (H.x i) = true := by
      intro i
      rcases hcrit_wit i with ⟨S, hS, hSx⟩ | ⟨D, hD, _⟩
      · exact hMA_ub S hS (H.x i) hSx
      · rw [hBnil] at hD; simp at hD
    refine ⟨.inl MA, hMA_A, ?_, ?_, hMA_u, ?_, ?_⟩
    · unfold suppCount; simp [hMA_x 0, hMA_x 1, hMA_x 2, hMA_x 3]
    · intro heq; have := congrFun heq u; simp [fullV, hMA_u] at this
    · intro S' hS' hS'u; exact hMA_ub S' (List.mem_filter.mpr ⟨hS', by simp [hS'u]⟩)
    · intro D' hD'
      cases hDu : D' u
      · exfalso
        have : D' ∈ B_av := List.mem_filter.mpr ⟨hD', by simp [hDu]⟩
        rw [hBnil] at this; simp at this
      · rfl
  · rcases list_union_mem H.B H.B_uc B_av hB_av_sub hBnil with ⟨MB, hMB_B, hMB_ub, hMB_wit⟩
    by_cases hAnil : A_av = []
    · have hMB_u : MB u = false := by
        cases h : MB u
        · rfl
        · rcases hMB_wit u h with ⟨D, hD, hDu⟩
          have hD' := (List.mem_filter.mp hD).2
          simp [hDu] at hD'
      have hMB_x : ∀ i : Fin 4, MB (H.x i) = true := by
        intro i
        rcases hcrit_wit i with ⟨S, hS, _⟩ | ⟨D, hD, hDx⟩
        · rw [hAnil] at hS; simp at hS
        · exact hMB_ub D hD (H.x i) hDx
      refine ⟨.inr MB, hMB_B, ?_, ?_, hMB_u, ?_, ?_⟩
      · unfold suppCount; simp [hMB_x 0, hMB_x 1, hMB_x 2, hMB_x 3]
      · intro heq; have := congrFun heq u; simp [fullV, hMB_u] at this
      · intro S' hS' hS'u
        exfalso
        have : S' ∈ A_av := List.mem_filter.mpr ⟨hS', by simp [hS'u]⟩
        rw [hAnil] at this; simp at this
      · intro D' hD' hD'u; exact hMB_ub D' (List.mem_filter.mpr ⟨hD', by simp [hD'u]⟩)
    · rcases list_union_mem H.A H.A_uc A_av hA_av_sub hAnil with ⟨MA, hMA_A, hMA_ub, hMA_wit⟩
      let M := cup MA MB
      have hM_B : M ∈ H.B := H.AB_uc MA hMA_A MB hMB_B
      have hM_u : M u = false := by
        cases hMAu : MA u <;> cases hMBu : MB u
        · simp [M, cup, hMAu, hMBu]
        · rcases hMB_wit u hMBu with ⟨D, hD, hDu⟩; have := (List.mem_filter.mp hD).2; simp [hDu] at this
        · rcases hMA_wit u hMAu with ⟨S, hS, hSu⟩; have := (List.mem_filter.mp hS).2; simp [hSu] at this
        · rcases hMA_wit u hMAu with ⟨S, hS, hSu⟩; have := (List.mem_filter.mp hS).2; simp [hSu] at this
      have hM_x : ∀ i : Fin 4, M (H.x i) = true := by
        intro i
        rcases hcrit_wit i with ⟨S, hS, hSx⟩ | ⟨D, hD, hDx⟩
        · exact sub_cup_left MA MB (H.x i) (hMA_ub S hS (H.x i) hSx)
        · exact sub_cup_right MA MB (H.x i) (hMB_ub D hD (H.x i) hDx)
      refine ⟨.inr M, hM_B, ?_, ?_, hM_u, ?_, ?_⟩
      · unfold suppCount; simp [hM_x 0, hM_x 1, hM_x 2, hM_x 3]
      · intro heq; have := congrFun heq u; simp [fullV, hM_u] at this
      · intro S' hS' hS'u; exact sub_trans (hMA_ub S' (List.mem_filter.mpr ⟨hS', by simp [hS'u]⟩)) (sub_cup_left MA MB)
      · intro D' hD' hD'u; exact sub_trans (hMB_ub D' (List.mem_filter.mpr ⟨hD', by simp [hD'u]⟩)) (sub_cup_right MA MB)

theorem step3c_coatom_bound {n t : Nat} (H : BranchCHyp n t) : H.R + 2 ≤ H.a4 + H.b4 := by
  let A4rem := H.A.filter (fun S => (H.suppCount S == 4) && !(S == fullV n))
  let B4rem := H.B.filter (fun D => (H.suppCount D == 4) && !(D == fullV n))
  have hA4_len : A4rem.length + 1 = H.a4 := by
    unfold A4rem a4
    have hsplit := length_filter_and_split H.A (fun S => H.suppCount S == 4) (fun S => S == fullV n)
    have h1 : (H.A.filter (fun S => (H.suppCount S == 4) && (S == fullV n))).length = 1 := by
      have hge : 1 ≤ (H.A.filter (fun S => (H.suppCount S == 4) && (S == fullV n))).length := by
        apply nodup_filter_ge_one_of_mem H.A _ (fullV n) H.fullV_mem_A
        simp [suppCount, fullV]
      have hle : (H.A.filter (fun S => (H.suppCount S == 4) && (S == fullV n))).length ≤ 1 := by
        apply nodup_le_one_of_eq _ (H.A_nodup.filter _)
        intro S1 hS1 S2 hS2
        rw [List.mem_filter] at hS1 hS2
        have e1 : S1 = fullV n := eq_of_beq (Bool.and_eq_true_iff.mp hS1.2).2
        have e2 : S2 = fullV n := eq_of_beq (Bool.and_eq_true_iff.mp hS2.2).2
        exact e1.trans e2.symm
      omega
    omega
  have hB4_len : B4rem.length + 1 = H.b4 := by
    unfold B4rem b4
    have hsplit := length_filter_and_split H.B (fun D => H.suppCount D == 4) (fun D => D == fullV n)
    have h1 : (H.B.filter (fun D => (H.suppCount D == 4) && (D == fullV n))).length = 1 := by
      have hge : 1 ≤ (H.B.filter (fun D => (H.suppCount D == 4) && (D == fullV n))).length := by
        apply nodup_filter_ge_one_of_mem H.B _ (fullV n) H.full_mem_B
        simp [suppCount, fullV]
      have hle : (H.B.filter (fun D => (H.suppCount D == 4) && (D == fullV n))).length ≤ 1 := by
        apply nodup_le_one_of_eq _ (H.B_nodup.filter _)
        intro D1 hD1 D2 hD2
        rw [List.mem_filter] at hD1 hD2
        have e1 : D1 = fullV n := eq_of_beq (Bool.and_eq_true_iff.mp hD1.2).2
        have e2 : D2 = fullV n := eq_of_beq (Bool.and_eq_true_iff.mp hD2.2).2
        exact e1.trans e2.symm
      omega
    omega
  let f : Fin n → Sum (SetV n) (SetV n) := fun u =>
    if hu : ∀ i : Fin 4, u ≠ H.x i then
      Classical.choose (H.exists_coatom_RV u hu)
    else
      .inl (fullV n)
  let target := (A4rem.map Sum.inl) ++ (B4rem.map Sum.inr)
  have hmem : ∀ u ∈ H.RVList, f u ∈ target := by
    intro u hu
    have hu' : ∀ i : Fin 4, u ≠ H.x i := (H.mem_RVList_iff u).mp hu
    have hfu : f u = Classical.choose (H.exists_coatom_RV u hu') := dif_pos hu'
    rw [hfu]
    have hspec := Classical.choose_spec (H.exists_coatom_RV u hu')
    cases hc : Classical.choose (H.exists_coatom_RV u hu') with
    | inl S =>
      rw [hc] at hspec
      rcases hspec with ⟨hSA, hsc, hne, _, _, _⟩
      apply List.mem_append_left
      apply List.mem_map_of_mem Sum.inl
      rw [List.mem_filter]
      exact ⟨hSA, by simp [hsc, hne]⟩
    | inr D =>
      rw [hc] at hspec
      rcases hspec with ⟨hDB, hsc, hne, _, _, _⟩
      apply List.mem_append_right
      apply List.mem_map_of_mem Sum.inr
      rw [List.mem_filter]
      exact ⟨hDB, by simp [hsc, hne]⟩
  have hinj : ∀ u ∈ H.RVList, ∀ v ∈ H.RVList, f u = f v → u = v := by
    intro u hu v hv heq
    apply Classical.byContradiction
    intro hne
    have hu' := (H.mem_RVList_iff u).mp hu
    have hv' := (H.mem_RVList_iff v).mp hv
    have hfu : f u = Classical.choose (H.exists_coatom_RV u hu') := dif_pos hu'
    have hfv : f v = Classical.choose (H.exists_coatom_RV v hv') := dif_pos hv'
    rw [hfu, hfv] at heq
    have hsu := Classical.choose_spec (H.exists_coatom_RV u hu')
    have hsv := Classical.choose_spec (H.exists_coatom_RV v hv')
    cases hcu : Classical.choose (H.exists_coatom_RV u hu') with
    | inl S =>
      rw [hcu] at heq hsu
      rw [← heq] at hsv
      rcases hsu with ⟨_, _, _, hSu, hA_u, hB_u⟩
      rcases hsv with ⟨_, _, _, hSv, hA_v, hB_v⟩
      rcases H.sep u v hne with ⟨X, hXA, hXne⟩ | ⟨D, hDB, hDne⟩
      · cases hXu : X u <;> cases hXv : X v
        · exact hXne (hXu.trans hXv.symm)
        · have := hA_u X hXA hXu v hXv; rw [hSv] at this; contradiction
        · have := hA_v X hXA hXv u hXu; rw [hSu] at this; contradiction
        · exact hXne (hXu.trans hXv.symm)
      · exact hDne ((hB_u D hDB).trans (hB_v D hDB).symm)
    | inr D0 =>
      rw [hcu] at heq hsu
      rw [← heq] at hsv
      rcases hsu with ⟨_, _, _, hDu, hA_u, hB_u⟩
      rcases hsv with ⟨_, _, _, hDv, hA_v, hB_v⟩
      rcases H.sep u v hne with ⟨X, hXA, hXne⟩ | ⟨D, hDB, hDne⟩
      · cases hXu : X u <;> cases hXv : X v
        · exact hXne (hXu.trans hXv.symm)
        · have := hA_u X hXA hXu v hXv; rw [hDv] at this; contradiction
        · have := hA_v X hXA hXv u hXu; rw [hDu] at this; contradiction
        · exact hXne (hXu.trans hXv.symm)
      · cases hDu' : D u <;> cases hDv' : D v
        · exact hDne (hDu'.trans hDv'.symm)
        · have := hB_u D hDB hDu' v hDv'; rw [hDv] at this; contradiction
        · have := hB_v D hDB hDv' u hDu'; rw [hDu] at this; contradiction
        · exact hDne (hDu'.trans hDv'.symm)
  have hle := nodup_length_le_of_inj H.RVList target H.RVList_nodup f hmem hinj
  have hlen_t : target.length = A4rem.length + B4rem.length := by
    simp [target, List.length_append, List.length_map]
  unfold R
  omega

/-! ### Step 4: Zero-Slack Singleton-Fiber Cap Lemma -/

def betaList {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) : List (Fin n) :=
  H.RVList.filter (fun u => H.Bcov i u)

def beta {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) : Nat := (H.betaList i).length

theorem mFib_supp {n t : Nat} (H : BranchCHyp n t) {i : Fin 4} {D : SetV n}
    (hD : D ∈ H.mFib i) (j : Fin 4) : D (H.x j) = decide (j = i) := by
  unfold mFib at hD
  rw [List.mem_filter] at hD
  have hp := hD.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact fin4_cases (P := fun k => D (H.x k) = decide (k = i)) hp.1.1.1 hp.1.1.2 hp.1.2 hp.2 j

theorem mFib_mem_B {n t : Nat} (H : BranchCHyp n t) {i : Fin 4} {D : SetV n}
    (hD : D ∈ H.mFib i) : D ∈ H.B :=
  (List.mem_filter.mp hD).1

theorem mFib_uc {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) :
    ∀ D1 ∈ H.mFib i, ∀ D2 ∈ H.mFib i, cup D1 D2 ∈ H.mFib i := by
  intro D1 h1 D2 h2
  unfold mFib
  rw [List.mem_filter]
  refine ⟨H.B_uc D1 (H.mFib_mem_B h1) D2 (H.mFib_mem_B h2), ?_⟩
  have s1 := H.mFib_supp h1
  have s2 := H.mFib_supp h2
  simp [cup, s1 0, s1 1, s1 2, s1 3, s2 0, s2 1, s2 2, s2 3]

theorem mFib_no_3chain {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) {D1 D2 D3 : SetV n}
    (h1 : D1 ∈ H.mFib i) (h2 : D2 ∈ H.mFib i) (h3 : D3 ∈ H.mFib i)
    (h12 : ssub D1 D2) (h23 : ssub D2 D3) : False := by
  rcases exists_other_three i with ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩
  have hD3 := H.mFib_mem_B h3
  have hj : D3 (H.x j) = false := by rw [H.mFib_supp h3 j]; simp [Ne.symm hij]
  have hk : D3 (H.x k) = false := by rw [H.mFib_supp h3 k]; simp [Ne.symm hik]
  have hl : D3 (H.x l) = false := by rw [H.mFib_supp h3 l]; simp [Ne.symm hil]
  rcases H.add_three_Bcov_chain_B hD3 hjk hjl hkl hj hk hl with
    ⟨hE1, hE2, h34, h45, h56⟩
  exact H.no6 (.inr D1) (.inr D2) (.inr D3) (.inr (cup D3 (H.Bcov j)))
    (.inr (cup (cup D3 (H.Bcov j)) (H.Bcov k))) (.inr (fullV n))
    (H.mFib_mem_B h1) (H.mFib_mem_B h2) hD3 hE1 hE2 H.full_mem_B
    h12 h23 h34 h45 h56

theorem mFib_no_proper_above_Bcov {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) {D M : SetV n}
    (hD : D ∈ H.mFib i) (hM : M ∈ H.mFib i) (hBD : sub (H.Bcov i) D) (hDM : ssub D M) : False := by
  rcases exists_other_three i with ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩
  have hMB := H.mFib_mem_B hM
  have hj : M (H.x j) = false := by rw [H.mFib_supp hM j]; simp [Ne.symm hij]
  have hk : M (H.x k) = false := by rw [H.mFib_supp hM k]; simp [Ne.symm hik]
  have hl : M (H.x l) = false := by rw [H.mFib_supp hM l]; simp [Ne.symm hil]
  rcases H.add_three_Bcov_chain_B hMB hjk hjl hkl hj hk hl with
    ⟨hE1, hE2, h34, h45, h56⟩
  exact H.no6 (.inl (H.Bcov i)) (.inr D) (.inr M) (.inr (cup M (H.Bcov j)))
    (.inr (cup (cup M (H.Bcov j)) (H.Bcov k))) (.inr (fullV n))
    (H.Bcov_mem i) (H.mFib_mem_B hD) hMB hE1 hE2 H.full_mem_B
    hBD hDM h34 h45 h56

theorem step4_cap_and_freq {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) :
    H.mi i ≤ H.beta i + 1 ∧
    (∀ u : Fin n, (∀ j : Fin 4, u ≠ H.x j) → H.Bcov i u = true →
      H.mi i ≤ ((H.mFib i).filter (fun D => D u)).length + 1) := by
  by_cases hnil : H.mFib i = []
  · constructor
    · unfold mi; rw [hnil]; simp
    · intro u _ _; unfold mi; rw [hnil]; simp
  · rcases list_union_mem (H.mFib i) (H.mFib_uc i) (H.mFib i) (fun _ h => h) hnil with
      ⟨M, hM_mem, hM_ub, _⟩
    have hBM : sub (H.Bcov i) M := by
      have hcup_mem : cup (H.Bcov i) M ∈ H.mFib i := by
        unfold mFib; rw [List.mem_filter]
        refine ⟨H.AB_uc (H.Bcov i) (H.Bcov_mem i) M (H.mFib_mem_B hM_mem), ?_⟩
        have sM := H.mFib_supp hM_mem
        have h1 : ∀ j : Fin 4, cup (H.Bcov i) M (H.x j) = decide (j = i) := by
          intro j; simp [cup, sM j, H.Bcov_priv i j]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        simp [h1 0, h1 1, h1 2, h1 3]
      exact sub_trans (sub_cup_left (H.Bcov i) M) (hM_ub _ hcup_mem)
    have hdisj : ∀ D1 ∈ H.mFib i, D1 ≠ M → ∀ D2 ∈ H.mFib i, D2 ≠ M →
        ∀ z : Fin n, M z = true → D1 z = false → D2 z = false → D1 = D2 := by
      intro D1 hD1 h1ne D2 hD2 h2ne z hMz h1z h2z
      apply Classical.byContradiction
      intro h12ne
      let U12 := cup D1 D2
      have hU12_mem : U12 ∈ H.mFib i := H.mFib_uc i D1 hD1 D2 hD2
      have hU12_lt : ssub U12 M := ssub_of_sub_witness (hM_ub U12 hU12_mem) z (by simp [U12, cup, h1z, h2z]) hMz
      by_cases h1U : D1 = U12
      · have h21 : ssub D2 D1 := ⟨by rw [h1U]; exact sub_cup_right D1 D2, Ne.symm h12ne⟩
        exact H.mFib_no_3chain i hD2 hD1 hM_mem h21 (by rw [h1U]; exact hU12_lt)
      · exact H.mFib_no_3chain i hD1 hU12_mem hM_mem ⟨sub_cup_left D1 D2, h1U⟩ hU12_lt
    have hex_wit : ∀ D ∈ H.mFib i, D ≠ M → ∃ u ∈ H.betaList i, D u = false := by
      intro D hD hDne
      have hnsub : ¬ sub (H.Bcov i) D := fun hBD =>
        H.mFib_no_proper_above_Bcov i hD hM_mem hBD ⟨hM_ub D hD, hDne⟩
      apply Classical.byContradiction
      intro hno
      apply hnsub
      intro u hBu
      cases hDu : D u
      · exfalso
        have huRV : ∀ j : Fin 4, u ≠ H.x j := by
          intro j heq
          subst heq
          have hpriv := H.Bcov_priv i j
          rw [hBu] at hpriv
          have hij : j = i := by
            by_cases h : i = j
            · exact h.symm
            · simp [h] at hpriv
          subst hij
          have hDx := H.mFib_supp hD j
          simp at hDx
          rw [hDx] at hDu; contradiction
        have hu_beta : u ∈ H.betaList i :=
          List.mem_filter.mpr ⟨(H.mem_RVList_iff u).mpr huRV, hBu⟩
        exact hno ⟨u, hu_beta, hDu⟩
      · rfl
    constructor
    · let propFib := (H.mFib i).filter (fun D => !(D == M))
      have hsplit := length_filter_and_split (H.mFib i) (fun _ => true) (fun D => D == M)
      have hM_cnt : ((H.mFib i).filter (fun D => D == M)).length = 1 := by
        have hge : 1 ≤ ((H.mFib i).filter (fun D => D == M)).length :=
          nodup_filter_ge_one_of_mem (H.mFib i) (fun D => D == M) M hM_mem (beq_self_eq_true M)
        have hle : ((H.mFib i).filter (fun D => D == M)).length ≤ 1 := by
          apply nodup_le_one_of_eq _ ((H.B_nodup.filter _).filter _)
          intro A hA B hB
          rw [List.mem_filter] at hA hB
          exact (eq_of_beq hA.2).trans (eq_of_beq hB.2).symm
        omega
      have hprop_len : propFib.length + 1 = H.mi i := by
        unfold propFib mi
        have h1 : (H.mFib i).filter (fun D => true && (D == M)) = (H.mFib i).filter (fun D => D == M) := by simp
        have h2 : (H.mFib i).filter (fun D => true && !(D == M)) = (H.mFib i).filter (fun D => !(D == M)) := by simp
        have h3 : (H.mFib i).filter (fun _ => true) = H.mFib i := filter_const_true _
        rw [h1, h2, h3] at hsplit
        omega
      let g : SetV n → Fin n := fun D =>
        if h : D ∈ H.mFib i ∧ D ≠ M then
          Classical.choose (hex_wit D h.1 h.2)
        else
          H.x 0
      have hg_mem : ∀ D ∈ propFib, g D ∈ H.betaList i := by
        intro D hD
        rw [List.mem_filter] at hD
        have hne : D ≠ M := by intro heq; subst heq; simp at hD
        have hc : D ∈ H.mFib i ∧ D ≠ M := ⟨hD.1, hne⟩
        have hgd : g D = Classical.choose (hex_wit D hD.1 hne) := dif_pos hc
        rw [hgd]
        exact (Classical.choose_spec (hex_wit D hD.1 hne)).1
      have hg_inj : ∀ D1 ∈ propFib, ∀ D2 ∈ propFib, g D1 = g D2 → D1 = D2 := by
        intro D1 hD1 D2 hD2 heq
        rw [List.mem_filter] at hD1 hD2
        have h1ne : D1 ≠ M := by intro h; subst h; simp at hD1
        have h2ne : D2 ≠ M := by intro h; subst h; simp at hD2
        have hc1 : D1 ∈ H.mFib i ∧ D1 ≠ M := ⟨hD1.1, h1ne⟩
        have hc2 : D2 ∈ H.mFib i ∧ D2 ≠ M := ⟨hD2.1, h2ne⟩
        have hg1 : g D1 = Classical.choose (hex_wit D1 hD1.1 h1ne) := dif_pos hc1
        have hg2 : g D2 = Classical.choose (hex_wit D2 hD2.1 h2ne) := dif_pos hc2
        rw [hg1, hg2] at heq
        have hs1 := Classical.choose_spec (hex_wit D1 hD1.1 h1ne)
        have hs2 := Classical.choose_spec (hex_wit D2 hD2.1 h2ne)
        let z := Classical.choose (hex_wit D1 hD1.1 h1ne)
        have hzB : H.Bcov i z = true := (List.mem_filter.mp hs1.1).2
        have hMz : M z = true := hBM z hzB
        have hD2z : D2 z = false := by
          change D2 (Classical.choose (hex_wit D1 hD1.1 h1ne)) = false
          rw [heq]; exact hs2.2
        exact hdisj D1 hD1.1 h1ne D2 hD2.1 h2ne z hMz hs1.2 hD2z
      have hle := nodup_length_le_of_inj propFib (H.betaList i) ((H.B_nodup.filter _).filter _) g hg_mem hg_inj
      unfold beta
      omega
    · intro u _ hBu
      have hMu : M u = true := hBM u hBu
      have homit : ((H.mFib i).filter (fun D => !D u)).length ≤ 1 := by
        apply nodup_le_one_of_eq _ ((H.B_nodup.filter _).filter _)
        intro D1 hD1 D2 hD2
        rw [List.mem_filter] at hD1 hD2
        have h1u : D1 u = false := by simpa using hD1.2
        have h2u : D2 u = false := by simpa using hD2.2
        have h1ne : D1 ≠ M := by intro h; rw [h, hMu] at h1u; contradiction
        have h2ne : D2 ≠ M := by intro h; rw [h, hMu] at h2u; contradiction
        exact hdisj D1 hD1.1 h1ne D2 hD2.1 h2ne u hMu h1u h2u
      have htot := freq_add_omitCnt (H.mFib i) u
      unfold freq omitCnt mi at *
      omega

/-! ### Step 5: Existence of `u* ∈ R_V` with `|σ(u*)| ∈ {3, 4}` -/

theorem sum_beta_eq_sum_sigma {n t : Nat} (H : BranchCHyp n t) :
    H.beta 0 + H.beta 1 + H.beta 2 + H.beta 3 =
      (H.RVList.filter (fun u => H.sigmaCount u == 1)).length +
      2 * (H.RVList.filter (fun u => H.sigmaCount u == 2)).length +
      3 * (H.RVList.filter (fun u => H.sigmaCount u == 3)).length +
      4 * (H.RVList.filter (fun u => H.sigmaCount u == 4)).length := by
  unfold beta betaList
  have hgen : ∀ (L : List (Fin n)), (∀ u ∈ L, ∃ i : Fin 4, H.Bcov i u = true) →
      (L.filter (fun u => H.Bcov 0 u)).length +
      (L.filter (fun u => H.Bcov 1 u)).length +
      (L.filter (fun u => H.Bcov 2 u)).length +
      (L.filter (fun u => H.Bcov 3 u)).length =
      (L.filter (fun u => H.sigmaCount u == 1)).length +
      2 * (L.filter (fun u => H.sigmaCount u == 2)).length +
      3 * (L.filter (fun u => H.sigmaCount u == 3)).length +
      4 * (L.filter (fun u => H.sigmaCount u == 4)).length := by
    intro L hcov
    induction L with
    | nil => simp
    | cons u tl ih =>
      have ih' := ih (fun v hv => hcov v (List.mem_cons_of_mem u hv))
      simp only [List.filter_cons]
      have hsc : H.sigmaCount u =
        (if H.Bcov 0 u then 1 else 0) + (if H.Bcov 1 u then 1 else 0) +
        (if H.Bcov 2 u then 1 else 0) + (if H.Bcov 3 u then 1 else 0) := rfl
      rw [hsc]
      cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
      cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u <;>
      simp [h0, h1, h2, h3] at * <;> omega
  exact hgen H.RVList (fun u _ => H.Bcov_cover u)

theorem R_eq_sum_Rs {n t : Nat} (H : BranchCHyp n t) :
    H.R =
      (H.RVList.filter (fun u => H.sigmaCount u == 1)).length +
      (H.RVList.filter (fun u => H.sigmaCount u == 2)).length +
      (H.RVList.filter (fun u => H.sigmaCount u == 3)).length +
      (H.RVList.filter (fun u => H.sigmaCount u == 4)).length := by
  unfold R
  have hgen : ∀ (L : List (Fin n)), (∀ u ∈ L, ∃ i : Fin 4, H.Bcov i u = true) →
      L.length =
      (L.filter (fun u => H.sigmaCount u == 1)).length +
      (L.filter (fun u => H.sigmaCount u == 2)).length +
      (L.filter (fun u => H.sigmaCount u == 3)).length +
      (L.filter (fun u => H.sigmaCount u == 4)).length := by
    intro L hcov
    induction L with
    | nil => simp
    | cons u tl ih =>
      have ih' := ih (fun v hv => hcov v (List.mem_cons_of_mem u hv))
      have hcu := hcov u (List.mem_cons_self u tl)
      simp only [List.filter_cons, List.length_cons]
      have hsc : H.sigmaCount u =
        (if H.Bcov 0 u then 1 else 0) + (if H.Bcov 1 u then 1 else 0) +
        (if H.Bcov 2 u then 1 else 0) + (if H.Bcov 3 u then 1 else 0) := rfl
      rw [hsc]
      cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
      cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u
      · exfalso
        rcases hcu with ⟨i, hi⟩
        exact fin4_cases (P := fun idx => H.Bcov idx u = true → False)
          (fun h => by rw [h0] at h; contradiction)
          (fun h => by rw [h1] at h; contradiction)
          (fun h => by rw [h2] at h; contradiction)
          (fun h => by rw [h3] at h; contradiction) i hi
      all_goals (simp [h0, h1, h2, h3] at *; omega)
  exact hgen H.RVList (fun u _ => H.Bcov_cover u)

theorem step5_exists_u_star {n t : Nat} (H : BranchCHyp n t) :
    ∃ u : Fin n, (∀ i : Fin 4, u ≠ H.x i) ∧ (H.sigmaCount u = 3 ∨ H.sigmaCount u = 4) := by
  have heq1 := H.eq1_balance
  have hb0 := H.step3a_b0_le_one
  have ha3 := H.a3_ge_four
  have hb3 := H.step3b_b3_ge_four
  have hco := H.step3c_coatom_bound
  have hb1_sum := H.b1_eq_sum_mi
  have hm0 := (H.step4_cap_and_freq 0).1
  have hm1 := (H.step4_cap_and_freq 1).1
  have hm2 := (H.step4_cap_and_freq 2).1
  have hm3 := (H.step4_cap_and_freq 3).1
  have hsb := H.sum_beta_eq_sum_sigma
  have hR := H.R_eq_sum_Rs
  have hpos : 1 ≤ (H.RVList.filter (fun u => H.sigmaCount u == 3)).length +
                  (H.RVList.filter (fun u => H.sigmaCount u == 4)).length := by omega
  by_cases h3 : (H.RVList.filter (fun u => H.sigmaCount u == 3)).length ≥ 1
  · cases h : H.RVList.filter (fun u => H.sigmaCount u == 3) with
    | nil => rw [h] at h3; simp at h3
    | cons u tl =>
      have hmem : u ∈ H.RVList.filter (fun u => H.sigmaCount u == 3) := by rw [h]; simp
      rw [List.mem_filter] at hmem
      exact ⟨u, (H.mem_RVList_iff u).mp hmem.1, Or.inl (eq_of_beq hmem.2)⟩
  · have h4 : (H.RVList.filter (fun u => H.sigmaCount u == 4)).length ≥ 1 := by omega
    cases h : H.RVList.filter (fun u => H.sigmaCount u == 4) with
    | nil => rw [h] at h4; simp at h4
    | cons u tl =>
      have hmem : u ∈ H.RVList.filter (fun u => H.sigmaCount u == 4) := by rw [h]; simp
      rw [List.mem_filter] at hmem
      exact ⟨u, (H.mem_RVList_iff u).mp hmem.1, Or.inr (eq_of_beq hmem.2)⟩

/-! ### Step 6: Decomposition of `omitCnt A u` and `freq B u` & Final Contradiction -/

theorem omitCnt_A_decomp {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    omitCnt H.A u =
      (H.A.filter (fun S => (H.suppCount S == 1) && !S u)).length +
      (H.A.filter (fun S => (H.suppCount S == 2) && !S u)).length +
      (H.A.filter (fun S => (H.suppCount S == 3) && !S u)).length +
      (H.A.filter (fun S => (H.suppCount S == 4) && !S u)).length := by
  have hgen : ∀ (L : List (SetV n)), (∀ S ∈ L, 1 ≤ H.suppCount S) →
      omitCnt L u =
      (L.filter (fun S => (H.suppCount S == 1) && !S u)).length +
      (L.filter (fun S => (H.suppCount S == 2) && !S u)).length +
      (L.filter (fun S => (H.suppCount S == 3) && !S u)).length +
      (L.filter (fun S => (H.suppCount S == 4) && !S u)).length := by
    intro L hpos
    induction L with
    | nil => simp [omitCnt]
    | cons S tl ih =>
      have ih' := ih (fun X hX => hpos X (List.mem_cons_of_mem S hX))
      have hSp := hpos S (List.mem_cons_self S tl)
      unfold omitCnt suppCount at *
      cases h0 : S (H.x 0) <;> cases h1 : S (H.x 1) <;>
      cases h2 : S (H.x 2) <;> cases h3 : S (H.x 3) <;> cases hu : S u <;>
      simp [List.filter, h0, h1, h2, h3, hu] at * <;> omega
  exact hgen H.A (fun S hS => H.A_supp_pos hS)

theorem omitCnt_A2_le_six {n t : Nat} (H : BranchCHyp n t) (u : Fin n)
    (h01 : (cup (H.Bcov 0) (H.Bcov 1)) u = true)
    (h02 : (cup (H.Bcov 0) (H.Bcov 2)) u = true)
    (h03 : (cup (H.Bcov 0) (H.Bcov 3)) u = true)
    (h12 : (cup (H.Bcov 1) (H.Bcov 2)) u = true)
    (h13 : (cup (H.Bcov 1) (H.Bcov 3)) u = true)
    (h23 : (cup (H.Bcov 2) (H.Bcov 3)) u = true) :
    (H.A.filter (fun S => (H.suppCount S == 2) && !S u)).length ≤ 6 := by
  have c01 := H.A_pair_omit_le_one (by decide : (0 : Fin 4) ≠ 1) u h01
  have c02 := H.A_pair_omit_le_one (by decide : (0 : Fin 4) ≠ 2) u h02
  have c03 := H.A_pair_omit_le_one (by decide : (0 : Fin 4) ≠ 3) u h03
  have c12 := H.A_pair_omit_le_one (by decide : (1 : Fin 4) ≠ 2) u h12
  have c13 := H.A_pair_omit_le_one (by decide : (1 : Fin 4) ≠ 3) u h13
  have c23 := H.A_pair_omit_le_one (by decide : (2 : Fin 4) ≠ 3) u h23
  have hsum : ∀ (L : List (SetV n)),
      (L.filter (fun S => (H.suppCount S == 2) && !S u)).length =
      (L.filter (fun S => (S (H.x 0) == decide ((0:Fin 4) = 0 ∨ (0:Fin 4) = 1)) && (S (H.x 1) == decide ((1:Fin 4) = 0 ∨ (1:Fin 4) = 1)) && (S (H.x 2) == decide ((2:Fin 4) = 0 ∨ (2:Fin 4) = 1)) && (S (H.x 3) == decide ((3:Fin 4) = 0 ∨ (3:Fin 4) = 1)) && !S u)).length +
      (L.filter (fun S => (S (H.x 0) == decide ((0:Fin 4) = 0 ∨ (0:Fin 4) = 2)) && (S (H.x 1) == decide ((1:Fin 4) = 0 ∨ (1:Fin 4) = 2)) && (S (H.x 2) == decide ((2:Fin 4) = 0 ∨ (2:Fin 4) = 2)) && (S (H.x 3) == decide ((3:Fin 4) = 0 ∨ (3:Fin 4) = 2)) && !S u)).length +
      (L.filter (fun S => (S (H.x 0) == decide ((0:Fin 4) = 0 ∨ (0:Fin 4) = 3)) && (S (H.x 1) == decide ((1:Fin 4) = 0 ∨ (1:Fin 4) = 3)) && (S (H.x 2) == decide ((2:Fin 4) = 0 ∨ (2:Fin 4) = 3)) && (S (H.x 3) == decide ((3:Fin 4) = 0 ∨ (3:Fin 4) = 3)) && !S u)).length +
      (L.filter (fun S => (S (H.x 0) == decide ((0:Fin 4) = 1 ∨ (0:Fin 4) = 2)) && (S (H.x 1) == decide ((1:Fin 4) = 1 ∨ (1:Fin 4) = 2)) && (S (H.x 2) == decide ((2:Fin 4) = 1 ∨ (2:Fin 4) = 2)) && (S (H.x 3) == decide ((3:Fin 4) = 1 ∨ (3:Fin 4) = 2)) && !S u)).length +
      (L.filter (fun S => (S (H.x 0) == decide ((0:Fin 4) = 1 ∨ (0:Fin 4) = 3)) && (S (H.x 1) == decide ((1:Fin 4) = 1 ∨ (1:Fin 4) = 3)) && (S (H.x 2) == decide ((2:Fin 4) = 1 ∨ (2:Fin 4) = 3)) && (S (H.x 3) == decide ((3:Fin 4) = 1 ∨ (3:Fin 4) = 3)) && !S u)).length +
      (L.filter (fun S => (S (H.x 0) == decide ((0:Fin 4) = 2 ∨ (0:Fin 4) = 3)) && (S (H.x 1) == decide ((1:Fin 4) = 2 ∨ (1:Fin 4) = 3)) && (S (H.x 2) == decide ((2:Fin 4) = 2 ∨ (2:Fin 4) = 3)) && (S (H.x 3) == decide ((3:Fin 4) = 2 ∨ (3:Fin 4) = 3)) && !S u)).length := by
    intro L
    induction L with
    | nil => simp
    | cons S tl ih =>
      simp only [List.filter_cons]
      have hsc : H.suppCount S =
        (if S (H.x 0) then 1 else 0) + (if S (H.x 1) then 1 else 0) +
        (if S (H.x 2) then 1 else 0) + (if S (H.x 3) then 1 else 0) := rfl
      rw [hsc]
      cases h0 : S (H.x 0) <;> cases h1 : S (H.x 1) <;>
      cases h2 : S (H.x 2) <;> cases h3 : S (H.x 3) <;> cases hu : S u <;>
      simp [h0, h1, h2, h3, hu] at * <;> omega
  have hA2 := hsum H.A
  omega

theorem omitCnt_A3_le_Q3 {n t : Nat} (H : BranchCHyp n t) (u : Fin n) (hge3 : 3 ≤ H.sigmaCount u) :
    (H.A.filter (fun S => (H.suppCount S == 3) && !S u)).length + 4 ≤ H.a3 := by
  have hsplit := length_filter_and_split H.A (fun S => H.suppCount S == 3) (fun S => S u)
  have htu : ∀ i : Fin 4, H.tripleOf i u = true := by
    intro i
    unfold sigmaCount at hge3
    cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
    cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u <;>
    simp [h0, h1, h2, h3] at hge3
    all_goals
      exact fin4_cases (P := fun idx => H.tripleOf idx u = true)
        (by simp [tripleOf, cup, h0, h1, h2, h3])
        (by simp [tripleOf, cup, h0, h1, h2, h3])
        (by simp [tripleOf, cup, h0, h1, h2, h3])
        (by simp [tripleOf, cup, h0, h1, h2, h3]) i
  have hmem : ∀ i ∈ finList 4, H.tripleOf i ∈ H.A.filter (fun S => (H.suppCount S == 3) && S u) := by
    intro i _
    rw [List.mem_filter]
    exact ⟨H.tripleOf_mem_A i, by simp [H.tripleOf_suppCount i, htu i]⟩
  have h4 := nodup_length_le_of_inj (finList 4) _ (nodup_finList 4) H.tripleOf hmem
    (fun i _ j _ h => H.tripleOf_inj i j h)
  simp [length_finList] at h4
  unfold a3
  omega

theorem omitCnt_A4_le_Q4 {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    (H.A.filter (fun S => (H.suppCount S == 4) && !S u)).length + 1 ≤ H.a4 := by
  have hsplit := length_filter_and_split H.A (fun S => H.suppCount S == 4) (fun S => S u)
  have h1 : 1 ≤ (H.A.filter (fun S => (H.suppCount S == 4) && S u)).length := by
    apply nodup_filter_ge_one_of_mem H.A _ (fullV n) H.fullV_mem_A
    simp [suppCount, fullV]
  unfold a4
  omega

theorem Bcov_suppCount {n t : Nat} (H : BranchCHyp n t) (i : Fin 4) :
    H.suppCount (H.Bcov i) = 1 := by
  refine fin4_cases (P := fun idx => H.suppCount (H.Bcov idx) = 1) ?_ ?_ ?_ ?_ i <;>
    simp [suppCount, H.Bcov_priv]

theorem omitCnt_A1_bound {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    (H.A.filter (fun S => (H.suppCount S == 1) && !S u)).length + H.sigmaCount u ≤ 4 := by
  have hsplit := length_filter_and_split H.A (fun S => H.suppCount S == 1) (fun S => S u)
  have ha1 := H.a1_eq_four
  unfold a1 at ha1
  let goodI := (finList 4).filter (fun i => H.Bcov i u)
  have hglen : goodI.length = H.sigmaCount u := by
    unfold goodI sigmaCount
    change (([0, 1, 2, 3] : List (Fin 4)).filter (fun i => H.Bcov i u)).length = _
    cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
    cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u <;>
    simp [List.filter, h0, h1, h2, h3]
  have hmem : ∀ i ∈ goodI, H.Bcov i ∈ H.A.filter (fun S => (H.suppCount S == 1) && S u) := by
    intro i hi
    rw [List.mem_filter] at hi ⊢
    exact ⟨H.Bcov_mem i, by simp [H.Bcov_suppCount i, hi.2]⟩
  have hinj : ∀ i ∈ goodI, ∀ j ∈ goodI, H.Bcov i = H.Bcov j → i = j := by
    intro i _ j _ heq
    have h1 := congrFun heq (H.x i)
    rw [H.Bcov_priv_self i, H.Bcov_priv j i] at h1
    exact (of_decide_eq_true h1.symm).symm
  have hle := nodup_length_le_of_inj goodI _ ((nodup_finList 4).filter _) H.Bcov hmem hinj
  omega

theorem freq_B_ge_decomp {n t : Nat} (H : BranchCHyp n t) (u : Fin n) :
    ((H.mFib 0).filter (fun D => D u)).length +
    ((H.mFib 1).filter (fun D => D u)).length +
    ((H.mFib 2).filter (fun D => D u)).length +
    ((H.mFib 3).filter (fun D => D u)).length +
    (H.B.filter (fun D => (H.suppCount D == 3) && D u)).length +
    (H.B.filter (fun D => (H.suppCount D == 4) && D u)).length ≤ freq H.B u := by
  unfold mFib freq
  have hgen : ∀ (L : List (SetV n)),
      ((L.filter (fun D => D (H.x 0) == true && D (H.x 1) == false && D (H.x 2) == false && D (H.x 3) == false)).filter (fun D => D u)).length +
      ((L.filter (fun D => D (H.x 0) == false && D (H.x 1) == true && D (H.x 2) == false && D (H.x 3) == false)).filter (fun D => D u)).length +
      ((L.filter (fun D => D (H.x 0) == false && D (H.x 1) == false && D (H.x 2) == true && D (H.x 3) == false)).filter (fun D => D u)).length +
      ((L.filter (fun D => D (H.x 0) == false && D (H.x 1) == false && D (H.x 2) == false && D (H.x 3) == true)).filter (fun D => D u)).length +
      (L.filter (fun D => (H.suppCount D == 3) && D u)).length +
      (L.filter (fun D => (H.suppCount D == 4) && D u)).length ≤
      (L.filter (fun D => D u)).length := by
    intro L
    induction L with
    | nil => simp
    | cons D tl ih =>
      simp only [List.filter_cons]
      have hsc : H.suppCount D =
        (if D (H.x 0) then 1 else 0) + (if D (H.x 1) then 1 else 0) +
        (if D (H.x 2) then 1 else 0) + (if D (H.x 3) then 1 else 0) := rfl
      rw [hsc]
      cases h0 : D (H.x 0) <;> cases h1 : D (H.x 1) <;>
      cases h2 : D (H.x 2) <;> cases h3 : D (H.x 3) <;> cases hu : D u <;>
      simp [h0, h1, h2, h3, hu] at * <;> omega
  simpa using hgen H.B

theorem beta_le_R_sub_one {n t : Nat} (H : BranchCHyp n t) (k : Fin 4) (u : Fin n)
    (hu : ∀ i : Fin 4, u ≠ H.x i) (hnot : H.Bcov k u = false) : H.beta k + 1 ≤ H.R := by
  unfold beta betaList R
  have hsplit := length_filter_and_split H.RVList (fun _ => true) (fun v => H.Bcov k v)
  have h1 : 1 ≤ (H.RVList.filter (fun v => true && !(H.Bcov k v))).length := by
    apply nodup_filter_ge_one_of_mem H.RVList _ u ((H.mem_RVList_iff u).mpr hu)
    simp [hnot]
  have h2 : H.RVList.filter (fun v => true && H.Bcov k v) = H.RVList.filter (fun v => H.Bcov k v) := by simp
  have h3 : H.RVList.filter (fun _ => true) = H.RVList := filter_const_true _
  rw [h2, h3] at hsplit
  omega

/-! ### MAIN THEOREM: COMPLETE ELIMINATION OF BRANCH C (0 sorry, 0 custom axioms) -/

theorem impossible {n t : Nat} (H : BranchCHyp n t) : False := by
  rcases H.step5_exists_u_star with ⟨u, huRV, hsig⟩
  have hsig_ge3 : 3 ≤ H.sigmaCount u := by omega
  have hpair_u : ∀ i j : Fin 4, i ≠ j → (cup (H.Bcov i) (H.Bcov j)) u = true := by
    intro i j hij
    unfold sigmaCount at hsig_ge3
    cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
    cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u <;>
    simp [h0, h1, h2, h3] at hsig_ge3
    all_goals
      match i, j, hij with
      | ⟨0, _⟩, ⟨0, _⟩, h => exact absurd rfl h
      | ⟨1, _⟩, ⟨1, _⟩, h => exact absurd rfl h
      | ⟨2, _⟩, ⟨2, _⟩, h => exact absurd rfl h
      | ⟨3, _⟩, ⟨3, _⟩, h => exact absurd rfl h
      | ⟨0, _⟩, ⟨1, _⟩, _ => simp [cup, h0, h1]
      | ⟨0, _⟩, ⟨2, _⟩, _ => simp [cup, h0, h2]
      | ⟨0, _⟩, ⟨3, _⟩, _ => simp [cup, h0, h3]
      | ⟨1, _⟩, ⟨0, _⟩, _ => simp [cup, h1, h0]
      | ⟨1, _⟩, ⟨2, _⟩, _ => simp [cup, h1, h2]
      | ⟨1, _⟩, ⟨3, _⟩, _ => simp [cup, h1, h3]
      | ⟨2, _⟩, ⟨0, _⟩, _ => simp [cup, h2, h0]
      | ⟨2, _⟩, ⟨1, _⟩, _ => simp [cup, h2, h1]
      | ⟨2, _⟩, ⟨3, _⟩, _ => simp [cup, h2, h3]
      | ⟨3, _⟩, ⟨0, _⟩, _ => simp [cup, h3, h0]
      | ⟨3, _⟩, ⟨1, _⟩, _ => simp [cup, h3, h1]
      | ⟨3, _⟩, ⟨2, _⟩, _ => simp [cup, h3, h2]
  have hA1 := H.omitCnt_A1_bound u
  have hA2 := H.omitCnt_A2_le_six u
    (hpair_u 0 1 (by decide)) (hpair_u 0 2 (by decide)) (hpair_u 0 3 (by decide))
    (hpair_u 1 2 (by decide)) (hpair_u 1 3 (by decide)) (hpair_u 2 3 (by decide))
  have hA3 := H.omitCnt_A3_le_Q3 u hsig_ge3
  have hA4 := H.omitCnt_A4_le_Q4 u
  have hAd := H.omitCnt_A_decomp u
  have hB3 := H.step3b_b3_freq_ge_four u huRV
  have hB4 := H.step3c_b4_freq_ge_one u
  have hBf := H.freq_B_ge_decomp u
  have hAo := freq_add_omitCnt H.A u
  have hmax := H.max_freq u
  have hcard := H.card_eq
  have hBA := H.B_lt_A
  have heq1 := H.eq1_balance
  have hb0 := H.step3a_b0_le_one
  have hb3 := H.step3b_b3_ge_four
  have hb4 := H.step3c_b4_ge_one
  have hco := H.step3c_coatom_bound
  have hb1s := H.b1_eq_sum_mi
  rcases hsig with hsig3 | hsig4
  · have hex_k : ∃ k : Fin 4, H.Bcov k u = false ∧ ∀ i : Fin 4, i ≠ k → H.Bcov i u = true := by
      unfold sigmaCount at hsig3
      cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
      cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u <;>
      simp [h0, h1, h2, h3] at hsig3
      · exact ⟨0, h0, fin4_cases (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2) (fun _ => h3)⟩
      · exact ⟨1, h1, fin4_cases (fun _ => h0) (fun h => absurd rfl h) (fun _ => h2) (fun _ => h3)⟩
      · exact ⟨2, h2, fin4_cases (fun _ => h0) (fun _ => h1) (fun h => absurd rfl h) (fun _ => h3)⟩
      · exact ⟨3, h3, fin4_cases (fun _ => h0) (fun _ => h1) (fun _ => h2) (fun h => absurd rfl h)⟩
    rcases hex_k with ⟨k, hk_false, hk_others⟩
    have hbk := H.beta_le_R_sub_one k u huRV hk_false
    have hmk := (H.step4_cap_and_freq k).1
    revert hbk hmk hk_others
    refine fin4_cases (P := fun idx =>
        (∀ i : Fin 4, i ≠ idx → H.Bcov i u = true) →
        H.beta idx + 1 ≤ H.R → H.mi idx ≤ H.beta idx + 1 → False) ?_ ?_ ?_ ?_ k
    · intro hk_others hbk hmk
      have hf1 := (H.step4_cap_and_freq 1).2 u huRV (hk_others 1 (by decide))
      have hf2 := (H.step4_cap_and_freq 2).2 u huRV (hk_others 2 (by decide))
      have hf3 := (H.step4_cap_and_freq 3).2 u huRV (hk_others 3 (by decide))
      omega
    · intro hk_others hbk hmk
      have hf0 := (H.step4_cap_and_freq 0).2 u huRV (hk_others 0 (by decide))
      have hf2 := (H.step4_cap_and_freq 2).2 u huRV (hk_others 2 (by decide))
      have hf3 := (H.step4_cap_and_freq 3).2 u huRV (hk_others 3 (by decide))
      omega
    · intro hk_others hbk hmk
      have hf0 := (H.step4_cap_and_freq 0).2 u huRV (hk_others 0 (by decide))
      have hf1 := (H.step4_cap_and_freq 1).2 u huRV (hk_others 1 (by decide))
      have hf3 := (H.step4_cap_and_freq 3).2 u huRV (hk_others 3 (by decide))
      omega
    · intro hk_others hbk hmk
      have hf0 := (H.step4_cap_and_freq 0).2 u huRV (hk_others 0 (by decide))
      have hf1 := (H.step4_cap_and_freq 1).2 u huRV (hk_others 1 (by decide))
      have hf2 := (H.step4_cap_and_freq 2).2 u huRV (hk_others 2 (by decide))
      omega
  · have hall : ∀ i : Fin 4, H.Bcov i u = true := by
      unfold sigmaCount at hsig4
      cases h0 : H.Bcov 0 u <;> cases h1 : H.Bcov 1 u <;>
      cases h2 : H.Bcov 2 u <;> cases h3 : H.Bcov 3 u <;>
      simp [h0, h1, h2, h3] at hsig4
      exact fin4_cases h0 h1 h2 h3
    have hf0 := (H.step4_cap_and_freq 0).2 u huRV (hall 0)
    have hf1 := (H.step4_cap_and_freq 1).2 u huRV (hall 1)
    have hf2 := (H.step4_cap_and_freq 2).2 u huRV (hall 2)
    have hf3 := (H.step4_cap_and_freq 3).2 u huRV (hall 3)
    omega

end BranchCHyp

/-- Public Top-Level Theorem: Complete Elimination of Height-5 Branch C (Tian Problem 8.1). -/
theorem theorem_branchC_impossible {n t : Nat} (H : BranchCHyp n t) : False :=
  H.impossible

#print axioms theorem_branchC_impossible

end FranklBranchC
