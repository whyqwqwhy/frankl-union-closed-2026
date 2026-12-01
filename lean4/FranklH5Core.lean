/-
  Operation Frankl — Lean 4 (v4.16.0, Core Init ONLY — ZERO Mathlib, ZERO sorry, ZERO custom axioms)
  PART I: Complete self-contained formalization of minimal counterexamples & Tian's Height-5
  structural package (Lemmas 2.1, 2.2, 2.3, 2.7, Theorem 4.1, Lemma 5.1, Theorem 5.2, Proposition 7.2)
  directly from raw finite union-closed family axioms!

  Author: Operation Frankl Swarm (Hanyu Wang, The Hong Kong Polytechnic University)
-/

set_option linter.unusedVariables false

namespace FranklH5

/-! ### 1. Pure Core `Init` Finite Lists & Sets on `Fin n` -/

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

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

theorem filter_const_true {α : Type} (L : List α) : L.filter (fun _ => true) = L := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp [List.filter, ih]

abbrev SetV (n : Nat) := Fin n → Bool

def emptyS (n : Nat) : SetV n := fun _ => false

def sub {n : Nat} (S T : SetV n) : Prop :=
  ∀ u : Fin n, S u = true → T u = true

def ssub {n : Nat} (S T : SetV n) : Prop :=
  sub S T ∧ S ≠ T

def cup {n : Nat} (S T : SetV n) : SetV n :=
  fun u => S u || T u

def cap {n : Nat} (S T : SetV n) : SetV n :=
  fun u => S u && T u

def sdiff {n : Nat} (S T : SetV n) : SetV n :=
  fun u => S u && !T u

def eraseBit {n : Nat} (S : SetV n) (v : Fin n) : SetV n :=
  fun u => if u == v then false else S u

def beqSet {n : Nat} (S T : SetV n) : Bool :=
  (finList n).all (fun u => S u == T u)

theorem beqSet_eq_true_iff {n : Nat} (S T : SetV n) : beqSet S T = true ↔ S = T := by
  unfold beqSet
  rw [List.all_eq_true]
  constructor
  · intro h; funext u; exact eq_of_beq (h u (mem_finList u))
  · intro h u _; rw [h]; exact beq_self_eq_true (T u)

instance instDecidableEqSetV (n : Nat) : DecidableEq (SetV n) := fun S T =>
  if h : beqSet S T = true then
    isTrue ((beqSet_eq_true_iff S T).mp h)
  else
    isFalse (fun heq => h ((beqSet_eq_true_iff S T).mpr heq))

def subB {n : Nat} (S T : SetV n) : Bool :=
  (finList n).all (fun u => !S u || T u)

theorem subB_eq_true_iff {n : Nat} (S T : SetV n) : subB S T = true ↔ sub S T := by
  unfold subB sub
  rw [List.all_eq_true]
  constructor
  · intro h u hSu
    have hu := h u (mem_finList u)
    simp [hSu] at hu
    exact hu
  · intro h u _
    cases hSu : S u
    · simp
    · simp [h u hSu]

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
theorem ssub_trans {n : Nat} {A B C : SetV n} (h1 : ssub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2.1, fun h => h1.2 (sub_antisymm h1.1 (by rw [h]; exact h2.1))⟩
theorem sub_cup_left {n : Nat} (A B : SetV n) : sub A (cup A B) := fun u h => by simp [cup, h]
theorem sub_cup_right {n : Nat} (A B : SetV n) : sub B (cup A B) := fun u h => by simp [cup, h]
theorem cup_sub {n : Nat} {A B C : SetV n} (hA : sub A C) (hB : sub B C) : sub (cup A B) C := by
  intro u hu; simp [cup] at hu; cases hu with | inl h => exact hA u h | inr h => exact hB u h
theorem cap_sub_left {n : Nat} (A B : SetV n) : sub (cap A B) A := fun u h => by simp [cap] at h; exact h.1
theorem cap_sub_right {n : Nat} (A B : SetV n) : sub (cap A B) B := fun u h => by simp [cap] at h; exact h.2
theorem sub_cap {n : Nat} {A B C : SetV n} (hA : sub C A) (hB : sub C B) : sub C (cap A B) :=
  fun u hu => by simp [cap, hA u hu, hB u hu]
theorem cup_comm {n : Nat} (A B : SetV n) : cup A B = cup B A := by funext u; simp [cup, Bool.or_comm]
theorem cup_assoc {n : Nat} (A B C : SetV n) : cup (cup A B) C = cup A (cup B C) := by
  funext u; simp [cup, Bool.or_assoc]
theorem cup_self {n : Nat} (A : SetV n) : cup A A = A := by funext u; simp [cup]
theorem cup_eq_right_of_sub {n : Nat} {A B : SetV n} (h : sub A B) : cup A B = B :=
  sub_antisymm (cup_sub h (sub_refl B)) (sub_cup_right A B)
theorem cup_eq_left_of_sub {n : Nat} {A B : SetV n} (h : sub B A) : cup A B = A :=
  sub_antisymm (cup_sub (sub_refl A) h) (sub_cup_left A B)

theorem ssub_of_sub_witness {n : Nat} {A B : SetV n} (hsub : sub A B) (u : Fin n)
    (hAu : A u = false) (hBu : B u = true) : ssub A B := by
  refine ⟨hsub, fun hEq => ?_⟩
  rw [hEq, hBu] at hAu; contradiction

theorem ssub_exists_witness {n : Nat} {A B : SetV n} (h : ssub A B) :
    ∃ u : Fin n, A u = false ∧ B u = true := by
  apply Classical.byContradiction
  intro hex
  apply h.2
  apply sub_antisymm h.1
  intro u hBu
  cases hAu : A u
  · exfalso; exact hex ⟨u, hAu, hBu⟩
  · rfl

def cardS {n : Nat} (S : SetV n) : Nat :=
  ((finList n).filter (fun u => S u)).length

theorem cardS_lt_of_ssub {n : Nat} {A B : SetV n} (h : ssub A B) : cardS A < cardS B := by
  rcases ssub_exists_witness h with ⟨w, hwA, hwB⟩
  unfold cardS
  have hgen : ∀ (L : List (Fin n)), (∀ u ∈ L, A u = true → B u = true) →
      (w ∈ L → (L.filter (fun u => A u)).length < (L.filter (fun u => B u)).length) ∧
      (L.filter (fun u => A u)).length ≤ (L.filter (fun u => B u)).length := by
    intro L hsub
    induction L with
    | nil => simp
    | cons u tl ih =>
      have ih' := ih (fun x hx => hsub x (List.mem_cons_of_mem u hx))
      have hu := hsub u (List.mem_cons_self u tl)
      constructor
      · intro hw
        rcases List.mem_cons.mp hw with rfl | hwtl
        · simp [List.filter, hwA, hwB]; omega
        · have := ih'.1 hwtl
          cases hAu : A u <;> cases hBu : B u
          · simp [List.filter, hAu, hBu]; omega
          · simp [List.filter, hAu, hBu]; omega
          · have := hu hAu; rw [hBu] at this; contradiction
          · simp [List.filter, hAu, hBu]; omega
      · cases hAu : A u <;> cases hBu : B u
        · simp [List.filter, hAu, hBu]; omega
        · simp [List.filter, hAu, hBu]; omega
        · have := hu hAu; rw [hBu] at this; contradiction
        · simp [List.filter, hAu, hBu]; omega
  exact (hgen (finList n) (fun u _ => h.1 u)).1 (mem_finList w)

/-! ### 2. General List Combinatorics Helpers -/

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
      simp [List.filter, hp, hq]; omega

theorem length_filter_lt_of_mono_witness {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ a ∈ L, p a = true → q a = true)
    (w : α) (hw : w ∈ L) (hpw : p w = false) (hqw : q w = true) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => contradiction
  | cons a tl ih =>
    have htl : ∀ x ∈ tl, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hle := length_filter_mono tl p q htl
    rcases List.mem_cons.mp hw with rfl | hwtl
    · simp [List.filter, hpw, hqw]; omega
    · have hlt := ih htl hwtl
      cases hp : p a
      · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
      · have hq := h a (List.mem_cons_self a tl) hp
        simp [List.filter, hp, hq]; omega

theorem length_filter_and_split {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun a => p a && q a)).length + (L.filter (fun a => p a && !q a)).length =
      (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] <;> omega

theorem length_filter_split {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun a => !p a)).length = L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem length_filter_disjoint_or {α : Type} (L : List α) (p q : α → Bool)
    (hdisj : ∀ a ∈ L, p a = true → q a = false) :
    (L.filter p).length + (L.filter q).length = (L.filter (fun a => p a || q a)).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
    · have hq := hdisj a (List.mem_cons_self a tl) hp
      simp [List.filter, hp, hq]; omega

theorem length_erase_of_mem {α : Type} [DecidableEq α] {a : α} {L : List α} (h : a ∈ L) :
    (L.erase a).length + 1 = L.length := by
  induction L with
  | nil => contradiction
  | cons b tl ih =>
    by_cases hab : b = a
    · subst hab; simp [List.erase_cons_head]
    · have hba : (b == a) = false := beq_false_of_ne hab
      simp [List.erase, hba]
      have htl : a ∈ tl := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hab
        · exact h'
      have := ih htl; omega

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

theorem mem_of_mem_erase {α : Type} [DecidableEq α] {x a : α} {L : List α}
    (h : x ∈ L.erase a) : x ∈ L := by
  induction L with
  | nil => simp at h
  | cons b tl ih =>
    by_cases hba : b = a
    · subst hba; simp [List.erase_cons_head] at h; exact List.mem_cons_of_mem _ h
    · have hba' : (b == a) = false := beq_false_of_ne hba
      simp [List.erase, hba'] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (ih h')

theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] {x a : α} {L : List α}
    (hnd : L.Nodup) (h : x ∈ L.erase a) : x ≠ a := by
  induction L with
  | nil => simp at h
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head] at h
      intro hxa; subst hxa; exact hnd.1 h
    · have hba' : (b == a) = false := beq_false_of_ne hba
      simp [List.erase, hba'] at h
      rcases h with rfl | h'
      · exact hba
      · exact ih hnd.2 h'

theorem nodup_erase {α : Type} [DecidableEq α] {a : α} {L : List α} (hnd : L.Nodup) :
    (L.erase a).Nodup := by
  induction L with
  | nil => simp
  | cons b tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba; simp [List.erase_cons_head]; exact hnd.2
    · have hba' : (b == a) = false := beq_false_of_ne hba
      simp [List.erase, hba', List.nodup_cons]
      exact ⟨fun hm => hnd.1 (mem_of_mem_erase hm), ih hnd.2⟩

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
        subst hxa; exact ha_not_tl hx
      · exact hmem x (List.mem_cons_of_mem a hx)
    have htl_inj : ∀ x ∈ tl, ∀ y ∈ tl, f x = f y → x = y :=
      fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    have hle := ih (L2.erase (f a)) htl_nd htl_mem htl_inj
    have her := length_erase_of_mem hfa_mem
    simp; omega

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
      subst hab; exact hnd.1 (by simp)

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

theorem list_inter_mem {n : Nat} (L : List (SetV n)) (hic : ∀ S ∈ L, ∀ T ∈ L, cap S T ∈ L) :
    ∀ (subL : List (SetV n)), (∀ S ∈ subL, S ∈ L) → subL ≠ [] →
      ∃ M ∈ L, (∀ S ∈ subL, sub M S) ∧ (∀ u : Fin n, (∀ S ∈ subL, S u = true) → M u = true) := by
  intro subL
  induction subL with
  | nil => intro _ hne; exact absurd rfl hne
  | cons S tl ih =>
    intro hsub _
    cases tl with
    | nil =>
      refine ⟨S, hsub S (by simp), ?_, ?_⟩
      · intro T hT; simp at hT; rw [hT]; exact sub_refl S
      · intro u hu; exact hu S (by simp)
    | cons T tl2 =>
      have htl_sub : ∀ X ∈ T :: tl2, X ∈ L := fun X hX => hsub X (List.mem_cons_of_mem S hX)
      rcases ih htl_sub (by simp) with ⟨M0, hM0_mem, hM0_lb, hM0_wit⟩
      refine ⟨cap S M0, hic S (hsub S (by simp)) M0 hM0_mem, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with hXS | hX'
        · rw [hXS]; exact cap_sub_left S M0
        · exact sub_trans (cap_sub_right S M0) (hM0_lb X hX')
      · intro u hu
        simp [cap, hu S (by simp), hM0_wit u (fun X hX => hu X (List.mem_cons_of_mem S hX))]

theorem exists_minimal_set {n : Nat} (L : List (SetV n)) (hne : L ≠ []) :
    ∃ A ∈ L, ∀ B ∈ L, ¬ ssub B A := by
  have haux : ∀ k : Nat, ∀ L : List (SetV n), L ≠ [] → (∃ A ∈ L, cardS A ≤ k) →
      ∃ A ∈ L, ∀ B ∈ L, ¬ ssub B A := by
    intro k
    induction k with
    | zero =>
      intro L _ ⟨A, hA, hc⟩
      refine ⟨A, hA, fun B _ hBA => ?_⟩
      have := cardS_lt_of_ssub hBA; omega
    | succ k ih =>
      intro L hne ⟨A, hA, hc⟩
      by_cases hex : ∃ B ∈ L, cardS B ≤ k
      · exact ih L hne hex
      · refine ⟨A, hA, fun B hB hBA => ?_⟩
        have hlt := cardS_lt_of_ssub hBA
        exact hex ⟨B, hB, by omega⟩
  cases L with
  | nil => exact absurd rfl hne
  | cons A tl => exact haux (cardS A) (A :: tl) (by simp) ⟨A, by simp, Nat.le_refl _⟩

theorem exists_max_val {α : Type} (L : List α) (hne : L ≠ []) (val : α → Nat) :
    ∃ a ∈ L, ∀ b ∈ L, val b ≤ val a := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨a, by simp, fun b hb => by simp at hb; rw [hb]; exact Nat.le_refl _⟩
    | cons b tl2 =>
      rcases ih (by simp) with ⟨m, hm, hmax⟩
      by_cases hle : val m ≤ val a
      · refine ⟨a, by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx') hle
      · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hmax x hx'

/-! ### 3. Chain Conditions, Counterexample Predicate, & Minimal Counterexample Extraction -/

def NoChain3 {n : Nat} (F : List (SetV n)) : Prop :=
  ∀ c1 c2 c3 : SetV n, c1 ∈ F → c2 ∈ F → c3 ∈ F → ssub c1 c2 → ssub c2 c3 → False

def NoChain4 {n : Nat} (F : List (SetV n)) : Prop :=
  ∀ c1 c2 c3 c4 : SetV n, c1 ∈ F → c2 ∈ F → c3 ∈ F → c4 ∈ F →
    ssub c1 c2 → ssub c2 c3 → ssub c3 c4 → False

def NoSixChain {n : Nat} (F : List (SetV n)) : Prop :=
  ∀ c1 c2 c3 c4 c5 c6 : SetV n,
    c1 ∈ F → c2 ∈ F → c3 ∈ F → c4 ∈ F → c5 ∈ F → c6 ∈ F →
    ssub c1 c2 → ssub c2 c3 → ssub c3 c4 → ssub c4 c5 → ssub c5 c6 → False

def NoSevenChain {n : Nat} (F : List (SetV n)) : Prop :=
  ∀ c1 c2 c3 c4 c5 c6 c7 : SetV n,
    c1 ∈ F → c2 ∈ F → c3 ∈ F → c4 ∈ F → c5 ∈ F → c6 ∈ F → c7 ∈ F →
    ssub c1 c2 → ssub c2 c3 → ssub c3 c4 → ssub c4 c5 → ssub c5 c6 → ssub c6 c7 → False

def freq {n : Nat} (F : List (SetV n)) (u : Fin n) : Nat :=
  (F.filter (fun A => A u)).length

def activeList {n : Nat} (F : List (SetV n)) : List (Fin n) :=
  (finList n).filter (fun u => F.any (fun A => A u))

def isActive {n : Nat} (F : List (SetV n)) (u : Fin n) : Prop :=
  ∃ A ∈ F, A u = true

theorem mem_activeList_iff {n : Nat} (F : List (SetV n)) (u : Fin n) :
    u ∈ activeList F ↔ isActive F u := by
  unfold activeList isActive
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩
    rw [List.any_eq_true] at h
    exact h
  · intro h
    refine ⟨mem_finList u, ?_⟩
    rw [List.any_eq_true]
    exact h

def IsH5Counterexample {n : Nat} (F : List (SetV n)) : Prop :=
  F.Nodup ∧ F ≠ [] ∧
  (∀ A ∈ F, ∃ u : Fin n, A u = true) ∧
  (∀ A ∈ F, ∀ B ∈ F, cup A B ∈ F) ∧
  NoSixChain F ∧
  (∀ u : Fin n, 2 * freq F u ≤ F.length)

def weight {n : Nat} (F : List (SetV n)) : Nat :=
  F.length * (n + 1) + (activeList F).length

theorem exists_minimal_counterexample {n : Nat} (F0 : List (SetV n))
    (h0 : IsH5Counterexample F0) :
    ∃ F : List (SetV n), IsH5Counterexample F ∧
      ∀ F' : List (SetV n), IsH5Counterexample F' → weight F ≤ weight F' := by
  have haux : ∀ k : Nat, (∃ F : List (SetV n), IsH5Counterexample F ∧ weight F ≤ k) →
      ∃ F : List (SetV n), IsH5Counterexample F ∧
        ∀ F' : List (SetV n), IsH5Counterexample F' → weight F ≤ weight F' := by
    intro k
    induction k with
    | zero =>
      intro ⟨F, hF, hw⟩
      refine ⟨F, hF, fun F' _ => by omega⟩
    | succ k ih =>
      intro ⟨F, hF, hw⟩
      by_cases hex : ∃ F' : List (SetV n), IsH5Counterexample F' ∧ weight F' ≤ k
      · exact ih hex
      · refine ⟨F, hF, fun F' hF' => ?_⟩
        apply Classical.byContradiction
        intro hgt
        exact hex ⟨F', hF', by omega⟩
  exact haux (weight F0) ⟨F0, h0, Nat.le_refl _⟩

theorem weight_lt_of_length_lt {n : Nat} (F1 F2 : List (SetV n))
    (hlt : F1.length < F2.length) : weight F1 < weight F2 := by
  unfold weight
  have hle : (activeList F1).length ≤ n := by
    have h1 := List.length_filter_le (fun u => F1.any (fun A => A u)) (finList n)
    rw [length_finList] at h1
    exact h1
  have : (F1.length + 1) * (n + 1) ≤ F2.length * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) hlt
  have hmul : (F1.length + 1) * (n + 1) = F1.length * (n + 1) + (n + 1) :=
    Nat.succ_mul F1.length (n + 1)
  omega

/-! ### 4. Minimal Counterexample Package (Tian Lemmas 2.1, 2.2, 2.3, 3.1, Thm 4.1, 5.2, Prop 7.2) -/

structure MinH5 (n : Nat) where
  F : List (SetV n)
  hCE : IsH5Counterexample F
  hMin : ∀ F' : List (SetV n), IsH5Counterexample F' → weight F ≤ weight F'

namespace MinH5

theorem nodup {n : Nat} (M : MinH5 n) : M.F.Nodup := M.hCE.1
theorem nonempty {n : Nat} (M : MinH5 n) : M.F ≠ [] := M.hCE.2.1
theorem no_empty {n : Nat} (M : MinH5 n) : ∀ A ∈ M.F, ∃ u : Fin n, A u = true := M.hCE.2.2.1
theorem uc {n : Nat} (M : MinH5 n) : ∀ A ∈ M.F, ∀ B ∈ M.F, cup A B ∈ M.F := M.hCE.2.2.2.1
theorem no6 {n : Nat} (M : MinH5 n) : NoSixChain M.F := M.hCE.2.2.2.2.1
theorem max_freq_raw {n : Nat} (M : MinH5 n) : ∀ u : Fin n, 2 * freq M.F u ≤ M.F.length :=
  M.hCE.2.2.2.2.2

/-- Lemma 2.1: Separating property on active coordinates. -/
theorem separating {n : Nat} (M : MinH5 n) {u v : Fin n}
    (hu : isActive M.F u) (hv : isActive M.F v) (hne : u ≠ v) :
    ∃ A ∈ M.F, A u ≠ A v := by
  apply Classical.byContradiction
  intro hsame
  have heq : ∀ A ∈ M.F, A u = A v := by
    intro A hA
    apply Classical.byContradiction
    intro hneA; exact hsame ⟨A, hA, hneA⟩
  let F' := M.F.map (fun A => eraseBit A v)
  have hinj : ∀ A ∈ M.F, ∀ B ∈ M.F, eraseBit A v = eraseBit B v → A = B := by
    intro A hA B hB he
    funext w
    by_cases hwv : w = v
    · subst hwv
      have huA := heq A hA
      have huB := heq B hB
      have hwu := congrFun he u
      simp [eraseBit, hne] at hwu
      rw [← huA, ← huB, hwu]
    · have hww := congrFun he w
      have hne' : (w == v) = false := beq_false_of_ne hwv
      simpa [eraseBit, hne'] using hww
  have hF'_nd : F'.Nodup := by
    have hgen : ∀ (L : List (SetV n)), L.Nodup →
        (∀ A ∈ L, ∀ B ∈ L, eraseBit A v = eraseBit B v → A = B) →
        (L.map (fun A => eraseBit A v)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons A tl ih =>
        intro hnd hi
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun X hX Y hY h => hi X (List.mem_cons_of_mem A hX) Y (List.mem_cons_of_mem A hY) h)⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨B, hB, hBA⟩
        have := hi B (List.mem_cons_of_mem A hB) A (List.mem_cons_self A tl) hBA
        subst this; exact hnd.1 hB
    exact hgen M.F M.nodup hinj
  have hF'_ne : F' ≠ [] := by
    cases h : M.F with
    | nil => exact absurd h M.nonempty
    | cons _ _ => simp [F', h]
  have hF'_nonempty : ∀ S ∈ F', ∃ w : Fin n, S w = true := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨A, hA, rfl⟩
    rcases M.no_empty A hA with ⟨w, hw⟩
    by_cases hwv : w = v
    · subst hwv
      refine ⟨u, ?_⟩
      simp [eraseBit, hne, heq A hA, hw]
    · refine ⟨w, ?_⟩
      have hne' : (w == v) = false := beq_false_of_ne hwv
      simp [eraseBit, hne', hw]
  have hF'_uc : ∀ S ∈ F', ∀ T ∈ F', cup S T ∈ F' := by
    intro S hS T hT
    rcases List.mem_map.mp hS with ⟨A, hA, rfl⟩
    rcases List.mem_map.mp hT with ⟨B, hB, rfl⟩
    have he : cup (eraseBit A v) (eraseBit B v) = eraseBit (cup A B) v := by
      funext w
      by_cases hwv : w = v
      · subst hwv; simp [cup, eraseBit]
      · have hne' : (w == v) = false := beq_false_of_ne hwv
        simp [cup, eraseBit, hne']
    rw [he]
    exact List.mem_map_of_mem _ (M.uc A hA B hB)
  have hsub_lift : ∀ A ∈ M.F, ∀ B ∈ M.F, ssub (eraseBit A v) (eraseBit B v) → ssub A B := by
    intro A hA B hB hlt
    refine ⟨?_, fun hEq => hlt.2 (by rw [hEq])⟩
    intro w hwA
    by_cases hwv : w = v
    · rw [hwv] at hwA ⊢
      have huA : A u = true := by rw [heq A hA]; exact hwA
      have huB : eraseBit B v u = true := hlt.1 u (by simp [eraseBit, hne, huA])
      simp [eraseBit, hne] at huB
      rw [← heq B hB]; exact huB
    · have hne' : (w == v) = false := beq_false_of_ne hwv
      have hwB := hlt.1 w (by simp [eraseBit, hne', hwA])
      simpa [eraseBit, hne'] using hwB
  have hF'_no6 : NoSixChain F' := by
    intro c1 c2 c3 c4 c5 c6 h1 h2 h3 h4 h5 h6 l12 l23 l34 l45 l56
    rcases List.mem_map.mp h1 with ⟨A1, hA1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨A2, hA2, rfl⟩
    rcases List.mem_map.mp h3 with ⟨A3, hA3, rfl⟩
    rcases List.mem_map.mp h4 with ⟨A4, hA4, rfl⟩
    rcases List.mem_map.mp h5 with ⟨A5, hA5, rfl⟩
    rcases List.mem_map.mp h6 with ⟨A6, hA6, rfl⟩
    exact M.no6 A1 A2 A3 A4 A5 A6 hA1 hA2 hA3 hA4 hA5 hA6
      (hsub_lift A1 hA1 A2 hA2 l12) (hsub_lift A2 hA2 A3 hA3 l23)
      (hsub_lift A3 hA3 A4 hA4 l34) (hsub_lift A4 hA4 A5 hA5 l45)
      (hsub_lift A5 hA5 A6 hA6 l56)
  have hF'_freq : ∀ w : Fin n, 2 * freq F' w ≤ F'.length := by
    intro w
    have hlen : F'.length = M.F.length := List.length_map _ _
    rw [hlen]
    by_cases hwv : w = v
    · rw [hwv]
      have hz : freq F' v = 0 := by
        unfold freq F'
        have hnil : (M.F.map (fun A => eraseBit A v)).filter (fun S => S v) = [] := by
          induction M.F with
          | nil => rfl
          | cons A tl ih => simp [List.filter, eraseBit, ih]
        rw [hnil]; rfl
      rw [hz]; omega
    · have hfeq : freq F' w = freq M.F w := by
        unfold freq F'
        have hne' : (w == v) = false := beq_false_of_ne hwv
        induction M.F with
        | nil => rfl
        | cons A tl ih => cases hAw : A w <;> simp [List.filter, eraseBit, hne', hAw, ih]
      rw [hfeq]; exact M.max_freq_raw w
  have hCE' : IsH5Counterexample F' := ⟨hF'_nd, hF'_ne, hF'_nonempty, hF'_uc, hF'_no6, hF'_freq⟩
  have hmin := M.hMin F' hCE'
  have hlen : F'.length = M.F.length := List.length_map _ _
  have hact_lt : (activeList F').length < (activeList M.F).length := by
    unfold activeList
    refine length_filter_lt_of_mono_witness (finList n)
      (fun w => F'.any (fun A => A w)) (fun w => M.F.any (fun A => A w)) ?_ v (mem_finList v) ?_ ?_
    · intro w _ hw
      rw [List.any_eq_true] at hw ⊢
      rcases hw with ⟨S, hS, hSw⟩
      rcases List.mem_map.mp hS with ⟨A, hA, rfl⟩
      by_cases hwv : w = v
      · rw [hwv] at hSw; simp [eraseBit] at hSw
      · have hne' : (w == v) = false := beq_false_of_ne hwv
        simp [eraseBit, hne'] at hSw
        exact ⟨A, hA, hSw⟩
    · cases h : F'.any (fun S => S v)
      · exact h
      · exfalso
        rw [List.any_eq_true] at h
        rcases h with ⟨S, hS, hSv⟩
        rcases List.mem_map.mp hS with ⟨A, _, rfl⟩
        simp [eraseBit] at hSv
    · rw [List.any_eq_true]; exact hv
  unfold weight at hmin
  rw [hlen] at hmin
  omega

/-- Deleting a join-irreducible (in particular, inclusion-minimal) member preserves union-closure. -/
def isJoinIrred {n : Nat} (F : List (SetV n)) (B : SetV n) : Prop :=
  B ∈ F ∧ ∀ A1 ∈ F, ∀ A2 ∈ F, cup A1 A2 = B → A1 = B ∨ A2 = B

theorem erase_joinIrred_uc {n : Nat} (F : List (SetV n)) (hnd : F.Nodup)
    (huc : ∀ A ∈ F, ∀ B ∈ F, cup A B ∈ F)
    {J : SetV n} (hJ : isJoinIrred F J) :
    ∀ A ∈ F.erase J, ∀ B ∈ F.erase J, cup A B ∈ F.erase J := by
  intro A hA B hB
  apply mem_erase_of_ne
  · intro heq
    rcases hJ.2 A (mem_of_mem_erase hA) B (mem_of_mem_erase hB) heq with rfl | rfl
    · exact ne_of_mem_erase_nodup hnd hA rfl
    · exact ne_of_mem_erase_nodup hnd hB rfl
  · exact huc A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)

theorem erase_list_joinIrred_uc {n : Nat} (F : List (SetV n)) (hnd : F.Nodup)
    (huc : ∀ A ∈ F, ∀ B ∈ F, cup A B ∈ F)
    (del : List (SetV n)) (hdel : ∀ J ∈ del, isJoinIrred F J) :
    ∀ A ∈ F.filter (fun X => !del.elem X), ∀ B ∈ F.filter (fun X => !del.elem X),
      cup A B ∈ F.filter (fun X => !del.elem X) := by
  intro A hA B hB
  rw [List.mem_filter] at hA hB ⊢
  refine ⟨huc A hA.1 B hB.1, ?_⟩
  cases he : del.elem (cup A B)
  · rfl
  · exfalso
    have hmem : cup A B ∈ del := List.elem_iff.mp he
    rcases (hdel (cup A B) hmem).2 A hA.1 B hB.1 rfl with h1 | h2
    · rw [h1] at hA; simp [List.elem_iff] at hA; exact hA.2 hmem
    · rw [h2] at hB; simp [List.elem_iff] at hB; exact hB.2 hmem

theorem filter_sub_no6 {n : Nat} {F G : List (SetV n)} (hsub : ∀ A ∈ G, A ∈ F) (h6 : NoSixChain F) :
    NoSixChain G :=
  fun c1 c2 c3 c4 c5 c6 h1 h2 h3 h4 h5 h6' =>
    h6 c1 c2 c3 c4 c5 c6 (hsub c1 h1) (hsub c2 h2) (hsub c3 h3) (hsub c4 h4) (hsub c5 h5) (hsub c6 h6')

/-- Any strictly smaller nonempty UC subfamily of `M.F` has a strict-majority element! -/
theorem smaller_subfamily_has_majority {n : Nat} (M : MinH5 n) (G : List (SetV n))
    (hnd : G.Nodup) (hne : G ≠ []) (hsub : ∀ A ∈ G, A ∈ M.F)
    (huc : ∀ A ∈ G, ∀ B ∈ G, cup A B ∈ G) (hlt : G.length < M.F.length) :
    ∃ u : Fin n, G.length < 2 * freq G u := by
  apply Classical.byContradiction
  intro hno
  have hle : ∀ u : Fin n, 2 * freq G u ≤ G.length := by
    intro u; apply Classical.byContradiction; intro hgt; exact hno ⟨u, by omega⟩
  have hCE : IsH5Counterexample G :=
    ⟨hnd, hne, fun A hA => M.no_empty A (hsub A hA), huc, filter_sub_no6 hsub M.no6, hle⟩
  have hmin := M.hMin G hCE
  have hwlt := weight_lt_of_length_lt G M.F hlt
  omega

/-- Deleting a single member from a family changes `freq u` by 1 if `A u`, else 0. -/
theorem freq_erase {n : Nat} (F : List (SetV n)) (hnd : F.Nodup) {A : SetV n} (hA : A ∈ F) (u : Fin n) :
    freq (F.erase A) u + (if A u then 1 else 0) = freq F u := by
  unfold freq
  induction F with
  | nil => contradiction
  | cons B tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hBA : B = A
    · subst hBA
      simp [List.erase_cons_head, List.filter]
      cases hAu : B u <;> simp [hAu] <;> omega
    · have hBA' : (B == A) = false := beq_false_of_ne hBA
      have hAtl : A ∈ tl := by
        rcases List.mem_cons.mp hA with rfl | h'
        · exact absurd rfl hBA
        · exact h'
      have ih' := ih hnd.2 hAtl
      simp [List.erase, hBA', List.filter]
      cases hBu : B u <;> simp [hBu] <;> omega

theorem len_ge_four {n : Nat} (M : MinH5 n) : 4 ≤ M.F.length := by
  have by_contra_len : M.F.length < 4 → False := by
    intro hlt
    cases h : M.F with
    | nil => exact M.nonempty h
    | cons A tl =>
      cases tl with
      | nil =>
        rcases M.no_empty A (by rw [h]; simp) with ⟨u, hu⟩
        have hm := M.max_freq_raw u
        unfold freq at hm; rw [h] at hm; simp [List.filter, hu] at hm
      | cons B tl2 =>
        cases tl2 with
        | nil =>
          have hAB : cup A B ∈ M.F := M.uc A (by rw [h]; simp) B (by rw [h]; simp)
          rw [h] at hAB
          simp at hAB
          rcases hAB with h1 | h2
          · -- cup A B = A => B ⊆ A
            rcases M.no_empty B (by rw [h]; simp) with ⟨u, huB⟩
            have huA : A u = true := by rw [← h1]; simp [cup, huB]
            have hm := M.max_freq_raw u
            unfold freq at hm; rw [h] at hm; simp [List.filter, huA, huB] at hm
          · rcases M.no_empty A (by rw [h]; simp) with ⟨u, huA⟩
            have huB : B u = true := by rw [← h2]; simp [cup, huA]
            have hm := M.max_freq_raw u
            unfold freq at hm; rw [h] at hm; simp [List.filter, huA, huB] at hm
        | cons C tl3 =>
          cases tl3 with
          | nil =>
            -- |F| = 3: delete minimal member -> |F'| = 2 -> majority >= 2 > 3/2!
            rcases exists_minimal_set M.F M.nonempty with ⟨A0, hA0, hA0_min⟩
            have hJI : isJoinIrred M.F A0 := by
              refine ⟨hA0, fun X hX Y hY hXY => ?_⟩
              by_cases hXA : X = A0
              · exact Or.inl hXA
              · exfalso; exact hA0_min X hX ⟨by rw [← hXY]; exact sub_cup_left X Y, hXA⟩
            let G := M.F.erase A0
            have hG_len : G.length + 1 = M.F.length := length_erase_of_mem hA0
            have hG_ne : G ≠ [] := by intro he; rw [he] at hG_len; rw [h] at hG_len; simp at hG_len
            rcases M.smaller_subfamily_has_majority G (nodup_erase M.nodup) hG_ne
              (fun X hX => mem_of_mem_erase hX) (erase_joinIrred_uc M.F M.nodup M.uc hJI) (by omega) with ⟨u, hu⟩
            have hfe := freq_erase M.F M.nodup hA0 u
            have hm := M.max_freq_raw u
            have h3len : M.F.length = 3 := by rw [h]; rfl
            dsimp only [G] at hu hG_len
            cases hA0u : A0 u <;> simp [hA0u] at hfe <;> omega
          | cons _ _ => rw [h] at hlt; simp at hlt; omega
  apply Classical.byContradiction
  intro hge
  exact by_contra_len (by omega)

/-- Lemma 2.2(a): Even cardinality `|F| = 2 * t` with `t ≥ 2`. -/
theorem even_card {n : Nat} (M : MinH5 n) : M.F.length % 2 = 0 := by
  apply Classical.byContradiction
  intro hodd
  rcases exists_minimal_set M.F M.nonempty with ⟨A0, hA0, hA0_min⟩
  have hJI : isJoinIrred M.F A0 := by
    refine ⟨hA0, fun X hX Y hY hXY => ?_⟩
    by_cases hXA : X = A0
    · exact Or.inl hXA
    · exfalso; exact hA0_min X hX ⟨by rw [← hXY]; exact sub_cup_left X Y, hXA⟩
  let G := M.F.erase A0
  have hG_len : G.length + 1 = M.F.length := length_erase_of_mem hA0
  have h4 := M.len_ge_four
  have hG_ne : G ≠ [] := by intro he; rw [he] at hG_len; simp at hG_len; omega
  rcases M.smaller_subfamily_has_majority G (nodup_erase M.nodup) hG_ne
    (fun X hX => mem_of_mem_erase hX) (erase_joinIrred_uc M.F M.nodup M.uc hJI) (by omega) with ⟨u, hu⟩
  have hfe := freq_erase M.F M.nodup hA0 u
  have hm := M.max_freq_raw u
  dsimp only [G] at hu hG_len
  cases hA0u : A0 u <;> simp [hA0u] at hfe <;> omega

def halfN {n : Nat} (M : MinH5 n) : Nat := M.F.length / 2

theorem card_eq_two_t {n : Nat} (M : MinH5 n) : M.F.length = 2 * M.halfN := by
  unfold halfN; have := M.even_card; omega

theorem halfN_ge_two {n : Nat} (M : MinH5 n) : 2 ≤ M.halfN := by
  have := M.len_ge_four; have := M.card_eq_two_t; omega

theorem freq_le_t {n : Nat} (M : MinH5 n) (u : Fin n) : freq M.F u ≤ M.halfN := by
  have := M.max_freq_raw u; have := M.card_eq_two_t; omega

def isCrit {n : Nat} (M : MinH5 n) (x : Fin n) : Prop := freq M.F x = M.halfN

theorem crit_active {n : Nat} (M : MinH5 n) {x : Fin n} (hx : M.isCrit x) : isActive M.F x := by
  unfold isCrit freq at hx
  have h2 := M.halfN_ge_two
  cases h : M.F.filter (fun A => A x) with
  | nil => rw [h] at hx; simp at hx; omega
  | cons A tl =>
    have hmem : A ∈ M.F.filter (fun S => S x) := by rw [h]; simp
    rw [List.mem_filter] at hmem
    exact ⟨A, hmem.1, hmem.2⟩

/-- Full universe set `U = ⋃ F ∈ F`. -/
def Uset {n : Nat} (M : MinH5 n) : SetV n :=
  fun u => M.F.any (fun A => A u)

theorem Uset_mem {n : Nat} (M : MinH5 n) : M.Uset ∈ M.F := by
  rcases list_union_mem M.F M.uc M.F (fun _ h => h) M.nonempty with ⟨U0, hU0, hUb, hUw⟩
  have heq : U0 = M.Uset := by
    funext u
    unfold Uset
    cases h : U0 u
    · symm
      cases ha : M.F.any (fun A => A u)
      · rfl
      · rw [List.any_eq_true] at ha
        rcases ha with ⟨A, hA, hAu⟩
        have := hUb A hA u hAu
        rw [h] at this; contradiction
    · symm; rw [List.any_eq_true]
      exact hUw u h
  rw [← heq]; exact hU0

theorem sub_Uset {n : Nat} (M : MinH5 n) {A : SetV n} (hA : A ∈ M.F) : sub A M.Uset := by
  intro u hu; unfold Uset; rw [List.any_eq_true]; exact ⟨A, hA, hu⟩

theorem Uset_eq_true_iff {n : Nat} (M : MinH5 n) (u : Fin n) : M.Uset u = true ↔ isActive M.F u := by
  unfold Uset isActive; exact List.any_eq_true

/-- Lemma 2.3: Maximal avoiding sets `C_a` for every active `a`. -/
theorem exists_avoiding_set {n : Nat} (M : MinH5 n) (a : Fin n) :
    ∃ Ca ∈ M.F, Ca a = false ∧ (∀ A ∈ M.F, A a = false → sub A Ca) ∧
      (∀ u : Fin n, Ca u = true → ∃ A ∈ M.F, A a = false ∧ A u = true) := by
  let av := M.F.filter (fun A => !A a)
  have hav_ne : av ≠ [] := by
    intro hnil
    have hsp := length_filter_split M.F (fun A => A a)
    have h0 : av.length = 0 := by rw [hnil]; rfl
    unfold av at h0
    have hlt := M.freq_le_t a
    have h2t := M.card_eq_two_t
    have h2 := M.halfN_ge_two
    unfold freq at hlt; omega
  rcases list_union_mem M.F M.uc av (fun A hA => (List.mem_filter.mp hA).1) hav_ne with
    ⟨Ca, hCa_mem, hCa_ub, hCa_wit⟩
  have hCa_a : Ca a = false := by
    cases h : Ca a
    · rfl
    · rcases hCa_wit a h with ⟨A, hA, hAa⟩
      have hA' := (List.mem_filter.mp hA).2; simp [hAa] at hA'
  refine ⟨Ca, hCa_mem, hCa_a, ?_, ?_⟩
  · intro A hA hAa; exact hCa_ub A (List.mem_filter.mpr ⟨hA, by simp [hAa]⟩)
  · intro u hu
    rcases hCa_wit u hu with ⟨A, hA, hAu⟩
    rw [List.mem_filter] at hA
    exact ⟨A, hA.1, by simpa using hA.2, hAu⟩

noncomputable def avoidSet {n : Nat} (M : MinH5 n) (a : Fin n) : SetV n :=
  Classical.choose (M.exists_avoiding_set a)

theorem avoidSet_mem {n : Nat} (M : MinH5 n) (a : Fin n) : M.avoidSet a ∈ M.F :=
  (Classical.choose_spec (M.exists_avoiding_set a)).1

theorem avoidSet_self {n : Nat} (M : MinH5 n) (a : Fin n) : M.avoidSet a a = false :=
  (Classical.choose_spec (M.exists_avoiding_set a)).2.1

theorem avoidSet_ub {n : Nat} (M : MinH5 n) (a : Fin n) {A : SetV n} (hA : A ∈ M.F) (hAa : A a = false) :
    sub A (M.avoidSet a) :=
  (Classical.choose_spec (M.exists_avoiding_set a)).2.2.1 A hA hAa

theorem avoidSet_wit {n : Nat} (M : MinH5 n) (a : Fin n) {u : Fin n} (hu : M.avoidSet a u = true) :
    ∃ A ∈ M.F, A a = false ∧ A u = true :=
  (Classical.choose_spec (M.exists_avoiding_set a)).2.2.2 u hu

theorem avoidSet_ne {n : Nat} (M : MinH5 n) {a b : Fin n}
    (ha : isActive M.F a) (hb : isActive M.F b) (hne : a ≠ b) :
    M.avoidSet a ≠ M.avoidSet b := by
  intro heq
  rcases M.separating ha hb hne with ⟨A, hA, hneA⟩
  cases hAa : A a <;> cases hAb : A b
  · exact hneA (hAa.trans hAb.symm)
  · have := M.avoidSet_ub a hA hAa b hAb; rw [heq, M.avoidSet_self b] at this; contradiction
  · have := M.avoidSet_ub b hA hAb a hAa; rw [← heq, M.avoidSet_self a] at this; contradiction
  · exact hneA (hAa.trans hAb.symm)

theorem avoidSet_ne_Uset {n : Nat} (M : MinH5 n) {a : Fin n} (ha : isActive M.F a) :
    M.avoidSet a ≠ M.Uset := by
  intro heq
  have h1 := M.avoidSet_self a
  have h2 := (M.Uset_eq_true_iff a).mpr ha
  rw [heq, h2] at h1; contradiction

theorem crit_mem_avoidSet {n : Nat} (M : MinH5 n) {x a : Fin n}
    (hx : M.isCrit x) (ha : isActive M.F a) (hne : a ≠ x) :
    M.avoidSet a x = true := by
  cases h : M.avoidSet a x
  · exfalso
    have himp : ∀ A ∈ M.F, A x = true → A a = true := by
      intro A hA hAx
      cases hAa : A a
      · have := M.avoidSet_ub a hA hAa x hAx; rw [h] at this; contradiction
      · rfl
    rcases M.separating (M.crit_active hx) ha (Ne.symm hne) with ⟨W, hW, hWne⟩
    cases hWx : W x <;> cases hWa : W a
    · exact hWne (hWx.trans hWa.symm)
    · have hlt : freq M.F x < freq M.F a :=
        length_filter_lt_of_mono_witness M.F _ _ himp W hW hWx hWa
      have hmax := M.freq_le_t a
      unfold isCrit at hx; omega
    · have := himp W hW hWx; rw [hWa] at this; contradiction
    · exact hWne (hWx.trans hWa.symm)
  · rfl

/-- Lemma 3.1: Height-2 union-closed family on active subset has `|G| ≤ |T| + 1`. -/
theorem height2_card_le {n : Nat} (G : List (SetV n)) (hnd : G.Nodup) (hne : G ≠ [])
    (huc : ∀ A ∈ G, ∀ B ∈ G, cup A B ∈ G) (h2 : NoChain3 G) :
    ∃ T ∈ G, (∀ A ∈ G, sub A T) ∧ G.length ≤ cardS T + 1 := by
  rcases list_union_mem G huc G (fun _ h => h) hne with ⟨T, hT, hTub, _⟩
  refine ⟨T, hT, hTub, ?_⟩
  have hdisj : ∀ A ∈ G, A ≠ T → ∀ B ∈ G, B ≠ T → ∀ u : Fin n,
      T u = true → A u = false → B u = false → A = B := by
    intro A hA hAne B hB hBne u hTu hAu hBu
    apply Classical.byContradiction
    intro hAB
    let Uab := cup A B
    have hUmem : Uab ∈ G := huc A hA B hB
    have hUlt : ssub Uab T := ssub_of_sub_witness (hTub Uab hUmem) u (by simp [Uab, cup, hAu, hBu]) hTu
    by_cases hAU : A = Uab
    · exact h2 B A T hB hA hT ⟨by rw [hAU]; exact sub_cup_right A B, Ne.symm hAB⟩ (by rw [hAU]; exact hUlt)
    · exact h2 A Uab T hA hUmem hT ⟨sub_cup_left A B, hAU⟩ hUlt
  let propG := G.filter (fun A => !(A == T))
  have hsp := length_filter_and_split G (fun _ => true) (fun A => A == T)
  have hTcnt : (G.filter (fun A => A == T)).length = 1 := by
    have hge : 1 ≤ (G.filter (fun A => A == T)).length := by
      have hm : T ∈ G.filter (fun A => A == T) := List.mem_filter.mpr ⟨hT, beq_self_eq_true T⟩
      cases h : G.filter (fun A => A == T) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
    have hle : (G.filter (fun A => A == T)).length ≤ 1 := by
      apply nodup_le_one_of_eq _ (hnd.filter _)
      intro X hX Y hY; rw [List.mem_filter] at hX hY; exact (eq_of_beq hX.2).trans (eq_of_beq hY.2).symm
    omega
  have hplen : propG.length + 1 = G.length := by
    unfold propG
    have h1 : G.filter (fun A => true && (A == T)) = G.filter (fun A => A == T) := by simp
    have h2' : G.filter (fun A => true && !(A == T)) = G.filter (fun A => !(A == T)) := by simp
    rw [h1, h2', filter_const_true] at hsp; omega
  by_cases hp_nil : propG = []
  · rw [hp_nil] at hplen; simp at hplen; omega
  · have hex : ∀ A ∈ propG, ∃ u ∈ (finList n).filter (fun u => T u), A u = false := by
      intro A hA
      rw [List.mem_filter] at hA
      have hAne : A ≠ T := by intro h; subst h; simp at hA
      rcases ssub_exists_witness ⟨hTub A hA.1, hAne⟩ with ⟨u, hAu, hTu⟩
      exact ⟨u, List.mem_filter.mpr ⟨mem_finList u, hTu⟩, hAu⟩
    have hdef : ∃ u0 : Fin n, True := by
      cases hp : propG with
      | nil => exact absurd hp hp_nil
      | cons A0 _ =>
        rcases hex A0 (by rw [hp]; simp) with ⟨u0, _, _⟩
        exact ⟨u0, trivial⟩
    rcases hdef with ⟨u0, _⟩
    let g : SetV n → Fin n := fun A =>
      if h : A ∈ propG then Classical.choose (hex A h) else u0
    have hg_mem : ∀ A ∈ propG, g A ∈ (finList n).filter (fun u => T u) := by
      intro A hA
      have hgA : g A = Classical.choose (hex A hA) := dif_pos hA
      rw [hgA]
      exact (Classical.choose_spec (hex A hA)).1
    have hg_inj : ∀ A ∈ propG, ∀ B ∈ propG, g A = g B → A = B := by
      intro A hA B hB heq
      have hgA : g A = Classical.choose (hex A hA) := dif_pos hA
      have hgB : g B = Classical.choose (hex B hB) := dif_pos hB
      rw [hgA, hgB] at heq
      have hsA := Classical.choose_spec (hex A hA)
      have hsB := Classical.choose_spec (hex B hB)
      have hTu : T (Classical.choose (hex A hA)) = true := (List.mem_filter.mp hsA.1).2
      have hBu : B (Classical.choose (hex A hA)) = false := by rw [heq]; exact hsB.2
      rw [List.mem_filter] at hA hB
      have hAne : A ≠ T := by intro h; subst h; simp at hA
      have hBne : B ≠ T := by intro h; subst h; simp at hB
      exact hdisj A hA.1 hAne B hB.1 hBne _ hTu hsA.2 hBu
    have hle := nodup_length_le_of_inj propG ((finList n).filter (fun u => T u))
      (hnd.filter _) g hg_mem hg_inj
    unfold cardS
    omega

/-- Double-avoidance fiber `G_{xy}` and critical-pair parity `|G_{xy}| = N_{11} ≥ |U| - 1` (Lemma 2.7). -/
def Gxy {n : Nat} (M : MinH5 n) (x y : Fin n) : List (SetV n) :=
  M.F.filter (fun A => !A x && !A y)

theorem Gxy_nodup {n : Nat} (M : MinH5 n) (x y : Fin n) : (M.Gxy x y).Nodup :=
  M.nodup.filter _

theorem Gxy_uc {n : Nat} (M : MinH5 n) (x y : Fin n) :
    ∀ A ∈ M.Gxy x y, ∀ B ∈ M.Gxy x y, cup A B ∈ M.Gxy x y := by
  intro A hA B hB
  unfold Gxy at hA hB ⊢
  rw [List.mem_filter] at hA hB ⊢
  refine ⟨M.uc A hA.1 B hB.1, ?_⟩
  simp [cup] at hA hB ⊢
  exact ⟨⟨hA.2.1, hB.2.1⟩, ⟨hA.2.2, hB.2.2⟩⟩

theorem Gxy_eq_N11 {n : Nat} (M : MinH5 n) {x y : Fin n} (hx : M.isCrit x) (hy : M.isCrit y) :
    (M.Gxy x y).length = (M.F.filter (fun A => A x && A y)).length := by
  unfold Gxy
  have hgen : ∀ (L : List (SetV n)),
      (L.filter (fun A => !A x && !A y)).length +
      (L.filter (fun A => A x)).length + (L.filter (fun A => A y)).length =
      L.length + (L.filter (fun A => A x && A y)).length := by
    intro L
    induction L with
    | nil => simp
    | cons A tl ih =>
      cases hAx : A x <;> cases hAy : A y <;> simp [List.filter, hAx, hAy] <;> omega
  have h := hgen M.F
  have h2t := M.card_eq_two_t
  unfold isCrit freq at hx hy
  omega

theorem Gxy_ge_n_sub_one {n : Nat} (M : MinH5 n) {x y : Fin n}
    (hx : M.isCrit x) (hy : M.isCrit y) (hne : x ≠ y) :
    (activeList M.F).length ≤ (M.Gxy x y).length + 1 := by
  rw [M.Gxy_eq_N11 hx hy]
  -- Inject `U \ {x, y}` via `avoidSet`, plus `Uset` itself, into `N11`!
  let rest := (activeList M.F).filter (fun a => !(a == x) && !(a == y))
  have hrest_len : rest.length + 2 = (activeList M.F).length := by
    have hsp1 := length_filter_split (activeList M.F) (fun a => a == x)
    have hx_mem : x ∈ activeList M.F := (mem_activeList_iff M.F x).mpr (M.crit_active hx)
    have hy_mem : y ∈ activeList M.F := (mem_activeList_iff M.F y).mpr (M.crit_active hy)
    have hndU : (activeList M.F).Nodup := (nodup_finList n).filter _
    have hx1 : ((activeList M.F).filter (fun a => a == x)).length = 1 := by
      have hge : 1 ≤ ((activeList M.F).filter (fun a => a == x)).length := by
        have hm : x ∈ (activeList M.F).filter (fun a => a == x) := List.mem_filter.mpr ⟨hx_mem, beq_self_eq_true x⟩
        cases h : (activeList M.F).filter (fun a => a == x) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
      have hle : ((activeList M.F).filter (fun a => a == x)).length ≤ 1 := by
        apply nodup_le_one_of_eq _ (hndU.filter _)
        intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
      omega
    have hsp2 := length_filter_and_split (activeList M.F) (fun a => !(a == x)) (fun a => a == y)
    have hy1 : ((activeList M.F).filter (fun a => !(a == x) && (a == y))).length = 1 := by
      have hge : 1 ≤ ((activeList M.F).filter (fun a => !(a == x) && (a == y))).length := by
        have hm : y ∈ (activeList M.F).filter (fun a => !(a == x) && (a == y)) :=
          List.mem_filter.mpr ⟨hy_mem, by simp [Ne.symm hne]⟩
        cases h : (activeList M.F).filter (fun a => !(a == x) && (a == y)) with
        | nil => rw [h] at hm; simp at hm | cons _ _ => simp
      have hle : ((activeList M.F).filter (fun a => !(a == x) && (a == y))).length ≤ 1 := by
        apply nodup_le_one_of_eq _ (hndU.filter _)
        intro a ha b hb; rw [List.mem_filter] at ha hb
        exact (eq_of_beq (Bool.and_eq_true_iff.mp ha.2).2).trans (eq_of_beq (Bool.and_eq_true_iff.mp hb.2).2).symm
      omega
    unfold rest; omega
  let N11 := M.F.filter (fun A => A x && A y)
  let N11_noU := N11.filter (fun A => !(A == M.Uset))
  have hU_mem : M.Uset ∈ N11 := by
    unfold N11; rw [List.mem_filter]
    exact ⟨M.Uset_mem, by simp [(M.Uset_eq_true_iff x).mpr (M.crit_active hx), (M.Uset_eq_true_iff y).mpr (M.crit_active hy)]⟩
  have hN11_sp := length_filter_split N11 (fun A => A == M.Uset)
  have hU1 : (N11.filter (fun A => A == M.Uset)).length = 1 := by
    have hge : 1 ≤ (N11.filter (fun A => A == M.Uset)).length := by
      have hm : M.Uset ∈ N11.filter (fun A => A == M.Uset) := List.mem_filter.mpr ⟨hU_mem, beq_self_eq_true _⟩
      cases h : N11.filter (fun A => A == M.Uset) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
    have hle : (N11.filter (fun A => A == M.Uset)).length ≤ 1 := by
      apply nodup_le_one_of_eq _ ((M.nodup.filter _).filter _)
      intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
    omega
  have hmem : ∀ a ∈ rest, M.avoidSet a ∈ N11_noU := by
    intro a ha
    unfold rest at ha; rw [List.mem_filter] at ha
    have ha_act : isActive M.F a := (mem_activeList_iff M.F a).mp ha.1
    have hax : a ≠ x := by simp at ha; exact ha.2.1
    have hay : a ≠ y := by simp at ha; exact ha.2.2
    unfold N11_noU N11
    rw [List.mem_filter, List.mem_filter]
    refine ⟨⟨M.avoidSet_mem a, ?_⟩, ?_⟩
    · simp [M.crit_mem_avoidSet hx ha_act hax, M.crit_mem_avoidSet hy ha_act hay]
    · simp [M.avoidSet_ne_Uset ha_act]
  have hinj : ∀ a ∈ rest, ∀ b ∈ rest, M.avoidSet a = M.avoidSet b → a = b := by
    intro a ha b hb heq
    apply Classical.byContradiction
    intro hab
    unfold rest at ha hb; rw [List.mem_filter] at ha hb
    exact M.avoidSet_ne ((mem_activeList_iff M.F a).mp ha.1) ((mem_activeList_iff M.F b).mp hb.1) hab heq
  have hle := nodup_length_le_of_inj rest N11_noU (((nodup_finList n).filter _).filter _) M.avoidSet hmem hinj
  unfold N11_noU N11 at hle hN11_sp hU1
  omega

/-- Helper: Deleting two distinct join-irreducibles gives a smaller nonempty UC family with majority ≥ t. -/
theorem exists_crit_avoiding_two_ji {n : Nat} (M : MinH5 n) {J1 J2 : SetV n}
    (hJ1 : isJoinIrred M.F J1) (hJ2 : isJoinIrred M.F J2) (hne : J1 ≠ J2) :
    ∃ z : Fin n, M.isCrit z ∧ J1 z = false ∧ J2 z = false := by
  let G := (M.F.erase J1).erase J2
  have hJ2_in : J2 ∈ M.F.erase J1 := mem_erase_of_ne (Ne.symm hne) hJ2.1
  have hl1 : (M.F.erase J1).length + 1 = M.F.length := length_erase_of_mem hJ1.1
  have hl2 : G.length + 1 = (M.F.erase J1).length := length_erase_of_mem hJ2_in
  have h4 := M.len_ge_four
  have hG_ne : G ≠ [] := by intro h; rw [h] at hl2; simp at hl2; omega
  have hG_sub : ∀ A ∈ G, A ∈ M.F := fun A hA => mem_of_mem_erase (mem_of_mem_erase hA)
  have hJ2_ji' : isJoinIrred (M.F.erase J1) J2 :=
    ⟨hJ2_in, fun A hA B hB h => hJ2.2 A (mem_of_mem_erase hA) B (mem_of_mem_erase hB) h⟩
  have hG_uc := erase_joinIrred_uc (M.F.erase J1) (nodup_erase M.nodup)
    (erase_joinIrred_uc M.F M.nodup M.uc hJ1) hJ2_ji'
  rcases M.smaller_subfamily_has_majority G (nodup_erase (nodup_erase M.nodup)) hG_ne hG_sub hG_uc (by omega) with ⟨z, hz⟩
  have hf1 := freq_erase M.F M.nodup hJ1.1 z
  have hf2 := freq_erase (M.F.erase J1) (nodup_erase M.nodup) hJ2_in z
  have hmax := M.freq_le_t z
  have h2t := M.card_eq_two_t
  dsimp only [G] at hz hl2
  have hJ1z : J1 z = false := by
    cases h : J1 z
    · rfl
    · cases h2 : J2 z <;> simp [h, h2] at hf1 hf2 <;> omega
  have hJ2z : J2 z = false := by
    cases h2 : J2 z
    · rfl
    · cases h : J1 z <;> simp [h, h2] at hf1 hf2 <;> omega
  refine ⟨z, ?_, hJ1z, hJ2z⟩
  unfold isCrit; simp [hJ1z, hJ2z] at hf1 hf2; omega

theorem exists_crit_avoiding_one_ji {n : Nat} (M : MinH5 n) {J1 : SetV n} (hJ1 : isJoinIrred M.F J1) :
    ∃ z : Fin n, M.isCrit z ∧ J1 z = false := by
  let G := M.F.erase J1
  have hl1 : G.length + 1 = M.F.length := length_erase_of_mem hJ1.1
  have h4 := M.len_ge_four
  have hG_ne : G ≠ [] := by intro h; rw [h] at hl1; simp at hl1; omega
  rcases M.smaller_subfamily_has_majority G (nodup_erase M.nodup) hG_ne
    (fun A hA => mem_of_mem_erase hA) (erase_joinIrred_uc M.F M.nodup M.uc hJ1) (by omega) with ⟨z, hz⟩
  have hf1 := freq_erase M.F M.nodup hJ1.1 z
  have hmax := M.freq_le_t z
  have h2t := M.card_eq_two_t
  dsimp only [G] at hz hl1
  have hJ1z : J1 z = false := by
    cases h : J1 z
    · rfl
    · simp [h] at hf1; omega
  refine ⟨z, ?_, hJ1z⟩
  unfold isCrit; simp [hJ1z] at hf1; omega

/-- Lemma 2.2(b): Every minimal counterexample has at least 3 distinct critical coordinates. -/
theorem exists_three_crits {n : Nat} (M : MinH5 n) :
    ∃ x y z : Fin n, M.isCrit x ∧ M.isCrit y ∧ M.isCrit z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases exists_minimal_set M.F M.nonempty with ⟨A0, hA0, hA0_min⟩
  have hA0_ji : isJoinIrred M.F A0 := ⟨hA0, fun X hX Y hY hXY => by
    by_cases h : X = A0
    · exact Or.inl h
    · exfalso; exact hA0_min X hX ⟨by rw [← hXY]; exact sub_cup_left X Y, h⟩⟩
  rcases M.exists_crit_avoiding_one_ji hA0_ji with ⟨x, hx, hA0x⟩
  let Fx := M.F.filter (fun A => A x)
  have hFx_ne : Fx ≠ [] := by
    intro hnil; unfold isCrit freq at hx; unfold Fx at hnil; rw [hnil] at hx; simp at hx
    have := M.halfN_ge_two; omega
  rcases exists_minimal_set Fx hFx_ne with ⟨Ax, hAx, hAx_min⟩
  rw [List.mem_filter] at hAx
  have hAx_ji : isJoinIrred M.F Ax := ⟨hAx.1, fun X hX Y hY hXY => by
    have hxy : X x = true ∨ Y x = true := by
      have := congrFun hXY x; rw [hAx.2] at this; simp [cup] at this; exact this
    cases hxy with
    | inl hXx =>
      by_cases h : X = Ax
      · exact Or.inl h
      · exfalso; exact hAx_min X (List.mem_filter.mpr ⟨hX, hXx⟩) ⟨by rw [← hXY]; exact sub_cup_left X Y, h⟩
    | inr hYx =>
      by_cases h : Y = Ax
      · exact Or.inr h
      · exfalso; exact hAx_min Y (List.mem_filter.mpr ⟨hY, hYx⟩) ⟨by rw [← hXY]; exact sub_cup_right X Y, h⟩⟩
  have hA0_ne_Ax : A0 ≠ Ax := by intro h; rw [h, hAx.2] at hA0x; contradiction
  rcases M.exists_crit_avoiding_two_ji hA0_ji hAx_ji hA0_ne_Ax with ⟨y, hy, hA0y, hAxy⟩
  have hxy : x ≠ y := by intro h; rw [h, hAxy] at hAx; simp at hAx
  let Fy := M.F.filter (fun A => A y)
  have hFy_ne : Fy ≠ [] := by
    intro hnil; unfold isCrit freq at hy; unfold Fy at hnil; rw [hnil] at hy; simp at hy
    have := M.halfN_ge_two; omega
  rcases exists_minimal_set Fy hFy_ne with ⟨Ay, hAy, hAy_min⟩
  rw [List.mem_filter] at hAy
  have hAy_ji : isJoinIrred M.F Ay := ⟨hAy.1, fun X hX Y hY hXY => by
    have hxy' : X y = true ∨ Y y = true := by
      have := congrFun hXY y; rw [hAy.2] at this; simp [cup] at this; exact this
    cases hxy' with
    | inl hXy =>
      by_cases h : X = Ay
      · exact Or.inl h
      · exfalso; exact hAy_min X (List.mem_filter.mpr ⟨hX, hXy⟩) ⟨by rw [← hXY]; exact sub_cup_left X Y, h⟩
    | inr hYy =>
      by_cases h : Y = Ay
      · exact Or.inr h
      · exfalso; exact hAy_min Y (List.mem_filter.mpr ⟨hY, hYy⟩) ⟨by rw [← hXY]; exact sub_cup_right X Y, h⟩⟩
  have hAx_ne_Ay : Ax ≠ Ay := by intro h; rw [h, hAy.2] at hAxy; contradiction
  rcases M.exists_crit_avoiding_two_ji hAx_ji hAy_ji hAx_ne_Ay with ⟨z, hz, hAxz, hAyz⟩
  have hxz : x ≠ z := by intro h; rw [h, hAxz] at hAx; simp at hAx
  have hyz : y ≠ z := by intro h; rw [h, hAyz] at hAy; simp at hAy
  exact ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩

/-- Every `G_{xy}` (`x, y ∈ K` distinct) is nonempty, has max `T_{xy}`, and `H(G_{xy}) ≤ 3`. -/
theorem Gxy_nonempty {n : Nat} (M : MinH5 n) {x y : Fin n}
    (hx : M.isCrit x) (hy : M.isCrit y) (hne : x ≠ y) : M.Gxy x y ≠ [] := by
  intro hnil
  have hle := M.Gxy_ge_n_sub_one hx hy hne
  rw [hnil] at hle; simp at hle
  -- Active list has at least 2 elements (x and y)!
  have hx_m : x ∈ activeList M.F := (mem_activeList_iff M.F x).mpr (M.crit_active hx)
  have hy_m : y ∈ activeList M.F := (mem_activeList_iff M.F y).mpr (M.crit_active hy)
  have hge2 : 2 ≤ (activeList M.F).length := by
    have h1 := length_erase_of_mem hx_m
    have hy_in : y ∈ (activeList M.F).erase x := mem_erase_of_ne (Ne.symm hne) hy_m
    have h2 := length_erase_of_mem hy_in
    omega
  omega

theorem Gxy_no4 {n : Nat} (M : MinH5 n) {x y : Fin n}
    (hx : M.isCrit x) (hy : M.isCrit y) (hne : x ≠ y) : NoChain4 (M.Gxy x y) := by
  intro c1 c2 c3 c4 h1 h2 h3 h4 l12 l23 l34
  unfold Gxy at h1 h2 h3 h4
  rw [List.mem_filter] at h1 h2 h3 h4
  have hc4x : c4 x = false := by simp at h4; exact h4.2.1
  have hc4y : c4 y = false := by simp at h4; exact h4.2.2
  have h45 : ssub c4 (M.avoidSet x) :=
    ssub_of_sub_witness (M.avoidSet_ub x h4.1 hc4x) y hc4y
      (M.crit_mem_avoidSet hy (M.crit_active hx) hne)
  have h56 : ssub (M.avoidSet x) M.Uset :=
    ssub_of_sub_witness (M.sub_Uset (M.avoidSet_mem x)) x (M.avoidSet_self x)
      ((M.Uset_eq_true_iff x).mpr (M.crit_active hx))
  exact M.no6 c1 c2 c3 c4 (M.avoidSet x) M.Uset h1.1 h2.1 h3.1 h4.1 (M.avoidSet_mem x) M.Uset_mem
    l12 l23 l34 h45 h56

/-- Theorem 4.1: For every critical `x ∈ K`, `C_x = U \ {x}` (i.e. `C_x q = true` for all active `q ≠ x`). -/
theorem crit_coatom {n : Nat} (M : MinH5 n) {x : Fin n} (hx : M.isCrit x) :
    ∀ q : Fin n, isActive M.F q → q ≠ x → M.avoidSet x q = true := by
  -- Pick another critical y ≠ x
  have hex_y : ∃ y : Fin n, M.isCrit y ∧ x ≠ y := by
    rcases M.exists_three_crits with ⟨a, b, _, ha, hb, _, hab, _, _⟩
    by_cases hxa : x = a
    · exact ⟨b, hb, by rw [hxa]; exact hab⟩
    · exact ⟨a, ha, hxa⟩
  rcases hex_y with ⟨y, hy, hxy⟩
  rcases list_union_mem (M.Gxy x y) (M.Gxy_uc x y) (M.Gxy x y) (fun _ h => h) (M.Gxy_nonempty hx hy hxy) with
    ⟨T, hT_mem, hT_ub, _⟩
  have hT_F : T ∈ M.F := (List.mem_filter.mp hT_mem).1
  have hTx : T x = false := by have := (List.mem_filter.mp hT_mem).2; simp at this; exact this.1
  have hTy : T y = false := by have := (List.mem_filter.mp hT_mem).2; simp at this; exact this.2
  by_cases h3 : ∃ A B : SetV n, A ∈ M.Gxy x y ∧ B ∈ M.Gxy x y ∧ ssub A B ∧ ssub B T
  · -- H(G_{xy}) = 3: for every X ∈ F with X x = true, cup (avoidSet x) X = Uset!
    rcases h3 with ⟨A, B, hA, hB, hAB, hBT⟩
    have hA_F : A ∈ M.F := (List.mem_filter.mp hA).1
    have hB_F : B ∈ M.F := (List.mem_filter.mp hB).1
    have hT_Cx : ssub T (M.avoidSet x) :=
      ssub_of_sub_witness (M.avoidSet_ub x hT_F hTx) y hTy (M.crit_mem_avoidSet hy (M.crit_active hx) hxy)
    have hcup_U : ∀ X ∈ M.F, X x = true → cup (M.avoidSet x) X = M.Uset := by
      intro X hX hXx
      apply Classical.byContradiction
      intro hneU
      have hCx_cup : ssub (M.avoidSet x) (cup (M.avoidSet x) X) :=
        ssub_of_sub_witness (sub_cup_left _ _) x (M.avoidSet_self x) (by simp [cup, hXx])
      have hcup_lt_U : ssub (cup (M.avoidSet x) X) M.Uset :=
        ⟨M.sub_Uset (M.uc _ (M.avoidSet_mem x) X hX), hneU⟩
      exact M.no6 A B T (M.avoidSet x) (cup (M.avoidSet x) X) M.Uset
        hA_F hB_F hT_F (M.avoidSet_mem x) (M.uc _ (M.avoidSet_mem x) X hX) M.Uset_mem
        hAB hBT hT_Cx hCx_cup hcup_lt_U
    intro q hq hqx
    cases hCxq : M.avoidSet x q
    · exfalso
      -- Every X avoiding x avoids q, and every X containing x has cup Cx X = Uset so X q = true!
      rcases M.separating hq (M.crit_active hx) hqx with ⟨W, hW, hWne⟩
      cases hWx : W x
      · have hWq : W q = false := by
          cases hq' : W q
          · rfl
          · have := M.avoidSet_ub x hW hWx q hq'; rw [hCxq] at this; contradiction
        exact hWne (hWq.trans hWx.symm)
      · have hWq : W q = true := by
          have hu := congrFun (hcup_U W hW hWx) q
          have hUq : M.Uset q = true := (M.Uset_eq_true_iff q).mpr hq
          rw [hUq] at hu; simp [cup, hCxq] at hu; exact hu
        exact hWne (hWq.trans hWx.symm)
    · rfl
  · -- H(G_{xy}) ≤ 2: Lemma 3.1 + Lemma 2.7 force T = U \ {x, y}!
    have hno3 : NoChain3 (M.Gxy x y) := by
      intro c1 c2 c3 h1 h2 h3' l12 l23
      by_cases h3T : c3 = T
      · subst h3T; exact h3 ⟨c1, c2, h1, h2, l12, l23⟩
      · exact M.Gxy_no4 hx hy hxy c1 c2 c3 T h1 h2 h3' hT_mem l12 l23 ⟨hT_ub c3 h3', h3T⟩
    rcases height2_card_le (M.Gxy x y) (M.Gxy_nodup x y) (M.Gxy_nonempty hx hy hxy) (M.Gxy_uc x y) hno3 with
      ⟨T', hT', hT'ub, hcard_le⟩
    have hTT' : T' = T := sub_antisymm (hT_ub T' hT') (hT'ub T hT_mem)
    rw [hTT'] at hcard_le
    have hge := M.Gxy_ge_n_sub_one hx hy hxy
    -- Every u with T u = true is active and ≠ x, ≠ y; if some active q ≠ x, y had T q = false,
    -- cardS T ≤ (activeList M.F).length - 3, contradicting hge + hcard_le!
    intro q hq hqx
    by_cases hqy : q = y
    · subst hqy; exact M.crit_mem_avoidSet hy (M.crit_active hx) hxy
    · have hTq : T q = true := by
        cases hTq' : T q
        · exfalso
          have hlt : cardS T + 2 < (activeList M.F).length := by
            -- Inject T-elements + {x, y, q} into activeList M.F!
            have hTsub : ∀ u ∈ finList n, T u = true →
                (M.F.any (fun A => A u) && !(u == x) && !(u == y) && !(u == q)) = true := by
              intro u _ hTu
              have hu_act : M.F.any (fun A => A u) = true := (List.any_eq_true).mpr ⟨T, hT_F, hTu⟩
              have hux : u ≠ x := fun he => by subst he; rw [hTx] at hTu; contradiction
              have huy : u ≠ y := fun he => by subst he; rw [hTy] at hTu; contradiction
              have huq : u ≠ q := fun he => by subst he; rw [hTq'] at hTu; contradiction
              simp [hu_act, hux, huy, huq]
            have hle1 : cardS T ≤ ((activeList M.F).filter (fun u => !(u == x) && !(u == y) && !(u == q))).length := by
              unfold cardS activeList
              have hm := length_filter_mono (finList n) (fun u => T u)
                (fun u => M.F.any (fun A => A u) && !(u == x) && !(u == y) && !(u == q)) hTsub
              have hff : ∀ (L : List (Fin n)) (p r : Fin n → Bool),
                  ((L.filter p).filter r).length = (L.filter (fun u => p u && r u)).length := by
                intro L p r; rw [List.filter_filter]
                have hfn : (fun a => r a && p a) = (fun u => p u && r u) := by
                  funext u; exact Bool.and_comm (r u) (p u)
                rw [hfn]
              rw [hff]
              have hassoc : (fun u => M.F.any (fun A => A u) && (!(u == x) && !(u == y) && !(u == q))) =
                  (fun u => M.F.any (fun A => A u) && !(u == x) && !(u == y) && !(u == q)) := by
                funext u; simp [Bool.and_assoc]
              rw [hassoc]; exact hm
            let Ua := activeList M.F
            have hndU : Ua.Nodup := (nodup_finList n).filter _
            have hxU : x ∈ Ua := (mem_activeList_iff M.F x).mpr (M.crit_active hx)
            have hyU : y ∈ Ua := (mem_activeList_iff M.F y).mpr (M.crit_active hy)
            have hqU : q ∈ Ua := (mem_activeList_iff M.F q).mpr hq
            have hrest_sub : ∀ u ∈ Ua.filter (fun u => !(u == x) && !(u == y) && !(u == q)),
                u ∈ ((Ua.erase x).erase y).erase q := by
              intro u hu
              rw [List.mem_filter] at hu
              simp at hu
              exact mem_erase_of_ne hu.2.2 (mem_erase_of_ne hu.2.1.2 (mem_erase_of_ne hu.2.1.1 hu.1))
            have hle2 := nodup_length_le_of_inj _ _ (hndU.filter _) id hrest_sub (fun _ _ _ _ h => h)
            have he1 := length_erase_of_mem hxU
            have he2 := length_erase_of_mem (mem_erase_of_ne (Ne.symm hxy) hyU)
            have he3 := length_erase_of_mem (mem_erase_of_ne hqy (mem_erase_of_ne hqx hqU))
            dsimp only [Ua] at hle2 he1 he2 he3
            omega
          omega
        · rfl
      exact M.avoidSet_ub x hT_F hTx q hTq

/-- Helper: If `T_{xy}` omits an active `p ∉ {x, y}`, then `G_{xy}` has a strict 3-chain `A < B < T_{xy}`! -/
theorem nonfull_has_3chain {n : Nat} (M : MinH5 n) {x y : Fin n}
    (hx : M.isCrit x) (hy : M.isCrit y) (hne : x ≠ y)
    {T : SetV n} (hT : T ∈ M.Gxy x y) (hTub : ∀ A ∈ M.Gxy x y, sub A T)
    {p0 : Fin n} (hp0_act : isActive M.F p0) (hp0x : p0 ≠ x) (hp0y : p0 ≠ y) (hp0T : T p0 = false) :
    ∃ A B : SetV n, A ∈ M.Gxy x y ∧ B ∈ M.Gxy x y ∧ ssub A B ∧ ssub B T := by
  apply Classical.byContradiction
  intro hno
  have hno3 : NoChain3 (M.Gxy x y) := by
    intro c1 c2 c3 h1 h2 h3 l12 l23
    by_cases h3T : c3 = T
    · subst h3T; exact hno ⟨c1, c2, h1, h2, l12, l23⟩
    · exact M.Gxy_no4 hx hy hne c1 c2 c3 T h1 h2 h3 hT l12 l23 ⟨hTub c3 h3, h3T⟩
  rcases height2_card_le (M.Gxy x y) (M.Gxy_nodup x y) (M.Gxy_nonempty hx hy hne) (M.Gxy_uc x y) hno3 with
    ⟨T', hT', hT'ub, hcard_le⟩
  have hTT' : T' = T := sub_antisymm (hTub T' hT') (hT'ub T hT)
  rw [hTT'] at hcard_le
  have hT_F : T ∈ M.F := (List.mem_filter.mp hT).1
  have hTx : T x = false := by have := (List.mem_filter.mp hT).2; simp at this; exact this.1
  have hTy : T y = false := by have := (List.mem_filter.mp hT).2; simp at this; exact this.2
  have hge := M.Gxy_ge_n_sub_one hx hy hne
  let Ua := activeList M.F
  have hndU : Ua.Nodup := (nodup_finList n).filter _
  have hmem_T : ∀ u ∈ (finList n).filter (fun u => T u), u ∈ ((Ua.erase x).erase y).erase p0 := by
    intro u hu
    rw [List.mem_filter] at hu
    have huU : u ∈ Ua := (mem_activeList_iff M.F u).mpr ⟨T, hT_F, hu.2⟩
    have hux : u ≠ x := fun h => by subst h; rw [hTx] at hu; simp at hu
    have huy : u ≠ y := fun h => by subst h; rw [hTy] at hu; simp at hu
    have hup : u ≠ p0 := fun h => by subst h; rw [hp0T] at hu; simp at hu
    exact mem_erase_of_ne hup (mem_erase_of_ne huy (mem_erase_of_ne hux huU))
  have hle_c := nodup_length_le_of_inj _ _ ((nodup_finList n).filter _) id hmem_T (fun _ _ _ _ h => h)
  have he1 := length_erase_of_mem ((mem_activeList_iff M.F x).mpr (M.crit_active hx))
  have he2 := length_erase_of_mem (mem_erase_of_ne (Ne.symm hne) ((mem_activeList_iff M.F y).mpr (M.crit_active hy)))
  have he3 := length_erase_of_mem (mem_erase_of_ne hp0y (mem_erase_of_ne hp0x ((mem_activeList_iff M.F p0).mpr hp0_act)))
  unfold cardS at hcard_le
  dsimp only [Ua] at hle_c
  omega

/-- Lemma 5.1 + Theorem 5.2 (Three-Trace Normal Form for non-full critical pairs):
    If `T` is the top of `G_{xy}` and `p, q` are distinct active elements omitted by `T`,
    then for EVERY `S ∈ F`, if `S` omits `p` and `S` contains SOME active element omitted by `T`,
    then `S` MUST contain `q`! (Equivalently: trace of `S` on `P = U \ T` is `∅`, `P \ {p}`, or `P`!) -/
theorem three_trace_normal_form {n : Nat} (M : MinH5 n) {x y : Fin n}
    (hx : M.isCrit x) (hy : M.isCrit y) (hne : x ≠ y)
    {T : SetV n} (hT : T ∈ M.Gxy x y) (hTub : ∀ A ∈ M.Gxy x y, sub A T)
    {p0 : Fin n} (hp0_act : isActive M.F p0) (hp0x : p0 ≠ x) (hp0y : p0 ≠ y) (hp0T : T p0 = false) :
    (∀ p : Fin n, isActive M.F p → T p = false → ∀ q : Fin n, isActive M.F q → q ≠ p → M.avoidSet p q = true) ∧
    (∀ S ∈ M.F, ∀ p r : Fin n, isActive M.F p → T p = false → isActive M.F r → T r = false →
      S p = false → S r = true → ∀ q : Fin n, isActive M.F q → T q = false → q ≠ p → S q = true) := by
  rcases M.nonfull_has_3chain hx hy hne hT hTub hp0_act hp0x hp0y hp0T with ⟨A, B, hA, hB, hAB, hBT⟩
  have hA_F : A ∈ M.F := (List.mem_filter.mp hA).1
  have hB_F : B ∈ M.F := (List.mem_filter.mp hB).1
  have hT_F : T ∈ M.F := (List.mem_filter.mp hT).1
  have hTx : T x = false := by have := (List.mem_filter.mp hT).2; simp at this; exact this.1
  have hcoatom_P : ∀ p : Fin n, isActive M.F p → T p = false → ∀ q : Fin n, isActive M.F q → q ≠ p → M.avoidSet p q = true := by
    intro p hp hTp
    by_cases hpx : p = x
    · subst hpx; exact M.crit_coatom hx
    · by_cases hpy : p = y
      · subst hpy; exact M.crit_coatom hy
      · have hT_Cp : ssub T (M.avoidSet p) :=
          ssub_of_sub_witness (M.avoidSet_ub p hT_F hTp) x hTx (M.crit_mem_avoidSet hx hp hpx)
        have hcup_U : ∀ X ∈ M.F, X p = true → cup (M.avoidSet p) X = M.Uset := by
          intro X hX hXp
          apply Classical.byContradiction
          intro hneU
          have hCp_cup : ssub (M.avoidSet p) (cup (M.avoidSet p) X) :=
            ssub_of_sub_witness (sub_cup_left _ _) p (M.avoidSet_self p) (by simp [cup, hXp])
          have hcup_lt_U : ssub (cup (M.avoidSet p) X) M.Uset :=
            ⟨M.sub_Uset (M.uc _ (M.avoidSet_mem p) X hX), hneU⟩
          exact M.no6 A B T (M.avoidSet p) (cup (M.avoidSet p) X) M.Uset
            hA_F hB_F hT_F (M.avoidSet_mem p) (M.uc _ (M.avoidSet_mem p) X hX) M.Uset_mem
            hAB hBT hT_Cp hCp_cup hcup_lt_U
        intro q hq hqp
        cases hCpq : M.avoidSet p q
        · exfalso
          rcases M.separating hq hp hqp with ⟨W, hW, hWne⟩
          cases hWp : W p
          · have hWq : W q = false := by
              cases hq' : W q
              · rfl
              · have := M.avoidSet_ub p hW hWp q hq'; rw [hCpq] at this; contradiction
            exact hWne (hWq.trans hWp.symm)
          · have hWq : W q = true := by
              have hu := congrFun (hcup_U W hW hWp) q
              have hUq : M.Uset q = true := (M.Uset_eq_true_iff q).mpr hq
              rw [hUq] at hu; simp [cup, hCpq] at hu; exact hu
            exact hWne (hWq.trans hWp.symm)
        · rfl
  refine ⟨hcoatom_P, ?_⟩
  intro S hS p r hp hTp hr hTr hSp hSr q hq hTq hqp
  -- T < cup T S <= avoidSet p < Uset: cannot be strict below avoidSet p, so cup T S = avoidSet p!
  have hT_cup : ssub T (cup T S) := ssub_of_sub_witness (sub_cup_left T S) r hTr (by simp [cup, hSr])
  have hcup_sub_Cp : sub (cup T S) (M.avoidSet p) :=
    M.avoidSet_ub p (M.uc T hT_F S hS) (by simp [cup, hTp, hSp])
  have hCp_U : ssub (M.avoidSet p) M.Uset :=
    ssub_of_sub_witness (M.sub_Uset (M.avoidSet_mem p)) p (M.avoidSet_self p) ((M.Uset_eq_true_iff p).mpr hp)
  have heq : cup T S = M.avoidSet p := by
    apply Classical.byContradiction
    intro hne_Cp
    exact M.no6 A B T (cup T S) (M.avoidSet p) M.Uset
      hA_F hB_F hT_F (M.uc T hT_F S hS) (M.avoidSet_mem p) M.Uset_mem
      hAB hBT hT_cup ⟨hcup_sub_Cp, hne_Cp⟩ hCp_U
  have hCpq := hcoatom_P p hp hTp q hq hqp
  rw [← heq] at hCpq
  simp [cup, hTq] at hCpq
  exact hCpq

/-- Every `A ∈ M.F` is covered by join-irreducibles below it (by strong induction on `cardS A`). -/
theorem exists_ji_containing {n : Nat} (M : MinH5 n) {A : SetV n} (hA : A ∈ M.F) {u : Fin n} (hAu : A u = true) :
    ∃ J : SetV n, isJoinIrred M.F J ∧ sub J A ∧ J u = true := by
  have haux : ∀ k : Nat, ∀ A ∈ M.F, cardS A ≤ k → A u = true →
      ∃ J : SetV n, isJoinIrred M.F J ∧ sub J A ∧ J u = true := by
    intro k
    induction k with
    | zero =>
      intro A hA hc hAu
      -- cardS A = 0 contradicts A u = true!
      exfalso
      have hpos : 1 ≤ cardS A := by
        unfold cardS
        have hm : u ∈ (finList n).filter (fun w => A w) := List.mem_filter.mpr ⟨mem_finList u, hAu⟩
        cases h : (finList n).filter (fun w => A w) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
      omega
    | succ k ih =>
      intro A hA hc hAu
      by_cases hji : isJoinIrred M.F A
      · exact ⟨A, hji, sub_refl A, hAu⟩
      · -- A is join-reducible: A = X ∪ Y with X < A and Y < A
        have hex : ∃ X ∈ M.F, ∃ Y ∈ M.F, cup X Y = A ∧ X ≠ A ∧ Y ≠ A := by
          apply Classical.byContradiction
          intro hno
          apply hji
          refine ⟨hA, fun X hX Y hY hXY => ?_⟩
          apply Classical.byContradiction
          intro hnot
          have hXA : X ≠ A := fun h => hnot (Or.inl h)
          have hYA : Y ≠ A := fun h => hnot (Or.inr h)
          exact hno ⟨X, hX, Y, hY, hXY, hXA, hYA⟩
        rcases hex with ⟨X, hX, Y, hY, hXY, hXA, hYA⟩
        have hXu_or_Yu : X u = true ∨ Y u = true := by
          have := congrFun hXY u; rw [hAu] at this; simp [cup] at this; exact this
        cases hXu_or_Yu with
        | inl hXu =>
          have hlt : cardS X < cardS A := cardS_lt_of_ssub ⟨by rw [← hXY]; exact sub_cup_left X Y, hXA⟩
          rcases ih X hX (by omega) hXu with ⟨J, hJ, hJX, hJu⟩
          exact ⟨J, hJ, sub_trans hJX (by rw [← hXY]; exact sub_cup_left X Y), hJu⟩
        | inr hYu =>
          have hlt : cardS Y < cardS A := cardS_lt_of_ssub ⟨by rw [← hXY]; exact sub_cup_right X Y, hYA⟩
          rcases ih Y hY (by omega) hYu with ⟨J, hJ, hJY, hJu⟩
          exact ⟨J, hJ, sub_trans hJY (by rw [← hXY]; exact sub_cup_right X Y), hJu⟩
  exact haux (cardS A) A hA (Nat.le_refl _) hAu

/-- Proposition 7.2: Existence of 3 join-irreducible sets `B_0, B_1, B_2 ∈ M.F` with 3 private criticals `x_0, x_1, x_2`! -/
theorem exists_three_private_crits {n : Nat} (M : MinH5 n) :
    ∃ (x : Fin 3 → Fin n) (B : Fin 3 → SetV n),
      (∀ i, M.isCrit (x i)) ∧
      (∀ i j, x i = x j → i = j) ∧
      (∀ i, B i ∈ M.F) ∧
      (∀ i j, B i (x j) = decide (i = j)) := by
  -- Every critical coordinate is covered by SOME join-irreducible in M.F; take a minimal-length cover C of K!
  have hcover_exists : ∃ C : List (SetV n), C.Nodup ∧ (∀ J ∈ C, isJoinIrred M.F J) ∧
      (∀ u : Fin n, M.isCrit u → ∃ J ∈ C, J u = true) := by
    let allJI := M.F.filter (fun A => @decide (isJoinIrred M.F A) (Classical.propDecidable _))
    refine ⟨allJI, M.nodup.filter _, ?_, ?_⟩
    · intro J hJ; rw [List.mem_filter] at hJ; exact @of_decide_eq_true _ (Classical.propDecidable _) hJ.2
    · intro u hu
      have hact := M.crit_active hu
      rcases hact with ⟨A, hA, hAu⟩
      rcases M.exists_ji_containing hA hAu with ⟨J, hJ, _, hJu⟩
      exact ⟨J, List.mem_filter.mpr ⟨hJ.1, @decide_eq_true _ (Classical.propDecidable _) hJ⟩, hJu⟩
  -- Extract minimum-length join-irreducible cover C of K
  have hmin_cover : ∃ C : List (SetV n), C.Nodup ∧ (∀ J ∈ C, isJoinIrred M.F J) ∧
      (∀ u : Fin n, M.isCrit u → ∃ J ∈ C, J u = true) ∧
      (∀ C' : List (SetV n), C'.Nodup → (∀ J ∈ C', isJoinIrred M.F J) →
        (∀ u : Fin n, M.isCrit u → ∃ J ∈ C', J u = true) → C.length ≤ C'.length) := by
    have haux : ∀ k : Nat, (∃ C : List (SetV n), C.Nodup ∧ (∀ J ∈ C, isJoinIrred M.F J) ∧
        (∀ u : Fin n, M.isCrit u → ∃ J ∈ C, J u = true) ∧ C.length ≤ k) →
        ∃ C : List (SetV n), C.Nodup ∧ (∀ J ∈ C, isJoinIrred M.F J) ∧
        (∀ u : Fin n, M.isCrit u → ∃ J ∈ C, J u = true) ∧
        (∀ C' : List (SetV n), C'.Nodup → (∀ J ∈ C', isJoinIrred M.F J) →
          (∀ u : Fin n, M.isCrit u → ∃ J ∈ C', J u = true) → C.length ≤ C'.length) := by
      intro k
      induction k with
      | zero =>
        intro ⟨C, h1, h2, h3, hlen⟩
        exact ⟨C, h1, h2, h3, fun _ _ _ _ => by omega⟩
      | succ k ih =>
        intro ⟨C, h1, h2, h3, hlen⟩
        by_cases hex : ∃ C' : List (SetV n), C'.Nodup ∧ (∀ J ∈ C', isJoinIrred M.F J) ∧
            (∀ u : Fin n, M.isCrit u → ∃ J ∈ C', J u = true) ∧ C'.length ≤ k
        · exact ih hex
        · refine ⟨C, h1, h2, h3, fun C' h1' h2' h3' => ?_⟩
          apply Classical.byContradiction; intro hgt; exact hex ⟨C', h1', h2', h3', by omega⟩
    rcases hcover_exists with ⟨C0, h1, h2, h3⟩
    exact haux C0.length ⟨C0, h1, h2, h3, Nat.le_refl _⟩
  rcases hmin_cover with ⟨C, hC_nd, hC_ji, hC_cov, hC_min⟩
  -- C.length ≥ 3!
  have hC_ge3 : 3 ≤ C.length := by
    cases hC : C with
    | nil =>
      rcases M.exists_three_crits with ⟨x, _, _, hx, _, _, _, _, _⟩
      rcases hC_cov x hx with ⟨J, hJ, _⟩
      rw [hC] at hJ; simp at hJ
    | cons J1 tl =>
      cases tl with
      | nil =>
        rcases M.exists_crit_avoiding_one_ji (hC_ji J1 (by rw [hC]; simp)) with ⟨z, hz, hJ1z⟩
        rcases hC_cov z hz with ⟨J, hJ, hJz⟩
        rw [hC] at hJ; simp at hJ; subst hJ; rw [hJ1z] at hJz; contradiction
      | cons J2 tl2 =>
        cases tl2 with
        | nil =>
          rw [hC, List.nodup_cons] at hC_nd
          have h12 : J1 ≠ J2 := fun h => hC_nd.1 (by simp [h])
          rcases M.exists_crit_avoiding_two_ji (hC_ji J1 (by rw [hC]; simp)) (hC_ji J2 (by rw [hC]; simp)) h12 with
            ⟨z, hz, h1z, h2z⟩
          rcases hC_cov z hz with ⟨J, hJ, hJz⟩
          rw [hC] at hJ; simp at hJ
          rcases hJ with rfl | rfl
          · rw [h1z] at hJz; contradiction
          · rw [h2z] at hJz; contradiction
        | cons J3 tl3 => simp
  -- Every J ∈ C has a private critical x_J ∈ J \ ⋃_{J' ∈ C \ {J}} J' (by minimality of C!)
  have hpriv : ∀ J ∈ C, ∃ x : Fin n, M.isCrit x ∧ J x = true ∧ ∀ J' ∈ C, J' ≠ J → J' x = false := by
    intro J hJ
    apply Classical.byContradiction
    intro hno
    have hcov' : ∀ u : Fin n, M.isCrit u → ∃ J' ∈ C.erase J, J' u = true := by
      intro u hu
      rcases hC_cov u hu with ⟨J0, hJ0, hJ0u⟩
      by_cases hJ0J : J0 = J
      · subst hJ0J
        apply Classical.byContradiction
        intro hno2
        apply hno
        refine ⟨u, hu, hJ0u, fun J' hJ' hne => ?_⟩
        cases hJ'u : J' u
        · rfl
        · exfalso; exact hno2 ⟨J', mem_erase_of_ne hne hJ', hJ'u⟩
      · exact ⟨J0, mem_erase_of_ne hJ0J hJ0, hJ0u⟩
    have hle := hC_min (C.erase J) (nodup_erase hC_nd) (fun J' hJ' => hC_ji J' (mem_of_mem_erase hJ')) hcov'
    have her := length_erase_of_mem hJ
    omega
  -- Pick first 3 distinct elements B0, B1, B2 of C
  cases hC : C with
  | nil => rw [hC] at hC_ge3; simp at hC_ge3
  | cons B0 tl1 =>
    cases tl1 with
    | nil => rw [hC] at hC_ge3; simp at hC_ge3
    | cons B1 tl2 =>
      cases tl2 with
      | nil => rw [hC] at hC_ge3; simp at hC_ge3
      | cons B2 tl3 =>
        rw [hC] at hC_nd
        rw [List.nodup_cons] at hC_nd
        rcases hC_nd with ⟨h0_not, hnd1⟩
        rw [List.nodup_cons] at hnd1
        rcases hnd1 with ⟨h1_not, _⟩
        have hB01 : B0 ≠ B1 := fun h => h0_not (by simp [h])
        have hB02 : B0 ≠ B2 := fun h => h0_not (by simp [h])
        have hB12 : B1 ≠ B2 := fun h => h1_not (by simp [h])
        rcases hpriv B0 (by rw [hC]; simp) with ⟨x0, hx0, h00, h0o⟩
        rcases hpriv B1 (by rw [hC]; simp) with ⟨x1, hx1, h11, h1o⟩
        rcases hpriv B2 (by rw [hC]; simp) with ⟨x2, hx2, h22, h2o⟩
        let x : Fin 3 → Fin n := fun i => match i with | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2
        let B : Fin 3 → SetV n := fun i => match i with | ⟨0, _⟩ => B0 | ⟨1, _⟩ => B1 | ⟨2, _⟩ => B2
        have h01 : B0 x1 = false := h1o B0 (by rw [hC]; simp) hB01
        have h02 : B0 x2 = false := h2o B0 (by rw [hC]; simp) hB02
        have h10 : B1 x0 = false := h0o B1 (by rw [hC]; simp) (Ne.symm hB01)
        have h12 : B1 x2 = false := h2o B1 (by rw [hC]; simp) hB12
        have h20 : B2 x0 = false := h0o B2 (by rw [hC]; simp) (Ne.symm hB02)
        have h21 : B2 x1 = false := h1o B2 (by rw [hC]; simp) (Ne.symm hB12)
        refine ⟨x, B, ?_, ?_, ?_, ?_⟩
        · exact fin3_cases hx0 hx1 hx2
        · intro i j hij
          revert hij
          refine fin3_cases (P := fun a => x a = x j → a = j) ?_ ?_ ?_ i
          · refine fin3_cases (P := fun b => x 0 = x b → (0 : Fin 3) = b)
              (fun _ => rfl)
              (fun h => by exfalso; change x0 = x1 at h; rw [h, h01] at h00; contradiction)
              (fun h => by exfalso; change x0 = x2 at h; rw [h, h02] at h00; contradiction) j
          · refine fin3_cases (P := fun b => x 1 = x b → (1 : Fin 3) = b)
              (fun h => by exfalso; change x1 = x0 at h; rw [h, h10] at h11; contradiction)
              (fun _ => rfl)
              (fun h => by exfalso; change x1 = x2 at h; rw [h, h12] at h11; contradiction) j
          · refine fin3_cases (P := fun b => x 2 = x b → (2 : Fin 3) = b)
              (fun h => by exfalso; change x2 = x0 at h; rw [h, h20] at h22; contradiction)
              (fun h => by exfalso; change x2 = x1 at h; rw [h, h21] at h22; contradiction)
              (fun _ => rfl) j
        · exact fin3_cases (hC_ji B0 (by rw [hC]; simp)).1 (hC_ji B1 (by rw [hC]; simp)).1 (hC_ji B2 (by rw [hC]; simp)).1
        · intro i j
          refine fin3_cases (P := fun a => B a (x j) = decide (a = j)) ?_ ?_ ?_ i
          · refine fin3_cases (P := fun b => B 0 (x b) = decide ((0 : Fin 3) = b))
              (by simpa [B, x] using h00) (by simpa [B, x] using h01) (by simpa [B, x] using h02) j
          · refine fin3_cases (P := fun b => B 1 (x b) = decide ((1 : Fin 3) = b))
              (by simpa [B, x] using h10) (by simpa [B, x] using h11) (by simpa [B, x] using h12) j
          · refine fin3_cases (P := fun b => B 2 (x b) = decide ((2 : Fin 3) = b))
              (by simpa [B, x] using h20) (by simpa [B, x] using h21) (by simpa [B, x] using h22) j

end MinH5
end FranklH5

