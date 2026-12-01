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

/-!
  PART III: Sections 2, 3, 4, 5 of the Complete Height-5 Proof + Top-Level Theorems
  `frankl_height5` (empty-set-free height ≤ 5) and `frankl_height6_with_empty` (standard height ≤ 6).
-/

namespace FranklH5
namespace MinH5
namespace H5Setup

/-! ### Section 2: Low-Support Omissions & Empty-Support Fiber `F0` -/

def aCnt {n : Nat} (S : H5Setup n) : Nat := S.F0.length
def bCnt {n : Nat} (S : H5Setup n) : Nat := S.F1.length
def cCnt {n : Nat} (S : H5Setup n) : Nat := S.F2.length
def dCnt {n : Nat} (S : H5Setup n) : Nat := S.F3.length

def eCnt {n : Nat} (S : H5Setup n) (z : Fin n) : Nat :=
  (S.F0.filter (fun A => !A z)).length

def siCnt {n : Nat} (S : H5Setup n) (i : Fin 3) (z : Fin n) : Nat :=
  ((S.Fi i).filter (fun A => !A z)).length

def sCnt {n : Nat} (S : H5Setup n) (z : Fin n) : Nat :=
  S.siCnt 0 z + S.siCnt 1 z + S.siCnt 2 z

theorem freq_add_omit_list {n : Nat} (L : List (SetV n)) (z : Fin n) :
    freq L z + (L.filter (fun A => !A z)).length = L.length := by
  unfold freq; exact length_filter_split L (fun A => A z)

theorem low_balance {n : Nat} (S : H5Setup n) :
    S.Low.length + S.aCnt = S.M.halfN + S.dCnt := by
  have hgen : ∀ (L : List (SetV n)),
      (freq L (S.x 0) + freq L (S.x 1) + freq L (S.x 2)) +
        (L.filter (fun A => S.supp3 A <= 1)).length +
        (L.filter (fun A => !A (S.x 0) && !A (S.x 1) && !A (S.x 2))).length =
      2 * L.length + (L.filter (fun A => A (S.x 0) && A (S.x 1) && A (S.x 2))).length := by
    intro L
    induction L with
    | nil => simp [freq]
    | cons A tl ih =>
      unfold freq at ih ⊢
      simp only [List.filter_cons, List.length_cons]
      have hsc : S.supp3 A = (if A (S.x 0) then 1 else 0) + (if A (S.x 1) then 1 else 0) + (if A (S.x 2) then 1 else 0) := rfl
      rw [hsc]
      cases h0 : A (S.x 0) <;> cases h1 : A (S.x 1) <;> cases h2 : A (S.x 2) <;>
      simp [h0, h1, h2] at * <;> omega
  have h := hgen S.M.F
  have hc0 := S.hx_crit 0
  have hc1 := S.hx_crit 1
  have hc2 := S.hx_crit 2
  have h2t := S.M.card_eq_two_t
  unfold isCrit at hc0 hc1 hc2
  unfold Low aCnt dCnt F0 F3
  omega

theorem freq_Low_decomp {n : Nat} (S : H5Setup n) (z : Fin n) :
    freq S.Low z + S.sCnt z + S.eCnt z = S.Low.length ∧
    freq S.M.F z = freq S.Low z + freq S.F2 z + freq S.F3 z := by
  have hgen : ∀ (L : List (SetV n)),
      ((L.filter (fun A => S.supp3 A <= 1)).filter (fun A => A z)).length +
      (((L.filter (fun A => A (S.x 0) == true && A (S.x 1) == false && A (S.x 2) == false)).filter (fun A => !A z)).length +
      ((L.filter (fun A => A (S.x 0) == false && A (S.x 1) == true && A (S.x 2) == false)).filter (fun A => !A z)).length +
      ((L.filter (fun A => A (S.x 0) == false && A (S.x 1) == false && A (S.x 2) == true)).filter (fun A => !A z)).length) +
      ((L.filter (fun A => !A (S.x 0) && !A (S.x 1) && !A (S.x 2))).filter (fun A => !A z)).length =
      (L.filter (fun A => S.supp3 A <= 1)).length ∧
      (L.filter (fun A => A z)).length =
      ((L.filter (fun A => S.supp3 A <= 1)).filter (fun A => A z)).length +
      ((L.filter (fun A => S.supp3 A == 2)).filter (fun A => A z)).length +
      ((L.filter (fun A => A (S.x 0) && A (S.x 1) && A (S.x 2))).filter (fun A => A z)).length := by
    intro L
    induction L with
    | nil => simp
    | cons A tl ih =>
      simp only [List.filter_cons]
      have hsc : S.supp3 A = (if A (S.x 0) then 1 else 0) + (if A (S.x 1) then 1 else 0) + (if A (S.x 2) then 1 else 0) := rfl
      rw [hsc]
      cases h0 : A (S.x 0) <;> cases h1 : A (S.x 1) <;> cases h2 : A (S.x 2) <;> cases hz : A z <;>
      simp [h0, h1, h2, hz] at * <;> omega
  have h := hgen S.M.F
  unfold freq Low sCnt siCnt eCnt F0 Fi F2 F3
  simpa using h

/-- Eq. (2): `dCnt ≥ |RList| + 1 ≥ rY + 1`. -/
theorem dCnt_ge_R_plus_one {n : Nat} (S : H5Setup n) : S.RList.length + 1 ≤ S.dCnt := by
  let F3noU := S.F3.filter (fun A => !(A == S.M.Uset))
  have hU_mem : S.M.Uset ∈ S.F3 := by
    rw [S.mem_F3_iff]
    exact ⟨S.M.Uset_mem, fun i => (S.M.Uset_eq_true_iff _).mpr (S.M.crit_active (S.hx_crit i))⟩
  have hsp := length_filter_split S.F3 (fun A => A == S.M.Uset)
  have hU1 : (S.F3.filter (fun A => A == S.M.Uset)).length = 1 := by
    have hge : 1 ≤ (S.F3.filter (fun A => A == S.M.Uset)).length := by
      have hm : S.M.Uset ∈ S.F3.filter (fun A => A == S.M.Uset) := List.mem_filter.mpr ⟨hU_mem, beq_self_eq_true _⟩
      cases h : S.F3.filter (fun A => A == S.M.Uset) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
    have hle : (S.F3.filter (fun A => A == S.M.Uset)).length ≤ 1 := by
      apply nodup_le_one_of_eq _ ((S.M.nodup.filter _).filter _)
      intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
    omega
  have hmem : ∀ w ∈ S.RList, S.M.avoidSet w ∈ F3noU := by
    intro w hw
    rcases (S.mem_RList_iff w).mp hw with ⟨hw_act, hw_ne⟩
    unfold F3noU; rw [List.mem_filter, S.mem_F3_iff]
    exact ⟨⟨S.M.avoidSet_mem w, fun i => S.M.crit_mem_avoidSet (S.hx_crit i) hw_act (hw_ne i)⟩,
      by simp [S.M.avoidSet_ne_Uset hw_act]⟩
  have hinj : ∀ a ∈ S.RList, ∀ b ∈ S.RList, S.M.avoidSet a = S.M.avoidSet b → a = b := by
    intro a ha b hb heq
    apply Classical.byContradiction; intro hab
    exact S.M.avoidSet_ne ((S.mem_RList_iff a).mp ha).1 ((S.mem_RList_iff b).mp hb).1 hab heq
  have hle := nodup_length_le_of_inj S.RList F3noU ((nodup_finList n).filter _) S.M.avoidSet hmem hinj
  unfold dCnt F3noU at *
  omega

/-- Helper: For any subset `W ⊆ YList` and `v ∈ YList`, if `v ∈ C_w` for all `w ∈ W` (and `v ∉ W`),
    then `freq S.F3 v ≥ W.length + 1` (witnessed by `Uset` and `avoidSet w` for `w ∈ W`). -/
theorem freq_F3_ge_of_avoid_witnesses {n : Nat} (S : H5Setup n) {v : Fin n} (hv : v ∈ S.YList)
    (W : List (Fin n)) (hWnd : W.Nodup) (hWsub : ∀ w ∈ W, w ∈ S.RList)
    (hWin : ∀ w ∈ W, S.M.avoidSet w v = true) :
    W.length + 1 ≤ freq S.F3 v := by
  have hv_act : isActive S.M.F v := ((S.mem_RList_iff v).mp ((S.mem_YList_iff v).mp hv).1).1
  let F3v := S.F3.filter (fun A => A v)
  let F3v_noU := F3v.filter (fun A => !(A == S.M.Uset))
  have hU_in : S.M.Uset ∈ F3v := by
    unfold F3v; rw [List.mem_filter, S.mem_F3_iff]
    exact ⟨⟨S.M.Uset_mem, fun i => (S.M.Uset_eq_true_iff _).mpr (S.M.crit_active (S.hx_crit i))⟩,
      (S.M.Uset_eq_true_iff v).mpr hv_act⟩
  have hsp := length_filter_split F3v (fun A => A == S.M.Uset)
  have hU1 : (F3v.filter (fun A => A == S.M.Uset)).length = 1 := by
    have hge : 1 ≤ (F3v.filter (fun A => A == S.M.Uset)).length := by
      have hm : S.M.Uset ∈ F3v.filter (fun A => A == S.M.Uset) := List.mem_filter.mpr ⟨hU_in, beq_self_eq_true _⟩
      cases h : F3v.filter (fun A => A == S.M.Uset) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
    have hle : (F3v.filter (fun A => A == S.M.Uset)).length ≤ 1 := by
      apply nodup_le_one_of_eq _ (((S.M.nodup.filter _).filter _).filter _)
      intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
    omega
  have hmem : ∀ w ∈ W, S.M.avoidSet w ∈ F3v_noU := by
    intro w hw
    rcases (S.mem_RList_iff w).mp (hWsub w hw) with ⟨hw_act, hw_ne⟩
    unfold F3v_noU F3v; rw [List.mem_filter, List.mem_filter, S.mem_F3_iff]
    exact ⟨⟨⟨S.M.avoidSet_mem w, fun i => S.M.crit_mem_avoidSet (S.hx_crit i) hw_act (hw_ne i)⟩, hWin w hw⟩,
      by simp [S.M.avoidSet_ne_Uset hw_act]⟩
  have hinj : ∀ a ∈ W, ∀ b ∈ W, S.M.avoidSet a = S.M.avoidSet b → a = b := by
    intro a ha b hb heq
    apply Classical.byContradiction; intro hab
    exact S.M.avoidSet_ne ((S.mem_RList_iff a).mp (hWsub a ha)).1 ((S.mem_RList_iff b).mp (hWsub b hb)).1 hab heq
  have hle := nodup_length_le_of_inj W F3v_noU hWnd S.M.avoidSet hmem hinj
  unfold freq F3v_noU F3v at *
  omega

/-- Helper: For any `v ∈ RList`, all 3 critical coatoms `C_{x_i}` lie in `F2` and contain `v`. -/
theorem crit_coatom_mem_F2 {n : Nat} (S : H5Setup n) (i : Fin 3) :
    S.M.avoidSet (S.x i) ∈ S.F2 := by
  unfold F2; rw [List.mem_filter]
  refine ⟨S.M.avoidSet_mem (S.x i), ?_⟩
  have hne01 : S.x 0 ≠ S.x 1 := fun h => by have := S.hx_inj 0 1 h; contradiction
  have hne02 : S.x 0 ≠ S.x 2 := fun h => by have := S.hx_inj 0 2 h; contradiction
  have hne12 : S.x 1 ≠ S.x 2 := fun h => by have := S.hx_inj 1 2 h; contradiction
  have hc := fun a b (hab : a ≠ b) =>
    S.M.crit_coatom (S.hx_crit a) (S.x b) (S.M.crit_active (S.hx_crit b)) (fun h => hab (S.hx_inj b a h).symm)
  unfold supp3
  refine fin3_cases (P := fun idx =>
      (((if S.M.avoidSet (S.x idx) (S.x 0) = true then 1 else 0) +
        (if S.M.avoidSet (S.x idx) (S.x 1) = true then 1 else 0) +
        (if S.M.avoidSet (S.x idx) (S.x 2) = true then 1 else 0)) == 2) = true) ?_ ?_ ?_ i
  · simp [S.M.avoidSet_self, hc 0 1 (by decide), hc 0 2 (by decide)]
  · simp [S.M.avoidSet_self, hc 1 0 (by decide), hc 1 2 (by decide)]
  · simp [S.M.avoidSet_self, hc 2 0 (by decide), hc 2 1 (by decide)]

theorem freq_F2_ge_three {n : Nat} (S : H5Setup n) {v : Fin n} (hv : v ∈ S.RList) :
    3 ≤ freq S.F2 v := by
  rcases (S.mem_RList_iff v).mp hv with ⟨hv_act, hv_ne⟩
  have hmem : ∀ i ∈ finList 3, S.M.avoidSet (S.x i) ∈ S.F2.filter (fun A => A v) := by
    intro i _
    rw [List.mem_filter]
    exact ⟨S.crit_coatom_mem_F2 i, S.M.crit_coatom (S.hx_crit i) v hv_act (hv_ne i)⟩
  have hinj : ∀ i ∈ finList 3, ∀ j ∈ finList 3, S.M.avoidSet (S.x i) = S.M.avoidSet (S.x j) → i = j := by
    intro i _ j _ heq
    apply Classical.byContradiction; intro hij
    exact S.M.avoidSet_ne (S.M.crit_active (S.hx_crit i)) (S.M.crit_active (S.hx_crit j))
      (fun h => hij (S.hx_inj i j h)) heq
  have hle := nodup_length_le_of_inj (finList 3) _ (nodup_finList 3) (fun i => S.M.avoidSet (S.x i)) hmem hinj
  rw [length_finList] at hle
  exact hle

/-- Helper: If `v` maximizes global `freq S.M.F` over a subset `W ⊆ RList`, then `v ∈ C_w` for all `w ∈ W \ {v}`! -/
theorem mem_avoidSet_of_max_freq {n : Nat} (S : H5Setup n) {v w : Fin n}
    (hv : v ∈ S.RList) (hw : w ∈ S.RList) (hne : v ≠ w)
    (hmax : freq S.M.F w ≤ freq S.M.F v) : S.M.avoidSet w v = true := by
  cases h : S.M.avoidSet w v
  · exfalso
    have himp : ∀ A ∈ S.M.F, A v = true → A w = true := by
      intro A hA hAv
      cases hAw : A w
      · have := S.M.avoidSet_ub w hA hAw v hAv; rw [h] at this; contradiction
      · rfl
    rcases S.M.separating ((S.mem_RList_iff v).mp hv).1 ((S.mem_RList_iff w).mp hw).1 hne with ⟨A, hA, hAne⟩
    cases hAv : A v <;> cases hAw : A w
    · exact hAne (hAv.trans hAw.symm)
    · have hlt : freq S.M.F v < freq S.M.F w :=
        length_filter_lt_of_mono_witness S.M.F _ _ himp A hA hAv hAw
      omega
    · have := himp A hA hAv; rw [hAw] at this; contradiction
    · exact hAne (hAv.trans hAw.symm)
  · rfl

/-- Eq. (3): For every `z ∈ YList`, `s(z) + e(z) ≥ d - a + r + 3`! -/
theorem eq3_low_omit {n : Nat} (S : H5Setup n) :
    ∀ z ∈ S.YList, S.dCnt + S.rY + 3 ≤ S.sCnt z + S.eCnt z + S.aCnt := by
  have hYne : S.YList ≠ [] := by intro h; have := S.rY_pos; unfold rY at this; rw [h] at this; simp at this
  let score : Fin n → Nat := fun z => freq S.Low z * (S.M.F.length + 1) + freq S.M.F z
  rcases exists_max_val S.YList hYne score with ⟨z0, hz0, hmax⟩
  have hz0R : z0 ∈ S.RList := ((S.mem_YList_iff z0).mp hz0).1
  have hz0_in_Cw : ∀ w ∈ S.YList.erase z0, S.M.avoidSet w z0 = true := by
    intro w hw
    have hwY : w ∈ S.YList := mem_of_mem_erase hw
    have hwR : w ∈ S.RList := ((S.mem_YList_iff w).mp hwY).1
    have hne : w ≠ z0 := ne_of_mem_erase_nodup S.YList_nodup hw
    cases h : S.M.avoidSet w z0
    · exfalso
      have himp : ∀ A ∈ S.M.F, A z0 = true → A w = true := by
        intro A hA hAz
        cases hAw : A w
        · have := S.M.avoidSet_ub w hA hAw z0 hAz; rw [h] at this; contradiction
        · rfl
      have hL_le : freq S.Low z0 ≤ freq S.Low w :=
        length_filter_mono S.Low _ _ (fun A hA => himp A (List.mem_filter.mp hA).1)
      rcases S.M.separating ((S.mem_RList_iff z0).mp hz0R).1 ((S.mem_RList_iff w).mp hwR).1 (Ne.symm hne) with ⟨A, hA, hAne⟩
      have hF_lt : freq S.M.F z0 < freq S.M.F w := by
        cases hAz : A z0 <;> cases hAw : A w
        · exact absurd (hAz.trans hAw.symm) hAne
        · exact length_filter_lt_of_mono_witness S.M.F _ _ himp A hA hAz hAw
        · have := himp A hA hAz; rw [hAw] at this; contradiction
        · exact absurd (hAz.trans hAw.symm) hAne
      have hsc := hmax w hwY
      have hf_le : freq S.M.F w ≤ S.M.F.length := List.length_filter_le _ _
      have hf_le0 : freq S.M.F z0 ≤ S.M.F.length := List.length_filter_le _ _
      dsimp only [score] at hsc
      have hmul : freq S.Low z0 * (S.M.F.length + 1) ≤ freq S.Low w * (S.M.F.length + 1) :=
        Nat.mul_le_mul_right _ hL_le
      omega
    · rfl
  have hF3_ge := S.freq_F3_ge_of_avoid_witnesses hz0 (S.YList.erase z0)
    (nodup_erase S.YList_nodup) (fun w hw => ((S.mem_YList_iff w).mp (mem_of_mem_erase hw)).1) hz0_in_Cw
  have her := length_erase_of_mem hz0
  have hF2_ge := S.freq_F2_ge_three hz0R
  have hdec := (S.freq_Low_decomp z0).2
  have hft := S.M.freq_le_t z0
  have hlow_z0 : freq S.Low z0 + S.rY + 3 ≤ S.M.halfN := by unfold rY; omega
  intro z hz
  have hsc := hmax z hz
  have hf_le : freq S.M.F z ≤ S.M.F.length := List.length_filter_le _ _
  have hf_le0 : freq S.M.F z0 ≤ S.M.F.length := List.length_filter_le _ _
  dsimp only [score] at hsc
  have hLz : freq S.Low z ≤ freq S.Low z0 := by
    apply Classical.byContradiction; intro hgt
    have h1 : freq S.Low z0 + 1 ≤ freq S.Low z := by omega
    have hmul : (freq S.Low z0 + 1) * (S.M.F.length + 1) ≤ freq S.Low z * (S.M.F.length + 1) :=
      Nat.mul_le_mul_right _ h1
    have hsucc : (freq S.Low z0 + 1) * (S.M.F.length + 1) =
        freq S.Low z0 * (S.M.F.length + 1) + (S.M.F.length + 1) := Nat.succ_mul _ _
    omega
  have hdec_z := (S.freq_Low_decomp z).1
  have hbal := S.low_balance
  omega

/-- `F0` is union-closed and has height `≤ 2` (`NoChain3 S.F0`). -/
theorem F0_uc {n : Nat} (S : H5Setup n) : ∀ A ∈ S.F0, ∀ B ∈ S.F0, cup A B ∈ S.F0 := by
  intro A hA B hB
  rw [S.mem_F0_iff] at hA hB ⊢
  exact ⟨S.M.uc A hA.1 B hB.1, fun i => by simp [cup, hA.2 i, hB.2 i]⟩

theorem F0_no3 {n : Nat} (S : H5Setup n) : NoChain3 S.F0 := by
  intro c1 c2 c3 h1 h2 h3 l12 l23
  rw [S.mem_F0_iff] at h1 h2 h3
  let c4 := cup c3 (S.B 0)
  let c5 := cup c4 (S.B 1)
  let c6 := cup c5 (S.B 2)
  have hc4 : c4 ∈ S.M.F := S.M.uc c3 h3.1 (S.B 0) (S.hB_mem 0)
  have hc5 : c5 ∈ S.M.F := S.M.uc c4 hc4 (S.B 1) (S.hB_mem 1)
  have hc6 : c6 ∈ S.M.F := S.M.uc c5 hc5 (S.B 2) (S.hB_mem 2)
  have l34 : ssub c3 c4 := ssub_of_sub_witness (sub_cup_left _ _) (S.x 0) (h3.2 0) (by simp [c4, cup, S.hB_priv 0 0])
  have l45 : ssub c4 c5 := ssub_of_sub_witness (sub_cup_left _ _) (S.x 1)
    (by simp [c4, cup, h3.2 1, S.hB_priv 0 1]) (by simp [c5, cup, S.hB_priv 1 1])
  have l56 : ssub c5 c6 := ssub_of_sub_witness (sub_cup_left _ _) (S.x 2)
    (by simp [c5, c4, cup, h3.2 2, S.hB_priv 0 2, S.hB_priv 1 2]) (by simp [c6, cup, S.hB_priv 2 2])
  exact S.M.no6 c1 c2 c3 c4 c5 c6 h1.1 h2.1 h3.1 hc4 hc5 hc6 l12 l23 l34 l45 l56

/-- Structure of `F0` when `aCnt ≥ 2`: `M0 = ⋃ F0` satisfies `M0 u = S.isY u` (so `M0 = Y`),
    proper complements `Y \ A0` are pairwise disjoint, and ALWAYS `aCnt ≤ rY + 1` and `eCnt z ≤ 1`! -/
theorem eq4_F0_structure {n : Nat} (S : H5Setup n) :
    S.aCnt ≤ S.rY + 1 ∧
    (∀ z ∈ S.YList, S.eCnt z ≤ 1) ∧
    (2 ≤ S.aCnt → ∃ M0 ∈ S.F0, (∀ A0 ∈ S.F0, sub A0 M0) ∧
      (∀ u : Fin n, M0 u = true ↔ u ∈ S.YList) ∧
      (∀ A1 ∈ S.F0, A1 ≠ M0 → ∀ A2 ∈ S.F0, A2 ≠ M0 →
        ∀ z ∈ S.YList, A1 z = false → A2 z = false → A1 = A2)) := by
  by_cases ha2 : 2 ≤ S.aCnt
  · have hne : S.F0 ≠ [] := by intro h; unfold aCnt at ha2; rw [h] at ha2; simp at ha2
    rcases height2_card_le S.F0 (S.M.nodup.filter _) hne S.F0_uc S.F0_no3 with ⟨M0, hM0, hM0_ub, hcard_le⟩
    have hM0_subY : ∀ u : Fin n, M0 u = true → u ∈ S.YList := fun u hu => S.F0_sub_Y hM0 hu
    have hcard_M0_le : cardS M0 ≤ S.rY := by
      unfold cardS rY YList
      exact length_filter_mono (finList n) (fun u => M0 u) S.isY (fun u _ hu => (List.mem_filter.mp (hM0_subY u hu)).2)
    have ha_le : S.aCnt ≤ S.rY + 1 := by unfold aCnt; omega
    -- Disjoint complements of proper members of F0 in M0
    have hdisj0 : ∀ A1 ∈ S.F0, A1 ≠ M0 → ∀ A2 ∈ S.F0, A2 ≠ M0 →
        ∀ z : Fin n, M0 z = true → A1 z = false → A2 z = false → A1 = A2 := by
      intro A1 h1 h1ne A2 h2 h2ne z hMz h1z h2z
      apply Classical.byContradiction; intro h12
      let U12 := cup A1 A2
      have hU : U12 ∈ S.F0 := S.F0_uc A1 h1 A2 h2
      have hUlt : ssub U12 M0 := ssub_of_sub_witness (hM0_ub U12 hU) z (by simp [U12, cup, h1z, h2z]) hMz
      by_cases h1U : A1 = U12
      · exact S.F0_no3 A2 A1 M0 h2 h1 hM0 ⟨by rw [h1U]; exact sub_cup_right A1 A2, Ne.symm h12⟩ (by rw [h1U]; exact hUlt)
      · exact S.F0_no3 A1 U12 M0 h1 hU hM0 ⟨sub_cup_left A1 A2, h1U⟩ hUlt
    -- There exists a proper A0 < M0 in F0 (since aCnt ≥ 2)
    have hex_prop : ∃ A0 ∈ S.F0, ssub A0 M0 := by
      apply Classical.byContradiction; intro hno
      have hle1 : S.F0.length ≤ 1 := by
        apply nodup_le_one_of_eq S.F0 (S.M.nodup.filter _)
        intro A hA B hB
        have hAM : A = M0 := by
          apply Classical.byContradiction; intro hneA; exact hno ⟨A, hA, ⟨hM0_ub A hA, hneA⟩⟩
        have hBM : B = M0 := by
          apply Classical.byContradiction; intro hneB; exact hno ⟨B, hB, ⟨hM0_ub B hB, hneB⟩⟩
        exact hAM.trans hBM.symm
      unfold aCnt at ha2; omega
    rcases hex_prop with ⟨A0, hA0, hA0M0⟩
    -- For every i and A ∈ Fi i, cup M0 A = Mi i!
    have hM0_cup_A : ∀ (i : Fin 3) (A : SetV n), A ∈ S.Fi i → cup M0 A = S.Mi i := by
      intro i A hA
      apply Classical.byContradiction; intro hneM
      have hU_mem : cup M0 A ∈ S.Gi i := S.Gi_uc i M0 (S.F0_sub_Gi i hM0) A (S.Fi_sub_Gi i hA)
      have hM0_lt_U : ssub M0 (cup M0 A) := ssub_of_sub_witness (sub_cup_left M0 A) (S.x i)
        (((S.mem_F0_iff M0).mp hM0).2 i) (by simp [cup, ((S.mem_Fi_iff i A).mp hA).2 i])
      exact S.Gi_no4 i A0 M0 (cup M0 A) (S.Mi i)
        (S.F0_sub_Gi i hA0) (S.F0_sub_Gi i hM0) hU_mem (S.Mi_mem_Gi i)
        hA0M0 hM0_lt_U ⟨S.Mi_ub i hU_mem, hneM⟩
    -- Prove M0 = Y!
    have hY_sub_M0 : ∀ z ∈ S.YList, M0 z = true := by
      intro z hz
      cases hMz : M0 z
      · exfalso
        have hsz0 : S.sCnt z = 0 := by
          have hsi0 : ∀ i : Fin 3, S.siCnt i z = 0 := by
            intro i; unfold siCnt
            have hnil : (S.Fi i).filter (fun A => !A z) = [] := by
              cases hf : (S.Fi i).filter (fun A => !A z) with
              | nil => rfl
              | cons A _ =>
                exfalso
                have hm : A ∈ (S.Fi i).filter (fun X => !X z) := by rw [hf]; simp
                rw [List.mem_filter] at hm
                have hMz' := congrFun (hM0_cup_A i A hm.1) z
                have hMiz : S.Mi i z = true := ((S.mem_YList_iff z).mp hz).2 i
                have hAz : A z = false := by simpa using hm.2
                simp [cup, hMz, hAz, hMiz] at hMz'
            rw [hnil]; rfl
          unfold sCnt; rw [hsi0 0, hsi0 1, hsi0 2]
        have hez : S.eCnt z = S.aCnt := by
          unfold eCnt aCnt
          have hfill : S.F0.filter (fun A => !A z) = S.F0 := by
            have hgen : ∀ (L : List (SetV n)), (∀ A ∈ L, A z = false) → L.filter (fun A => !A z) = L := by
              intro L hall; induction L with | nil => rfl | cons A tl ih =>
                simp [List.filter, hall A (by simp), ih (fun X hX => hall X (List.mem_cons_of_mem A hX))]
            apply hgen S.F0; intro A hA
            cases hAz : A z
            · rfl
            · have := hM0_ub A hA z hAz; rw [hMz] at this; contradiction
          rw [hfill]
        have heq3 := S.eq3_low_omit z hz
        have hd_ge := S.dCnt_ge_R_plus_one
        have hr_le := S.YList_len_le_RList
        omega
      · rfl
    have he_le1 : ∀ z ∈ S.YList, S.eCnt z ≤ 1 := by
      intro z hz
      unfold eCnt
      apply nodup_le_one_of_eq _ ((S.M.nodup.filter _).filter _)
      intro A1 h1 A2 h2
      rw [List.mem_filter] at h1 h2
      have hMz := hY_sub_M0 z hz
      have h1z : A1 z = false := by simpa using h1.2
      have h2z : A2 z = false := by simpa using h2.2
      have h1ne : A1 ≠ M0 := fun h => by rw [h, hMz] at h1z; contradiction
      have h2ne : A2 ≠ M0 := fun h => by rw [h, hMz] at h2z; contradiction
      exact hdisj0 A1 h1.1 h1ne A2 h2.1 h2ne z hMz h1z h2z
    refine ⟨ha_le, he_le1, fun _ => ⟨M0, hM0, hM0_ub, fun u => ⟨hM0_subY u, hY_sub_M0 u⟩,
      fun A1 h1 h1ne A2 h2 h2ne z hz => hdisj0 A1 h1 h1ne A2 h2 h2ne z (hY_sub_M0 z hz)⟩⟩
  · -- aCnt ≤ 1
    have hr := S.rY_pos
    refine ⟨by omega, fun z _ => ?_, fun h => by omega⟩
    have hle : S.eCnt z ≤ S.aCnt := List.length_filter_le _ _
    omega

/-! ### Section 3: Complement-Side Structure (`Amax i u ∈ Fi i`), Representatives `Ni`, & Counting Rule -/

/-- For `u ∈ YList` and `i : Fin 3` with `siCnt i u > 0`, `Amax i u` is the union of all `A ∈ Fi i`
    omitting `u` (the exact preimage of `L_i(u) = Y \ Amax i u`!). -/
theorem exists_Amax {n : Nat} (S : H5Setup n) (i : Fin 3) (u : Fin n) (hpos : 1 ≤ S.siCnt i u) :
    ∃ Am ∈ S.Fi i, Am u = false ∧
      (∀ A ∈ S.Fi i, A u = false → sub A Am) ∧
      (∀ w : Fin n, Am w = true → ∃ A ∈ S.Fi i, A u = false ∧ A w = true) := by
  let subL := (S.Fi i).filter (fun A => !A u)
  have hne : subL ≠ [] := by intro h; unfold siCnt at hpos; unfold subL at h; rw [h] at hpos; simp at hpos
  have hFi_uc : ∀ A ∈ S.Fi i, ∀ B ∈ S.Fi i, cup A B ∈ S.Fi i := by
    intro A hA B hB; rw [S.mem_Fi_iff] at hA hB ⊢
    exact ⟨S.M.uc A hA.1 B hB.1, fun j => by simp [cup, hA.2 j, hB.2 j]⟩
  rcases list_union_mem (S.Fi i) hFi_uc subL (fun A hA => (List.mem_filter.mp hA).1) hne with
    ⟨Am, hAm, hAm_ub, hAm_wit⟩
  have hAm_u : Am u = false := by
    cases h : Am u
    · rfl
    · rcases hAm_wit u h with ⟨A, hA, hAu⟩; have := (List.mem_filter.mp hA).2; simp [hAu] at this
  refine ⟨Am, hAm, hAm_u, fun A hA hAu => hAm_ub A (List.mem_filter.mpr ⟨hA, by simp [hAu]⟩), ?_⟩
  intro w hw; rcases hAm_wit w hw with ⟨A, hA, hAw⟩; rw [List.mem_filter] at hA
  exact ⟨A, hA.1, by simpa using hA.2, hAw⟩

noncomputable def Amax {n : Nat} (S : H5Setup n) (i : Fin 3) (u : Fin n) : SetV n :=
  if h : 1 ≤ S.siCnt i u then Classical.choose (S.exists_Amax i u h) else S.Mi i

theorem Amax_spec {n : Nat} (S : H5Setup n) (i : Fin 3) (u : Fin n) (hpos : 1 ≤ S.siCnt i u) :
    S.Amax i u ∈ S.Fi i ∧ S.Amax i u u = false ∧
    (∀ A ∈ S.Fi i, A u = false → sub A (S.Amax i u)) ∧
    (∀ w : Fin n, S.Amax i u w = true → ∃ A ∈ S.Fi i, A u = false ∧ A w = true) := by
  have hdef : S.Amax i u = Classical.choose (S.exists_Amax i u hpos) := dif_pos hpos
  rw [hdef]; exact Classical.choose_spec (S.exists_Amax i u hpos)

/-- Every `L_i(u) = {w ∈ YList : Amax i u w = false}` has size `LiCard i u`! -/
noncomputable def LiCard {n : Nat} (S : H5Setup n) (i : Fin 3) (u : Fin n) : Nat :=
  (S.YList.filter (fun w => !S.Amax i u w)).length

/-- Crucial height-3 properties of `Amax i u` (exact mirror of Section 3 of the proof!):
    1. Proper subsets `A < Amax i u` in `Fi i` have pairwise disjoint differences `Amax i u \ A` inside `YList ∩ Amax i u`!
    2. Hence `siCnt i u + LiCard i u ≤ rY + 1` (and `siCnt i u ≤ rY`).
    3. If `siCnt i u ≥ 2`, `Amax i u` is maximal proper below `Mi i` in `Fi i`! -/
theorem Amax_disjoint_diffs {n : Nat} (S : H5Setup n) (i : Fin 3) {u : Fin n}
    (hu : u ∈ S.YList) (hpos : 1 ≤ S.siCnt i u) :
    ∀ A1 ∈ S.Fi i, A1 u = false → A1 ≠ S.Amax i u →
    ∀ A2 ∈ S.Fi i, A2 u = false → A2 ≠ S.Amax i u →
    ∀ w ∈ S.YList, S.Amax i u w = true → A1 w = false → A2 w = false → A1 = A2 := by
  rcases S.Amax_spec i u hpos with ⟨hAm_mem, hAm_u, hAm_ub, _⟩
  have hAm_lt_Mi : ssub (S.Amax i u) (S.Mi i) :=
    ssub_of_sub_witness (S.Mi_ub i (S.Fi_sub_Gi i hAm_mem)) u hAm_u (((S.mem_YList_iff u).mp hu).2 i)
  intro A1 h1 h1u h1ne A2 h2 h2u h2ne w _ hAmw h1w h2w
  apply Classical.byContradiction; intro h12
  let U12 := cup A1 A2
  have hU_Fi : U12 ∈ S.Fi i := by
    rw [S.mem_Fi_iff] at h1 h2 ⊢
    exact ⟨S.M.uc A1 h1.1 A2 h2.1, fun j => by simp [U12, cup, h1.2 j, h2.2 j]⟩
  have hU_lt : ssub U12 (S.Amax i u) :=
    ssub_of_sub_witness (cup_sub (hAm_ub A1 h1 h1u) (hAm_ub A2 h2 h2u)) w (by simp [U12, cup, h1w, h2w]) hAmw
  by_cases h1U : A1 = U12
  · exact S.Gi_no4 i A2 A1 (S.Amax i u) (S.Mi i)
      (S.Fi_sub_Gi i h2) (S.Fi_sub_Gi i h1) (S.Fi_sub_Gi i hAm_mem) (S.Mi_mem_Gi i)
      ⟨by rw [h1U]; exact sub_cup_right A1 A2, Ne.symm h12⟩ (by rw [h1U]; exact hU_lt) hAm_lt_Mi
  · exact S.Gi_no4 i A1 U12 (S.Amax i u) (S.Mi i)
      (S.Fi_sub_Gi i h1) (S.Fi_sub_Gi i hU_Fi) (S.Fi_sub_Gi i hAm_mem) (S.Mi_mem_Gi i)
      ⟨sub_cup_left A1 A2, h1U⟩ hU_lt hAm_lt_Mi

theorem Amax_maximal_proper_of_ge2 {n : Nat} (S : H5Setup n) (i : Fin 3) {u : Fin n}
    (hu : u ∈ S.YList) (hge2 : 2 ≤ S.siCnt i u) :
    ∀ X ∈ S.Fi i, sub (S.Amax i u) X → X = S.Amax i u ∨ X = S.Mi i := by
  rcases S.Amax_spec i u (by omega) with ⟨hAm_mem, hAm_u, hAm_ub, _⟩
  -- Since siCnt i u ≥ 2, there exists A0 < Amax i u in Fi i!
  have hex0 : ∃ A0 ∈ S.Fi i, ssub A0 (S.Amax i u) := by
    apply Classical.byContradiction; intro hno
    have hle1 : ((S.Fi i).filter (fun A => !A u)).length ≤ 1 := by
      apply nodup_le_one_of_eq _ ((S.M.nodup.filter _).filter _)
      intro A hA B hB; rw [List.mem_filter] at hA hB
      have hAu : A u = false := by simpa using hA.2
      have hBu : B u = false := by simpa using hB.2
      have eA : A = S.Amax i u := by
        apply Classical.byContradiction; intro hne; exact hno ⟨A, hA.1, ⟨hAm_ub A hA.1 hAu, hne⟩⟩
      have eB : B = S.Amax i u := by
        apply Classical.byContradiction; intro hne; exact hno ⟨B, hB.1, ⟨hAm_ub B hB.1 hBu, hne⟩⟩
      exact eA.trans eB.symm
    unfold siCnt at hge2; omega
  rcases hex0 with ⟨A0, hA0, hA0_lt⟩
  intro X hX hsub
  by_cases h1 : X = S.Amax i u
  · exact Or.inl h1
  · by_cases h2 : X = S.Mi i
    · exact Or.inr h2
    · exfalso
      exact S.Gi_no4 i A0 (S.Amax i u) X (S.Mi i)
        (S.Fi_sub_Gi i hA0) (S.Fi_sub_Gi i hAm_mem) (S.Fi_sub_Gi i hX) (S.Mi_mem_Gi i)
        hA0_lt ⟨hsub, Ne.symm h1⟩ ⟨S.Mi_ub i (S.Fi_sub_Gi i hX), h2⟩

/-- Symmetry of minimal nonempty complements: if `siCnt i u ≥ 2` and `siCnt i v ≥ 2`, then
    `Amax i u v = false ↔ Amax i v u = false` (i.e. `v ∈ L_i(u) ↔ u ∈ L_i(v)`!). -/
theorem Amax_symm_of_ge2 {n : Nat} (S : H5Setup n) (i : Fin 3) {u v : Fin n}
    (hu : u ∈ S.YList) (hv : v ∈ S.YList) (hgu : 2 ≤ S.siCnt i u) (hgv : 2 ≤ S.siCnt i v) :
    S.Amax i u v = false ↔ S.Amax i v u = false := by
  have hdir : ∀ a b : Fin n, a ∈ S.YList → b ∈ S.YList → 2 ≤ S.siCnt i a → 2 ≤ S.siCnt i b →
      S.Amax i a b = false → S.Amax i b a = false := by
    intro a b ha hb hga hgb hab
    rcases S.Amax_spec i a (by omega) with ⟨hAa, hAa_a, _, _⟩
    rcases S.Amax_spec i b (by omega) with ⟨hAb, hAb_b, hAb_ub, _⟩
    have hsub : sub (S.Amax i a) (S.Amax i b) := hAb_ub (S.Amax i a) hAa hab
    rcases S.Amax_maximal_proper_of_ge2 i ha hga (S.Amax i b) hAb hsub with heq | heqM
    · rw [heq]; exact hAa_a
    · exfalso; have := ((S.mem_YList_iff b).mp hb).2 i; rw [← heqM, hAb_b] at this; contradiction
  exact ⟨hdir u v hu hv hgu hgv, hdir v u hv hu hgv hgu⟩

/-- Representative construction `Ni`: for fixed `u ∈ YList` and `i : Fin 3`,
    build a sublist `Ni` of `YList` with `|Ni| = siCnt i u - 1` (or 0 if `siCnt i u = 0`),
    an explicit witness map `repA i u w ∈ Fi i` for each `w ∈ Ni`, AND the bound `siCnt i u + LiCard i u ≤ rY + 1`! -/
theorem exists_reps_Ni {n : Nat} (S : H5Setup n) (i : Fin 3) {u : Fin n} (hu : u ∈ S.YList) :
    (1 ≤ S.siCnt i u → S.siCnt i u + S.LiCard i u ≤ S.rY + 1) ∧
    S.siCnt i u ≤ S.rY ∧
    ∃ (Ni : List (Fin n)) (repA : Fin n → SetV n),
      Ni.Nodup ∧
      (∀ w ∈ Ni, w ∈ S.YList ∧ w ≠ u ∧ S.Amax i u w = true) ∧
      (S.siCnt i u = 0 → Ni = []) ∧
      (1 ≤ S.siCnt i u → Ni.length + 1 = S.siCnt i u) ∧
      (∀ w ∈ Ni, repA w ∈ S.Fi i ∧ repA w u = false ∧ repA w ≠ S.Amax i u ∧ repA w w = false) ∧
      (∀ w1 ∈ Ni, ∀ w2 ∈ Ni, w1 ≠ w2 → repA w1 ≠ repA w2 ∧ repA w2 w1 = true) := by
  by_cases hpos : 1 ≤ S.siCnt i u
  · rcases S.Amax_spec i u hpos with ⟨hAm_mem, hAm_u, hAm_ub, _⟩
    let propL := ((S.Fi i).filter (fun A => !A u)).filter (fun A => !(A == S.Amax i u))
    have hsp := length_filter_split ((S.Fi i).filter (fun A => !A u)) (fun A => A == S.Amax i u)
    have hAm_in : S.Amax i u ∈ (S.Fi i).filter (fun A => !A u) := List.mem_filter.mpr ⟨hAm_mem, by simp [hAm_u]⟩
    have hAm_cnt : (((S.Fi i).filter (fun A => !A u)).filter (fun A => A == S.Amax i u)).length = 1 := by
      have hge : 1 ≤ (((S.Fi i).filter (fun A => !A u)).filter (fun A => A == S.Amax i u)).length := by
        have hm : S.Amax i u ∈ ((S.Fi i).filter (fun A => !A u)).filter (fun A => A == S.Amax i u) :=
          List.mem_filter.mpr ⟨hAm_in, beq_self_eq_true _⟩
        cases h : ((S.Fi i).filter (fun A => !A u)).filter (fun A => A == S.Amax i u) with
        | nil => rw [h] at hm; simp at hm | cons _ _ => simp
      have hle : (((S.Fi i).filter (fun A => !A u)).filter (fun A => A == S.Amax i u)).length ≤ 1 := by
        apply nodup_le_one_of_eq _ (((S.M.nodup.filter _).filter _).filter _)
        intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
      omega
    have hplen : propL.length + 1 = S.siCnt i u := by unfold propL siCnt; omega
    -- Every A ∈ propL has a witness w ∈ YList with Amax i u w = true and A w = false!
    have hex_w : ∀ A ∈ propL, ∃ w ∈ S.YList, S.Amax i u w = true ∧ A w = false := by
      intro A hA
      unfold propL at hA; rw [List.mem_filter, List.mem_filter] at hA
      have hAu : A u = false := by simpa using hA.1.2
      have hAne : A ≠ S.Amax i u := by intro h; subst h; simp at hA
      apply Classical.byContradiction; intro hno
      apply hAne
      apply S.Fi_eq_of_agree_on_Y hA.1.1 hAm_mem
      intro w hwY
      have hsub := hAm_ub A hA.1.1 hAu w
      cases hAw : A w <;> cases hAmw : S.Amax i u w
      · rfl
      · exfalso; exact hno ⟨w, hwY, hAmw, hAw⟩
      · have := hsub hAw; rw [hAmw] at this; contradiction
      · rfl
    let pickW : SetV n → Fin n := fun A =>
      if h : A ∈ propL then Classical.choose (hex_w A h) else u
    have hpick_spec : ∀ A (hA : A ∈ propL),
        pickW A ∈ S.YList ∧ S.Amax i u (pickW A) = true ∧ A (pickW A) = false := by
      intro A hA
      have hdef : pickW A = Classical.choose (hex_w A hA) := dif_pos hA
      rw [hdef]; exact Classical.choose_spec (hex_w A hA)
    have hpick_inj : ∀ A1 ∈ propL, ∀ A2 ∈ propL, pickW A1 = pickW A2 → A1 = A2 := by
      intro A1 h1 A2 h2 heq
      have s1 := hpick_spec A1 h1
      have s2 := hpick_spec A2 h2
      have hA2w : A2 (pickW A1) = false := by rw [heq]; exact s2.2.2
      unfold propL at h1 h2; rw [List.mem_filter, List.mem_filter] at h1 h2
      exact S.Amax_disjoint_diffs i hu hpos
        A1 h1.1.1 (by simpa using h1.1.2) (fun h => by subst h; simp at h1)
        A2 h2.1.1 (by simpa using h2.1.2) (fun h => by subst h; simp at h2)
        (pickW A1) s1.1 s1.2.1 s1.2.2 hA2w
    -- Bound propL.length ≤ |YList ∩ Amax i u| = rY - LiCard i u!
    have hle_Y : propL.length ≤ (S.YList.filter (fun w => S.Amax i u w)).length := by
      apply nodup_length_le_of_inj propL _ (((S.M.nodup.filter _).filter _).filter _) pickW
      · intro A hA; rw [List.mem_filter]; exact ⟨(hpick_spec A hA).1, (hpick_spec A hA).2.1⟩
      · exact hpick_inj
    have hYsp := length_filter_split S.YList (fun w => S.Amax i u w)
    have hLi_pos : 1 ≤ S.LiCard i u := by
      unfold LiCard
      have hm : u ∈ S.YList.filter (fun w => !S.Amax i u w) := List.mem_filter.mpr ⟨hu, by simp [hAm_u]⟩
      cases h : S.YList.filter (fun w => !S.Amax i u w) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
    have hbound : S.siCnt i u + S.LiCard i u ≤ S.rY + 1 := by unfold LiCard rY at *; omega
    -- Build Ni = propL.map pickW
    let Ni := propL.map pickW
    have hNi_nd : Ni.Nodup := by
      have hgen : ∀ (L : List (SetV n)), L.Nodup → (∀ A ∈ L, A ∈ propL) → (L.map pickW).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons A tl ih =>
          intro hnd hsub; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun X hX => hsub X (List.mem_cons_of_mem A hX))⟩
          intro hm; rcases List.mem_map.mp hm with ⟨B, hB, hBA⟩
          have := hpick_inj B (hsub B (List.mem_cons_of_mem A hB)) A (hsub A (by simp)) hBA
          subst this; exact hnd.1 hB
      exact hgen propL (((S.M.nodup.filter _).filter _).filter _) (fun _ h => h)
    have hNi_len : Ni.length + 1 = S.siCnt i u := by simp [Ni, List.length_map, hplen]
    have hex_pre : ∀ w ∈ Ni, ∃ A ∈ propL, pickW A = w := fun w hw => List.mem_map.mp hw
    let repA : Fin n → SetV n := fun w =>
      if h : w ∈ Ni then Classical.choose (hex_pre w h) else S.Mi i
    refine ⟨fun _ => hbound, by omega, Ni, repA, hNi_nd, ?_, fun h0 => by omega, fun _ => hNi_len, ?_, ?_⟩
    · intro w hw
      rcases List.mem_map.mp hw with ⟨A, hA, rfl⟩
      have sp := hpick_spec A hA
      exact ⟨sp.1, fun h => by rw [h, hAm_u] at sp; exact absurd sp.2.1 (by decide), sp.2.1⟩
    · intro w hw
      have hdef : repA w = Classical.choose (hex_pre w hw) := dif_pos hw
      have hcs := Classical.choose_spec (hex_pre w hw)
      have hA_prop := hcs.1
      have hpw : pickW (repA w) = w := by rw [hdef]; exact hcs.2
      have sp := hpick_spec (repA w) (by rw [hdef]; exact hA_prop)
      rw [hpw] at sp
      unfold propL at hA_prop; rw [List.mem_filter, List.mem_filter] at hA_prop
      rw [hdef]
      exact ⟨hA_prop.1.1, by simpa using hA_prop.1.2, fun h => by rw [h] at hA_prop; simp at hA_prop, by rw [← hdef]; exact sp.2.2⟩
    · intro w1 hw1 w2 hw2 hne12
      have hdef1 : repA w1 = Classical.choose (hex_pre w1 hw1) := dif_pos hw1
      have hdef2 : repA w2 = Classical.choose (hex_pre w2 hw2) := dif_pos hw2
      have hcs1 := Classical.choose_spec (hex_pre w1 hw1)
      have hcs2 := Classical.choose_spec (hex_pre w2 hw2)
      have hA1p : repA w1 ∈ propL := by rw [hdef1]; exact hcs1.1
      have hA2p : repA w2 ∈ propL := by rw [hdef2]; exact hcs2.1
      have hpw1 : pickW (repA w1) = w1 := by rw [hdef1]; exact hcs1.2
      have hpw2 : pickW (repA w2) = w2 := by rw [hdef2]; exact hcs2.2
      have hneA : repA w1 ≠ repA w2 := fun h => hne12 (by rw [← hpw1, ← hpw2, h])
      refine ⟨hneA, ?_⟩
      cases h21 : repA w2 w1
      · exfalso
        have sp1 := hpick_spec (repA w1) hA1p
        rw [hpw1] at sp1
        unfold propL at hA1p hA2p; rw [List.mem_filter, List.mem_filter] at hA1p hA2p
        exact hneA (S.Amax_disjoint_diffs i hu hpos
          (repA w1) hA1p.1.1 (by simpa using hA1p.1.2) (fun h => by rw [h] at hA1p; simp at hA1p)
          (repA w2) hA2p.1.1 (by simpa using hA2p.1.2) (fun h => by rw [h] at hA2p; simp at hA2p)
          w1 sp1.1 sp1.2.1 sp1.2.2 h21)
      · rfl
  · -- siCnt i u = 0
    have hz : S.siCnt i u = 0 := by omega
    refine ⟨fun h => by omega, by omega, [], fun _ => S.Mi i, List.nodup_nil,
      fun _ h => by simp at h, fun _ => rfl, fun h => by omega,
      fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Section 3 Counting Rule (Per-Pair Core Lemma):
    Fix distinct `i, j : Fin 3`, `u, v ∈ YList`, representatives `(Ni, repAi)` and `(Nj, repAj)` at `u`.
    Let `common = Ni.filter (fun w => Nj.elem w)` (`|common| = |N_i ∩ N_j|`).
    If `v ∉ L_i(u) ∩ L_j(u)` (meaning `Amax i u v = true ∨ Amax j u v = true`), then:
    1. Every `A ∈ Fij i j` constructed from `common` or `(Amax i u, Amax j u)` omits `u` (so ≠ critical coatom `C_{x_k}`)!
    2. `((S.Fij i j).filter (fun A => !A u && A v)).length ≥ common.length`!
    3. Moreover, if `1 ≤ siCnt i u`, `1 ≤ siCnt j u`, and NO `w ∈ common` has `(repAi w v = false ∧ repAj w v = false)`,
       then `((S.Fij i j).filter (fun A => !A u && A v)).length ≥ common.length + 1`! -/
theorem pair_counting_rule {n : Nat} (S : H5Setup n) {i j : Fin 3} (hij : i ≠ j)
    {u v : Fin n} (hu : u ∈ S.YList) (hv : v ∈ S.YList)
    (Ni Nj : List (Fin n)) (repAi repAj : Fin n → SetV n)
    (hNi_nd : Ni.Nodup)
    (hNi_sub : ∀ w ∈ Ni, w ∈ S.YList ∧ w ≠ u ∧ S.Amax i u w = true)
    (hNi_nil : S.siCnt i u = 0 → Ni = [])
    (hNi_rep : ∀ w ∈ Ni, repAi w ∈ S.Fi i ∧ repAi w u = false ∧ repAi w ≠ S.Amax i u ∧ repAi w w = false)
    (hNi_disj : ∀ w1 ∈ Ni, ∀ w2 ∈ Ni, w1 ≠ w2 → repAi w1 ≠ repAi w2 ∧ repAi w2 w1 = true)
    (hNj_sub : ∀ w ∈ Nj, w ∈ S.YList ∧ w ≠ u ∧ S.Amax j u w = true)
    (hNj_nil : S.siCnt j u = 0 → Nj = [])
    (hNj_rep : ∀ w ∈ Nj, repAj w ∈ S.Fi j ∧ repAj w u = false ∧ repAj w ≠ S.Amax j u ∧ repAj w w = false)
    (hNj_disj : ∀ w1 ∈ Nj, ∀ w2 ∈ Nj, w1 ≠ w2 → repAj w1 ≠ repAj w2 ∧ repAj w2 w1 = true) :
    let common := Ni.filter (fun w => Nj.elem w)
    let tgt := (S.Fij i j).filter (fun A => !A u && A v)
    ((S.Amax i u v = true ∨ S.Amax j u v = true) → common.length ≤ tgt.length) ∧
    (1 ≤ S.siCnt i u → 1 ≤ S.siCnt j u → (S.Amax i u v = true ∨ S.Amax j u v = true) →
      (∀ w ∈ common, repAi w v = true ∨ repAj w v = true) → common.length + 1 ≤ tgt.length) := by
  intro common tgt
  have hcup_Fij : ∀ A ∈ S.Fi i, ∀ B ∈ S.Fi j, cup A B ∈ S.Fij i j := by
    intro A hA B hB
    rw [S.mem_Fi_iff] at hA hB; rw [S.mem_Fij_iff]
    refine ⟨S.M.uc A hA.1 B hB.1, fun m => ?_⟩
    simp [cup, hA.2 m, hB.2 m]
  have hphi_mem : ∀ w ∈ common, cup (repAi w) (repAj w) ∈ S.Fij i j ∧ cup (repAi w) (repAj w) u = false := by
    intro w hw
    have hwi : w ∈ Ni := (List.mem_filter.mp hw).1
    have hwj : w ∈ Nj := List.elem_iff.mp (List.mem_filter.mp hw).2
    have ri := hNi_rep w hwi; have rj := hNj_rep w hwj
    exact ⟨hcup_Fij _ ri.1 _ rj.1, by simp [cup, ri.2.1, rj.2.1]⟩
  have hphi_inj : ∀ w1 ∈ common, ∀ w2 ∈ common,
      cup (repAi w1) (repAj w1) = cup (repAi w2) (repAj w2) → w1 = w2 := by
    intro w1 hw1 w2 hw2 heq
    apply Classical.byContradiction; intro hne
    have hw1i : w1 ∈ Ni := (List.mem_filter.mp hw1).1
    have hw1j : w1 ∈ Nj := List.elem_iff.mp (List.mem_filter.mp hw1).2
    have hw2i : w2 ∈ Ni := (List.mem_filter.mp hw2).1
    have hval := congrFun heq w1
    have h1false : cup (repAi w1) (repAj w1) w1 = false := by
      simp [cup, (hNi_rep w1 hw1i).2.2.2, (hNj_rep w1 hw1j).2.2.2]
    have h2true : cup (repAi w2) (repAj w2) w1 = true := by
      simp [cup, (hNi_disj w1 hw1i w2 hw2i hne).2]
    rw [h1false, h2true] at hval; contradiction
  have hmin_distinct : 1 ≤ S.siCnt i u → 1 ≤ S.siCnt j u →
      ∀ w ∈ common, cup (repAi w) (repAj w) ≠ cup (S.Amax i u) (S.Amax j u) := by
    intro hpi hpj w hw heq
    have hwi : w ∈ Ni := (List.mem_filter.mp hw).1
    have hwj : w ∈ Nj := List.elem_iff.mp (List.mem_filter.mp hw).2
    have hval := congrFun heq w
    have h1 : cup (repAi w) (repAj w) w = false := by
      simp [cup, (hNi_rep w hwi).2.2.2, (hNj_rep w hwj).2.2.2]
    have h2 : cup (S.Amax i u) (S.Amax j u) w = true := by
      simp [cup, (hNi_sub w hwi).2.2]
    rw [h1, h2] at hval; contradiction
  constructor
  · intro hv_good
    by_cases hcnil : common = []
    · rw [hcnil]; simp
    · -- common nonempty => siCnt i u ≥ 1 and siCnt j u ≥ 1!
      have hpi : 1 ≤ S.siCnt i u := by
        apply Classical.byContradiction; intro h0
        have hNi0 := hNi_nil (by omega)
        apply hcnil; unfold common; rw [hNi0]; rfl
      have hpj : 1 ≤ S.siCnt j u := by
        apply Classical.byContradiction; intro h0
        have hNj0 := hNj_nil (by omega)
        cases hc : common with
        | nil => exact hcnil hc
        | cons w _ =>
          have hw : w ∈ common := by rw [hc]; simp
          have hwj : w ∈ Nj := List.elem_iff.mp (List.mem_filter.mp hw).2
          rw [hNj0] at hwj; simp at hwj
      rcases S.Amax_spec i u hpi with ⟨hAi_mem, hAi_u, _, _⟩
      rcases S.Amax_spec j u hpj with ⟨hAj_mem, hAj_u, _, _⟩
      let A0 := cup (S.Amax i u) (S.Amax j u)
      have hA0_tgt : A0 ∈ tgt := by
        unfold tgt A0; rw [List.mem_filter]
        refine ⟨hcup_Fij _ hAi_mem _ hAj_mem, ?_⟩
        cases hv_good with
        | inl h => simp [cup, hAi_u, hAj_u, h]
        | inr h => simp [cup, hAi_u, hAj_u, h]
      -- At most ONE w ∈ common has cup (repAi w) (repAj w) v = false!
      have hbad_le1 : (common.filter (fun w => !(cup (repAi w) (repAj w) v))).length ≤ 1 := by
        apply nodup_le_one_of_eq _ ((hNi_nd.filter _).filter _)
        intro w1 h1 w2 h2
        rw [List.mem_filter] at h1 h2
        have h1f : cup (repAi w1) (repAj w1) v = false := by simpa using h1.2
        have h2f : cup (repAi w2) (repAj w2) v = false := by simpa using h2.2
        have h1i : repAi w1 v = false := by cases h : repAi w1 v <;> simp [cup, h] at h1f ⊢
        have h1j : repAj w1 v = false := by cases h : repAj w1 v <;> simp [cup, h] at h1f ⊢
        have h2i : repAi w2 v = false := by cases h : repAi w2 v <;> simp [cup, h] at h2f ⊢
        have h2j : repAj w2 v = false := by cases h : repAj w2 v <;> simp [cup, h] at h2f ⊢
        cases hv_good with
        | inl hvi =>
          have hw1i := (List.mem_filter.mp h1.1).1
          have hw2i := (List.mem_filter.mp h2.1).1
          have ri1 := hNi_rep w1 hw1i; have ri2 := hNi_rep w2 hw2i
          have heqA := S.Amax_disjoint_diffs i hu hpi _ ri1.1 ri1.2.1 ri1.2.2.1 _ ri2.1 ri2.2.1 ri2.2.2.1 v hv hvi h1i h2i
          apply Classical.byContradiction; intro hne
          exact (hNi_disj w1 hw1i w2 hw2i hne).1 heqA
        | inr hvj =>
          have hw1j := List.elem_iff.mp (List.mem_filter.mp h1.1).2
          have hw2j := List.elem_iff.mp (List.mem_filter.mp h2.1).2
          have rj1 := hNj_rep w1 hw1j; have rj2 := hNj_rep w2 hw2j
          have heqA := S.Amax_disjoint_diffs j hu hpj _ rj1.1 rj1.2.1 rj1.2.2.1 _ rj2.1 rj2.2.1 rj2.2.2.1 v hv hvj h1j h2j
          apply Classical.byContradiction; intro hne
          exact (hNj_disj w1 hw1j w2 hw2j hne).1 heqA
      -- Good elements map injectively into tgt.erase A0!
      let good := common.filter (fun w => cup (repAi w) (repAj w) v)
      have hsp := length_filter_split common (fun w => cup (repAi w) (repAj w) v)
      have hle_good : good.length ≤ (tgt.erase A0).length := by
        apply nodup_length_le_of_inj good (tgt.erase A0) ((hNi_nd.filter _).filter _)
          (fun w => cup (repAi w) (repAj w))
        · intro w hw; rw [List.mem_filter] at hw
          apply mem_erase_of_ne (hmin_distinct hpi hpj w hw.1)
          unfold tgt; rw [List.mem_filter]
          have pm := hphi_mem w hw.1
          exact ⟨pm.1, by simp [pm.2, hw.2]⟩
        · intro w1 h1 w2 h2 heq
          exact hphi_inj w1 (List.mem_filter.mp h1).1 w2 (List.mem_filter.mp h2).1 heq
      have her := length_erase_of_mem hA0_tgt
      unfold good at hle_good
      omega
  · intro hpi hpj hv_good hall_good
    rcases S.Amax_spec i u hpi with ⟨hAi_mem, hAi_u, _, _⟩
    rcases S.Amax_spec j u hpj with ⟨hAj_mem, hAj_u, _, _⟩
    let A0 := cup (S.Amax i u) (S.Amax j u)
    have hA0_tgt : A0 ∈ tgt := by
      unfold tgt A0; rw [List.mem_filter]
      refine ⟨hcup_Fij _ hAi_mem _ hAj_mem, ?_⟩
      cases hv_good with
      | inl h => simp [cup, hAi_u, hAj_u, h]
      | inr h => simp [cup, hAi_u, hAj_u, h]
    have hle : common.length ≤ (tgt.erase A0).length := by
      apply nodup_length_le_of_inj common (tgt.erase A0) (hNi_nd.filter _)
        (fun w => cup (repAi w) (repAj w))
      · intro w hw
        apply mem_erase_of_ne (hmin_distinct hpi hpj w hw)
        unfold tgt; rw [List.mem_filter]
        have pm := hphi_mem w hw
        have hgv := hall_good w hw
        refine ⟨pm.1, ?_⟩
        cases hgv with
        | inl h => simp only [pm.2, Bool.not_false, Bool.true_and]; simp [cup, h]
        | inr h => simp only [pm.2, Bool.not_false, Bool.true_and]; simp [cup, h]
      · exact hphi_inj
    have her := length_erase_of_mem hA0_tgt
    omega

/-- Combine all 3 pairs `{0,1}, {0,2}, {1,2}` + the 3 critical coatoms `C_{x_k}` (all containing `u` & `v`!). -/
theorem freq_F2_decomp_u {n : Nat} (S : H5Setup n) {u v : Fin n} (hu : u ∈ S.RList) (hv : v ∈ S.RList) :
    3 +
    ((S.Fij 0 1).filter (fun A => !A u && A v)).length +
    ((S.Fij 0 2).filter (fun A => !A u && A v)).length +
    ((S.Fij 1 2).filter (fun A => !A u && A v)).length ≤ freq S.F2 v := by
  have hge3 : 3 ≤ (S.F2.filter (fun A => A u && A v)).length := by
    rcases (S.mem_RList_iff u).mp hu with ⟨hu_act, hu_ne⟩
    rcases (S.mem_RList_iff v).mp hv with ⟨hv_act, hv_ne⟩
    have hmem : ∀ i ∈ finList 3, S.M.avoidSet (S.x i) ∈ S.F2.filter (fun A => A u && A v) := by
      intro i _; rw [List.mem_filter]
      exact ⟨S.crit_coatom_mem_F2 i, by simp [S.M.crit_coatom (S.hx_crit i) u hu_act (hu_ne i),
        S.M.crit_coatom (S.hx_crit i) v hv_act (hv_ne i)]⟩
    have hinj : ∀ i ∈ finList 3, ∀ j ∈ finList 3, S.M.avoidSet (S.x i) = S.M.avoidSet (S.x j) → i = j := by
      intro i _ j _ heq; apply Classical.byContradiction; intro hij
      exact S.M.avoidSet_ne (S.M.crit_active (S.hx_crit i)) (S.M.crit_active (S.hx_crit j))
        (fun h => hij (S.hx_inj i j h)) heq
    have hle := nodup_length_le_of_inj (finList 3) _ (nodup_finList 3) (fun i => S.M.avoidSet (S.x i)) hmem hinj
    rw [length_finList] at hle; exact hle
  have hgen : ∀ (L : List (SetV n)),
      ((L.filter (fun A => S.supp3 A == 2)).filter (fun A => A u && A v)).length +
      ((L.filter (fun A => A (S.x 0) == true && A (S.x 1) == true && A (S.x 2) == false)).filter (fun A => !A u && A v)).length +
      ((L.filter (fun A => A (S.x 0) == true && A (S.x 1) == false && A (S.x 2) == true)).filter (fun A => !A u && A v)).length +
      ((L.filter (fun A => A (S.x 0) == false && A (S.x 1) == true && A (S.x 2) == true)).filter (fun A => !A u && A v)).length ≤
      ((L.filter (fun A => S.supp3 A == 2)).filter (fun A => A v)).length := by
    intro L
    induction L with
    | nil => simp
    | cons A tl ih =>
      simp only [List.filter_cons]
      have hsc : S.supp3 A = (if A (S.x 0) then 1 else 0) + (if A (S.x 1) then 1 else 0) + (if A (S.x 2) then 1 else 0) := rfl
      rw [hsc]
      cases h0 : A (S.x 0) <;> cases h1 : A (S.x 1) <;> cases h2 : A (S.x 2) <;>
      cases hu' : A u <;> cases hv' : A v <;>
      simp [h0, h1, h2, hu', hv'] at * <;> omega
  have h := hgen S.M.F
  unfold freq F2 Fij at *
  have h01 : (fun A : SetV n => A (S.x 0) == decide ((0:Fin 3)=0 ∨ (0:Fin 3)=1) &&
      A (S.x 1) == decide ((1:Fin 3)=0 ∨ (1:Fin 3)=1) && A (S.x 2) == decide ((2:Fin 3)=0 ∨ (2:Fin 3)=1)) =
      (fun A => A (S.x 0) == true && A (S.x 1) == true && A (S.x 2) == false) := by funext A; rfl
  have h02 : (fun A : SetV n => A (S.x 0) == decide ((0:Fin 3)=0 ∨ (0:Fin 3)=2) &&
      A (S.x 1) == decide ((1:Fin 3)=0 ∨ (1:Fin 3)=2) && A (S.x 2) == decide ((2:Fin 3)=0 ∨ (2:Fin 3)=2)) =
      (fun A => A (S.x 0) == true && A (S.x 1) == false && A (S.x 2) == true) := by funext A; rfl
  have h12 : (fun A : SetV n => A (S.x 0) == decide ((0:Fin 3)=1 ∨ (0:Fin 3)=2) &&
      A (S.x 1) == decide ((1:Fin 3)=1 ∨ (1:Fin 3)=2) && A (S.x 2) == decide ((2:Fin 3)=1 ∨ (2:Fin 3)=2)) =
      (fun A => A (S.x 0) == false && A (S.x 1) == true && A (S.x 2) == true) := by funext A; rfl
  rw [h01, h02, h12]
  omega

/-- Pure combinatorial double-counting on three sublists `N0, N1, N2 ⊆ YList \ {u}`:
    (a) `2 * (|N0|+|N1|+|N2|) ≤ M + 3 * (rY - 1)` (from `C(k,2) ≥ 2k - 3`),
    (b) `|N0|+|N1|+|N2| ≤ M + (rY - 1)` (from `C(k,2) ≥ k - 1`)! -/
theorem rep_intersection_bounds {n : Nat} (U : List (Fin n)) (hUnd : U.Nodup)
    (N0 N1 N2 : List (Fin n))
    (h0 : N0.Nodup) (h1 : N1.Nodup) (h2 : N2.Nodup)
    (hs0 : ∀ w ∈ N0, w ∈ U) (hs1 : ∀ w ∈ N1, w ∈ U) (hs2 : ∀ w ∈ N2, w ∈ U) :
    let M := (N0.filter (fun w => N1.elem w)).length +
             (N0.filter (fun w => N2.elem w)).length +
             (N1.filter (fun w => N2.elem w)).length
    2 * (N0.length + N1.length + N2.length) ≤ M + 3 * U.length ∧
    N0.length + N1.length + N2.length ≤ M + U.length := by
  intro M
  -- Express every length as a filter over U!
  have hlen_eq : ∀ (L : List (Fin n)), L.Nodup → (∀ w ∈ L, w ∈ U) →
      L.length = (U.filter (fun w => L.elem w)).length := by
    intro L hL hsub
    have h1 : L.length ≤ (U.filter (fun w => L.elem w)).length :=
      nodup_length_le_of_inj L _ hL id (fun w hw => List.mem_filter.mpr ⟨hsub w hw, List.elem_iff.mpr hw⟩)
        (fun _ _ _ _ h => h)
    have h2 : (U.filter (fun w => L.elem w)).length ≤ L.length :=
      nodup_length_le_of_inj _ L (hUnd.filter _) id (fun w hw => List.elem_iff.mp (List.mem_filter.mp hw).2)
        (fun _ _ _ _ h => h)
    omega
  have hcap_eq : ∀ (A B : List (Fin n)), A.Nodup → (∀ w ∈ A, w ∈ U) →
      (A.filter (fun w => B.elem w)).length = (U.filter (fun w => A.elem w && B.elem w)).length := by
    intro A B hA hsubA
    have h1 : (A.filter (fun w => B.elem w)).length ≤ (U.filter (fun w => A.elem w && B.elem w)).length :=
      nodup_length_le_of_inj _ _ (hA.filter _) id
        (fun w hw => by
          rw [List.mem_filter] at hw ⊢
          exact ⟨hsubA w hw.1, by rw [Bool.and_eq_true]; exact ⟨List.elem_iff.mpr hw.1, hw.2⟩⟩)
        (fun _ _ _ _ h => h)
    have h2 : (U.filter (fun w => A.elem w && B.elem w)).length ≤ (A.filter (fun w => B.elem w)).length :=
      nodup_length_le_of_inj _ _ (hUnd.filter _) id
        (fun w hw => by
          rw [List.mem_filter] at hw ⊢
          rw [Bool.and_eq_true] at hw
          exact ⟨List.elem_iff.mp hw.2.1, hw.2.2⟩)
        (fun _ _ _ _ h => h)
    omega
  rw [hlen_eq N0 h0 hs0, hlen_eq N1 h1 hs1, hlen_eq N2 h2 hs2]
  have hM : M = (U.filter (fun w => N0.elem w && N1.elem w)).length +
                (U.filter (fun w => N0.elem w && N2.elem w)).length +
                (U.filter (fun w => N1.elem w && N2.elem w)).length := by
    unfold M; rw [hcap_eq N0 N1 h0 hs0, hcap_eq N0 N2 h0 hs0, hcap_eq N1 N2 h1 hs1]
  rw [hM]
  clear hUnd h0 h1 h2 hs0 hs1 hs2 hlen_eq hcap_eq hM M
  induction U with
  | nil => simp
  | cons w tl ih =>
    rcases ih with ⟨ih1, ih2⟩
    cases e0 : N0.elem w <;> cases e1 : N1.elem w <;> cases e2 : N2.elem w <;>
    simp only [List.filter_cons, List.length_cons, e0, e1, e2,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, eq_self, ite_true, ite_false] <;>
    exact ⟨by omega, by omega⟩

/-! ### Section 4: Eliminating `aCnt ≤ 1` -/

theorem kill_a_le_one {n : Nat} (S : H5Setup n) (ha1 : S.aCnt ≤ 1) : False := by
  have heq4 := S.eq4_F0_structure
  have hd_ge := S.dCnt_ge_R_plus_one
  have hr_le := S.YList_len_le_RList
  -- For every z ∈ YList: sCnt z ≥ 2*rY + 2 and siCnt i z ≥ 2!
  have hs_ge : ∀ z ∈ S.YList, 2 * S.rY + 2 ≤ S.sCnt z ∧ ∀ i : Fin 3, 2 ≤ S.siCnt i z := by
    intro z hz
    have he3 := S.eq3_low_omit z hz
    have hez := heq4.2.1 z hz
    have hs0 := (S.exists_reps_Ni 0 hz).2.1
    have hs1 := (S.exists_reps_Ni 1 hz).2.1
    have hs2 := (S.exists_reps_Ni 2 hz).2.1
    have hae : S.aCnt + S.eCnt z ≤ 2 := by
      by_cases h0 : S.aCnt = 0
      · have : S.eCnt z ≤ S.aCnt := List.length_filter_le _ _; omega
      · omega
    have htot : 2 * S.rY + 2 ≤ S.sCnt z := by omega
    refine ⟨htot, fun i => ?_⟩
    unfold sCnt at htot
    refine fin3_cases (P := fun idx => 2 ≤ S.siCnt idx z) (by omega) (by omega) (by omega) i
  -- Pick v ∈ YList maximizing global freq S.M.F!
  have hYne : S.YList ≠ [] := by intro h; have := S.rY_pos; unfold rY at this; rw [h] at this; simp at this
  rcases exists_max_val S.YList hYne (fun z => freq S.M.F z) with ⟨v, hv, hv_max⟩
  have hvR : v ∈ S.RList := ((S.mem_YList_iff v).mp hv).1
  have hF3_v := S.freq_F3_ge_of_avoid_witnesses hv (S.YList.erase v) (nodup_erase S.YList_nodup)
    (fun w hw => ((S.mem_YList_iff w).mp (mem_of_mem_erase hw)).1)
    (fun w hw => S.mem_avoidSet_of_max_freq hvR ((S.mem_YList_iff w).mp (mem_of_mem_erase hw)).1
      (Ne.symm (ne_of_mem_erase_nodup S.YList_nodup hw)) (hv_max w (mem_of_mem_erase hw)))
  have her_v := length_erase_of_mem hv
  -- Sum |L_i(v)| ≤ rY + 1, so there exists u ∈ YList belonging to at most 1 of L_0(v), L_1(v), L_2(v)!
  have hL0 := (S.exists_reps_Ni 0 hv).1 (by have := (hs_ge v hv).2 0; omega)
  have hL1 := (S.exists_reps_Ni 1 hv).1 (by have := (hs_ge v hv).2 1; omega)
  have hL2 := (S.exists_reps_Ni 2 hv).1 (by have := (hs_ge v hv).2 2; omega)
  have hsv := (hs_ge v hv).1
  have hsumL : S.LiCard 0 v + S.LiCard 1 v + S.LiCard 2 v ≤ S.rY + 1 := by unfold sCnt at hsv; omega
  have hr2 : 2 ≤ S.rY := by
    have h0 := (S.exists_reps_Ni 0 hv).2.1
    have h1 := (S.exists_reps_Ni 1 hv).2.1
    have h2 := (S.exists_reps_Ni 2 hv).2.1
    unfold sCnt at hsv; omega
  have hex_u : ∃ u ∈ S.YList,
      (if !S.Amax 0 v u then 1 else 0) + (if !S.Amax 1 v u then 1 else 0) + (if !S.Amax 2 v u then 1 else 0) ≤ 1 := by
    apply Classical.byContradiction; intro hno
    have hge2_all : ∀ w ∈ S.YList,
        2 ≤ (if !S.Amax 0 v w then 1 else 0) + (if !S.Amax 1 v w then 1 else 0) + (if !S.Amax 2 v w then 1 else 0) := by
      intro w hw; apply Classical.byContradiction; intro hle; exact hno ⟨w, hw, by omega⟩
    have hv3 : (if !S.Amax 0 v v then 1 else 0) + (if !S.Amax 1 v v then 1 else 0) + (if !S.Amax 2 v v then 1 else 0) = 3 := by
      have s0 := (S.Amax_spec 0 v (by have := (hs_ge v hv).2 0; omega)).2.1
      have s1 := (S.Amax_spec 1 v (by have := (hs_ge v hv).2 1; omega)).2.1
      have s2 := (S.Amax_spec 2 v (by have := (hs_ge v hv).2 2; omega)).2.1
      simp [s0, s1, s2]
    have hsum_ge : ∀ (L : List (Fin n)), L.Nodup →
        (∀ w ∈ L, 2 ≤ (if !S.Amax 0 v w then 1 else 0) + (if !S.Amax 1 v w then 1 else 0) + (if !S.Amax 2 v w then 1 else 0)) →
        (v ∈ L → 2 * L.length + 1 ≤ (L.filter (fun w => !S.Amax 0 v w)).length +
          (L.filter (fun w => !S.Amax 1 v w)).length + (L.filter (fun w => !S.Amax 2 v w)).length) ∧
        2 * L.length ≤ (L.filter (fun w => !S.Amax 0 v w)).length +
          (L.filter (fun w => !S.Amax 1 v w)).length + (L.filter (fun w => !S.Amax 2 v w)).length := by
      intro L hnd hall
      induction L with
      | nil => simp
      | cons w tl ih =>
        rw [List.nodup_cons] at hnd
        have ih' := ih hnd.2 (fun x hx => hall x (List.mem_cons_of_mem w hx))
        have hw2 := hall w (by simp)
        constructor
        · intro hvm
          rcases List.mem_cons.mp hvm with rfl | hvtl
          · have htail := ih'.2
            cases b0 : S.Amax 0 v v <;> cases b1 : S.Amax 1 v v <;> cases b2 : S.Amax 2 v v <;>
            simp [List.filter_cons, b0, b1, b2] at hv3 ⊢ <;> omega
          · have htail := ih'.1 hvtl
            cases b0 : S.Amax 0 v w <;> cases b1 : S.Amax 1 v w <;> cases b2 : S.Amax 2 v w <;>
            simp [List.filter_cons, b0, b1, b2] at hw2 ⊢ <;> omega
        · have htail := ih'.2
          cases b0 : S.Amax 0 v w <;> cases b1 : S.Amax 1 v w <;> cases b2 : S.Amax 2 v w <;>
          simp [List.filter_cons, b0, b1, b2] at hw2 ⊢ <;> omega
    have hbig := (hsum_ge S.YList S.YList_nodup hge2_all).1 hv
    unfold LiCard rY at hsumL
    omega
  rcases hex_u with ⟨u, hu, hu_le1⟩
  have huR : u ∈ S.RList := ((S.mem_YList_iff u).mp hu).1
  -- By symmetry of minimal nonempty complements, v belongs to at most 1 of L_0(u), L_1(u), L_2(u)!
  have hv_pair : ∀ i j : Fin 3, i ≠ j → S.Amax i u v = true ∨ S.Amax j u v = true := by
    intro i j hij
    cases hi : S.Amax i u v
    · cases hj : S.Amax j u v
      · exfalso
        have hi' := (S.Amax_symm_of_ge2 i hu hv ((hs_ge u hu).2 i) ((hs_ge v hv).2 i)).mp hi
        have hj' := (S.Amax_symm_of_ge2 j hu hv ((hs_ge u hu).2 j) ((hs_ge v hv).2 j)).mp hj
        have hbad : ∀ a b : Fin 3, a ≠ b → S.Amax a v u = false → S.Amax b v u = false → False :=
          fin3_cases
            (fin3_cases (fun h => absurd rfl h) (fun _ h0 h1 => by simp [h0, h1] at hu_le1 <;> omega)
              (fun _ h0 h2 => by simp [h0, h2] at hu_le1 <;> omega))
            (fin3_cases (fun _ h1 h0 => by simp [h0, h1] at hu_le1 <;> omega) (fun h => absurd rfl h)
              (fun _ h1 h2 => by simp [h1, h2] at hu_le1 <;> omega))
            (fin3_cases (fun _ h2 h0 => by simp [h0, h2] at hu_le1 <;> omega)
              (fun _ h2 h1 => by simp [h1, h2] at hu_le1 <;> omega) (fun h => absurd rfl h))
        exact hbad i j hij hi' hj'
      · exact Or.inr rfl
    · exact Or.inl rfl
  rcases (S.exists_reps_Ni 0 hu).2.2 with ⟨N0, rep0, hN0_nd, hN0_sub, hN0_nil, hN0_len, hN0_rep, hN0_disj⟩
  rcases (S.exists_reps_Ni 1 hu).2.2 with ⟨N1, rep1, hN1_nd, hN1_sub, hN1_nil, hN1_len, hN1_rep, hN1_disj⟩
  rcases (S.exists_reps_Ni 2 hu).2.2 with ⟨N2, rep2, hN2_nd, hN2_sub, hN2_nil, hN2_len, hN2_rep, hN2_disj⟩
  have hc01 := (S.pair_counting_rule (by decide : (0:Fin 3) ≠ 1) hu hv N0 N1 rep0 rep1 hN0_nd hN0_sub hN0_nil hN0_rep hN0_disj hN1_sub hN1_nil hN1_rep hN1_disj).1 (hv_pair 0 1 (by decide))
  have hc02 := (S.pair_counting_rule (by decide : (0:Fin 3) ≠ 2) hu hv N0 N2 rep0 rep2 hN0_nd hN0_sub hN0_nil hN0_rep hN0_disj hN2_sub hN2_nil hN2_rep hN2_disj).1 (hv_pair 0 2 (by decide))
  have hc12 := (S.pair_counting_rule (by decide : (1:Fin 3) ≠ 2) hu hv N1 N2 rep1 rep2 hN1_nd hN1_sub hN1_nil hN1_rep hN1_disj hN2_sub hN2_nil hN2_rep hN2_disj).1 (hv_pair 1 2 (by decide))
  have hF2_v := S.freq_F2_decomp_u huR hvR
  have hM_bnd := (rep_intersection_bounds (S.YList.erase u) (nodup_erase S.YList_nodup) N0 N1 N2 hN0_nd hN1_nd hN2_nd
    (fun w hw => mem_erase_of_ne (hN0_sub w hw).2.1 (hN0_sub w hw).1)
    (fun w hw => mem_erase_of_ne (hN1_sub w hw).2.1 (hN1_sub w hw).1)
    (fun w hw => mem_erase_of_ne (hN2_sub w hw).2.1 (hN2_sub w hw).1)).1
  have her_u := length_erase_of_mem hu
  have hl0 := hN0_len (by have := (hs_ge u hu).2 0; omega)
  have hl1 := hN1_len (by have := (hs_ge u hu).2 1; omega)
  have hl2 := hN2_len (by have := (hs_ge u hu).2 2; omega)
  have hsu3 := S.eq3_low_omit u hu
  have heu := heq4.2.1 u hu
  have hev := heq4.2.1 v hv
  have hsv_ub : S.sCnt v ≤ 3 * S.rY := by
    have b0 := (S.exists_reps_Ni 0 hv).2.1
    have b1 := (S.exists_reps_Ni 1 hv).2.1
    have b2 := (S.exists_reps_Ni 2 hv).2.1
    unfold sCnt; omega
  have hdec_v := S.freq_Low_decomp v
  have hbal := S.low_balance
  have hft := S.M.freq_le_t v
  unfold sCnt rY at *
  omega

/-! ### Section 5: Eliminating `aCnt ≥ 2` -/

theorem kill_a_ge_two {n : Nat} (S : H5Setup n) (ha2 : 2 ≤ S.aCnt) : False := by
  have heq4 := S.eq4_F0_structure
  rcases heq4.2.2 ha2 with ⟨M0, hM0, hM0_ub, hM0_Y, hdisj0⟩
  have hd_ge := S.dCnt_ge_R_plus_one
  have hr_le := S.YList_len_le_RList
  have ha_le := heq4.1
  -- Pick u ∈ YList maximizing sCnt!
  have hYne : S.YList ≠ [] := by intro h; have := S.rY_pos; unfold rY at this; rw [h] at this; simp at this
  rcases exists_max_val S.YList hYne S.sCnt with ⟨u, hu, hu_max⟩
  have huR : u ∈ S.RList := ((S.mem_YList_iff u).mp hu).1
  -- Helper: intersecting L_i(u) with any empty-fiber complement Y \ A0 (i.e., cup A0 Amax ∈ Fi i)
  have hA0_cup_Fi : ∀ (i : Fin 3) (A0 : SetV n), A0 ∈ S.F0 → ∀ A ∈ S.Fi i, cup A0 A ∈ S.Fi i := by
    intro i A0 hA0 A hA; rw [S.mem_F0_iff] at hA0; rw [S.mem_Fi_iff] at hA ⊢
    exact ⟨S.M.uc A0 hA0.1 A hA.1, fun j => by simp [cup, hA0.2 j, hA.2 j]⟩
  -- Split on whether u is omitted by some proper A0 ∈ F0 \ {M0} (Case 5a) or lies in ALL A0 ∈ F0 (Case 5b)!
  by_cases h5a : ∃ A0 ∈ S.F0, A0 ≠ M0 ∧ A0 u = false
  · -- CASE 5a: Q = {w ∈ YList : A0 w = false} is an empty-fiber complement block!
    rcases h5a with ⟨A0, hA0, hA0ne, hA0u⟩
    have hA0_nonempty : ∃ w ∈ S.YList, A0 w = true := by
      rcases S.M.no_empty A0 ((S.mem_F0_iff A0).mp hA0).1 with ⟨w, hw⟩
      exact ⟨w, S.F0_sub_Y hA0 hw, hw⟩
    -- For every i with siCnt i u ≥ 1, A0 ⊆ Amax i u (i.e. L_i(u) ⊆ Q)!
    have hA0_sub_Amax : ∀ i : Fin 3, 1 ≤ S.siCnt i u → sub A0 (S.Amax i u) := by
      intro i hpi
      rcases S.Amax_spec i u hpi with ⟨hAm_mem, hAm_u, hAm_ub, _⟩
      have hcup_mem : cup A0 (S.Amax i u) ∈ S.Fi i := hA0_cup_Fi i A0 hA0 (S.Amax i u) hAm_mem
      have hcup_u : cup A0 (S.Amax i u) u = false := by simp [cup, hA0u, hAm_u]
      exact sub_trans (sub_cup_left A0 (S.Amax i u)) (hAm_ub _ hcup_mem hcup_u)
    -- Choose v ∈ Y \ Q = {w ∈ YList : A0 w = true} maximizing global freq S.M.F!
    let outsideQ := S.YList.filter (fun w => A0 w)
    have hout_ne : outsideQ ≠ [] := by
      rcases hA0_nonempty with ⟨w, hwY, hwA⟩
      intro h; have hm : w ∈ outsideQ := List.mem_filter.mpr ⟨hwY, hwA⟩; rw [h] at hm; simp at hm
    rcases exists_max_val outsideQ hout_ne (fun w => freq S.M.F w) with ⟨v, hv_out, hv_max⟩
    have hv : v ∈ S.YList := (List.mem_filter.mp hv_out).1
    have hA0v : A0 v = true := (List.mem_filter.mp hv_out).2
    have hvR : v ∈ S.RList := ((S.mem_YList_iff v).mp hv).1
    -- For EVERY w ∈ YList \ {v}, v ∈ C_w!
    have hv_in_Cw : ∀ w ∈ S.YList.erase v, S.M.avoidSet w v = true := by
      intro w hw
      have hwY := mem_of_mem_erase hw
      have hwR := ((S.mem_YList_iff w).mp hwY).1
      have hne := ne_of_mem_erase_nodup S.YList_nodup hw
      cases hA0w : A0 w
      · exact S.M.avoidSet_ub w ((S.mem_F0_iff A0).mp hA0).1 hA0w v hA0v
      · exact S.mem_avoidSet_of_max_freq hvR hwR (Ne.symm hne) (hv_max w (List.mem_filter.mpr ⟨hwY, hA0w⟩))
    have hF3_v := S.freq_F3_ge_of_avoid_witnesses hv (S.YList.erase v) (nodup_erase S.YList_nodup)
      (fun w hw => ((S.mem_YList_iff w).mp (mem_of_mem_erase hw)).1) hv_in_Cw
    have her_v := length_erase_of_mem hv
    -- For EVERY i with siCnt i u ≥ 1, Amax i u v = true (since A0 v = true and A0 ⊆ Amax i u)!
    have hAmax_v : ∀ i : Fin 3, 1 ≤ S.siCnt i u → S.Amax i u v = true :=
      fun i hpi => hA0_sub_Amax i hpi v hA0v
    have hv_pair : ∀ i j : Fin 3, S.Amax i u v = true ∨ S.Amax j u v = true := by
      intro i j
      by_cases hpi : 1 ≤ S.siCnt i u
      · exact Or.inl (hAmax_v i hpi)
      · left; have hdef : S.Amax i u = S.Mi i := dif_neg hpi; rw [hdef]; exact ((S.mem_YList_iff v).mp hv).2 i
    rcases (S.exists_reps_Ni 0 hu).2.2 with ⟨N0, rep0, hN0_nd, hN0_sub, hN0_nil, hN0_len, hN0_rep, hN0_disj⟩
    rcases (S.exists_reps_Ni 1 hu).2.2 with ⟨N1, rep1, hN1_nd, hN1_sub, hN1_nil, hN1_len, hN1_rep, hN1_disj⟩
    rcases (S.exists_reps_Ni 2 hu).2.2 with ⟨N2, rep2, hN2_nd, hN2_sub, hN2_nil, hN2_len, hN2_rep, hN2_disj⟩
    have hc01 := S.pair_counting_rule (by decide : (0:Fin 3) ≠ 1) hu hv N0 N1 rep0 rep1 hN0_nd hN0_sub hN0_nil hN0_rep hN0_disj hN1_sub hN1_nil hN1_rep hN1_disj
    have hc02 := S.pair_counting_rule (by decide : (0:Fin 3) ≠ 2) hu hv N0 N2 rep0 rep2 hN0_nd hN0_sub hN0_nil hN0_rep hN0_disj hN2_sub hN2_nil hN2_rep hN2_disj
    have hc12 := S.pair_counting_rule (by decide : (1:Fin 3) ≠ 2) hu hv N1 N2 rep1 rep2 hN1_nd hN1_sub hN1_nil hN1_rep hN1_disj hN2_sub hN2_nil hN2_rep hN2_disj
    have hF2_v := S.freq_F2_decomp_u huR hvR
    have hM_bnd := (rep_intersection_bounds (S.YList.erase u) (nodup_erase S.YList_nodup) N0 N1 N2 hN0_nd hN1_nd hN2_nd
      (fun w hw => mem_erase_of_ne (hN0_sub w hw).2.1 (hN0_sub w hw).1)
      (fun w hw => mem_erase_of_ne (hN1_sub w hw).2.1 (hN1_sub w hw).1)
      (fun w hw => mem_erase_of_ne (hN2_sub w hw).2.1 (hN2_sub w hw).1)).2
    have her_u := length_erase_of_mem hu
    have hN0_ge : S.siCnt 0 u ≤ N0.length + 1 := by
      by_cases h : 1 ≤ S.siCnt 0 u
      · have := hN0_len h; omega
      · omega
    have hN1_ge : S.siCnt 1 u ≤ N1.length + 1 := by
      by_cases h : 1 ≤ S.siCnt 1 u
      · have := hN1_len h; omega
      · omega
    have hN2_ge : S.siCnt 2 u ≤ N2.length + 1 := by
      by_cases h : 1 ≤ S.siCnt 2 u
      · have := hN2_len h; omega
      · omega
    have hsuv := hu_max v hv
    have hev := heq4.2.1 v hv
    have hdec_v := S.freq_Low_decomp v
    have hbal := S.low_balance
    have hft := S.M.freq_le_t v
    by_cases hda : S.aCnt < S.dCnt
    · have c1 := hc01.1 (hv_pair 0 1); have c2 := hc02.1 (hv_pair 0 2); have c3 := hc12.1 (hv_pair 1 2)
      unfold sCnt rY at *; omega
    · -- dCnt = aCnt = rY + 1 and |RList| = rY!
      have hd_eq : S.dCnt = S.rY + 1 := by omega
      have ha_eq : S.aCnt = S.rY + 1 := by omega
      have hR_eq : S.RList.length = S.rY := by omega
      by_cases hzero : S.siCnt 0 u = 0 ∨ S.siCnt 1 u = 0 ∨ S.siCnt 2 u = 0
      · -- Boost M by +1 because some siCnt i u = 0 => sum |Ni| ≥ sCnt u - 2!
        have c1 := hc01.1 (hv_pair 0 1); have c2 := hc02.1 (hv_pair 0 2); have c3 := hc12.1 (hv_pair 1 2)
        have hsumN : S.sCnt u ≤ N0.length + N1.length + N2.length + 2 := by
          unfold sCnt
          rcases hzero with h0 | h1 | h2
          · rw [h0]; omega
          · rw [h1]; omega
          · rw [h2]; omega
        unfold sCnt rY at *; omega
      · -- All three siCnt i u ≥ 1! Prove every member of F3 omits at most 1 element of YList!
        have hp0 : 1 ≤ S.siCnt 0 u := by omega
        have hp1 : 1 ≤ S.siCnt 1 u := by omega
        have hp2 : 1 ≤ S.siCnt 2 u := by omega
        -- Every w ∈ YList has some proper A_w ∈ F0 omitting w (since aCnt - 1 = rY disjoint complements cover YList!)
        -- AND every proper A_w omits ONLY w (so A_w z = true for all z ∈ YList \ {w})!
        have hF0_singletons : ∀ w ∈ S.YList, ∃ Aw ∈ S.F0, Aw w = false ∧ ∀ z ∈ S.YList, z ≠ w → Aw z = true := by
          let prop0 := S.F0.filter (fun A => !(A == M0))
          have hsp0 := length_filter_split S.F0 (fun A => A == M0)
          have hM0_cnt : (S.F0.filter (fun A => A == M0)).length = 1 := by
            have hge : 1 ≤ (S.F0.filter (fun A => A == M0)).length := by
              have hm : M0 ∈ S.F0.filter (fun A => A == M0) := List.mem_filter.mpr ⟨hM0, beq_self_eq_true _⟩
              cases h : S.F0.filter (fun A => A == M0) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
            have hle : (S.F0.filter (fun A => A == M0)).length ≤ 1 := by
              apply nodup_le_one_of_eq _ ((S.M.nodup.filter _).filter _)
              intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
            omega
          have hp0_len : prop0.length = S.rY := by unfold prop0 aCnt at *; omega
          have hex0 : ∀ A ∈ prop0, ∃ w ∈ S.YList, A w = false := by
            intro A hA; unfold prop0 at hA; rw [List.mem_filter] at hA
            have hAne : A ≠ M0 := by intro h; subst h; simp at hA
            rcases ssub_exists_witness ⟨hM0_ub A hA.1, hAne⟩ with ⟨w, hAw, hMw⟩
            exact ⟨w, (hM0_Y w).mp hMw, hAw⟩
          let g0 : SetV n → Fin n := fun A => if h : A ∈ prop0 then Classical.choose (hex0 A h) else u
          have hg0_mem : ∀ A ∈ prop0, g0 A ∈ S.YList := fun A hA => by
            have hd : g0 A = Classical.choose (hex0 A hA) := dif_pos hA
            rw [hd]; exact (Classical.choose_spec (hex0 A hA)).1
          have hg0_inj : ∀ A1 ∈ prop0, ∀ A2 ∈ prop0, g0 A1 = g0 A2 → A1 = A2 := by
            intro A1 h1 A2 h2 heq
            have d1 : g0 A1 = Classical.choose (hex0 A1 h1) := dif_pos h1
            have d2 : g0 A2 = Classical.choose (hex0 A2 h2) := dif_pos h2
            rw [d1, d2] at heq
            have s1 := Classical.choose_spec (hex0 A1 h1)
            have s2 := Classical.choose_spec (hex0 A2 h2)
            unfold prop0 at h1 h2; rw [List.mem_filter] at h1 h2
            exact hdisj0 A1 h1.1 (fun h => by subst h; simp at h1) A2 h2.1 (fun h => by subst h; simp at h2)
              _ s1.1 s1.2 (by rw [heq]; exact s2.2)
          -- Surjectivity: g0 maps prop0 (length rY) injectively into YList (length rY), so EVERY w ∈ YList is in the image!
          have hsurj : ∀ w ∈ S.YList, ∃ A ∈ prop0, g0 A = w := by
            intro w hw; apply Classical.byContradiction; intro hno
            have hsub : ∀ A ∈ prop0, g0 A ∈ S.YList.erase w := fun A hA =>
              mem_erase_of_ne (fun h => hno ⟨A, hA, h⟩) (hg0_mem A hA)
            have hle := nodup_length_le_of_inj prop0 (S.YList.erase w) ((S.M.nodup.filter _).filter _) g0 hsub hg0_inj
            have herw := length_erase_of_mem hw
            unfold rY at hp0_len; omega
          intro w hw
          rcases hsurj w hw with ⟨Aw, hAw_p, hgw⟩
          have hd : g0 Aw = Classical.choose (hex0 Aw hAw_p) := dif_pos hAw_p
          have sw := Classical.choose_spec (hex0 Aw hAw_p)
          have hAw_w : Aw w = false := by rw [← hgw, hd]; exact sw.2
          have hAw_F0 : Aw ∈ S.F0 := (List.mem_filter.mp hAw_p).1
          have hAw_ne : Aw ≠ M0 := fun h => by rw [h] at hAw_p; simp [prop0] at hAw_p
          refine ⟨Aw, hAw_F0, hAw_w, fun z hz hzw => ?_⟩
          cases hAwz : Aw z
          · exfalso
            rcases hsurj z hz with ⟨Az, hAz_p, hgz⟩
            have hdz : g0 Az = Classical.choose (hex0 Az hAz_p) := dif_pos hAz_p
            have sz := Classical.choose_spec (hex0 Az hAz_p)
            have hAz_z : Az z = false := by rw [← hgz, hdz]; exact sz.2
            have heqA := hdisj0 Aw hAw_F0 hAw_ne Az (List.mem_filter.mp hAz_p).1
              (fun h => by rw [h] at hAz_p; simp [prop0] at hAz_p) z hz hAwz hAz_z
            exact hzw (by rw [← hgz, ← hgw, heqA])
          · rfl
        -- Hence every member of F3 omits AT MOST ONE element of YList!
        have hF3_no_double_omit : ∀ T ∈ S.F3, T u = true ∨ T v = true := by
          -- First: RList = YList (same length, YList ⊆ RList), so every w ∈ RList is in YList!
          have hR_sub_Y : ∀ w ∈ S.RList, w ∈ S.YList := by
            intro w hw; apply Classical.byContradiction; intro hnot
            have hsub : ∀ z ∈ S.YList, z ∈ S.RList.erase w := fun z hz =>
              mem_erase_of_ne (fun h => hnot (h ▸ hz)) ((S.mem_YList_iff z).mp hz).1
            have hle := nodup_length_le_of_inj S.YList (S.RList.erase w) S.YList_nodup id hsub (fun _ _ _ _ h => h)
            have herw := length_erase_of_mem hw
            unfold rY at hR_eq; omega
          -- Since |F3| = rY + 1, EVERY T ∈ F3 is either Uset or avoidSet w for some w ∈ YList!
          have hF3_class : ∀ T ∈ S.F3, T = S.M.Uset ∨ ∃ w ∈ S.YList, T = S.M.avoidSet w := by
            intro T hT
            by_cases hTU : T = S.M.Uset
            · exact Or.inl hTU
            · right; apply Classical.byContradiction; intro hno
              let F3rem := S.F3.filter (fun A => !(A == S.M.Uset))
              have hT_in : T ∈ F3rem := List.mem_filter.mpr ⟨hT, by simp [hTU]⟩
              have hsub : ∀ w ∈ S.YList, S.M.avoidSet w ∈ F3rem.erase T := by
                intro w hw
                apply mem_erase_of_ne (fun h => hno ⟨w, hw, h.symm⟩)
                rcases (S.mem_RList_iff w).mp ((S.mem_YList_iff w).mp hw).1 with ⟨hw_act, hw_ne⟩
                unfold F3rem; rw [List.mem_filter, S.mem_F3_iff]
                exact ⟨⟨S.M.avoidSet_mem w, fun i => S.M.crit_mem_avoidSet (S.hx_crit i) hw_act (hw_ne i)⟩,
                  by simp [S.M.avoidSet_ne_Uset hw_act]⟩
              have hinj : ∀ a ∈ S.YList, ∀ b ∈ S.YList, S.M.avoidSet a = S.M.avoidSet b → a = b := by
                intro a ha b hb heq; apply Classical.byContradiction; intro hab
                exact S.M.avoidSet_ne ((S.mem_RList_iff a).mp ((S.mem_YList_iff a).mp ha).1).1
                  ((S.mem_RList_iff b).mp ((S.mem_YList_iff b).mp hb).1).1 hab heq
              have hle := nodup_length_le_of_inj S.YList (F3rem.erase T) S.YList_nodup S.M.avoidSet hsub hinj
              have herT := length_erase_of_mem hT_in
              have hsp := length_filter_split S.F3 (fun A => A == S.M.Uset)
              have hU_mem : S.M.Uset ∈ S.F3 := (S.mem_F3_iff _).mpr
                ⟨S.M.Uset_mem, fun i => (S.M.Uset_eq_true_iff _).mpr (S.M.crit_active (S.hx_crit i))⟩
              have hU1 : 1 ≤ (S.F3.filter (fun A => A == S.M.Uset)).length := by
                have hm : S.M.Uset ∈ S.F3.filter (fun A => A == S.M.Uset) := List.mem_filter.mpr ⟨hU_mem, beq_self_eq_true _⟩
                cases h : S.F3.filter (fun A => A == S.M.Uset) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
              unfold rY dCnt F3rem at *; omega
          intro T hT
          rcases hF3_class T hT with rfl | ⟨w, hw, rfl⟩
          · exact Or.inl ((S.M.Uset_eq_true_iff u).mpr ((S.mem_RList_iff u).mp huR).1)
          · rcases hF0_singletons w hw with ⟨Aw, hAw_F0, hAw_w, hAw_oth⟩
            have huv : u ≠ v := fun h => by rw [h, hA0v] at hA0u; contradiction
            by_cases hwu : w = u
            · right; exact S.M.avoidSet_ub w ((S.mem_F0_iff Aw).mp hAw_F0).1 hAw_w v (hAw_oth v hv (by rw [hwu]; exact Ne.symm huv))
            · left; exact S.M.avoidSet_ub w ((S.mem_F0_iff Aw).mp hAw_F0).1 hAw_w u (hAw_oth u hu (Ne.symm hwu))
        -- Therefore AT LEAST ONE i ∈ Fin 3 has NO A ∈ Fi i omitting BOTH u and v!
        have hex_clean : ∃ i : Fin 3, ∀ A ∈ S.Fi i, A u = false → A v = true := by
          apply Classical.byContradiction; intro hno
          have hex_i : ∀ i : Fin 3, ∃ A ∈ S.Fi i, A u = false ∧ A v = false := by
            intro i; apply Classical.byContradiction; intro hno_i
            apply hno; refine ⟨i, fun A hA hAu => ?_⟩
            cases hAv : A v
            · exfalso; exact hno_i ⟨A, hA, hAu, hAv⟩
            · rfl
          rcases hex_i 0 with ⟨A0', h0', h0u, h0v⟩
          rcases hex_i 1 with ⟨A1', h1', h1u, h1v⟩
          rcases hex_i 2 with ⟨A2', h2', h2u, h2v⟩
          let T3 := cup (cup A0' A1') A2'
          have hT3 : T3 ∈ S.F3 := by
            rw [S.mem_Fi_iff] at h0' h1' h2'; rw [S.mem_F3_iff]
            refine ⟨S.M.uc _ (S.M.uc _ h0'.1 _ h1'.1) _ h2'.1, fin3_cases ?_ ?_ ?_⟩
            · simp [T3, cup, h0'.2 0]
            · simp [T3, cup, h1'.2 1]
            · simp [T3, cup, h2'.2 2]
          rcases hF3_no_double_omit T3 hT3 with huT | hvT
          · simp [T3, cup, h0u, h1u, h2u] at huT
          · simp [T3, cup, h0v, h1v, h2v] at hvT
        -- Pick a pair containing that clean index -> bonus +1 from pair_counting_rule.2!
        rcases hex_clean with ⟨ic, hic⟩
        revert hic
        refine fin3_cases (P := fun idx => (∀ A ∈ S.Fi idx, A u = false → A v = true) → False) ?_ ?_ ?_ ic
        · intro hclean
          have c1 := hc01.2 hp0 hp1 (hv_pair 0 1) (fun w hw => Or.inl (hclean (rep0 w) (hN0_rep w (List.mem_filter.mp hw).1).1 (hN0_rep w (List.mem_filter.mp hw).1).2.1))
          have c2 := hc02.1 (hv_pair 0 2); have c3 := hc12.1 (hv_pair 1 2)
          unfold sCnt rY at *; omega
        · intro hclean
          have c1 := hc01.2 hp0 hp1 (hv_pair 0 1) (fun w hw => Or.inr (hclean (rep1 w) (hN1_rep w (List.elem_iff.mp (List.mem_filter.mp hw).2)).1 (hN1_rep w (List.elem_iff.mp (List.mem_filter.mp hw).2)).2.1))
          have c2 := hc02.1 (hv_pair 0 2); have c3 := hc12.1 (hv_pair 1 2)
          unfold sCnt rY at *; omega
        · intro hclean
          have c1 := hc01.1 (hv_pair 0 1)
          have c2 := hc02.2 hp0 hp2 (hv_pair 0 2) (fun w hw => Or.inr (hclean (rep2 w) (hN2_rep w (List.elem_iff.mp (List.mem_filter.mp hw).2)).1 (hN2_rep w (List.elem_iff.mp (List.mem_filter.mp hw).2)).2.1))
          have c3 := hc12.1 (hv_pair 1 2)
          unfold sCnt rY at *; omega
  · -- CASE 5b: u lies in ALL A0 ∈ F0 (u is in the remainder block Q_rem = {w ∈ YList : ∀ A0 ∈ F0, A0 w = true})!
    have hall_u : ∀ A0 ∈ S.F0, A0 u = true := by
      intro A0 hA0
      by_cases hM : A0 = M0
      · rw [hM]; exact (hM0_Y u).mpr hu
      · cases hu' : A0 u
        · exfalso; exact h5a ⟨A0, hA0, hM, hu'⟩
        · rfl
    have heu0 : S.eCnt u = 0 := by
      unfold eCnt
      have hnil : S.F0.filter (fun A => !A u) = [] := by
        cases h : S.F0.filter (fun A => !A u) with
        | nil => rfl
        | cons A _ =>
          exfalso; have hm : A ∈ S.F0.filter (fun X => !X u) := by rw [h]; simp
          rw [List.mem_filter] at hm; have := hall_u A hm.1; simp [this] at hm
      rw [hnil]; rfl
    -- Define Q_rem (elements in ALL A0 ∈ F0) and Y \ Q_rem (elements omitted by some A0 ∈ F0)!
    let inRem : Fin n → Bool := fun w => S.F0.all (fun A0 => A0 w)
    let Qrem := S.YList.filter inRem
    let outQ := S.YList.filter (fun w => !inRem w)
    have hQsp := length_filter_split S.YList inRem
    -- outQ has size ≥ aCnt - 1 ≥ 1 (each of the aCnt - 1 proper A0 ∈ F0 omits a distinct element of outQ!)
    have hout_ge : S.aCnt ≤ outQ.length + 1 := by
      let prop0 := S.F0.filter (fun A => !(A == M0))
      have hsp0 := length_filter_split S.F0 (fun A => A == M0)
      have hM0_cnt : (S.F0.filter (fun A => A == M0)).length = 1 := by
        have hge : 1 ≤ (S.F0.filter (fun A => A == M0)).length := by
          have hm : M0 ∈ S.F0.filter (fun A => A == M0) := List.mem_filter.mpr ⟨hM0, beq_self_eq_true _⟩
          cases h : S.F0.filter (fun A => A == M0) with | nil => rw [h] at hm; simp at hm | cons _ _ => simp
        have hle : (S.F0.filter (fun A => A == M0)).length ≤ 1 := by
          apply nodup_le_one_of_eq _ ((S.M.nodup.filter _).filter _)
          intro a ha b hb; rw [List.mem_filter] at ha hb; exact (eq_of_beq ha.2).trans (eq_of_beq hb.2).symm
        omega
      have hex0 : ∀ A ∈ prop0, ∃ w ∈ outQ, A w = false := by
        intro A hA; unfold prop0 at hA; rw [List.mem_filter] at hA
        have hAne : A ≠ M0 := fun h => by subst h; simp at hA
        rcases ssub_exists_witness ⟨hM0_ub A hA.1, hAne⟩ with ⟨w, hAw, hMw⟩
        have hwY : w ∈ S.YList := (hM0_Y w).mp hMw
        have hw_out : w ∈ outQ := by
          unfold outQ inRem; rw [List.mem_filter]
          refine ⟨hwY, ?_⟩
          cases ha : S.F0.all (fun X => X w)
          · rfl
          · exfalso; rw [List.all_eq_true] at ha; have := ha A hA.1; rw [hAw] at this; contradiction
        exact ⟨w, hw_out, hAw⟩
      let g0 : SetV n → Fin n := fun A => if h : A ∈ prop0 then Classical.choose (hex0 A h) else u
      have hle := nodup_length_le_of_inj prop0 outQ ((S.M.nodup.filter _).filter _) g0
        (fun A hA => by rw [show g0 A = _ from dif_pos hA]; exact (Classical.choose_spec (hex0 A hA)).1)
        (fun A1 h1 A2 h2 heq => by
          have d1 : g0 A1 = Classical.choose (hex0 A1 h1) := dif_pos h1
          have d2 : g0 A2 = Classical.choose (hex0 A2 h2) := dif_pos h2
          rw [d1, d2] at heq
          have s1 := Classical.choose_spec (hex0 A1 h1)
          have s2 := Classical.choose_spec (hex0 A2 h2)
          unfold prop0 at h1 h2; rw [List.mem_filter] at h1 h2
          exact hdisj0 A1 h1.1 (fun h => by subst h; simp at h1) A2 h2.1 (fun h => by subst h; simp at h2)
            _ (List.mem_filter.mp s1.1).1 s1.2 (by rw [heq]; exact s2.2))
      unfold prop0 aCnt at *; omega
    have hout_ne : outQ ≠ [] := by intro h; rw [h] at hout_ge; simp at hout_ge; omega
    -- Crucial: for every i with siCnt i u ≥ 2, L_i(u) ⊆ Qrem (i.e. EVERY w ∈ outQ has Amax i u w = true)!
    have hAmax_outQ : ∀ i : Fin 3, 2 ≤ S.siCnt i u → ∀ w ∈ outQ, S.Amax i u w = true := by
      intro i hge2 w hw
      unfold outQ inRem at hw; rw [List.mem_filter] at hw
      have hexA0 : ∃ A0 ∈ S.F0, A0 w = false := by
        apply Classical.byContradiction; intro hno
        have hall : S.F0.all (fun A0 => A0 w) = true := by
          rw [List.all_eq_true]; intro A0 hA0
          cases h : A0 w
          · exfalso; exact hno ⟨A0, hA0, h⟩
          · rfl
        simp [hall] at hw
      rcases hexA0 with ⟨A0, hA0, hA0w⟩
      rcases S.Amax_spec i u (by omega) with ⟨hAm_mem, hAm_u, _, _⟩
      -- Consider cup A0 (Amax i u) ∈ Fi i: it contains u (since A0 u = true) and contains Amax i u!
      -- Since Amax i u is maximal proper below Mi i and Amax i u u = false, cup A0 (Amax i u) = Mi i!
      have hcup_Fi : cup A0 (S.Amax i u) ∈ S.Fi i := hA0_cup_Fi i A0 hA0 (S.Amax i u) hAm_mem
      rcases S.Amax_maximal_proper_of_ge2 i hu hge2 _ hcup_Fi (sub_cup_right A0 (S.Amax i u)) with h1 | h2
      · exfalso; have := congrFun h1 u; simp [cup, hall_u A0 hA0, hAm_u] at this
      · have hMiw : S.Mi i w = true := ((S.mem_YList_iff w).mp hw.1).2 i
        rw [← h2] at hMiw; simp [cup, hA0w] at hMiw; exact hMiw
    -- Pick v ∈ outQ maximizing global freq S.M.F!
    rcases exists_max_val outQ hout_ne (fun w => freq S.M.F w) with ⟨v, hv_out, hv_max⟩
    have hv : v ∈ S.YList := (List.mem_filter.mp hv_out).1
    have hvR : v ∈ S.RList := ((S.mem_YList_iff v).mp hv).1
    have huv : u ≠ v := by
      intro h; subst h
      have hu_in : inRem u = true := by unfold inRem; rw [List.all_eq_true]; exact hall_u
      unfold outQ at hv_out; rw [List.mem_filter] at hv_out; simp [hu_in] at hv_out
    -- Prove v ∈ C_u!
    have hv_in_Cu : S.M.avoidSet u v = true := by
      cases h : S.M.avoidSet u v
      · exfalso
        have himp : ∀ A ∈ S.M.F, A v = true → A u = true := by
          intro A hA hAv
          cases hAu : A u
          · have := S.M.avoidSet_ub u hA hAu v hAv; rw [h] at this; contradiction
          · rfl
        -- Contrapositive: every A omitting u also omits v!
        have hsub_omit : ∀ (i : Fin 3) (A : SetV n), A ∈ S.Fi i → A u = false → A v = false := by
          intro i A hA hAu
          cases hAv : A v
          · rfl
          · have := himp A ((S.mem_Fi_iff i A).mp hA).1 hAv; rw [hAu] at this; contradiction
        -- Since sCnt u ≥ rY + 3 ≥ 4, SOME i has siCnt i u ≥ 2!
        have hsu3 := S.eq3_low_omit u hu
        have hsu_ge4 : 4 ≤ S.sCnt u := by have := S.rY_pos; omega
        have hex_i : ∃ i : Fin 3, 2 ≤ S.siCnt i u := by
          unfold sCnt at hsu_ge4
          by_cases h0 : 2 ≤ S.siCnt 0 u
          · exact ⟨0, h0⟩
          · by_cases h1 : 2 ≤ S.siCnt 1 u
            · exact ⟨1, h1⟩
            · exact ⟨2, by omega⟩
        rcases hex_i with ⟨i, hi2⟩
        -- Since Amax i u ∈ Fi i omits u, by hsub_omit it omits v — contradicting hAmax_outQ!
        have hAm_v_false := hsub_omit i (S.Amax i u) (S.Amax_spec i u (by omega)).1 (S.Amax_spec i u (by omega)).2.1
        have hAm_v_true := hAmax_outQ i hi2 v hv_out
        rw [hAm_v_false] at hAm_v_true; contradiction
      · rfl
    -- Build W = u :: outQ.erase v (nodup, all in RList, all satisfy v ∈ C_w)!
    have hu_not_out : u ∉ outQ := by
      intro hm; unfold outQ inRem at hm; rw [List.mem_filter] at hm
      have hu_in : S.F0.all (fun A0 => A0 u) = true := List.all_eq_true.mpr hall_u
      simp [hu_in] at hm
    let W := u :: outQ.erase v
    have hWnd : W.Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun hm => hu_not_out (mem_of_mem_erase hm), nodup_erase (S.YList_nodup.filter _)⟩
    have hF3_v := S.freq_F3_ge_of_avoid_witnesses hv W hWnd
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact huR
        · exact ((S.mem_YList_iff w).mp (List.mem_filter.mp (mem_of_mem_erase hwt)).1).1)
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact hv_in_Cu
        · have hw_out := mem_of_mem_erase hwt
          exact S.mem_avoidSet_of_max_freq hvR ((S.mem_YList_iff w).mp (List.mem_filter.mp hw_out).1).1
            (Ne.symm (ne_of_mem_erase_nodup (S.YList_nodup.filter _) hwt)) (hv_max w hw_out))
    have her_v := length_erase_of_mem hv_out
    have hWlen : W.length = outQ.length := by simp [W]; omega
    -- Apply Counting Rule on every pair (only pairs with N_i ∩ N_j ≠ ∅ need v ∉ L_i(u) ∩ L_j(u), and both have siCnt ≥ 2!)
    rcases (S.exists_reps_Ni 0 hu).2.2 with ⟨N0, rep0, hN0_nd, hN0_sub, hN0_nil, hN0_len, hN0_rep, hN0_disj⟩
    rcases (S.exists_reps_Ni 1 hu).2.2 with ⟨N1, rep1, hN1_nd, hN1_sub, hN1_nil, hN1_len, hN1_rep, hN1_disj⟩
    rcases (S.exists_reps_Ni 2 hu).2.2 with ⟨N2, rep2, hN2_nd, hN2_sub, hN2_nil, hN2_len, hN2_rep, hN2_disj⟩
    have hpair_ge : ∀ (i j : Fin 3) (hij : i ≠ j) (Ni Nj : List (Fin n)) (repAi repAj : Fin n → SetV n),
        Ni.Nodup →
        (∀ w ∈ Ni, w ∈ S.YList ∧ w ≠ u ∧ S.Amax i u w = true) →
        (S.siCnt i u = 0 → Ni = []) → (1 ≤ S.siCnt i u → Ni.length + 1 = S.siCnt i u) →
        (∀ w ∈ Ni, repAi w ∈ S.Fi i ∧ repAi w u = false ∧ repAi w ≠ S.Amax i u ∧ repAi w w = false) →
        (∀ w1 ∈ Ni, ∀ w2 ∈ Ni, w1 ≠ w2 → repAi w1 ≠ repAi w2 ∧ repAi w2 w1 = true) →
        (∀ w ∈ Nj, w ∈ S.YList ∧ w ≠ u ∧ S.Amax j u w = true) →
        (S.siCnt j u = 0 → Nj = []) → (1 ≤ S.siCnt j u → Nj.length + 1 = S.siCnt j u) →
        (∀ w ∈ Nj, repAj w ∈ S.Fi j ∧ repAj w u = false ∧ repAj w ≠ S.Amax j u ∧ repAj w w = false) →
        (∀ w1 ∈ Nj, ∀ w2 ∈ Nj, w1 ≠ w2 → repAj w1 ≠ repAj w2 ∧ repAj w2 w1 = true) →
        (Ni.filter (fun w => Nj.elem w)).length ≤ ((S.Fij i j).filter (fun A => !A u && A v)).length := by
      intro i j hij Ni Nj repAi repAj h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      by_cases hcn : Ni.filter (fun w => Nj.elem w) = []
      · rw [hcn]; simp
      · have hNi_ne : Ni ≠ [] := fun h => hcn (by rw [h]; rfl)
        have hpi : 1 ≤ S.siCnt i u := by
          apply Classical.byContradiction; intro h0; exact hNi_ne (h3 (by omega))
        have hNi_pos : 1 ≤ Ni.length := by cases Ni with | nil => exact absurd rfl hNi_ne | cons _ _ => simp
        have hi2 : 2 ≤ S.siCnt i u := by have := h4 hpi; omega
        exact (S.pair_counting_rule hij hu hv Ni Nj repAi repAj h1 h2 h3 h5 h6 h7 h8 h10 h11).1
          (Or.inl (hAmax_outQ i hi2 v hv_out))
    have c01 := hpair_ge 0 1 (by decide) N0 N1 rep0 rep1 hN0_nd hN0_sub hN0_nil hN0_len hN0_rep hN0_disj hN1_sub hN1_nil hN1_len hN1_rep hN1_disj
    have c02 := hpair_ge 0 2 (by decide) N0 N2 rep0 rep2 hN0_nd hN0_sub hN0_nil hN0_len hN0_rep hN0_disj hN2_sub hN2_nil hN2_len hN2_rep hN2_disj
    have c12 := hpair_ge 1 2 (by decide) N1 N2 rep1 rep2 hN1_nd hN1_sub hN1_nil hN1_len hN1_rep hN1_disj hN2_sub hN2_nil hN2_len hN2_rep hN2_disj
    have hF2_v := S.freq_F2_decomp_u huR hvR
    have hM_bnd := (rep_intersection_bounds (S.YList.erase u) (nodup_erase S.YList_nodup) N0 N1 N2 hN0_nd hN1_nd hN2_nd
      (fun w hw => mem_erase_of_ne (hN0_sub w hw).2.1 (hN0_sub w hw).1)
      (fun w hw => mem_erase_of_ne (hN1_sub w hw).2.1 (hN1_sub w hw).1)
      (fun w hw => mem_erase_of_ne (hN2_sub w hw).2.1 (hN2_sub w hw).1)).2
    have her_u := length_erase_of_mem hu
    have hN0_ge : S.siCnt 0 u ≤ N0.length + 1 :=
      if h : 1 ≤ S.siCnt 0 u then by have := hN0_len h; omega else by omega
    have hN1_ge : S.siCnt 1 u ≤ N1.length + 1 :=
      if h : 1 ≤ S.siCnt 1 u then by have := hN1_len h; omega else by omega
    have hN2_ge : S.siCnt 2 u ≤ N2.length + 1 :=
      if h : 1 ≤ S.siCnt 2 u then by have := hN2_len h; omega else by omega
    have hsuv := hu_max v hv
    have hev := heq4.2.1 v hv
    have hdec_v := S.freq_Low_decomp v
    have hbal := S.low_balance
    have hft := S.M.freq_le_t v
    unfold sCnt rY at *
    omega

theorem impossible {n : Nat} (S : H5Setup n) : False := by
  by_cases ha1 : S.aCnt ≤ 1
  · exact S.kill_a_le_one ha1
  · exact S.kill_a_ge_two (by omega)

end H5Setup

theorem no_minimal_counterexample {n : Nat} (M : MinH5 n) : False := by
  rcases M.exists_three_private_crits with ⟨x, B, hx_c, hx_i, hB_m, hB_p⟩
  exact (H5Setup.mk M x B hx_c hx_i hB_m hB_p).impossible

end MinH5

/-! ### PUBLIC TOP-LEVEL THEOREMS (ZERO external hypotheses, ZERO sorry, ZERO Mathlib!) -/

/-- **Main Theorem (Frankl's Union-Closed Sets Conjecture for Empty-Set-Free Height ≤ 5):**
    Every finite nonempty union-closed family of nonempty sets with no 6-member strict inclusion chain
    contains an element belonging to strictly more than half of its members. -/
theorem frankl_height5
    {n : Nat} (F : List (Fin n → Bool))
    (hnd : F.Nodup)
    (hne : F ≠ [])
    (hnonempty : ∀ A ∈ F, ∃ u : Fin n, A u = true)
    (huc : ∀ A ∈ F, ∀ B ∈ F, (fun u => A u || B u) ∈ F)
    (h5 : NoSixChain F) :
    ∃ u : Fin n, F.length < 2 * (F.filter (fun A => A u)).length := by
  apply Classical.byContradiction
  intro hno
  have hle : ∀ u : Fin n, 2 * freq F u ≤ F.length := by
    intro u; apply Classical.byContradiction; intro hgt
    exact hno ⟨u, by change F.length < 2 * freq F u; omega⟩
  have hCE : IsH5Counterexample F := ⟨hnd, hne, hnonempty, huc, h5, hle⟩
  rcases exists_minimal_counterexample F hCE with ⟨Fmin, hFmin, hMin⟩
  exact (MinH5.mk Fmin hFmin hMin).no_minimal_counterexample

/-- **Corollary (Standard Frankl Conjecture with `∅` for Height ≤ 6):**
    Every finite union-closed family containing `∅` and at least one nonempty set, with no 7-member
    strict inclusion chain, contains an element belonging to at least half of its members. -/
theorem frankl_height6_with_empty
    {n : Nat} (F : List (Fin n → Bool))
    (hnd : F.Nodup)
    (hemp : emptyS n ∈ F)
    (hnt : ∃ A ∈ F, ∃ u : Fin n, A u = true)
    (huc : ∀ A ∈ F, ∀ B ∈ F, (fun u => A u || B u) ∈ F)
    (h6 : NoSevenChain F) :
    ∃ u : Fin n, F.length ≤ 2 * (F.filter (fun A => A u)).length := by
  let F' := F.erase (emptyS n)
  have hF'_len : F'.length + 1 = F.length := length_erase_of_mem hemp
  have hF'_nd : F'.Nodup := nodup_erase hnd
  have hF'_nonempty : ∀ A ∈ F', ∃ u : Fin n, A u = true := by
    intro A hA
    have hne : A ≠ emptyS n := ne_of_mem_erase_nodup hnd hA
    apply Classical.byContradiction; intro hno
    apply hne; funext u
    cases hAu : A u
    · rfl
    · exfalso; exact hno ⟨u, hAu⟩
  have hF'_ne : F' ≠ [] := by
    rcases hnt with ⟨A, hA, u, hAu⟩
    have hne : A ≠ emptyS n := fun h => by rw [h] at hAu; simp [emptyS] at hAu
    have hm : A ∈ F' := mem_erase_of_ne hne hA
    intro hnil; rw [hnil] at hm; simp at hm
  have hF'_uc : ∀ A ∈ F', ∀ B ∈ F', (fun u => A u || B u) ∈ F' := by
    intro A hA B hB
    apply mem_erase_of_ne
    · intro hEq
      rcases hF'_nonempty A hA with ⟨u, hAu⟩
      have := congrFun hEq u; simp [emptyS, hAu] at this
    · exact huc A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)
  have hF'_no6 : NoSixChain F' := by
    intro c1 c2 c3 c4 c5 c6 h1 h2 h3 h4 h5' h6' l12 l23 l34 l45 l56
    have l01 : ssub (emptyS n) c1 :=
      ⟨fun _ h => by simp [emptyS] at h, Ne.symm (ne_of_mem_erase_nodup hnd h1)⟩
    exact h6 (emptyS n) c1 c2 c3 c4 c5 c6 hemp
      (mem_of_mem_erase h1) (mem_of_mem_erase h2) (mem_of_mem_erase h3)
      (mem_of_mem_erase h4) (mem_of_mem_erase h5') (mem_of_mem_erase h6')
      l01 l12 l23 l34 l45 l56
  rcases frankl_height5 F' hF'_nd hF'_ne hF'_nonempty hF'_uc hF'_no6 with ⟨u, hu⟩
  have hu' : F'.length < 2 * freq F' u := hu
  have hfe := MinH5.freq_erase F hnd hemp u
  have hem : emptyS n u = false := rfl
  simp [hem] at hfe
  refine ⟨u, ?_⟩
  change F.length ≤ 2 * freq F u
  dsimp only [F'] at hu' hF'_len
  omega

#print axioms frankl_height5
#print axioms frankl_height6_with_empty

end FranklH5
