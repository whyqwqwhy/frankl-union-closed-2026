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
