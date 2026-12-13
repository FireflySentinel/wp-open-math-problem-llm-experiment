module

public import GNW.TorusCylDiscDefs

@[expose] public section

/-!
# 盘的端点数据：基本事实

记号见 GNW/TorusCylDiscDefs.lean。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-- 布尔值与其否定不同。 -/
private lemma bool_ne_not (b : Bool) : b ≠ !b := by cases b <;> decide

namespace VFCurve

lemma hOut_ne_hIn (hS : S.IsSimple) : S.hOut ≠ S.hIn :=
  fun h => VFCurve.cut_cornerFace_inC_ne_outC hS 0 0 h.symm

lemma holeC_true (p : Fin (n + 1)) (t : ℕ) : S.holeC true p t = S.outC (p - (t : Fin (n + 1))) := rfl

lemma holeC_false (p : Fin (n + 1)) (t : ℕ) :
    S.holeC false p t = S.inC (p + 1 + (t : Fin (n + 1))) := rfl

lemma hole_true_eq_hOut : S.hole true = S.hOut := rfl

lemma hole_false_eq_hIn : S.hole false = S.hIn := rfl

lemma hole_injective (hS : S.IsSimple) {o o' : Bool} (h : S.hole o = S.hole o') : o = o' := by
  cases o <;> cases o'
  · rfl
  · rw [hole_false_eq_hIn, hole_true_eq_hOut] at h
    exact absurd h.symm (hOut_ne_hIn hS)
  · rw [hole_true_eq_hOut, hole_false_eq_hIn] at h
    exact absurd h (hOut_ne_hIn hS)
  · rfl

lemma cut_cornerFace_inC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hole false := by
  rw [hole_false_eq_hIn]
  exact VFCurve.cut_cornerFace_inC hS i 0

lemma cut_cornerFace_outC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hole true := by
  rw [hole_true_eq_hOut]
  exact VFCurve.cut_cornerFace_outC hS i 0

/-- 角 `inC i` 在 `M` 中所在的面是 `S.face (i - 1)`。 -/
lemma cornerFace_inC_eq_face_pred (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) :=
  (M.cornerFace_eq _).trans (S.face_α_inC i)

/-- 第 `i` 个曲线顶点的两份在 `Z` 中不同。 -/
lemma cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)

/-- 两个不同的半边都是第 `i` 个曲线顶点的切口角，则它们在 `Z` 中不在同一顶点。 -/
lemma false_of_pair_cut_vert (hS : S.IsSimple) {i : Fin (n + 1)} {y z : D}
    (hy : y = S.inC i ∨ y = S.outC i) (hz : z = S.inC i ∨ z = S.outC i) (hne : y ≠ z)
    (hv : S.cut.vert y = S.cut.vert z) : False := by
  have h := cut_vert_inC_ne_outC hS i
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact hne rfl
  · exact h hv
  · exact h hv.symm
  · exact hne rfl

/-- 在 `Z` 中落在洞上的角，在 `M` 中落在 `S` 经过的某个面上。 -/
lemma exists_face_of_cut_cornerFace_hole {x : D} {o : Bool} (h : S.cut.cornerFace x = S.hole o) :
    ∃ p, M.cornerFace x = S.face p := by
  by_contra hno
  push Not at hno
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i hi => hno i ((M.cornerFace_eq x).trans hi)
  have h2 := VFCurve.cut_face_ne_new_of_not_mem (S := S) hz
  have e : S.cut.face (M.α x) = S.cut.cornerFace x := (S.cut.cornerFace_eq x).symm
  rw [e, h] at h2
  cases o
  · rw [hole_false_eq_hIn] at h2
    exact h2.1 rfl
  · rw [hole_true_eq_hOut] at h2
    exact h2.2 rfl

lemma holeC_mem_S (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    ∃ j, S.holeC o p t = S.inC j ∨ S.holeC o p t = S.outC j := by
  cases o
  · exact ⟨_, Or.inl (holeC_false p t)⟩
  · exact ⟨_, Or.inr (holeC_true p t)⟩

lemma holeC_inj (hS : S.IsSimple) {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n)
    (h : S.holeC o p t = S.holeC o p t') : t = t' := by
  cases o
  · simp only [holeC_false] at h
    have h1 := (add_right_inj (p + 1)).1 (VFCurve.inC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1
  · simp only [holeC_true] at h
    have h1 := sub_right_inj.1 (VFCurve.outC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1

lemma holeC_ne (hS : S.IsSimple) {o o' : Bool} (ho : o ≠ o') (p p' : Fin (n + 1)) (t t' : ℕ) :
    S.holeC o p t ≠ S.holeC o' p' t' := by
  cases o <;> cases o'
  · exact absurd rfl ho
  · rw [holeC_false, holeC_true]
    exact VFCurve.inC_ne_outC hS _ _
  · rw [holeC_true, holeC_false]
    exact (VFCurve.inC_ne_outC hS _ _).symm
  · exact absurd rfl ho

/-- 同一洞上的切口角都是某个 `holeC`。 -/
lemma exists_holeC (o : Bool) (p i : Fin (n + 1)) :
    ∃ t ≤ n, S.holeC o p t = if o then S.outC i else S.inC i := by
  cases o
  · refine ⟨(i - p - 1).val, Nat.lt_succ_iff.1 (i - p - 1).isLt, ?_⟩
    rw [holeC_false, Fin.cast_val_eq_self]
    exact congrArg S.inC (by abel)
  · refine ⟨(p - i).val, Nat.lt_succ_iff.1 (p - i).isLt, ?_⟩
    rw [holeC_true, Fin.cast_val_eq_self, sub_sub_cancel]
    rfl

lemma cut_cornerFace_holeC (hS : S.IsSimple) (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.cut.cornerFace (S.holeC o p t) = S.hole o := by
  cases o
  · rw [holeC_false]
    exact cut_cornerFace_inC_eq_hole hS _
  · rw [holeC_true]
    exact cut_cornerFace_outC_eq_hole hS _

lemma holeC_mod (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p (t + (n + 1)) = S.holeC o p t := by
  have h : ((t + (n + 1) : ℕ) : Fin (n + 1)) = (t : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mod_right])
  simp only [holeC, h]

end VFCurve

namespace CylArc

variable (CA : CylArc S)

lemma eS_le : CA.eS ≤ 1 := by
  unfold eS; split_ifs <;> omega

lemma eE_le : CA.eE ≤ 1 := by
  unfold eE; split_ifs <;> omega

lemma exists_of_eS_eq_one (h : CA.eS = 1) :
    ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  by_contra hc
  unfold eS at h
  split_ifs at h
  all_goals first | omega | contradiction

lemma eS_eq_one_of (h : ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i) : CA.eS = 1 := by
  unfold eS
  split_ifs
  all_goals rfl

lemma not_exists_of_eS_eq_zero (h : CA.eS = 0) :
    ¬ ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  intro hc
  unfold eS at h
  split_ifs at h

lemma exists_of_eE_eq_one (h : CA.eE = 1) :
    ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  by_contra hc
  unfold eE at h
  split_ifs at h

lemma eE_eq_one_of
    (h : ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i) :
    CA.eE = 1 := by
  unfold eE
  split_ifs
  all_goals rfl

lemma not_exists_of_eE_eq_zero (h : CA.eE = 0) :
    ¬ ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  intro hc
  unfold eE at h
  split_ifs at h

lemma zero_eq_last_of_m (hm : CA.m = 0) : (0 : Fin (CA.m + 1)) = Fin.last CA.m :=
  Fin.ext (by simp [hm])

lemma bL_eq_hole (hS : S.IsSimple) : CA.bL = S.hole CA.oL := by
  rcases CA.holes with ⟨h1, -⟩ | ⟨h1, -⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, VFCurve.hole_true_eq_hOut]
    exact h1
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, VFCurve.hole_false_eq_hIn]
    exact h1

lemma bR_eq_hole (hS : S.IsSimple) : CA.bR = S.hole (!CA.oL) := by
  rcases CA.holes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, Bool.not_true, VFCurve.hole_false_eq_hIn]
    exact h2
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, Bool.not_false, VFCurve.hole_true_eq_hOut]
    exact h2

lemma oL_eq_of_bL (hS : S.IsSimple) {o : Bool} (h : CA.bL = S.hole o) : CA.oL = o :=
  VFCurve.hole_injective hS ((CA.bL_eq_hole hS).symm.trans h)

lemma oL_eq_of_bR (hS : S.IsSimple) {o : Bool} (h : CA.bR = S.hole o) : CA.oL = !o := by
  have := VFCurve.hole_injective hS ((CA.bR_eq_hole hS).symm.trans h)
  rw [← this, Bool.not_not]

lemma cornerFace_inC_zero (hS : S.IsSimple) : M.cornerFace (CA.arc.inC 0) = S.face CA.pL := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.start.trans (CA.bL_eq_hole hS))
  unfold pL
  split_ifs
  all_goals exact Classical.choose_spec h

lemma cornerFace_outC_last (hS : S.IsSimple) :
    M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face CA.pR := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.stop.trans (CA.bR_eq_hole hS))
  unfold pR
  split_ifs
  all_goals exact Classical.choose_spec h

lemma inC_zero_eq_holeC (hS : S.IsSimple) (h : CA.eS = 1) : CA.arc.inC 0 = S.holeC CA.oL CA.pL 0 := by
  have hp := CA.cornerFace_inC_zero hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eS_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pL := hp
    rw [ho, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp

lemma outC_last_eq_holeC (hS : S.IsSimple) (h : CA.eE = 1) :
    CA.arc.outC (Fin.last CA.m) = S.holeC (!CA.oL) CA.pR 0 := by
  have hp := CA.cornerFace_outC_last hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eE_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bR hS (o := false) (CA.arc.stop.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, Bool.not_true, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bR hS (o := true) (CA.arc.stop.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pR := hp
    rw [ho, Bool.not_false, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp

lemma inC_zero_not_S (h : CA.eS = 0) (i : Fin (n + 1)) :
    CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i := by
  have hc := CA.not_exists_of_eS_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩

lemma outC_last_not_S (h : CA.eE = 0) (i : Fin (n + 1)) :
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i := by
  have hc := CA.not_exists_of_eE_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩

/-- 弧的角与 `S` 的切口角重合，只能是弧端角。 -/
lemma arc_eq_S (hS : S.IsSimple) {k : Fin (CA.m + 1)} {i : Fin (n + 1)} {x : D}
    (hx : x = CA.arc.inC k ∨ x = CA.arc.outC k) (hxS : x = S.inC i ∨ x = S.outC i) :
    (x = CA.arc.inC 0 ∧ CA.eS = 1) ∨ (x = CA.arc.outC (Fin.last CA.m) ∧ CA.eE = 1) := by
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hxv : M.vert x = S.vertex i := by
    rcases hxS with rfl | rfl
    · rfl
    · exact VFCurve.vert_outC S i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := by
    rcases hx with rfl | rfl
    · exact hxv
    · exact (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).trans hxv
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, hxS⟩⟩
    · by_cases hm : CA.m = 0
      · have hl := CA.zero_eq_last_of_m hm
        rw [hl] at hxS
        exact Or.inr ⟨by rw [hl], CA.eE_eq_one_of ⟨i, hxS⟩⟩
      · exfalso
        rcases CA.start i hkv with h1 | h1 | h1
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inl h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inr h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact hm h1.1
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    have hm : CA.m ≠ 0 := fun h => hk0 (by simp [h])
    rcases hx with rfl | rfl
    · exfalso
      rcases CA.stop i hkv' with h1 | h1 | h1
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inl h1) (CA.arc.ne _) (hZv _)
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inr h1) (CA.arc.ne _) (hZv _)
      · exact hm h1.1
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, hxS⟩⟩

/-- 左洞上 `eS ≤ t ≤ n` 的切口角不是弧的角。 -/
lemma holeC_L_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC CA.oL CA.pL t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) CA.oL CA.pL t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega
  · rw [CA.outC_last_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not _) _ _ _ _ he

/-- 右洞上 `eE ≤ t ≤ n` 的切口角不是弧的角。 -/
lemma holeC_R_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC (!CA.oL) CA.pR t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) (!CA.oL) CA.pR t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not _).symm _ _ _ _ he
  · rw [CA.outC_last_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega

/-! ### 盘的旋转与面置换 -/

lemma disc_σ_inC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.inC k) = S.cut.σ (CA.arc.outC k) :=
  VFArc.cut_σ_inC CA.simple k

lemma disc_σ_outC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.outC k) = S.cut.σ (CA.arc.inC k) :=
  VFArc.cut_σ_outC CA.simple k

lemma disc_σ_of_not_arc {x : D} (hx : ¬ CA.IsArcC x) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (A := CA.arc) fun k => ⟨fun h => hx ⟨k, Or.inl h⟩, fun h => hx ⟨k, Or.inr h⟩⟩

/-- 不碰切口角处，`Δ.φ = M.φ`。 -/
lemma disc_φ_of_not_cut {z : D} (hz : ¬ CA.IsCutC (M.α z)) : CA.disc.φ z = M.φ z := by
  have h1 : ¬ CA.IsArcC (M.α z) := fun h => hz (Or.inr h)
  have h2 : ∀ i, M.α z ≠ S.inC i ∧ M.α z ≠ S.outC i := fun i =>
    ⟨fun h => hz (Or.inl ⟨i, Or.inl h⟩), fun h => hz (Or.inl ⟨i, Or.inr h⟩)⟩
  show CA.disc.σ (M.α z) = M.σ (M.α z)
  rw [CA.disc_σ_of_not_arc h1, VFCurve.cut_σ_of_ne h2]

lemma disc_pow_eq_of_not_cut {d : D} {t : ℕ} (H : ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := fun j hj =>
  pow_apply_eq_of_agree M.φ CA.disc.φ d j (fun k hk => CA.disc_φ_of_not_cut (H k (by omega)))

lemma disc_pow_eq_of_not_cut' {d : D} {t : ℕ}
    (H : ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega)
    have hc : ¬ CA.IsCutC (M.α ((M.φ ^ j) d)) := by
      rw [← e]; exact H j (by omega)
    rw [pow_succ', Perm.mul_apply, e, CA.disc_φ_of_not_cut hc, pow_succ', Perm.mul_apply]

/-- `WalkTo` 可以在 `M` 里看。 -/
lemma walkTo_iff (d y : D) : CA.WalkTo d y ↔
    ∃ t : ℕ, (M.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d)) := by
  constructor
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut' H
    refine ⟨t, by rw [← E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [← E k hk.le]
    exact H k hk
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut H
    refine ⟨t, by rw [E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [E k hk.le]
    exact H k hk

/-! ### 边界面与原来的面 -/

/-- 落在洞上的半边在弧经过的面里。 -/
lemma onFace_of_hole {z : D} (h : S.cut.face z = S.hOut ∨ S.cut.face z = S.hIn) :
    CA.arc.OnFace z := by
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases h with h | h
  · exact Or.inl (h.trans hL.symm)
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inl (h.trans hL.symm)

/-- 切口角都在边界面 `B = Δ.cornerFace (a.inC 0)` 上。 -/
lemma disc_cornerFace_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) :
    CA.disc.cornerFace x = CA.disc.cornerFace (CA.arc.inC 0) := by
  rw [CA.disc.cornerFace_eq x]
  apply (VFArc.cut_face_eq_bnd_iff CA.simple _).2
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact CA.onFace_of_hole (Or.inr ((S.cut.cornerFace_eq (S.inC i)).symm.trans
      (VFCurve.cut_cornerFace_inC hS i 0)))
  · exact CA.onFace_of_hole (Or.inl ((S.cut.cornerFace_eq (S.outC i)).symm.trans
      (VFCurve.cut_cornerFace_outC hS i 0)))
  · exact VFArc.onFace_α_inC (A := CA.arc) k
  · exact VFArc.onFace_α_outC (A := CA.arc) k

lemma split_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : CA.Split x := by
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨i, VFCurve.vert_outC S i⟩
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inr ⟨k, CA.arc.vert_outC k⟩

/-- 边界面以外的面都是原来的面。 -/
lemma disc_face_of_ne (hS : S.IsSimple) {z : D}
    (hz : CA.disc.face z ≠ CA.disc.cornerFace (CA.arc.inC 0)) (w : D) :
    CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z := by
  have h1 : ¬ CA.arc.OnFace z := fun h => hz ((VFArc.cut_face_eq_bnd_iff CA.simple z).2 h)
  have h2 : ∀ i, M.face z ≠ S.face i := by
    intro i hi
    apply h1
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact CA.onFace_of_hole (Or.inr h)
    · exact CA.onFace_of_hole (Or.inl h)
  rw [eq_comm (a := CA.disc.face w), VFArc.cut_face_eq_iff_of_not_onFace CA.simple h1 w,
    VFCurve.cut_face_eq_iff_of_not_mem h2 w, eq_comm]

/-! ### 弧端所在的那一份 -/

lemma UO_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UO k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = true) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = false) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq hi).trans (VFCurve.vert_outC S i)
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exfalso
      rw [h1] at hi
      exact hio hi
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bL hS (o := true)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exact (hk0 (by simp [hm])).elim

lemma UI_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UI k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = false) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = true) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := VFCurve.vert_eq_of_cut_vert_eq hi
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bL hS (o := false)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [h1] at hi
      exact hio hi.symm
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi.symm
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi.symm
    · exact (hk0 (by simp [hm])).elim

lemma UO_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = true) : CA.UO 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_true] at h
  exact ⟨_, congrArg S.cut.vert h⟩

lemma UI_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = false) : CA.UI 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_false] at h
  exact ⟨_, congrArg S.cut.vert h⟩

lemma UO_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = false) : CA.UO (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_false, VFCurve.holeC_true] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩

lemma UI_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = true) : CA.UI (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_true, VFCurve.holeC_false] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩

end CylArc

end GNW.CMap
