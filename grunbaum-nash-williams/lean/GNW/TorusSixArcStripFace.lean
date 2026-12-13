module

public import GNW.TorusSixArcStripCfg

@[expose] public section

/-!
# 第 6.2 节：最小构形两臂内部面的简单性（GNW/TorusSixArcStrip.lean 用）

`X` 是两臂总长最小的构形（`Cfg.IsMin`）。
* `IsMin.L_hole`、`IsMin.R_hole`：两臂内部面不在洞里（`lGap_of_hOut`、`rGap_of_hIn`；`trunc` 更短，或取值矛盾）。
* `IsMin.L_face_inj`、`IsMin.R_face_inj`：同一臂上投影相同的内部面相同（`sface_eq_shift`、`cut_face` 更短；
  左臂 `i = 0` 处由 `f - g` 的平移不变性排除）。
* `IsMin.LR_face`：左臂内部面与右臂 `j ≥ 1` 处的面投影不同（`f - g` 的符号）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} {X : C.Cfg}

/-- 左臂内部面不在洞里。 -/
lemma IsMin.L_hole (hX : X.IsMin) {i : ℕ} (hi : i < X.L.len) :
    (X.L.P i).2 ≠ E.S.hOut ∧ (X.L.P i).2 ≠ E.S.hIn := by
  have hsi := X.L_inStrip hi.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := C.lGap_of_hOut hsi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [X.L.P0] at hk
      exact X.F_ne_lGap k hk
    · obtain ⟨A', hlen, -, hv⟩ := X.L.trunc hi.le ⟨k, hk⟩
      have := hX.L_le A' (by omega) (hv 0 hpos)
      omega
  · obtain ⟨k, hk⟩ := C.rGap_of_hIn hsi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [X.L.P0] at hk
      exact X.F_ne_rGap k hk
    · have h1 := X.L_g (i := i) (by omega) hi.le
      have h2 := X.L_f hi.le
      rw [hk] at h1 h2
      have h3 := C.g_rGap k
      have h4 := C.f_rGap k
      linarith

/-- 右臂内部面不在洞里。 -/
lemma IsMin.R_hole (hX : X.IsMin) {j : ℕ} (hj : j < X.R.len) :
    (X.R.P j).2 ≠ E.S.hOut ∧ (X.R.P j).2 ≠ E.S.hIn := by
  have hsj := X.R_inStrip hj.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := C.lGap_of_hOut hsj h
    have h1 := X.R_g hj.le
    have h2 := X.R_f hj.le
    rw [hk] at h1 h2
    have h3 := C.f_lGap k
    have h4 := C.g_lGap k
    linarith
  · obtain ⟨k, hk⟩ := C.rGap_of_hIn hsj h
    obtain ⟨A', hlen, -, -⟩ := X.R.trunc hj.le ⟨k, hk⟩
    have := hX.R_le A'
    omega

/-- 左臂上 `i < i'` 处的内部面投影不同。 -/
lemma IsMin.L_face_lt (hX : X.IsMin) {i i' : ℕ} (hii : i < i') (hi' : i' < X.L.len)
    (h : (X.L.P i).2 = (X.L.P i').2) : False := by
  have hi : i < X.L.len := hii.trans hi'
  obtain ⟨hout, hin⟩ := hX.L_hole hi
  obtain ⟨t, ht⟩ := C.sface_eq_shift (X.L_inStrip hi.le) (X.L_inStrip hi'.le) h hin hout
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [X.L.P0] at ht
    have h1 := C.f_shift X.hF t
    have h2 := C.g_shift X.hF t
    rw [← ht] at h1 h2
    have h3 := X.L_f hi'.le
    have h4 := X.L_g (i := i') (by omega) hi'.le
    have h5 := X.hFg
    linarith
  · have hsh : ∀ (Z : τ.SFace E.S) (t : ℤ), τ.InStrip E.S Z →
        τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) Z) = τ.fL E.S Z + t * (E.n + 1) :=
      fun Z t hZ => C.f_shift hZ t
    have hGsh : ∀ (Z : τ.SFace E.S) (t : ℤ), (∃ k, Z = τ.lGap E.S k) →
        ∃ k, τ.sshift E.S (t • τ.curveCls E.S) Z = τ.lGap E.S k := by
      rintro Z t ⟨k, rfl⟩
      exact ⟨k + t * (E.n + 1), (lGap_add_zsmul k t).symm⟩
    obtain ⟨A', hlen, -, hv⟩ := X.L.cut_face E.hS X.hF hsh hGsh hii hi'.le ht
    have := hX.L_le A' (by omega) (hv 0 hpos)
    omega

/-- 右臂上 `j < j'` 处的内部面投影不同。 -/
lemma IsMin.R_face_lt (hX : X.IsMin) {j j' : ℕ} (hjj : j < j') (hj' : j' < X.R.len)
    (h : (X.R.P j).2 = (X.R.P j').2) : False := by
  have hj : j < X.R.len := hjj.trans hj'
  obtain ⟨hout, hin⟩ := hX.R_hole hj
  obtain ⟨t, ht⟩ := C.sface_eq_shift (X.R_inStrip hj.le) (X.R_inStrip hj'.le) h hin hout
  have hsh : ∀ (Z : τ.SFace E.S) (t : ℤ), τ.InStrip E.S Z →
      τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) Z) = τ.gR E.S E.a Z + t * (E.n + 1) :=
    fun Z t hZ => C.g_shift hZ t
  have hGsh : ∀ (Z : τ.SFace E.S) (t : ℤ), (∃ k, Z = τ.rGap E.S E.a k) →
      ∃ k, τ.sshift E.S (t • τ.curveCls E.S) Z = τ.rGap E.S E.a k := by
    rintro Z t ⟨k, rfl⟩
    exact ⟨k + t * (E.n + 1), (rGap_add_zsmul E.a k t).symm⟩
  obtain ⟨A', hlen, -, -⟩ := X.R.cut_face E.hS X.hF hsh hGsh hjj hj'.le ht
  have := hX.R_le A'
  omega

/-- 左臂内部面投影两两不同。 -/
lemma IsMin.L_face_inj (hX : X.IsMin) {i i' : ℕ} (hi : i < X.L.len) (hi' : i' < X.L.len)
    (h : (X.L.P i).2 = (X.L.P i').2) : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (hX.L_face_lt hlt hi' h).elim
  · exact heq
  · exact (hX.L_face_lt hgt hi h.symm).elim

/-- 右臂内部面投影两两不同。 -/
lemma IsMin.R_face_inj (hX : X.IsMin) {j j' : ℕ} (hj : j < X.R.len) (hj' : j' < X.R.len)
    (h : (X.R.P j).2 = (X.R.P j').2) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (hX.R_face_lt hlt hj' h).elim
  · exact heq
  · exact (hX.R_face_lt hgt hj h.symm).elim

/-- 左臂内部面与右臂 `j ≥ 1` 处的内部面投影不同。 -/
lemma IsMin.LR_face (hX : X.IsMin) {i j : ℕ} (hi : i < X.L.len) (hj1 : 1 ≤ j) (hj : j < X.R.len) :
    (X.L.P i).2 ≠ (X.R.P j).2 := by
  intro h
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h' : (X.R.P 0).2 = (X.R.P j).2 := by rw [X.R.P0, ← h, X.L.P0]
    have := hX.R_face_inj (by omega) hj h'
    omega
  · obtain ⟨hout, hin⟩ := hX.L_hole hi
    obtain ⟨t, ht⟩ := C.sface_eq_shift (X.L_inStrip hi.le) (X.R_inStrip hj.le) h hin hout
    have h1 := C.f_shift (X.L_inStrip hi.le) t
    have h2 := C.g_shift (X.L_inStrip hi.le) t
    rw [← ht] at h1 h2
    have h3 := X.L_f hi.le
    have h4 := X.L_g (i := i) (by omega) hi.le
    have h5 := X.R_g hj.le
    have h6 := X.R_f hj.le
    linarith

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
