module

public import GNW.TorusSixArcHole
public import GNW.TorusSixArcArms

@[expose] public section

/-!
# 第 6.2 节：可用面与两臂的构形（GNW/TorusSixArcStrip.lean 用）

`Cfg C`：可用面 `F`（`f F = g F = hQ F`）、左臂 `L`（按 `f` 降到 `L` 间隙，长 `≥ 1`）、右臂 `R`（按 `g` 降到 `R`
间隙），且 `L.v 0` 处所有面的 `g ≥ f F`（`free`）。`IsMin`：两臂总长最小。

这里是两臂上的取值：左臂 `i ≥ 1` 处 `g ≥ f + 1`（`L_g`），右臂 `f ≥ g`（`R_f`），两臂上 `h = hQ`（`L_h`、`L_q`、
`R_h`、`R_q`）；以及换臂（`withL`、`withR`）与最小性给出的长度下界（`IsMin.L_le`、`IsMin.R_le`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

/-- 可用面与两臂。 -/
structure Cfg (C : E.ArcCtx) where
  F : τ.SFace E.S
  hF : τ.InStrip E.S F
  hFg : τ.gR E.S E.a F = τ.fL E.S F
  hFq : C.hQ F.1 = τ.fL E.S F
  L : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) F
  R : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) F
  hL : 1 ≤ L.len
  free : ∀ Z, τ.AtV E.S Z (L.v 0) → τ.fL E.S F ≤ τ.gR E.S E.a Z

namespace Cfg

variable {C : E.ArcCtx} (X : C.Cfg)

/-- 两臂总长最小。 -/
def IsMin : Prop := ∀ Y : C.Cfg, X.L.len + X.R.len ≤ Y.L.len + Y.R.len

/-- 换左臂（保留第一步的顶点）。 -/
def withL (L' : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X.F) (hL' : 1 ≤ L'.len)
    (hv : L'.v 0 = X.L.v 0) : C.Cfg where
  F := X.F
  hF := X.hF
  hFg := X.hFg
  hFq := X.hFq
  L := L'
  R := X.R
  hL := hL'
  free := by rw [hv]; exact X.free

/-- 换右臂。 -/
def withR (R' : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X.F) : C.Cfg where
  F := X.F
  hF := X.hF
  hFg := X.hFg
  hFq := X.hFq
  L := X.L
  R := R'
  hL := X.hL
  free := X.free

variable {X}

lemma IsMin.L_le (hX : X.IsMin)
    (L' : τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X.F) (hL' : 1 ≤ L'.len)
    (hv : L'.v 0 = X.L.v 0) : X.L.len ≤ L'.len := by
  have := hX (X.withL L' hL' hv)
  simp only [withL] at this
  omega

lemma IsMin.R_le (hX : X.IsMin)
    (R' : τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X.F) :
    X.R.len ≤ R'.len := by
  have := hX (X.withR R')
  simp only [withR] at this
  omega

variable (X)

/-! ## 两臂上的取值 -/

lemma L_inStrip {i : ℕ} (hi : i ≤ X.L.len) : τ.InStrip E.S (X.L.P i) := X.L.inStrip X.hF i hi

lemma R_inStrip {j : ℕ} (hj : j ≤ X.R.len) : τ.InStrip E.S (X.R.P j) := X.R.inStrip X.hF j hj

lemma L_f {i : ℕ} (hi : i ≤ X.L.len) : τ.fL E.S (X.L.P i) = τ.fL E.S X.F - i := X.L.val i hi

lemma R_g {j : ℕ} (hj : j ≤ X.R.len) : τ.gR E.S E.a (X.R.P j) = τ.fL E.S X.F - j := by
  rw [X.R.val j hj, X.hFg]

/-- 左臂 `i ≥ 1` 处 `g ≥ f + 1`。 -/
lemma L_g {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ X.L.len) :
    τ.fL E.S X.F - i + 1 ≤ τ.gR E.S E.a (X.L.P i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have := X.free _ (X.L.atR 0 X.hL)
      push_cast
      linarith
    · have ih' := ih hpos (by omega)
      have hs := C.g_atV (X.L_inStrip (i := i) (by omega)) (X.L.atL i (by omega))
        (X.L.atR i (by omega))
      rw [abs_le] at hs
      push_cast
      linarith [hs.1, hs.2]

/-- 右臂上 `f ≥ g`。 -/
lemma R_f {j : ℕ} (hj : j ≤ X.R.len) : τ.fL E.S X.F - j ≤ τ.fL E.S (X.R.P j) := by
  have := X.R.bound X.hF (ψ := τ.fL E.S) (fun _ _ _ hX hXu hYu => C.f_atV hX hXu hYu) j hj
  rw [abs_le] at this
  linarith [this.1]

lemma L_q {i : ℕ} (hi : i ≤ X.L.len) : C.hQ (X.L.P i).1 = τ.fL E.S X.F - i := by
  have h1 := X.L.bound X.hF (ψ := fun Z => C.hQ Z.1) (fun _ _ _ _ hXu hYu => C.q_atV hXu hYu) i hi
  have h2 := C.q_le_h (X.L_inStrip hi)
  have h3 : τ.hR E.S E.a (X.L.P i) ≤ τ.fL E.S (X.L.P i) := min_le_left _ _
  rw [X.L_f hi] at h3
  rw [abs_le] at h1
  rw [X.hFq] at h1
  linarith [h1.1]

lemma R_q {j : ℕ} (hj : j ≤ X.R.len) : C.hQ (X.R.P j).1 = τ.fL E.S X.F - j := by
  have h1 := X.R.bound X.hF (ψ := fun Z => C.hQ Z.1) (fun _ _ _ _ hXu hYu => C.q_atV hXu hYu) j hj
  have h2 := C.q_le_h (X.R_inStrip hj)
  have h3 : τ.hR E.S E.a (X.R.P j) ≤ τ.gR E.S E.a (X.R.P j) := min_le_right _ _
  rw [X.R_g hj] at h3
  rw [abs_le] at h1
  rw [X.hFq] at h1
  linarith [h1.1]

lemma L_h {i : ℕ} (hi : i ≤ X.L.len) : τ.hR E.S E.a (X.L.P i) = τ.fL E.S X.F - i := by
  have h2 := C.q_le_h (X.L_inStrip hi)
  have h3 : τ.hR E.S E.a (X.L.P i) ≤ τ.fL E.S (X.L.P i) := min_le_left _ _
  rw [X.L_f hi] at h3
  rw [X.L_q hi] at h2
  linarith

lemma R_h {j : ℕ} (hj : j ≤ X.R.len) : τ.hR E.S E.a (X.R.P j) = τ.fL E.S X.F - j := by
  have h2 := C.q_le_h (X.R_inStrip hj)
  have h3 : τ.hR E.S E.a (X.R.P j) ≤ τ.gR E.S E.a (X.R.P j) := min_le_right _ _
  rw [X.R_g hj] at h3
  rw [X.R_q hj] at h2
  linarith

/-- `F` 不是 `L` 间隙。 -/
lemma F_ne_lGap (k : ℤ) : X.F ≠ τ.lGap E.S k := by
  intro h
  have h1 := C.g_lGap k
  have h2 := X.hFg
  rw [h, C.f_lGap] at h2
  linarith

/-- `F` 不是 `R` 间隙。 -/
lemma F_ne_rGap (k : ℤ) : X.F ≠ τ.rGap E.S E.a k := by
  intro h
  have h1 := C.f_rGap k
  have h2 := X.hFg
  rw [h, C.g_rGap] at h2
  linarith

lemma R_len_pos : 1 ≤ X.R.len := by
  by_contra h0
  have h0 : X.R.len = 0 := by omega
  obtain ⟨k, hk⟩ := X.R.last
  rw [h0, X.R.P0] at hk
  exact X.F_ne_rGap k hk

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
