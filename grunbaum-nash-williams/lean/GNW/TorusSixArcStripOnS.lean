module

public import GNW.TorusSixArcStripCfg

@[expose] public section

/-!
# 第 6.2 节：最小构形两臂的顶点与 `S`（GNW/TorusSixArcStrip.lean 用）

* `L_sector`：左臂顶点若在 `S` 上则是 `L` 份（`R` 份由 `rcopy_vals` 的取值排除）；`R_sector` 同理。
* `IsMin.L_inner`：最小构形左臂第 `i < len - 1` 步的顶点不在 `S` 上（`L` 份时用 `lcopy`、`lcopy_vals` 的低间隙
  `replace` 更短）；`IsMin.R_inner` 同理（`rcopy_vals`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

namespace Cfg

variable {C : E.ArcCtx} (X : C.Cfg)

/-- 左臂顶点若在 `S` 上则是 `L` 份。 -/
lemma L_sector {i : ℕ} (hi : i < X.L.len) {i₀ : Fin (E.n + 1)}
    (hv : M.vert (X.L.v i).1 = E.S.vertex i₀) : (X.L.v i).1 ∈ E.S.sector i₀ := by
  by_contra hns
  have hr : τ.InStripD E.S (X.L.v i) :=
    AtV.inStripD E.hS (X.L_inStrip (i := i) (by omega)) (X.L.atL i hi)
  obtain ⟨k, -, -, hk⟩ := C.rcopy_vals hr hv hns
  obtain ⟨-, -, hq0⟩ := hk _ (X.L.atL i hi)
  obtain ⟨-, hf1, hq1⟩ := hk _ (X.L.atR i hi)
  have e0 := X.L_q (i := i) (by omega)
  have e1 := X.L_q (i := i + 1) (by omega)
  have e2 := X.L_f (i := i + 1) (by omega)
  push_cast at e1 e2
  rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> omega

/-- 右臂顶点若在 `S` 上则是 `R` 份。 -/
lemma R_sector {j : ℕ} (hj : j < X.R.len) {i₀ : Fin (E.n + 1)}
    (hv : M.vert (X.R.v j).1 = E.S.vertex i₀) : (X.R.v j).1 ∉ E.S.sector i₀ := by
  have _ := hv
  intro hs
  have hr : τ.InStripD E.S (X.R.v j) :=
    AtV.inStripD E.hS (X.R_inStrip (j := j) (by omega)) (X.R.atL j hj)
  obtain ⟨k, -, -, hk⟩ := C.lcopy_vals hr hs
  obtain ⟨-, -, hq0⟩ := hk _ (X.R.atL j hj)
  obtain ⟨-, hg1, hq1⟩ := hk _ (X.R.atR j hj)
  have e0 := X.R_q (j := j) (by omega)
  have e1 := X.R_q (j := j + 1) (by omega)
  have e2 := X.R_g (j := j + 1) (by omega)
  push_cast at e1 e2
  rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> omega

variable {X}

/-- 最小构形左臂非末步的顶点不在 `S` 上。 -/
lemma IsMin.L_inner (hX : X.IsMin) {i : ℕ} (hi : i + 1 < X.L.len) (i₀ : Fin (E.n + 1)) :
    M.vert (X.L.v i).1 ≠ E.S.vertex i₀ := by
  intro hv
  have hi' : i < X.L.len := by omega
  have hs := X.L_sector hi' hv
  have hr : τ.InStripD E.S (X.L.v i) :=
    AtV.inStripD E.hS (X.L_inStrip (i := i) (by omega)) (X.L.atL i hi')
  obtain ⟨hsv, -⟩ := C.lcopy hr hs
  obtain ⟨k, hk1, -, hk⟩ := C.lcopy_vals hr hs
  obtain ⟨hf0, -, -⟩ := hk _ (X.L.atL i hi')
  obtain ⟨hf1, -, -⟩ := hk _ (X.L.atR i hi')
  have e0 := X.L_f (i := i) (by omega)
  have e1 := X.L_f (i := i + 1) (by omega)
  push_cast at e1
  have hkv : k = τ.fL E.S X.F - (i + 1) := by
    rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1 <;> omega
  have hZ : τ.AtV E.S (τ.lGap E.S k) (X.L.v i) := by
    have h := atV_scf (τ := τ) (S := E.S) (E.S.outC i₀, (X.L.v i).2)
    rw [hk1] at h
    exact AtV.congr hsv.symm h
  obtain ⟨A', hlen, -, hv'⟩ := X.L.replace hi' hZ (by rw [C.f_lGap]; exact hkv) ⟨k, rfl⟩
  have := hX.L_le A' (by omega) (hv' 0 (Nat.zero_le _))
  omega

/-- 最小构形右臂非末步的顶点不在 `S` 上。 -/
lemma IsMin.R_inner (hX : X.IsMin) {j : ℕ} (hj : j + 1 < X.R.len) (i₀ : Fin (E.n + 1)) :
    M.vert (X.R.v j).1 ≠ E.S.vertex i₀ := by
  intro hv
  have hj' : j < X.R.len := by omega
  have hns := X.R_sector hj' hv
  have hr : τ.InStripD E.S (X.R.v j) :=
    AtV.inStripD E.hS (X.R_inStrip (j := j) (by omega)) (X.R.atL j hj')
  obtain ⟨hsv, -⟩ := C.rcopy hr hv hns
  obtain ⟨k, -, hk1, hk⟩ := C.rcopy_vals hr hv hns
  obtain ⟨hg0, -, -⟩ := hk _ (X.R.atL j hj')
  obtain ⟨hg1, -, -⟩ := hk _ (X.R.atR j hj')
  have e0 := X.R_g (j := j) (by omega)
  have e1 := X.R_g (j := j + 1) (by omega)
  push_cast at e1
  have hkv : k + 1 = τ.gR E.S E.a X.F - (j + 1) := by
    rw [X.hFg]
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> omega
  have hZ : τ.AtV E.S (τ.rGap E.S E.a k) (X.R.v j) := by
    have h := atV_ccf (τ := τ) (S := E.S) (E.S.inC i₀, (X.R.v j).2)
    rw [hk1] at h
    exact AtV.congr hsv.symm h
  obtain ⟨A', hlen, -, -⟩ := X.R.replace hj' hZ (by rw [C.g_rGap]; exact hkv) ⟨k, rfl⟩
  have := hX.R_le A'
  omega

end Cfg

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
