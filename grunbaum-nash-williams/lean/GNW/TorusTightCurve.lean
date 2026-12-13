module

public import GNW.TorusTightCurvePf

@[expose] public section

/-!
# 紧围线：类为 `Y`、经过 `N` 个顶点的曲线（证明在 `GNW/TorusTightCurvePf.lean`）
-/

open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-- 有类为 `Y`、恰好经过 `det (cls A) Y` 个顶点的曲线。 -/
theorem exists_curve : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y :=
  T.exists_curve_pf

/-- 同上，并且曲线的顶点恰是各分界点所在的顶点：第 `i` 个顶点是某个分界点 `(o, z)`
（`T.IsX o z`）的顶点 `vert o`，每个分界点的顶点都是曲线的某个顶点。 -/
theorem exists_curve_X : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) :=
  T.exists_curve_X_pf

end GNW.CMap.TorusCoords.TightSetup
