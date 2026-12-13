module

public import GNW.TorusTightSimplePf

@[expose] public section

/-!
# 紧围线：顶点最少的曲线是简单的（证明在 `GNW/TorusTightSimplePf.lean`）
-/

open Equiv Function

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 类为 `Y`（本原）的曲线中顶点最少者，若顶点数等于 `det XA Y`，而 `XA`、`XB` 两个不同的类
都满足弱对偶且在 `Y` 上取同一值，则它是简单的。 -/
theorem isSimple_of_min (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple :=
  isSimple_of_min_pf τ hY hwdA hwdB hBY hne S hS hn hmin

/-- 类为 `Y`（本原）、恰好经过 `det XA Y` 个顶点的曲线是简单的（最少性由弱对偶自动成立）。 -/
theorem isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple :=
  isSimple_of_min τ hY hwdA hwdB hBY hne S hS hn fun m S' hS' => by
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega

end GNW.CMap.TorusCoords
