import Mathlib

/-!
# Common definitions
-/

open MeasureTheory Real Module
noncomputable section
namespace SpherePack

/-- Volume of the unit ball in a `d`-dimensional Euclidean space (`InnerProductSpace.volume_ball`). -/
def vball (d : ℕ) : ℝ := √π ^ d / Real.Gamma (d / 2 + 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An orthonormal (for the Hilbert–Schmidt inner product `⟨H,K⟩ = tr(HK)`) family of traceless
symmetric operators: coordinates `x ∈ ℝ^m` on the deformation space `Q` (`Q_0` of §1;
`A_x = I + √(2/q) x` in §3). -/
structure IsDeformFamily {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) : Prop where
  symm : ∀ k, (H k).IsSymmetric
  trace_zero : ∀ k, LinearMap.trace ℝ V (H k) = 0
  orthonormal : ∀ k l, LinearMap.trace ℝ V (H k ∘ₗ H l) = if k = l then 1 else 0

/-- The constraint offset of a vector `v`: `v^T (I + √(2/m) ∑ x_k H_k) v ≥ 1` iff
`⟪-c_v, x⟫ ≤ bval H v * ‖c_v‖` where `c_v = (⟪H_k v, v⟫)_k`. -/
def bval {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (v : V) : ℝ :=
  √((m : ℝ) / 2) * (‖v‖ ^ 2 - 1) / √(∑ k, (inner ℝ (H k v) v) ^ 2)

end SpherePack
