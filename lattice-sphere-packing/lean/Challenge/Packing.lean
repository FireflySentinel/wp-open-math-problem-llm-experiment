import Mathlib

/-!
# Lattice packings and the lattice packing density `Δ_d^L`

The definitions have the same text, in the same order, as in `SpherePack/Packing.lean`.
-/

open MeasureTheory Module Real Metric
noncomputable section
namespace SpherePack

/-- A lattice packing in `ℝ^d`: a full-rank lattice all of whose non-zero vectors have norm `≥ 1`
(balls of radius `1/2` centred at the lattice points are disjoint). -/
structure LatticePacking (d : ℕ) where
  L : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  [discrete : DiscreteTopology L]
  [isLattice : IsZLattice ℝ L]
  sep : ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖

/-- density `vol(B(1/2)) / covol(L)` -/
def LatticePacking.density {d : ℕ} (P : LatticePacking d) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))).toReal / ZLattice.covolume P.L

/-- `Δ_d^L`, the supremum of lattice packing densities -/
def latticeDensity (d : ℕ) : ℝ := ⨆ P : LatticePacking d, P.density

end SpherePack
