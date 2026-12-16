import Mathlib

/-!
# General packings and the packing density `Δ_d`

The definitions have the same text, in the same order, as in `SpherePack/General.lean`.
-/

open MeasureTheory Module Real Metric Filter
noncomputable section
namespace SpherePack

/-- a packing of balls of radius `1/2` in `ℝ^d` -/
structure BallPacking (d : ℕ) where
  centers : Set (EuclideanSpace ℝ (Fin d))
  sep : ∀ x ∈ centers, ∀ y ∈ centers, x ≠ y → 1 ≤ dist x y

/-- upper density of a packing -/
def BallPacking.density {d : ℕ} (P : BallPacking d) : ENNReal :=
  limsup (fun R : ℝ => volume ((⋃ x ∈ P.centers, ball x (1 / 2)) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R) /
    volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)) atTop

/-- `Δ_d`, the supremum of packing densities -/
def packingDensity (d : ℕ) : ENNReal := ⨆ P : BallPacking d, P.density

end SpherePack
