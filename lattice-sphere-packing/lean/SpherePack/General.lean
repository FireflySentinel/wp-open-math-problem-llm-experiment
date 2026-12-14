import SpherePack.Main
import SpherePack.GenCount

/-!
# General packings: `Δ_d ≥ Δ_d^L` (first inequality of (1) in the proof)

A packing of balls of radius `1/2` is a set of centres at mutual distance `≥ 1`; its density is the upper
density `limsup_{R→∞} vol((⋃_x B(x,1/2)) ∩ B(0,R)) / vol(B(0,R))`. For a lattice packing this equals
`vol(B(1/2))/covol` (lattice point counting: `ZLattice.covolume.tendsto_card_le_div` and friends).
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

/-- `Δ_d ≥ Δ_d^L` -/
theorem latticeDensity_le_packingDensity (d : ℕ) (hd : 0 < d) :
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d := by
  by_cases htop : packingDensity d = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine Real.iSup_le (fun P => ?_) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  have := P.discrete
  have := P.isLattice
  let Q : BallPacking d :=
    { centers := (P.L : Set (EuclideanSpace ℝ (Fin d)))
      sep := fun x hx y hy hxy => by
        rw [dist_eq_norm]
        exact P.sep (x - y) (sub_mem hx hy) (sub_ne_zero.mpr hxy) }
  calc ENNReal.ofReal P.density ≤ Q.density := GenAux.le_limsup_lattice hd P.L P.sep
    _ ≤ packingDensity d := le_iSup (fun Q : BallPacking d => Q.density) Q

/-- (1) of the proof, both inequalities. -/
theorem main_general : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3))) ≤
      ENNReal.ofReal (latticeDensity d) ∧
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d := by
  obtain ⟨C, hC, d₀, h⟩ := main
  refine ⟨C, hC, max d₀ 1, fun d hd => ⟨ENNReal.ofReal_le_ofReal (h d (le_of_max_le_left hd)),
    latticeDensity_le_packingDensity d (by omega)⟩⟩

end SpherePack
