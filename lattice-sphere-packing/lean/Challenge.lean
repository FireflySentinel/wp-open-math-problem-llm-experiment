import Challenge.Packing
import Challenge.General
import Challenge.ParamsX

/-!
# Lower bounds for the lattice sphere packing density

A lattice packing in `ℝ^d` is a full-rank lattice `L` all of whose non-zero vectors have norm at least
`1`; its density is `vol(B(1/2)) / covol(L)`, and `Δ_d^L` (`SpherePack.latticeDensity d`) is the
supremum of these densities. A packing is a set of centres at mutual distance at least `1`; its density
is the upper density `limsup_{R → ∞} vol((⋃_x B(x, 1/2)) ∩ B(0, R)) / vol(B(0, R))`, and `Δ_d`
(`SpherePack.packingDensity d`) is the supremum of these densities.

This file states the main results. The `Challenge` library imports only Mathlib. The definitions are in
`Challenge/Packing.lean`, `Challenge/General.lean` and `Challenge/ParamsX.lean`, with the same text, in
the same order, as in `SpherePack/Packing.lean`, `SpherePack/General.lean` and `SpherePack/ParamsX.lean`.

* `SpherePack.main`: there are `C > 0` and `d₀` such that
  `Δ_d^L ≥ 2^{-d} d³ exp(-C (log d)^{2/3} (log log d)^{1/3})` for all `d ≥ d₀`.
* `SpherePack.main_general`: for all `d ≥ d₀`, the same lower bound holds for `Δ_d^L`, and
  `Δ_d^L ≤ Δ_d`.
* `SpherePack.latticeDensity_le_packingDensity`: `Δ_d^L ≤ Δ_d` for every `d > 0`.
* `SpherePack.X.main_explicit`: with `C_* = 3 (169π/336)^{1/3}` (`SpherePack.X.Cstar`), `T = log d`
  and `H = log T`, there are `C₂` and `d₀` such that
  `Δ_d^L ≥ 2^{-d} d³ exp(-C_* T^{2/3} H^{1/3} (1 - (76/273) log H / H + (32/91) log log H / H + C₂ / H))`
  for all `d ≥ d₀`.
* `SpherePack.X.main_explicit_clean`: there is `d₀` such that
  `Δ_d^L ≥ 2^{-d} d³ exp(-C_* (log d)^{2/3} (log log d)^{1/3})` for all `d ≥ d₀`.
-/

open MeasureTheory Module Real Metric
noncomputable section
namespace SpherePack

/-- `Δ_d ≥ Δ_d^L` -/
theorem latticeDensity_le_packingDensity (d : ℕ) (hd : 0 < d) :
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d := by
  sorry

namespace X

theorem main_explicit : ∃ C₂ : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log (Real.log (Real.log d)) / Real.log (Real.log d) +
          32 / 91 * Real.log (Real.log (Real.log (Real.log d))) / Real.log (Real.log d) +
          C₂ / Real.log (Real.log d))) ≤ latticeDensity d := by
  sorry

/-- the clean form: `2^d Δ_d^L ≥ d³ exp(-C_* T^{2/3} H^{1/3})` for all large `d` -/
theorem main_explicit_clean : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) ≤
      latticeDensity d := by
  sorry

end X

/-- `Δ_d^L ≥ 2^{-d} d³ exp(-C (log d)^{2/3} (log log d)^{1/3})` for all large `d` (Theorem 1.1, with `C = C_*`). -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) ≤
      latticeDensity d := by
  sorry

/-- Theorem 1.1, both inequalities. -/
theorem main_general : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3))) ≤
      ENNReal.ofReal (latticeDensity d) ∧
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d := by
  sorry

end SpherePack
