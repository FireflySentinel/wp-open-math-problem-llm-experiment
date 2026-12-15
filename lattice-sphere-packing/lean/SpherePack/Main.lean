import SpherePack.MainX
import SpherePack.General

/-!
# Main theorem (Theorem 1.1): `Δ_d ≥ Δ_d^L ≥ 2^{-d} d³ exp(-C (log d)^{2/3} (log log d)^{1/3})`

Consequences of `SpherePack.X.main_explicit_clean` with `C = C_* = 3 (169π/336)^{1/3}`.
-/

open MeasureTheory Module Real Metric
noncomputable section
namespace SpherePack

/-- `Δ_d^L ≥ 2^{-d} d³ exp(-C (log d)^{2/3} (log log d)^{1/3})` for all large `d` (Theorem 1.1, with `C = C_*`). -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) ≤
      latticeDensity d := by
  obtain ⟨d₀, h⟩ := X.main_explicit_clean
  exact ⟨X.Cstar, X.MainXAux.Cstar_pos, d₀, h⟩

/-- Theorem 1.1, both inequalities. -/
theorem main_general : ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 *
      Real.exp (-C * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3))) ≤
      ENNReal.ofReal (latticeDensity d) ∧
    ENNReal.ofReal (latticeDensity d) ≤ packingDensity d := by
  obtain ⟨C, hC, d₀, h⟩ := main
  refine ⟨C, hC, max d₀ 1, fun d hd => ⟨ENNReal.ofReal_le_ofReal (h d (le_of_max_le_left hd)),
    latticeDensity_le_packingDensity d (by omega)⟩⟩

end SpherePack
