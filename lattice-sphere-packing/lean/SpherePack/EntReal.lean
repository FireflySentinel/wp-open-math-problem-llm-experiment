import Mathlib

/-!
# Real-number lemmas for the proof of Proposition 4.3
-/

open Finset Real

noncomputable section
namespace SpherePack
namespace EntAux

lemma min_le_aux (a θ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min θ (1 - θ) ≤ |θ - a| + 2 * a * (1 - a) := by
  have h1 := le_abs_self (θ - a)
  have h2 := neg_abs_le (θ - a)
  have m1 := min_le_left θ (1 - θ)
  have m2 := min_le_right θ (1 - θ)
  rcases le_total a (1 / 2) with h | h
  · nlinarith
  · nlinarith

lemma final_aux (θb a : ℝ) (h0 : 0 ≤ θb) (h1 : θb ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min θb (1 - θb) ≤ 2 * (a * (1 - a)) + 2 * |θb - a| := by
  have m1 := min_le_left θb (1 - θb)
  have m2 := min_le_right θb (1 - θb)
  have hmin : min θb (1 - θb) ≤ 2 * (θb * (1 - θb)) := by
    rcases le_total θb (1 / 2) with h | h
    · nlinarith
    · nlinarith
  have hq : θb * (1 - θb) ≤ a * (1 - a) + |θb - a| := by
    rcases le_total a θb with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonpos (by linarith)]; nlinarith
  linarith

end EntAux
end SpherePack
