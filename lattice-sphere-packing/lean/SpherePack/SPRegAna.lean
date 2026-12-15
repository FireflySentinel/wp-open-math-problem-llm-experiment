import Mathlib

/-!
# From a Gram determinant bound to a lower bound for `D` (Lemma 5.1)
-/

noncomputable section
namespace SpherePack
namespace SPRegAna

/-- turning `1/G ≤ θ^b e^{-δ}` into a bound for `log G` -/
lemma log_bound (G θ δ : ℝ) (b : ℕ) (hG : 0 < G) (hθ : 0 < θ)
    (h : 1 / G ≤ θ ^ b * Real.exp (-δ)) : δ + b * Real.log (1 / θ) ≤ Real.log G := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    one_div, Real.log_inv] at h1
  rw [one_div, Real.log_inv]
  linarith

end SPRegAna
end SpherePack
