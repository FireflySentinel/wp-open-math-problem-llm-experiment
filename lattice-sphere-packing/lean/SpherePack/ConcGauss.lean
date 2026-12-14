import Mathlib

/-!
# Gaussian integrals on `Fin m → ℝ` used in `Concentration.lean`
-/

open MeasureTheory Real
noncomputable section
namespace SpherePack.Conc

lemma integrable_exp_neg_half_sq_add (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2 + a * x)) := by
  have h := ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).comp_sub_right a).const_mul
    (Real.exp (a ^ 2 / 2))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

lemma integral_exp_neg_half_sq_add (a : ℝ) :
    ∫ x : ℝ, Real.exp (-x ^ 2 / 2 + a * x) = √(2 * π) * Real.exp (a ^ 2 / 2) := by
  have : (fun x : ℝ => Real.exp (-x ^ 2 / 2 + a * x)) =
      fun x => Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * (x - a) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [this, integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (-(1 / 2) * x ^ 2)) a,
    integral_gaussian]
  rw [mul_comm]
  congr 2
  field_simp

lemma integrable_exp_neg_mul_sq' {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb

variable {m : ℕ}

/-- `∫ exp(∑ (-ξ_k²/2 + a_k ξ_k)) dξ = ∏ √(2π) e^{a_k²/2}`. -/
lemma integral_gauss_lin (a : Fin m → ℝ) :
    Integrable (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-(ξ k) ^ 2 / 2 + a k * ξ k))) ∧
    ∫ ξ : Fin m → ℝ, Real.exp (∑ k, (-(ξ k) ^ 2 / 2 + a k * ξ k)) =
      ∏ k, (√(2 * π) * Real.exp (a k ^ 2 / 2)) := by
  have hfun : (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-(ξ k) ^ 2 / 2 + a k * ξ k))) =
      fun ξ => ∏ k, (fun k (x : ℝ) => Real.exp (-x ^ 2 / 2 + a k * x)) k (ξ k) := by
    ext ξ
    rw [Real.exp_sum]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact Integrable.fintype_prod (f := fun k (x : ℝ) => Real.exp (-x ^ 2 / 2 + a k * x))
      (μ := fun _ => volume) (fun k => integrable_exp_neg_half_sq_add (a k))
  · have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin m) (E := fun _ => ℝ)
      (fun k (x : ℝ) => Real.exp (-x ^ 2 / 2 + a k * x))
    refine this.trans ?_
    exact Finset.prod_congr rfl fun k _ => integral_exp_neg_half_sq_add (a k)

/-- `∫ exp(-b ∑ ξ_k²) dξ = (√(π/b))^m`. -/
lemma integral_gauss_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-b * (ξ k) ^ 2))) ∧
    ∫ ξ : Fin m → ℝ, Real.exp (∑ k, (-b * (ξ k) ^ 2)) = √(π / b) ^ m := by
  have hfun : (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-b * (ξ k) ^ 2))) =
      fun ξ => ∏ k, (fun (_ : Fin m) (x : ℝ) => Real.exp (-b * x ^ 2)) k (ξ k) := by
    ext ξ
    rw [Real.exp_sum]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact Integrable.fintype_prod (f := fun (_ : Fin m) (x : ℝ) => Real.exp (-b * x ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hb)
  · have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin m) (E := fun _ => ℝ)
      (fun (_ : Fin m) (x : ℝ) => Real.exp (-b * x ^ 2))
    refine this.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian]

/-- Lintegral form of `integral_gauss_lin`. -/
lemma lintegral_gauss_lin (a : Fin m → ℝ) :
    ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (Real.exp (∑ k, (-(ξ k) ^ 2 / 2 + a k * ξ k))) =
      ENNReal.ofReal (√(2 * π) ^ m * Real.exp (∑ k, a k ^ 2 / 2)) := by
  obtain ⟨hi, he⟩ := integral_gauss_lin a
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]

/-- Lintegral form of `integral_gauss_sq`. -/
lemma lintegral_gauss_sq {b : ℝ} (hb : 0 < b) :
    ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (Real.exp (∑ k, (-b * (ξ k) ^ 2))) =
      ENNReal.ofReal (√(π / b) ^ m) := by
  obtain ⟨hi, he⟩ := integral_gauss_sq (m := m) hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    he]

/-- Diagonal Gaussian integral on `Fin n → ℝ`. -/
lemma integral_gauss_diag {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    Integrable (fun x : Fin n → ℝ => Real.exp (∑ i, (-b i * (x i) ^ 2))) ∧
    ∫ x : Fin n → ℝ, Real.exp (∑ i, (-b i * (x i) ^ 2)) = ∏ i, √(π / b i) := by
  have hfun : (fun x : Fin n → ℝ => Real.exp (∑ i, (-b i * (x i) ^ 2))) =
      fun x => ∏ i, (fun i (y : ℝ) => Real.exp (-b i * y ^ 2)) i (x i) := by
    ext x
    rw [Real.exp_sum]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact Integrable.fintype_prod (f := fun i (y : ℝ) => Real.exp (-b i * y ^ 2))
      (μ := fun _ => volume) (fun i => integrable_exp_neg_mul_sq (hb i))
  · have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin n) (E := fun _ => ℝ)
      (fun i (y : ℝ) => Real.exp (-b i * y ^ 2))
    refine this.trans ?_
    exact Finset.prod_congr rfl fun i _ => integral_gaussian (b i)

lemma lintegral_gauss_diag {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (∑ i, (-b i * (x i) ^ 2))) =
      ENNReal.ofReal (∏ i, √(π / b i)) := by
  obtain ⟨hi, he⟩ := integral_gauss_diag b hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    he]

/-- `∫ exp(-b x² + a x) dx = √(π/b) e^{a²/(4b)}`. -/
lemma integral_exp_neg_mul_sq_add {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b * x ^ 2 + a * x)) ∧
    ∫ x : ℝ, Real.exp (-b * x ^ 2 + a * x) = √(π / b) * Real.exp (a ^ 2 / (4 * b)) := by
  have hfun : (fun x : ℝ => Real.exp (-b * x ^ 2 + a * x)) =
      fun x => Real.exp (a ^ 2 / (4 * b)) * Real.exp (-b * (x - a / (2 * b)) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hfun]
  refine ⟨((integrable_exp_neg_mul_sq hb).comp_sub_right (a / (2 * b))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => Real.exp (-b * x ^ 2)) (a / (2 * b)),
    integral_gaussian, mul_comm]

/-- `∫ exp(∑ (-b ξ_k² + a_k ξ_k)) dξ = ∏ √(π/b) e^{a_k²/(4b)}`, lintegral form. -/
lemma lintegral_gauss_quad {m : ℕ} {b : ℝ} (hb : 0 < b) (a : Fin m → ℝ) :
    ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (Real.exp (∑ k, (-b * (ξ k) ^ 2 + a k * ξ k))) =
      ENNReal.ofReal (∏ k, (√(π / b) * Real.exp (a k ^ 2 / (4 * b)))) := by
  have hfun : (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-b * (ξ k) ^ 2 + a k * ξ k))) =
      fun ξ => ∏ k, (fun k (x : ℝ) => Real.exp (-b * x ^ 2 + a k * x)) k (ξ k) := by
    ext ξ
    rw [Real.exp_sum]
  have hi : Integrable (fun ξ : Fin m → ℝ => Real.exp (∑ k, (-b * (ξ k) ^ 2 + a k * ξ k))) := by
    rw [hfun]
    exact Integrable.fintype_prod (f := fun k (x : ℝ) => Real.exp (-b * x ^ 2 + a k * x))
      (μ := fun _ => volume) (fun k => (integral_exp_neg_mul_sq_add hb (a k)).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), hfun]
  congr 1
  have := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin m) (E := fun _ => ℝ)
    (fun k (x : ℝ) => Real.exp (-b * x ^ 2 + a k * x))
  refine this.trans ?_
  exact Finset.prod_congr rfl fun k _ => (integral_exp_neg_mul_sq_add hb (a k)).2

end SpherePack.Conc
