import SpherePack.SPAux3

/-!
# `SPReg.VS` of a union of lines, in terms of the decomposition
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime] {v : ℕ}

lemma sum_mul_dot (ℓ : Line p v) (G : (Fin v → ZMod p) → ℝ) (φ : ZMod p → ℝ) :
    ∑ x, G x * φ (dot p v ℓ.1 x) = ∑ t, fibS ℓ G t * φ t := by
  simp only [fibS, Finset.sum_mul]
  rw [← Finset.sum_fiberwise univ (fun x => dot p v ℓ.1 x)]
  exact sum_congr rfl (fun t _ => sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]))

lemma sum_fibS (ℓ : Line p v) (G : (Fin v → ZMod p) → ℝ) : ∑ t, fibS ℓ G t = ∑ x, G x := by
  simp only [fibS]; exact Finset.sum_fiberwise univ _ G

lemma sum_coefL (ℓ : Line p v) (G : (Fin v → ZMod p) → ℝ) : ∑ t, coefL ℓ G t = 0 := by
  have hv := one_le_v_of_line ℓ
  simp only [coefL, Finset.sum_sub_distrib, ← Finset.sum_div, sum_fibS, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, meanF]
  have hpv : (p : ℝ) ^ v = p * (p : ℝ) ^ (v - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hpv]
  field_simp [p_ne' (p := p), pow_ne_zero (v - 1) (p_ne' (p := p))]
  ring

lemma dot_zero_left (x : Fin v → ZMod p) : dot p v 0 x = 0 := by simp [dot]

/-- membership in `V_S` for a union of lines -/
theorem mem_VS_iff (𝓛 : Finset (Line p v)) (e : Bool) (F : RE p v) :
    F ∈ VS p v (lineSet 𝓛 e) ↔
      (e = false → meanF (fun x => F x) = 0) ∧ ∀ ℓ ∉ 𝓛, ∀ t, coefL ℓ (fun x => F x) t = 0 := by
  constructor
  · intro hF
    refine ⟨fun he => ?_, fun ℓ hℓ => ?_⟩
    · have h0 : (0 : Fin v → ZMod p) ∉ lineSet 𝓛 e := by rw [zero_mem_lineSet]; simp [he]
      have := (hF 0 h0).1
      simp only [dot_zero_left, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
        mul_one] at this
      simp [meanF, this]
    · have hv := one_le_v_of_line ℓ
      have key : ∀ μ : ZMod p, μ ≠ 0 →
          ∑ x, F x * Real.cos (2 * π * ((μ * dot p v ℓ.1 x).val : ℝ) / p) = 0 ∧
          ∑ x, F x * Real.sin (2 * π * ((μ * dot p v ℓ.1 x).val : ℝ) / p) = 0 := by
        intro μ hμ
        have hn : μ • ℓ.1 ∉ lineSet 𝓛 e := by rw [smul_mem_lineSet_iff ℓ hμ]; exact hℓ
        have := hF _ hn
        simp only [dot_smul_left] at this
        exact this
      have := eq_zero_of_fourier (coefL ℓ (fun x => F x)) (fun μ => ?_) (fun μ => ?_)
      · exact fun t => congrFun this t
      · by_cases hμ : μ = 0
        · subst hμ; simp [sum_coefL]
        · have h1 := (key μ hμ).1
          rw [sum_mul_dot ℓ (fun x => F x) (fun s => Real.cos (2 * π * ((μ * s).val : ℝ) / p))] at h1
          simp only [coefL, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
            h1, zero_div, ← Finset.mul_sum, (sum_cos_mul hμ).1, mul_zero, sub_zero]
      · by_cases hμ : μ = 0
        · subst hμ; simp
        · have h1 := (key μ hμ).2
          rw [sum_mul_dot ℓ (fun x => F x) (fun s => Real.sin (2 * π * ((μ * s).val : ℝ) / p))] at h1
          simp only [coefL, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
            h1, zero_div, ← Finset.mul_sum, (sum_cos_mul hμ).2, mul_zero, sub_zero]
  · rintro ⟨hmean, hcoef⟩ l hl
    by_cases hl0 : l = 0
    · subst hl0
      have he : e = false := by
        rw [zero_mem_lineSet] at hl; simpa using hl
      have hsum : ∑ x, F x = 0 := by
        have := hmean he
        simp only [meanF] at this
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h (pow_ne_zero _ p_ne')
      simp [dot_zero_left, hsum]
    · obtain ⟨ℓ₀, hℓ₀, μ, hμ, rfl⟩ := exists_canonical hl0
      have hn : (⟨ℓ₀, hℓ₀⟩ : Line p v) ∉ 𝓛 := by
        intro h; exact hl ((smul_mem_lineSet_iff ⟨ℓ₀, hℓ₀⟩ hμ).mpr h)
      have hv := one_le_v_of_line (⟨ℓ₀, hℓ₀⟩ : Line p v)
      have hfib : ∀ t, fibS ⟨ℓ₀, hℓ₀⟩ (fun x => F x) t = (p : ℝ) ^ (v - 1) * meanF (fun x => F x) := by
        intro t
        have := hcoef _ hn t
        simp only [coefL, sub_eq_zero] at this
        rw [div_eq_iff (pow_ne_zero _ p_ne')] at this
        rw [this]; ring
      simp only [dot_smul_left]
      constructor
      · rw [sum_mul_dot ⟨ℓ₀, hℓ₀⟩ (fun x => F x) (fun s => Real.cos (2 * π * ((μ * s).val : ℝ) / p))]
        simp only [hfib, ← Finset.mul_sum, (sum_cos_mul hμ).1, mul_zero]
      · rw [sum_mul_dot ⟨ℓ₀, hℓ₀⟩ (fun x => F x) (fun s => Real.sin (2 * π * ((μ * s).val : ℝ) / p))]
        simp only [hfib, ← Finset.mul_sum, (sum_cos_mul hμ).2, mul_zero]

end SPAux
end SpherePack
