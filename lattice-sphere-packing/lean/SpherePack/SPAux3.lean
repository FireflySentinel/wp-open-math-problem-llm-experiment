import SpherePack.SPAux2

/-!
# Fourier description of `SPReg.VS` for unions of lines
-/

open Finset Complex Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime]

/-- the additive character `a ↦ exp(2πi a/p)` -/
def chi (a : ZMod p) : ℂ := Complex.exp (2 * π * I / p) ^ a.val

lemma zeta_prim : IsPrimitiveRoot (Complex.exp (2 * π * I / p)) p :=
  Complex.isPrimitiveRoot_exp p hp.out.ne_zero

lemma zeta_pow_mod (n : ℕ) :
    Complex.exp (2 * π * I / p) ^ (n % p) = Complex.exp (2 * π * I / p) ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, (zeta_prim (p := p)).pow_eq_one,
    one_pow, mul_one]

lemma chi_add (a b : ZMod p) : chi (a + b) = chi a * chi b := by
  simp only [chi, ← pow_add]
  rw [ZMod.val_add, zeta_pow_mod]

lemma chi_zero : chi (0 : ZMod p) = 1 := by simp [chi]

lemma sum_chi : ∑ a : ZMod p, chi a = 0 := by
  have : ∑ a : ZMod p, chi a = ∑ n ∈ range p, Complex.exp (2 * π * I / p) ^ n := by
    simp only [chi]
    refine Finset.sum_nbij (fun x => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
      (fun x _ y _ h => ZMod.val_injective p h) ?_ (fun x _ => rfl)
    intro n hn
    exact ⟨(n : ZMod p), by simp, ZMod.val_cast_of_lt (by simpa using hn)⟩
  rw [this]
  exact (zeta_prim (p := p)).geom_sum_eq_zero hp.out.one_lt

lemma sum_chi_mul (d : ZMod p) : ∑ μ : ZMod p, chi (μ * d) = if d = 0 then (p : ℂ) else 0 := by
  split_ifs with hd
  · simp [hd, chi_zero (p := p), ZMod.card]
  · rw [← sum_chi (p := p)]
    exact Fintype.sum_bijective (fun μ => μ * d) (mulRight_bijective₀ d hd) _ _ (fun _ => rfl)

lemma chi_eq (a : ZMod p) :
    chi a = (Real.cos (2 * π * (a.val : ℝ) / p) : ℂ) + (Real.sin (2 * π * (a.val : ℝ) / p) : ℂ) * I := by
  simp only [chi, ← Complex.exp_nat_mul]
  rw [show (a.val : ℂ) * (2 * π * I / p) = ((2 * π * (a.val : ℝ) / p : ℝ) : ℂ) * I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  push_cast; ring

/-- Fourier uniqueness on `ZMod p` -/
lemma eq_zero_of_fourier (h : ZMod p → ℝ)
    (hc : ∀ μ : ZMod p, ∑ t, h t * Real.cos (2 * π * ((μ * t).val : ℝ) / p) = 0)
    (hs : ∀ μ : ZMod p, ∑ t, h t * Real.sin (2 * π * ((μ * t).val : ℝ) / p) = 0) : h = 0 := by
  have hz : ∀ μ : ZMod p, ∑ t, (h t : ℂ) * chi (μ * t) = 0 := by
    intro μ
    simp only [chi_eq, mul_add]
    rw [Finset.sum_add_distrib]
    have e1 : ∑ t, (h t : ℂ) * (Real.cos (2 * π * ((μ * t).val : ℝ) / p) : ℂ) = 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (hc μ)
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using this
    have e2 : ∑ t, (h t : ℂ) * ((Real.sin (2 * π * ((μ * t).val : ℝ) / p) : ℂ) * I) = 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ) * I) (hs μ)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero, Finset.sum_mul,
        zero_mul] at this
      simpa only [mul_assoc] using this
    rw [e1, e2, add_zero]
  funext t₀
  have key : ∑ μ : ZMod p, chi (-(μ * t₀)) * ∑ t, (h t : ℂ) * chi (μ * t) = (p : ℂ) * h t₀ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ t, ∑ μ : ZMod p, chi (-(μ * t₀)) * ((h t : ℂ) * chi (μ * t)) =
        (h t : ℂ) * ∑ μ : ZMod p, chi (μ * (t - t₀)) := by
      intro t
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun μ _ => ?_)
      rw [show μ * (t - t₀) = -(μ * t₀) + μ * t by ring, chi_add]; ring
    rw [sum_congr rfl (fun t _ => this t)]
    simp only [sum_chi_mul, sub_eq_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']; simp [mul_comm]
  simp only [hz, mul_zero, sum_const_zero] at key
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have := mul_eq_zero.mp key.symm
  rcases this with h1 | h1
  · exact absurd h1 hp0
  · simpa using h1

lemma re_cs (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp
lemma im_cs (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp

lemma sum_cos_mul {μ : ZMod p} (hμ : μ ≠ 0) :
    ∑ t : ZMod p, Real.cos (2 * π * ((μ * t).val : ℝ) / p) = 0 ∧
    ∑ t : ZMod p, Real.sin (2 * π * ((μ * t).val : ℝ) / p) = 0 := by
  have h := sum_chi_mul (p := p) μ
  simp only [hμ, if_false] at h
  simp_rw [mul_comm _ μ] at h
  simp only [chi_eq] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.re_sum, Complex.im_sum, re_cs, im_cs, Complex.zero_re, Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-! ### Unions of lines -/

variable {v : ℕ}

/-- the set of characters: nonzero multiples of the lines in `𝓛`, and `0` iff `e` -/
def lineSet (𝓛 : Finset (Line p v)) (e : Bool) : Finset (Fin v → ZMod p) :=
  univ.filter (fun w => (w = 0 ∧ e = true) ∨ ∃ ℓ ∈ 𝓛, ∃ μ : ZMod p, μ ≠ 0 ∧ w = μ • ℓ.1)

lemma mem_lineSet {𝓛 : Finset (Line p v)} {e : Bool} {w : Fin v → ZMod p} :
    w ∈ lineSet 𝓛 e ↔ (w = 0 ∧ e = true) ∨ ∃ ℓ ∈ 𝓛, ∃ μ : ZMod p, μ ≠ 0 ∧ w = μ • ℓ.1 := by
  simp [lineSet]

lemma zero_mem_lineSet {𝓛 : Finset (Line p v)} {e : Bool} : (0 : Fin v → ZMod p) ∈ lineSet 𝓛 e ↔ e = true := by
  rw [mem_lineSet]
  constructor
  · rintro (⟨_, h⟩ | ⟨ℓ, _, μ, hμ, h⟩)
    · exact h
    · exact absurd h.symm (smul_ne_zero hμ (canonical_ne_zero ℓ.2))
  · intro h; exact Or.inl ⟨rfl, h⟩

lemma smul_mem_lineSet_iff {𝓛 : Finset (Line p v)} {e : Bool} (ℓ₀ : Line p v) {μ : ZMod p}
    (hμ : μ ≠ 0) : μ • ℓ₀.1 ∈ lineSet 𝓛 e ↔ ℓ₀ ∈ 𝓛 := by
  rw [mem_lineSet]
  constructor
  · rintro (⟨h, _⟩ | ⟨ℓ, hℓ, μ', hμ', h⟩)
    · exact absurd h (smul_ne_zero hμ (canonical_ne_zero ℓ₀.2))
    · have h1 : ℓ₀.1 = (μ⁻¹ * μ') • ℓ.1 := by
        rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      have := eq_of_canonical_smul ℓ.2 ℓ₀.2 h1
      rwa [Subtype.ext this]
  · intro h; exact Or.inr ⟨ℓ₀, h, μ, hμ, rfl⟩

lemma lineSet_isLineUnion (𝓛 : Finset (Line p v)) (e : Bool) : IsLineUnion p v (lineSet 𝓛 e) := by
  intro w hw c hc
  rw [mem_lineSet] at hw ⊢
  rcases hw with ⟨h0, he⟩ | ⟨ℓ, hℓ, μ, hμ, rfl⟩
  · exact Or.inl ⟨by simp [h0], he⟩
  · exact Or.inr ⟨ℓ, hℓ, c * μ, mul_ne_zero hc hμ, by rw [mul_smul]⟩

lemma lineSet_compl (𝓛 : Finset (Line p v)) (e : Bool) :
    (lineSet 𝓛 e)ᶜ = lineSet 𝓛ᶜ (!e) := by
  ext w
  rw [Finset.mem_compl]
  by_cases hw : w = 0
  · subst hw; rw [zero_mem_lineSet, zero_mem_lineSet]; cases e <;> simp
  · obtain ⟨ℓ, hℓ, μ, hμ, rfl⟩ := exists_canonical hw
    rw [smul_mem_lineSet_iff ⟨ℓ, hℓ⟩ hμ, smul_mem_lineSet_iff ⟨ℓ, hℓ⟩ hμ, Finset.mem_compl]

lemma lineSet_univ : lineSet (univ : Finset (Line p v)) true = univ := by
  ext w; simp only [mem_univ, iff_true]
  by_cases hw : w = 0
  · subst hw; exact zero_mem_lineSet.mpr rfl
  · obtain ⟨ℓ, hℓ, μ, hμ, rfl⟩ := exists_canonical hw
    exact (smul_mem_lineSet_iff ⟨ℓ, hℓ⟩ hμ).mpr (mem_univ _)

lemma card_lineSet (𝓛 : Finset (Line p v)) (e : Bool) :
    (lineSet 𝓛 e).card = (if e then 1 else 0) + 𝓛.card * (p - 1) := by
  have hsplit : lineSet 𝓛 e = (if e then {0} else ∅) ∪
      univ.filter (fun w : Fin v → ZMod p => w ≠ 0 ∧ ∃ ℓ ∈ 𝓛, ∃ μ : ZMod p, μ ≠ 0 ∧ w = μ • ℓ.1) := by
    ext w
    rw [mem_lineSet, Finset.mem_union]
    by_cases hw : w = 0
    · subst hw
      have : ¬ ∃ ℓ ∈ 𝓛, ∃ μ : ZMod p, μ ≠ 0 ∧ (0 : Fin v → ZMod p) = μ • ℓ.1 := by
        rintro ⟨ℓ, _, μ, hμ, h⟩; exact smul_ne_zero hμ (canonical_ne_zero ℓ.2) h.symm
      cases e <;> simp [this]
    · cases e <;> simp [hw]
  rw [hsplit, card_union_of_disjoint]
  · congr 1
    · cases e <;> simp
    · have := card_nonzero_eq (v := v) (p := p) (fun w => ∃ ℓ ∈ 𝓛, ∃ μ : ZMod p, μ ≠ 0 ∧ w = μ • ℓ.1)
        (fun w μ hμ => by
          constructor
          · rintro ⟨ℓ, hℓ, μ', hμ', h⟩
            refine ⟨ℓ, hℓ, μ⁻¹ * μ', mul_ne_zero (inv_ne_zero hμ) hμ', ?_⟩
            rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
          · rintro ⟨ℓ, hℓ, μ', hμ', h⟩
            exact ⟨ℓ, hℓ, μ * μ', mul_ne_zero hμ hμ', by rw [h, mul_smul]⟩)
      rw [this]
      congr 1
      congr 1
      ext ℓ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨ℓ', hℓ', μ', hμ', h⟩
        have := eq_of_canonical_smul ℓ'.2 ℓ.2 h
        rwa [Subtype.ext this]
      · intro h; exact ⟨ℓ, h, 1, one_ne_zero, by simp⟩
  · rw [Finset.disjoint_left]
    intro w hw hw'
    cases e
    · simp at hw
    · simp only [if_true, mem_singleton] at hw
      exact (mem_filter.mp hw').2.1 hw

end SPAux
end SpherePack
