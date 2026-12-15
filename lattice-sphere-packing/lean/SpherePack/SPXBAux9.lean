import SpherePack.SPXBAux8

/-!
# Multiplication by `𝔽_P^×` on lines (proof of Proposition 6.1)

`T_c y = e⁻¹(c⁻¹ e(y))`; a line `ℓ` goes to the line `π_c ℓ` of the functional `y ↦ ℓ·(T_c y)`, which equals
`λ_c(ℓ) · (π_c ℓ)·y`. The `π_c` act transitively on lines; `PJ` and `KJ` of `π_c(𝓛)` pulled back along
`(ℓ, t) ↦ (π_c ℓ, λ_c(ℓ)⁻¹ t)` lie in `PJ 𝓛`, `KJ 𝓛`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

/-- the linear form of a vector -/
def dotL (l : Fin k → ZMod p) : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun := SPReg.dot p k l
  map_add' x y := by simp [SPReg.dot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [SPReg.dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

lemma dot_eq_of_lin (F : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p) (y : Fin k → ZMod p) :
    F y = SPReg.dot p k (fun i => F (Pi.single i 1)) y := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  simp only [SPReg.dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (y i) = (y i) • (Pi.single i (1 : ZMod p) : Fin k → ZMod p) := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, map_smul, smul_eq_mul, mul_comm]

/-- for non-zero functionals `φ, φ'` on `𝔽_P` there is `a ≠ 0` with `φ(a z) = φ'(z)` -/
lemma exists_mul (φ φ' : Fld p k →ₗ[ZMod p] ZMod p) (hφ : φ ≠ 0) (hφ' : φ' ≠ 0) :
    ∃ a : Fld p k, a ≠ 0 ∧ ∀ z, φ (a * z) = φ' z := by
  let Φ : Fld p k →ₗ[ZMod p] Module.Dual (ZMod p) (Fld p k) :=
    { toFun := fun a => φ ∘ₗ LinearMap.mulLeft (ZMod p) a
      map_add' := fun a b => by ext z; simp [add_mul]
      map_smul' := fun c a => by ext z; simp [smul_mul_assoc] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra h0
    apply hφ
    ext w
    have := congrArg (fun F : Module.Dual (ZMod p) (Fld p k) => F (a⁻¹ * w)) ha
    simp only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul] at this
    simpa using this
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj φ'
  refine ⟨a, fun h0 => hφ' ?_, fun z => ?_⟩
  · rw [← ha, h0]; ext z; simp [Φ]
  · rw [← ha]; rfl

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- `T_c` -/
def Tl (c : (Fld p k)ˣ) : (Fin k → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
  B.e.symm.toLinearMap ∘ₗ LinearMap.mulLeft (ZMod p) ((c⁻¹ : (Fld p k)ˣ) : Fld p k) ∘ₗ B.e.toLinearMap

lemma Tl_apply (c : (Fld p k)ˣ) (y : Fin k → ZMod p) :
    B.Tl c y = B.e.symm (((c⁻¹ : (Fld p k)ˣ) : Fld p k) * B.e y) := rfl

lemma Tl_inv (c : (Fld p k)ˣ) (y : Fin k → ZMod p) :
    B.Tl c (B.e.symm ((c : Fld p k) * B.e y)) = y := by
  rw [Tl_apply, LinearEquiv.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul,
    LinearEquiv.symm_apply_apply]

lemma Tl_symm (c : (Fld p k)ˣ) (z : Fld p k) : B.Tl c (B.e.symm ((c : Fld p k) * z)) = B.e.symm z := by
  rw [Tl_apply, LinearEquiv.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul]

/-- the transposed vector -/
def trv (c : (Fld p k)ˣ) (ℓ : Line p k) : Fin k → ZMod p :=
  fun i => SPReg.dot p k ℓ.1 (B.Tl c (Pi.single i 1))

lemma dot_trv (c : (Fld p k)ˣ) (ℓ : Line p k) (y : Fin k → ZMod p) :
    SPReg.dot p k (B.trv c ℓ) y = SPReg.dot p k ℓ.1 (B.Tl c y) :=
  (dot_eq_of_lin (dotL ℓ.1 ∘ₗ B.Tl c) y).symm

lemma trv_ne (c : (Fld p k)ˣ) (ℓ : Line p k) : B.trv c ℓ ≠ 0 := by
  intro h0
  apply SPAux.canonical_ne_zero ℓ.2
  funext i
  have := B.dot_trv c ℓ (B.e.symm ((c : Fld p k) * B.e (Pi.single i 1)))
  rw [h0, B.Tl_inv, SPAux.dot_single] at this
  simp [SPReg.dot] at this
  simpa using this.symm

lemma ex_can (c : (Fld p k)ˣ) (ℓ : Line p k) :
    ∃ ℓ' : Fin k → ZMod p, IsCanonical ℓ' ∧ ∃ μ : ZMod p, μ ≠ 0 ∧ B.trv c ℓ = μ • ℓ' :=
  SPAux.exists_canonical (B.trv_ne c ℓ)

/-- the image line -/
def πc (c : (Fld p k)ˣ) (ℓ : Line p k) : Line p k :=
  ⟨(B.ex_can c ℓ).choose, (B.ex_can c ℓ).choose_spec.1⟩

/-- the scalar -/
def lamc (c : (Fld p k)ˣ) (ℓ : Line p k) : ZMod p := (B.ex_can c ℓ).choose_spec.2.choose

lemma lamc_ne (c : (Fld p k)ˣ) (ℓ : Line p k) : B.lamc c ℓ ≠ 0 :=
  (B.ex_can c ℓ).choose_spec.2.choose_spec.1

lemma trv_eq (c : (Fld p k)ˣ) (ℓ : Line p k) : B.trv c ℓ = B.lamc c ℓ • (B.πc c ℓ).1 :=
  (B.ex_can c ℓ).choose_spec.2.choose_spec.2

lemma dot_Tl (c : (Fld p k)ˣ) (ℓ : Line p k) (y : Fin k → ZMod p) :
    SPReg.dot p k ℓ.1 (B.Tl c y) = B.lamc c ℓ * SPReg.dot p k (B.πc c ℓ).1 y := by
  rw [← B.dot_trv, B.trv_eq, SPAux.dot_smul_left]

lemma πc_inj (c : (Fld p k)ˣ) : Function.Injective (B.πc c) := by
  intro ℓ₁ ℓ₂ h
  have key : ∀ y, SPReg.dot p k ℓ₁.1 y = SPReg.dot p k ((B.lamc c ℓ₁ * (B.lamc c ℓ₂)⁻¹) • ℓ₂.1) y := by
    intro y
    have h1 := B.dot_Tl c ℓ₁ (B.e.symm ((c : Fld p k) * B.e y))
    have h2 := B.dot_Tl c ℓ₂ (B.e.symm ((c : Fld p k) * B.e y))
    rw [B.Tl_inv] at h1 h2
    rw [SPAux.dot_smul_left, h1, h2, h]
    field_simp [B.lamc_ne c ℓ₂]
  have hv : ℓ₁.1 = (B.lamc c ℓ₁ * (B.lamc c ℓ₂)⁻¹) • ℓ₂.1 := by
    funext i
    have := key (Pi.single i 1)
    rwa [SPAux.dot_single, SPAux.dot_single, mul_one, mul_one] at this
  exact Subtype.ext (SPAux.eq_of_canonical_smul ℓ₂.2 ℓ₁.2 hv)

lemma πc_bij (c : (Fld p k)ˣ) : Function.Bijective (B.πc c) :=
  Finite.injective_iff_bijective.1 (B.πc_inj c)

/-- transitivity -/
lemma πc_trans (ℓ ℓ' : Line p k) : ∃ c : (Fld p k)ˣ, B.πc c ℓ = ℓ' := by
  have hne : ∀ l : Line p k, dotL l.1 ∘ₗ B.e.symm.toLinearMap ≠ 0 := by
    intro l h0
    obtain ⟨i, hi, -⟩ := l.2
    have := congrArg (fun F : Fld p k →ₗ[ZMod p] ZMod p => F (B.e (Pi.single i 1))) h0
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at this
    change SPReg.dot p k l.1 (Pi.single i 1) = 0 at this
    rw [SPAux.dot_single, mul_one, hi] at this
    exact one_ne_zero this
  obtain ⟨a, ha, hφ⟩ := exists_mul _ _ (hne ℓ) (hne ℓ')
  refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), ?_⟩
  have hc : (((Units.mk0 a⁻¹ (inv_ne_zero ha))⁻¹ : (Fld p k)ˣ) : Fld p k) = a := by
    simp
  have htr : B.trv (Units.mk0 a⁻¹ (inv_ne_zero ha)) ℓ = ℓ'.1 := by
    funext i
    simp only [trv, Tl_apply, hc]
    have := hφ (B.e (Pi.single i 1))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at this
    change SPReg.dot p k ℓ.1 (B.e.symm (a * B.e (Pi.single i 1))) =
      SPReg.dot p k ℓ'.1 (Pi.single i 1) at this
    rw [this, SPAux.dot_single, mul_one]
  have h2 := B.trv_eq (Units.mk0 a⁻¹ (inv_ne_zero ha)) ℓ
  rw [htr] at h2
  exact (Subtype.ext (SPAux.eq_of_canonical_smul (B.πc _ ℓ).2 ℓ'.2 h2)).symm

end BD
end SPXBAux
end SpherePack
