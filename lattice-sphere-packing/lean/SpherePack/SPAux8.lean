import SpherePack.SPAux7

/-!
# Special values of `H_R` and the metric change on a model section
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime] {v : ℕ}

lemma inner_RE (F G : RE p v) : inner ℝ F G = ∑ x, F x * G x := by
  simp [PiLp.inner_apply, mul_comm]

lemma covol_pos_ML (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) :
    0 < ZLattice.covolume (ML (p := p) (lineSet 𝓛 e)) := by
  haveI := isZLattice_ML (p := p) hv 𝓛 e
  exact ZLattice.covolume_pos _ _

lemma HR_eq_log_sq (S : Finset (Ag p v)) :
    HR p v S = Real.log (ZLattice.covolume (ML (p := p) S) ^ 2) := by
  rw [Real.log_pow]; push_cast; rfl

lemma HR_empty (hv : 1 ≤ v) : HR p v (lineSet (∅ : Finset (Line p v)) false) = 0 := by
  have hfr := finrank_VS (p := p) hv ∅ false
  rw [card_lineSet] at hfr
  simp only [Bool.false_eq_true, if_false, card_empty, zero_mul, add_zero] at hfr
  haveI : Subsingleton (VS p v (lineSet (∅ : Finset (Line p v)) false)) :=
    Module.finrank_zero_iff.mp hfr
  have hML : ML (p := p) (lineSet (∅ : Finset (Line p v)) false) =
      span ℤ (Set.range (ridgeBasis (p := p) hv ∅ false)) := Subsingleton.elim _ _
  rw [HR_eq_log_sq, hML, covol_span_sq]
  haveI : IsEmpty (RIdx (∅ : Finset (Line p v)) false) := by
    constructor; rintro (⟨_, h⟩ | ⟨⟨ℓ, hℓ⟩, _⟩)
    · exact absurd h (by simp)
    · simp at hℓ
  simp [Matrix.det_isEmpty]

lemma HR_zero (hv : 1 ≤ v) : HR p v (lineSet (∅ : Finset (Line p v)) true) = v * Real.log p := by
  letI : Unique (RIdx (∅ : Finset (Line p v)) true) :=
    { default := Sum.inl ⟨(), rfl⟩
      uniq := by
        rintro (⟨⟨⟩, h⟩ | ⟨⟨ℓ, hℓ⟩, _⟩)
        · rfl
        · simp at hℓ }
  have hML : ML (p := p) (lineSet (∅ : Finset (Line p v)) true) =
      span ℤ (Set.range (ridgeBasis (p := p) hv ∅ true)) := by
    apply le_antisymm
    · intro F hF
      have hF' := (mem_VS_iff ∅ true (F : RE p v)).mp F.2
      have hconst : ∀ y, (F : RE p v) y = meanF (fun x => (F : RE p v) x) := by
        intro y
        have := congrFun (synth_dec hv (fun x => (F : RE p v) x)) y
        rw [← this]
        simp [synth, hF'.2 _ (Finset.notMem_empty _)]
      obtain ⟨m, hm⟩ := hF 0
      have hm' : meanF (fun x => (F : RE p v) x) = m := by
        rw [← hconst 0]; exact hm
      have : F = (m : ℤ) • ridgeBasis (p := p) hv ∅ true default := by
        apply Subtype.ext
        ext y
        simp only [Submodule.coe_smul, ridgeBasis_apply, ridgeVec, ridgeFun]
        rw [hconst y, hm']
        simp [show (default : RIdx (∅ : Finset (Line p v)) true) = Sum.inl ⟨(), rfl⟩ from rfl, ridgeFun]
      rw [this]
      exact Submodule.smul_mem _ _ (subset_span ⟨_, rfl⟩)
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      rw [ridgeBasis_apply]
      exact ridgeVec_mem_ML ∅ true i
  rw [HR_eq_log_sq, hML, covol_span_sq, Matrix.det_unique]
  simp only [gram, Matrix.of_apply, ridgeBasis_apply, Submodule.coe_inner, inner_RE]
  rw [show (default : RIdx (∅ : Finset (Line p v)) true) = Sum.inl ⟨(), rfl⟩ from rfl]
  simp [ridgeVec, ridgeFun, Fintype.card_fun, ZMod.card, Real.log_pow]

lemma HR_univ (hv : 1 ≤ v) : HR p v (univ : Finset (Ag p v)) = 0 := by
  have h := HR_compl p v (lineSet (∅ : Finset (Line p v)) false) (lineSet_isLineUnion _ _)
  rw [lineSet_compl, compl_empty, Bool.not_false, lineSet_univ] at h
  rw [h, HR_empty hv]

lemma HR_nonzero (hv : 1 ≤ v) : HR p v (lineSet (univ : Finset (Line p v)) false) = v * Real.log p := by
  have h := HR_compl p v (lineSet (∅ : Finset (Line p v)) true) (lineSet_isLineUnion _ _)
  rw [lineSet_compl, compl_empty, Bool.not_true] at h
  rw [h, HR_zero hv]


lemma inner_VS (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) (F G : RE p v) :
    inner ℝ F G = (p : ℝ) ^ v * meanF (fun x => F x) * meanF (fun x => G x) +
      (p : ℝ) ^ (v - 1) * ∑ ℓ, ∑ t, coefL ℓ (fun x => F x) t * coefL ℓ (fun x => G x) t := by
  rw [inner_RE]
  have h := inner_synth (p := p) (v := v) (meanF (fun x => F x)) (meanF (fun x => G x))
    (fun ℓ => coefL ℓ (fun x => F x)) (fun ℓ => coefL ℓ (fun x => G x))
    (fun ℓ => sum_coefL ℓ _) (fun ℓ => sum_coefL ℓ _)
  rw [synth_dec hv, synth_dec hv] at h
  exact h

/-- the metric change on a model section: `log det` of the Gram matrix of the transported basis -/
theorem logdet_transport (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool)
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (Φ : RE p v → E') (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hΦ : ∀ F ∈ VS p v (lineSet 𝓛 e), ∀ G ∈ VS p v (lineSet 𝓛 e),
      inner ℝ (Φ F) (Φ G) = A * meanF (fun x => F x) * meanF (fun x => G x) +
        B * ∑ ℓ, ∑ t, coefL ℓ (fun x => F x) t * coefL ℓ (fun x => G x) t)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (ML (p := p) (lineSet 𝓛 e))) :
    Real.log (gram (fun i => Φ ((b i : VS p v (lineSet 𝓛 e)) : RE p v))).det =
      HR p v (lineSet 𝓛 e) + (if e then Real.log (A / (p : ℝ) ^ v) else 0) +
        (((lineSet 𝓛 e).card : ℝ) - (if e then 1 else 0)) * Real.log (B / (p : ℝ) ^ (v - 1)) := by
  haveI := isZLattice_ML (p := p) hv 𝓛 e
  set w : ι → RE p v := fun i => ((b i : VS p v (lineSet 𝓛 e)) : RE p v) with hw
  have hwmem : ∀ i, w i ∈ VS p v (lineSet 𝓛 e) := fun i => (b i : VS p v (lineSet 𝓛 e)).2
  have hG : gram (fun i => (b i : VS p v (lineSet 𝓛 e))) = gram w := by
    ext i j; simp [gram, hw]
  have hcov := covol_sq_of_basis (ML (p := p) (lineSet 𝓛 e)) b
  rw [hG] at hcov
  have hHR : HR p v (lineSet 𝓛 e) = Real.log (gram w).det := by rw [HR_eq_log_sq, hcov]
  have hdetpos : 0 < (gram w).det := by
    rw [← hcov]; exact pow_pos (covol_pos_ML hv 𝓛 e) 2
  have hpv : (0 : ℝ) < (p : ℝ) ^ v := pow_pos p_pos' _
  have hpv1 : (0 : ℝ) < (p : ℝ) ^ (v - 1) := pow_pos p_pos' _
  have hpvv : (p : ℝ) ^ v = p * (p : ℝ) ^ (v - 1) := by rw [← pow_succ']; congr 1; omega
  set β : ℝ := B / (p : ℝ) ^ (v - 1) with hβ
  set c : ℝ := (A - B * p) / ((p : ℝ) ^ v) ^ 2 with hc
  set a : ι → ℝ := fun i => (p : ℝ) ^ v * meanF (fun x => w i x) with ha
  have hgram : gram (fun i => Φ (w i)) = β • gram w + c • Matrix.vecMulVec a a := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, ha]
    rw [hΦ _ (hwmem i) _ (hwmem j), inner_VS hv 𝓛 e]
    rw [hβ, hc]
    field_simp
    rw [hpvv]; ring
  have hcard : Fintype.card ι = (lineSet 𝓛 e).card := by
    rw [← finrank_VS hv 𝓛 e, finrank_eq_card_basis (b.ofZLatticeBasis ℝ (ML (p := p) (lineSet 𝓛 e)))]
  have hβpos : 0 < β := div_pos hB hpv1
  rw [hHR, hgram]
  cases e with
  | false =>
    have ha0 : a = 0 := by
      funext i
      have := ((mem_VS_iff 𝓛 false (w i)).mp (hwmem i)).1 rfl
      simp [ha, this]
    rw [ha0, Matrix.vecMulVec_zero, smul_zero, add_zero, Matrix.det_smul,
      Real.log_mul (pow_ne_zero _ hβpos.ne') hdetpos.ne', Real.log_pow, hcard]
    simp; ring
  | true =>
    -- the constant function lies in V_S
    set one : VS p v (lineSet 𝓛 true) := ridgeVec 𝓛 true (Sum.inl ⟨(), rfl⟩) with hone
    set bR := b.ofZLatticeBasis ℝ (ML (p := p) (lineSet 𝓛 true))
    set γ : ι → ℝ := fun i => bR.repr one i with hγ
    have hsum : ∑ i, γ i • (bR i : VS p v (lineSet 𝓛 true)) = one := bR.sum_repr one
    have hsum' : ∑ i, γ i • w i = (one : RE p v) := by
      have := congrArg (fun F : VS p v (lineSet 𝓛 true) => (F : RE p v)) hsum
      simpa [bR, hw] using this
    have hone_val : ∀ x, (one : RE p v) x = 1 := fun x => rfl
    have hinner_one : ∀ F : RE p v, inner ℝ F (one : RE p v) = (p : ℝ) ^ v * meanF (fun x => F x) := by
      intro F
      rw [inner_RE]
      simp only [hone_val, mul_one, meanF]
      field_simp
    have hGγ : Matrix.mulVec (gram w) γ = a := by
      funext i
      simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, ha]
      rw [← hinner_one, ← hsum', inner_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [inner_smul_right]; ring
    have haγ : a ⬝ᵥ γ = (p : ℝ) ^ v := by
      simp only [dotProduct, ha]
      have : ∀ i, (p : ℝ) ^ v * meanF (fun x => w i x) * γ i = inner ℝ (γ i • w i) (one : RE p v) := by
        intro i; rw [inner_smul_left, hinner_one]; simp; ring
      simp only [this]
      rw [← sum_inner, hsum', hinner_one]
      simp [meanF, hone_val, Fintype.card_fun, ZMod.card]
    have hn : 1 ≤ Fintype.card ι := by
      rw [hcard]
      exact Finset.card_pos.mpr ⟨0, zero_mem_lineSet.mpr rfl⟩
    rw [det_scaled_gram' (gram w) (isUnit_iff_ne_zero.mpr hdetpos.ne') a γ hGγ _ haγ c β
      hβpos.ne' hn]
    have hkey : β + c * (p : ℝ) ^ v = A / (p : ℝ) ^ v := by
      rw [hβ, hc]; field_simp; rw [hpvv]; ring
    rw [hkey, Real.log_mul (mul_ne_zero (pow_ne_zero _ hβpos.ne') (div_pos hA hpv).ne') hdetpos.ne',
      Real.log_mul (pow_ne_zero _ hβpos.ne') (div_pos hA hpv).ne', Real.log_pow, hcard]
    simp only [if_true]
    have : ((lineSet 𝓛 true).card - 1 : ℕ) = ((lineSet 𝓛 true).card : ℝ) - 1 := by
      rw [Nat.cast_sub (by rw [← hcard]; exact hn)]; simp
    rw [this]; ring

end SPAux
end SpherePack
