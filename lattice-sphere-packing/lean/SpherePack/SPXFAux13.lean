import SpherePack.SPXFAux12

/-!
# The piece embeddings `Φ_σ`
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime]

section Linear
variable {v : ℕ}

lemma meanF_addF (F G : (Fin v → ZMod p) → ℝ) :
    meanF (fun x => F x + G x) = meanF F + meanF G := by
  simp [meanF, Finset.sum_add_distrib, add_div]

lemma meanF_smulF (c : ℝ) (F : (Fin v → ZMod p) → ℝ) : meanF (fun x => c * F x) = c * meanF F := by
  simp [meanF, ← Finset.mul_sum, mul_div_assoc]

lemma coefL_addF (ℓ : Line p v) (F G : (Fin v → ZMod p) → ℝ) (t : ZMod p) :
    coefL ℓ (fun x => F x + G x) t = coefL ℓ F t + coefL ℓ G t := by
  simp only [coefL, meanF_addF, fibS, Finset.sum_add_distrib, add_div]; ring

lemma coefL_smulF (ℓ : Line p v) (c : ℝ) (F : (Fin v → ZMod p) → ℝ) (t : ZMod p) :
    coefL ℓ (fun x => c * F x) t = c * coefL ℓ F t := by
  simp only [coefL, meanF_smulF, fibS, ← Finset.mul_sum]; ring

lemma meanF_add (F G : RE p v) :
    meanF (fun x => (F + G) x) = meanF (fun x => F x) + meanF (fun x => G x) := by
  simp [meanF, Finset.sum_add_distrib, add_div]

lemma meanF_smul (c : ℝ) (F : RE p v) : meanF (fun x => (c • F) x) = c * meanF (fun x => F x) := by
  simp [meanF, ← Finset.mul_sum, mul_div_assoc]

lemma fibS_add' (ℓ : Line p v) (F G : RE p v) (t : ZMod p) :
    fibS ℓ (fun x => (F + G) x) t = fibS ℓ (fun x => F x) t + fibS ℓ (fun x => G x) t := by
  simp [fibS, Finset.sum_add_distrib]

lemma coefL_add (ℓ : Line p v) (F G : RE p v) (t : ZMod p) :
    coefL ℓ (fun x => (F + G) x) t = coefL ℓ (fun x => F x) t + coefL ℓ (fun x => G x) t := by
  simp only [coefL, fibS_add', meanF_add, add_div]; ring

lemma coefL_smul (ℓ : Line p v) (c : ℝ) (F : RE p v) (t : ZMod p) :
    coefL ℓ (fun x => (c • F) x) t = c * coefL ℓ (fun x => F x) t := by
  simp only [coefL, meanF_smul, fibS]
  simp [← Finset.mul_sum, mul_div_assoc]; ring

end Linear

variable (p) (k l u nt s : ℕ) [NeZero u] (η : ℝ)

/-- the piece embedding `Φ_σ` -/
def PhiL (hsk : s ≤ k) (σ : Fin u × PL p k s) : RE p (vdim p k s σ.2) →ₗ[ℝ] SPX.FibE p k u nt where
  toFun G := WithLp.toLp 2 (fun y => match y with
    | Sum.inl (ℓ, κ', t) => if κ' = σ.1 then ∑ ℓ' : Line p (vdim p k s σ.2),
        (if JL p k s hsk σ.2 ℓ' = ℓ then sLine p k l u nt s η σ.1 σ.2 * coefL ℓ' (fun x => G x) t else 0)
        else 0
    | Sum.inr m => if attach p k l u nt s m = σ then sTriv p k l s η σ.2 * meanF (fun x => G x) else 0)
  map_add' F G := by
    ext y
    rcases y with ⟨ℓ, κ', t⟩ | m
    · simp only [PiLp.add_apply, WithLp.ofLp_toLp]
      split_ifs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun ℓ' _ => ?_)
        split_ifs
        · rw [coefL_addF]; ring
        · simp
      · simp
    · simp only [PiLp.add_apply, WithLp.ofLp_toLp]
      split_ifs
      · rw [meanF_addF]; ring
      · simp
  map_smul' c F := by
    ext y
    rcases y with ⟨ℓ, κ', t⟩ | m
    · simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]
      split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ℓ' _ => ?_)
        split_ifs
        · rw [coefL_smulF]; ring
        · simp
      · simp
    · simp only [PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]
      split_ifs
      · rw [meanF_smulF]; ring
      · simp

variable {p k l u nt s η}

lemma PhiL_inl (hsk : s ≤ k) (σ : Fin u × PL p k s) (G : RE p (vdim p k s σ.2)) (ℓ : Line p k)
    (κ' : Fin u) (t : ZMod p) :
    PhiL p k l u nt s η hsk σ G (Sum.inl (ℓ, κ', t)) = if κ' = σ.1 then ∑ ℓ' : Line p (vdim p k s σ.2),
      (if JL p k s hsk σ.2 ℓ' = ℓ then sLine p k l u nt s η σ.1 σ.2 * coefL ℓ' (fun x => G x) t else 0)
      else 0 := rfl

lemma PhiL_inr (hsk : s ≤ k) (σ : Fin u × PL p k s) (G : RE p (vdim p k s σ.2)) (m : Fin (nt)) :
    PhiL p k l u nt s η hsk σ G (Sum.inr m) =
      if attach p k l u nt s m = σ then sTriv p k l s η σ.2 * meanF (fun x => G x) else 0 := rfl

lemma PhiL_inl_JL (h : GoodL p k l u nt s) (σ : Fin u × PL p k s) (G : RE p (vdim p k s σ.2))
    (ℓ' : Line p (vdim p k s σ.2)) (t : ZMod p) :
    PhiL p k l u nt s η h.hsk σ G (Sum.inl (JL p k s h.hsk σ.2 ℓ', σ.1, t)) =
      sLine p k l u nt s η σ.1 σ.2 * coefL ℓ' (fun x => G x) t := by
  rw [PhiL_inl, if_pos rfl, Finset.sum_eq_single ℓ']
  · simp
  · intro b _ hb
    rw [if_neg]; exact fun h' => hb (JL_injective h.hsk _ h')
  · simp

lemma PhiL_inl_zero (h : GoodL p k l u nt s) {σ : Fin u × PL p k s}
    (hσ : valid p k l u nt s σ.1 σ.2) (G : RE p (vdim p k s σ.2)) {ℓ : Line p k} {κ' : Fin u}
    (hne : κ' ≠ σ.1 ∨ lab p k l u nt s κ' ℓ ≠ σ.2) (t : ZMod p) :
    PhiL p k l u nt s η h.hsk σ G (Sum.inl (ℓ, κ', t)) = 0 := by
  rw [PhiL_inl]
  split_ifs with hκ
  · refine Finset.sum_eq_zero (fun ℓ' _ => ?_)
    rw [if_neg]
    rintro rfl
    rcases hne with h1 | h1
    · exact h1 hκ
    · apply h1; rw [hκ]; exact lab_JL h hσ ℓ'
  · rfl

lemma sum_coefL_mul (v : ℕ) (ℓ : Line p v) (G : (Fin v → ZMod p) → ℝ) (c : ℝ) :
    ∑ t, c * coefL ℓ G t = 0 := by
  rw [← Finset.mul_sum, sum_coefL, mul_zero]

open Classical in
/-- E1: `Φ_σ` maps `V_S` of the piece into the fibre section -/
lemma PhiL_mem_sec (hsk : s ≤ k) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Fin u × PL p k s)
    (G : RE p (vdim p k s σ.2))
    (hG : G ∈ VS p _ (lineSet (univ.filter (fun ℓ' => JL p k s hsk σ.2 ℓ' ∈ 𝓛))
      (e && decide (isAtt p k l u nt s σ.1 σ.2)))) :
    PhiL p k l u nt s η hsk σ G ∈ SPX.fibSec p k u nt 𝓛 e := by
  classical
  have hG' := (mem_VS_iff _ _ G).mp hG
  refine ⟨fun ℓ κ' => ?_, fun ℓ hℓ κ' t => ?_, fun he m => ?_⟩
  · simp only [PhiL_inl]
    split_ifs
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun ℓ' _ => ?_)
      split_ifs
      · exact sum_coefL_mul _ ℓ' _ _
      · simp
    · simp
  · rw [PhiL_inl]
    split_ifs
    · refine Finset.sum_eq_zero (fun ℓ' _ => ?_)
      split_ifs with hJ
      · rw [hG'.2 ℓ' (by simp [hJ, hℓ]) t, mul_zero]
      · rfl
    · rfl
  · rw [PhiL_inr]
    split_ifs
    · rw [hG'.1 (by simp [he]), mul_zero]
    · rfl

end SPXFAux
end SpherePack
