import SpherePack.SPAux5

/-!
# An explicit basis of `V_S` (constants and line differences), and the model section lattices
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p : ℕ} [hp : Fact p.Prime] {v : ℕ}

/-- index of the ridge basis -/
abbrev RIdx (𝓛 : Finset (Line p v)) (e : Bool) :=
  {_u : Unit // e = true} ⊕ (↥𝓛 × {t : ZMod p // t ≠ 0})

/-- ridge vectors as functions -/
def ridgeFun (𝓛 : Finset (Line p v)) (e : Bool) : RIdx 𝓛 e → (Fin v → ZMod p) → ℝ
  | Sum.inl _ => fun _ => 1
  | Sum.inr x => fun y =>
      (if dot p v x.1.1.1 y = x.2.1 then 1 else 0) - (if dot p v x.1.1.1 y = 0 then 1 else 0)

/-- constant part of a combination -/
def rc0 {𝓛 : Finset (Line p v)} {e : Bool} (c : RIdx 𝓛 e → ℝ) : ℝ :=
  ∑ u : {_u : Unit // e = true}, c (Sum.inl u)

/-- line parts of a combination -/
def rcf {𝓛 : Finset (Line p v)} {e : Bool} (c : RIdx 𝓛 e → ℝ) (ℓ : Line p v) (s : ZMod p) : ℝ :=
  ∑ x : ↥𝓛 × {t : ZMod p // t ≠ 0}, if x.1.1 = ℓ then
    c (Sum.inr x) * ((if s = x.2.1 then 1 else 0) - (if s = 0 then 1 else 0)) else 0

lemma comb_ridge (𝓛 : Finset (Line p v)) (e : Bool) (c : RIdx 𝓛 e → ℝ) :
    (fun y => ∑ i, c i * ridgeFun 𝓛 e i y) = synth (rc0 c) (rcf c) := by
  funext y
  simp only [Fintype.sum_sum_type, ridgeFun, mul_one, synth, rc0, rcf]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

lemma sum_rcf {𝓛 : Finset (Line p v)} {e : Bool} (c : RIdx 𝓛 e → ℝ) (ℓ : Line p v) :
    ∑ s, rcf c ℓ s = 0 := by
  simp only [rcf]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  split_ifs
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
  · simp

lemma rcf_apply {𝓛 : Finset (Line p v)} {e : Bool} (c : RIdx 𝓛 e → ℝ) (x : ↥𝓛 × {t : ZMod p // t ≠ 0}) :
    rcf c x.1.1 x.2.1 = c (Sum.inr x) := by
  simp only [rcf]
  rw [Fintype.sum_eq_single x]
  · simp [x.2.2]
  · intro y hy
    by_cases h1 : y.1.1 = x.1.1
    · have h2 : y.2.1 ≠ x.2.1 := by
        intro h2; apply hy
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      simp [h1, Ne.symm h2, x.2.2]
    · simp [h1]

lemma rcf_of_not_mem {𝓛 : Finset (Line p v)} {e : Bool} (c : RIdx 𝓛 e → ℝ) {ℓ : Line p v}
    (hℓ : ℓ ∉ 𝓛) (s : ZMod p) : rcf c ℓ s = 0 := by
  simp only [rcf]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have : x.1.1 ≠ ℓ := fun h => hℓ (h ▸ x.1.2)
  simp [this]

lemma eq_zero_of_sum_eq {f g : ZMod p → ℝ} (hf : ∑ s, f s = 0) (hg : ∑ s, g s = 0)
    (h : ∀ s, s ≠ 0 → f s = g s) : f 0 = g 0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))] at hf hg
  have : ∑ s ∈ univ.erase (0 : ZMod p), f s = ∑ s ∈ univ.erase (0 : ZMod p), g s :=
    Finset.sum_congr rfl (fun s hs => h s (Finset.ne_of_mem_erase hs))
  linarith

lemma ridgeFun_mem (𝓛 : Finset (Line p v)) (e : Bool) (i : RIdx 𝓛 e) :
    WithLp.toLp 2 (ridgeFun 𝓛 e i) ∈ VS p v (lineSet 𝓛 e) := by
  rw [mem_VS_iff]
  have hcomb := comb_ridge 𝓛 e (fun j => if j = i then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq'] at hcomb
  simp only [mem_univ, if_true] at hcomb
  have hF : (fun x => (WithLp.toLp 2 (ridgeFun 𝓛 e i) : RE p v) x) = ridgeFun 𝓛 e i := rfl
  have hcomb' : ridgeFun 𝓛 e i = synth (rc0 fun j => if j = i then (1 : ℝ) else 0)
      (rcf fun j => if j = i then (1 : ℝ) else 0) := hcomb
  rw [hF, hcomb']
  refine ⟨fun he => ?_, fun ℓ hℓ t => ?_⟩
  · rw [meanF_synth _ _ (sum_rcf _)]
    simp only [rc0]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    exact absurd u.2 (by simp [he])
  · rw [coefL_synth _ _ (sum_rcf _), rcf_of_not_mem _ hℓ]

/-- the ridge vectors in `V_S` -/
def ridgeVec (𝓛 : Finset (Line p v)) (e : Bool) (i : RIdx 𝓛 e) : VS p v (lineSet 𝓛 e) :=
  ⟨WithLp.toLp 2 (ridgeFun 𝓛 e i), ridgeFun_mem 𝓛 e i⟩

lemma ridgeVec_li (𝓛 : Finset (Line p v)) (e : Bool) : LinearIndependent ℝ (ridgeVec 𝓛 e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : (fun y => ∑ i, c i * ridgeFun 𝓛 e i y) = 0 := by
    funext y
    have := congrArg (fun F : VS p v (lineSet 𝓛 e) => (F : RE p v) y) hc
    simpa [ridgeVec] using this
  rw [comb_ridge] at hc'
  have h0 := meanF_synth (rc0 c) (rcf c) (sum_rcf c)
  rw [hc'] at h0
  have h0' : rc0 c = 0 := by rw [← h0]; simp [meanF]
  intro i
  rcases i with u | x
  · have : rc0 c = c (Sum.inl u) := by
      simp only [rc0]
      rw [Fintype.sum_eq_single u (fun u' hu' => absurd (Subsingleton.elim u' u) hu')]
    rw [← this, h0']
  · have h1 := coefL_synth (rc0 c) (rcf c) (sum_rcf c) x.1.1 x.2.1
    rw [hc', rcf_apply] at h1
    rw [← h1]
    simp [coefL, fibS, meanF]

lemma ridgeVec_span (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) :
    ⊤ ≤ span ℝ (Set.range (ridgeVec 𝓛 e)) := by
  rintro F -
  have hF := (mem_VS_iff 𝓛 e F).mp F.2
  let c : RIdx 𝓛 e → ℝ := fun i => match i with
    | Sum.inl _ => meanF (fun x => (F : RE p v) x)
    | Sum.inr x => coefL x.1.1 (fun y => (F : RE p v) y) x.2.1
  have hrep : (fun y => (F : RE p v) y) = fun y => ∑ i, c i * ridgeFun 𝓛 e i y := by
    rw [comb_ridge]
    conv_lhs => rw [← synth_dec hv (fun y => (F : RE p v) y)]
    congr 1
    · simp only [rc0, c]
      cases e with
      | false => simp [hF.1 rfl]
      | true =>
        rw [Fintype.sum_eq_single ⟨(), rfl⟩ (fun u hu => absurd (Subsingleton.elim u _) hu)]
    · funext ℓ s
      by_cases hℓ : ℓ ∈ 𝓛
      · have hne : ∀ s : ZMod p, s ≠ 0 → coefL ℓ (fun y => (F : RE p v) y) s = rcf c ℓ s := by
          intro s hs
          have := rcf_apply c (⟨ℓ, hℓ⟩, ⟨s, hs⟩)
          simp only at this
          rw [this]
        by_cases hs : s = 0
        · subst hs
          exact eq_zero_of_sum_eq (sum_coefL ℓ _) (sum_rcf c ℓ) hne
        · exact hne s hs
      · rw [rcf_of_not_mem c hℓ, hF.2 ℓ hℓ s]
  have : F = ∑ i, c i • ridgeVec 𝓛 e i := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, ridgeVec]
    ext y
    have := congrFun hrep y
    simp only at this
    rw [this]
    simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩))

/-- the ridge basis of `V_S` -/
def ridgeBasis (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) :
    Basis (RIdx 𝓛 e) ℝ (VS p v (lineSet 𝓛 e)) :=
  Basis.mk (ridgeVec_li 𝓛 e) (ridgeVec_span hv 𝓛 e)

lemma ridgeBasis_apply (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) (i : RIdx 𝓛 e) :
    ridgeBasis hv 𝓛 e i = ridgeVec 𝓛 e i := by simp [ridgeBasis]

lemma finrank_VS (hv : 1 ≤ v) (𝓛 : Finset (Line p v)) (e : Bool) :
    finrank ℝ (VS p v (lineSet 𝓛 e)) = (lineSet 𝓛 e).card := by
  rw [finrank_eq_card_basis (ridgeBasis hv 𝓛 e), card_lineSet]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype_compl,
    ZMod.card]
  cases e <;> simp [Fintype.card_subtype, Finset.filter_ne', mul_comm, add_comm]

end SPAux
end SpherePack
