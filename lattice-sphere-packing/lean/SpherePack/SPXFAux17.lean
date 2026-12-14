import SpherePack.SPXFAux16

/-!
# Each piece: linear independence and the value of `log det` of its Gram matrix
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

open Classical in
/-- the model character set of a piece -/
def secS (p k l u nt s : ℕ) [Fact p.Prime] [NeZero u] (hsk : s ≤ k) (𝓛 : Finset (Line p k)) (e : Bool)
    (σ : Fin u × PL p k s) : Finset (Ag p (vdim p k s σ.2)) :=
  lineSet (univ.filter (fun ℓ' => JL p k s hsk σ.2 ℓ' ∈ 𝓛)) (e && decide (isAtt p k l u nt s σ.1 σ.2))

open Classical in
/-- the section quantity of a piece -/
def Hp (p k l u nt s : ℕ) [Fact p.Prime] [NeZero u] (η : ℝ) (hsk : s ≤ k) (𝓛 : Finset (Line p k)) (e : Bool)
    (σ : Fin u × PL p k s) : ℝ :=
  if isAtt p k l u nt s σ.1 σ.2 then Hlam p (vdim p k s σ.2) (lamL k l s η) (secS p k l u nt s hsk 𝓛 e σ)
  else HR p (vdim p k s σ.2) (secS p k l u nt s hsk 𝓛 e σ) -
    (vdim p k s σ.2 : ℝ) * Real.log p *
      ((secS p k l u nt s hsk 𝓛 e σ).card / ((p : ℝ) ^ vdim p k s σ.2 - 1))

open Classical in
lemma PhiL_inj_on (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) {G : RE p (vdim p k s σ.2)}
    (hG : G ∈ VS p _ (secS p k l u nt s h.hsk 𝓛 e σ)) (h0 : PhiL p k l u nt s η h.hsk σ G = 0) : G = 0 := by
  have hv := vdim_pos h hσ
  have hG' := (mem_VS_iff _ _ G).mp hG
  have hc : ∀ ℓ' t, coefL ℓ' (fun x => G x) t = 0 := by
    intro ℓ' t
    have := congrArg (fun z : SPX.FibE p k u nt => z (Sum.inl (JL p k s h.hsk σ.2 ℓ', σ.1, t))) h0
    simp only [PhiL_inl_JL h, PiLp.zero_apply] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (sLine_pos _ _).ne'
    · exact h1
  have hm : meanF (fun x => G x) = 0 := by
    by_cases hA : isAtt p k l u nt s σ.1 σ.2
    · obtain ⟨m, hmA⟩ := hA
      have := congrArg (fun z : SPX.FibE p k u nt => z (Sum.inr m)) h0
      simp only [PhiL_inr, if_pos hmA, PiLp.zero_apply] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (sTriv_pos _).ne'
      · exact h1
    · exact hG'.1 (by simp [hA])
  ext x
  have := congrFun (synth_dec hv (fun x => G x)) x
  rw [← this]
  simp [synth, hm, hc]

lemma piece_li (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ))) :
    LinearIndependent ℝ (fun i => PhiL p k l u nt s η h.hsk σ
      ((b i : VS p (vdim p k s σ.2) (secS p k l u nt s h.hsk 𝓛 e σ)) : RE p (vdim p k s σ.2))) := by
  haveI : IsZLattice ℝ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ)) := by
    unfold secS; exact isZLattice_ML (p := p) (vdim_pos h hσ) _ _
  have hli := (b.ofZLatticeBasis ℝ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ))).linearIndependent
  have hker : LinearMap.ker ((PhiL p k l u nt s η h.hsk σ).comp
      (VS p _ (secS p k l u nt s h.hsk 𝓛 e σ)).subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact PhiL_inj_on h 𝓛 e hσ G.2 hG
  have := hli.map' _ hker
  convert this using 1
  ext i
  simp


lemma log_sTriv_sq (pc : PL p k s) :
    Real.log (sTriv p k l s η pc ^ 2 / (p : ℝ) ^ vdim p k s pc) = lamL k l s η * Real.log p := by
  rw [Real.log_div (pow_ne_zero _ (sTriv_pos _).ne') (pow_ne_zero _ p_ne'), Real.log_pow,
    Real.log_pow, sTriv, Real.log_rpow p_pos']
  push_cast; ring

open Classical in
lemma log_sLine_sq (h : GoodL p k l u nt s) {κ : Fin u} {pc : PL p k s} (hv : valid p k l u nt s κ pc) :
    Real.log (sLine p k l u nt s η κ pc ^ 2 / (p : ℝ) ^ (vdim p k s pc - 1)) =
      -((if isAtt p k l u nt s κ pc then lamL k l s η else (vdim p k s pc : ℝ)) /
        ((p : ℝ) ^ vdim p k s pc - 1)) * Real.log p := by
  have hv1 := vdim_pos h hv
  rw [Real.log_div (pow_ne_zero _ (sLine_pos _ _).ne') (pow_ne_zero _ p_ne'), Real.log_pow,
    Real.log_pow, sLine, Real.log_rpow p_pos', Nat.cast_sub hv1]
  push_cast; ring

open Classical in
theorem piece_logdet (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ))) :
    Real.log (gram (fun i => PhiL p k l u nt s η h.hsk σ
      ((b i : VS p (vdim p k s σ.2) (secS p k l u nt s h.hsk 𝓛 e σ)) : RE p (vdim p k s σ.2)))).det =
      Hp p k l u nt s η h.hsk 𝓛 e σ := by
  have hv := vdim_pos h hσ
  have hT := logdet_transport (p := p) hv (univ.filter (fun ℓ' => JL p k s h.hsk σ.2 ℓ' ∈ 𝓛))
    (e && decide (isAtt p k l u nt s σ.1 σ.2)) (PhiL p k l u nt s η h.hsk σ)
    (sTriv p k l s η σ.2 ^ 2) (sLine p k l u nt s η σ.1 σ.2 ^ 2) (pow_pos (sTriv_pos _) 2)
    (pow_pos (sLine_pos _ _) 2) (fun F hF G hG => by
      rw [inner_PhiL_same h hσ]
      by_cases hA : isAtt p k l u nt s σ.1 σ.2
      · rw [if_pos hA]
      · rw [if_neg hA, ((mem_VS_iff _ _ F).mp hF).1 (by simp [hA])]
        ring) b
  have hS : secS p k l u nt s h.hsk 𝓛 e σ = lineSet (univ.filter (fun ℓ' => JL p k s h.hsk σ.2 ℓ' ∈ 𝓛))
      (e && decide (isAtt p k l u nt s σ.1 σ.2)) := rfl
  refine hT.trans ?_
  rw [log_sTriv_sq, log_sLine_sq h hσ, Hp]
  by_cases hA : isAtt p k l u nt s σ.1 σ.2
  · rw [if_pos hA, if_pos hA, Hlam]
    simp only [hS, zero_mem_lineSet]
    cases e <;> simp [hA] <;> ring
  · rw [if_neg hA, if_neg hA]
    simp only [hS]
    simp [hA]
    ring

lemma piece_det_pos (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (ML (p := p) (secS p k l u nt s h.hsk 𝓛 e σ))) :
    0 < (gram (fun i => PhiL p k l u nt s η h.hsk σ
      ((b i : VS p (vdim p k s σ.2) (secS p k l u nt s h.hsk 𝓛 e σ)) : RE p (vdim p k s σ.2)))).det :=
  (Matrix.posDef_gram_of_linearIndependent (piece_li h 𝓛 e hσ b)).det_pos


lemma Gdec_mem_secS (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) (σ : Fin u × PL p k s) :
    Gdec l s η hsk σ z ∈ VS p _ (secS p k l u nt s hsk 𝓛 e σ) := by
  unfold secS; exact Gdec_mem (η := η) hsk hz σ

lemma PhiL_mem_sec_secS (hsk : s ≤ k) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Fin u × PL p k s)
    (G : RE p (vdim p k s σ.2)) (hG : G ∈ VS p _ (secS p k l u nt s hsk 𝓛 e σ)) :
    PhiL p k l u nt s η hsk σ G ∈ SPX.fibSec p k u nt 𝓛 e := by
  unfold secS at hG; exact PhiL_mem_sec hsk 𝓛 e σ G hG

lemma PhiL_mem_lat_secS (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool)
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) (G : RE p (vdim p k s σ.2))
    (hG : G ∈ VS p _ (secS p k l u nt s h.hsk 𝓛 e σ)) (hint : ∀ y, ∃ m : ℤ, G y = m) :
    PhiL p k l u nt s η h.hsk σ G ∈ SPX.scaled p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η) := by
  unfold secS at hG; exact PhiL_mem_lat h 𝓛 e hσ G hG hint

end SPXFAux
end SpherePack
