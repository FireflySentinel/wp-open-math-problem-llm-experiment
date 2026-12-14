import SpherePack.SPXFAux15

/-!
# Decomposition of a fibre section into pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

/-- removing the metric -/
def unsc (l s : ℕ) (η : ℝ) (z : SPX.FibE p k u nt) : SPX.FibE p k u nt :=
  WithLp.toLp 2 (fun y => z y / fibScale' p k l u nt s η y)

/-- the model function of a piece -/
def Gdec (l s : ℕ) (η : ℝ) (hsk : s ≤ k) (σ : Fin u × PL p k s) (z : SPX.FibE p k u nt) : RE p (vdim p k s σ.2) :=
  WithLp.toLp 2 (synth (triv p k l u nt s σ.1 σ.2 (unsc l s η z))
    (fun ℓ' t => unsc l s η z (Sum.inl (JL p k s hsk σ.2 ℓ', σ.1, t))))

lemma unsc_apply (z : SPX.FibE p k u nt) (y : SPX.FibX p k u nt) :
    unsc (p := p) l s η z y = z y / fibScale' p k l u nt s η y := rfl

lemma unsc_sum_zero {𝓛 : Finset (Line p k)} {e : Bool} {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) (ℓ : Line p k) (κ : Fin u) :
    ∑ t, unsc (p := p) l s η z (Sum.inl (ℓ, κ, t)) = 0 := by
  simp only [unsc_apply]
  calc ∑ t, z (Sum.inl (ℓ, κ, t)) / fibScale' p k l u nt s η (Sum.inl (ℓ, κ, t))
      = ∑ t, z (Sum.inl (ℓ, κ, t)) / fibScale' p k l u nt s η (Sum.inl (ℓ, κ, 0)) :=
        Finset.sum_congr rfl (fun t _ => rfl)
    _ = 0 := by rw [← Finset.sum_div, hz.1 ℓ κ, zero_div]

lemma coefL_Gdec (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) (σ : Fin u × PL p k s) (ℓ' : Line p (vdim p k s σ.2)) (t : ZMod p) :
    coefL ℓ' (fun x => Gdec l s η hsk σ z x) t = unsc (p := p) l s η z (Sum.inl (JL p k s hsk σ.2 ℓ', σ.1, t)) := by
  simp only [Gdec, WithLp.ofLp_toLp]
  exact coefL_synth _ _ (fun ℓ'' => unsc_sum_zero hz _ _) ℓ' t

lemma meanF_Gdec (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) (σ : Fin u × PL p k s) :
    meanF (fun x => Gdec l s η hsk σ z x) = triv p k l u nt s σ.1 σ.2 (unsc l s η z) := by
  simp only [Gdec, WithLp.ofLp_toLp]
  exact meanF_synth _ _ (fun ℓ'' => unsc_sum_zero hz _ _)

open Classical in
lemma Gdec_mem (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) (σ : Fin u × PL p k s) :
    Gdec l s η hsk σ z ∈ VS p _ (lineSet (univ.filter (fun ℓ' => JL p k s hsk σ.2 ℓ' ∈ 𝓛))
      (e && decide (isAtt p k l u nt s σ.1 σ.2))) := by
  rw [mem_VS_iff]
  refine ⟨fun he => ?_, fun ℓ' hℓ' t => ?_⟩
  · rw [meanF_Gdec hsk hz]
    by_cases hA : isAtt p k l u nt s σ.1 σ.2
    · have he' : e = false := by simpa [hA] using he
      simp only [triv]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      split_ifs
      · rw [unsc_apply, hz.2.2 he' m, zero_div]
      · rfl
    · exact triv_eq_zero_of_not_isAtt _ _ hA _
  · rw [coefL_Gdec hsk hz, unsc_apply, hz.2.1 _ (by simpa using hℓ') _ _, zero_div]

open Classical in
/-- the decomposition `z = ∑_σ Φ_σ (G_σ z)` -/
theorem decomp (h : GoodL p k l u nt s) {𝓛 : Finset (Line p k)} {e : Bool} {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.fibSec p k u nt 𝓛 e) :
    z = ∑ σ ∈ univ.filter (fun σ : Fin u × PL p k s => valid p k l u nt s σ.1 σ.2),
      PhiL p k l u nt s η h.hsk σ (Gdec l s η h.hsk σ z) := by
  classical
  have hpos := fibScale_pos' p k l u nt s η
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rcases y with ⟨ℓ, κ, t⟩ | m
  · obtain ⟨pc₀, hlab, hv₀, ℓ'₀, hJ⟩ := exists_JL h κ ℓ
    rw [Finset.sum_eq_single (κ, pc₀)]
    · subst hJ
      have hc := coefL_Gdec (l := l) (η := η) h.hsk hz (κ, pc₀) ℓ'₀ t
      rw [PhiL_inl_JL h (κ, pc₀)]
      simp only at hc ⊢
      rw [hc, unsc_apply]
      rw [show fibScale' p k l u nt s η (Sum.inl (JL p k s h.hsk pc₀ ℓ'₀, κ, t)) =
        sLine p k l u nt s η κ pc₀ from by simp only [fibScale', hlab]]
      field_simp [(sLine_pos (p := p) (k := k) (l := l) (η := η) (u := u) (nt := nt) (s := s) κ pc₀).ne']
    · intro σ hσ hne
      rw [mem_filter] at hσ
      apply PhiL_inl_zero h hσ.2 _ _ t
      by_contra hc
      push_neg at hc
      exact hne (Prod.ext hc.1.symm (hc.2.symm.trans hlab))
    · intro hn; exact absurd (by simp [hv₀]) hn
  · rw [Finset.sum_eq_single (attach p k l u nt s m)]
    · rw [PhiL_inr, if_pos rfl, meanF_Gdec h.hsk hz, triv_eq_of_attach h, unsc_apply]
      simp only [fibScale']
      field_simp [(sTriv_pos (p := p) (k := k) (l := l) (η := η) (s := s) (attach p k l u nt s m).2).ne']
    · intro σ _ hne
      rw [PhiL_inr, if_neg (fun h' => hne h'.symm)]
    · intro hn; exact absurd (by simp [attach_valid h m]) hn

/-- lattice points give integer model functions -/
lemma Gdec_int (h : GoodL p k l u nt s) {z : SPX.FibE p k u nt}
    (hz : z ∈ SPX.scaled p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η))
    {σ : Fin u × PL p k s} (hσ : valid p k l u nt s σ.1 σ.2) :
    ∀ y, ∃ m : ℤ, Gdec l s η h.hsk σ z y = m := by
  obtain ⟨x, hx, hzx⟩ := mem_fibLatG.mp hz
  have hux : unsc (p := p) l s η z = x := by
    ext y; rw [unsc_apply, hzx]; field_simp [(fibScale_pos' p k l u nt s η y).ne']
  intro y
  obtain ⟨m, hm⟩ := hx.2.2 σ.1 σ.2 hσ h.hsk y
  refine ⟨m, ?_⟩
  simp only [Gdec, WithLp.ofLp_toLp, synth, hux]
  exact hm

end SPXFAux
end SpherePack
