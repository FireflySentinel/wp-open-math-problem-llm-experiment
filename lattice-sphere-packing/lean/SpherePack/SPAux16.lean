import SpherePack.SPAux15

/-!
# Decomposition of a fibre section into pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

/-- removing the metric -/
def unsc (l s : ℕ) (z : FibE p k u g) : FibE p k u g :=
  WithLp.toLp 2 (fun y => z y / fibScale' p k l u g s y)

/-- the model function of a piece -/
def Gdec (l s : ℕ) (hsk : s ≤ k) (σ : Fin u × PL p k s) (z : FibE p k u g) : RE p (vdim p k s σ.2) :=
  WithLp.toLp 2 (synth (triv p k l u g s σ.1 σ.2 (unsc l s z))
    (fun ℓ' t => unsc l s z (Sum.inl (JL p k s hsk σ.2 ℓ', σ.1, t))))

lemma unsc_apply (z : FibE p k u g) (y : FibX p k u g) :
    unsc (p := p) l s z y = z y / fibScale' p k l u g s y := rfl

lemma unsc_sum_zero {𝓛 : Finset (Line p k)} {e : Bool} {z : FibE p k u g}
    (hz : z ∈ fibSec p k u g 𝓛 e) (ℓ : Line p k) (κ : Fin u) :
    ∑ t, unsc (p := p) l s z (Sum.inl (ℓ, κ, t)) = 0 := by
  simp only [unsc_apply]
  calc ∑ t, z (Sum.inl (ℓ, κ, t)) / fibScale' p k l u g s (Sum.inl (ℓ, κ, t))
      = ∑ t, z (Sum.inl (ℓ, κ, t)) / fibScale' p k l u g s (Sum.inl (ℓ, κ, 0)) :=
        Finset.sum_congr rfl (fun t _ => rfl)
    _ = 0 := by rw [← Finset.sum_div, hz.1 ℓ κ, zero_div]

lemma coefL_Gdec (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : FibE p k u g}
    (hz : z ∈ fibSec p k u g 𝓛 e) (σ : Fin u × PL p k s) (ℓ' : Line p (vdim p k s σ.2)) (t : ZMod p) :
    coefL ℓ' (fun x => Gdec l s hsk σ z x) t = unsc (p := p) l s z (Sum.inl (JL p k s hsk σ.2 ℓ', σ.1, t)) := by
  simp only [Gdec, WithLp.ofLp_toLp]
  exact coefL_synth _ _ (fun ℓ'' => unsc_sum_zero hz _ _) ℓ' t

lemma meanF_Gdec (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : FibE p k u g}
    (hz : z ∈ fibSec p k u g 𝓛 e) (σ : Fin u × PL p k s) :
    meanF (fun x => Gdec l s hsk σ z x) = triv p k l u g s σ.1 σ.2 (unsc l s z) := by
  simp only [Gdec, WithLp.ofLp_toLp]
  exact meanF_synth _ _ (fun ℓ'' => unsc_sum_zero hz _ _)

open Classical in
lemma Gdec_mem (hsk : s ≤ k) {𝓛 : Finset (Line p k)} {e : Bool} {z : FibE p k u g}
    (hz : z ∈ fibSec p k u g 𝓛 e) (σ : Fin u × PL p k s) :
    Gdec l s hsk σ z ∈ VS p _ (lineSet (univ.filter (fun ℓ' => JL p k s hsk σ.2 ℓ' ∈ 𝓛))
      (e && decide (isAtt p k l u g s σ.1 σ.2))) := by
  rw [mem_VS_iff]
  refine ⟨fun he => ?_, fun ℓ' hℓ' t => ?_⟩
  · rw [meanF_Gdec hsk hz]
    by_cases hA : isAtt p k l u g s σ.1 σ.2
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
theorem decomp (h : GoodL p k l u g s) {𝓛 : Finset (Line p k)} {e : Bool} {z : FibE p k u g}
    (hz : z ∈ fibSec p k u g 𝓛 e) :
    z = ∑ σ ∈ univ.filter (fun σ : Fin u × PL p k s => valid p k l u g s σ.1 σ.2),
      PhiL p k l u g s h.hsk σ (Gdec l s h.hsk σ z) := by
  classical
  have hpos := fibScale_pos' p k l u g s
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rcases y with ⟨ℓ, κ, t⟩ | m
  · obtain ⟨pc₀, hlab, hv₀, ℓ'₀, hJ⟩ := exists_JL h κ ℓ
    rw [Finset.sum_eq_single (κ, pc₀)]
    · subst hJ
      have hc := coefL_Gdec (l := l) h.hsk hz (κ, pc₀) ℓ'₀ t
      rw [PhiL_inl_JL h (κ, pc₀)]
      simp only at hc ⊢
      rw [hc, unsc_apply]
      rw [show fibScale' p k l u g s (Sum.inl (JL p k s h.hsk pc₀ ℓ'₀, κ, t)) =
        sLine p k l u g s κ pc₀ from by simp only [fibScale', hlab]]
      field_simp [(sLine_pos (p := p) (k := k) (l := l) (u := u) (g := g) (s := s) κ pc₀).ne']
    · intro σ hσ hne
      rw [mem_filter] at hσ
      apply PhiL_inl_zero h hσ.2 _ _ t
      by_contra hc
      push_neg at hc
      exact hne (Prod.ext hc.1.symm (hc.2.symm.trans hlab))
    · intro hn; exact absurd (by simp [hv₀]) hn
  · rw [Finset.sum_eq_single (attach p k l u g s m)]
    · rw [PhiL_inr, if_pos rfl, meanF_Gdec h.hsk hz, triv_eq_of_attach h, unsc_apply]
      simp only [fibScale']
      field_simp [(sTriv_pos (p := p) (k := k) (l := l) (s := s) (attach p k l u g s m).2).ne']
    · intro σ _ hne
      rw [PhiL_inr, if_neg (fun h' => hne h'.symm)]
    · intro hn; exact absurd (by simp [attach_valid h m]) hn

/-- lattice points give integer model functions -/
lemma Gdec_int (h : GoodL p k l u g s) {z : FibE p k u g}
    (hz : z ∈ fibLatG p k u g (fibLatQ' p k l u g s) (fibScale' p k l u g s))
    {σ : Fin u × PL p k s} (hσ : valid p k l u g s σ.1 σ.2) :
    ∀ y, ∃ m : ℤ, Gdec l s h.hsk σ z y = m := by
  obtain ⟨x, hx, hzx⟩ := mem_fibLatG.mp hz
  have hux : unsc (p := p) l s z = x := by
    ext y; rw [unsc_apply, hzx]; field_simp [(fibScale_pos' p k l u g s y).ne']
  intro y
  obtain ⟨m, hm⟩ := hx.2.2 σ.1 σ.2 hσ h.hsk y
  refine ⟨m, ?_⟩
  simp only [Gdec, WithLp.ofLp_toLp, synth, hux]
  exact hm

end SPAux
end SpherePack
