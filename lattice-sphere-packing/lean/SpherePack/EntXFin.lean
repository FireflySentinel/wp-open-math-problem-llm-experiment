import SpherePack.EntXSum

/-!
# The block inequality (7.3) for one configuration
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

open SpherePack.EntAux

variable {c : Config} {m : Finset (Fin c.n) → ℝ} {z : ℕ → Fin c.n → ℝ} {δ β : ℕ → ℝ}
  {L Q Cerr ρ₂ ρ Amin : ℝ}

section
variable (hB : BlkHyp c m z δ β L Q Cerr ρ₂ ρ Amin)
include hB

lemma W_pos : 0 < ∑ J ∈ (univ : Finset (Fin c.n)).powerset, wI c m J :=
  Finset.sum_pos (fun J _ => wI_pos hB J) ⟨∅, Finset.empty_mem_powerset _⟩

lemma Phi_nonneg (S : Finset c.Comp) (I : Finset (Fin c.n)) : 0 ≤ Phi m δ L S I := by
  unfold Phi
  have := wI_pos hB I
  have := hB.δ_nonneg I.card (by have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this)
  have := hB.L_pos
  have : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hD : 0 ≤ Dl S I := St.Dl_nonneg (LnC c) S I
  positivity

lemma Phi_empty (S : Finset c.Comp) : Phi m δ L S ∅ = 0 := by simp [Phi]

/-- the per-state transfer bound, from `L ∑_{j ∈ I} z_{l,j} ≥ A_I + δ_l l L` (proof of Proposition 7.2, by (7.6)) -/
lemma gamma (S : Finset c.Comp) (I : Finset (Fin c.n)) :
    3 / 4 * Phi m δ L S I ≤
      wI c m I * L * ((∑ j ∈ I, z I.card j) * St.dP (LnC c) S I +
          I.card * δ I.card * St.dM (LnC c) S I) -
        wI c m I * (St.dM (LnC c) S I + Real.log ((∑ J ∈ (univ : Finset (Fin c.n)).powerset,
          wI c m J) / wI c m I) * St.dP (LnC c) S I) := by
  have hdP0 := St.dP_nonneg (LnC c) S I
  have hdM0 := St.dM_nonneg (LnC c) S I
  have hsum := St.dP_add_dM (LnC c) S I
  by_cases h0 : I = ∅
  · subst h0
    have h1 : St.dP (LnC c) S ∅ = 0 := St.dP_empty (LnC c) S
    have h2 : St.dM (LnC c) S ∅ = 0 := St.dM_empty (LnC c) S
    simp [Phi, h1, h2]
  set W := ∑ J ∈ (univ : Finset (Fin c.n)).powerset, wI c m J with hWdef
  have hw := wI_pos hB I
  have hW := sum_W hB
  have hWp := W_pos hB
  have hlog : Real.log (W / wI c m I) ≤ Real.log (2 * wI c m ∅ / wI c m I) :=
    Real.log_le_log (div_pos hWp hw) (div_le_div_of_nonneg_right hW hw.le)
  have hPhi : Phi m δ L S I = δ I.card * I.card * L * wI c m I *
      (St.dP (LnC c) S I + St.dM (LnC c) S I) := by
    unfold Phi Dl; rw [hsum]
  have hcn : I.card ≤ c.n := by
    have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
  have hc1 : 1 ≤ I.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
  -- the key: L ∑ z ≥ log(W/w) + δ |I| L
  have key : Real.log (W / wI c m I) + δ I.card * I.card * L ≤ L * ∑ j ∈ I, z I.card j := by
    by_cases h1 : I.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h1
      have hs := wI_single hB j
      have e : 2 * wI c m ∅ / wI c m {j} = 2 * Aj c j := by
        rw [← hs]; field_simp [(wI_pos hB {j}).ne']
      rw [e] at hlog
      have := hB.z15a j
      simp only [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, mul_one] at this ⊢
      linarith
    · have h2 : 2 ≤ I.card := by omega
      have e : 2 * wI c m ∅ / wI c m I = 2 * m ∅ * (∏ j ∈ I, Aj c j) / m I := by
        unfold wI
        have hp := Finset.prod_sdiff (f := fun j => Aj c j) (Finset.subset_univ I)
        rw [Finset.sdiff_empty, ← hp]
        have := hB.m_pos I
        have := prodA_pos c I
        field_simp
      rw [e] at hlog
      have := hB.z15b I h2
      linarith
  have hδL := hB.δL I.card hc1 hcn
  have k1 := mul_le_mul_of_nonneg_left key (mul_nonneg hw.le hdP0)
  have k2 : 0 ≤ wI c m I * St.dM (LnC c) S I * (δ I.card * I.card * L / 4 - 1) :=
    mul_nonneg (mul_nonneg hw.le hdM0) (by linarith)
  have k3 : 0 ≤ wI c m I * St.dP (LnC c) S I * (δ I.card * I.card * L) :=
    mul_nonneg (mul_nonneg hw.le hdP0) (by linarith)
  rw [hPhi]
  nlinarith [k1, k2, k3]

/-- the loss in the transfer term -/
lemma sum_P3 (S : Finset c.Comp) :
    ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
        wI c m I * L * ((z I.card j + δ I.card) * Dl S (I.erase j)) ≤
      1 / 4 * ∑ J ∈ (univ : Finset (Fin c.n)).powerset, Phi m δ L S J := by
  refine (le_of_eq (St.reindex (fun I j => wI c m I * L *
    ((z I.card j + δ I.card) * Dl S (I.erase j))))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun J _ => ?_)
  by_cases hJ : J = ∅
  · subst hJ
    rw [Phi_empty hB, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero (fun j _ => ?_))
    simp [Dl_empty S]
  have hn : 1 ≤ c.n := by
    obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.2 hJ
    exact Nat.one_le_iff_ne_zero.2 (fun h => (Fin.elim0 (h ▸ i)))
  have hD0 : 0 ≤ Dl S J := St.Dl_nonneg (LnC c) S J
  have hw := wI_pos hB J
  have hL := hB.L_pos
  have hc1 : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ)
  set X := δ J.card * J.card * L * wI c m J * Dl S J / (4 * c.n) with hX
  have hterm : ∀ j ∈ univ \ J, wI c m (insert j J) * L *
      ((z (insert j J).card j + δ (insert j J).card) * Dl S ((insert j J).erase j)) ≤ X := by
    intro j hj
    have hjJ := (Finset.mem_sdiff.1 hj).2
    rw [Finset.erase_insert hjJ, Finset.card_insert_of_notMem hjJ]
    have hwi := wI_insert_le hB J hJ j hjJ
    have hcn : J.card + 1 ≤ c.n := by
      have := Finset.card_le_univ (insert j J)
      rwa [Fintype.card_fin, Finset.card_insert_of_notMem hjJ] at this
    have hzδ : 0 ≤ z (J.card + 1) j + δ (J.card + 1) :=
      add_nonneg (hB.z_nonneg _ (by omega) hcn _) (hB.δ_nonneg _ hcn)
    have hloss : (if J.card = 1 then ρ₂ else ρ) * L * (z (J.card + 1) j + δ (J.card + 1)) ≤
        δ J.card * J.card * L / (4 * c.n) := by
      split_ifs with h1
      · rw [h1]; have := hB.lossT2 j; simpa using this
      · have h2 : 2 ≤ J.card := by omega
        have := hB.lossT (J.card + 1) (by omega) hcn j
        simpa using this
    have hr : 0 ≤ (if J.card = 1 then ρ₂ else ρ) := by
      split_ifs; exact hB.ρ₂_nonneg; exact hB.ρ_nonneg
    have h1 : wI c m (insert j J) * L * ((z (J.card + 1) j + δ (J.card + 1)) * Dl S J) ≤
        (if J.card = 1 then ρ₂ else ρ) * wI c m J * L *
          ((z (J.card + 1) j + δ (J.card + 1)) * Dl S J) := by
      have := mul_le_mul_of_nonneg_right hwi (mul_nonneg hL.le (mul_nonneg hzδ hD0))
      linarith
    have h2 := mul_le_mul_of_nonneg_right hloss (mul_nonneg hw.le hD0)
    rw [hX]
    have e : δ J.card * J.card * L * wI c m J * Dl S J / (4 * c.n) =
        δ J.card * J.card * L / (4 * c.n) * (wI c m J * Dl S J) := by ring
    rw [e]
    nlinarith [h1, h2]
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc : ((univ \ J).card : ℝ) ≤ c.n := by
    have := Finset.card_le_univ (univ \ J); rw [Fintype.card_fin] at this; exact_mod_cast this
  have hX0 : 0 ≤ X := by
    rw [hX]; have := hB.δ_nonneg J.card (by have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this); positivity
  have h3 := mul_le_mul_of_nonneg_right hc hX0
  have e2 : (c.n : ℝ) * X = 1 / 4 * Phi m δ L S J := by
    rw [hX]; unfold Phi
    have : (c.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : c.n ≠ 0)
    field_simp
  linarith

end

end SpherePack.X.EntXAux
