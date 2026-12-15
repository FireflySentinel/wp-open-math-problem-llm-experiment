import SpherePack.EntXFin

/-!
# The block inequality (7.3) for one configuration: the error term and the assembly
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

lemma card_compl_le (J : Finset (Fin c.n)) : ((univ \ J).card : ℝ) ≤ c.n := by
  have := Finset.card_le_univ (univ \ J); rw [Fintype.card_fin] at this; exact_mod_cast this

lemma card_lt_of_compl (J : Finset (Fin c.n)) (h : (univ \ J).card ≠ 0) : J.card + 1 ≤ c.n := by
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  have hjJ := (Finset.mem_sdiff.1 hj).2
  have := Finset.card_le_univ (insert j J)
  rwa [Fintype.card_fin, Finset.card_insert_of_notMem hjJ] at this

/-- the error weights of the non-empty states -/
lemma sum_err :
    ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
        ((univ \ J).card : ℝ) * Cerr * β (J.card + 1) * wI c m J ≤
      Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) * wI c m ∅ / Amin := by
  have hle : ∀ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      ((univ \ J).card : ℝ) * Cerr * β (J.card + 1) * wI c m J ≤
        Cerr * ((if J.card = 1 then β 2 * c.n * wI c m J else 0) +
          (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0)) := by
    intro J hJ
    have hJ0 : J ≠ ∅ := Finset.ne_of_mem_erase hJ
    have hw := (wI_pos hB J).le
    have hC := hB.Cerr_nonneg
    have hcc := card_compl_le hB J
    by_cases hz : (univ \ J).card = 0
    · rw [hz, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
      have h1 : 0 ≤ (if J.card = 1 then β 2 * c.n * wI c m J else 0) := by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hB.β2_nonneg) (Nat.cast_nonneg _)) hw
        · exact le_rfl
      have h2 : 0 ≤ (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0) := by
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) hw
        · exact le_rfl
      nlinarith
    have hcn := card_lt_of_compl hB J hz
    have hb0 := hB.β_nonneg (J.card + 1)
      (by have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ0); omega) hcn
    have h0 : ((univ \ J).card : ℝ) * Cerr * β (J.card + 1) * wI c m J ≤
        c.n * Cerr * β (J.card + 1) * wI c m J := by
      have := mul_le_mul_of_nonneg_right hcc (mul_nonneg (mul_nonneg hC hb0) hw)
      linarith
    refine h0.trans ?_
    by_cases h1 : J.card = 1
    · have hb2 : β (J.card + 1) = β 2 := by rw [h1]
      rw [hb2]; simp only [h1, ↓reduceIte]
      have : (2 : ℕ) ≤ 1 → False := by omega
      simp only [show ¬ (2 ≤ 1) from by omega, ↓reduceIte, add_zero]
      nlinarith [hB.β2_nonneg]
    · have h2 : 2 ≤ J.card := by
        have : J.card ≠ 0 := fun h => hJ0 (Finset.card_eq_zero.1 h); omega
      simp only [h1, ↓reduceIte, h2, zero_add]
      have := hB.βl (J.card + 1) (by omega) hcn
      simp only [Nat.add_sub_cancel] at this
      have h3 := mul_le_mul_of_nonneg_left this (mul_nonneg hC hw)
      nlinarith
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hsub1 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      (if J.card = 1 then β 2 * c.n * wI c m J else 0) ≤
      β 2 * c.n * ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if J.card = 1 then wI c m J else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_ |>.trans
      (le_of_eq (Finset.sum_congr rfl (fun J _ => by split_ifs <;> ring)))
    intro J _ _
    split_ifs
    · exact mul_nonneg (mul_nonneg (hB.β2_nonneg) (Nat.cast_nonneg _)) (wI_pos hB J).le
    · exact le_rfl
  have hsub2 : ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0) ≤
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset, (if 2 ≤ J.card then (J.card : ℝ) * wI c m J else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
    intro J _ _
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (wI_pos hB J).le
    · exact le_rfl
  have h1 := sum_card1 hB
  have h2 := sum_card2 hB
  have hb2 : 0 ≤ β 2 * c.n := mul_nonneg (hB.β2_nonneg) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h1 hb2
  have e : Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) * wI c m ∅ / Amin =
      Cerr * (β 2 * c.n * (c.n * wI c m ∅ / Amin) + 3 * c.n ^ 2 * ρ₂ * wI c m ∅ / Amin) := by
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hB.Cerr_nonneg

/-- the remainder terms of (4.4), summed -/
lemma sum_P4 (S : Finset c.Comp) :
    L / (16 * Q) * wI c m ∅ * (th S ∅ * (1 - th S ∅)) -
        1 / 8 * ∑ J ∈ (univ : Finset (Fin c.n)).powerset, Phi m δ L S J ≤
      ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I, P4 m β L Cerr S I j := by
  rw [St.reindex (P4 m β L Cerr S), ← Finset.add_sum_erase _
    (fun J => ∑ j ∈ univ \ J, P4 m β L Cerr S (insert j J) j) (Finset.empty_mem_powerset univ)]
  set A0 := th S ∅ * (1 - th S ∅) with hA0
  have ha0 := St.θ_nonneg (LnC c) S ∅
  have ha1 := St.θ_le_one (LnC c) S ∅
  have hA0n : 0 ≤ A0 := mul_nonneg ha0 (by linarith)
  have hL := hB.L_pos
  have hQ : 0 < Q := lt_of_lt_of_le hL hB.L_le_Q
  have hw0 := wI_pos hB ∅
  -- the empty state: the variance term
  have hE : L / (8 * Q) * wI c m ∅ * A0 ≤
      ∑ j ∈ univ \ (∅ : Finset (Fin c.n)), P4 m β L Cerr S (insert j ∅) j := by
    have hterm : ∀ j ∈ univ \ (∅ : Finset (Fin c.n)), L / (8 * Q) * wI c m ∅ *
        St.EI (LnC c) ∅ (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x)) ≤
        P4 m β L Cerr S (insert j ∅) j := by
      intro j _
      have hj1 : (insert j (∅ : Finset (Fin c.n))).card = 1 := by simp
      unfold P4
      rw [if_pos hj1]
      have hEI : St.EI (LnC c) (insert j ∅) (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x)) =
          St.EI (LnC c) ∅ (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x)) :=
        St.EI_insert (LnC c) ∅ j _ (fun x v => by simp only [St.tj_update])
      rw [hEI]
      have hX : 0 ≤ St.EI (LnC c) ∅ (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x)) :=
        St.EI_nonneg (LnC c) ∅ (fun x => mul_nonneg (St.tj_nonneg (LnC c) S j x)
          (by linarith [St.tj_le_one (LnC c) S j x]))
      have he : (insert j (∅ : Finset (Fin c.n))).erase j = ∅ := by simp
      rw [he]
      have hs := wI_single hB j
      have hwj : (∏ i ∈ univ \ insert j (∅ : Finset (Fin c.n)), Aj c i) * m ∅ = wI c m {j} := by
        unfold wI; rw [hB.m_single j]; simp only [Finset.insert_empty]; ring
      have hAQ := hB.A_le j
      have hAp := Aj_pos c j
      have hwj0 := (wI_pos hB {j}).le
      -- w∅/Q ≤ w{j}
      have h1 : wI c m ∅ / Q ≤ wI c m {j} := by
        rw [div_le_iff₀ hQ, ← hs]; exact mul_le_mul_of_nonneg_left hAQ hwj0
      have e1 : (∏ i ∈ univ \ insert j (∅ : Finset (Fin c.n)), Aj c i) * (1 / 8 * m ∅ * L) *
          St.EI (LnC c) ∅ (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x)) =
          L / 8 * wI c m {j} *
            St.EI (LnC c) ∅ (fun x => St.tj (LnC c) S j x * (1 - St.tj (LnC c) S j x)) := by
        rw [← hwj]; ring
      rw [e1]
      have e2 : L / (8 * Q) * wI c m ∅ = L / 8 * (wI c m ∅ / Q) := by field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) hX
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [← Finset.mul_sum, Finset.sdiff_empty]
    have hv := St.var_empty (LnC c) S
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  -- the non-empty states
  have hN : ∀ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      -(1 / 8 * Phi m δ L S J) - 2 * A0 * L * (((univ \ J).card : ℝ) * Cerr * β (J.card + 1) * wI c m J)
        ≤ ∑ j ∈ univ \ J, P4 m β L Cerr S (insert j J) j := by
    intro J hJ
    have hJ0 : J ≠ ∅ := Finset.ne_of_mem_erase hJ
    have e : ∀ j ∈ univ \ J, P4 m β L Cerr S (insert j J) j =
        -(Cerr * β (J.card + 1) * L * wI c m J * (Dl S J + 2 * A0)) := by
      intro j hj
      have hjJ := (Finset.mem_sdiff.1 hj).2
      have hc : (insert j J).card = J.card + 1 := Finset.card_insert_of_notMem hjJ
      have hc1 : (insert j J).card ≠ 1 := by
        rw [hc]; have : J.card ≠ 0 := fun h => hJ0 (Finset.card_eq_zero.1 h); omega
      unfold P4
      rw [if_neg hc1, Finset.erase_insert hjJ, hc, hA0]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    have hD0 : 0 ≤ Dl S J := St.Dl_nonneg (LnC c) S J
    have hw := (wI_pos hB J).le
    have hC := hB.Cerr_nonneg
    by_cases hz : (univ \ J).card = 0
    · rw [hz]; simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero]
      linarith [Phi_nonneg hB S J]
    have hcn := card_lt_of_compl hB J hz
    have hb0 := hB.β_nonneg (J.card + 1)
      (by have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ0); omega) hcn
    have hc1 : 1 ≤ J.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ0)
    have hl := hB.lossE1 (J.card + 1) (by omega) hcn
    simp only [Nat.add_sub_cancel] at hl
    have hcc := card_compl_le hB J
    -- card(univ \ J) Cerr β ≤ n Cerr β ≤ δ |J| |J| / 8
    have h1 : ((univ \ J).card : ℝ) * (Cerr * β (J.card + 1)) ≤ δ J.card * J.card / 8 := by
      have := mul_le_mul_of_nonneg_right hcc (mul_nonneg hC hb0)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hL.le hw) hD0)
    unfold Phi
    nlinarith [h2]
  have hsumN := Finset.sum_le_sum hN
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumN
  have herr := sum_err hB
  have hE2 := hB.E2
  have hPhi_le : ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅, Phi m δ L S J ≤
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset, Phi m δ L S J :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun J _ _ => Phi_nonneg hB S J)
  -- 2 A0 L · (error weights) ≤ A0 L w∅/(16 Q)
  have hAm := hB.Amin_pos
  have h3 : 2 * A0 * L * (Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) * wI c m ∅ / Amin) ≤
      L / (16 * Q) * wI c m ∅ * A0 := by
    have e : 2 * A0 * L * (Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) * wI c m ∅ / Amin) =
        (A0 * L * wI c m ∅) * (2 * Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) / Amin) := by ring
    rw [e]
    have e2 : L / (16 * Q) * wI c m ∅ * A0 = (A0 * L * wI c m ∅) * (1 / (16 * Q)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hE2 (by positivity)
  have h4 : 2 * A0 * L * ∑ J ∈ (univ : Finset (Fin c.n)).powerset.erase ∅,
      ((univ \ J).card : ℝ) * Cerr * β (J.card + 1) * wI c m J ≤
      2 * A0 * L * (Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) * wI c m ∅ / Amin) :=
    mul_le_mul_of_nonneg_left herr (by positivity)
  have e8 : L / (8 * Q) * wI c m ∅ * A0 = 2 * (L / (16 * Q) * wI c m ∅ * A0) := by ring
  have hP0 := Phi_empty hB S (m := m)
  rw [← Finset.add_sum_erase _ (fun J => Phi m δ L S J) (Finset.empty_mem_powerset univ)] at hPhi_le ⊢
  linarith

/-- the last step: `min(C, W - C)` against the gains -/
lemma final_bound (S : Finset c.Comp) :
    1 / 64 * L / Q * min (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I)
        ((∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I) -
          ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) ≤
      3 / 8 * ∑ J ∈ (univ : Finset (Fin c.n)).powerset, Phi m δ L S J +
        L / (16 * Q) * wI c m ∅ * (th S ∅ * (1 - th S ∅)) := by
  set W := ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I with hW
  set C := ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I with hC
  set a := th S ∅ with ha
  have hWp : 0 < W := W_pos hB
  have hW2 : W ≤ 2 * wI c m ∅ := sum_W hB
  have ha0 := St.θ_nonneg (LnC c) S ∅
  have ha1 := St.θ_le_one (LnC c) S ∅
  have hL := hB.L_pos
  have hQ : 0 < Q := lt_of_lt_of_le hL hB.L_le_Q
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun I _ => mul_nonneg (wI_pos hB I).le
    (St.θ_nonneg (LnC c) S I))
  have hCW : C ≤ W := Finset.sum_le_sum (fun I _ => by
    have := St.θ_le_one (LnC c) S I; have := (wI_pos hB I).le; nlinarith)
  set θb := C / W with hθb
  have hθb0 : 0 ≤ θb := div_nonneg hC0 hWp.le
  have hθb1 : θb ≤ 1 := (div_le_one hWp).2 hCW
  have hfa := final_aux θb a hθb0 hθb1 ha0 ha1
  have hmin : min C (W - C) = W * min θb (1 - θb) := by
    rw [mul_min_of_nonneg _ _ hWp.le, hθb]
    congr 1
    · field_simp
    · field_simp
  have habs : W * |θb - a| ≤ ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * Dl S I := by
    have e1 : W * (θb - a) = C - W * a := by rw [hθb]; field_simp
    have e2 : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * (th S I - a) = C - W * a := by
      rw [hC, hW, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun I _ => by ring)
    have e : W * |θb - a| = |∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * (th S I - a)| := by
      rw [e2, ← e1, abs_mul, abs_of_pos hWp]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun I _ => ?_))
    rw [abs_mul, abs_of_pos (wI_pos hB I)]
    exact mul_le_mul_of_nonneg_left (St.abs_θ_sub_le_Dl (LnC c) S I) (wI_pos hB I).le
  have hm1 : min C (W - C) ≤ 4 * wI c m ∅ * (a * (1 - a)) +
      2 * ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * Dl S I := by
    rw [hmin]
    have h1 := mul_le_mul_of_nonneg_left hfa hWp.le
    have hA0 : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hW2 hA0
    nlinarith
  have hper : ∀ I ∈ (univ : Finset (Fin c.n)).powerset,
      L / (32 * Q) * (wI c m I * Dl S I) ≤ 3 / 8 * Phi m δ L S I := by
    intro I _
    have hw := (wI_pos hB I).le
    have hD : 0 ≤ Dl S I := St.Dl_nonneg (LnC c) S I
    by_cases h0 : I = ∅
    · subst h0; simp [Phi, Dl_empty S]
    have hc1 : 1 ≤ I.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
    have hcn : I.card ≤ c.n := by
      have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
    have hδL := hB.δL I.card hc1 hcn
    have hLQ : L / (32 * Q) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hB.L_le_Q]
    have hwD : 0 ≤ wI c m I * Dl S I := mul_nonneg hw hD
    unfold Phi
    have : δ I.card * I.card * L * wI c m I * Dl S I = (δ I.card * I.card * L) * (wI c m I * Dl S I) :=
      by ring
    rw [this]
    nlinarith
  have hs := Finset.sum_le_sum hper
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 1 / 64 * L / Q by positivity)
  have e : 1 / 64 * L / Q * (4 * wI c m ∅ * (a * (1 - a)) +
      2 * ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * Dl S I) =
      L / (16 * Q) * wI c m ∅ * (a * (1 - a)) +
        L / (32 * Q) * ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * Dl S I := by
    field_simp; ring
  rw [e] at hm2
  linarith

end

end SpherePack.X.EntXAux

namespace SpherePack.X.EntXAux

open SpherePack.EntAux

variable {c : Config} {m : Finset (Fin c.n) → ℝ} {z : ℕ → Fin c.n → ℝ} {δ β : ℕ → ℝ}
  {L Q Cerr ρ₂ ρ Amin : ℝ}

/-- (7.3) for one configuration -/
theorem block (hB : BlkHyp c m z δ β L Q Cerr ρ₂ ρ Amin)
    (Hs : (j : Fin c.n) → Finset (Fin c.n) → Finset (Line (c.p j) (c.k j)) → Bool → ℝ)
    (hHs : ∀ j I 𝓛 e, j ∈ I → Rfib c m z δ β L Cerr j I 𝓛 e ≤ Hs j I 𝓛 e) (S : Finset c.Comp) :
    (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) *
        Real.log ((∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I) /
          ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) +
      1 / 64 * L / Q * min (∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I)
        ((∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I) -
          ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * th S I) ≤
      c.fiberSum Hs S := by
  rw [fiberSum_eq]
  have hfl : ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
      (wI c m (I.erase j) * St.EI (LnC c) I (fun x => negMulLog (St.tj (LnC c) S j x)) +
        (wI c m I * L * (z I.card j * St.dP (LnC c) S I + δ I.card * St.dM (LnC c) S I) -
          wI c m I * L * ((z I.card j + δ I.card) * Dl S (I.erase j))) +
        P4 m β L Cerr S I j) ≤
      ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I, (∏ i ∈ univ \ I, Aj c i) *
        St.EI (LnC c) I (fun x =>
          Hs j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) := by
    refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun j hj => ?_))
    refine (fibre_lower hB S I j hj).trans ?_
    exact mul_le_mul_of_nonneg_left (St.EI_mono (LnC c) I (fun x _ => hHs j I _ _ hj))
      (prodA_pos c I).le
  refine le_trans ?_ hfl
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_P1]
  have hT2 : ∀ I ∈ (univ : Finset (Fin c.n)).powerset,
      ∑ j ∈ I, wI c m I * L * (z I.card j * St.dP (LnC c) S I + δ I.card * St.dM (LnC c) S I) =
        wI c m I * L * ((∑ j ∈ I, z I.card j) * St.dP (LnC c) S I +
          I.card * δ I.card * St.dM (LnC c) S I) := by
    intro I _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hT2]
  have h4 := St.lemma4 (LnC c) (wI c m) (wI_pos hB) S
  have hg := Finset.sum_le_sum (fun I (_ : I ∈ (univ : Finset (Fin c.n)).powerset) => gamma hB S I)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hg
  have h3 := sum_P3 hB S
  have hp4 := sum_P4 hB S
  have hfin := final_bound hB S
  linarith
end SpherePack.X.EntXAux
