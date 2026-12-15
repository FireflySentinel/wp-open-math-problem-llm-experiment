import SpherePack.SPXFAux26

/-!
# The fibre bound for `l = 1` ((5.4))
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma Pcs_l1 (hl : l = 1) :
    Pcs p k l u nt s = univ.image (fun κ : Fin u => (κ, (none : PL p k s))) := by
  ext ⟨κ, pc⟩
  rw [mem_Pcs, valid_l1 hl]
  simp [eq_comm]

theorem bound_l1
    (h4 : ∀ S : Finset (Ag p k), IsLineUnion p k S →
      let e : ℝ := if (0 : Ag p k) ∈ S then 1 else 0
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := (S.card - e) / A
      A * (t * Real.log (1 / t)) +
          Real.log p * ((k + 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
        Hlam p k (k - 1 / 2) S)
    (h : GoodL p k l u nt s) (hl : l = 1) (L z : ℝ) (hL0 : 0 ≤ L) (hLp : L ≤ Real.log p)
    (hz : z * L ≤ (k + 1 / 4) * Real.log p) (𝓛 : Finset (Line p k)) (e : Bool) :
    (u : ℝ) * ((p : ℝ) ^ k - 1) * (((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) *
        Real.log (1 / ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)))) +
      (nt : ℝ) * L * (z * (if e = true then (1 : ℝ) else 0) *
          (1 - (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) +
        1 / 8 * (1 - (if e = true then (1 : ℝ) else 0)) * ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ))) +
      1 / 8 * u * L * ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) *
        (1 - (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) ≤
    HfibG p k u nt (fibLatQ' p k l u nt s) (fibScale' p k l u nt s η) 𝓛 e := by
  have hg : nt = u := by
    obtain ⟨_, _, ⟨_, hg, _⟩ | ⟨hl', _⟩⟩ := h
    · exact hg
    · exact absurd hl hl'
  have hk1 : 1 ≤ k := by obtain ⟨_, hk, _⟩ := h; omega
  have hterm : ∀ κ : Fin u,
      ((p : ℝ) ^ k - 1) * (((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) *
        Real.log (1 / ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)))) +
      Real.log p * ((k + 1 / 4) * (if e = true then (1 : ℝ) else 0) *
          (1 - (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) +
        1 / 4 * (1 - (if e = true then (1 : ℝ) else 0)) * ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) +
        1 / 8 * ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) *
          (1 - (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ))) ≤
      Hp p k l u nt s η h.hsk 𝓛 e (κ, none) := by
    intro κ
    rw [Hp_eq_att h 𝓛 e (isAtt_none_l1 h hl κ), lamL_l1 hl]
    let 𝓛' : Finset (Line p k) := secLs h 𝓛 (κ, none)
    have hc : 𝓛'.card = 𝓛.card := card_secLs_none h 𝓛 κ
    show _ ≤ Hlam p k ((k : ℝ) - 1 / 2) (lineSet 𝓛' e)
    have h4' := h4 (lineSet 𝓛' e) (lineSet_isLineUnion _ _)
    simp only [zero_mem_lineSet] at h4'
    have ht' : (((lineSet 𝓛' e).card : ℝ) - (if e = true then 1 else 0)) /
        ((p : ℝ) ^ k - 1) = (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ) := by
      rw [t_eq k hk1 𝓛' e, hc]
    rw [ht'] at h4'
    exact h4'
  rw [Hfib_decomp h, Pcs_l1 hl, Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
  refine le_trans ?_ (Finset.sum_le_sum (fun κ _ => hterm κ))
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hg]
  set N : ℝ := (Fintype.card (Line p k) : ℝ) with hN
  set t : ℝ := (𝓛.card : ℝ) / N with ht
  set ee : ℝ := if e = true then 1 else 0 with hee
  have hNpos : 0 < N := card_line_pos (p := p) k hk1
  have hmN : (𝓛.card : ℝ) ≤ N := by rw [hN]; exact_mod_cast card_le_univ 𝓛
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hNpos]; exact hmN
  have hee0 : 0 ≤ ee := by rw [hee]; split_ifs <;> norm_num
  have hee1 : ee ≤ 1 := by rw [hee]; split_ifs <;> norm_num
  have a1 : z * L * (ee * (1 - t)) ≤ (k + 1 / 4) * Real.log p * (ee * (1 - t)) :=
    mul_le_mul_of_nonneg_right hz (mul_nonneg hee0 (by linarith))
  have a2 : L * ((1 - ee) * t) ≤ Real.log p * ((1 - ee) * t) :=
    mul_le_mul_of_nonneg_right hLp (mul_nonneg (by linarith) ht0)
  have a2' : 0 ≤ L * ((1 - ee) * t) := mul_nonneg hL0 (mul_nonneg (by linarith) ht0)
  have a3 : L * (t * (1 - t)) ≤ Real.log p * (t * (1 - t)) :=
    mul_le_mul_of_nonneg_right hLp (mul_nonneg ht0 (by linarith))
  have hD : 0 ≤ ((k + 1 / 4) * Real.log p * (ee * (1 - t)) - z * L * (ee * (1 - t))) +
      (1 / 4 * (Real.log p * ((1 - ee) * t)) - 1 / 8 * (L * ((1 - ee) * t))) +
      1 / 8 * (Real.log p * (t * (1 - t)) - L * (t * (1 - t))) := by linarith
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  nlinarith [mul_nonneg hu0 hD]

end SPXFAux
end SpherePack
