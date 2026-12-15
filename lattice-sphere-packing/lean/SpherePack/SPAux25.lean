import SpherePack.SPAux24

/-!
# The fibre bound for `l = 1` ((5.4))
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

lemma Pcs_l1 (hl : l = 1) :
    Pcs p k l u g s = univ.image (fun κ : Fin u => (κ, (none : PL p k s))) := by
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
    (h : GoodL p k l u g s) (hl : l = 1) (Cerr : ℝ) (𝓛 : Finset (Line p k)) (e : Bool) :
    rhs9A p k l u g s Cerr 𝓛 e ≤ HfibG p k u g (fibLatQ' p k l u g s) (fibScale' p k l u g s) 𝓛 e := by
  have hg : g = 1 := by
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
      Hp p k l u g s h.hsk 𝓛 e (κ, none) := by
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
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun κ _ => hterm κ))
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [rhs9A, if_pos hl, hg]
  push_cast
  ring

end SPAux
end SpherePack
