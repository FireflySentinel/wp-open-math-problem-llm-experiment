import SpherePack.SPAux23

/-!
# Proposition 5.3 (assembly)
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

lemma goodL_of (hk : 16 ≤ k) (hu : 1 ≤ u) (hl : 1 ≤ l) (h1 : l = 1 → g = 1 ∧ s = k)
    (h2 : 2 ≤ l → 2 ≤ s ∧ 2 * s ≤ k ∧ 1 ≤ g ∧ (⌈(u * g : ℝ) / (p : ℝ) ^ (k - s)⌉₊ : ℝ) ≤ u) :
    GoodL p k l u g s := by
  refine ⟨hu, by omega, ?_⟩
  by_cases hl1 : l = 1
  · exact Or.inl ⟨hl1, h1 hl1⟩
  · obtain ⟨a, b, c, d⟩ := h2 (by omega)
    refine Or.inr ⟨hl1, a, b, c, ?_⟩
    simp only [hcp, if_neg hl1]; exact_mod_cast d

lemma card_Ag (v : ℕ) : ((univ : Finset (Ag p v)).card : ℝ) = (p : ℝ) ^ v := by
  simp [Fintype.card_fun, ZMod.card]

/-- every piece of the full section has section quantity zero -/
lemma Hp_univ (h : GoodL p k l u g s) {σ : Fin u × PL p k s} (hσ : valid p k l u g s σ.1 σ.2) :
    Hp p k l u g s h.hsk univ true σ = 0 := by
  classical
  have hv := vdim_pos h hσ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpv : (p : ℝ) ^ vdim p k s σ.2 - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) ^ vdim p k s σ.2 := one_lt_pow₀ hp1 (by omega); linarith
  by_cases hA : isAtt p k l u g s σ.1 σ.2
  · rw [Hp_eq_att h univ true hA, secLs_univ, lineSet_univ, Hlam]
    simp only [mem_univ, if_true, HR_univ hv, card_Ag]
    rw [div_self hpv]; ring
  · rw [Hp_eq_natt h univ true hA, secLs_univ, HR_nonzero hv, card_lineSet]
    simp only [Bool.false_eq_true, if_false, zero_add, card_univ]
    have := card_line_real (p := p) (vdim p k s σ.2)
    have hp1' : 1 ≤ p := hp.out.one_lt.le
    push_cast [Nat.cast_sub hp1']
    rw [this, div_self hpv]; ring

lemma Hfib_univ (h : GoodL p k l u g s) :
    HfibG p k u g (fibLatQ' p k l u g s) (fibScale' p k l u g s) univ true = 0 := by
  rw [Hfib_decomp h]
  exact Finset.sum_eq_zero (fun σ hσ => Hp_univ h (mem_Pcs.mp hσ))

end SPAux
end SpherePack
