import SpherePack.SPAux27

/-!
# Proposition 5.3 (with the case `l = 1` from (5.4))
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

theorem lemma3A : ∃ (p₀ : ℕ) (Cerr : ℝ), 0 ≤ Cerr ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p → 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) → ∀ l u g s : ℕ, 1 ≤ l → 1 ≤ u →
    (l = 1 → g = 1 ∧ s = k) → (2 ≤ l → 2 ≤ s ∧ 2 * s ≤ k ∧ 1 ≤ g ∧
      (⌈(u * g : ℝ) / (p : ℝ) ^ (k - s)⌉₊ : ℝ) ≤ u) →
    (HfibG p k u g (fibLatQ' p k l u g s) (fibScale' p k l u g s) Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9A p k l u g s Cerr 𝓛 e ≤
      HfibG p k u g (fibLatQ' p k l u g s) (fibScale' p k l u g s) 𝓛 e := by
  obtain ⟨p₁, hp₁⟩ := lemma2_proof
  obtain ⟨p₂, hp₂⟩ := unsplit_bound2
  refine ⟨max (max p₁ p₂) 3, 4, by norm_num, ?_⟩
  intro p k _ hp hk hkp l u g s hl hu h1 h2
  have hpp₁ : p₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hpp₂ : p₂ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have h : GoodL p k l u g s := goodL_of hk hu hl h1 h2
  refine ⟨Hfib_univ h, fun 𝓛 e => ?_⟩
  obtain ⟨h4, h5⟩ := hp₁ p hpp₁ k hk hkp
  by_cases hl1 : l = 1
  · exact bound_l1 h4 h hl1 4 𝓛 e
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hk' : (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) :=
      hkp.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
    have hun := hp₂ p hpp₂ k hk hk'
    have hkL : 1 ≤ (k : ℝ) * Real.log p := by
      have hlog3 : 1 < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      have hlogp : Real.log 3 ≤ Real.log p :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp3)
      have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact bound_lge2 h5 hun h hl1 hkL 𝓛 e

end SPAux
end SpherePack
