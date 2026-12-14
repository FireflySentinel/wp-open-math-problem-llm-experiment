import SpherePack.SPXBase

/-!
# Auxiliary lemmas for the assembly `SPX` of Lemma 3 (§2.4 of the proof with explicit constants)
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXAsm
open SPX

/-- the right-hand side of (9) decreases in the error constant -/
lemma rhs9_anti (p k : ℕ) [Fact p.Prime] (u v : ℕ) (fp : FibPar) (β C C' : ℝ) (hC : C ≤ C')
    (hβ : fp.l ≠ 1 → 0 ≤ β) (hL : 0 ≤ fp.L) (𝓛 : Finset (Line p k)) (e : Bool) :
    rhs9 p k u v fp β C' 𝓛 e ≤ rhs9 p k u v fp β C 𝓛 e := by
  simp only [rhs9]
  by_cases hl : fp.l = 1
  · simp only [hl, ↓reduceIte, le_refl]
  · simp only [hl, ↓reduceIte]
    have hcard : (𝓛.card : ℝ) ≤ Fintype.card (Line p k) := by
      exact_mod_cast Finset.card_le_univ 𝓛
    have hpos : (0 : ℝ) ≤ Fintype.card (Line p k) := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ 𝓛.card / Fintype.card (Line p k) := div_nonneg (Nat.cast_nonneg _) hpos
    have ht1 : (𝓛.card : ℝ) / Fintype.card (Line p k) ≤ 1 := div_le_one_of_le₀ hcard hpos
    have hm : 0 ≤ min ((𝓛.card : ℝ) / Fintype.card (Line p k))
        (1 - (𝓛.card : ℝ) / Fintype.card (Line p k)) := le_min ht0 (by linarith)
    have hA : (0 : ℝ) ≤ (p : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) ^ k :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
      linarith
    have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    have hX : 0 ≤ β * u * ((p : ℝ) ^ k - 1) * fp.L *
        min ((𝓛.card : ℝ) / Fintype.card (Line p k))
          (1 - (𝓛.card : ℝ) / Fintype.card (Line p k)) := by
      have := hβ hl
      positivity
    have h2 := mul_le_mul_of_nonneg_right hC hX
    nlinarith

end SPXAsm
end SpherePack
