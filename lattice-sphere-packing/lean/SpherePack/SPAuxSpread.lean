import Mathlib

/-!
# A spread set over `ZMod p` (used for the partial spread in the proof of Proposition 5.3)

For `s ≤ n`, `n ≥ 1`, there are `p^n` linear maps `φ_c : 𝔽_p^s → 𝔽_p^n` whose pairwise differences are
injective (e.g. `y ↦ c · i(y)` in `𝔽_{p^n}` for a linear injection `i : 𝔽_p^s → 𝔽_{p^n}`).
-/

namespace SpherePack
namespace SPAux

theorem exists_spread (p : ℕ) [Fact p.Prime] (s n : ℕ) (hs : s ≤ n) (hn : 1 ≤ n) :
    ∃ φ : Fin (p ^ n) → (Fin s → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p),
      ∀ c c' : Fin (p ^ n), c ≠ c' → Function.Injective (φ c - φ c') := by
  have hn0 : n ≠ 0 := by omega
  -- a linear isomorphism `𝔽_{p^n} ≃ 𝔽_p^n`
  let e : GaloisField p n ≃ₗ[ZMod p] (Fin n → ZMod p) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank p hn0, Module.finrank_fin_fun])
  -- an enumeration of `𝔽_{p^n}`
  let σ : Fin (p ^ n) ≃ GaloisField p n :=
    ((Finite.equivFin (GaloisField p n)).trans (finCongr (GaloisField.card p n hn0))).symm
  -- the linear injection `𝔽_p^s → 𝔽_p^n` (extension by zero)
  let j : (Fin s → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun y k => if h : (k : ℕ) < s then y ⟨k, h⟩ else 0
      map_add' := by
        intro y y'
        funext k
        by_cases h : (k : ℕ) < s <;> simp [h]
      map_smul' := by
        intro r y
        funext k
        by_cases h : (k : ℕ) < s <;> simp [h] }
  have hj : Function.Injective j := by
    intro y y' hyy
    funext i
    simpa [j] using congrFun hyy (Fin.castLE hs i)
  refine ⟨fun c => e.toLinearMap ∘ₗ LinearMap.mulLeft (ZMod p) (σ c) ∘ₗ e.symm.toLinearMap ∘ₗ j,
    fun c c' hcc' => ?_⟩
  have hσ : σ c - σ c' ≠ 0 := sub_ne_zero.2 (σ.injective.ne hcc')
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearEquiv.coe_coe] at hy
  rw [← map_sub, ← sub_mul, LinearEquiv.map_eq_zero_iff, mul_eq_zero,
    LinearEquiv.map_eq_zero_iff] at hy
  rcases hy with h | h
  · exact absurd h hσ
  · exact hj (h.trans (map_zero j).symm)

end SPAux
end SpherePack
