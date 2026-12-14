import SpherePack.Setup

/-!
# Number of lines: (number of canonical vectors) * (p - 1) = p^k - 1
-/

open Finset

noncomputable section
namespace SpherePack
namespace EntAux

lemma card_line_mul (p k : ℕ) [Fact p.Prime] :
    Fintype.card (Line p k) * (p - 1) = p ^ k - 1 := by
  classical
  let f : (ZMod p)ˣ × Line p k → {v : Fin k → ZMod p // v ≠ 0} := fun q =>
    ⟨fun i => (q.1 : ZMod p) * q.2.1 i, by
      obtain ⟨i, hi, _⟩ := q.2.2
      intro h
      have := congrFun h i
      simp [hi] at this⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨c, ℓ, hℓ⟩ ⟨c', ℓ', hℓ'⟩ h
      have h' : ∀ i, (c : ZMod p) * ℓ i = (c' : ZMod p) * ℓ' i :=
        fun i => congrFun (congrArg Subtype.val h) i
      obtain ⟨i, hi1, hi0⟩ := hℓ
      obtain ⟨i', hi1', hi0'⟩ := hℓ'
      have hii : i = i' := by
        rcases lt_trichotomy i i' with hlt | heq | hgt
        · exfalso; have := h' i; rw [hi1, hi0' i hlt, mul_one, mul_zero] at this
          exact c.ne_zero this
        · exact heq
        · exfalso; have := h' i'; rw [hi1', hi0 i' hgt, mul_one, mul_zero] at this
          exact c'.ne_zero this.symm
      subst hii
      have hc : (c : ZMod p) = c' := by
        have := h' i; rwa [hi1, hi1', mul_one, mul_one] at this
      have hcc : c = c' := Units.ext hc
      subst hcc
      have hℓℓ : ℓ = ℓ' := by
        funext j; exact mul_left_cancel₀ c.ne_zero (h' j)
      subst hℓℓ; rfl
    · rintro ⟨v, hv⟩
      have hs : (univ.filter (fun i => v i ≠ 0)).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        exact hv (funext fun i => by simpa using hne (mem_univ i))
      set i₀ := (univ.filter (fun i => v i ≠ 0)).min' hs with hi₀
      have hv0 : v i₀ ≠ 0 := by
        have := Finset.min'_mem _ hs; simpa using this
      have hlt : ∀ i < i₀, v i = 0 := by
        intro i hi; by_contra h
        have : i₀ ≤ i := Finset.min'_le _ i (by simpa using h)
        exact absurd hi (not_lt.2 this)
      refine ⟨(Units.mk0 (v i₀) hv0, ⟨fun i => (v i₀)⁻¹ * v i, i₀, by simp [hv0],
        fun i hi => by simp [hlt i hi]⟩), ?_⟩
      apply Subtype.ext; funext i
      simp [f, hv0]
  have h1 := Fintype.card_of_bijective hf
  rw [Fintype.card_prod, ZMod.card_units] at h1
  have h2 : Fintype.card {v : Fin k → ZMod p // v ≠ 0} = p ^ k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp
  rw [← h2, ← h1, mul_comm]

lemma card_line_pos (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) : 0 < Fintype.card (Line p k) := by
  have h := card_line_mul p k
  have hp := (Fact.out : p.Prime).two_le
  have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  by_contra h0
  push_neg at h0
  rw [Nat.le_zero.1 h0, zero_mul] at h
  omega

end EntAux
end SpherePack
