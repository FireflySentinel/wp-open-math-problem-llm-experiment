import SpherePack.SPXFAux20

/-!
# Proposition 5.3: lower bounds for the pieces
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma not_isAtt_none (hl : l ≠ 1) (κ : Fin u) : ¬ isAtt p k l u nt s κ none := by
  rintro ⟨m, hm⟩
  simp [attach, hl] at hm

lemma isAtt_none_l1 (h : GoodL p k l u nt s) (hl : l = 1) (κ : Fin u) : isAtt p k l u nt s κ none := by
  obtain ⟨hu, _, ⟨_, hg, _⟩ | ⟨hl', _⟩⟩ := h
  · refine ⟨⟨κ, by rw [hg]; exact κ.2⟩, ?_⟩
    simp only [attach, if_pos hl, Nat.mod_eq_of_lt κ.2]
  · exact absurd hl hl'

lemma valid_l1 (hl : l = 1) {κ : Fin u} {pc : PL p k s} : valid p k l u nt s κ pc ↔ pc = none := by
  simp [valid, hcp, hl]

lemma lamL_l1 (hl : l = 1) : lamL k l s η = (k : ℝ) - 1 / 2 := by simp [lamL, hl]
lemma lamL_ne1 (hl : l ≠ 1) : lamL k l s η = (s : ℝ) - η := by simp [lamL, hl]

/-- the bound for a piece with an attached trivial copy, from (5.4)/(5.2) -/
lemma Hp_eq_att (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) {σ : Fin u × PL p k s}
    (hA : isAtt p k l u nt s σ.1 σ.2) :
    Hp p k l u nt s η h.hsk 𝓛 e σ = Hlam p (vdim p k s σ.2) (lamL k l s η) (lineSet (secLs h 𝓛 σ) e) := by
  classical
  have hS : secS p k l u nt s h.hsk 𝓛 e σ = lineSet (secLs h 𝓛 σ) e := by
    rw [secS_eq h]; congr 1; simp [hA]
  rw [Hp, if_pos hA, hS]

lemma Hp_eq_natt (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) {σ : Fin u × PL p k s}
    (hA : ¬ isAtt p k l u nt s σ.1 σ.2) :
    Hp p k l u nt s η h.hsk 𝓛 e σ = HR p (vdim p k s σ.2) (lineSet (secLs h 𝓛 σ) false) -
      (vdim p k s σ.2 : ℝ) * Real.log p *
        ((lineSet (secLs h 𝓛 σ) false).card / ((p : ℝ) ^ vdim p k s σ.2 - 1)) := by
  classical
  have hS : secS p k l u nt s h.hsk 𝓛 e σ = lineSet (secLs h 𝓛 σ) false := by
    rw [secS_eq h]; congr 1; simp [hA]
  rw [Hp, if_neg hA, hS]

/-- non-attached pieces of dimension `2 ≤ w ≤ k` have nonnegative section quantity (by (5.2)) -/
lemma Hp_natt_nonneg (h5 : ∀ w : ℕ, 2 ≤ w → w ≤ k → ∀ η' : ℝ, 0 ≤ η' → η' ≤ 1 / 4 → ∀ S : Finset (Ag p w),
      IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ w - 1)
      Real.log p * ((2 * w - η') * e * (1 - t) + η' * (1 - e) * t) ≤ Hlam p w (w - η') S)
    (h : GoodL p k l u nt s) (𝓛 : Finset (Line p k)) (e : Bool) {σ : Fin u × PL p k s}
    (hA : ¬ isAtt p k l u nt s σ.1 σ.2) (hw2 : 2 ≤ vdim p k s σ.2) :
    0 ≤ Hp p k l u nt s η h.hsk 𝓛 e σ := by
  rw [Hp_eq_natt h 𝓛 e hA]
  have hwk := vdim_le σ.2 h.hsk
  have h5' := h5 _ hw2 hwk (1 / 4) (by norm_num) (by norm_num) (lineSet (secLs h 𝓛 σ) false) (lineSet_isLineUnion _ _)
  simp only [zero_mem_lineSet, Bool.false_eq_true, if_false, Hlam] at h5'
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le)
  have ht : 0 ≤ ((lineSet (secLs h 𝓛 σ) false).card : ℝ) / ((p : ℝ) ^ vdim p k s σ.2 - 1) := by
    apply div_nonneg (Nat.cast_nonneg _)
    have : (1 : ℝ) ≤ (p : ℝ) ^ vdim p k s σ.2 := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
    linarith
  simp only [sub_zero] at h5'
  nlinarith

end SPXFAux
end SpherePack
