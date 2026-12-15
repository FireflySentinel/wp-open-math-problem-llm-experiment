import SpherePack.SPAux25

/-!
# Proposition 5.3: the case `l ≥ 2`
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

lemma Hp_unsplit_ge (h : GoodL p k l u g s) (hl : l ≠ 1)
    (hun : ∀ S : Finset (Ag p k), IsLineUnion p k S → (0 : Ag p k) ∉ S →
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := S.card / A
      A * (t * Real.log (1 / t)) ≤ HR p k S - k * Real.log p * t)
    (𝓛 : Finset (Line p k)) (e : Bool) (κ : Fin u) :
    ((p : ℝ) ^ k - 1) * (((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)) *
        Real.log (1 / ((𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ)))) ≤
      Hp p k l u g s h.hsk 𝓛 e (κ, none) := by
  have hk1 : 1 ≤ k := by obtain ⟨_, hk, _⟩ := h; omega
  rw [Hp_eq_natt h 𝓛 e (not_isAtt_none hl κ)]
  let 𝓛' : Finset (Line p k) := secLs h 𝓛 (κ, none)
  have hc : 𝓛'.card = 𝓛.card := card_secLs_none h 𝓛 κ
  show _ ≤ HR p k (lineSet 𝓛' false) - (k : ℝ) * Real.log p *
    ((lineSet 𝓛' false).card / ((p : ℝ) ^ k - 1))
  have hu' := hun (lineSet 𝓛' false) (lineSet_isLineUnion _ _) (by rw [zero_mem_lineSet]; simp)
  have ht' : ((lineSet 𝓛' false).card : ℝ) / ((p : ℝ) ^ k - 1) =
      (𝓛.card : ℝ) / (Fintype.card (Line p k) : ℝ) := by
    have := t_eq (p := p) k hk1 𝓛' false
    simp only [Bool.false_eq_true, if_false, sub_zero] at this
    rw [this, hc]
  simp only at hu'
  rw [ht'] at hu' ⊢
  exact hu'

lemma Hp_graph_ge (h : GoodL p k l u g s) (hl : l ≠ 1)
    (h5 : ∀ w : ℕ, 2 ≤ w → w ≤ k → ∀ S : Finset (Ag p w), IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ w - 1)
      Real.log p * ((2 * w - 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t) ≤ Hlam p w (w - 1 / 4) S)
    (𝓛 : Finset (Line p k)) (e : Bool) (κ : Fin u) (c : Fin (p ^ (k - s)))
    (hA : isAtt p k l u g s κ (some (some c))) :
    Real.log p * ((2 * s - 1 / 4) * (if e = true then (1 : ℝ) else 0) *
        (1 - tfr h 𝓛 (κ, some (some c))) +
      1 / 4 * (1 - (if e = true then (1 : ℝ) else 0)) * tfr h 𝓛 (κ, some (some c))) ≤
      Hp p k l u g s h.hsk 𝓛 e (κ, some (some c)) := by
  obtain ⟨_, _, ⟨hl1, _⟩ | ⟨_, hs2, h2s, _, _⟩⟩ := id h
  · exact absurd hl1 hl
  rw [Hp_eq_att h 𝓛 e hA, lamL_ne1 hl]
  let 𝓛' : Finset (Line p s) := secLs h 𝓛 (κ, some (some c))
  show _ ≤ Hlam p s ((s : ℝ) - 1 / 4) (lineSet 𝓛' e)
  have h5' := h5 s hs2 (by omega) (lineSet 𝓛' e) (lineSet_isLineUnion _ _)
  simp only [zero_mem_lineSet] at h5'
  have ht' : (((lineSet 𝓛' e).card : ℝ) - (if e = true then 1 else 0)) / ((p : ℝ) ^ s - 1) =
      tfr h 𝓛 (κ, some (some c)) := t_eq (p := p) s (by omega) 𝓛' e
  rw [ht'] at h5'
  exact h5'

lemma vdim_two (h : GoodL p k l u g s) (hl : l ≠ 1) {pc : PL p k s} (hpc : pc ≠ none) :
    2 ≤ vdim p k s pc := by
  obtain ⟨_, _, ⟨hl1, _⟩ | ⟨_, hs2, h2s, _, _⟩⟩ := h
  · exact absurd hl1 hl
  rcases pc with _ | _ | c
  · exact absurd rfl hpc
  · simp [vdim]; omega
  · simp [vdim]; omega

lemma attach_form (hl : l ≠ 1) (m : Fin (u * g)) :
    attach p k l u g s m = ((attach p k l u g s m).1,
      some (some ⟨(m : ℕ) % p ^ (k - s), Nat.mod_lt _ (pow_pos hp.out.pos _)⟩)) := by
  simp [attach, hl]

end SPAux
end SpherePack
