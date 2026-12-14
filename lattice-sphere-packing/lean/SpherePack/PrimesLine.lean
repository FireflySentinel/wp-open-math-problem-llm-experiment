import SpherePack.Setup

/-!
# Counting lines: `|Line q k| (q - 1) = q^k - 1`
-/

open Finset
noncomputable section
namespace SpherePack
namespace PrimesAux

lemma isCanonical_cons {q k : ℕ} (a : ZMod q) (v : Fin k → ZMod q) :
    IsCanonical (Fin.cons a v : Fin (k + 1) → ZMod q) ↔ a = 1 ∨ (a = 0 ∧ IsCanonical v) := by
  constructor
  · rintro ⟨i, hi1, hi0⟩
    cases i using Fin.cases with
    | zero => left; simpa using hi1
    | succ i =>
      right
      refine ⟨by simpa using hi0 0 (Fin.succ_pos i), i, by simpa using hi1, fun i' hi' => ?_⟩
      simpa using hi0 i'.succ (Fin.succ_lt_succ_iff.2 hi')
  · rintro (h | ⟨h0, i, hi1, hi0⟩)
    · exact ⟨0, by simp [h], fun i' hi' => absurd hi' (Fin.not_lt_zero i')⟩
    · refine ⟨i.succ, by simpa using hi1, fun i' hi' => ?_⟩
      cases i' using Fin.cases with
      | zero => simpa using h0
      | succ i' => simpa using hi0 i' (Fin.succ_lt_succ_iff.1 hi')

lemma card_line_zero (q : ℕ) : Fintype.card (Line q 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ℓ => by obtain ⟨i, _⟩ := ℓ.2; exact Fin.elim0 i⟩

lemma card_line_succ (q k : ℕ) [Fact q.Prime] :
    Fintype.card (Line q (k + 1)) = q ^ k + Fintype.card (Line q k) := by
  classical
  have e : Line q (k + 1) ≃
      {x : ZMod q × (Fin k → ZMod q) // x.1 = 1 ∨ (x.1 = 0 ∧ IsCanonical x.2)} :=
    (Fin.consEquiv (fun _ : Fin (k + 1) => ZMod q)).symm.subtypeEquiv (fun v => by
      have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      conv_lhs => rw [hv]
      rw [isCanonical_cons]
      rfl)
  rw [Fintype.card_congr e, Fintype.card_subtype, filter_or]
  rw [card_union_of_disjoint]
  · have h1 : (univ.filter (fun x : ZMod q × (Fin k → ZMod q) => x.1 = 1)) =
        ({1} : Finset (ZMod q)) ×ˢ (univ : Finset (Fin k → ZMod q)) := by
      ext ⟨a, w⟩; simp [eq_comm]
    have h2 : (univ.filter (fun x : ZMod q × (Fin k → ZMod q) => x.1 = 0 ∧ IsCanonical x.2)) =
        ({0} : Finset (ZMod q)) ×ˢ (univ.filter (fun w : Fin k → ZMod q => IsCanonical w)) := by
      ext ⟨a, w⟩; simp [eq_comm, and_comm]
    rw [h1, h2, card_product, card_product, card_singleton, card_singleton, card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Fintype.card_subtype]
    ring
  · rw [disjoint_filter]
    intro x _ h1 h2
    rw [h1] at h2
    exact one_ne_zero h2.1

/-- `|Line q k| (q - 1) = q^k - 1` -/
lemma card_line_mul (q k : ℕ) [Fact q.Prime] :
    (Fintype.card (Line q k) : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ k - 1 := by
  induction k with
  | zero =>
    have : IsEmpty (Line q 0) := ⟨fun ℓ => by obtain ⟨i, _⟩ := ℓ.2; exact Fin.elim0 i⟩
    simp
  | succ k ih =>
    rw [card_line_succ]; push_cast
    rw [add_mul, ih, pow_succ]; ring

end PrimesAux
end SpherePack
