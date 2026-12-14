import SpherePack.Lem2Aux

/-!
# Lemma 2 of the proof (§1.3) from (2) and Lemma 1

Same statement as `SPReg.lemma2`; proved here from `HR_compl`, `Dgap_nonneg`, `lemma1_a`, `lemma1_b` (and
`H_R(S) ≥ log B` for non-empty proper `S`, which follows from them). At merge time `SPReg.lemma2` is replaced
by this theorem.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPReg

/-- Lemma 2 of the proof with explicit constants (§1.3): (4) for `16 ≤ k ≤ p^{2/3}`, the bound for `Λ⁻(k)`
(`H_R(S) - k L_p t ≥ A t log(1/t)` for `S` without the zero character), and (5) with a parameter
`0 ≤ η ≤ 1/4`. It implies `lemma2_proof`. -/
theorem lemma2_explicit : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ k : ℕ, 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    (∀ S : Finset (Ag p k), IsLineUnion p k S →
      let e : ℝ := if (0 : Ag p k) ∈ S then 1 else 0
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := (S.card - e) / A
      A * (t * Real.log (1 / t)) +
          Real.log p * ((k + 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
        Hlam p k (k - 1 / 2) S) ∧
    (∀ S : Finset (Ag p k), IsLineUnion p k S → (0 : Ag p k) ∉ S →
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := S.card / A
      A * (t * Real.log (1 / t)) ≤ HR p k S - k * Real.log p * t) ∧
    (∀ w : ℕ, 2 ≤ w → w ≤ k → ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 4 → ∀ S : Finset (Ag p w), IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ w - 1)
      Real.log p * ((2 * w - η) * e * (1 - t) + η * (1 - e) * t) ≤ Hlam p w (w - η) S) := by
  refine ⟨576 ^ 6, fun p _ hp₀ k hk hkp => ?_⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (p : ℝ) ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu_def ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu6 : (p : ℝ) = u ^ 6 := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hku : (k : ℝ) ≤ u ^ 4 := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num; exact hkp
  have hu : 576 ≤ u := by
    by_contra hc
    rw [not_le] at hc
    have h1 : u ^ 6 < (576 : ℝ) ^ 6 := pow_lt_pow_left₀ hc hu0 (by norm_num)
    have h2 : ((576 ^ 6 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp₀
    push_cast at h2
    linarith
  have hp3 : 3 ≤ p := by
    have h1 : (576 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
    have : (3 : ℝ) ≤ p := by rw [hu6]; linarith
    exact_mod_cast this
  have hp2 : p ≠ 2 := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hP2, N4, -, N2, N3, -⟩ := Lem2Aux.numerics hu hu6 hku
  refine ⟨fun S hS => ?_, fun S hS h0 => ?_, fun w hw2 hwk η _ _ S hS => ?_⟩
  · exact Lem2Aux.core4 (P := (p : ℝ)) (B := (p : ℝ) ^ k) (b := (S.card : ℝ))
      (H := HR p k S) (e := if (0 : Ag p k) ∈ S then 1 else 0) (A := (p : ℝ) ^ k - 1)
      (t := ((S.card : ℝ) - if (0 : Ag p k) ∈ S then 1 else 0) / ((p : ℝ) ^ k - 1))
      hk2 hP2 N2 N3 N4 rfl rfl rfl (Lem2Aux.e_cases S) (Lem2Aux.e_le_card S)
      (Lem2Aux.cases_compl hp3 S hS) (Lem2Aux.F1 S hS) (Lem2Aux.F2 hp2 S hS) (Lem2Aux.F3 S hS)
      (Lem2Aux.F4 S hS) (Lem2Aux.F5 S hS)
  · have hm := (Lem2Aux.core4main (P := (p : ℝ)) (B := (p : ℝ) ^ k) (b := (S.card : ℝ))
      (H := HR p k S) (e := if (0 : Ag p k) ∈ S then 1 else 0) (A := (p : ℝ) ^ k - 1)
      (t := ((S.card : ℝ) - if (0 : Ag p k) ∈ S then 1 else 0) / ((p : ℝ) ^ k - 1))
      hk2 hP2 N2 N3 N4 rfl rfl rfl (Lem2Aux.e_cases S) (Lem2Aux.e_le_card S)
      (Lem2Aux.cases_compl hp3 S hS) (Lem2Aux.F1 S hS) (Lem2Aux.F2 hp2 S hS) (Lem2Aux.F3 S hS)
      (Lem2Aux.F4 S hS) (Lem2Aux.F5 S hS)).1 (by simp [h0])
    simp only [h0, ↓reduceIte, sub_zero] at hm
    show ((p : ℝ) ^ k - 1) * ((S.card : ℝ) / ((p : ℝ) ^ k - 1) *
      Real.log (1 / ((S.card : ℝ) / ((p : ℝ) ^ k - 1)))) ≤
      HR p k S - k * Real.log p * ((S.card : ℝ) / ((p : ℝ) ^ k - 1))
    linarith
  · have hwk' : (w : ℝ) ≤ k := by exact_mod_cast hwk
    obtain ⟨-, -, -, -, -, N5⟩ :=
      Lem2Aux.numerics hu hu6 (hwk'.trans hku)
    have hSc := Lem2Aux.card_tri_real (Lem2Aux.isLineUnion_compl hS)
    rw [Lem2Aux.card_compl_real] at hSc
    exact Lem2Aux.core5 (P := (p : ℝ)) (B := (p : ℝ) ^ w) (b := (S.card : ℝ))
      (H := HR p w S) (e := if (0 : Ag p w) ∈ S then 1 else 0) (A := (p : ℝ) ^ w - 1)
      (t := ((S.card : ℝ) - if (0 : Ag p w) ∈ S then 1 else 0) / ((p : ℝ) ^ w - 1)) (η := η)
      hP2 N5 rfl (by omega) rfl rfl (Lem2Aux.e_cases S) (Lem2Aux.e_le_card S)
      (Lem2Aux.card_le_real S) (Lem2Aux.full_e S) (Lem2Aux.e0_le S) (Lem2Aux.card_tri_real hS)
      hSc (Lem2Aux.F1 S hS) (Lem2Aux.F4 S hS)

/-- Lemma 2 -/
theorem lemma2_proof : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ k : ℕ, 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) →
    (∀ S : Finset (Ag p k), IsLineUnion p k S →
      let e : ℝ := if (0 : Ag p k) ∈ S then 1 else 0
      let A : ℝ := (p : ℝ) ^ k - 1
      let t : ℝ := (S.card - e) / A
      A * (t * Real.log (1 / t)) +
          Real.log p * ((k + 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
        Hlam p k (k - 1 / 2) S) ∧
    (∀ w : ℕ, 2 ≤ w → w ≤ k → ∀ S : Finset (Ag p w), IsLineUnion p w S →
      let e : ℝ := if (0 : Ag p w) ∈ S then 1 else 0
      let t : ℝ := (S.card - e) / ((p : ℝ) ^ w - 1)
      Real.log p * ((2 * w - 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t) ≤ Hlam p w (w - 1 / 4) S) := by
  obtain ⟨p₀, hp₀⟩ := lemma2_explicit
  refine ⟨p₀, fun p _ hp k hk hkp => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk' : (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) :=
    hkp.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
  obtain ⟨h4, -, h5⟩ := hp₀ p hp k hk hk'
  exact ⟨h4, fun w hw2 hwk => h5 w hw2 hwk (1 / 4) (by norm_num) le_rfl⟩

end SPReg
end SpherePack
