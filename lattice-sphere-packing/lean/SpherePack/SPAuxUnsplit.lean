import SpherePack.SPReg
import SpherePack.UnsplitAux

/-!
# Sections of `Λ⁻(k)`: (5.3) (the unpartitioned copies in the proof of Proposition 5.3)

For a union `S` of non-zero parts of lines in the dual of `(ZMod p)^k` (no zero character),
`t = |S|/(p^k - 1)`: `H_R(S) - k L_p t ≥ (p^k - 1) t log(1/t)`. Follows from `SPReg.Dgap_nonneg`,
`SPReg.lemma1_a`, `SPReg.lemma1_b` and `SPReg.HR_compl` by the case analysis of the proof of Lemma 5.2.
-/

open Real
namespace SpherePack
namespace SPAux

set_option maxHeartbeats 1000000 in
theorem unsplit_bound2 : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ k : ℕ, 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) → ∀ S : Finset (SPReg.Ag p k), SPReg.IsLineUnion p k S →
    (0 : SPReg.Ag p k) ∉ S →
    let A : ℝ := (p : ℝ) ^ k - 1
    let t : ℝ := S.card / A
    A * (t * Real.log (1 / t)) ≤ SPReg.HR p k S - k * Real.log p * t := by
  refine ⟨4608 ^ 6, ?_⟩
  intro p _ hp k hk16 hkp S hS h0 A t
  have hp6 : (4608:ℝ) ^ 6 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpR : (4:ℝ) ^ 10 ≤ (p:ℝ) := le_trans (by norm_num) hp6
  have hp0 : (0:ℝ) < p := lt_of_lt_of_le (by norm_num) hpR
  have hp1 : (1:ℝ) ≤ p := le_trans (by norm_num) hpR
  have hp2 : p ≠ 2 := by intro h; rw [h] at hp; norm_num at hp
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hnum := UnsplitAux.unsplit_num2 hp6 hkp
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hKL : 0 ≤ (k:ℝ) * Real.log p := mul_nonneg hk0 hlogp.le
  set B : ℝ := (p:ℝ) ^ k with hB
  have hBp2 : (p:ℝ) ^ 2 ≤ B := pow_le_pow_right₀ hp1 (by omega)
  have hA : A = B - 1 := rfl
  have hBp : (p:ℝ) ≤ B := le_trans (by nlinarith) hBp2
  have hA0 : 0 < A := by rw [hA]; nlinarith
  -- cardinalities
  have hcard_univ := UnsplitAux.card_univ_Ag p k
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hbN : S.card + 1 ≤ p ^ k := by
    have hsub : S ⊆ Finset.univ.erase 0 := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => h0 (h ▸ hx), Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ] at this
    omega
  have hpkR : ((p ^ k : ℕ) : ℝ) = B := by rw [hB]; push_cast; rfl
  have hbA : (S.card : ℝ) ≤ A := by
    have : ((S.card + 1 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hbN
    push_cast at this; rw [hA]; linarith
  have ht : t = S.card / A := rfl
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hA0]; exact hbA
  have hLHS : A * (t * Real.log (1 / t)) = S.card * Real.log (A / S.card) := by
    rw [ht, one_div_div]; field_simp
  rw [hLHS]
  have hD : ∀ T : Finset (SPReg.Ag p k),
      SPReg.Dgap p k T = SPReg.HR p k T - (T.card : ℝ) * Real.log (B / T.card) := fun T => rfl
  -- `t = 0`
  rcases Nat.eq_zero_or_pos S.card with hb0 | hbpos
  · have := SPReg.Dgap_nonneg p k S hS
    rw [hD, hb0] at this
    rw [ht, hb0]
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_div, mul_zero] at this ⊢
    exact this
  have hbR : (0:ℝ) < S.card := by exact_mod_cast hbpos
  have hlogAB : (S.card : ℝ) * Real.log (A / S.card) ≤ S.card * Real.log (B / S.card) := by
    apply mul_le_mul_of_nonneg_left _ hbR.le
    apply Real.log_le_log (div_pos hA0 hbR)
    exact div_le_div_of_nonneg_right (by rw [hA]; linarith) hbR.le
  have hHR : SPReg.HR p k S = SPReg.Dgap p k S + S.card * Real.log (B / S.card) := by
    rw [hD]; ring
  have htb : (k:ℝ) * Real.log p * t = k * Real.log p * S.card / A := by rw [ht]; ring
  -- `t = 1`
  by_cases hbA' : (S.card : ℝ) = A
  · have hbN' : S.card + 1 = p ^ k := by
      have : ((S.card + 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) := by
        push_cast; rw [hbA', hA, ← hpkR]; push_cast; ring
      exact_mod_cast this
    have hS0 : S = {0}ᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_compl, Finset.mem_singleton]
        rintro rfl
        exact h0 hx
      · rw [Finset.card_compl, Finset.card_singleton, ← Finset.card_univ, hcard_univ]; omega
    have h1 : SPReg.HR p k S = SPReg.HR p k {0} := by
      rw [hS0]; exact SPReg.HR_compl p k {0} (UnsplitAux.lineUnion_zero p k)
    have h2 := SPReg.Dgap_nonneg p k {0} (UnsplitAux.lineUnion_zero p k)
    rw [hD, Finset.card_singleton] at h2
    have h3 : Real.log (B / ((1:ℕ) : ℝ)) = k * Real.log p := by
      rw [Nat.cast_one, div_one, hB, Real.log_pow]
    rw [h3, Nat.cast_one, one_mul] at h2
    rw [ht, hbA', div_self hA0.ne', Real.log_one, mul_zero, h1]
    linarith
  have hbN2 : S.card + 2 ≤ p ^ k := by
    by_contra hcon
    apply hbA'
    have : S.card + 1 = p ^ k := by omega
    have : ((S.card + 1 : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) := by rw [this]
    push_cast at this
    rw [hA, ← hpkR]; push_cast; linarith
  by_cases hb2 : (S.card : ℝ) < 2 * B / p
  · -- small `b`: Lemma 5.1, case `0 ∉ S`
    have hDa := SPReg.lemma1_a p k S hS (Finset.card_pos.1 hbpos) h0 hp2
    have hb2' : (S.card : ℝ) * p < 2 * B := by rwa [lt_div_iff₀ hp0] at hb2
    have hkt : (k:ℝ) * Real.log p * t ≤ 1 / 4 := by
      rw [htb, div_le_iff₀ hA0]
      have e1 : 768 * ((k:ℝ) * Real.log p) * S.card ≤ p * S.card :=
        mul_le_mul_of_nonneg_right hnum hbR.le
      nlinarith
    linarith
  push Not at hb2
  by_cases hb3 : (S.card : ℝ) ≤ B / 2
  · -- middle `b`: Lemma 5.1, case `2P/p ≤ |S| ≤ P/2`
    have hDb := SPReg.lemma1_b p k S hS hb2 hb3
    have hkt : (k:ℝ) * Real.log p * t ≤ S.card / 40 := by
      rw [htb, div_le_iff₀ hA0]
      have : 40 * ((k:ℝ) * Real.log p) ≤ A := by rw [hA]; nlinarith
      nlinarith
    linarith
  push Not at hb3
  -- large `b`: pass to the complement
  have hSc := UnsplitAux.lineUnion_compl p k hS
  have hrN : Sᶜ.card = p ^ k - S.card := by rw [Finset.card_compl, ← Finset.card_univ, hcard_univ]
  have hrR : (Sᶜ.card : ℝ) = B - S.card := by
    rw [hrN, Nat.cast_sub (by omega), hpkR]
  have hr2 : (2:ℝ) ≤ Sᶜ.card := by
    have : 2 ≤ Sᶜ.card := by omega
    exact_mod_cast this
  have hr0 : (0:ℝ) < Sᶜ.card := by linarith
  have hrb : (Sᶜ.card : ℝ) ≤ S.card := by rw [hrR]; linarith
  have hHRc : SPReg.HR p k S = SPReg.HR p k Sᶜ := (SPReg.HR_compl p k S hS).symm
  have hktk : (k:ℝ) * Real.log p * t ≤ k * Real.log p := mul_le_of_le_one_right hKL ht1
  by_cases hr3 : 2 * B / p ≤ (Sᶜ.card : ℝ)
  · have hDc := SPReg.lemma1_b p k Sᶜ hSc hr3 (by rw [hrR]; linarith)
    rw [hD] at hDc
    have hcmp := UnsplitAux.xlog_compare (B := B) hr0 hrb (by rw [hrR]; ring)
    have hrp : 2 * (p:ℝ) ≤ Sᶜ.card := by
      refine le_trans ?_ hr3
      rw [le_div_iff₀ hp0]; nlinarith
    have : 40 * ((k:ℝ) * Real.log p) ≤ Sᶜ.card := by linarith
    linarith
  · push Not at hr3
    obtain ⟨l, hl, hl0⟩ := Finset.exists_mem_ne (by omega : 1 < Sᶜ.card) (0 : SPReg.Ag p k)
    have hrp := UnsplitAux.card_ge_of_lineUnion p k hSc (by simpa using h0) hl hl0
    have hrpR : (p:ℝ) ≤ Sᶜ.card := by exact_mod_cast hrp
    have hDc := SPReg.Dgap_nonneg p k Sᶜ hSc
    rw [hD] at hDc
    have hlog2 : 2 ≤ Real.log (B / Sᶜ.card) := by
      rw [Real.le_log_iff_exp_le (div_pos (by linarith) hr0)]
      have he : Real.exp 2 < 9 := by
        have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h' : Real.exp 1 * Real.exp 1 < 3 * 3 :=
          mul_lt_mul'' h h (Real.exp_pos 1).le (Real.exp_pos 1).le
        have e : Real.exp (1 + 1) = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        rw [show (1:ℝ) + 1 = 2 by norm_num] at e
        linarith
      have : (p:ℝ) / 2 ≤ B / Sᶜ.card := by
        rw [div_le_div_iff₀ (by norm_num) hr0]
        have := (lt_div_iff₀ hp0).1 hr3
        linarith
      linarith
    have hxl := UnsplitAux.xlog_le_sub hbR (by linarith : (S.card : ℝ) ≤ B)
    have h4 : (Sᶜ.card : ℝ) * 2 ≤ Sᶜ.card * Real.log (B / Sᶜ.card) :=
      mul_le_mul_of_nonneg_left hlog2 hr0.le
    have : (k:ℝ) * Real.log p ≤ Sᶜ.card := by linarith
    linarith

theorem unsplit_bound : ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ k : ℕ, 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) → ∀ S : Finset (SPReg.Ag p k), SPReg.IsLineUnion p k S →
    (0 : SPReg.Ag p k) ∉ S →
    let A : ℝ := (p : ℝ) ^ k - 1
    let t : ℝ := S.card / A
    A * (t * Real.log (1 / t)) ≤ SPReg.HR p k S - k * Real.log p * t := by
  obtain ⟨p₀, h⟩ := unsplit_bound2
  refine ⟨p₀, fun p _ hp k hk16 hkp S hS h0 => h p hp k hk16 ?_ S hS h0⟩
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact hkp.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))

end SPAux
end SpherePack
