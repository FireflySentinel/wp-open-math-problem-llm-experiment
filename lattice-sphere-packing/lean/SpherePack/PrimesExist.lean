import Mathlib

/-!
# Many primes in a short interval (§2.1 of the proof)

From Chebyshev's lower bound `π(Y) ≥ (Y log 2 - log (Y+1)) / log Y` and the pigeonhole principle:
`[X, X (log X)²]` contains a point `P` with more than `m` primes in `[P, P(1 + 1/k)]`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace PrimesAux

lemma log_le_two_sqrt (z : ℝ) (hz : 0 < z) : Real.log z ≤ 2 * √z := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hz)
  rw [Real.log_sqrt hz.le] at h
  linarith

set_option maxHeartbeats 1000000 in
theorem exists_dense_interval (X : ℝ) (k m : ℕ) (hk : 1 ≤ k) (hl : 64 ≤ Real.log X)
    (hX2 : Real.log X ^ 2 + 2 ≤ X) (hkX : 2 * (k : ℝ) ≤ X)
    (hm : 32 * (k : ℝ) * m * Real.log X < X) :
    ∃ (P : ℝ) (Q : Finset ℕ), X ≤ P ∧ P ≤ X * Real.log X ^ 2 ∧
      (∀ q ∈ Q, q.Prime ∧ P ≤ q ∧ (q : ℝ) ≤ P * (1 + 1 / k)) ∧ m < Q.card := by
  classical
  set ℓ := Real.log X with hℓ
  have hsq := sq_nonneg (Real.log X)
  have hX0 : 0 < X := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hℓX : ℓ ^ 2 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set a := ⌈X⌉₊ with ha
  set w := ⌊X / k⌋₊ with hw
  set B := ⌊ℓ⌋₊ ^ 2 - 2 with hB
  set N := k * B with hN
  have haX : X ≤ a := Nat.le_ceil X
  have haX1 : (a : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0.le).le
  have hw1 : (w : ℝ) ≤ X / k := Nat.floor_le (by positivity)
  have hw2 : X / k - 1 ≤ w := by have := Nat.lt_floor_add_one (X / k); linarith
  have hXk : 2 ≤ X / k := by rw [le_div_iff₀ hk0]; linarith
  have hw3 : X / (2 * k) ≤ w := by
    have : X / (2 * k) = (X / k) / 2 := by field_simp
    rw [this]; linarith
  have hw0 : 0 < w := by
    have : (0 : ℝ) < w := by
      have : 0 < X / (2 * k) := by positivity
      linarith
    exact_mod_cast this
  have hfl1 : ℓ - 1 ≤ ⌊ℓ⌋₊ := by have := Nat.lt_floor_add_one ℓ; linarith
  have hfl2 : (⌊ℓ⌋₊ : ℝ) ≤ ℓ := Nat.floor_le (by linarith)
  have hfl63 : 63 ≤ ⌊ℓ⌋₊ := by
    have : (63 : ℝ) ≤ ⌊ℓ⌋₊ := by linarith
    exact_mod_cast this
  have hBnat : 2 ≤ ⌊ℓ⌋₊ ^ 2 := by
    have := Nat.pow_le_pow_left hfl63 2; omega
  have hBR : (B : ℝ) = (⌊ℓ⌋₊ : ℝ) ^ 2 - 2 := by
    rw [hB, Nat.cast_sub hBnat]; push_cast; ring
  have hB1 : (B : ℝ) ≤ ℓ ^ 2 - 2 := by
    rw [hBR]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl2 2; linarith
  have hB2 : ℓ ^ 2 / 2 ≤ B := by
    rw [hBR]
    have := pow_le_pow_left₀ (by linarith) hfl1 2
    nlinarith only [hl, this]
  have hNR : (N : ℝ) = k * B := by rw [hN]; push_cast; ring
  have hNw1 : (N : ℝ) * w ≤ X * (ℓ ^ 2 - 2) := by
    rw [hNR]
    have hB0 : (0 : ℝ) ≤ B := by positivity
    calc (k : ℝ) * B * w ≤ k * (ℓ ^ 2 - 2) * (X / k) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hB1 hk0.le) hw1 (by positivity)
          apply mul_nonneg hk0.le; nlinarith only [hl]
      _ = X * (ℓ ^ 2 - 2) := by field_simp
  have hNw2 : X * ℓ ^ 2 / 4 ≤ (N : ℝ) * w := by
    rw [hNR]
    calc X * ℓ ^ 2 / 4 = k * (ℓ ^ 2 / 2) * (X / (2 * k)) := by field_simp; ring
      _ ≤ (k : ℝ) * B * w := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hB2 hk0.le) hw3 (by positivity)
          positivity
  -- the top point Y
  have h4096 : (4096 : ℝ) ≤ X * ℓ ^ 2 := by
    have h1 : (4096 : ℝ) ≤ ℓ ^ 2 := by nlinarith only [hl]
    have h2 : ℓ ^ 2 ≤ X * ℓ ^ 2 := le_mul_of_one_le_left (by positivity) hX1
    linarith
  have hNw0 : 1 ≤ N * w := by
    have : (1 : ℝ) ≤ (N : ℝ) * w := by linarith
    exact_mod_cast this
  set Y := a + N * w - 1 with hY
  have hYR : (Y : ℝ) = a + (N : ℝ) * w - 1 := by
    rw [hY, Nat.cast_sub (by omega)]; push_cast; ring
  have hY1 : X * ℓ ^ 2 / 4 ≤ Y := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℝ) ≤ X := hX1
      linarith
    rw [hYR]; linarith
  have hYX : (Y : ℝ) ≤ X * X := by
    have h1 : X * (ℓ ^ 2 - 1) ≤ X * X := mul_le_mul_of_nonneg_left (by linarith) hX0.le
    have e : X * (ℓ ^ 2 - 1) = X + X * (ℓ ^ 2 - 2) := by ring
    rw [hYR]; linarith
  have hY120 : (1024 : ℝ) ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : Real.log Y ≤ 2 * ℓ := by
    have := Real.log_le_log hY0 hYX
    rw [Real.log_mul hX0.ne' hX0.ne'] at this
    linarith
  have hlogY0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hnum : (Y : ℝ) / 2 ≤ Y * Real.log 2 - Real.log (Y + 1) := by
    have h2 := Real.log_two_gt_d9
    have h3 := log_le_two_sqrt ((Y : ℝ) + 1) (by linarith)
    have h4 : √((Y : ℝ) + 1) ≤ (Y : ℝ) / 20 := by
      rw [show (Y : ℝ) / 20 = √(((Y : ℝ) / 20) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt; nlinarith only [hY120]
    have h5 : (Y : ℝ) * 0.6931471803 ≤ Y * Real.log 2 := mul_le_mul_of_nonneg_left h2.le hY0.le
    linarith
  have hpi := Chebyshev.pi_ge Y
  have hpiY : (Y : ℝ) / (4 * ℓ) ≤ Nat.primeCounting Y := by
    refine le_trans ?_ hpi
    rw [div_le_div_iff₀ (by positivity) hlogY0]
    have h1 := mul_le_mul_of_nonneg_left hlogY hY0.le
    have h2 := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 4 * ℓ)
    nlinarith only [h1, h2]
  -- primes in [a, a + N w)
  set A := (Ico a (a + N * w)).filter Nat.Prime with hAdef
  have hA : Nat.primeCounting Y ≤ a + A.card := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    have hsub : (range (Y + 1)).filter Nat.Prime ⊆ range a ∪ A := by
      intro q hq
      rw [mem_filter, mem_range] at hq
      rw [mem_union, mem_range, hAdef, mem_filter, mem_Ico]
      by_cases hqa : q < a
      · left; exact hqa
      · right; exact ⟨⟨not_lt.1 hqa, by omega⟩, hq.2⟩
    calc ((range (Y + 1)).filter Nat.Prime).card ≤ (range a ∪ A).card := card_le_card hsub
      _ ≤ (range a).card + A.card := card_union_le _ _
      _ = a + A.card := by rw [card_range]
  have hAcard : (N : ℝ) * m < A.card := by
    have h1 : ((Nat.primeCounting Y : ℕ) : ℝ) ≤ a + A.card := by exact_mod_cast hA
    have h2 : X * ℓ / 16 ≤ (Y : ℝ) / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity)]
      have : X * ℓ / 16 * (4 * ℓ) = X * ℓ ^ 2 / 4 := by ring
      linarith
    have h3 : (N : ℝ) * m ≤ k * ℓ ^ 2 * m := by
      rw [hNR]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hk0.le; linarith
    have h4 : (k : ℝ) * ℓ ^ 2 * m < X * ℓ / 32 := by
      have : (k : ℝ) * ℓ ^ 2 * m = (32 * k * m * ℓ) * ℓ / 32 := by ring
      rw [this]
      apply div_lt_div_of_pos_right _ (by norm_num)
      exact mul_lt_mul_of_pos_right hm (by linarith)
    have h5 : 2 * X ≤ X * ℓ / 32 := by nlinarith only [hl, hX0]
    linarith
  have hmaps : ∀ q ∈ A, (q - a) / w ∈ range N := by
    intro q hq
    rw [hAdef, mem_filter, mem_Ico] at hq
    rw [mem_range, Nat.div_lt_iff_lt_mul hw0]
    omega
  obtain ⟨i, hi, hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (by rw [card_range]; exact_mod_cast hAcard)
  rw [mem_range] at hi
  refine ⟨(a + i * w : ℕ), A.filter (fun q => (q - a) / w = i), ?_, ?_, ?_, hcard⟩
  · push_cast
    have : (0 : ℝ) ≤ (i : ℝ) * w := by positivity
    linarith
  · have hiw : ((i * w : ℕ) : ℝ) ≤ N * w := by
      have : i * w ≤ N * w := Nat.mul_le_mul_right _ hi.le
      exact_mod_cast this
    have : ((a + i * w : ℕ) : ℝ) ≤ X + 1 + X * (ℓ ^ 2 - 2) := by
      push_cast at hiw ⊢; linarith
    have e : X + 1 + X * (ℓ ^ 2 - 2) = X * ℓ ^ 2 - X + 1 := by ring
    linarith
  · intro q hq
    rw [mem_filter] at hq
    obtain ⟨hqA, hqi⟩ := hq
    rw [hAdef, mem_filter, mem_Ico] at hqA
    obtain ⟨⟨hq1, hq2⟩, hqp⟩ := hqA
    refine ⟨hqp, ?_, ?_⟩
    · have h1 : (q - a) / w * w ≤ q - a := Nat.div_mul_le_self _ _
      rw [hqi] at h1
      have : a + i * w ≤ q := by omega
      exact_mod_cast this
    · have h1 : q - a < (q - a) / w * w + w := Nat.lt_div_mul_add hw0
      rw [hqi] at h1
      have h2 : q < a + i * w + w := by omega
      have h2R : (q : ℝ) < ((a + i * w : ℕ) : ℝ) + w := by exact_mod_cast h2
      have hP : X ≤ ((a + i * w : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ (i : ℝ) * w := by positivity
        linarith
      have : (w : ℝ) ≤ ((a + i * w : ℕ) : ℝ) / k := by
        calc (w : ℝ) ≤ X / k := hw1
          _ ≤ ((a + i * w : ℕ) : ℝ) / k := div_le_div_of_nonneg_right hP hk0.le
      have e : ((a + i * w : ℕ) : ℝ) * (1 + 1 / k) = ((a + i * w : ℕ) : ℝ) + ((a + i * w : ℕ) : ℝ) / k := by
        ring
      rw [e]; linarith

end PrimesAux
end SpherePack
