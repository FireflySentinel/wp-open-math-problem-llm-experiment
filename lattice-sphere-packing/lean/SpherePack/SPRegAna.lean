import Mathlib

/-!
# Elementary estimates for Lemma 2 of the proof

Entropy comparisons (`x ↦ x log(N/x)`), and the case analysis proving (4) and (5) from the
section bounds (2) and Lemma 1.
-/

open Real Filter

noncomputable section
namespace SpherePack
namespace SPRegAna

/-- `x log(N/x) = N φ(x/N)` with `φ = negMulLog` -/
lemma mul_log_div_eq (x N : ℝ) (hx : 0 ≤ x) (hN : 0 < N) :
    x * Real.log (N / x) = N * Real.negMulLog (x / N) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Real.negMulLog]
  · rw [Real.negMulLog, Real.log_div hN.ne' hx.ne', Real.log_div hx.ne' hN.ne']
    field_simp
    ring

/-- `a log(A/a) ≤ b log(B/b)` for `b = a + e`, `B = A + 1`, `e ∈ {0, 1}` -/
lemma ent_mono (a A e : ℝ) (he : e = 0 ∨ e = 1) (ha : 0 ≤ a) (haA : a ≤ A) (hA : 0 < A) :
    a * Real.log (A / a) ≤ (a + e) * Real.log ((A + 1) / (a + e)) := by
  rcases he with rfl | rfl
  · rw [add_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hA ha') ?_) ha
      exact div_le_div_of_nonneg_right (by linarith) ha'.le
  · have hpos : 0 < A + 1 := by linarith
    rw [mul_log_div_eq a A ha hA, mul_log_div_eq (a + 1) (A + 1) (by linarith) hpos]
    have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (div_nonneg ha hA.le))
      (Set.mem_Ici.2 (zero_le_one' ℝ)) (div_nonneg hA.le hpos.le)
      (div_nonneg zero_le_one hpos.le) (by field_simp)
    simp only [smul_eq_mul, Real.negMulLog_one, mul_zero, add_zero, mul_one] at hc
    have heq : A / (A + 1) * (a / A) + 1 / (A + 1) = (a + 1) / (A + 1) := by
      field_simp
    rw [heq] at hc
    calc A * Real.negMulLog (a / A) = (A + 1) * (A / (A + 1) * Real.negMulLog (a / A)) := by
          field_simp
      _ ≤ (A + 1) * Real.negMulLog ((a + 1) / (A + 1)) := mul_le_mul_of_nonneg_left hc hpos.le

/-- `b log(B/b) - a log(A/a) ≥ log(B/b) - 1` for `b = a + 1`, `B = A + 1` -/
lemma ent_gap (a A : ℝ) (ha : 0 ≤ a) (haA : a ≤ A) (hA : 0 < A) :
    Real.log ((A + 1) / (a + 1)) - 1 ≤
      (a + 1) * Real.log ((A + 1) / (a + 1)) - a * Real.log (A / a) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · have hb : 0 < a + 1 := by linarith
    have hB : 0 < A + 1 := by linarith
    rw [Real.log_div hB.ne' hb.ne', Real.log_div hA.ne' ha'.ne']
    have h1 : Real.log A ≤ Real.log (A + 1) := Real.log_le_log hA (by linarith)
    have h2 : Real.log (a + 1) - Real.log a ≤ 1 / a := by
      rw [← Real.log_div hb.ne' ha'.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hb ha')
      have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
      linarith
    have h3 : a * (Real.log (a + 1) - Real.log a) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 ha'.le
      rwa [mul_one_div_cancel ha'.ne'] at this
    have h4 : 0 ≤ a * (Real.log (A + 1) - Real.log A) := mul_nonneg ha'.le (sub_nonneg.2 h1)
    nlinarith

/-- `b log(B/b) ≤ B - b` -/
lemma ent_le_compl (b B : ℝ) (hb : 0 < b) (hbB : b ≤ B) : b * Real.log (B / b) ≤ B - b := by
  have := Real.log_le_sub_one_of_pos (div_pos (hb.trans_le hbB) hb)
  have e : b * (B / b - 1) = B - b := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left this hb.le]

/-- `b log(B/b) ≤ r log(B/r)` for `0 < r ≤ b`, `B = r + b` -/
lemma ent_swap (r b : ℝ) (hr : 0 < r) (hrb : r ≤ b) :
    b * Real.log ((r + b) / b) ≤ r * Real.log ((r + b) / r) := by
  have hb : 0 < b := hr.trans_le hrb
  set x := r / b with hxdef
  have hx : 0 < x := div_pos hr hb
  have hx1 : x ≤ 1 := (div_le_one hb).2 hrb
  have e1 : (r + b) / b = 1 + x := by rw [hxdef]; field_simp; ring
  have e2 : (r + b) / r = (1 + x) / x := by rw [hxdef]; field_simp; ring
  have er : r = b * x := by rw [hxdef]; field_simp
  rw [e1, e2, Real.log_div (by linarith) hx.ne', er]
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
    linarith
  have h2 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have key : Real.log (1 + x) ≤ x * (Real.log (1 + x) - Real.log x) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hx1),
      mul_le_mul_of_nonneg_left h2 hx.le]
  calc b * Real.log (1 + x) ≤ b * (x * (Real.log (1 + x) - Real.log x)) :=
        mul_le_mul_of_nonneg_left key hb.le
    _ = b * x * (Real.log (1 + x) - Real.log x) := by ring

/-- `r log(B/r) ≥ log B` for an integer `1 ≤ r ≤ B/2` -/
lemma log_le_ent (r : ℕ) (B : ℝ) (hr : 1 ≤ r) (hrB : 2 * (r : ℝ) ≤ B) :
    Real.log B ≤ r * Real.log (B / r) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hB : 0 < B := by linarith
  have h2 : Real.log 2 ≤ Real.log (B / r) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hr0]; linarith)
  have hpow : r ≤ 2 ^ (r - 1) := by
    have := Nat.lt_two_pow_self (n := r - 1)
    omega
  have h3 : Real.log r ≤ ((r : ℝ) - 1) * Real.log 2 := by
    calc Real.log r ≤ Real.log ((2 : ℝ) ^ (r - 1)) :=
          Real.log_le_log hr0 (by exact_mod_cast hpow)
      _ = ((r - 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = ((r : ℝ) - 1) * Real.log 2 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have e : Real.log B = Real.log (B / r) + Real.log r := by
    rw [Real.log_div hB.ne' hr0.ne']; ring
  have hr1 : (0 : ℝ) ≤ r - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hr1]

/-- the size of `p` needed in Lemma 2 -/
lemma exists_p0 : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
    (3 : ℝ) ≤ p ∧ 14 ≤ Real.log p ∧ (p : ℝ) ^ ((1 : ℝ) / 10) * Real.log p ≤ p / 16 := by
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ 1 / 16 * x ^ ((9 : ℝ) / 10) := by
    have := (isLittleO_log_rpow_atTop (r := 9 / 10) (by norm_num)).bound
      (c := 1 / 16) (by norm_num)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have h2 : ∀ᶠ x : ℝ in atTop, (14 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 14
  have h3 : ∀ᶠ x : ℝ in atTop, (3 : ℝ) ≤ x := eventually_ge_atTop 3
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨⌈X⌉₊, fun p hp => ?_⟩
  have hpX : X ≤ p := (Nat.le_ceil X).trans (by exact_mod_cast hp)
  obtain ⟨hl, h14, h3'⟩ := hX p hpX
  refine ⟨h3', h14, ?_⟩
  have hp0 : (0 : ℝ) < p := by linarith
  calc (p : ℝ) ^ ((1 : ℝ) / 10) * Real.log p
      ≤ (p : ℝ) ^ ((1 : ℝ) / 10) * (1 / 16 * (p : ℝ) ^ ((9 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hp0.le _)
    _ = 1 / 16 * ((p : ℝ) ^ ((1 : ℝ) / 10) * (p : ℝ) ^ ((9 : ℝ) / 10)) := by ring
    _ = p / 16 := by
        rw [← Real.rpow_add hp0]
        norm_num
        ring

/-- (4) of Lemma 2 from the section bounds -/
theorem eq4_of_facts (p : ℝ) (k : ℕ) (hp3 : 3 ≤ p) (hL14 : 14 ≤ Real.log p)
    (hkL : (k : ℝ) * Real.log p ≤ p / 16) (hk : 16 ≤ k)
    (b r : ℕ) (hbr : (b : ℝ) + r = p ^ k) (e H : ℝ) (he : e = 0 ∨ e = 1)
    (hbe : e = 1 → 1 ≤ b) (hbe0 : e = 0 → 1 ≤ r)
    (F2 : (b : ℝ) * Real.log (p ^ k / b) ≤ H)
    (F2c : (r : ℝ) * Real.log (p ^ k / r) ≤ H)
    (F3 : 1 ≤ b → e = 0 → (b : ℝ) * Real.log (p ^ k / b) + 1 / 4 ≤ H)
    (F4 : 2 * p ^ k / p ≤ b → (b : ℝ) ≤ p ^ k / 2 →
      (b : ℝ) * Real.log (p ^ k / b) + b / 192 ≤ H)
    (F4c : 2 * p ^ k / p ≤ r → (r : ℝ) ≤ p ^ k / 2 →
      (r : ℝ) * Real.log (p ^ k / r) + r / 192 ≤ H)
    (F6 : (r : ℝ) < p - 1 → r ≤ 1 ∧ (r = 1 → e = 0))
    (A t : ℝ) (hA : A = p ^ k - 1) (ht : t = (b - e) / A) :
    A * (t * Real.log (1 / t)) +
        Real.log p * ((k + 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
      H + (k - 1 / 2) * Real.log p * (e - t) := by
  set B : ℝ := p ^ k with hBdef
  set L := Real.log p with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hB16 : p ^ 16 ≤ B := pow_le_pow_right₀ hp1 hk
  have hp2pos : 0 < p ^ 2 := by positivity
  have hB6 : 6 * p ^ 2 ≤ B := by
    have h3 : (3 : ℝ) ^ 14 ≤ p ^ 14 := pow_le_pow_left₀ (by norm_num) hp3 14
    have h16 : p ^ 16 = p ^ 14 * p ^ 2 := by ring
    have h4 : (3 : ℝ) ^ 14 * p ^ 2 ≤ p ^ 14 * p ^ 2 := mul_le_mul_of_nonneg_right h3 hp2pos.le
    have h5 : (6 : ℝ) * p ^ 2 ≤ 3 ^ 14 * p ^ 2 := by
      have : (6 : ℝ) ≤ 3 ^ 14 := by norm_num
      exact mul_le_mul_of_nonneg_right this hp2pos.le
    linarith
  have hp9 : (9 : ℝ) ≤ p ^ 2 := by nlinarith
  have hBpos : 0 < B := by linarith
  have hApos : 0 < A := by rw [hA]; linarith
  have hBA : B ≤ 2 * A := by rw [hA]; linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkL0 : 0 ≤ (k : ℝ) * L := mul_nonneg hk0 hL0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hLk : L ≤ (k : ℝ) * L := by
    have := mul_le_mul_of_nonneg_right hk1 hL0
    linarith
  set a : ℝ := b - e with hadef
  have ha0 : 0 ≤ a := by
    rcases he with rfl | rfl
    · simp [hadef]
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hbe rfl
      simp only [hadef]; linarith
  have haA : a ≤ A := by
    rcases he with rfl | rfl
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hbe0 rfl
      simp only [hadef, hA]; linarith
    · simp only [hadef, hA]; linarith
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg ha0 hApos.le
  have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one hApos).2 haA
  have hLt : 0 ≤ L * t := mul_nonneg hL0 ht0
  have hent : A * (t * Real.log (1 / t)) = a * Real.log (A / a) := by
    rcases ha0.eq_or_lt with h | h
    · rw [ht, ← h]; simp
    · rw [ht, one_div_div]; field_simp
  rw [hent]
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hR1 : a * Real.log (A / a) ≤ b * Real.log (B / b) := by
    have := SPRegAna.ent_mono a A e he ha0 haA hApos
    have e1 : a + e = b := by simp [hadef]
    have e2 : A + 1 = B := by rw [hA]; ring
    rwa [e1, e2] at this
  set X := H - a * Real.log (A / a) with hXdef
  suffices hX : (e = 0 → (k - 1 / 8) * L * t ≤ X) ∧ (e = 1 → 7 / 8 * L * (1 - t) ≤ X) by
    rcases he with rfl | rfl
    · have h1 := hX.1 rfl
      have h2 : 0 ≤ L * t * t := mul_nonneg hLt ht0
      have e1 : L * ((k + 1 / 4) * 0 * (1 - t) + 1 / 4 * (1 - 0) * t + 1 / 8 * t * (1 - t)) =
          (k - 1 / 8) * L * t + (k - 1 / 2) * L * (0 - t) - 1 / 8 * (L * t * t) := by ring
      rw [e1]
      linarith
    · have h1 := hX.2 rfl
      have h2 : 0 ≤ L * ((1 - t) * (1 - t)) := mul_nonneg hL0 (mul_self_nonneg _)
      have e1 : L * ((k + 1 / 4) * 1 * (1 - t) + 1 / 4 * (1 - 1) * t + 1 / 8 * t * (1 - t)) =
          7 / 8 * L * (1 - t) + (k - 1 / 2) * L * (1 - t) - 1 / 8 * (L * ((1 - t) * (1 - t))) := by
        ring
      rw [e1]
      linarith
  have huni : p / 16 ≤ X → (e = 0 → (k - 1 / 8) * L * t ≤ X) ∧
      (e = 1 → 7 / 8 * L * (1 - t) ≤ X) := by
    intro h
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h1 : (k - 1 / 8) * L * t = k * L * t - 1 / 8 * (L * t) := by ring
      have h2 : (k : ℝ) * L * t ≤ k * L := by
        have := mul_le_mul_of_nonneg_left ht1 hkL0
        linarith
      linarith
    · have h1 : 7 / 8 * L * (1 - t) = 7 / 8 * L - 7 / 8 * (L * t) := by ring
      linarith
  have hBp : p / 16 ≤ B / (96 * p) := by
    rw [le_div_iff₀ (by positivity)]
    have : p / 16 * (96 * p) = 6 * p ^ 2 := by ring
    linarith
  rcases Nat.eq_zero_or_pos b with hbz | hbpos
  · -- `S = ∅`
    have he0 : e = 0 := by
      rcases he with h | h
      · exact h
      · have := hbe h; omega
    have hbz' : (b : ℝ) = 0 := by exact_mod_cast hbz
    have ha : a = 0 := by simp [hadef, hbz', he0]
    rw [hbz', zero_mul] at F2
    refine ⟨fun _ => ?_, fun h => absurd (he0.symm.trans h) zero_ne_one⟩
    have htt : t = 0 := by rw [ht, ha, zero_div]
    rw [hXdef, ha, htt, zero_mul, sub_zero, mul_zero]
    exact F2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hbpos
  by_cases hsmall : (b : ℝ) < 2 * B / p
  · rcases he with rfl | rfl
    · refine ⟨fun _ => ?_, fun h => absurd h zero_ne_one⟩
      have h3 := F3 hbpos rfl
      have hX : 1 / 4 ≤ X := by rw [hXdef]; linarith
      have hta : t * A = b := by
        rw [ht, div_mul_cancel₀ _ hApos.ne']; simp [hadef]
      have ht4 : t * p < 4 := by
        have h1 : (b : ℝ) * p < 2 * B := by rwa [lt_div_iff₀ hp0] at hsmall
        have h2 : t * p * A < 4 * A := by
          calc t * p * A = (t * A) * p := by ring
            _ = b * p := by rw [hta]
            _ < 2 * B := h1
            _ ≤ 4 * A := by linarith
        exact lt_of_mul_lt_mul_right h2 hApos.le
      have h5 : (k - 1 / 8) * L * t = k * L * t - 1 / 8 * (L * t) := by ring
      have h6 : (k : ℝ) * L * t ≤ p / 16 * t := mul_le_mul_of_nonneg_right hkL ht0
      have h7 : p / 16 * t = t * p / 16 := by ring
      linarith
    · refine ⟨fun h => absurd h one_ne_zero, fun _ => ?_⟩
      have hgap := SPRegAna.ent_gap a A ha0 haA hApos
      have e1 : a + 1 = b := by simp [hadef]
      have e2 : A + 1 = B := by rw [hA]; ring
      rw [e1, e2] at hgap
      have hBb : p / 2 < B / b := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        rw [lt_div_iff₀ hp0] at hsmall
        linarith
      have hlogBb : L - Real.log 2 ≤ Real.log (B / b) := by
        have := Real.log_le_log (by positivity) hBb.le
        rwa [Real.log_div hp0.ne' (by norm_num)] at this
      have h1t : 7 / 8 * L * (1 - t) = 7 / 8 * L - 7 / 8 * (L * t) := by ring
      rw [hXdef]
      linarith
  push Not at hsmall
  by_cases hhalf : (b : ℝ) ≤ B / 2
  · apply huni
    have h4 := F4 hsmall hhalf
    have h5 : B / (96 * p) ≤ b / 192 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ hp0] at hsmall
      linarith
    rw [hXdef]
    linarith
  push Not at hhalf
  rcases Nat.eq_zero_or_pos r with hrz | hrpos
  · -- `S` is everything
    have he1 : e = 1 := by
      rcases he with h | h
      · have := hbe0 h; omega
      · exact h
    have hrz' : (r : ℝ) = 0 := by exact_mod_cast hrz
    have hbB : (b : ℝ) = B := by linarith
    have ha : a = A := by simp only [hadef, hbB, he1, hA]
    refine ⟨fun h => absurd (he1.symm.trans h) one_ne_zero, fun _ => ?_⟩
    have htt : t = 1 := by rw [ht, ha, div_self hApos.ne']
    rw [hXdef, htt, ha, div_self hApos.ne', Real.log_one, mul_zero, sub_zero, sub_self,
      mul_zero]
    rw [hbB, div_self hBpos.ne', Real.log_one, mul_zero] at F2
    exact F2
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have hrb : (r : ℝ) ≤ b := by linarith
  by_cases hr2 : 2 * B / p ≤ r
  · apply huni
    have h4 := F4c hr2 (by linarith)
    have hswap := SPRegAna.ent_swap (r : ℝ) b (by linarith) hrb
    rw [show (r : ℝ) + b = B by linarith] at hswap
    have h5 : B / (96 * p) ≤ r / 192 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ hp0] at hr2
      linarith
    rw [hXdef]
    linarith
  push Not at hr2
  by_cases hrp : p - 1 ≤ r
  · apply huni
    have hc := SPRegAna.ent_le_compl b B (by linarith) (by linarith)
    have hBr : p / 2 < B / r := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      rw [lt_div_iff₀ hp0] at hr2
      linarith
    have hlogBr : L - Real.log 2 ≤ Real.log (B / r) := by
      have := Real.log_le_log (by positivity) hBr.le
      rwa [Real.log_div hp0.ne' (by norm_num)] at this
    have hpos : 1 / 8 ≤ Real.log (B / r) - 1 := by linarith
    have h1 : (p - 1) * (1 / 8) ≤ r * (Real.log (B / r) - 1) :=
      mul_le_mul hrp hpos (by norm_num) hr0
    have h2 : p / 16 ≤ (p - 1) * (1 / 8) := by linarith
    have h3 : B - b = r := by linarith
    have h4 : r * (Real.log (B / r) - 1) = r * Real.log (B / r) - r := by ring
    rw [hXdef]
    linarith
  · push Not at hrp
    obtain ⟨hr1', hre⟩ := F6 hrp
    have hreq : r = 1 := by omega
    have he0 : e = 0 := hre hreq
    have hr1'' : (r : ℝ) = 1 := by exact_mod_cast hreq
    refine ⟨fun _ => ?_, fun h => absurd (he0.symm.trans h) zero_ne_one⟩
    have hbA : (b : ℝ) = A := by rw [hA]; linarith
    have ha : a = A := by simp only [hadef, hbA, he0, sub_zero]
    have htt : t = 1 := by rw [ht, ha, div_self hApos.ne']
    rw [hXdef, htt, ha, div_self hApos.ne', Real.log_one, mul_zero, sub_zero, mul_one]
    rw [hr1'', one_mul, div_one, hBdef, Real.log_pow] at F2c
    have : (k - 1 / 8) * L = k * L - 1 / 8 * L := by ring
    linarith

/-- (5) of Lemma 2 from the section bound (2) -/
theorem eq5_of_facts (p : ℝ) (w : ℕ) (hp3 : 3 ≤ p) (hw : 2 ≤ w)
    (b r : ℕ) (hbr : (b : ℝ) + r = p ^ w) (e H : ℝ) (he : e = 0 ∨ e = 1)
    (hbe : e = 1 → 1 ≤ b) (hbe0 : e = 0 → 1 ≤ r)
    (F2 : (b : ℝ) * Real.log (p ^ w / b) ≤ H)
    (F2c : (r : ℝ) * Real.log (p ^ w / r) ≤ H) (t : ℝ) (ht : t = (b - e) / (p ^ w - 1)) :
    Real.log p * ((2 * w - 1 / 4) * e * (1 - t) + 1 / 4 * (1 - e) * t) ≤
      H + (w - 1 / 4) * Real.log p * (e - t) := by
  set B : ℝ := p ^ w with hBdef
  set L := Real.log p with hLdef
  have hp0 : 0 < p := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hB9 : 9 ≤ B := by
    have : p ^ 2 ≤ p ^ w := pow_le_pow_right₀ (by linarith) hw
    nlinarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hApos : 0 < B - 1 := by linarith
  have ha0 : 0 ≤ (b : ℝ) - e := by
    rcases he with rfl | rfl
    · simpa using hb0
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hbe rfl
      linarith
  have haA : (b : ℝ) - e ≤ B - 1 := by
    rcases he with rfl | rfl
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hbe0 rfl
      linarith
    · linarith
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg ha0 hApos.le
  have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one hApos).2 haA
  have hw0 : (0 : ℝ) ≤ w := by positivity
  -- the bound `H ≥ w L` away from the trivial sections
  have hmain : (1 ≤ b ∧ 1 ≤ r) → (w : ℝ) * L ≤ H := by
    rintro ⟨hb1, hr1⟩
    have hlogB : Real.log B = w * L := by rw [hBdef, Real.log_pow]
    rw [← hlogB]
    rcases le_total b r with hbr' | hbr'
    · have h2 : 2 * (b : ℝ) ≤ B := by
        have : (b : ℝ) ≤ r := by exact_mod_cast hbr'
        linarith
      exact (SPRegAna.log_le_ent b B hb1 h2).trans F2
    · have h2 : 2 * (r : ℝ) ≤ B := by
        have : (r : ℝ) ≤ b := by exact_mod_cast hbr'
        linarith
      exact (SPRegAna.log_le_ent r B hr1 h2).trans F2c
  rcases Nat.eq_zero_or_pos b with hbz | hbpos
  · have he0 : e = 0 := by
      rcases he with h | h
      · exact h
      · have := hbe h; omega
    have hbz' : (b : ℝ) = 0 := by exact_mod_cast hbz
    have htt : t = 0 := by rw [ht, hbz', he0]; simp
    rw [hbz', zero_mul] at F2
    rw [htt, he0]
    simp only [mul_zero, sub_zero, zero_mul, mul_one, add_zero]
    linarith
  rcases Nat.eq_zero_or_pos r with hrz | hrpos
  · have he1 : e = 1 := by
      rcases he with h | h
      · have := hbe0 h; omega
      · exact h
    have hrz' : (r : ℝ) = 0 := by exact_mod_cast hrz
    have hbB : (b : ℝ) = B := by linarith
    have htt : t = 1 := by rw [ht, hbB, he1, div_self hApos.ne']
    rw [hbB, div_self (by positivity), Real.log_one, mul_zero] at F2
    rw [htt, he1]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    linarith
  have hH := hmain ⟨hbpos, hrpos⟩
  rcases he with rfl | rfl
  · nlinarith [mul_le_mul_of_nonneg_left ht1 (mul_nonneg hw0 hL0)]
  · nlinarith [mul_nonneg (mul_nonneg hw0 hL0) ht0]

/-- turning `1/G ≤ θ^b e^{-δ}` into a bound for `log G` -/
lemma log_bound (G θ δ : ℝ) (b : ℕ) (hG : 0 < G) (hθ : 0 < θ)
    (h : 1 / G ≤ θ ^ b * Real.exp (-δ)) : δ + b * Real.log (1 / θ) ≤ Real.log G := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    one_div, Real.log_inv] at h1
  rw [one_div, Real.log_inv]
  linarith

end SPRegAna
end SpherePack
