import SpherePack.SPReg

/-!
# Auxiliary lemmas for Lemma 2 (§1.3 of the proof)

Real inequalities (`ent_le`, `ent_le_add_one`, `ent_cmp`, `ent_le_sub`), the two numerical cores
`core4`, `core5` for (4) and (5), and the combinatorial facts about line unions that feed them.
-/

open Real
noncomputable section
namespace SpherePack.Lem2Aux

open SPReg

/-! ### Entropy inequalities -/

/-- `a log(A/a) ≤ b log(B/b)` for `b = a + e`, `B = A + 1`, `e ∈ {0,1}`. -/
lemma ent_le {a A e : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (he : e = 0 ∨ e = 1) :
    a * Real.log (A / a) ≤ (a + e) * Real.log ((A + 1) / (a + e)) := by
  rcases he with rfl | rfl
  · rw [add_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (by linarith) ha')
        (div_le_div_of_nonneg_right (by linarith) ha)) ha
  · rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_mul, zero_add, one_mul, div_one]
      exact Real.log_nonneg (by linarith)
    · have hA : 0 < A := by linarith
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (A + 1) / (a + 1) by positivity)
      have h2 := Real.one_sub_inv_le_log_of_pos
        (show 0 < a * (A + 1) / (A * (a + 1)) by positivity)
      have e2 : Real.log (a * (A + 1) / (A * (a + 1))) =
          Real.log ((A + 1) / (a + 1)) - Real.log (A / a) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp
      rw [inv_div] at h1 h2
      rw [e2] at h2
      have k1 : 1 - (a + 1) / (A + 1) = (A - a) / (A + 1) := by field_simp; ring
      have k2 : a * (1 - A * (a + 1) / (a * (A + 1))) = -((A - a) / (A + 1)) := by
        field_simp; ring
      have h3 := mul_le_mul_of_nonneg_left h2 ha
      rw [k2] at h3
      rw [k1] at h1
      linarith

/-- `a log(A/a) ≤ a log((A+1)/(a+1)) + 1`. -/
lemma ent_le_add_one {a A : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) :
    a * Real.log (A / a) ≤ a * Real.log ((A + 1) / (a + 1)) + 1 := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · have hA : 0 < A := by linarith
    have h1 := Real.log_le_sub_one_of_pos (show 0 < A * (a + 1) / (a * (A + 1)) by positivity)
    have e1 : Real.log (A * (a + 1) / (a * (A + 1))) =
        Real.log (A / a) - Real.log ((A + 1) / (a + 1)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have k : a * (A * (a + 1) / (a * (A + 1)) - 1) = (A - a) / (A + 1) := by field_simp; ring
    rw [k] at h2
    have k' : (A - a) / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

/-- `b log(B/b) ≤ r log(B/r)` for `0 < r ≤ b`, `B = r + b`. -/
lemma ent_cmp {r b B : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hB : B = r + b) :
    b * Real.log (B / b) ≤ r * Real.log (B / r) := by
  subst hB
  have hb : 0 < b := by linarith
  have hl : Real.log ((r + b) / r) = Real.log ((r + b) / b) + Real.log (b / r) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < b / r by positivity)
  rw [inv_div] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (r + b) / b by positivity)
  have k2 : (r + b) / b - 1 = r / b := by field_simp; ring
  rw [k2] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hr.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ b - r)
  have k : (b - r) * (r / b) = r * (1 - r / b) := by field_simp
  rw [k] at h4
  rw [hl]
  nlinarith

/-- `b log(B/b) ≤ B - b`. -/
lemma ent_le_sub {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : b * Real.log (B / b) ≤ B - b := by
  have h := Real.log_le_sub_one_of_pos (show 0 < B / b by positivity)
  have h2 := mul_le_mul_of_nonneg_left h hb.le
  have k : b * (B / b - 1) = B - b := by field_simp
  linarith

/-! ### Numerical cores -/

/-- Size facts for `p = u^6`, `u ≥ 576`, `0 ≤ k ≤ u^4`. -/
lemma numerics {u P k : ℝ} (hu : 576 ≤ u) (hP : P = u ^ 6) (hku : k ≤ u ^ 4) :
    2 ≤ P ∧ 16 ≤ Real.log P ∧ 16 * (k * Real.log P) ≤ P ∧ k * Real.log P ≤ P / 96 ∧
      2 * k ≤ P - 1 ∧ k * Real.log P ≤ (P - 1) * Real.log 2 := by
  have hu0 : 0 < u := by linarith
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hu5 : 576 * u ^ 4 ≤ u ^ 5 := by
    have := mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ u ^ 4)
    linarith [show u * u ^ 4 = u ^ 5 by ring]
  have hu6 : 576 * u ^ 5 ≤ P := by
    have := mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ u ^ 5)
    rw [hP]; linarith [show u * u ^ 5 = u ^ 6 by ring]
  have hlogP : Real.log P = 6 * Real.log u := by rw [hP, Real.log_pow]; norm_num
  have hlogu : Real.log u ≤ u := by have := Real.log_le_sub_one_of_pos hu0; linarith
  have hL0 : 0 ≤ Real.log P := by rw [hlogP]; have := Real.log_nonneg (by linarith : (1:ℝ) ≤ u); linarith
  have hLu : Real.log P ≤ 6 * u := by rw [hlogP]; linarith
  have hkL : k * Real.log P ≤ 6 * u ^ 5 := by
    have := mul_le_mul hku hLu hL0 (by positivity)
    linarith [show u ^ 4 * (6 * u) = 6 * u ^ 5 by ring]
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hP1 : 1 ≤ P - 1 := by linarith
  refine ⟨by linarith, ?_, by linarith, by linarith, by linarith, ?_⟩
  · rw [hlogP]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16:ℝ) ≤ u by linarith)
    linarith [Real.log_two_gt_d9]
  · have := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ P - 1 by linarith)
    linarith

/-- The two bounds behind (4) and the bound for `Λ⁻(k)`: with `X = H_R(S) - A t log(1/t)`,
`X ≥ k L t` if `e = 0` and `X ≥ (7/8) L (1 - t)` if `e = 1`. -/
lemma core4main {P B b H e A t : ℝ} {k : ℕ} (hk : 2 ≤ k) (hP2 : 2 ≤ P)
    (N2 : (k:ℝ) * Real.log P ≤ P / 96)
    (N3 : 2 * (k:ℝ) ≤ P - 1) (N4 : 16 ≤ Real.log P)
    (hB : B = P ^ k) (hA : A = B - 1) (ht : t = (b - e) / A)
    (he : e = 0 ∨ e = 1) (heb : e ≤ b)
    (hcases : (b = B ∧ e = 1) ∨ (b = B - 1 ∧ e = 0) ∨ b ≤ B - (P - 1))
    (F1 : b * Real.log (B / b) ≤ H)
    (F2 : 0 < b → e = 0 → b * Real.log (B / b) + 1 / 4 ≤ H)
    (F3 : 2 * B / P ≤ b → b ≤ B / 2 → b * Real.log (B / b) + b / 192 ≤ H)
    (F4 : (B - b) * Real.log (B / (B - b)) ≤ H)
    (F5 : 2 * B / P ≤ B - b → B - b ≤ B / 2 →
      (B - b) * Real.log (B / (B - b)) + (B - b) / 192 ≤ H) :
    (e = 0 → (k:ℝ) * Real.log P * t ≤ H - A * (t * Real.log (1 / t))) ∧
      (e = 1 → 7 / 8 * Real.log P * (1 - t) ≤ H - A * (t * Real.log (1 / t))) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hL0 : 0 ≤ Real.log P := by linarith
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hBP : P ^ 2 ≤ B := by
    rw [hB]; exact pow_le_pow_right₀ hP1 (by omega)
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  have hB2 : 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hA0 : 0 < A := by rw [hA]; linarith
  have he0 : 0 ≤ e := by rcases he with rfl | rfl <;> norm_num
  have he1 : e ≤ 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, ha_def⟩ : ∃ a, a = b - e := ⟨_, rfl⟩
  rw [← ha_def] at ht
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith
  have haA : a ≤ A := by
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · rw [ha_def, hA, h1, h2]
    · rw [ha_def, hA, h1, h2]; ring_nf; rfl
    · rw [ha_def, hA]; linarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hA0]; exact haA
  have hφ : A * (t * Real.log (1 / t)) = a * Real.log (A / a) := by
    rw [ht, one_div_div]; field_simp
  rw [hφ]
  have hent : a * Real.log (A / a) ≤ b * Real.log (B / b) := by
    have := ent_le ha0 haA he
    have e1 : a + e = b := by rw [ha_def]; ring
    have e2 : A + 1 = B := by rw [hA]; ring
    rwa [e1, e2] at this
  have hX0 : 0 ≤ H - a * Real.log (A / a) := by linarith
  have hLt : 0 ≤ Real.log P * t := mul_nonneg hL0 ht0
  have hR1 : (k:ℝ) * Real.log P * t ≤ k * Real.log P := by
    have : 0 ≤ (k:ℝ) * Real.log P * (1 - t) :=
      mul_nonneg (mul_nonneg (by positivity) hL0) (by linarith)
    linarith
  have hR2 : 7 / 8 * Real.log P * (1 - t) ≤ k * Real.log P := by
    have := mul_le_mul_of_nonneg_right hk' hL0
    linarith
  have big : (k:ℝ) * Real.log P ≤ H - a * Real.log (A / a) →
      (e = 0 → (k:ℝ) * Real.log P * t ≤ H - a * Real.log (A / a)) ∧
      (e = 1 → 7 / 8 * Real.log P * (1 - t) ≤ H - a * Real.log (A / a)) :=
    fun h => ⟨fun _ => hR1.trans h, fun _ => hR2.trans h⟩
  have h2BP : 2 * P ≤ 2 * B / P := by
    rw [le_div_iff₀ hP0]; linarith [show 2 * P * P = 2 * P ^ 2 by ring]
  by_cases hsmall : b < 2 * B / P
  · have hbP : b * P < 2 * B := (lt_div_iff₀ hP0).1 hsmall
    rcases (show (0:ℝ) ≤ b by linarith).eq_or_lt with hb0 | hbpos
    · have he' : e = 0 := by linarith
      refine ⟨fun _ => ?_, fun h => by rw [he'] at h; norm_num at h⟩
      have : t = 0 := by rw [ht, ha_def, ← hb0, he']; simp
      rw [this, mul_zero]; exact hX0
    · refine ⟨fun he' => ?_, fun he' => ?_⟩
      · have h1 := F2 hbpos he'
        have hab : a = b := by rw [ha_def, he', sub_zero]
        have htP : t * P ≤ 4 := by
          rw [ht, hab, div_mul_eq_mul_div, div_le_iff₀ hA0, hA]; linarith
        have hkLt : (k:ℝ) * Real.log P * t ≤ 1 / 4 := by
          have h1' : (k:ℝ) * Real.log P * (t * P) ≤ (k:ℝ) * Real.log P * 4 :=
            mul_le_mul_of_nonneg_left htP (by positivity)
          by_contra hc
          rw [not_le] at hc
          have := mul_lt_mul_of_pos_right hc hP0
          linarith
        linarith
      · have hab : b = a + 1 := by rw [ha_def, he']; ring
        have hBA : B = A + 1 := by rw [hA]; ring
        have h2 := ent_le_add_one ha0 haA
        rw [← hab, ← hBA] at h2
        have hlogBb : Real.log P - Real.log 2 ≤ Real.log (B / b) := by
          rw [← Real.log_div hP0.ne' two_ne_zero]
          apply Real.log_le_log (by positivity)
          rw [div_le_div_iff₀ two_pos hbpos]; linarith
        have : b * Real.log (B / b) - a * Real.log (B / b) = Real.log (B / b) := by
          rw [hab]; ring
        linarith
  · rw [not_lt] at hsmall
    by_cases hhalf : b ≤ B / 2
    · apply big
      have h1 := F3 hsmall hhalf
      linarith
    · rw [not_le] at hhalf
      rcases hcases with ⟨hbB, he1'⟩ | ⟨hbB, he0'⟩ | hbr
      · refine ⟨fun h => by rw [h] at he1'; norm_num at he1', fun _ => ?_⟩
        have : t = 1 := by
          rw [ht, ha_def, hbB, he1', hA, div_self (show B - 1 ≠ 0 by linarith)]
        rw [this, sub_self, mul_zero]; exact hX0
      · apply big
        have haA' : a = A := by rw [ha_def, hbB, he0', hA]; ring
        rw [haA', div_self hA0.ne', Real.log_one, mul_zero, sub_zero]
        have h4 := F4
        rw [hbB, show B - (B - 1) = 1 by ring, one_mul, div_one, hB, Real.log_pow] at h4
        exact h4
      · have hr0 : P - 1 ≤ B - b := by linarith
        by_cases hr : 2 * B / P ≤ B - b
        · apply big
          have h1 := F5 hr (by linarith)
          have hcmp := ent_cmp (r := B - b) (b := b) (B := B) (by linarith) (by linarith)
            (by ring)
          linarith
        · rw [not_le] at hr
          apply big
          have hrP : (B - b) * P < 2 * B := (lt_div_iff₀ hP0).1 hr
          have hr' : 0 < B - b := by linarith
          have h4 := F4
          have hsub := ent_le_sub (b := b) (B := B) (by linarith) hB0
          have hlogBr : Real.log P - Real.log 2 ≤ Real.log (B / (B - b)) := by
            rw [← Real.log_div hP0.ne' two_ne_zero]
            apply Real.log_le_log (by positivity)
            rw [div_le_div_iff₀ two_pos hr']; linarith
          have hu : Real.log P / 2 ≤ Real.log (B / (B - b)) - 1 := by linarith
          have hprod : (P - 1) * (Real.log P / 2) ≤ (B - b) * (Real.log (B / (B - b)) - 1) :=
            mul_le_mul hr0 hu (by positivity) (by linarith)
          have := mul_le_mul_of_nonneg_right N3 hL0
          linarith

/-- The numerical core of (4). -/
lemma core4 {P B b H e A t : ℝ} {k : ℕ} (hk : 2 ≤ k) (hP2 : 2 ≤ P)
    (N2 : (k:ℝ) * Real.log P ≤ P / 96)
    (N3 : 2 * (k:ℝ) ≤ P - 1) (N4 : 16 ≤ Real.log P)
    (hB : B = P ^ k) (hA : A = B - 1) (ht : t = (b - e) / A)
    (he : e = 0 ∨ e = 1) (heb : e ≤ b)
    (hcases : (b = B ∧ e = 1) ∨ (b = B - 1 ∧ e = 0) ∨ b ≤ B - (P - 1))
    (F1 : b * Real.log (B / b) ≤ H)
    (F2 : 0 < b → e = 0 → b * Real.log (B / b) + 1 / 4 ≤ H)
    (F3 : 2 * B / P ≤ b → b ≤ B / 2 → b * Real.log (B / b) + b / 192 ≤ H)
    (F4 : (B - b) * Real.log (B / (B - b)) ≤ H)
    (F5 : 2 * B / P ≤ B - b → B - b ≤ B / 2 →
      (B - b) * Real.log (B / (B - b)) + (B - b) / 192 ≤ H) :
    A * (t * Real.log (1 / t)) + Real.log P * (((k:ℝ) + 1 / 4) * e * (1 - t) +
      1 / 4 * (1 - e) * t + 1 / 8 * t * (1 - t)) ≤
      H + ((k:ℝ) - 1 / 2) * Real.log P * (e - t) := by
  have main := core4main hk hP2 N2 N3 N4 hB hA ht he heb hcases F1 F2 F3 F4 F5
  have hL0 : 0 ≤ Real.log P := by linarith
  have hBP : P ≤ B := by rw [hB]; exact le_self_pow₀ (by linarith) (by omega)
  have hA0 : 0 < A := by rw [hA]; linarith
  have ht0 : 0 ≤ t := by
    rw [ht]; exact div_nonneg (by linarith) hA0.le
  rcases he with rfl | rfl
  · have := main.1 rfl
    linarith [mul_nonneg hL0 (sq_nonneg t), mul_nonneg hL0 ht0]
  · have := main.2 rfl
    linarith [mul_nonneg hL0 (sq_nonneg (1 - t))]

/-- The numerical core of (5) (any `η`). -/
lemma core5 {P B b H e A t η : ℝ} {w : ℕ} (hP2 : 2 ≤ P)
    (N5 : (w:ℝ) * Real.log P ≤ (P - 1) * Real.log 2)
    (hB : B = P ^ w) (hw : 1 ≤ w) (hA : A = B - 1) (ht : t = (b - e) / A)
    (he : e = 0 ∨ e = 1) (heb : e ≤ b) (hbB : b ≤ B) (hfull : b = B → e = 1)
    (he0 : e = 0 → b ≤ B - 1)
    (hS : b = 0 ∨ b = 1 ∨ P - 1 ≤ b) (hSc : B - b = 0 ∨ B - b = 1 ∨ P - 1 ≤ B - b)
    (F1 : b * Real.log (B / b) ≤ H) (F4 : (B - b) * Real.log (B / (B - b)) ≤ H) :
    Real.log P * ((2 * (w:ℝ) - η) * e * (1 - t) + η * (1 - e) * t) ≤
      H + ((w:ℝ) - η) * Real.log P * (e - t) := by
  have hw0 : (0:ℝ) ≤ w := by positivity
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hL0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hBP : P ≤ B := by rw [hB]; exact le_self_pow₀ hP1 (by omega)
  have hB0 : 0 < B := by linarith
  have hlogB : Real.log B = w * Real.log P := by rw [hB, Real.log_pow]
  have hH0 : 0 ≤ H := by
    rcases (show (0:ℝ) ≤ b by linarith [show (0:ℝ) ≤ e by rcases he with rfl | rfl <;> norm_num]).eq_or_lt
      with hb | hb
    · rw [← hb] at F1; simpa using F1
    · have : 0 ≤ Real.log (B / b) := Real.log_nonneg (by rw [one_le_div hb]; linarith)
      have := mul_nonneg hb.le this
      linarith
  have hHB : 0 < b → b < B → (w:ℝ) * Real.log P ≤ H := by
    intro hb hbB'
    rcases hS with h | h | h
    · linarith
    · rw [h, one_mul, div_one, hlogB] at F1; exact F1
    · rcases hSc with h' | h' | h'
      · linarith
      · rw [h', one_mul, div_one, hlogB] at F4; exact F4
      · by_cases hh : b ≤ B / 2
        · have h2 : Real.log 2 ≤ Real.log (B / b) :=
            Real.log_le_log two_pos (by rw [le_div_iff₀ hb]; linarith)
          have : (P - 1) * Real.log 2 ≤ b * Real.log (B / b) :=
            mul_le_mul h h2 (Real.log_nonneg one_le_two) (by linarith)
          linarith
        · rw [not_le] at hh
          have hr : 0 < B - b := by linarith
          have h2 : Real.log 2 ≤ Real.log (B / (B - b)) :=
            Real.log_le_log two_pos (by rw [le_div_iff₀ hr]; linarith)
          have : (P - 1) * Real.log 2 ≤ (B - b) * Real.log (B / (B - b)) :=
            mul_le_mul h' h2 (Real.log_nonneg one_le_two) (by linarith)
          linarith
  have hwL : 0 ≤ (w:ℝ) * Real.log P := by positivity
  rcases he with rfl | rfl
  · have hb1 := he0 rfl
    have hA0 : 0 < A := by rw [hA]; linarith
    have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg <;> linarith
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hA0, hA]; linarith
    suffices h : (w:ℝ) * Real.log P * t ≤ H by linarith
    rcases (show (0:ℝ) ≤ b by linarith).eq_or_lt with hb | hb
    · have : t = 0 := by rw [ht, ← hb]; simp
      rw [this, mul_zero]; exact hH0
    · have := hHB hb (by linarith)
      have := mul_nonneg hwL (show 0 ≤ 1 - t by linarith)
      linarith
  · have hA0 : 0 < A := by rw [hA]; linarith
    have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg <;> linarith
    suffices h : (w:ℝ) * Real.log P * (1 - t) ≤ H by linarith
    rcases hbB.eq_or_lt with hb | hb
    · have : t = 1 := by rw [ht, hb, hA, div_self (by linarith)]
      rw [this, sub_self, mul_zero]; exact hH0
    · have := hHB (by linarith) hb
      have := mul_nonneg hwL ht0
      linarith

/-! ### Line unions -/

variable {p : ℕ} [Fact p.Prime] {v : ℕ}

lemma card_Ag : Fintype.card (Ag p v) = p ^ v := by
  simp [Ag, ZMod.card]

lemma card_compl_real (S : Finset (Ag p v)) : ((Sᶜ.card : ℕ) : ℝ) = (p : ℝ) ^ v - S.card := by
  have h := Finset.card_add_card_compl S
  rw [card_Ag] at h
  have : ((S.card : ℕ) : ℝ) + Sᶜ.card = (p : ℝ) ^ v := by exact_mod_cast h
  linarith

lemma card_le_real (S : Finset (Ag p v)) : (S.card : ℝ) ≤ (p : ℝ) ^ v := by
  have := card_compl_real S
  have : (0:ℝ) ≤ Sᶜ.card := Nat.cast_nonneg _
  linarith

lemma isLineUnion_compl {S : Finset (Ag p v)} (hS : IsLineUnion p v S) :
    IsLineUnion p v Sᶜ := by
  intro l hl c hc
  rw [Finset.mem_compl] at hl ⊢
  intro h
  apply hl
  have := hS _ h c⁻¹ (inv_ne_zero hc)
  rwa [inv_smul_smul₀ hc] at this

lemma card_ge_of_mem {T : Finset (Ag p v)} (hT : IsLineUnion p v T) {l : Ag p v} (hl : l ∈ T)
    (hl0 : l ≠ 0) : p - 1 ≤ T.card := by
  classical
  have hinj : Function.Injective (fun c : ZMod p => c • l) := smul_left_injective (ZMod p) hl0
  have hsub : (Finset.univ.erase (0 : ZMod p)).image (fun c => c • l) ⊆ T := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact hT l hl c (Finset.ne_of_mem_erase hc)
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card] at this

lemma card_tri {T : Finset (Ag p v)} (hT : IsLineUnion p v T) :
    T.card = 0 ∨ T.card = 1 ∨ p - 1 ≤ T.card := by
  rcases Nat.lt_or_ge T.card 2 with h | h
  · omega
  · right; right
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h
    by_cases hx0 : x = 0
    · exact card_ge_of_mem hT hy (fun hy0 => hxy (hx0.trans hy0.symm))
    · exact card_ge_of_mem hT hx hx0

lemma card_tri_real {T : Finset (Ag p v)} (hT : IsLineUnion p v T) :
    (T.card : ℝ) = 0 ∨ (T.card : ℝ) = 1 ∨ (p : ℝ) - 1 ≤ T.card := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rcases card_tri hT with h | h | h
  · left; rw [h]; simp
  · right; left; rw [h]; simp
  · right; right
    have : ((p - 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast h
    rwa [Nat.cast_sub hp, Nat.cast_one] at this

lemma e_cases (S : Finset (Ag p v)) :
    (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 0 ∨ (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 1 := by
  split_ifs <;> simp

lemma e_le_card (S : Finset (Ag p v)) : (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) ≤ S.card := by
  split_ifs with h
  · exact_mod_cast Finset.card_pos.2 ⟨0, h⟩
  · positivity

lemma full_e (S : Finset (Ag p v)) :
    (S.card : ℝ) = (p : ℝ) ^ v → (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 1 := by
  intro h
  have : S = Finset.univ := Finset.eq_univ_of_card S (by rw [card_Ag]; exact_mod_cast h)
  simp [this]

lemma e0_le (S : Finset (Ag p v)) :
    (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 0 → (S.card : ℝ) ≤ (p : ℝ) ^ v - 1 := by
  intro he
  have h0 : (0 : Ag p v) ∉ S := by intro h; simp [h] at he
  have hlt : S.card < p ^ v := by rw [← card_Ag]; exact Finset.card_lt_univ_of_notMem h0
  have : ((S.card + 1 : ℕ) : ℝ) ≤ ((p ^ v : ℕ) : ℝ) := by exact_mod_cast hlt
  push_cast at this
  linarith

lemma cases_compl (hp : 3 ≤ p) (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    ((S.card : ℝ) = (p : ℝ) ^ v ∧ (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 1) ∨
      ((S.card : ℝ) = (p : ℝ) ^ v - 1 ∧ (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 0) ∨
      (S.card : ℝ) ≤ (p : ℝ) ^ v - ((p : ℝ) - 1) := by
  have hc := card_compl_real S
  rcases card_tri (isLineUnion_compl hS) with h | h | h
  · left
    have hSu : S = Finset.univ := (Finset.compl_eq_empty_iff S).1 (Finset.card_eq_zero.1 h)
    refine ⟨by rw [h] at hc; push_cast at hc; linarith, ?_⟩
    simp [hSu]
  · right; left
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h
    have hl0 : l = 0 := by
      by_contra hl0
      have := card_ge_of_mem (isLineUnion_compl hS) (show l ∈ Sᶜ by rw [hl]; simp) hl0
      omega
    have h0 : (0 : Ag p v) ∉ S := by
      have : (0 : Ag p v) ∈ Sᶜ := by rw [hl, hl0]; simp
      simpa using this
    refine ⟨by rw [h] at hc; push_cast at hc; linarith, by simp [h0]⟩
  · right; right
    have : ((p - 1 : ℕ) : ℝ) ≤ Sᶜ.card := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), hc] at this
    push_cast at this
    linarith

/-! ### The inputs from (2) and Lemma 1 -/

lemma F1 (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    (S.card : ℝ) * Real.log ((p : ℝ) ^ v / S.card) ≤ HR p v S := by
  have := Dgap_nonneg p v S hS; unfold Dgap at this; linarith

lemma F4 (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    ((p : ℝ) ^ v - S.card) * Real.log ((p : ℝ) ^ v / ((p : ℝ) ^ v - S.card)) ≤ HR p v S := by
  have := Dgap_nonneg p v Sᶜ (isLineUnion_compl hS)
  unfold Dgap at this
  rw [HR_compl p v S hS, card_compl_real] at this
  linarith

lemma F2 (hp : p ≠ 2) (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    0 < (S.card : ℝ) → (if (0 : Ag p v) ∈ S then (1:ℝ) else 0) = 0 →
      (S.card : ℝ) * Real.log ((p : ℝ) ^ v / S.card) + 1 / 4 ≤ HR p v S := by
  intro hpos he
  have hne : S.Nonempty := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h0 : (0 : Ag p v) ∉ S := by intro h; simp [h] at he
  have := lemma1_a p v S hS hne h0 hp
  unfold Dgap at this
  linarith

lemma F3 (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    2 * (p : ℝ) ^ v / p ≤ S.card → (S.card : ℝ) ≤ (p : ℝ) ^ v / 2 →
      (S.card : ℝ) * Real.log ((p : ℝ) ^ v / S.card) + S.card / 192 ≤ HR p v S := by
  intro h1 h2
  have := lemma1_b p v S hS h1 h2
  unfold Dgap at this
  linarith

lemma F5 (S : Finset (Ag p v)) (hS : IsLineUnion p v S) :
    2 * (p : ℝ) ^ v / p ≤ (p : ℝ) ^ v - S.card → (p : ℝ) ^ v - S.card ≤ (p : ℝ) ^ v / 2 →
      ((p : ℝ) ^ v - S.card) * Real.log ((p : ℝ) ^ v / ((p : ℝ) ^ v - S.card)) +
        ((p : ℝ) ^ v - S.card) / 192 ≤ HR p v S := by
  intro h1 h2
  have := lemma1_b p v Sᶜ (isLineUnion_compl hS) (by rw [card_compl_real]; exact h1)
    (by rw [card_compl_real]; exact h2)
  unfold Dgap at this
  rw [HR_compl p v S hS, card_compl_real] at this
  linarith

end SpherePack.Lem2Aux
