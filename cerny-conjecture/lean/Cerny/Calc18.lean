import Mathlib

/-!
# Section 6: the step bound g_c and its integral
-/

open Real intervalIntegral

namespace Cerny

/-- The step bound g_c(s) of (10). -/
noncomputable def gc (c s : ℝ) : ℝ :=
  if s < (1 - c) / 2 then 1/2 - s - c * max (2 * s - c) 0 / 2 else c ^ 2 / 2

/-- The left branch of `gc`. -/
noncomputable def gl (c s : ℝ) : ℝ := 1/2 - s - c * max (2 * s - c) 0 / 2

theorem gl_continuous (c : ℝ) : Continuous (gl c) := by
  unfold gl; fun_prop

theorem gc_of_lt {c s : ℝ} (h : s < (1 - c) / 2) : gc c s = gl c s := by
  unfold gc gl; simp only [h, ↓reduceIte]

theorem gc_of_ge {c s : ℝ} (h : (1 - c) / 2 ≤ s) : gc c s = c ^ 2 / 2 := by
  unfold gc; simp only [not_lt.2 h, ↓reduceIte]

theorem gl_ge_of_lt {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : s < (1 - c) / 2) :
    c ^ 2 / 2 ≤ gl c s := by
  unfold gl
  rcases le_total (2 * s - c) 0 with h | h
  · rw [max_eq_right h]; nlinarith [mul_nonneg hc0 (sub_nonneg.2 hc1)]
  · rw [max_eq_left h]
    have h1 : s * (1 + c) < (1 - c) / 2 * (1 + c) := mul_lt_mul_of_pos_right hs (by linarith)
    nlinarith

theorem gc_antitone {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Antitone (gc c) := by
  intro a b hab
  by_cases hb : b < (1 - c) / 2
  · have ha : a < (1 - c) / 2 := lt_of_le_of_lt hab hb
    rw [gc_of_lt ha, gc_of_lt hb]
    unfold gl
    have h1 : max (2 * a - c) 0 ≤ max (2 * b - c) 0 := max_le_max (by linarith) le_rfl
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0]
  · rw [not_lt] at hb
    rw [gc_of_ge hb]
    by_cases ha : a < (1 - c) / 2
    · rw [gc_of_lt ha]; exact gl_ge_of_lt hc0 hc1 ha
    · rw [not_lt] at ha; rw [gc_of_ge ha]

theorem gc_nonneg {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ gc c s := by
  by_cases hs : s < (1 - c) / 2
  · rw [gc_of_lt hs]; have := gl_ge_of_lt hc0 hc1 hs; nlinarith [sq_nonneg c]
  · rw [not_lt] at hs; rw [gc_of_ge hs]; positivity

theorem gc_le_half {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s) : gc c s ≤ 1/2 := by
  by_cases h : s < (1 - c) / 2
  · rw [gc_of_lt h]; unfold gl
    have := mul_nonneg hc0 (le_max_right (2 * s - c) 0)
    linarith
  · rw [not_lt] at h; rw [gc_of_ge h]; nlinarith

/-- gc c is lower semicontinuous (it is antitone and right-continuous). -/
theorem gc_lsc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ s', |s' - s| < η → gc c s - ε < gc c s' := by
  by_cases hs : s < (1 - c) / 2
  · obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 (gl_continuous c) s ε hε
    refine ⟨min δ ((1 - c) / 2 - s), lt_min hδ (by linarith), fun s' hs' => ?_⟩
    have h1 : |s' - s| < δ := lt_of_lt_of_le hs' (min_le_left _ _)
    have h2 : |s' - s| < (1 - c) / 2 - s := lt_of_lt_of_le hs' (min_le_right _ _)
    have hs'0 : s' < (1 - c) / 2 := by have := le_abs_self (s' - s); linarith
    have h3 := hδ' s' (by rw [Real.dist_eq]; exact h1)
    rw [Real.dist_eq] at h3
    rw [gc_of_lt hs, gc_of_lt hs'0]
    have := neg_abs_le (gl c s' - gl c s)
    linarith
  · refine ⟨1, one_pos, fun s' _ => ?_⟩
    rw [not_lt] at hs
    rcases le_or_gt s' s with h | h
    · have := gc_antitone hc0 hc1 h; linarith
    · rw [gc_of_ge hs, gc_of_ge (by linarith)]; linarith

theorem gc_intervalIntegrable (c a b : ℝ) : IntervalIntegrable (gc c) MeasureTheory.volume a b := by
  have hgl : Continuous (gl c) := gl_continuous c
  have hm : Measurable (gc c) := by
    have : gc c = fun s => if s < (1 - c) / 2 then gl c s else c ^ 2 / 2 := by
      funext s; rfl
    rw [this]
    exact Measurable.ite measurableSet_Iio hgl.measurable measurable_const
  refine IntervalIntegrable.mono_fun' (g := fun s => |gl c s| + |c ^ 2 / 2|)
    ((hgl.abs.add continuous_const).intervalIntegrable a b) hm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun s => ?_)
  simp only [Real.norm_eq_abs]
  by_cases h : s < (1 - c) / 2
  · rw [gc_of_lt h]; linarith [abs_nonneg (c ^ 2 / 2)]
  · rw [not_lt] at h; rw [gc_of_ge h]; linarith [abs_nonneg (gl c s)]

/-- Riemann sums of the antitone function gc c are dominated by the integral. -/
theorem sum_gc_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n a b : ℕ) (hn : 0 < n) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, gc c ((k : ℝ) / n) ≤ n * ∫ s in ((a : ℝ) / n)..((b : ℝ) / n), gc c s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab,
      ← integral_add_adjacent_intervals (b := (b : ℝ) / n) (gc_intervalIntegrable c _ _)
        (gc_intervalIntegrable c _ _), mul_add]
    have hle : (b : ℝ) / n ≤ ((b + 1 : ℕ) : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le; exact_mod_cast Nat.le_succ b
    have hstep : ∫ _ in ((b : ℝ) / n)..(((b + 1 : ℕ) : ℝ) / n), gc c (((b + 1 : ℕ) : ℝ) / n)
        ≤ ∫ s in ((b : ℝ) / n)..(((b + 1 : ℕ) : ℝ) / n), gc c s :=
      integral_mono_on hle intervalIntegrable_const (gc_intervalIntegrable c _ _)
        (fun x hx => gc_antitone hc0 hc1 hx.2)
    rw [integral_const, smul_eq_mul] at hstep
    have hlen : (n : ℝ) * ((((b + 1 : ℕ) : ℝ) / n - (b : ℝ) / n)) = 1 := by
      push_cast; field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hstep hn'.le
    rw [← mul_assoc, hlen, one_mul] at hmul
    linarith

/-- ∫_u^v (A - B s) ds. -/
theorem integral_affine (A B u v : ℝ) :
    ∫ s in u..v, (A - B * s) = A * (v - u) - B * (v ^ 2 - u ^ 2) / 2 := by
  have hd : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun s => A * s - B * s ^ 2 / 2) (A - B * x) x := by
    intro x _
    have h := ((hasDerivAt_id' x).const_mul A).sub
      (((hasDerivAt_pow 2 x).const_mul B).div_const 2)
    convert h using 1
    push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => A - B * s).intervalIntegrable u v)]
  ring

theorem integral_gl_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ s in (0 : ℝ)..((1 - c) / 2), gl c s = (1 - c ^ 2) / 8 - c * (max (1 - 2 * c) 0) ^ 2 / 8 := by
  have hs0 : (0 : ℝ) ≤ (1 - c) / 2 := by linarith
  rcases le_or_gt c (1/2) with hc | hc
  · have hm : (0 : ℝ) ≤ c / 2 := by linarith
    have hm' : c / 2 ≤ (1 - c) / 2 := by linarith
    rw [← integral_add_adjacent_intervals (b := c / 2) ((gl_continuous c).intervalIntegrable _ _)
      ((gl_continuous c).intervalIntegrable _ _)]
    have e1 : ∫ s in (0 : ℝ)..(c / 2), gl c s = ∫ s in (0 : ℝ)..(c / 2), (1/2 - 1 * s) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le hm] at hx
      have : 2 * x - c ≤ 0 := by linarith [hx.2]
      unfold gl; rw [max_eq_right this]; ring
    have e2 : ∫ s in (c / 2)..((1 - c) / 2), gl c s
        = ∫ s in (c / 2)..((1 - c) / 2), ((1/2 + c ^ 2 / 2) - (1 + c) * s) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le hm'] at hx
      have : 0 ≤ 2 * x - c := by linarith [hx.1]
      unfold gl; rw [max_eq_left this]; ring
    rw [e1, e2, integral_affine, integral_affine, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 2 * c)]
    ring
  · have e1 : ∫ s in (0 : ℝ)..((1 - c) / 2), gl c s
        = ∫ s in (0 : ℝ)..((1 - c) / 2), (1/2 - 1 * s) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le hs0] at hx
      have : 2 * x - c ≤ 0 := by linarith [hx.2]
      unfold gl; rw [max_eq_right this]; ring
    rw [e1, integral_affine, max_eq_right (by linarith : 1 - 2 * c ≤ 0)]
    ring

/-- Closed form (11), for any upper limit `b ≥ (1-c)/2`. -/
theorem integral_gc_eq {c b : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hb : (1 - c) / 2 ≤ b) :
    ∫ s in (0 : ℝ)..b, gc c s
      = (1 - c ^ 2) / 8 - c * (max (1 - 2 * c) 0) ^ 2 / 8 + (b - (1 - c) / 2) * (c ^ 2 / 2) := by
  have hs0 : (0 : ℝ) ≤ (1 - c) / 2 := by linarith
  rw [← integral_add_adjacent_intervals (b := (1 - c) / 2) (gc_intervalIntegrable c _ _)
    (gc_intervalIntegrable c _ _)]
  have e1 : ∫ s in (0 : ℝ)..((1 - c) / 2), gc c s = ∫ s in (0 : ℝ)..((1 - c) / 2), gl c s := by
    apply integral_congr_uIoo
    intro x hx
    rw [Set.uIoo_of_le hs0] at hx
    exact gc_of_lt hx.2
  have e2 : ∫ s in ((1 - c) / 2)..b, gc c s = ∫ _ in ((1 - c) / 2)..b, c ^ 2 / 2 := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact gc_of_ge hx.1
  rw [e1, e2, integral_gl_eq hc0 hc1, integral_const, smul_eq_mul]

theorem integral_gc_lt {c : ℝ} (h : (0 < c ∧ c < 1/3) ∨ (1/2 < c ∧ c ≤ 1)) :
    ∫ s in (0 : ℝ)..(1 - c), gc c s < 1/8 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [integral_gc_eq h1.le (by linarith) (by linarith),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 2 * c)]
    have : 0 < c * (1 - 2 * c) * (1 - 3 * c) :=
      mul_pos (mul_pos h1 (by linarith)) (by linarith)
    nlinarith
  · rw [integral_gc_eq (by linarith) h2 (by linarith),
      max_eq_right (by linarith : 1 - 2 * c ≤ 0)]
    have : 0 < c ^ 2 * (2 * c - 1) := mul_pos (by positivity) (by linarith)
    nlinarith

theorem integral_gc_mid {c : ℝ} (h1 : 1/3 ≤ c) (h2 : c < 1/2) :
    (1/2 - c) ^ 2 / 4 + ∫ s in (0 : ℝ)..(1/2), gc c s < 1/8 := by
  rw [integral_gc_eq (by linarith) (by linarith) (by linarith),
    max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 2 * c)]
  have hq : 0 < -c ^ 2 + 2 * c - 1/2 := by nlinarith
  have : 0 < (1/2 - c) * (-c ^ 2 + 2 * c - 1/2) := mul_pos (by linarith) hq
  nlinarith

theorem integral_gc_half : ∫ s in (0 : ℝ)..(1/2), gc (1/2) s = 1/8 := by
  rw [integral_gc_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Cerny
