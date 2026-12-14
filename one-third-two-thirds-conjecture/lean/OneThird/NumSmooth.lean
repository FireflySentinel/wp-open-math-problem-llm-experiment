import Mathlib

/-!
# Numerical lemma for the gap bound (3), second inequality (display (4))

`q = 6141/20000`, `θ = 0.8346`, `η = 0.1654`,
`G(ℓ,j,v) = (1+1/ℓ)^j (ℓ + 1/2 - v + v^2/(2(ℓ+1)))`.

For `1 ≤ ℓ ≤ 1.48` one takes `j = 2`, `h = 2.45`; for `ℓ ≥ 1.48` one takes
`r = log (1+1/ℓ)`, `j = ⌈1/r⌉`, `v = (ℓ+1)(1 - (1+1/ℓ)^(-z))` with `z = j - 1/r`.
-/

namespace OneThird

namespace NumSmooth

/-- The series of `log (1 + 1/ℓ)` in `x = 1/(2ℓ+1)`, with the tail from `x^5` on bounded
geometrically. -/
lemma log_one_add_inv_le5 {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : x = 1 / (2*ℓ+1)) :
    Real.log (1 + 1/ℓ) ≤ 2*x + 2*x^3/3 + 2*x^5/(5*(1-x^2)) := by
  have h2l : 0 < 2*ℓ+1 := by linarith
  have hsum := Real.hasSum_log_one_add_inv hℓ
  rw [← one_div] at hsum
  rw [← hx] at hsum
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos h2l
  have hx1 : x < 1 := by
    rw [hx, div_lt_one h2l]; linarith
  have hx2 : x^2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => 2/5 * x * (x^2)^k) (2/5 * x * (1 - x^2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left (2/5 * x)
  have h0 : HasSum (fun k : ℕ => if k = 0 then 8/5 * x else 0) (8/5 * x) :=
    hasSum_ite_eq 0 (8/5 * x)
  have h1 : HasSum (fun k : ℕ => if k = 1 then 4/15 * x^3 else 0) (4/15 * x^3) :=
    hasSum_ite_eq 1 (4/15 * x^3)
  have hle : Real.log (1 + 1/ℓ) ≤ 2/5 * x * (1 - x^2)⁻¹ + 8/5 * x + 4/15 * x^3 := by
    refine hasSum_le (fun k => ?_) hsum ((hgeo.add h0).add h1)
    show 2 * (1 / (2 * (k:ℝ) + 1)) * x ^ (2 * k + 1)
      ≤ 2/5 * x * (x^2)^k + (if k = 0 then 8/5 * x else 0) + (if k = 1 then 4/15 * x^3 else 0)
    rcases k with _ | _ | k
    · norm_num
      try linarith
    · norm_num
      nlinarith [pow_pos hx0 3]
    · have hk : (2:ℝ) ≤ ((k+1+1 : ℕ) : ℝ) := by
        push_cast
        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have h3 : (1:ℝ) / (2 * ((k+1+1 : ℕ) : ℝ) + 1) ≤ 1/5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hp : x ^ (2*(k+1+1)+1) = x * (x^2)^(k+1+1) := by ring
      have e0 : ¬ (k+1+1 = 0) := by omega
      have e1 : ¬ (k+1+1 = 1) := by omega
      simp only [e0, e1, ↓reduceIte, add_zero]
      rw [hp]
      have hpos : 0 ≤ x * (x^2)^(k+1+1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 hpos]
  have hid : 2/5 * x * (1 - x^2)⁻¹ + 8/5 * x + 4/15 * x^3
      = 2*x + 2*x^3/3 + 2*x^5/(5*(1-x^2)) := by
    have hne : 1 - x^2 ≠ 0 := by nlinarith
    field_simp
    ring
  linarith

/-- `1 / log (1 + 1/ℓ) - ℓ ≥ 0.457` for `ℓ ≥ 1.48`. -/
lemma log_bound {ℓ : ℝ} (hℓ : 37/25 ≤ ℓ) :
    Real.log (1 + 1/ℓ) * (ℓ + 457/1000) ≤ 1 := by
  have hℓ0 : 0 < ℓ := by linarith
  have h2l : 0 < 2*ℓ+1 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (2*ℓ+1) := ⟨_, rfl⟩
  have h := log_one_add_inv_le5 hℓ0 hx
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos h2l
  have hx1 : x ≤ 25/99 := by
    rw [hx, div_le_div_iff₀ h2l (by norm_num)]; linarith
  have h1x : 0 < 1 - x^2 := by nlinarith
  have h1xne : 1 - x^2 ≠ 0 := h1x.ne'
  have hxne : x ≠ 0 := hx0.ne'
  have hℓx : ℓ + 457/1000 = (1 - 86/1000 * x) / (2*x) := by
    rw [hx]; field_simp; ring
  have hpoly : (15 - 10*x^2 - 2*x^4) * (1 - 86/1000*x) ≤ 15 * (1 - x^2) := by
    have ha : 0 ≤ 25/99 - x := by linarith
    have hb : 0 ≤ 129/100 - 5*x - 86/100*x^2 + 2*x^3 - 172/1000*x^4 := by
      nlinarith [mul_nonneg hx0.le ha, mul_nonneg (mul_nonneg hx0.le hx0.le) ha,
        mul_nonneg (mul_nonneg (mul_nonneg hx0.le hx0.le) hx0.le) ha]
    nlinarith [mul_nonneg hx0.le hb]
  have hU : (2*x + 2*x^3/3 + 2*x^5/(5*(1-x^2))) * ((1 - 86/1000*x) / (2*x))
      = (15 - 10*x^2 - 2*x^4) * (1 - 86/1000*x) / (15 * (1 - x^2)) := by
    field_simp
    ring
  calc Real.log (1 + 1/ℓ) * (ℓ + 457/1000)
      ≤ (2*x + 2*x^3/3 + 2*x^5/(5*(1-x^2))) * (ℓ + 457/1000) :=
        mul_le_mul_of_nonneg_right h (by linarith)
    _ = (15 - 10*x^2 - 2*x^4) * (1 - 86/1000*x) / (15 * (1 - x^2)) := by rw [hℓx, hU]
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hpoly

/-- `sinh x = x + x^3/6 + O(x^5/100)` for `|x| ≤ 1`. -/
lemma sinh_approx {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x^3/6)| ≤ |x|^5/100 := by
  have h1 := Real.exp_bound hx (n := 5) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 5) (by norm_num)
  rw [abs_neg] at h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  rw [Real.sinh_eq]
  rw [abs_le] at h1 h2 ⊢
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  constructor <;> linarith

/-- The odd remainder `t - sinh (b t) / sinh b` is small for `b ≤ 0.2582`, `|t| ≤ 1`. -/
lemma sinh_bracket {b t : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 2582/10000) (ht : |t| ≤ 1) :
    -(45/10000) * Real.sinh b ≤ t * Real.sinh b - Real.sinh (b * t) := by
  have hbt : |b * t| ≤ b := by
    rw [abs_mul, abs_of_nonneg hb0]
    exact mul_le_of_le_one_right hb0 ht
  have e1 := sinh_approx (x := b) (by rw [abs_of_nonneg hb0]; linarith)
  have e2 := sinh_approx (x := b * t) (le_trans hbt (by linarith))
  rw [abs_of_nonneg hb0] at e1
  have e2' : |Real.sinh (b * t) - (b * t + (b * t)^3/6)| ≤ b^5/100 := by
    refine le_trans e2 ?_
    have := pow_le_pow_left₀ (abs_nonneg (b * t)) hbt 5
    linarith
  have e3 : |t * (Real.sinh b - (b + b^3/6))| ≤ b^5/100 := by
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht) e1
  have h3 : b ≤ Real.sinh b := Real.self_le_sinh_iff.2 hb0
  obtain ⟨tl, tu⟩ := abs_le.1 ht
  have ht3 : -(39/100) ≤ t - t^3 := by
    nlinarith [mul_nonneg (sq_nonneg (t + 577/1000)) (show 0 ≤ 1155/1000 - t by linarith)]
  have hb2 : b^2 ≤ 6667/100000 := by nlinarith
  have hb4 : b^4 ≤ 445/100000 := by
    have := pow_le_pow_left₀ (sq_nonneg b) hb2 2
    nlinarith
  have hbnd : 39/600 * b^3 + b^5/50 ≤ 45/10000 * b := by
    nlinarith [mul_le_mul_of_nonneg_left hb2 hb0, mul_le_mul_of_nonneg_left hb4 hb0]
  have hcub : -(39/600) * b^3 ≤ b^3 * (t - t^3) / 6 := by
    nlinarith [mul_le_mul_of_nonneg_left ht3 (pow_nonneg hb0 3)]
  obtain ⟨a1, _⟩ := abs_le.1 e3
  obtain ⟨_, c2⟩ := abs_le.1 e2'
  have hmain : b^3 * (t - t^3) / 6 - b^5/50 ≤ t * Real.sinh b - Real.sinh (b * t) := by
    nlinarith
  linarith

lemma G_ge {ℓ v : ℝ} (j : ℕ) (hℓ : 1 ≤ ℓ) (_hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1653/10000 ≤ (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hR : 1 ≤ (1 + 1/ℓ) ^ j :=
    one_le_pow₀ (by have : 0 < 1/ℓ := one_div_pos.2 hℓ0; linarith)
  have hB : 1/2 ≤ ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)) := by
    have : 0 ≤ v ^ 2 / (2 * (ℓ + 1)) := div_nonneg (sq_nonneg v) (by linarith)
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hR) (le_trans (by norm_num) hB)]

/-- Case `ℓ ≥ 1.48`: `j = ⌈1/r⌉`, `v = (ℓ+1)(1 - R^(-z))`, `r = log R`, `z = j - 1/r`. -/
lemma case_large {ℓ : ℝ} (hℓ : 37/25 ≤ ℓ) : ∃ j : ℕ, 2 ≤ j ∧ ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧
    1653/10000 ≤ (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) ∧
    6141/20000 * ((1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) - 1653/10000) ≤
      8347/10000 * ((j:ℝ) + 1/2 - v - 1031/2000) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hl1 : 0 < ℓ + 1 := by linarith
  have hl1ne : ℓ + 1 ≠ 0 := hl1.ne'
  have hil : 0 < 1/ℓ := one_div_pos.2 hℓ0
  have hR0 : 0 < 1 + 1/ℓ := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.log (1 + 1/ℓ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.log_pos (by linarith)
  have hrne : r ≠ 0 := hr0.ne'
  have hr1 : r < 1 := by
    have h := Real.log_le_sub_one_of_pos hR0
    have h' : 1/ℓ ≤ 25/37 := by
      rw [div_le_div_iff₀ hℓ0 (by norm_num)]; linarith
    rw [hr]; linarith
  have hrc : r * (ℓ + 457/1000) ≤ 1 := by rw [hr]; exact log_bound hℓ
  have hrb : r ≤ 5164/10000 := by
    have := mul_le_mul_of_nonneg_left (show 37/25 + 457/1000 ≤ ℓ + 457/1000 by linarith) hr0.le
    linarith
  have hinv : ℓ + 457/1000 ≤ 1/r := by
    rw [le_div_iff₀ hr0]; linarith
  have h1r : 1 < 1/r := by
    rw [lt_div_iff₀ hr0]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈1/r⌉₊ := ⟨_, rfl⟩
  have hn1 : 1/r ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hn2 : (n:ℝ) < 1/r + 1 := by rw [hn]; exact Nat.ceil_lt_add_one (by linarith)
  have hn3 : 2 ≤ n := by
    have : (1:ℝ) < n := lt_of_lt_of_le h1r hn1
    have : 1 < n := by exact_mod_cast this
    omega
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = n - 1/r := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z ≤ 1 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp (-(r * z)) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.exp_pos _
  have hane : a ≠ 0 := ha0.ne'
  have ha1 : a ≤ 1 := by
    rw [ha]
    apply Real.exp_le_one_iff.2
    have := mul_nonneg hr0.le hz0
    linarith
  have haR : ℓ ≤ (ℓ+1) * a := by
    have h1 : Real.exp (-r) ≤ a := by
      rw [ha]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hz1 hr0.le
      linarith
    have h2 : Real.exp (-r) = ℓ / (ℓ+1) := by
      rw [Real.exp_neg, hr, Real.exp_log hR0]
      field_simp
    rw [h2, div_le_iff₀ hl1] at h1
    linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (ℓ+1) * (1 - a) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; exact mul_nonneg hl1.le (by linarith)
  have hv1 : v ≤ 1 := by rw [hv]; nlinarith
  refine ⟨n, hn3, v, hv0, hv1, G_ge n (by linarith) hv0 hv1, ?_⟩
  -- closed forms of `B` and `R^n`
  have hB : ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)) = (ℓ + (ℓ+1) * a^2) / 2 := by
    rw [hv]; field_simp; ring
  have hRn : (1 + 1/ℓ) ^ n = Real.exp 1 / a := by
    have h1 : (1 + 1/ℓ) ^ n = Real.exp (n * r) := by
      rw [Real.exp_nat_mul, hr, Real.exp_log hR0]
    have h2 : (n:ℝ) * r = 1 + r * z := by
      rw [hz]; field_simp; ring
    rw [h1, h2, Real.exp_add, ha, Real.exp_neg, div_inv_eq_mul]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (ℓ / a + (ℓ+1) * a) / 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ℓ / a := div_nonneg hℓ0.le ha0.le
    have : 0 ≤ (ℓ+1) * a := mul_nonneg hl1.le ha0.le
    rw [hM]; linarith
  have hG : (1 + 1/ℓ) ^ n * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) = Real.exp 1 * M := by
    rw [hRn, hB, hM]; field_simp
  rw [hG]
  -- the hyperbolic remainder
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = r / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * z - 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b ≤ 2582/10000 := by rw [hb]; linarith
  have ht1 : |t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp b := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp (b * t) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hF0 : 0 < F := by rw [hF]; exact Real.exp_pos _
  have hEne : E ≠ 0 := hE0.ne'
  have hFne : F ≠ 0 := hF0.ne'
  have hRE : 1 + 1/ℓ = E^2 := by
    have h1 : E^2 = Real.exp r := by
      rw [hE, sq, ← Real.exp_add]; congr 1; rw [hb]; ring
    rw [h1, hr, Real.exp_log hR0]
  have hE1 : 0 < E^2 - 1 := by rw [← hRE]; linarith
  have hE1ne : E^2 - 1 ≠ 0 := hE1.ne'
  have hℓE : ℓ = 1 / (E^2 - 1) := by
    have : E^2 - 1 = 1/ℓ := by linarith
    rw [this, one_div_one_div]
  have haE : a = 1 / (F * E) := by
    rw [ha, hF, hE, ← Real.exp_add, one_div, ← Real.exp_neg]
    congr 1
    rw [hb, ht]; ring
  have hsb : Real.sinh b = (E - 1/E) / 2 := by
    rw [Real.sinh_eq, hE, Real.exp_neg, one_div]
  have hsbt : Real.sinh (b * t) = (F - 1/F) / 2 := by
    rw [Real.sinh_eq, hF, Real.exp_neg, one_div]
  have hid : ((ℓ+1) * a - ℓ / a) * Real.sinh b = - Real.sinh (b * t) := by
    rw [hsb, hsbt, haE, hℓE]
    field_simp
    ring
  have hsb0 : 0 < Real.sinh b := Real.sinh_pos_iff.2 hb0
  have hbr := sinh_bracket hb0.le hb1 ht1
  have hw : -(45/10000) ≤ t + ((ℓ+1) * a - ℓ / a) := by
    have h1 : -(45/10000) * Real.sinh b ≤ (t + ((ℓ+1) * a - ℓ / a)) * Real.sinh b := by
      have : (t + ((ℓ+1) * a - ℓ / a)) * Real.sinh b
          = t * Real.sinh b - Real.sinh (b * t) := by
        rw [add_mul, hid]; ring
      rw [this]; exact hbr
    exact le_of_mul_le_mul_right h1 hsb0
  have hhM : (n:ℝ) + 1/2 - v - M = (1/r - ℓ) + (t + ((ℓ+1) * a - ℓ / a)) / 2 := by
    have hnz : (n:ℝ) = 1/r + z := by linarith
    rw [hnz, hv, hM, ht]; ring
  have hgap : 45475/100000 ≤ (n:ℝ) + 1/2 - v - M := by
    rw [hhM]; linarith
  have he : 6141/20000 * Real.exp 1 ≤ 8347/10000 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have heM := mul_le_mul_of_nonneg_right he hM0
  nlinarith

/-- The first range `1 ≤ ℓ ≤ 1.48`, where `j = 2` and `h = 2.45`. -/
lemma case_first {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 37/25) :
    6141/20000 * (ℓ + 2 + 1/ℓ + 45/100 * (1 + 1/ℓ) - 1653/10000)
        + (1 - 6141/20000) * ((95/100)^2 / 4) ≤
      8347/10000 * (245/100 - 1031/2000) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have h1 : 0 ≤ ℓ - 1 := by linarith
  have h2 : 0 ≤ 37/25 - ℓ := by linarith
  have hmul : (6141/20000 * (ℓ + 2 + 1/ℓ + 45/100 * (1 + 1/ℓ) - 1653/10000)
        + (1 - 6141/20000) * ((95/100)^2 / 4)) * ℓ ≤
      8347/10000 * (245/100 - 1031/2000) * ℓ := by
    have e : (6141/20000 * (ℓ + 2 + 1/ℓ + 45/100 * (1 + 1/ℓ) - 1653/10000)
          + (1 - 6141/20000) * ((95/100)^2 / 4)) * ℓ
        = 6141/20000 * (ℓ^2 + (2 + 45/100 - 1653/10000) * ℓ + 145/100)
          + (1 - 6141/20000) * ((95/100)^2 / 4) * ℓ := by
      field_simp
      ring
    rw [e]
    nlinarith [mul_nonneg h1 h2]
  exact le_of_mul_le_mul_right hmul hℓ0

end NumSmooth

open NumSmooth in
theorem gap_from_smoothing {ℓ d p w : ℝ} (hℓ : 1 ≤ ℓ) (hp0 : 0 ≤ p) (hpq : p ≤ 6141/20000)
    (hw : 1 ≤ w)
    (hs : ∀ j : ℕ, 2 ≤ j → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      8347/10000 * (1653/10000) * (2 * w - 1) / 2 ≤
        8347/10000 * (d - (j + 1/2 - v))
          + p * ((1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1)))) - 1653/10000 * p)
    (hs2 : 8347/10000 * (1653/10000) * (2 * w - 1) / 2 ≤
      8347/10000 * (d - 245/100) + (p * (ℓ + 2 + 1/ℓ) + 45/100 * p * (1 + 1/ℓ) + (1 - p) * (95/100) ^ 2 / 4)
        - 1653/10000 * p) :
    4328/10000 + 1653/10000 * w ≤ d := by
  rcases le_or_gt ℓ (37/25) with h1 | h1
  · have hkey := case_first hℓ h1
    have hi : 0 ≤ 1/ℓ := by
      have : 0 < ℓ := by linarith
      positivity
    have hA : 0 ≤ ℓ + 2 + 1/ℓ + 45/100 * (1 + 1/ℓ) - 1653/10000 - (95/100)^2 / 4 := by
      linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1/ℓ := ⟨_, rfl⟩
    rw [← ht] at hkey hA hs2
    nlinarith [mul_nonneg (sub_nonneg.2 hpq) hA]
  · obtain ⟨j, hj, v, hv0, hv1, hG, hkey⟩ := case_large h1.le
    have h := hs j hj v hv0 hv1
    obtain ⟨G, hGdef⟩ : ∃ G : ℝ,
        G = (1 + 1/ℓ) ^ j * (ℓ + 1/2 - v + v ^ 2 / (2 * (ℓ + 1))) := ⟨_, rfl⟩
    rw [← hGdef] at h hkey hG
    nlinarith [mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hG)]

end OneThird
