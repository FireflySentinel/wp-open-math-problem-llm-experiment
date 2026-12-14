import SpherePack.DigitSumAux3

/-!
# Digit sums: discrete concavity slopes and the asymptotic facts in `k`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace DigitSumAux

/-- chord slopes of a discretely concave function decrease -/
lemma slope (f : ℕ → ℝ) (hf : ∀ n, 1 ≤ n → f (n - 1) + f (n + 1) ≤ 2 * f n) (x y z : ℕ)
    (hxy : x < y) (hyz : y < z) :
    (f z - f y) * ((y : ℝ) - x) ≤ (f y - f x) * ((z : ℝ) - y) := by
  set Δ : ℕ → ℝ := fun n => f (n + 1) - f n with hΔ
  have hanti : Antitone Δ := by
    apply antitone_nat_of_succ_le; intro n
    have := hf (n + 1) (by omega)
    simp only [hΔ, Nat.add_sub_cancel] at this ⊢
    linarith
  have tele : ∀ a b, a ≤ b → f b - f a = ∑ n ∈ Ico a b, Δ n := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih => rw [sum_Ico_succ_top hab, ← ih]; simp only [hΔ]; ring
  have h1 : ((y : ℝ) - x) * Δ (y - 1) ≤ f y - f x := by
    rw [tele x y hxy.le]
    calc ((y : ℝ) - x) * Δ (y - 1) = ∑ _n ∈ Ico x y, Δ (y - 1) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hxy.le]
      _ ≤ ∑ n ∈ Ico x y, Δ n := by
          apply sum_le_sum; intro n hn
          exact hanti (by have := (mem_Ico.1 hn).2; omega)
  have h2 : f z - f y ≤ ((z : ℝ) - y) * Δ (y - 1) := by
    rw [tele y z hyz.le]
    calc ∑ n ∈ Ico y z, Δ n ≤ ∑ _n ∈ Ico y z, Δ (y - 1) := by
          apply sum_le_sum; intro n hn
          exact hanti (by have := (mem_Ico.1 hn).1; omega)
      _ = ((z : ℝ) - y) * Δ (y - 1) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hyz.le]
  have hyx : (0 : ℝ) < (y : ℝ) - x := by
    have : (x : ℝ) < y := by exact_mod_cast hxy
    linarith
  have hzy : (0 : ℝ) < (z : ℝ) - y := by
    have : (y : ℝ) < z := by exact_mod_cast hyz
    linarith
  calc (f z - f y) * ((y : ℝ) - x) ≤ (((z : ℝ) - y) * Δ (y - 1)) * ((y : ℝ) - x) :=
        mul_le_mul_of_nonneg_right h2 hyx.le
    _ = (((y : ℝ) - x) * Δ (y - 1)) * ((z : ℝ) - y) := by ring
    _ ≤ (f y - f x) * ((z : ℝ) - y) := mul_le_mul_of_nonneg_right h1 hzy.le

lemma log_le_quarter (y : ℝ) (hy : 64 ≤ y) : Real.log y ≤ y / 4 := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < y))
  rw [Real.log_sqrt (by linarith)] at h
  have h8 : 8 ≤ √y := by
    rw [show (8 : ℝ) = √64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hy
  have hs : √y * √y = y := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- the asymptotic facts in `k` -/
theorem asymK : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    64 ≤ Real.log k ∧ √(Real.log k / k) ≤ 1 / 8 ∧ 1 / (k : ℝ) ^ 2 < √(Real.log k / k) ∧
    2 * (200 * Real.log k + 1) ≤ k ∧ 2 * Real.exp 4 ≤ k ∧
    (Real.log k + 3) * 1602 * √(Real.log k / k) ≤ Real.log 2 ∧
    1 / 4 * Real.log k ≤ Real.log (1 / (4 * √(Real.log k / k))) := by
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ 1 / 800 * x := by
    have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 800 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with x hx hx1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), id,
      abs_of_nonneg (by linarith)] at hx
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ 1 / 1000 * x ^ ((1 : ℝ) / 3) := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
      (show (0 : ℝ) < 1 / 1000 by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with x hx hx1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (by positivity)] at hx
  have e3 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 64 ≤ x := Filter.eventually_ge_atTop _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨⌈X₀⌉₊, fun k hk => ?_⟩
  have hkX : X₀ ≤ k := le_trans (Nat.le_ceil X₀) (by exact_mod_cast hk)
  obtain ⟨h1, h2, h3⟩ := hX₀ k hkX
  set x : ℝ := (k : ℝ) with hx
  have hx64 : Real.exp 64 ≤ x := h3
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx64
  have hl64 : 64 ≤ Real.log x := by
    rw [← Real.log_exp 64]; exact Real.log_le_log (Real.exp_pos _) hx64
  have he4 : 2 * Real.exp 4 ≤ Real.exp 64 := by
    have : Real.exp 4 * Real.exp 1 ≤ Real.exp 64 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
    have := Real.exp_one_gt_d9
    nlinarith [Real.exp_pos 4]
  have hx1 : 1 ≤ x := by have := Real.add_one_le_exp 64; linarith
  set lk := Real.log x with hlk
  set q := √(lk / x) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = lk / x := Real.sq_sqrt (by positivity)
  refine ⟨hl64, ?_, ?_, ?_, by linarith, ?_, ?_⟩
  · -- q ≤ 1/8
    have : q ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [hq2, div_le_iff₀ hx0]; linarith
    exact (pow_le_pow_iff_left₀ hq0.le (by norm_num) (by norm_num)).1 this
  · -- 1/x² < q
    have hxx : 1 < x := by linarith
    have hA : 0 < 1 / x ^ 2 := by positivity
    have : (1 / x ^ 2) ^ 2 < q ^ 2 := by
      rw [hq2, lt_div_iff₀ hx0]
      have : (1 / x ^ 2) ^ 2 * x = 1 / x ^ 3 := by field_simp
      rw [this]
      have : 1 / x ^ 3 < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      linarith
    exact (pow_lt_pow_iff_left₀ hA.le hq0.le (by norm_num)).1 this
  · linarith
  · -- (lk + 3) · 1602 · q ≤ log 2
    have hc : lk ^ 3 ≤ (1 / 1000) ^ 3 * x := by
      have h3' := pow_le_pow_left₀ (by linarith) h2 3
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hx0.le] at h3'
      norm_num at h3'
      linarith
    have hql : (q * lk) ^ 2 ≤ (1 / 1000) ^ 3 * lk / lk := by
      rw [mul_pow, hq2]
      have hl0 : 0 < lk := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hx0 hl0]
      nlinarith
    have hl0 : 0 < lk := by linarith
    have hql' : q * lk ≤ 1 / 30000 := by
      have h' : (q * lk) ^ 2 ≤ (1 / 30000) ^ 2 := by
        calc (q * lk) ^ 2 ≤ (1 / 1000) ^ 3 * lk / lk := hql
          _ = (1 / 1000) ^ 3 := by field_simp
          _ ≤ (1 / 30000) ^ 2 := by norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h'
    have hlog2 := Real.log_two_gt_d9
    have : (lk + 3) * 1602 * q ≤ 2 * lk * 1602 * q := by
      apply mul_le_mul_of_nonneg_right _ hq0.le
      apply mul_le_mul_of_nonneg_right _ (by norm_num); linarith
    nlinarith
  · -- (1/4) lk ≤ log (1/(4q))
    have hl0 : 0 < lk := by linarith
    have hlogq : Real.log q = (Real.log lk - lk) / 2 := by
      rw [hq, Real.log_sqrt (by positivity), Real.log_div hl0.ne' hx0.ne']
    have h4 : Real.log (1 / (4 * q)) = -Real.log 4 - Real.log q := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq0.ne']; ring
    rw [h4, hlogq]
    have h5 := log_le_quarter lk hl64
    have h6 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    linarith

end DigitSumAux
end SpherePack
