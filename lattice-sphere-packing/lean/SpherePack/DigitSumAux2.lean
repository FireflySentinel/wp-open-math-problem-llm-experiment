import SpherePack.DigitSumAux

/-!
# Digit sums: the moment generating function and the two tail estimates

`c = (p-1)/2`. For uniform `u < p^k` the variable `S = (kc - σ(u))/(p-1) = k/2 - r_u` is the sum of `k`
independent symmetric variables in `[-1/2, 1/2]`, each of variance `(p+1)/(12(p-1)) ≥ 1/12`. Their moment
generating functions lie between `1 + t²/24` and `cosh(t/2) ≤ e^{t²/8}`, so `e^{kt²/32} ≤ E e^{tS} ≤ e^{kt²/8}`
for `|t| ≤ 1`. Markov's inequality bounds `#{S ≥ y}` from above; splitting at `S = y` and Cauchy–Schwarz bound
it from below.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace DigitSumAux

/-- half the digit range -/
def cc (p : ℕ) : ℝ := ((p : ℝ) - 1) / 2

/-- variance of one digit -/
def vv (p : ℕ) : ℝ := ((p : ℝ) ^ 2 - 1) / 12

lemma sum_reflect_odd (p : ℕ) (hp : 1 ≤ p) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) :
    ∑ d ∈ range p, f ((d : ℝ) - cc p) = 0 := by
  have h := sum_range_reflect (fun d => f ((d : ℝ) - cc p)) p
  have h2 : ∑ j ∈ range p, f (((p - 1 - j : ℕ) : ℝ) - cc p) = ∑ j ∈ range p, -f ((j : ℝ) - cc p) := by
    apply sum_congr rfl; intro j hj
    have hj' := mem_range.1 hj
    rw [← hf]; congr 1
    push_cast [show j ≤ p - 1 by omega, show 1 ≤ p by omega]
    unfold cc; ring
  rw [h2, sum_neg_distrib] at h
  linarith

lemma sum_range_id_real (n : ℕ) : ∑ d ∈ range n, (d : ℝ) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_range_sq_real (n : ℕ) : ∑ d ∈ range n, (d : ℝ) ^ 2 = ((n : ℝ) - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_sq_dev (p : ℕ) : ∑ d ∈ range p, ((d : ℝ) - cc p) ^ 2 = p * vv p := by
  have : ∀ d ∈ range p, ((d : ℝ) - cc p) ^ 2 = (d : ℝ) ^ 2 - 2 * cc p * d + cc p ^ 2 := fun d _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_sq_real, sum_range_id_real,
    sum_const, card_range, nsmul_eq_mul]
  unfold cc vv; ring

lemma S_indicator (p k : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    S p k (fun t => if P t then 1 else 0) = (((range (p ^ k)).filter (fun u => P (sig p u))).card : ℝ) := by
  unfold S; rw [← sum_boole]

/-! ### The moment generating function -/

/-- `e^{t(kc - s)/(p-1)}` -/
def ex (p k : ℕ) (t : ℝ) (s : ℤ) : ℝ := Real.exp (t * (k * cc p - s) / ((p : ℝ) - 1))

/-- `p^k E e^{tS}` -/
def mgf (p k : ℕ) (t : ℝ) : ℝ := S p k (ex p k t)

/-- `p E e^{tX}` for one digit -/
def mgf1 (p : ℕ) (t : ℝ) : ℝ := ∑ d ∈ range p, Real.exp (t * (cc p - d) / ((p : ℝ) - 1))

lemma mgf_eq (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (t : ℝ) : mgf p k t = mgf1 p t ^ k := by
  unfold mgf mgf1
  induction k with
  | zero => rw [S_zero, pow_zero]; simp [ex]
  | succ k ih =>
    rw [S_succ p k hp, pow_succ', sum_mul]
    apply sum_congr rfl; intro d _
    rw [← ih, ← S_smul]
    congr 1; funext s
    unfold ex; push_cast; rw [← Real.exp_add]; congr 1; ring

lemma mgf1_cosh (p : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    mgf1 p t = ∑ d ∈ range p, Real.cosh (t * (cc p - d) / ((p : ℝ) - 1)) := by
  have hsinh : ∑ d ∈ range p, Real.sinh (t * (cc p - d) / ((p : ℝ) - 1)) = 0 := by
    have h := sum_reflect_odd p (by omega) (fun x => Real.sinh (-(t * x) / ((p : ℝ) - 1)))
      (fun x => by
        show Real.sinh (-(t * -x) / ((p : ℝ) - 1)) = -Real.sinh (-(t * x) / ((p : ℝ) - 1))
        rw [← Real.sinh_neg]; congr 1; ring)
    rw [← h]; apply sum_congr rfl; intro d _
    show Real.sinh _ = Real.sinh (-(t * ((d : ℝ) - cc p)) / ((p : ℝ) - 1))
    congr 1; ring
  have h : ∀ d ∈ range p, Real.exp (t * (cc p - d) / ((p : ℝ) - 1)) =
      Real.cosh (t * (cc p - d) / ((p : ℝ) - 1)) + Real.sinh (t * (cc p - d) / ((p : ℝ) - 1)) :=
    fun d _ => (Real.cosh_add_sinh _).symm
  unfold mgf1
  rw [sum_congr rfl h, sum_add_distrib, hsinh, add_zero]

lemma mgf1_le (p : ℕ) (hp : 2 ≤ p) (t : ℝ) : mgf1 p t ≤ p * Real.exp (t ^ 2 / 8) := by
  rw [mgf1_cosh p hp t]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h : ∀ d ∈ range p, Real.cosh (t * (cc p - d) / ((p : ℝ) - 1)) ≤ Real.exp (t ^ 2 / 8) := by
    intro d hd
    have hd' := mem_range.1 hd
    have hdR : (d : ℝ) ≤ p - 1 := by
      have : d ≤ p - 1 := by omega
      have h := (Nat.cast_le (α := ℝ)).2 this
      rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
    have hsq : ((cc p - d) / ((p : ℝ) - 1)) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      unfold cc
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.2 hdR)]
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have e : (t * (cc p - d) / ((p : ℝ) - 1)) ^ 2 = t ^ 2 * ((cc p - d) / ((p : ℝ) - 1)) ^ 2 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  calc ∑ d ∈ range p, Real.cosh (t * (cc p - d) / ((p : ℝ) - 1))
      ≤ ∑ _d ∈ range p, Real.exp (t ^ 2 / 8) := sum_le_sum h
    _ = p * Real.exp (t ^ 2 / 8) := by rw [sum_const, card_range, nsmul_eq_mul]

lemma one_add_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at h
    rw [h]; ring
  have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.2 h) 2
    · have h' := Real.sinh_le_self_iff.2 h
      nlinarith [mul_nonneg (sub_nonneg.2 h') (show (0 : ℝ) ≤ -(x / 2) - Real.sinh (x / 2) by linarith)]
  have e : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
  rw [h1]; linarith

lemma mgf1_ge (p : ℕ) (hp : 2 ≤ p) (t : ℝ) : (p : ℝ) * (1 + t ^ 2 / 24) ≤ mgf1 p t := by
  rw [mgf1_cosh p hp t]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hne : (p : ℝ) - 1 ≠ 0 := hp1.ne'
  have h : ∀ d ∈ range p, 1 + t ^ 2 / (2 * ((p : ℝ) - 1) ^ 2) * ((d : ℝ) - cc p) ^ 2 ≤
      Real.cosh (t * (cc p - d) / ((p : ℝ) - 1)) := by
    intro d _
    have e : (t * (cc p - d) / ((p : ℝ) - 1)) ^ 2 / 2 =
        t ^ 2 / (2 * ((p : ℝ) - 1) ^ 2) * ((d : ℝ) - cc p) ^ 2 := by
      field_simp; ring
    have := one_add_sq_le_cosh (t * (cc p - d) / ((p : ℝ) - 1))
    linarith
  have hsum := sum_le_sum h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_sq_dev] at hsum
  have key : t ^ 2 * ((p : ℝ) * vv p) - (p : ℝ) * (t ^ 2 / 24) * (2 * ((p : ℝ) - 1) ^ 2) =
      (p : ℝ) * t ^ 2 * ((p : ℝ) - 1) / 6 := by unfold vv; ring
  have key2 : (p : ℝ) * (t ^ 2 / 24) ≤ t ^ 2 / (2 * ((p : ℝ) - 1) ^ 2) * ((p : ℝ) * vv p) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : 0 ≤ (p : ℝ) * t ^ 2 * ((p : ℝ) - 1) / 6 := by positivity
    linarith
  calc (p : ℝ) * (1 + t ^ 2 / 24) = p * 1 + p * (t ^ 2 / 24) := by ring
    _ ≤ (p : ℝ) * 1 + t ^ 2 / (2 * ((p : ℝ) - 1) ^ 2) * ((p : ℝ) * vv p) := by linarith
    _ ≤ _ := hsum

lemma exp_le_quad (t : ℝ) (ht : t ^ 2 ≤ 1) : Real.exp (t ^ 2 / 32) ≤ 1 + t ^ 2 / 24 := by
  have h0 : 0 ≤ t ^ 2 / 32 := by positivity
  have h1 : |t ^ 2 / 32| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
  have h3 : (t ^ 2 / 32) ^ 2 ≤ t ^ 2 / 32 / 32 := by
    have h4 : t ^ 2 / 32 ≤ 1 / 32 := by linarith
    rw [sq]
    have := mul_le_mul_of_nonneg_left h4 h0
    linarith
  linarith

/-- `E e^{tS} ≤ e^{kt²/8}` -/
theorem mgf_le (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (t : ℝ) :
    mgf p k t ≤ (p : ℝ) ^ k * Real.exp (k * t ^ 2 / 8) := by
  have h0 : 0 ≤ mgf1 p t := by unfold mgf1; exact sum_nonneg (fun d _ => (Real.exp_pos _).le)
  rw [mgf_eq p hp k t]
  calc mgf1 p t ^ k ≤ ((p : ℝ) * Real.exp (t ^ 2 / 8)) ^ k := pow_le_pow_left₀ h0 (mgf1_le p hp t) k
    _ = (p : ℝ) ^ k * Real.exp (k * t ^ 2 / 8) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- `E e^{tS} ≥ e^{kt²/32}` for `|t| ≤ 1` -/
theorem mgf_ge (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (t : ℝ) (ht : t ^ 2 ≤ 1) :
    (p : ℝ) ^ k * Real.exp (k * t ^ 2 / 32) ≤ mgf p k t := by
  have h1 : (p : ℝ) * Real.exp (t ^ 2 / 32) ≤ mgf1 p t :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_quad t ht) (Nat.cast_nonneg p)) (mgf1_ge p hp t)
  rw [mgf_eq p hp k t]
  calc (p : ℝ) ^ k * Real.exp (k * t ^ 2 / 32) = ((p : ℝ) * Real.exp (t ^ 2 / 32)) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ mgf1 p t ^ k := pow_le_pow_left₀ (by positivity) h1 k

/-! ### The two tail estimates -/

/-- Markov: `#{S ≥ y} ≤ e^{-ty} p^k E e^{tS}` for `t ≥ 0` -/
theorem G_markov (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (t y : ℝ) (ht : 0 ≤ t) (s : ℤ)
    (hs : (s : ℝ) ≤ k * cc p - ((p : ℝ) - 1) * y) : G p k s ≤ Real.exp (-(t * y)) * mgf p k t := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold G mgf
  rw [← S_smul]
  apply S_mono; intro r
  unfold ex
  split_ifs with h
  · rw [← Real.exp_add]; apply Real.one_le_exp
    have hr : (r : ℝ) ≤ s := by exact_mod_cast h
    have h1 : y ≤ (k * cc p - r) / ((p : ℝ) - 1) := by rw [le_div_iff₀ hp1]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ht
    rw [mul_div_assoc]; linarith
  · positivity

/-- splitting at `S = y` and Cauchy–Schwarz: `(p^k E e^{tS} - p^k e^{ty})² ≤ #{S ≥ y} · p^k E e^{2tS}` -/
theorem G_cs (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (t y : ℝ) (ht : 0 ≤ t) (s : ℤ)
    (hs : k * cc p - ((p : ℝ) - 1) * y < s + 1) (hX : (p : ℝ) ^ k * Real.exp (t * y) ≤ mgf p k t) :
    (mgf p k t - (p : ℝ) ^ k * Real.exp (t * y)) ^ 2 ≤ G p k s * mgf p k (2 * t) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : mgf p k t ≤ (p : ℝ) ^ k * Real.exp (t * y) +
      S p k (fun r => if r ≤ s then ex p k t r else 0) := by
    rw [← S_const, ← S_add]
    unfold mgf
    apply S_mono; intro r
    split_ifs with h
    · linarith [Real.exp_pos (t * y)]
    · have hr : (s : ℝ) + 1 ≤ r := by exact_mod_cast (show s + 1 ≤ r by omega)
      have h2 : (k * cc p - r) / ((p : ℝ) - 1) ≤ y := by rw [div_le_iff₀ hp1]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 ht
      rw [add_zero]; unfold ex; apply Real.exp_le_exp.2; rw [mul_div_assoc]; linarith
  have h2 : (S p k (fun r => if r ≤ s then ex p k t r else 0)) ^ 2 ≤ G p k s * mgf p k (2 * t) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (range (p ^ k))
      (fun u => if ((sig p u : ℕ) : ℤ) ≤ s then (1 : ℝ) else 0) (fun u => ex p k t (sig p u))
    have e1 : S p k (fun r => if r ≤ s then ex p k t r else 0) = ∑ u ∈ range (p ^ k),
        (if ((sig p u : ℕ) : ℤ) ≤ s then (1 : ℝ) else 0) * ex p k t (sig p u) := by
      unfold S; apply sum_congr rfl; intro u _
      by_cases h : ((sig p u : ℕ) : ℤ) ≤ s <;> simp [h]
    have e2 : G p k s = ∑ u ∈ range (p ^ k), (if ((sig p u : ℕ) : ℤ) ≤ s then (1 : ℝ) else 0) ^ 2 := by
      unfold G S; apply sum_congr rfl; intro u _
      by_cases h : ((sig p u : ℕ) : ℤ) ≤ s <;> simp [h]
    have e3 : mgf p k (2 * t) = ∑ u ∈ range (p ^ k), ex p k t (sig p u) ^ 2 := by
      unfold mgf S; apply sum_congr rfl; intro u _
      unfold ex; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3]; exact hcs
  have h3 : 0 ≤ mgf p k t - (p : ℝ) ^ k * Real.exp (t * y) := by linarith
  calc (mgf p k t - (p : ℝ) ^ k * Real.exp (t * y)) ^ 2
      ≤ (S p k (fun r => if r ≤ s then ex p k t r else 0)) ^ 2 := pow_le_pow_left₀ h3 (by linarith) 2
    _ ≤ G p k s * mgf p k (2 * t) := h2

end DigitSumAux
end SpherePack
