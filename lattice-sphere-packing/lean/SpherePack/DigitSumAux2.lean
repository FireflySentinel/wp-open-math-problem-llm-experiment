import SpherePack.DigitSumAux

/-!
# Digit sums: Hoeffding upper bound and a polynomial lower bound for the lower tail

`c = (p-1)/2`, `Y_k(t) = t - k c` (centred digit sum), `v = (p²-1)/12` (variance of one digit).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace DigitSumAux

/-- half the digit range -/
def cc (p : ℕ) : ℝ := ((p : ℝ) - 1) / 2

/-- variance of one digit -/
def vv (p : ℕ) : ℝ := ((p : ℝ) ^ 2 - 1) / 12

/-! ### Exponential moments and Hoeffding -/

lemma S_exp (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (lam : ℝ) :
    S p k (fun t => Real.exp (-lam * t)) = (∑ d ∈ range p, Real.exp (-lam * d)) ^ k := by
  induction k with
  | zero => rw [S_zero]; simp
  | succ k ih =>
    rw [S_succ p k hp, pow_succ, mul_comm, sum_mul]
    apply sum_congr rfl; intro d _
    rw [← ih, ← S_smul]
    congr 1; funext t; push_cast; rw [← Real.exp_add]; ring_nf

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

lemma sum_exp_le (p : ℕ) (hp : 2 ≤ p) (lam : ℝ) :
    ∑ d ∈ range p, Real.exp (-lam * d) ≤ p * Real.exp (-lam * cc p + lam ^ 2 * cc p ^ 2 / 2) := by
  have hc : 0 ≤ cc p := by
    unfold cc
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have e1 : ∀ d : ℕ, Real.exp (-lam * d) = Real.exp (-lam * cc p) * Real.exp (-lam * ((d : ℝ) - cc p)) := by
    intro d; rw [← Real.exp_add]; ring_nf
  have hsinh : ∑ d ∈ range p, Real.sinh (-lam * ((d : ℝ) - cc p)) = 0 :=
    sum_reflect_odd p (by omega) (fun x => Real.sinh (-lam * x)) (fun x => by rw [← Real.sinh_neg]; ring_nf)
  have h2 : ∑ d ∈ range p, Real.exp (-lam * ((d : ℝ) - cc p)) = ∑ d ∈ range p, Real.cosh (-lam * ((d : ℝ) - cc p)) := by
    have : ∀ d ∈ range p, Real.exp (-lam * ((d : ℝ) - cc p)) =
        Real.cosh (-lam * ((d : ℝ) - cc p)) + Real.sinh (-lam * ((d : ℝ) - cc p)) :=
      fun d _ => (Real.cosh_add_sinh _).symm
    rw [sum_congr rfl this, sum_add_distrib, hsinh, add_zero]
  have h3 : ∀ d ∈ range p, Real.cosh (-lam * ((d : ℝ) - cc p)) ≤ Real.exp (lam ^ 2 * cc p ^ 2 / 2) := by
    intro d hd
    have hd' := mem_range.1 hd
    have hdR : (d : ℝ) ≤ p - 1 := by
      have : d ≤ p - 1 := by omega
      have h := (Nat.cast_le (α := ℝ)).2 this
      rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
    have hsq : ((d : ℝ) - cc p) ^ 2 ≤ cc p ^ 2 := by
      unfold cc at hc ⊢
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have : (-lam * ((d : ℝ) - cc p)) ^ 2 = lam ^ 2 * ((d : ℝ) - cc p) ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
    linarith
  calc ∑ d ∈ range p, Real.exp (-lam * d)
      = Real.exp (-lam * cc p) * ∑ d ∈ range p, Real.exp (-lam * ((d : ℝ) - cc p)) := by
        rw [mul_sum]; exact sum_congr rfl (fun d _ => e1 d)
    _ ≤ Real.exp (-lam * cc p) * (p * Real.exp (lam ^ 2 * cc p ^ 2 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [h2]
        calc ∑ d ∈ range p, Real.cosh (-lam * ((d : ℝ) - cc p))
            ≤ ∑ _d ∈ range p, Real.exp (lam ^ 2 * cc p ^ 2 / 2) := sum_le_sum h3
          _ = p * Real.exp (lam ^ 2 * cc p ^ 2 / 2) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ = p * Real.exp (-lam * cc p + lam ^ 2 * cc p ^ 2 / 2) := by
        rw [Real.exp_add]; ring

/-- Hoeffding: `G(s) ≤ p^k exp(-(kc - s)²/(2kc²))` -/
theorem G_hoeffding (p : ℕ) (hp : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) (s : ℤ) (hs : (s : ℝ) ≤ k * cc p) :
    G p k s ≤ (p : ℝ) ^ k * Real.exp (-(k * cc p - s) ^ 2 / (2 * k * cc p ^ 2)) := by
  have hc : 1 ≤ cc p := by
    unfold cc; have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set lam := (k * cc p - s) / (k * cc p ^ 2) with hlam
  have hlam0 : 0 ≤ lam := by rw [hlam]; apply div_nonneg (by linarith) (by positivity)
  have h1 : G p k s ≤ S p k (fun t => Real.exp (lam * s) * Real.exp (-lam * t)) := by
    unfold G
    apply S_mono; intro t
    split_ifs with h
    · rw [← Real.exp_add]; apply Real.one_le_exp
      have : (t : ℝ) ≤ s := by exact_mod_cast h
      nlinarith
    · positivity
  rw [S_smul, S_exp p (by omega)] at h1
  have h2 := sum_exp_le p (by omega) lam
  have h3 : (∑ d ∈ range p, Real.exp (-lam * d)) ^ k ≤
      ((p : ℝ) * Real.exp (-lam * cc p + lam ^ 2 * cc p ^ 2 / 2)) ^ k :=
    pow_le_pow_left₀ (sum_nonneg (fun d _ => (Real.exp_pos _).le)) h2 k
  rw [mul_pow, ← Real.exp_nat_mul] at h3
  calc G p k s ≤ Real.exp (lam * s) * (∑ d ∈ range p, Real.exp (-lam * d)) ^ k := h1
    _ ≤ Real.exp (lam * s) * ((p : ℝ) ^ k * Real.exp (k * (-lam * cc p + lam ^ 2 * cc p ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = (p : ℝ) ^ k * Real.exp (lam * s + k * (-lam * cc p + lam ^ 2 * cc p ^ 2 / 2)) := by
        rw [Real.exp_add]; ring
    _ = (p : ℝ) ^ k * Real.exp (-(k * cc p - s) ^ 2 / (2 * k * cc p ^ 2)) := by
        congr 2; rw [hlam]; field_simp; ring

/-! ### Moments -/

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

lemma S_poly1 (p k : ℕ) (x : ℝ) (F : ℤ → ℝ) :
    S p k (fun t => x + F t) = (p : ℝ) ^ k * x + S p k F := by
  rw [S_add, S_const]

lemma S_poly2 (p k : ℕ) (x : ℝ) (F : ℤ → ℝ) :
    S p k (fun t => (x + F t) ^ 2) = (p : ℝ) ^ k * x ^ 2 + 2 * x * S p k F + S p k (fun t => F t ^ 2) := by
  have e : (fun t => (x + F t) ^ 2) = fun t => (x ^ 2 + (2 * x) * F t) + F t ^ 2 := by funext t; ring
  rw [e, S_add, S_add, S_const, S_smul]

lemma S_poly3 (p k : ℕ) (x : ℝ) (F : ℤ → ℝ) :
    S p k (fun t => (x + F t) ^ 3) = (p : ℝ) ^ k * x ^ 3 + 3 * x ^ 2 * S p k F +
      3 * x * S p k (fun t => F t ^ 2) + S p k (fun t => F t ^ 3) := by
  have e : (fun t => (x + F t) ^ 3) =
      fun t => ((x ^ 3 + (3 * x ^ 2) * F t) + (3 * x) * F t ^ 2) + F t ^ 3 := by funext t; ring
  rw [e, S_add, S_add, S_add, S_const, S_smul, S_smul (a := 3 * x)]

lemma S_poly4 (p k : ℕ) (x : ℝ) (F : ℤ → ℝ) :
    S p k (fun t => (x + F t) ^ 4) = (p : ℝ) ^ k * x ^ 4 + 4 * x ^ 3 * S p k F +
      6 * x ^ 2 * S p k (fun t => F t ^ 2) + 4 * x * S p k (fun t => F t ^ 3) + S p k (fun t => F t ^ 4) := by
  have e : (fun t => (x + F t) ^ 4) =
      fun t => (((x ^ 4 + (4 * x ^ 3) * F t) + (6 * x ^ 2) * F t ^ 2) + (4 * x) * F t ^ 3) + F t ^ 4 := by
    funext t; ring
  rw [e, S_add, S_add, S_add, S_add, S_const, S_smul, S_smul (a := 6 * x ^ 2), S_smul (a := 4 * x)]

/-- `Y_k(t) = t - k c` -/
def Yc (p k : ℕ) (t : ℤ) : ℝ := (t : ℝ) - k * cc p

/-- the first four centred moments of the digit sum -/
theorem moments (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    S p k (Yc p k) = 0 ∧
    S p k (fun t => Yc p k t ^ 2) = (p : ℝ) ^ k * (k * vv p) ∧
    S p k (fun t => Yc p k t ^ 3) = 0 ∧
    S p k (fun t => Yc p k t ^ 4) = (p : ℝ) ^ k * (k * ((∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p) +
      3 * k * (k - 1) * vv p ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set w := (∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4) / p with hw
  have hx1 : ∑ d ∈ range p, ((d : ℝ) - cc p) = 0 := sum_reflect_odd p (by omega) id (fun x => rfl)
  have hx3 : ∑ d ∈ range p, ((d : ℝ) - cc p) ^ 3 = 0 :=
    sum_reflect_odd p (by omega) (fun x => x ^ 3) (fun x => by ring)
  have hx2 := sum_sq_dev p
  have hx4 : ∑ d ∈ range p, ((d : ℝ) - cc p) ^ 4 = p * w := by rw [hw]; field_simp
  induction k with
  | zero =>
    simp only [Yc, S_zero]; push_cast; simp
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hY : ∀ d : ℕ, (fun t : ℤ => Yc p (k + 1) ((d : ℤ) + t)) = fun t => ((d : ℝ) - cc p) + Yc p k t := by
      intro d; funext t; simp only [Yc]; push_cast; ring
    have hrec : ∀ (f : ℝ → ℝ), S p (k + 1) (fun t => f (Yc p (k + 1) t)) =
        ∑ d ∈ range p, S p k (fun t => f (((d : ℝ) - cc p) + Yc p k t)) := by
      intro f; rw [S_succ p k hp]
      apply sum_congr rfl; intro d _
      congr 1; funext t; congr 1; simp only [Yc]; push_cast; ring
    have hp1 : (p : ℝ) ^ (k + 1) = (p : ℝ) ^ k * p := pow_succ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hrec id; simp only [id] at this
      rw [show (Yc p (k + 1)) = fun t => Yc p (k + 1) t from rfl, this]
      rw [sum_congr rfl (fun (d : ℕ) _ => S_poly1 p k ((d : ℝ) - cc p) (Yc p k))]
      rw [sum_add_distrib, ← mul_sum, hx1, h1]; simp
    · rw [hrec (fun y => y ^ 2)]
      rw [sum_congr rfl (fun (d : ℕ) _ => S_poly2 p k ((d : ℝ) - cc p) (Yc p k))]
      simp only [h1, h2]
      have e : ∀ d ∈ range p, (p : ℝ) ^ k * ((d : ℝ) - cc p) ^ 2 + 2 * ((d : ℝ) - cc p) * 0 +
          (p : ℝ) ^ k * (k * vv p) = (p : ℝ) ^ k * ((d : ℝ) - cc p) ^ 2 + (p : ℝ) ^ k * (k * vv p) :=
        fun d _ => by ring
      rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, hx2, sum_const, card_range, nsmul_eq_mul, hp1]
      push_cast; ring
    · rw [hrec (fun y => y ^ 3)]
      rw [sum_congr rfl (fun (d : ℕ) _ => S_poly3 p k ((d : ℝ) - cc p) (Yc p k))]
      simp only [h1, h2, h3]
      have e : ∀ d ∈ range p, (p : ℝ) ^ k * ((d : ℝ) - cc p) ^ 3 + 3 * ((d : ℝ) - cc p) ^ 2 * 0 +
          3 * ((d : ℝ) - cc p) * ((p : ℝ) ^ k * (k * vv p)) + 0 =
          (p : ℝ) ^ k * ((d : ℝ) - cc p) ^ 3 + (3 * ((p : ℝ) ^ k * (k * vv p))) * ((d : ℝ) - cc p) :=
        fun d _ => by ring
      rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, hx1, hx3]; ring
    · rw [hrec (fun y => y ^ 4)]
      rw [sum_congr rfl (fun (d : ℕ) _ => S_poly4 p k ((d : ℝ) - cc p) (Yc p k))]
      simp only [h1, h2, h3, h4]
      have e : ∀ d ∈ range p, (p : ℝ) ^ k * ((d : ℝ) - cc p) ^ 4 + 4 * ((d : ℝ) - cc p) ^ 3 * 0 +
          6 * ((d : ℝ) - cc p) ^ 2 * ((p : ℝ) ^ k * (k * vv p)) + 4 * ((d : ℝ) - cc p) * 0 +
          (p : ℝ) ^ k * (k * w + 3 * k * (k - 1) * vv p ^ 2) =
          (p : ℝ) ^ k * ((d : ℝ) - cc p) ^ 4 + (6 * ((p : ℝ) ^ k * (k * vv p))) * ((d : ℝ) - cc p) ^ 2 +
          (p : ℝ) ^ k * (k * w + 3 * k * (k - 1) * vv p ^ 2) := fun d _ => by ring
      rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hx4, hx2,
        sum_const, card_range, nsmul_eq_mul, hp1]
      push_cast; ring

end DigitSumAux
end SpherePack
