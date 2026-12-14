import OneThird.Setup45

/-!
# Section 4.2: three elements of `T` with `l = 5`
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

/-! ### Numerical lemmas: (22) and the final contradiction -/

lemma s4b_Q4 (z : ℝ) (h1 : 8547/10000 ≤ z) (h2 : z ≤ 8772/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2 + z^3 + z^4) -
      (1 - z)^2 / (676/1000) * (1 + 2*z + 3*z^2 + 4*z^3) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 8547/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q3 (z : ℝ) (h1 : 8130/10000 ≤ z) (h2 : z ≤ 8548/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2 + z^3) -
      (1 - z)^2 / (676/1000) * (1 + 2*z + 3*z^2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 8130/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2 (z : ℝ) (h1 : 7662/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7662/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2' (z : ℝ) (h1 : 7656/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7656/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2'' (z : ℝ) (h1 : 7655/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7655/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2w (z : ℝ) (h1 : 7654/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7654/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2v (z : ℝ) (h1 : 7653/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7653/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2u (z : ℝ) (h1 : 7652/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7652/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2s (z : ℝ) (h1 : 7651/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7651/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

lemma s4b_Q2r (z : ℝ) (h1 : 7650/10000 ≤ z) (h2 : z ≤ 8131/10000) :
    6141/20000 < (1 - z) * (1 + z + z^2) -
      (1 - z)^2 / (676/1000) * (1 + 2*z) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), sq_nonneg (z - 7650/10000),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)]

/-- (22) from the finite form of (21). -/
lemma s4b_num22 (a b z : ℝ) (ha : 0 < a) (hb1 : 141/1000 ≤ b) (hb2 : b ≤ 6141/20000) (hz0 : 0 < z)
    (hz : z * (1 + b) = 1)
    (hS : ∀ M : ℕ, ∑ i ∈ Finset.range (M + 1), (1 - z) * z ^ i * (1 - i * a) ≤ 6141/20000) :
    b < 676/1000 * a := by
  by_contra hab
  push_neg at hab
  have haz : a * z ≤ (1 - z) / (676/1000) := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  rcases le_or_gt b (17/100) with hb17 | hb17
  · have h1 : 8547/10000 ≤ z := by nlinarith
    have h2 : z ≤ 8772/10000 := by nlinarith
    have hQ := s4b_Q4 z h1 h2
    have hc : 0 ≤ (1 - z) * (1 + 2*z + 3*z^2 + 4*z^3) := by
      apply mul_nonneg (by linarith); positivity
    have key := mul_le_mul_of_nonneg_left haz hc
    have h4 := hS 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4
    push_cast at h4
    nlinarith
  rcases le_or_gt b (23/100) with hb23 | hb23
  · have h1 : 8130/10000 ≤ z := by nlinarith
    have h2 : z ≤ 8548/10000 := by nlinarith
    have hQ := s4b_Q3 z h1 h2
    have hc : 0 ≤ (1 - z) * (1 + 2*z + 3*z^2) := by
      apply mul_nonneg (by linarith); positivity
    have key := mul_le_mul_of_nonneg_left haz hc
    have h4 := hS 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4
    push_cast at h4
    nlinarith
  · have h1 : 7650/10000 ≤ z := by nlinarith
    have h2 : z ≤ 8131/10000 := by nlinarith
    have hQ := s4b_Q2r z h1 h2
    have hc : 0 ≤ (1 - z) * (1 + 2*z) := by
      apply mul_nonneg (by linarith); positivity
    have key := mul_le_mul_of_nonneg_left haz hc
    have h4 := hS 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4
    push_cast at h4
    nlinarith

set_option maxHeartbeats 1000000 in
/-- The final numerical contradiction of the case `l = 5`. -/
lemma s4b_final (t r a b H6 : ℝ) (ht0 : 0 < t) (ht1 : 1 / t < 4672/1000) (ht2 : t ≤ 6141/20000)
    (hr1 : r ≤ t) (hr2 : (1 - t) * t ≤ r) (ha : 0 < a) (hb : 0 < b)
    (h20 : a * (1 + r + (1 + 2 * r * (1 - t)) * b) ≤ 6141/20000)
    (h22 : 141/1000 ≤ b → b < 676/1000 * a)
    (hE : 6 ≤ 1 / b → 4 - 3 * t - 3 * r + 8112/10000 + 14581/100000 / a + 346475/1000000 +
      14581/100000 / b + 346475/1000000 + 11858/100000 * (1 / b) + 454/1000 ≤ H6)
    (hF : 6 ≤ 1 / b → 1 + t + (1 + 1 / a) / 2 + 14581/100000 / b + 346475/1000000 +
      11858/100000 * (1 / b) + 454/1000 ≤ H6)
    (hG : H6 < 6784/1000) : False := by
  have ht1' : 1 < 4672/1000 * t := by
    rw [div_lt_iff₀ ht0] at ht1
    linarith
  have hr14 : 141/1000 < r := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 2 * r * (1 - t) := ⟨_, rfl⟩
  rw [← hc] at h20
  have hc1 : 1 + 13859/10000 * r ≤ c := by
    have := mul_nonneg (show (0 : ℝ) ≤ r by linarith) (show (0 : ℝ) ≤ 6141/20000 - t by linarith)
    nlinarith
  have hc2 : c ≤ 2 := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 / b := ⟨_, rfl⟩
  have hAa : a * A = 1 := by rw [hA]; field_simp
  have hBb : b * B = 1 := by rw [hB]; field_simp
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hX : 1 + r + c * b ≤ 6141/20000 * A := by
    have : a * (1 + r + c * b) ≤ a * (6141/20000 * A) := by
      calc a * (1 + r + c * b) ≤ 6141/20000 := h20
        _ = a * (6141/20000 * A) := by rw [mul_left_comm, hAa, mul_one]
    exact le_of_mul_le_mul_left this ha
  have hB6 : 6 ≤ B := by
    rcases lt_or_ge b (141/1000) with hb14 | hb14
    · nlinarith
    · have h1 := h22 hb14
      have h2 : a * (1282/1000) ≤ 6141/20000 := by nlinarith
      nlinarith
  have e1 : ∀ x : ℝ, x / a = x * A := fun x => by rw [hA]; ring
  have e2 : ∀ x : ℝ, x / b = x * B := fun x => by rw [hB]; ring
  have hE' := hE (by rw [← hB]; exact hB6)
  have hF' := hF (by rw [← hB]; exact hB6)
  rw [e1, e2, ← hB] at hE'
  rw [e2, ← hA, ← hB] at hF'
  have hE2 : 595815/100000 - 3 * t - 3 * r + 14581/100000 * A + 26439/100000 * B ≤ H6 := by
    linarith
  have hF2 : 2300475/1000000 + t + 1/2 * A + 26439/100000 * B ≤ H6 := by
    linarith
  rcases lt_or_ge b (141/1000) with hb14 | hb14
  · -- `b < .141`
    have hBl : 1000/141 ≤ B := by nlinarith
    have hp1 := mul_nonneg (sub_nonneg.2 hb14.le) (sub_nonneg.2 hBl)
    have hcb : 0 ≤ (141/1000 - b) * (1329/100 - 1/2 * c / (6141/20000)) := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, div_le_iff₀ (by norm_num)]
      nlinarith
    have hcb' : 0 ≤ (141/1000 - b) * (1329/100 - 14581/100000 * c / (6141/20000)) := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, div_le_iff₀ (by norm_num)]
      nlinarith
    rcases le_or_gt r (265/1000) with hr27 | hr27
    · linarith only [hE2, hp1, hBb, hcb', hX, hc1, hr27, hG, ht2, hb14, hb]
    · linarith only [hF2, hp1, hBb, hcb, hX, hc1, hr27, hG, hr1, hb14, hb]
  · -- `b ≥ .141`
    have h1 := h22 hb14
    have hAB : A < 676/1000 * B := by
      have h2 := mul_lt_mul_of_pos_right h1 (mul_pos hA0 hB0)
      have e3 : b * (A * B) = A := by rw [mul_comm A B, ← mul_assoc, hBb, one_mul]
      have e4 : 676/1000 * a * (A * B) = 676/1000 * B := by
        rw [mul_assoc (676/1000) a, ← mul_assoc a A B, hAa, one_mul]
      linarith
    have hcb : c * (141/1000) ≤ c * b := mul_le_mul_of_nonneg_left hb14 (by linarith)
    rcases le_or_gt r (26/100) with hr26 | hr26
    · linarith only [hE2, hAB, hX, hcb, hc1, hr26, hG, ht2]
    · linarith only [hE2, hF2, hAB, hX, hcb, hc1, hr26, hG, hr1]


/-! ### Ranks inside a prefix -/

theorem s4b_rk_prefix2 {l : List α} {x y : α} (h : [x, y] <+: l) (hxy : x ≠ y) :
    rk l x = 1 ∧ rk l y = 2 := by
  obtain ⟨t, rfl⟩ := h
  simp [rk, List.idxOf_cons, hxy]

theorem s4b_rk_prefix3 {l : List α} {x y z : α} (h : [x, y, z] <+: l) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : rk l x = 1 ∧ rk l y = 2 ∧ rk l z = 3 := by
  obtain ⟨t, rfl⟩ := h
  simp [rk, List.idxOf_cons, hxy, hxz, hyz]

theorem s4b_cast {n1 m c : ℕ} (h : n1 + c ≤ m) : (n1 : ℝ) + (c : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast h

/-- Pointwise form of `E min(N, L) ≥ 2 - p_j - p_k + 2 c_l`. -/
theorem s4b_emin_pt {p3 p4 q1 q2 : Prop} {_ : Decidable p3} {_ : Decidable p4}
    {_ : Decidable q1} {_ : Decidable q2} (n1 n2 n3 n4 n5 : ℕ)
    (hp3 : p3 ↔ n3 = n1 + 1) (hp4 : p4 ↔ n4 = n1 + 1)
    (h13 : n1 < n3) (h14 : n1 < n4) (d34 : n3 ≠ n4) (d23 : n2 ≠ n3) (d24 : n2 ≠ n4)
    (d35 : n5 ≠ n3) (d45 : n5 ≠ n4)
    (f1 : q1 → n1 = 1 ∧ n2 = 2 ∧ n5 = 3) (f2 : q2 → n1 = 1 ∧ n5 = 2 ∧ n2 = 3) :
    2 - (if p3 then (1 : ℝ) else 0) - (if p4 then 1 else 0) + (if q1 then 1 else 0) +
        (if q2 then 1 else 0) ≤ ((min n3 n4 : ℕ) : ℝ) - n1 := by
  by_cases hq1 : q1
  · obtain ⟨e1, e2, e5⟩ := f1 hq1
    have hn2 : ¬ q2 := fun h => by have := f2 h; omega
    rw [if_pos hq1, if_neg hn2, if_neg (show ¬ p3 by rw [hp3]; omega),
      if_neg (show ¬ p4 by rw [hp4]; omega)]
    have := s4b_cast (n1 := n1) (m := min n3 n4) (c := 3) (by omega)
    push_cast at this ⊢
    linarith
  · rw [if_neg hq1]
    by_cases hq2 : q2
    · obtain ⟨e1, e5, e2⟩ := f2 hq2
      rw [if_pos hq2, if_neg (show ¬ p3 by rw [hp3]; omega),
        if_neg (show ¬ p4 by rw [hp4]; omega)]
      have := s4b_cast (n1 := n1) (m := min n3 n4) (c := 3) (by omega)
      push_cast at this ⊢
      linarith
    · rw [if_neg hq2]
      by_cases h3 : p3
      · rw [hp3] at h3
        rw [if_pos (hp3.2 h3), if_neg (show ¬ p4 by rw [hp4]; omega)]
        have := s4b_cast (n1 := n1) (m := min n3 n4) (c := 1) (by omega)
        push_cast at this ⊢
        linarith
      · rw [if_neg h3]
        rw [hp3] at h3
        by_cases h4 : p4
        · rw [if_pos h4]
          rw [hp4] at h4
          have := s4b_cast (n1 := n1) (m := min n3 n4) (c := 1) (by omega)
          push_cast at this ⊢
          linarith
        · rw [if_neg h4]
          rw [hp4] at h4
          have := s4b_cast (n1 := n1) (m := min n3 n4) (c := 2) (by omega)
          push_cast at this ⊢
          linarith

namespace FP

variable (P : FP α)

/-- Bai–Chan Lemma 12.2 (both parts) for the ideal `{x}` of a minimal element `x`. -/
theorem s4b_bc122 (I : Inputs) {x u v : α} (hxmin : P.IsMin x) (hu : u ∈ P.S) (hv : v ∈ P.S)
    (hxu : P.lt x u) (hxv : P.lt x v) (huv : u ≠ v) :
    P.Pr (fun l => rk l v = rk l x + 1) *
        P.Ex (fun l => ((min (rk l u) (rk l v) : ℕ) : ℝ) - (rk l x : ℝ)) ≤ P.prec v u ∧
    P.Ex (fun l => 1 - (1 + P.Pr (fun l => rk l v = rk l x + 1)) ^
        (-((rk l u : ℝ) - (rk l x : ℝ)))) ≤ P.prec v u := by
  have hx := hxmin.1
  have hideal : P.IsIdeal {x} := by
    refine ⟨Finset.singleton_subset_iff.2 hx, ?_⟩
    intro a ha z hz hza
    rw [Finset.mem_singleton] at ha
    subst ha
    exact absurd hza (hxmin.2 z hz)
  have hun : u ∉ ({x} : Finset α) := by
    rw [Finset.mem_singleton]
    intro h
    subst h
    exact P.irrefl _ hxu
  have hvn : v ∉ ({x} : Finset α) := by
    rw [Finset.mem_singleton]
    intro h
    subst h
    exact P.irrefl _ hxv
  have hC : ∀ l ∈ P.ext, rk l x < rk l u ∧ rk l x < rk l v := fun l hl =>
    ⟨P.rk_lt_rk hl hx hu hxu, P.rk_lt_rk hl hx hv hxv⟩
  have hC1 : P.Pr (fun l => ({x} : Finset α).sup (rk l) < rk l u ∧
      ({x} : Finset α).sup (rk l) < rk l v) = 1 := by
    rw [← P.Pr_true]
    apply P.Pr_congr
    intro l hl
    rw [Finset.sup_singleton]
    exact iff_true_intro (hC l hl)
  have hpos : 0 < P.Pr (fun l => ({x} : Finset α).sup (rk l) < rk l u ∧
      ({x} : Finset α).sup (rk l) < rk l v) := by
    rw [hC1]
    norm_num
  obtain ⟨h1, h2⟩ := I.bc122 P {x} u v hideal hu hv hun hvn huv hpos
  have hb : P.Pr (fun l => (({x} : Finset α).sup (rk l) < rk l u ∧
      ({x} : Finset α).sup (rk l) < rk l v) ∧ rk l v = ({x} : Finset α).sup (rk l) + 1) =
      P.Pr (fun l => rk l v = rk l x + 1) := by
    apply P.Pr_congr
    intro l hl
    rw [Finset.sup_singleton]
    exact ⟨fun h => h.2, fun h => ⟨hC l hl, h⟩⟩
  have hp : P.Pr (fun l => (({x} : Finset α).sup (rk l) < rk l u ∧
      ({x} : Finset α).sup (rk l) < rk l v) ∧ rk l v < rk l u) = P.prec v u := by
    unfold prec
    apply P.Pr_congr
    intro l hl
    rw [Finset.sup_singleton]
    exact ⟨fun h => h.2, fun h => ⟨hC l hl, h⟩⟩
  rw [hC1, hb, div_one, hp] at h1 h2
  constructor
  · refine le_trans (le_of_eq ?_) h1
    congr 1
    apply P.Ex_congr
    intro l hl
    rw [Finset.sup_singleton, if_pos (hC l hl)]
  · refine le_trans (le_of_eq ?_) h2
    apply P.Ex_congr
    intro l hl
    rw [Finset.sup_singleton, if_pos (hC l hl)]

/-- The finite form of (21): `∑_{i ≤ M} (1-z) z^i (1 - i p_y) ≤ E[1 - z^{f(y) - f(x)}]`. -/
theorem s4b_tail {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : P.lt x y) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), (1 - z) * z ^ i * (1 - i * P.pf y) ≤
      P.Ex (fun l => 1 - z ^ (rk l y - rk l x)) := by
  have hne : x ≠ y := fun h => P.irrefl x (by rw [← h] at hxy; exact hxy)
  have hatom : ∀ m : ℕ, 1 ≤ m → P.Pr (fun l => rk l y - rk l x = m) ≤ P.pf y := by
    intro m hm
    calc P.Pr (fun l => rk l y - rk l x = m)
        ≤ P.Pr (fun l => (rk l x : ℤ) - rk l y = -(m : ℤ)) := by
          apply P.Pr_mono
          intro l hl h
          have := P.rk_lt_rk hl hx hy hxy
          omega
      _ ≤ P.pf y := P.atom_le hy hx hne (by omega)
  have hcdf : ∀ i : ℕ, P.Pr (fun l => rk l y - rk l x ≤ i) ≤ i * P.pf y := by
    intro i
    induction i with
    | zero =>
      have h0 : P.Pr (fun l => rk l y - rk l x ≤ 0) = 0 := by
        rw [← P.Pr_false]
        apply P.Pr_congr
        intro l hl
        have := P.rk_lt_rk hl hx hy hxy
        simp only [iff_false]
        omega
      rw [h0]
      simp
    | succ i ih =>
      calc P.Pr (fun l => rk l y - rk l x ≤ i + 1)
          ≤ P.Pr (fun l => rk l y - rk l x ≤ i ∨ rk l y - rk l x = i + 1) := by
            apply P.Pr_mono
            intro l _ h
            omega
        _ ≤ P.Pr (fun l => rk l y - rk l x ≤ i) + P.Pr (fun l => rk l y - rk l x = i + 1) :=
            P.Pr_or_le _ _
        _ ≤ i * P.pf y + P.pf y := add_le_add ih (hatom (i + 1) (by omega))
        _ = ((i + 1 : ℕ) : ℝ) * P.pf y := by push_cast; ring
  have htail : ∀ i : ℕ, 1 - i * P.pf y ≤ P.Pr (fun l => i < rk l y - rk l x) := by
    intro i
    have h1 : P.Pr (fun l => i < rk l y - rk l x) = 1 - P.Pr (fun l => rk l y - rk l x ≤ i) := by
      rw [← P.Pr_compl]
      apply P.Pr_congr
      intro l _
      exact not_le.symm
    rw [h1]
    linarith [hcdf i]
  have hpt : ∀ l ∈ P.ext, ∑ i ∈ Finset.range (M + 1),
      (1 - z) * z ^ i * (if i < rk l y - rk l x then 1 else 0) ≤ 1 - z ^ (rk l y - rk l x) := by
    intro l _
    calc ∑ i ∈ Finset.range (M + 1), (1 - z) * z ^ i * (if i < rk l y - rk l x then 1 else 0)
        = ∑ i ∈ (Finset.range (M + 1)).filter (fun i => i < rk l y - rk l x),
            (1 - z) * z ^ i := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> simp
      _ ≤ ∑ i ∈ Finset.range (rk l y - rk l x), (1 - z) * z ^ i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
          · intro i _ _
            exact mul_nonneg (by linarith) (pow_nonneg hz0 _)
      _ = 1 - z ^ (rk l y - rk l x) := by rw [← Finset.mul_sum, mul_neg_geom_sum]
  calc ∑ i ∈ Finset.range (M + 1), (1 - z) * z ^ i * (1 - i * P.pf y)
      ≤ ∑ i ∈ Finset.range (M + 1), (1 - z) * z ^ i * P.Pr (fun l => i < rk l y - rk l x) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (htail i) (mul_nonneg (by linarith) (pow_nonneg hz0 _))
    _ = P.Ex (fun l => ∑ i ∈ Finset.range (M + 1),
          (1 - z) * z ^ i * (if i < rk l y - rk l x then 1 else 0)) := by
        rw [P.Ex_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [P.Ex_const_mul, P.s45_Ex_ind]
    _ ≤ P.Ex (fun l => 1 - z ^ (rk l y - rk l x)) := P.Ex_mono hpt

variable {P}

/-- Section 4.2: the earliest three labels `j < k < l` of `T` with `l = 5`. -/
theorem sec4_three_l5 {I : Inputs} {L : P.Lab} (hS : P.S45 I L) {j k l : ℕ}
    (hj : j ∈ P.TL L) (hk : k ∈ P.TL L) (hl : l ∈ P.TL L) (hjk : j < k) (hkl : k < l)
    (hfirst : ∀ i ∈ P.TL L, i < l → i = j ∨ i = k) (hl5 : l = 5) : False := by
  subst hl5
  obtain ⟨hj3, -⟩ := hS.TL_ge3 hj
  obtain ⟨-, hn5⟩ := hS.TL_ge3 hl
  have hj' : j = 3 := by omega
  have hk' : k = 4 := by omega
  subst hj' hk'
  have hHQ := hS.hHQ
  -- the labels `1, …, 5`
  have m : ∀ i, 1 ≤ i → i ≤ 5 → L.v i ∈ P.S := fun i h1 h2 => L.mem i h1 (by omega)
  have ne : ∀ i j, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i ≠ j → L.v i ≠ L.v j :=
    fun i j h1 h2 h3 h4 hij h => hij (L.inj h1 (by omega) h3 (by omega) h)
  have m1 := m 1 (by norm_num) (by norm_num)
  have m2 := m 2 (by norm_num) (by norm_num)
  have m3 := m 3 (by norm_num) (by norm_num)
  have m4 := m 4 (by norm_num) (by norm_num)
  have m5 := m 5 (by norm_num) (by norm_num)
  have n12 := ne 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n15 := ne 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n23 := ne 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n24 := ne 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n25 := ne 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n34 := ne 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n35 := ne 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n45 := ne 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlt1 : ∀ i ∈ P.TL L, P.lt (L.v 1) (L.v i) := fun i hi =>
    ((P.mem_below).1 (by rw [hS.TL_below hi]; exact Finset.mem_singleton_self _)).2
  have l13 := hlt1 3 hj
  have l14 := hlt1 4 hk
  have l15 := hlt1 5 hl
  have hmin1 := hS.min1
  have hmin2 := hS.min2
  have hpT3 := hS.pf_T hj
  have hpT4 := hS.pf_T hk
  have hpT5 := hS.pf_T hl
  -- `t`, `r`
  have ht0 : 0 < P.pf (L.v 2) := P.pf_pos m2
  have ht2 := hS.t_le
  have hr1 := hS.r_le
  have hr2 := hS.r_ge
  have hH : ∀ i, 1 ≤ i → i ≤ 5 → L.H i = P.h (L.v i) := fun i h1 h2 => L.H_of_le h1 (by omega)
  have ht1 : 1 / P.pf (L.v 2) < 4672/1000 := by
    have hw := P.w_ge m2
    have hhw := P.h_eq_w_of_min hmin2
    have h11 := hS.h11 2 (by norm_num) (by omega)
    rw [hH 2 (by norm_num) (by norm_num)] at h11
    have := (abs_lt.1 h11).2
    linarith
  -- (20)
  have ha0 : 0 < P.pf (L.v 4) := P.pf_pos m4
  have hb0 : 0 < P.pf (L.v 5) := P.pf_pos m5
  have hm34 := L.minority I hHQ (i := 3) (j := 4) (by norm_num) (by norm_num) (by omega)
  have hm45 := L.minority I hHQ (i := 4) (j := 5) (by norm_num) (by norm_num) (by omega)
  obtain ⟨hB1, -⟩ := P.s4b_bc122 I hmin1 m3 m4 l13 l14 n34
  rw [← hpT4] at hB1
  have hEmin : 2 - P.pf (L.v 3) - P.pf (L.v 4) + 2 * P.c12 L (L.v 5) ≤
      P.Ex (fun l => ((min (rk l (L.v 3)) (rk l (L.v 4)) : ℕ) : ℝ) - (rk l (L.v 1) : ℝ)) := by
    obtain ⟨E3, hE3⟩ : ∃ E : List α → Prop, E = fun l => rk l (L.v 3) = rk l (L.v 1) + 1 :=
      ⟨_, rfl⟩
    obtain ⟨E4, hE4⟩ : ∃ E : List α → Prop, E = fun l => rk l (L.v 4) = rk l (L.v 1) + 1 :=
      ⟨_, rfl⟩
    obtain ⟨Q1, hQ1⟩ : ∃ E : List α → Prop, E = fun l => [L.v 1, L.v 2, L.v 5] <+: l :=
      ⟨_, rfl⟩
    obtain ⟨Q2, hQ2⟩ : ∃ E : List α → Prop, E = fun l => [L.v 1, L.v 5, L.v 2] <+: l :=
      ⟨_, rfl⟩
    have key : ∀ l ∈ P.ext, 2 - (if E3 l then (1 : ℝ) else 0) - (if E4 l then 1 else 0) +
        (if Q1 l then 1 else 0) + (if Q2 l then 1 else 0) ≤
        ((min (rk l (L.v 3)) (rk l (L.v 4)) : ℕ) : ℝ) - (rk l (L.v 1) : ℝ) := by
      intro l hl
      apply s4b_emin_pt (rk l (L.v 1)) (rk l (L.v 2)) (rk l (L.v 3)) (rk l (L.v 4))
        (rk l (L.v 5))
      · rw [hE3]
      · rw [hE4]
      · exact P.rk_lt_rk hl m1 m3 l13
      · exact P.rk_lt_rk hl m1 m4 l14
      · exact fun h => n34 (P.rk_inj hl m3 m4 h)
      · exact fun h => n23 (P.rk_inj hl m2 m3 h)
      · exact fun h => n24 (P.rk_inj hl m2 m4 h)
      · exact fun h => n35 (P.rk_inj hl m3 m5 h.symm)
      · exact fun h => n45 (P.rk_inj hl m4 m5 h.symm)
      · intro h
        rw [hQ1] at h
        exact s4b_rk_prefix3 h n12 n15 n25
      · intro h
        rw [hQ2] at h
        obtain ⟨e1, e5, e2⟩ := s4b_rk_prefix3 h n15 n12 (Ne.symm n25)
        exact ⟨e1, e5, e2⟩
    have hEx := P.Ex_mono key
    have hL : P.Ex (fun l => 2 - (if E3 l then (1 : ℝ) else 0) - (if E4 l then 1 else 0) +
        (if Q1 l then 1 else 0) + (if Q2 l then 1 else 0)) =
        2 - P.Pr E3 - P.Pr E4 + P.Pr Q1 + P.Pr Q2 := by
      rw [P.Ex_add, P.Ex_add, P.Ex_sub, P.Ex_sub, P.Ex_const, P.Ex_indicator, P.Ex_indicator,
        P.Ex_indicator, P.Ex_indicator]
    rw [hL] at hEx
    subst hE3 hE4 hQ1 hQ2
    have hc := (hS.c_eq hl).2
    have hc0 : P.c12 L (L.v 5) = P.Pr (fun l => [L.v 1, L.v 2, L.v 5] <+: l) := rfl
    rw [hpT3, hpT4]
    linarith
  have hdisj : P.pf (L.v 3) + P.pf (L.v 4) + P.pf (L.v 5) + P.r12 L ≤ 1 := by
    have d1 : P.Pr (fun l => rk l (L.v 5) = rk l (L.v 1) + 1 ∨ [L.v 1, L.v 2] <+: l) =
        P.Pr (fun l => rk l (L.v 5) = rk l (L.v 1) + 1) + P.Pr (fun l => [L.v 1, L.v 2] <+: l) := by
      apply P.Pr_or
      rintro l hl ⟨h5, h12⟩
      obtain ⟨e1, e2⟩ := s4b_rk_prefix2 h12 n12
      exact n25 (P.rk_inj hl m2 m5 (by omega))
    have d2 : P.Pr (fun l => rk l (L.v 4) = rk l (L.v 1) + 1 ∨
        (rk l (L.v 5) = rk l (L.v 1) + 1 ∨ [L.v 1, L.v 2] <+: l)) =
        P.Pr (fun l => rk l (L.v 4) = rk l (L.v 1) + 1) +
          P.Pr (fun l => rk l (L.v 5) = rk l (L.v 1) + 1 ∨ [L.v 1, L.v 2] <+: l) := by
      apply P.Pr_or
      rintro l hl ⟨h4, h5 | h12⟩
      · exact n45 (P.rk_inj hl m4 m5 (by omega))
      · obtain ⟨e1, e2⟩ := s4b_rk_prefix2 h12 n12
        exact n24 (P.rk_inj hl m2 m4 (by omega))
    have d3 : P.Pr (fun l => rk l (L.v 3) = rk l (L.v 1) + 1 ∨
        (rk l (L.v 4) = rk l (L.v 1) + 1 ∨
          (rk l (L.v 5) = rk l (L.v 1) + 1 ∨ [L.v 1, L.v 2] <+: l))) =
        P.Pr (fun l => rk l (L.v 3) = rk l (L.v 1) + 1) +
          P.Pr (fun l => rk l (L.v 4) = rk l (L.v 1) + 1 ∨
            (rk l (L.v 5) = rk l (L.v 1) + 1 ∨ [L.v 1, L.v 2] <+: l)) := by
      apply P.Pr_or
      rintro l hl ⟨h3, h4 | h5 | h12⟩
      · exact n34 (P.rk_inj hl m3 m4 (by omega))
      · exact n35 (P.rk_inj hl m3 m5 (by omega))
      · obtain ⟨e1, e2⟩ := s4b_rk_prefix2 h12 n12
        exact n23 (P.rk_inj hl m2 m3 (by omega))
    have hle := P.Pr_le_one (fun l => rk l (L.v 3) = rk l (L.v 1) + 1 ∨
        (rk l (L.v 4) = rk l (L.v 1) + 1 ∨
          (rk l (L.v 5) = rk l (L.v 1) + 1 ∨ [L.v 1, L.v 2] <+: l)))
    have hr12 : P.r12 L = P.Pr (fun l => [L.v 1, L.v 2] <+: l) := rfl
    rw [hpT3, hpT4, hpT5, hr12]
    linarith
  have h17 := (hS.eq17 hl).2.1
  have h20 : P.pf (L.v 4) * (1 + P.r12 L + (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) *
      P.pf (L.v 5)) ≤ 6141/20000 := by
    have hX : 1 + P.r12 L + (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) * P.pf (L.v 5) ≤
        P.Ex (fun l => ((min (rk l (L.v 3)) (rk l (L.v 4)) : ℕ) : ℝ) - (rk l (L.v 1) : ℝ)) := by
      linarith
    calc P.pf (L.v 4) * (1 + P.r12 L + (1 + 2 * P.r12 L * (1 - P.pf (L.v 2))) * P.pf (L.v 5))
        ≤ P.pf (L.v 4) *
          P.Ex (fun l => ((min (rk l (L.v 3)) (rk l (L.v 4)) : ℕ) : ℝ) - (rk l (L.v 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hX ha0.le
      _ ≤ P.prec (L.v 4) (L.v 3) := hB1
      _ ≤ 6141/20000 := hm34
  -- (21), (22)
  have hb305 : P.pf (L.v 5) ≤ 6141/20000 := by
    refine le_trans ?_ hm45
    rw [hpT5]
    unfold prec
    apply P.Pr_mono
    intro l hl h
    have h1 := P.rk_lt_rk hl m1 m4 l14
    have h2 : rk l (L.v 4) ≠ rk l (L.v 5) := fun h' => n45 (P.rk_inj hl m4 m5 h')
    omega
  obtain ⟨-, hB2⟩ := P.s4b_bc122 I hmin1 m4 m5 l14 l15 n45
  rw [← hpT5] at hB2
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (1 + P.pf (L.v 5))⁻¹ := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzb : z * (1 + P.pf (L.v 5)) = 1 := by rw [hz]; field_simp
  have hz1 : z ≤ 1 := by nlinarith
  have hG : ∀ M : ℕ, ∑ i ∈ Finset.range (M + 1), (1 - z) * z ^ i * (1 - i * P.pf (L.v 4)) ≤
      6141/20000 := by
    intro M
    have h1 := P.s4b_tail m1 m4 l14 hz0.le hz1 M
    have h2 : P.Ex (fun l => 1 - z ^ (rk l (L.v 4) - rk l (L.v 1))) =
        P.Ex (fun l => 1 - (1 + P.pf (L.v 5)) ^ (-((rk l (L.v 4) : ℝ) - (rk l (L.v 1) : ℝ)))) := by
      apply P.Ex_congr
      intro l hl
      have hlt := P.rk_lt_rk hl m1 m4 l14
      rw [hz, ← Nat.cast_sub hlt.le, Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]
    linarith
  have h22 : 141/1000 ≤ P.pf (L.v 5) → P.pf (L.v 5) < 676/1000 * P.pf (L.v 4) :=
    fun hb14 => s4b_num22 _ _ z ha0 hb14 hb305 hz0 hzb hG
  -- heights
  have g2 : 8112/10000 ≤ L.H 3 - L.H 2 := (L.gap I hHQ 2 (by omega)).1
  rw [hH 2 (by norm_num) (by norm_num), hH 3 (by norm_num) (by norm_num)] at g2
  obtain ⟨-, -, e15c, e15d⟩ := hS.eq15
  have hb34 := P.bc124 I hHQ m3 m4 n34 (L.mono 3 4 (by norm_num) (by norm_num) (by omega))
    (by rw [hS.TL_below hk, hS.TL_below hj])
  obtain ⟨q0, qp, -, -, -, q34⟩ := hb34
  have hb45 := P.bc124 I hHQ m4 m5 n45 (L.mono 4 5 (by norm_num) (by norm_num) (by omega))
    (by rw [hS.TL_below hl, hS.TL_below hk])
  obtain ⟨s0, sp, -, -, -, s45⟩ := hb45
  have c34 : (0 : ℝ) ≤ (((P.below (L.v 3)).filter
      (fun v => P.below (L.v 4) ⊆ P.below v)).card : ℝ) := Nat.cast_nonneg _
  have c45 : (0 : ℝ) ≤ (((P.below (L.v 4)).filter
      (fun v => P.below (L.v 5) ⊆ P.below v)).card : ℝ) := Nat.cast_nonneg _
  have i34 : 14581/100000 / P.pf (L.v 4) ≤
      14581/100000 / P.Pr (fun l => rk l (L.v 4) = rk l (L.v 3) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) q0 qp
  have i45 : 14581/100000 / P.pf (L.v 5) ≤
      14581/100000 / P.Pr (fun l => rk l (L.v 5) = rk l (L.v 4) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) s0 sp
  have g5 : GapFor (L.H 6 - L.H 5) (P.w (L.v 5)) (1 / P.pf (L.v 5)) :=
    (L.gap I hHQ 5 hn5).2.1 (by norm_num)
  unfold GapFor at g5
  obtain ⟨-, -, -, g56⟩ := g5
  rw [hH 5 (by norm_num) (by norm_num)] at g56
  have hw4 : P.w (L.v 4) = P.h (L.v 4) - P.h (L.v 1) := by
    unfold FP.w FP.T FP.h
    rw [hS.TL_below hk]
    simp only [Finset.sup_singleton]
    exact P.Ex_sub _ _
  have hwg4 := P.w_ge m4
  have hG6 : L.H 6 < 6784/1000 := by
    rcases Nat.lt_or_ge 5 P.S.card with h6 | h6
    · have h11 := hS.h11 6 (by norm_num) (by omega)
      have := (abs_lt.1 h11).2
      linarith
    · have hn : P.S.card = 5 := by omega
      have htop := L.H_top
      rw [hn] at htop
      norm_num at htop
      rw [htop]
      norm_num
  exact s4b_final (P.pf (L.v 2)) (P.r12 L) (P.pf (L.v 4)) (P.pf (L.v 5)) (L.H 6) ht0 ht1 ht2
    hr1 hr2 ha0 hb0 h20 h22
    (fun h6 => by have := g56 h6; linarith)
    (fun h6 => by have := g56 h6; linarith) hG6

end FP

end OneThird
