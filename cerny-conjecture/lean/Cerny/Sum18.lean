import Cerny.Tau
import Cerny.FirstHalf

/-!
# Section 6: the uniform step bound and the summation
-/

open Filter Topology Finset

namespace Cerny

universe u

section Finite

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

lemma integral_gc_mono {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, gc c x ≤ ∫ x in (0 : ℝ)..b, gc c x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (gc_intervalIntegrable c 0 a)
    (gc_intervalIntegrable c a b)]
  have : 0 ≤ ∫ x in (0 : ℝ)..a, gc c x :=
    intervalIntegral.integral_nonneg ha (fun x _ => gc_nonneg hc0 hc1)
  linarith

/-- The summation of the step bounds over r ∈ [a, n-1). -/
theorem sum_steps (hsync : Synchronizing δ) [Nonempty Q] {c ε ε0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hε : 0 ≤ ε) (hε0 : 0 ≤ ε0) {a : ℕ} (ha : a ≤ Fintype.card Q - 1) (hn : 2 ≤ Fintype.card Q)
    (hstep : ∀ r : ℕ, a ≤ r → r + 2 ≤ Fintype.card Q →
      ε0 * Fintype.card Q ≤ ((Fintype.card Q - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤
        (gc c (((Fintype.card Q - r : ℕ) : ℝ) / Fintype.card Q) + ε) *
          (Fintype.card Q : ℝ) ^ 2) :
    (∑ r ∈ Ico a (Fintype.card Q - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) ≤
      (Fintype.card Q : ℝ) ^ 3 *
          (∫ x in (0 : ℝ)..(((Fintype.card Q - a : ℕ) : ℝ) / Fintype.card Q), gc c x) +
        ε * (Fintype.card Q : ℝ) ^ 3 + (ε0 * Fintype.card Q + 1) * (Fintype.card Q : ℝ) ^ 2 / 2 := by
  classical
  set n := Fintype.card Q with hndef
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set I := Ico a (n - 1) with hI
  let g : ℕ → ℝ := fun r => gc c (((n - r : ℕ) : ℝ) / n)
  let bad : Finset ℕ := I.filter (fun r => ((n - r : ℕ) : ℝ) < ε0 * n)
  -- pointwise bound
  have hpt : ∀ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤
      (g r + ε) * (n : ℝ) ^ 2 + (if r ∈ bad then (n : ℝ) ^ 2 / 2 else 0) := by
    intro r hr
    rw [hI, mem_Ico] at hr
    have hg0 : 0 ≤ g r := gc_nonneg hc0 hc1
    by_cases hb : r ∈ bad
    · rw [if_pos hb]
      have h1 := delta_le_choose (δ := δ) hsync (show r + 1 ≤ n - 1 by omega)
      have h1R : 2 * ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have : ((2 * (lam δ (r + 1) - lam δ r) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n by omega),
          Nat.cast_one] at this
        exact this
      have : 0 ≤ (g r + ε) * (n : ℝ) ^ 2 := by positivity
      have e : (n : ℝ) * ((n : ℝ) - 1) = (n : ℝ) ^ 2 - n := by ring
      linarith
    · rw [if_neg hb]
      have : ε0 * n ≤ ((n - r : ℕ) : ℝ) := by
        by_contra h
        push Not at h
        exact hb (mem_filter.2 ⟨mem_Ico.2 hr, h⟩)
      have := hstep r hr.1 (by omega) this
      linarith
  have hsum1 := sum_le_sum hpt
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, sum_const] at hsum1
  -- the bad terms
  have hbad : (bad.card : ℝ) ≤ ε0 * n + 1 := by
    have hsub : bad.card ≤ (range ⌈ε0 * n⌉₊).card := by
      apply card_le_card_of_injOn (fun r => n - r)
      · intro r hr
        simp only [bad, coe_filter, Set.mem_setOf_eq] at hr
        simp only [coe_range, Set.mem_Iio]
        have := hr.2
        have h2 : ((n - r : ℕ) : ℝ) < ⌈ε0 * n⌉₊ := lt_of_lt_of_le this (Nat.le_ceil _)
        exact_mod_cast h2
      · intro r hr r' hr' h
        simp only [bad, coe_filter, Set.mem_setOf_eq, hI, mem_Ico] at hr hr'
        simp only at h
        omega
    rw [card_range] at hsub
    have : (bad.card : ℝ) ≤ ⌈ε0 * n⌉₊ := by exact_mod_cast hsub
    have h2 : (⌈ε0 * n⌉₊ : ℝ) < ε0 * n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hbadsum : ∑ r ∈ I, (if r ∈ bad then (n : ℝ) ^ 2 / 2 else 0) = bad.card * ((n : ℝ) ^ 2 / 2) := by
    rw [← sum_filter]
    have : I.filter (fun r => r ∈ bad) = bad := by
      ext r; simp only [mem_filter, bad]; tauto
    rw [this, sum_const, nsmul_eq_mul]
  -- the g terms as a Riemann sum
  have hreidx : ∑ r ∈ I, g r = ∑ k ∈ Ioc 1 (n - a), gc c ((k : ℝ) / n) := by
    apply sum_nbij' (fun r => n - r) (fun k => n - k)
    · intro r hr; rw [hI, mem_Ico] at hr; rw [mem_Ioc]; omega
    · intro k hk; rw [mem_Ioc] at hk; rw [hI, mem_Ico]; omega
    · intro r hr; rw [hI, mem_Ico] at hr; omega
    · intro k hk; rw [mem_Ioc] at hk; omega
    · intro r _; rfl
  have hrie := sum_gc_le hc0 hc1 n 1 (n - a) (by omega) (by omega)
  have hmono := integral_gc_mono hc0 hc1 (a := ((1 : ℕ) : ℝ) / n) (b := (((n - a : ℕ) : ℕ) : ℝ) / n)
    (by positivity) (by
      apply div_le_div_of_nonneg_right _ hnpos.le
      exact_mod_cast (show 1 ≤ n - a by omega))
  have hG : ∑ r ∈ I, g r ≤ n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by
    rw [hreidx]
    calc _ ≤ _ := hrie
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hnpos.le
  have hIcard : (I.card : ℝ) ≤ n := by
    rw [hI, Nat.card_Ico]
    exact_mod_cast (show n - 1 - a ≤ n by omega)
  rw [hbadsum] at hsum1
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have k1 : (∑ r ∈ I, g r) * (n : ℝ) ^ 2 ≤
      (n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hG hn2
  rw [nsmul_eq_mul] at hsum1
  have k2 : (I.card : ℝ) * ε * (n : ℝ) ^ 2 ≤ n * ε * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hIcard (by positivity : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2)
    linarith only [this]
  have k3 : (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (ε0 * n + 1) * (n : ℝ) ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hbad (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2)
    linarith only [this]
  have e1 : (∑ x ∈ I, g x + (I.card : ℝ) * ε) * (n : ℝ) ^ 2 =
      (∑ x ∈ I, g x) * (n : ℝ) ^ 2 + (I.card : ℝ) * ε * (n : ℝ) ^ 2 := by ring
  have e2 : (n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x) * (n : ℝ) ^ 2 =
      (n : ℝ) ^ 3 * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by ring
  have e3 : (n : ℝ) * ε * (n : ℝ) ^ 2 = ε * (n : ℝ) ^ 3 := by ring
  have k1' : (∑ x ∈ I, g x) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 3 * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by rw [← e2]; exact k1
  have k2' : (I.card : ℝ) * ε * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 3 := by rw [← e3]; exact k2
  have hfinal : (∑ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) ≤
      (n : ℝ) ^ 3 * (∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x) + ε * (n : ℝ) ^ 3 +
        (ε0 * n + 1) * (n : ℝ) ^ 2 / 2 := calc (∑ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ))
      ≤ (∑ x ∈ I, g x + (I.card : ℝ) * ε) * (n : ℝ) ^ 2 + (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) := hsum1
    _ = (∑ x ∈ I, g x) * (n : ℝ) ^ 2 + (I.card : ℝ) * ε * (n : ℝ) ^ 2 +
          (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) := by rw [e1]
    _ ≤ _ := add_le_add (add_le_add k1' k2') k3
  exact hfinal

/-- The summation with a nonnegative penalty on the good steps. -/
theorem sum_steps_pen (hsync : Synchronizing δ) [Nonempty Q] {c ε ε0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hε : 0 ≤ ε) (hε0 : 0 ≤ ε0) {a : ℕ} (ha : a ≤ Fintype.card Q - 1) (hn : 2 ≤ Fintype.card Q)
    (pen : ℕ → ℝ) (hpen0 : ∀ r, 0 ≤ pen r)
    (hpenbad : ∀ r, ((Fintype.card Q - r : ℕ) : ℝ) < ε0 * Fintype.card Q → pen r = 0)
    (hstep : ∀ r : ℕ, a ≤ r → r + 2 ≤ Fintype.card Q →
      ε0 * Fintype.card Q ≤ ((Fintype.card Q - r : ℕ) : ℝ) →
      ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) + pen r ≤
        (gc c (((Fintype.card Q - r : ℕ) : ℝ) / Fintype.card Q) + ε) *
          (Fintype.card Q : ℝ) ^ 2) :
    (∑ r ∈ Ico a (Fintype.card Q - 1), ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) +
      ∑ r ∈ Ico a (Fintype.card Q - 1), pen r ≤
      (Fintype.card Q : ℝ) ^ 3 *
          (∫ x in (0 : ℝ)..(((Fintype.card Q - a : ℕ) : ℝ) / Fintype.card Q), gc c x) +
        ε * (Fintype.card Q : ℝ) ^ 3 + (ε0 * Fintype.card Q + 1) * (Fintype.card Q : ℝ) ^ 2 / 2 := by
  classical
  set n := Fintype.card Q with hndef
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set I := Ico a (n - 1) with hI
  let g : ℕ → ℝ := fun r => gc c (((n - r : ℕ) : ℝ) / n)
  let bad : Finset ℕ := I.filter (fun r => ((n - r : ℕ) : ℝ) < ε0 * n)
  -- pointwise bound
  have hpt : ∀ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) + pen r ≤
      (g r + ε) * (n : ℝ) ^ 2 + (if r ∈ bad then (n : ℝ) ^ 2 / 2 else 0) := by
    intro r hr
    rw [hI, mem_Ico] at hr
    have hg0 : 0 ≤ g r := gc_nonneg hc0 hc1
    by_cases hb : r ∈ bad
    · rw [if_pos hb]
      have h1 := delta_le_choose (δ := δ) hsync (show r + 1 ≤ n - 1 by omega)
      have h1R : 2 * ((lam δ (r + 1) - lam δ r : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have : ((2 * (lam δ (r + 1) - lam δ r) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n by omega),
          Nat.cast_one] at this
        exact this
      have : 0 ≤ (g r + ε) * (n : ℝ) ^ 2 := by positivity
      have e : (n : ℝ) * ((n : ℝ) - 1) = (n : ℝ) ^ 2 - n := by ring
      have hp : pen r = 0 := hpenbad r (mem_filter.1 hb).2
      rw [hp]
      linarith
    · rw [if_neg hb]
      have : ε0 * n ≤ ((n - r : ℕ) : ℝ) := by
        by_contra h
        push Not at h
        exact hb (mem_filter.2 ⟨mem_Ico.2 hr, h⟩)
      have := hstep r hr.1 (by omega) this
      linarith
  have hsum1 := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_add_distrib, sum_const] at hsum1
  -- the bad terms
  have hbad : (bad.card : ℝ) ≤ ε0 * n + 1 := by
    have hsub : bad.card ≤ (range ⌈ε0 * n⌉₊).card := by
      apply card_le_card_of_injOn (fun r => n - r)
      · intro r hr
        simp only [bad, coe_filter, Set.mem_setOf_eq] at hr
        simp only [coe_range, Set.mem_Iio]
        have := hr.2
        have h2 : ((n - r : ℕ) : ℝ) < ⌈ε0 * n⌉₊ := lt_of_lt_of_le this (Nat.le_ceil _)
        exact_mod_cast h2
      · intro r hr r' hr' h
        simp only [bad, coe_filter, Set.mem_setOf_eq, hI, mem_Ico] at hr hr'
        simp only at h
        omega
    rw [card_range] at hsub
    have : (bad.card : ℝ) ≤ ⌈ε0 * n⌉₊ := by exact_mod_cast hsub
    have h2 : (⌈ε0 * n⌉₊ : ℝ) < ε0 * n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hbadsum : ∑ r ∈ I, (if r ∈ bad then (n : ℝ) ^ 2 / 2 else 0) = bad.card * ((n : ℝ) ^ 2 / 2) := by
    rw [← sum_filter]
    have : I.filter (fun r => r ∈ bad) = bad := by
      ext r; simp only [mem_filter, bad]; tauto
    rw [this, sum_const, nsmul_eq_mul]
  -- the g terms as a Riemann sum
  have hreidx : ∑ r ∈ I, g r = ∑ k ∈ Ioc 1 (n - a), gc c ((k : ℝ) / n) := by
    apply sum_nbij' (fun r => n - r) (fun k => n - k)
    · intro r hr; rw [hI, mem_Ico] at hr; rw [mem_Ioc]; omega
    · intro k hk; rw [mem_Ioc] at hk; rw [hI, mem_Ico]; omega
    · intro r hr; rw [hI, mem_Ico] at hr; omega
    · intro k hk; rw [mem_Ioc] at hk; omega
    · intro r _; rfl
  have hrie := sum_gc_le hc0 hc1 n 1 (n - a) (by omega) (by omega)
  have hmono := integral_gc_mono hc0 hc1 (a := ((1 : ℕ) : ℝ) / n) (b := (((n - a : ℕ) : ℕ) : ℝ) / n)
    (by positivity) (by
      apply div_le_div_of_nonneg_right _ hnpos.le
      exact_mod_cast (show 1 ≤ n - a by omega))
  have hG : ∑ r ∈ I, g r ≤ n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by
    rw [hreidx]
    calc _ ≤ _ := hrie
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hnpos.le
  have hIcard : (I.card : ℝ) ≤ n := by
    rw [hI, Nat.card_Ico]
    exact_mod_cast (show n - 1 - a ≤ n by omega)
  rw [hbadsum] at hsum1
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have k1 : (∑ r ∈ I, g r) * (n : ℝ) ^ 2 ≤
      (n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hG hn2
  rw [nsmul_eq_mul] at hsum1
  have k2 : (I.card : ℝ) * ε * (n : ℝ) ^ 2 ≤ n * ε * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hIcard (by positivity : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2)
    linarith only [this]
  have k3 : (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (ε0 * n + 1) * (n : ℝ) ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hbad (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2)
    linarith only [this]
  have e1 : (∑ x ∈ I, g x + (I.card : ℝ) * ε) * (n : ℝ) ^ 2 =
      (∑ x ∈ I, g x) * (n : ℝ) ^ 2 + (I.card : ℝ) * ε * (n : ℝ) ^ 2 := by ring
  have e2 : (n * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x) * (n : ℝ) ^ 2 =
      (n : ℝ) ^ 3 * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by ring
  have e3 : (n : ℝ) * ε * (n : ℝ) ^ 2 = ε * (n : ℝ) ^ 3 := by ring
  have k1' : (∑ x ∈ I, g x) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 3 * ∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x := by rw [← e2]; exact k1
  have k2' : (I.card : ℝ) * ε * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 3 := by rw [← e3]; exact k2
  have hfinal : (∑ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) + ∑ r ∈ I, pen r ≤
      (n : ℝ) ^ 3 * (∫ x in (0 : ℝ)..(((n - a : ℕ) : ℝ) / n), gc c x) + ε * (n : ℝ) ^ 3 +
        (ε0 * n + 1) * (n : ℝ) ^ 2 / 2 := calc (∑ r ∈ I, ((lam δ (r + 1) - lam δ r : ℕ) : ℝ)) + ∑ r ∈ I, pen r
      ≤ (∑ x ∈ I, g x + (I.card : ℝ) * ε) * (n : ℝ) ^ 2 + (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) := hsum1
    _ = (∑ x ∈ I, g x) * (n : ℝ) ^ 2 + (I.card : ℝ) * ε * (n : ℝ) ^ 2 +
          (bad.card : ℝ) * ((n : ℝ) ^ 2 / 2) := by rw [e1]
    _ ≤ _ := add_le_add (add_le_add k1' k2') k3
  exact hfinal


lemma integral_gc_close {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..a, gc c x ≤ (∫ x in (0 : ℝ)..b, gc c x) + |a - b| / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b) (gc_intervalIntegrable c 0 b)
    (gc_intervalIntegrable c b a)]
  have h : ‖∫ x in b..a, gc c x‖ ≤ 1 / 2 * |a - b| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx0 : 0 ≤ x := by
      rcases le_total b a with h | h
      · rw [Set.uIoc_of_le h] at hx; linarith [hx.1]
      · rw [Set.uIoc_of_ge h] at hx; linarith [hx.1]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [gc_nonneg (s := x) hc0 hc1], gc_le_half hc0 hc1 hx0⟩
  rw [Real.norm_eq_abs] at h
  have := le_abs_self (∫ x in b..a, gc c x)
  linarith

end Finite

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

/-- Uniform step bound: Δ_r ≤ (g_c((n-r)/n) + ε) n² for all r ≥ C with (n - r)/n ≥ ε0. -/
theorem step_unif (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ε ε0 : ℝ) (hε : 0 < ε) (hε0 : 0 < ε0) :
    ∀ᶠ k in (𝓕 : Filter ℕ), ∀ r : ℕ, D.Cdef k ≤ r → r + 2 ≤ A.n k →
      ε0 * A.n k ≤ ((A.n k - r : ℕ) : ℝ) →
      ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ) ≤
        (gc c (((A.n k - r : ℕ) : ℝ) / A.n k) + ε) * (A.n k : ℝ) ^ 2 := by
  classical
  by_contra hcon
  have hneg := Ultrafilter.eventually_not.2 hcon
  let P : ℕ → ℕ → Prop := fun k r => D.Cdef k ≤ r ∧ r + 2 ≤ A.n k ∧
      ε0 * A.n k ≤ ((A.n k - r : ℕ) : ℝ) ∧
      (gc c (((A.n k - r : ℕ) : ℝ) / A.n k) + ε) * (A.n k : ℝ) ^ 2 <
        ((lam (A.δ k) (r + 1) - lam (A.δ k) r : ℕ) : ℝ)
  have hex : ∀ᶠ k in (𝓕 : Filter ℕ), ∃ r, P k r := by
    filter_upwards [hneg] with k hk
    push Not at hk
    obtain ⟨r, h1, h2, h3, h4⟩ := hk
    exact ⟨r, h1, h2, h3, h4⟩
  let rr : ℕ → ℕ := fun k => if h : ∃ r, P k r then Classical.choose h else 0
  have hrr : ∀ᶠ k in (𝓕 : Filter ℕ), P k (rr k) := by
    filter_upwards [hex] with k hk
    simp only [rr, dif_pos hk]
    exact Classical.choose_spec hk
  have hw : ∀ k, ∃ w : List (A.α k), P k (rr k) →
      (w.length = lam (A.δ k) (rr k) ∧ rr k ≤ defi (A.δ k) w) := by
    intro k
    by_cases h : P k (rr k)
    · have hn : 0 < Fintype.card (A.Q k) := by
        have := h.2.1; simp only [AutSeq.n_def] at this; omega
      haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 hn
      obtain ⟨w, h1, h2⟩ := lam_spec (A.sync k) (show rr k ≤ Fintype.card (A.Q k) - 1 by
        have := h.2.1; simp only [AutSeq.n_def] at this; omega)
      exact ⟨w, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose w hwspec using hw
  let S : ∀ k, Finset (A.Q k) := fun k => img (A.δ k) univ (w k)
  -- the size of S k
  have hScard : ∀ᶠ k in (𝓕 : Filter ℕ), (S k).card = A.n k - rr k := by
    filter_upwards [hrr] with k hk
    obtain ⟨h1, h2⟩ := hwspec k hk
    have hpos : lam (A.δ k) (rr k) < lam (A.δ k) (rr k + 1) := by
      have h4 := hk.2.2.2
      have hg : 0 ≤ (gc c (((A.n k - rr k : ℕ) : ℝ) / A.n k) + ε) * (A.n k : ℝ) ^ 2 := by
        have := gc_nonneg (s := (((A.n k - rr k : ℕ) : ℝ) / A.n k)) hc0 hc1
        positivity
      have : (0 : ℝ) < ((lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) : ℕ) : ℝ) := by linarith
      have : 0 < lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) := by exact_mod_cast this
      omega
    have hn : 0 < Fintype.card (A.Q k) := by
      have := hk.2.1; simp only [AutSeq.n_def] at this; omega
    haveI : Nonempty (A.Q k) := Fintype.card_pos_iff.1 hn
    have hd := defi_eq_of_lt (A.sync k) (by have := hk.2.1; simp only [AutSeq.n_def] at this; omega)
      hpos h1 h2
    have := card_img_add_defi (δ := A.δ k) (w k)
    simp only [S, AutSeq.n_def]
    omega
  -- the limit s
  obtain ⟨s, hsI, hslim⟩ := exists_ulim (𝓕 := 𝓕) (fun k => ((S k).card : ℝ) / A.n k) ε0 1 (by
    filter_upwards [hrr, hScard] with k hk hS
    have hnpos : (0 : ℝ) < A.n k := by
      have := hk.2.1; exact_mod_cast (show 0 < A.n k by omega)
    rw [hS]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hnpos]; exact hk.2.2.1
    · rw [div_le_one hnpos]; exact_mod_cast Nat.sub_le _ _)
  have hs0 : 0 < s := lt_of_lt_of_le hε0 hsI.1
  have htau := D.tau_bound c hclim hc0 hc1 S s hs0 hslim (ε / 2) (by positivity)
  obtain ⟨η, hη, hηs⟩ := gc_lsc hc0 hc1 s (ε / 2) (by positivity)
  have hnear := hslim.eventually (Ioo_mem_nhds (show s - η < s by linarith) (show s < s + η by linarith))
  have hev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [hrr, hScard, htau, hnear] with k hk hS ht hnr
    obtain ⟨w', hw'l, hw'⟩ := ht
    obtain ⟨h1, h2⟩ := hwspec k hk
    have hle := lam_succ_le (δ := A.δ k) h2 hw'
    have hΔ : ((lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) : ℕ) : ℝ) ≤ (w'.length : ℝ) := by
      have : lam (A.δ k) (rr k + 1) - lam (A.δ k) (rr k) ≤ w'.length := by omega
      exact_mod_cast this
    have hsk : (((A.n k - rr k : ℕ) : ℝ) / A.n k) = ((S k).card : ℝ) / A.n k := by rw [hS]
    have hg : gc c s - ε / 2 < gc c (((A.n k - rr k : ℕ) : ℝ) / A.n k) := by
      rw [hsk]
      apply hηs
      rw [abs_lt]; constructor <;> linarith [hnr.1, hnr.2]
    have hn2 : (0 : ℝ) < (A.n k : ℝ) ^ 2 := by
      have := hk.2.1
      have : (0 : ℝ) < A.n k := by exact_mod_cast (show 0 < A.n k by omega)
      positivity
    have h4 := hk.2.2.2
    have : (gc c s + ε / 2) * (A.n k : ℝ) ^ 2 <
        (gc c (((A.n k - rr k : ℕ) : ℝ) / A.n k) + ε) * (A.n k : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hn2
    linarith
  obtain ⟨k, hk⟩ := hev.exists
  exact hk

end SeqData

end Cerny
