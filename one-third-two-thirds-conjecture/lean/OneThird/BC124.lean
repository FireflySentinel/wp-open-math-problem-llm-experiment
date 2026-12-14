import OneThird.Labels
import OneThird.Prefix

/-!
# Bai–Chan Lemma 12.4 with `t = q = 6141/20000` (display (12))

Proved from Bai–Chan Lemmas 12.2, 12.3 and the Kahn–Saks inequality (in `Inputs`).
-/

open Finset

namespace OneThird

open scoped Classical

namespace BC124Aux

theorem ratio_mono (c : ℕ → ℝ) (hnn : ∀ i, 0 ≤ c i)
    (hlc : ∀ i, c i * c (i + 2) ≤ c (i + 1) ^ 2)
    (hnz : ∀ i, 0 < c (i + 1) → 0 < c i) (u d : ℕ) :
    c (u + d + 1) * c u ≤ c (u + 1) * c (u + d) := by
  induction d with
  | zero => simp [mul_comm]
  | succ d ih =>
    have e1 : u + (d + 1) + 1 = (u + d) + 2 := by omega
    have e2 : u + (d + 1) = (u + d) + 1 := by omega
    rw [e1, e2]
    rcases (hnn ((u + d) + 2)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact mul_nonneg (hnn _) (hnn _)
    · have h1 : 0 < c (u + d + 1) := hnz _ hpos
      have h2 : 0 < c (u + d) := hnz _ h1
      have hl := hlc (u + d)
      have hA := hnn (u + d + 1)
      have hB := hnn u
      have hC := hnn (u + 1)
      have key : (c (u + d + 2) * c u) * (c (u + d) * c (u + d + 1)) ≤
          (c (u + 1) * c (u + d + 1)) * (c (u + d) * c (u + d + 1)) := by
        calc (c (u + d + 2) * c u) * (c (u + d) * c (u + d + 1))
            = (c (u + d) * c (u + d + 2)) * (c (u + d + 1) * c u) := by ring
          _ ≤ c (u + d + 1) ^ 2 * (c (u + d + 1) * c u) :=
            mul_le_mul_of_nonneg_right hl (mul_nonneg hA hB)
          _ = c (u + d + 1) ^ 2 * (c (u + d + 1) * c u) := rfl
          _ ≤ c (u + d + 1) ^ 2 * (c (u + 1) * c (u + d)) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = (c (u + 1) * c (u + d + 1)) * (c (u + d) * c (u + d + 1)) := by ring
      exact le_of_mul_le_mul_right key (mul_pos h2 h1)

theorem conv_le_aux (c : ℕ → ℝ) (hnn : ∀ i, 0 ≤ c i)
    (hlc : ∀ i, c i * c (i + 2) ≤ c (i + 1) ^ 2)
    (hnz : ∀ i, 0 < c (i + 1) → 0 < c i) (a : ℕ) :
    ∀ b, a ≤ b → c 0 * c (a + b) ≤ c a * c b := by
  induction a with
  | zero => intro b _; simp
  | succ a ih =>
    intro b hab
    have h1 := ih (b + 1) (by omega)
    have h2 := ratio_mono c hnn hlc hnz a (b - a)
    have e1 : a + (b - a) + 1 = b + 1 := by omega
    have e2 : a + (b - a) = b := by omega
    rw [e1, e2] at h2
    have e3 : a + 1 + b = a + (b + 1) := by omega
    rw [e3]
    calc c 0 * c (a + (b + 1)) ≤ c a * c (b + 1) := h1
      _ = c (b + 1) * c a := by ring
      _ ≤ c (a + 1) * c b := h2

theorem conv_le (c : ℕ → ℝ) (hnn : ∀ i, 0 ≤ c i)
    (hlc : ∀ i, c i * c (i + 2) ≤ c (i + 1) ^ 2)
    (hnz : ∀ i, 0 < c (i + 1) → 0 < c i) (a b : ℕ) :
    c 0 * c (a + b) ≤ c a * c b := by
  rcases le_total a b with h | h
  · exact conv_le_aux c hnn hlc hnz a b h
  · rw [add_comm, mul_comm (c a)]
    exact conv_le_aux c hnn hlc hnz b a h

/-- For a nonnegative log-concave sequence without internal zeros,
`c₀ ∑ (i+1) cᵢ ≤ (∑ cᵢ)²`. -/
theorem lc_moment (c : ℕ → ℝ) (hnn : ∀ i, 0 ≤ c i)
    (hlc : ∀ i, c i * c (i + 2) ≤ c (i + 1) ^ 2)
    (hnz : ∀ i, 0 < c (i + 1) → 0 < c i) (N : ℕ) :
    c 0 * ∑ i ∈ range N, ((i : ℝ) + 1) * c i ≤ (∑ i ∈ range N, c i) ^ 2 := by
  have step1 : c 0 * ∑ i ∈ range N, ((i : ℝ) + 1) * c i =
      ∑ i ∈ range N, ∑ a ∈ range (i + 1), c 0 * c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have step2 : ∑ i ∈ range N, ∑ a ∈ range (i + 1), c 0 * c i ≤
      ∑ i ∈ range N, ∑ a ∈ range (i + 1), c a * c (i - a) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.mem_range] at ha
    have := conv_le c hnn hlc hnz a (i - a)
    rwa [show a + (i - a) = i by omega] at this
  have step3 : ∑ i ∈ range N, ∑ a ∈ range (i + 1), c a * c (i - a) =
      ∑ a ∈ range N, ∑ i ∈ Ico a N, c a * c (i - a) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.range_eq_Ico]
  have step4 : ∑ a ∈ range N, ∑ i ∈ Ico a N, c a * c (i - a) ≤
      ∑ a ∈ range N, c a * ∑ i ∈ range N, c i := by
    apply Finset.sum_le_sum
    intro a _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hnn a)
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le N a)) (fun i _ _ => hnn i)
  rw [step1, sq, Finset.sum_mul]
  exact le_trans step2 (step3 ▸ step4)

theorem sum_sub_id (m : ℕ) : ∑ j ∈ range m, ((m : ℝ) - (j + 1)) = (m : ℝ) * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have : ∑ j ∈ range m, (((m + 1 : ℕ) : ℝ) - (j + 1)) =
        ∑ j ∈ range m, (((m : ℝ) - (j + 1)) + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [this, Finset.sum_add_distrib, ih]
    simp
    ring

/-- The negative part bound from the proof of Bai–Chan Lemma 12.4. -/
theorem neg_bound (a : ℕ → ℝ) (b p : ℝ) (m n : ℕ) (hb : 0 < b)
    (hnn : ∀ j, 0 ≤ a j) (hbj : ∀ j, 1 ≤ j → j ≤ m + 1 → b ≤ a j)
    (hlc : ∀ j, 1 ≤ j → a j * a (j + 2) ≤ a (j + 1) ^ 2)
    (hnz : ∀ j, 1 ≤ j → 0 < a (j + 1) → 0 < a j)
    (hsum : ∑ j ∈ range (m + 1 + n), a j ≤ p) :
    ∑ j ∈ range (m + 1 + n), (j : ℝ) * a j ≤ p ^ 2 / b - p * m + m * (m + 1) * b / 2 := by
  set c : ℕ → ℝ := fun i => a (m + 1 + i) with hc
  have hcnn : ∀ i, 0 ≤ c i := fun i => hnn _
  have hclc : ∀ i, c i * c (i + 2) ≤ c (i + 1) ^ 2 := by
    intro i
    have := hlc (m + 1 + i) (by omega)
    simp only [hc]
    rw [show m + 1 + (i + 2) = m + 1 + i + 2 by omega, show m + 1 + (i + 1) = m + 1 + i + 1 by omega]
    exact this
  have hcnz : ∀ i, 0 < c (i + 1) → 0 < c i := by
    intro i h
    simp only [hc] at h ⊢
    rw [show m + 1 + (i + 1) = m + 1 + i + 1 by omega] at h
    exact hnz _ (by omega) h
  have hmom := lc_moment c hcnn hclc hcnz n
  have hc0 : b ≤ c 0 := hbj (m + 1) (by omega) le_rfl
  set C := ∑ i ∈ range n, c i with hCdef
  set T := ∑ i ∈ range n, ((i : ℝ) + 1) * c i with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hcnn i))
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => hcnn i)
  have hbT : b * T ≤ C ^ 2 := le_trans (mul_le_mul_of_nonneg_right hc0 hT0) hmom
  set X := ∑ j ∈ range (m + 1), a j with hXdef
  set S1 := ∑ j ∈ range (m + 1), (j : ℝ) * a j with hS1def
  have hsplit1 : ∑ j ∈ range (m + 1 + n), a j = X + C := by
    rw [Finset.sum_range_add]
  have hsplit2 : ∑ j ∈ range (m + 1 + n), (j : ℝ) * a j = S1 + (m * C + T) := by
    rw [Finset.sum_range_add]
    congr 1
    rw [hCdef, hTdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hc]
    push_cast
    ring
  -- X ≥ m b and S1 ≤ m X - b m (m-1)/2
  have hX : X = a 0 + ∑ j ∈ range m, a (j + 1) := by
    rw [hXdef, Finset.sum_range_succ', add_comm]
  have hXm : (m : ℝ) * b ≤ ∑ j ∈ range m, a (j + 1) := by
    have : ∑ j ∈ range m, b ≤ ∑ j ∈ range m, a (j + 1) :=
      Finset.sum_le_sum (fun j hj => hbj (j + 1) (by omega) (by
        rw [Finset.mem_range] at hj; omega))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  have hS1 : (m : ℝ) * X - S1 = m * a 0 + ∑ j ∈ range m, ((m : ℝ) - (j + 1)) * a (j + 1) := by
    have hdist : ∑ j ∈ range m, ((m : ℝ) - (j + 1)) * a (j + 1) =
        (m : ℝ) * ∑ j ∈ range m, a (j + 1) - ∑ j ∈ range m, ((j : ℝ) + 1) * a (j + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hdist, hX, hS1def, Finset.sum_range_succ']
    push_cast
    ring
  have hS1b : b * ((m : ℝ) * (m - 1) / 2) ≤ ∑ j ∈ range m, ((m : ℝ) - (j + 1)) * a (j + 1) := by
    rw [← sum_sub_id, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : (0 : ℝ) ≤ (m : ℝ) - (j + 1) := by
      have : ((j : ℝ) + 1) ≤ m := by exact_mod_cast hj
      linarith
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hbj (j + 1) (by omega) (by omega)) h1
  have ha0 := hnn 0
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hXC : X + C ≤ p := hsplit1 ▸ hsum
  have hCle : C ≤ p - m * b := by rw [hX] at hXC; nlinarith
  have hCsq : C ^ 2 ≤ (p - m * b) ^ 2 := by
    apply pow_le_pow_left₀ hC0 hCle
  have hS1' : S1 ≤ m * X - b * (m * (m - 1) / 2) := by nlinarith [mul_nonneg hmr ha0]
  have key : b * (S1 + (m * C + T)) ≤ p ^ 2 - p * m * b + m * (m + 1) * b ^ 2 / 2 := by
    have h1 : b * S1 ≤ b * (m * X - b * (m * (m - 1) / 2)) :=
      mul_le_mul_of_nonneg_left hS1' hb.le
    have h2 : b * m * (X + C) ≤ b * m * p := mul_le_mul_of_nonneg_left hXC (by positivity)
    nlinarith [h1, h2, hbT, hCsq]
  have hrw : p ^ 2 / b - p * m + m * (m + 1) * b / 2 =
      (p ^ 2 - p * m * b + m * (m + 1) * b ^ 2 / 2) / b := by
    rw [eq_div_iff (ne_of_gt hb)]
    field_simp
  rw [hsplit2, hrw, le_div_iff₀ hb]
  linarith [key]

/-- The positive part bound: atoms at most `b` on the positive integers. -/
theorem pos_bound (a : ℕ → ℝ) (b : ℝ) (hnn : ∀ j, 0 ≤ a j) (ha0 : a 0 = 0)
    (hle : ∀ j, 1 ≤ j → a j ≤ b) (K : ℕ) :
    (∑ j ∈ range K, a j) ^ 2 + b * ∑ j ∈ range K, a j ≤
      2 * b * ∑ j ∈ range K, (j : ℝ) * a j := by
  have hM : ∀ K, ∑ j ∈ range (K + 1), a j ≤ K * b := by
    intro K
    induction K with
    | zero => simp [ha0]
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have := hle (K + 1) (by omega)
      push_cast
      linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      simp [ha0]
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      have h1 := hM K'
      have h2 := hle (K' + 1) (by omega)
      have h3 := hnn (K' + 1)
      set M := ∑ j ∈ range (K' + 1), a j
      have h4 : 2 * M * a (K' + 1) ≤ 2 * (K' * b) * a (K' + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) h3
      have h5 : a (K' + 1) * a (K' + 1) ≤ b * a (K' + 1) := mul_le_mul_of_nonneg_right h2 h3
      push_cast
      nlinarith [h4, h5, ih]

end BC124Aux

variable {α : Type} [DecidableEq α]

namespace BC124Aux

theorem sum_ge_of_bj (a : ℕ → ℝ) (b : ℝ) (m n : ℕ) (hn : 1 ≤ n) (hnn : ∀ j, 0 ≤ a j)
    (hbj : ∀ j, 1 ≤ j → j ≤ m + 1 → b ≤ a j) :
    ((m : ℝ) + 1) * b ≤ ∑ j ∈ range (m + 1 + n), a j := by
  have h1 : ∑ j ∈ range (m + 2), a j ≤ ∑ j ∈ range (m + 1 + n), a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hnn i)
  have h2 : ∑ j ∈ range (m + 1), b ≤ ∑ j ∈ range (m + 1), a (j + 1) :=
    Finset.sum_le_sum (fun j hj => hbj (j + 1) (by omega) (by
      rw [Finset.mem_range] at hj; omega))
  rw [Finset.sum_range_succ'] at h1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith [hnn 0]

theorem final_alg (b p pf m H Sneg Spos gap : ℝ) (hb : 0 < b)
    (hp : p ≤ 6141 / 20000) (hpf : 0 < pf) (hm : 0 ≤ m)
    (F1 : pf * (H - Sneg) ≤ p) (F2 : Sneg ≤ p ^ 2 / b - p * m + m * (m + 1) * b / 2)
    (F3 : (1 - p) ^ 2 + b * (1 - p) ≤ 2 * b * Spos) (F4 : (1 + m) * b ≤ p)
    (F5 : pf * (1 - p) ≤ b) (F6 : gap = Spos - Sneg) :
    H + 153 / 1000 * m ≤ 6141 / 20000 * (1 / pf) + (6141 / 20000) ^ 2 / b ∧
    6141 / 20000 * (1 / pf) + (6141 / 20000) ^ 2 / b ≤ 6141 / 20000 * (1 / pf) / (13859 / 20000) ∧
    14581 / 100000 / b + 346475 / 1000000 + 153 / 1000 * m ≤ gap := by
  have hmb : 0 ≤ m * b := mul_nonneg hm hb.le
  have hmbp : m * b ≤ p := by nlinarith
  have hq : 0 ≤ 6141 / 20000 - p := by linarith
  have hbSneg : b * Sneg ≤ p ^ 2 - p * m * b + m * (m + 1) * b ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left F2 hb.le
    have e : b * (p ^ 2 / b - p * m + m * (m + 1) * b / 2) =
        p ^ 2 - p * m * b + m * (m + 1) * b ^ 2 / 2 := by
      field_simp
    linarith
  have hk1 : m * b * ((1 + m) * b) ≤ m * b * p := mul_le_mul_of_nonneg_left F4 hmb
  refine ⟨?_, ?_, ?_⟩
  · have h1 : H - Sneg ≤ p / pf := by
      rw [le_div_iff₀ hpf]
      linarith
    have h2 : p / pf ≤ 6141 / 20000 * (1 / pf) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hp hpf.le
    have h3 : b * (Sneg + 153 / 1000 * m) ≤ b * ((6141 / 20000) ^ 2 / b) := by
      have e : b * ((6141 / 20000 : ℝ) ^ 2 / b) = (6141 / 20000) ^ 2 := by field_simp
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hmbp hq,
        mul_nonneg hq (by linarith : (0 : ℝ) ≤ 6141 / 20000 + p / 2)]
    have h4 := le_of_mul_le_mul_left h3 hb
    linarith
  · have hF5 : 13859 / 20000 * pf ≤ b := by nlinarith
    calc 6141 / 20000 * (1 / pf) + (6141 / 20000) ^ 2 / b
        ≤ 6141 / 20000 * (1 / pf) + (6141 / 20000) ^ 2 / (13859 / 20000 * pf) := by
          gcongr
      _ = 6141 / 20000 * (1 / pf) / (13859 / 20000) := by
          field_simp
          ring
  · rw [F6]
    have e : b * (14581 / 100000 / b + 346475 / 1000000 + 153 / 1000 * m) =
        14581 / 100000 + 346475 / 1000000 * b + 153 / 1000 * m * b := by
      field_simp
    have key : b * (14581 / 100000 / b + 346475 / 1000000 + 153 / 1000 * m) ≤
        b * (Spos - Sneg) := by
      rw [e]
      nlinarith [mul_nonneg hq (by nlinarith : (0 : ℝ) ≤ 46141 / 20000 + p + b - m * b)]
    exact le_of_mul_le_mul_left key hb

theorem sum_ind_le (s : Finset ℕ) (E F : ℕ → Prop)
    (huniq : ∀ k1 ∈ s, ∀ k2 ∈ s, E k1 → E k2 → k1 = k2)
    (hex : ∀ k ∈ s, E k → ∃ k' ∈ s, F k') :
    ∑ k ∈ s, (if E k then (1 : ℝ) else 0) ≤ ∑ k ∈ s, (if F k then (1 : ℝ) else 0) := by
  by_cases h : ∃ k ∈ s, E k
  · obtain ⟨k, hk, hE⟩ := h
    obtain ⟨k', hk', hF⟩ := hex k hk hE
    calc ∑ k ∈ s, (if E k then (1 : ℝ) else 0) ≤ 1 := sum_ite_le_one s E huniq
      _ = (if F k' then (1 : ℝ) else 0) := by rw [ite_eq_left hF]
      _ ≤ ∑ k ∈ s, (if F k then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun k => if F k then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) hk'
  · push Not at h
    rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (h k hk))]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

theorem idx_erase {l : List α} (hnd : l.Nodup) {u z : α} (hu : u ∈ l) (hz : z ∈ l)
    (hzu : z ≠ u) :
    l.idxOf z = if (l.erase u).idxOf z < l.idxOf u then (l.erase u).idxOf z
      else (l.erase u).idxOf z + 1 := by
  have hun : u ∉ l.erase u := fun h => ((hnd.mem_erase_iff).1 h).1 rfl
  have hz' : z ∈ l.erase u := (hnd.mem_erase_iff).2 ⟨hzu, hz⟩
  have hk : l.idxOf u ≤ (l.erase u).length := by
    rw [List.length_erase_of_mem hu]
    have := List.idxOf_lt_length_of_mem hu
    omega
  have := list_idxOf_insertIdx_of_mem hun hz' hk
  rwa [list_insertIdx_erase_idxOf hu] at this

theorem takeWhile_eq_take {l : List α} {y : α} (hy : y ∈ l) (p : α → Bool)
    (hp : ∀ a, p a = true ↔ a ≠ y) : l.takeWhile p = l.take (l.idxOf y) := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    by_cases hay : a = y
    · subst hay
      have : p a = false := by
        cases h : p a
        · rfl
        · exact absurd rfl ((hp a).1 h)
      simp [this]
    · have hpa : p a = true := (hp a).2 hay
      have hyt : y ∈ t := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd h.symm hay
        · exact h
      rw [List.takeWhile_cons_of_pos hpa, List.idxOf_cons_ne _ hay, List.take_succ_cons, ih hyt]

end BC124Aux

open BC124Aux

namespace FP

variable (P : FP α)

theorem b4_sum_Pr_shift (f g : List α → ℕ) (K : ℕ) (hK : ∀ l ∈ P.ext, f l < K) :
    ∑ j ∈ range K, P.Pr (fun l => f l = g l + j) = P.Pr (fun l => g l ≤ f l) := by
  simp only [P.Pr_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hfl := hK l hl
  rw [Finset.sum_eq_single (f l - g l)]
  · by_cases h : g l ≤ f l
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · intro j _ hj
    rw [ite_eq_right (by omega)]
  · intro hj
    exfalso
    apply hj
    rw [Finset.mem_range]
    omega

theorem b4_sum_mul_Pr_shift (f g : List α → ℕ) (K : ℕ) (hK : ∀ l ∈ P.ext, f l < K) :
    ∑ j ∈ range K, (j : ℝ) * P.Pr (fun l => f l = g l + j) =
      P.Ex (fun l => ((f l - g l : ℕ) : ℝ)) := by
  simp only [P.Pr_eq_sum, FP.Ex, mul_div_assoc']
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hfl := hK l hl
  rw [Finset.sum_eq_single (f l - g l)]
  · by_cases h : g l ≤ f l
    · rw [ite_eq_left (by omega), mul_one]
    · rw [ite_eq_right (by omega), mul_zero, Nat.sub_eq_zero_of_le (by omega)]
      simp
  · intro j _ hj
    rw [ite_eq_right (by omega), mul_zero]
  · intro hj
    exfalso
    apply hj
    rw [Finset.mem_range]
    omega

theorem b4_Pr_pos_of_mem {E : List α → Prop} {l : List α} (hl : l ∈ P.ext) (hE : E l) :
    0 < P.Pr E := by
  unfold FP.Pr FP.cnt
  apply div_pos _ P.e_pos_real
  exact_mod_cast Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨hl, hE⟩⟩

theorem b4_exists_of_Pr_pos {E : List α → Prop} (h : 0 < P.Pr E) : ∃ l ∈ P.ext, E l := by
  by_contra hne
  push Not at hne
  have h0 : P.cnt E = 0 := by
    unfold FP.cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hne
  unfold FP.Pr at h
  rw [h0] at h
  simp at h

theorem b4_Pr_le_of_fiber {a : α} (ha : a ∈ P.S) (E F : List α → Prop)
    (h : ∀ l' ∈ (P.er a).ext,
      ∑ k ∈ Icc (P.lo a l') (P.hi a l'), (if E (l'.insertIdx k a) then (1 : ℝ) else 0) ≤
      ∑ k ∈ Icc (P.lo a l') (P.hi a l'), (if F (l'.insertIdx k a) then (1 : ℝ) else 0)) :
    P.Pr E ≤ P.Pr F := by
  rw [P.Pr_eq_sum, P.Pr_eq_sum]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  rw [P.sum_ext_insert ha (fun l => if E l then (1 : ℝ) else 0),
    P.sum_ext_insert ha (fun l => if F l then (1 : ℝ) else 0)]
  exact Finset.sum_le_sum h

theorem b4_lo_le_idx {x y : α} (hx : x ∈ P.S) (hxy : x ≠ y) (hD : P.below y ⊆ P.below x)
    {l' : List α} (hl' : l' ∈ (P.er y).ext) : P.lo y l' ≤ l'.idxOf x := by
  have hxS : x ∈ (P.er y).S := Finset.mem_erase.2 ⟨hxy, hx⟩
  apply Finset.sup_le
  intro u hu
  have huS : u ∈ (P.er y).S := P.below_mem_erase hu
  have := (P.er y).rk_lt_rk hl' huS hxS ((P.mem_below).1 (hD hu)).2
  unfold rk at this ⊢
  omega

/-- The `r` predecessors of `x` above `D_y` sit between `T_y` and `x`. -/
theorem b4_lo_add_card_le {x y : α} (hx : x ∈ P.S) (hxy : x ≠ y) (hyx : ¬ P.lt y x)
    (hD : P.below y ⊆ P.below x) {l' : List α} (hl' : l' ∈ (P.er y).ext) :
    P.lo y l' + ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card ≤ l'.idxOf x := by
  have hxS : x ∈ (P.er y).S := Finset.mem_erase.2 ⟨hxy, hx⟩
  have hlo := P.b4_lo_le_idx hx hxy hD hl'
  have hcard : ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card ≤
      (Ioc (P.lo y l') (l'.idxOf x)).card := by
    apply Finset.card_le_card_of_injOn (rk l')
    · intro v hv
      have hv' := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      have hvx := (P.mem_below).1 hv'.1
      have hvy : v ≠ y := by
        rintro rfl
        exact hyx hvx.2
      have hvS : v ∈ (P.er y).S := Finset.mem_erase.2 ⟨hvy, hvx.1⟩
      rw [Finset.mem_coe, Finset.mem_Ioc]
      constructor
      · unfold FP.lo
        rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; exact Nat.succ_pos _)]
        intro u hu
        exact (P.er y).rk_lt_rk hl' (P.below_mem_erase hu) hvS ((P.mem_below).1 (hv'.2 hu)).2
      · have := (P.er y).rk_lt_rk hl' hvS hxS hvx.2
        unfold rk at this ⊢
        omega
    · intro v1 hv1 v2 hv2 h
      have hv1' := Finset.mem_filter.1 (Finset.mem_coe.1 hv1)
      have hv2' := Finset.mem_filter.1 (Finset.mem_coe.1 hv2)
      have h1 := (P.mem_below).1 hv1'.1
      have h2 := (P.mem_below).1 hv2'.1
      have hv1y : v1 ≠ y := by
        rintro rfl
        exact hyx h1.2
      have hv2y : v2 ≠ y := by
        rintro rfl
        exact hyx h2.2
      exact (P.er y).rk_inj hl' (Finset.mem_erase.2 ⟨hv1y, h1.1⟩)
        (Finset.mem_erase.2 ⟨hv2y, h2.1⟩) h
  rw [Nat.card_Ioc] at hcard
  omega

/-- Moving `y` from distance `j` after `x` to the slot right after `x`. -/
theorem b4_atom_pos_le {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y)
    (hD : P.below y ⊆ P.below x) {j : ℕ} (hj : 1 ≤ j) :
    P.Pr (fun l => rk l y = rk l x + j) ≤ P.Pr (fun l => rk l y = rk l x + 1) := by
  apply P.b4_Pr_le_of_fiber hy
  intro l' hl'
  have hyn := P.not_mem_of_er hl'
  have hxl : x ∈ l' := P.mem_of_er hl' (Finset.mem_erase.2 ⟨hxy, hx⟩)
  have hlo := P.b4_lo_le_idx hx hxy hD hl'
  have hhl := P.hi_le_length (a := y) l'
  apply sum_ind_le
  · intro k1 hk1 k2 hk2 e1 e2
    rw [Finset.mem_Icc] at hk1 hk2
    have hk1' : k1 ≤ l'.length := le_trans hk1.2 hhl
    have hk2' : k2 ≤ l'.length := le_trans hk2.2 hhl
    rw [rk_insertIdx_self hyn hk1', rk_insertIdx_of_mem hyn hxl hk1'] at e1
    rw [rk_insertIdx_self hyn hk2', rk_insertIdx_of_mem hyn hxl hk2'] at e2
    unfold rk at e1 e2
    split_ifs at e1 e2 <;> omega
  · intro k hk e
    rw [Finset.mem_Icc] at hk
    have hk' : k ≤ l'.length := le_trans hk.2 hhl
    rw [rk_insertIdx_self hyn hk', rk_insertIdx_of_mem hyn hxl hk'] at e
    unfold rk at e
    have hk0 : k = l'.idxOf x + j := by split_ifs at e <;> omega
    refine ⟨l'.idxOf x + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have hk'' : l'.idxOf x + 1 ≤ l'.length := by omega
    show rk (l'.insertIdx (l'.idxOf x + 1) y) y = rk (l'.insertIdx (l'.idxOf x + 1) y) x + 1
    rw [rk_insertIdx_self hyn hk'', rk_insertIdx_of_mem hyn hxl hk'', ite_eq_left (by omega)]
    rfl

/-- Moving `y` from right after `x` to `j` places before `x`, for `j ≤ r + 1`. -/
theorem b4_atom_neg_ge {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y) (hyx : ¬ P.lt y x)
    (hD : P.below y ⊆ P.below x) {j : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card + 1) :
    P.Pr (fun l => rk l y = rk l x + 1) ≤ P.Pr (fun l => rk l x = rk l y + j) := by
  apply P.b4_Pr_le_of_fiber hy
  intro l' hl'
  have hyn := P.not_mem_of_er hl'
  have hxl : x ∈ l' := P.mem_of_er hl' (Finset.mem_erase.2 ⟨hxy, hx⟩)
  have hlo := P.b4_lo_add_card_le hx hxy hyx hD hl'
  have hhl := P.hi_le_length (a := y) l'
  apply sum_ind_le
  · intro k1 hk1 k2 hk2 e1 e2
    rw [Finset.mem_Icc] at hk1 hk2
    have hk1' : k1 ≤ l'.length := le_trans hk1.2 hhl
    have hk2' : k2 ≤ l'.length := le_trans hk2.2 hhl
    rw [rk_insertIdx_self hyn hk1', rk_insertIdx_of_mem hyn hxl hk1'] at e1
    rw [rk_insertIdx_self hyn hk2', rk_insertIdx_of_mem hyn hxl hk2'] at e2
    unfold rk at e1 e2
    split_ifs at e1 e2 <;> omega
  · intro k hk e
    rw [Finset.mem_Icc] at hk
    have hk' : k ≤ l'.length := le_trans hk.2 hhl
    rw [rk_insertIdx_self hyn hk', rk_insertIdx_of_mem hyn hxl hk'] at e
    unfold rk at e
    have hk0 : k = l'.idxOf x + 1 := by split_ifs at e <;> omega
    refine ⟨l'.idxOf x + 1 - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have hk'' : l'.idxOf x + 1 - j ≤ l'.length := by omega
    show rk (l'.insertIdx (l'.idxOf x + 1 - j) y) x = rk (l'.insertIdx (l'.idxOf x + 1 - j) y) y + j
    rw [rk_insertIdx_self hyn hk'', rk_insertIdx_of_mem hyn hxl hk'', ite_eq_right (by omega)]
    unfold rk
    omega

/-- No internal zeros: if `v` can follow `u` at distance `j + 1 ≥ 2`, it can at distance `j`. -/
theorem b4_no_gap {u v : α} (hu : u ∈ P.S) (hv : v ∈ P.S) (huv : u ≠ v) (hnlt : ¬ P.lt u v)
    {l : List α} (hl : l ∈ P.ext) {j : ℕ} (hj : 1 ≤ j) (h : rk l v = rk l u + (j + 1)) :
    ∃ l2 ∈ P.ext, rk l2 v = rk l2 u + j := by
  have hext := P.mem_ext.1 hl
  have hnd := hext.1
  have hmem : ∀ z, z ∈ l ↔ z ∈ P.S := hext.2.1
  have hul : u ∈ l := (hmem u).2 hu
  have hvl : v ∈ l := (hmem v).2 hv
  have hvlen := List.idxOf_lt_length_of_mem hvl
  have hvu : v ≠ u := Ne.symm huv
  by_cases hU : ∃ z ∈ P.S, P.lt u z ∧ rk l z < rk l v
  · obtain ⟨z, hzF, hzmax⟩ := Finset.exists_max_image
      (P.S.filter (fun z => P.lt u z ∧ rk l z < rk l v)) (rk l)
      (by
        obtain ⟨z, hz, hz'⟩ := hU
        exact ⟨z, Finset.mem_filter.2 ⟨hz, hz'⟩⟩)
    obtain ⟨hzS, hz1, hz2⟩ := Finset.mem_filter.1 hzF
    have hzl : z ∈ l := (hmem z).2 hzS
    have hzu : z ≠ u := by
      rintro rfl
      exact P.irrefl _ hz1
    have huz := P.rk_lt_rk hl hu hzS hz1
    have hl' : l.erase z ∈ (P.er z).ext := P.erase_mem_ext hzS hl
    have hzn := P.not_mem_of_er hl'
    have hIcc := Finset.mem_Icc.1 (P.idxOf_mem_Icc hzS hl)
    have hrv := idx_erase hnd hzl hvl (by rintro rfl; omega)
    have hru := idx_erase hnd hzl hul (Ne.symm hzu)
    have hlen' : (l.erase z).length + 1 = l.length := by
      rw [List.length_erase_of_mem hzl]
      have := List.idxOf_lt_length_of_mem hzl
      omega
    unfold rk at h hz2 huz
    have hk1 : P.lo z (l.erase z) ≤ l.idxOf v := by omega
    have hk2 : l.idxOf v ≤ P.hi z (l.erase z) := by
      apply Finset.le_min'
      intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with rfl | ⟨w, hw, rfl⟩
      · omega
      · have hw' := (P.mem_above).1 hw
        have hwl : w ∈ l := (hmem w).2 hw'.1
        have hwz : w ≠ z := by
          rintro rfl
          exact P.irrefl _ hw'.2
        have hzw := P.rk_lt_rk hl hzS hw'.1 hw'.2
        have hwv : rk l v < rk l w := by
          by_contra hc
          have hwv' : w ≠ v := by
            rintro rfl
            exact hnlt (P.trans hz1 hw'.2)
          have hne : rk l w ≠ rk l v := fun he => hwv' (P.rk_inj hl hw'.1 hv he)
          have hlt : rk l w < rk l v := by omega
          have := hzmax w (Finset.mem_filter.2 ⟨hw'.1, P.trans hz1 hw'.2, hlt⟩)
          omega
        have hrw := idx_erase hnd hzl hwl hwz
        unfold rk at hzw hwv
        split_ifs at hrw <;> omega
    have hvl' : v ∈ l.erase z := (hnd.mem_erase_iff).2 ⟨by rintro rfl; omega, hvl⟩
    have hul' : u ∈ l.erase z := (hnd.mem_erase_iff).2 ⟨Ne.symm hzu, hul⟩
    have hk : l.idxOf v ≤ (l.erase z).length := by omega
    refine ⟨(l.erase z).insertIdx (l.idxOf v) z, P.insertIdx_mem_ext hzS hl' hk1 hk2, ?_⟩
    rw [rk_insertIdx_of_mem hzn hvl' hk, rk_insertIdx_of_mem hzn hul' hk]
    unfold rk
    split_ifs at hrv hru ⊢ <;> omega
  · push Not at hU
    have hl' : l.erase u ∈ (P.er u).ext := P.erase_mem_ext hu hl
    have hun := P.not_mem_of_er hl'
    have hIcc := Finset.mem_Icc.1 (P.idxOf_mem_Icc hu hl)
    have hrv := idx_erase hnd hul hvl hvu
    have hlen' : (l.erase u).length + 1 = l.length := by
      rw [List.length_erase_of_mem hul]
      have := List.idxOf_lt_length_of_mem hul
      omega
    unfold rk at h
    have hk1 : P.lo u (l.erase u) ≤ l.idxOf u + 1 := by omega
    have hk2 : l.idxOf u + 1 ≤ P.hi u (l.erase u) := by
      apply Finset.le_min'
      intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with rfl | ⟨w, hw, rfl⟩
      · omega
      · have hw' := (P.mem_above).1 hw
        have hwl : w ∈ l := (hmem w).2 hw'.1
        have hwu : w ≠ u := by
          rintro rfl
          exact P.irrefl _ hw'.2
        have hwv' : w ≠ v := by
          rintro rfl
          exact hnlt hw'.2
        have hne : rk l w ≠ rk l v := fun he => hwv' (P.rk_inj hl hw'.1 hv he)
        have hge := hU w hw'.1 hw'.2
        have hrw := idx_erase hnd hul hwl hwu
        unfold rk at hne hge
        split_ifs at hrw <;> omega
    have hvl' : v ∈ l.erase u := (hnd.mem_erase_iff).2 ⟨hvu, hvl⟩
    have hk : l.idxOf u + 1 ≤ (l.erase u).length := by omega
    refine ⟨(l.erase u).insertIdx (l.idxOf u + 1) u, P.insertIdx_mem_ext hu hl' hk1 hk2, ?_⟩
    rw [rk_insertIdx_of_mem hun hvl' hk, rk_insertIdx_self hun hk]
    unfold rk
    split_ifs at hrv ⊢ <;> omega

/-- (12): Bai–Chan Lemma 12.4 with `t = q = 6141/20000`, for `h_x < h_y` and `D_y ⊆ D_x`.
Here `H = h_x - E T_y`, `r = #{v ∈ D_x : D_y ⊆ D_v}`, `b = Pr(f(y) = f(x) + 1)`,
`μ = μ_y`. -/
theorem bc124 (I : Inputs) (hHQ : P.HQ) {x y : α} (hx : x ∈ P.S) (hy : y ∈ P.S) (hxy : x ≠ y)
    (hh : P.h x < P.h y) (hD : P.below y ⊆ P.below x) :
    0 < P.Pr (fun l => rk l y = rk l x + 1) ∧
    P.Pr (fun l => rk l y = rk l x + 1) ≤ P.pf y ∧
    (1 + (((P.below x).filter (fun v => P.below y ⊆ P.below v)).card : ℝ)) *
        P.Pr (fun l => rk l y = rk l x + 1) ≤ P.prec y x ∧
    (P.h x - P.Ex (fun l => (P.T y l : ℝ))) +
        153/1000 * ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card ≤
      6141/20000 * (1 / P.pf y) + (6141/20000) ^ 2 / P.Pr (fun l => rk l y = rk l x + 1) ∧
    6141/20000 * (1 / P.pf y) + (6141/20000) ^ 2 / P.Pr (fun l => rk l y = rk l x + 1) ≤
      6141/20000 * (1 / P.pf y) / (13859/20000) ∧
    14581/100000 / P.Pr (fun l => rk l y = rk l x + 1) + 346475/1000000 +
        153/1000 * ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card ≤
      P.h y - P.h x := by
  have hxy_nlt : ¬ P.lt x y := fun h =>
    P.irrefl x ((P.mem_below).1 (hD ((P.mem_below).2 ⟨hx, h⟩))).2
  have hyx_nlt : ¬ P.lt y x := fun h => absurd (P.h_lt_of_lt hy hx h) (not_lt.2 hh.le)
  have hinc : P.Incomp x y := ⟨hx, hy, hxy, hxy_nlt, hyx_nlt⟩
  have hp : P.prec y x ≤ 6141 / 20000 := by
    have h1 := P.orient I hHQ hinc hh
    have h2 : P.pn x y = P.prec y x := by
      unfold FP.pn FP.prec
      apply P.Pr_congr
      intro l _
      unfold dif
      constructor <;> intro h <;> omega
    rwa [h2] at h1
  have hp0 : 0 ≤ P.prec y x := P.Pr_nonneg _
  have hpf := P.pf_pos hy
  have hrk_ne : ∀ l ∈ P.ext, rk l x ≠ rk l y := fun l hl h => hxy (P.rk_inj hl hx hy h)
  have hprec : P.prec x y = 1 - P.prec y x := by
    have := P.prec_add_prec hx hy hxy
    linarith
  -- `b ≤ p_y`
  have hbpf : P.Pr (fun l => rk l y = rk l x + 1) ≤ P.pf y := by
    have := P.atom_le hy hx hxy (k := -1) (by norm_num)
    refine le_trans (le_of_eq ?_) this
    apply P.Pr_congr
    intro l _
    constructor <;> intro h <;> omega
  -- Lemma 12.3 applied to `x ◁ y`: `(1 - p) p_y ≤ b`
  have h123 : P.pf y * (1 - P.prec y x) ≤ P.Pr (fun l => rk l y = rk l x + 1) := by
    have h1 := I.bc123 P y (fun B => x ∈ B) hy (fun B B' hBB' hB => hBB' hB)
    refine le_trans (le_of_eq ?_) (le_trans h1 (P.Pr_mono ?_))
    · rw [← hprec]
      congr 1
      unfold FP.prec
      apply P.Pr_congr
      intro l hl
      have hext := P.mem_ext.1 hl
      have hyl : y ∈ l := (hext.2.1 y).2 hy
      have hxl : x ∈ l := (hext.2.1 x).2 hx
      have htw : l.takeWhile (· ≠ y) = l.take (l.idxOf y) :=
        takeWhile_eq_take hyl _ (fun a => by simp)
      simp only [htw, List.mem_toFinset, list_mem_take_iff hxl]
      unfold rk
      omega
    · intro l hl hE
      obtain ⟨hA, hz⟩ := hE
      have hext := P.mem_ext.1 hl
      have hnd := hext.1
      have hyl : y ∈ l := (hext.2.1 y).2 hy
      have hxl : x ∈ l := (hext.2.1 x).2 hx
      have htw : l.takeWhile (· ≠ y) = l.take (l.idxOf y) :=
        takeWhile_eq_take hyl _ (fun a => by simp)
      simp only [htw] at hA hz
      rw [List.mem_toFinset, list_mem_take_iff hxl] at hA
      have hklen := List.idxOf_lt_length_of_mem hyl
      have hz1 := hz (l[l.idxOf y - 1]'(by omega)) ⟨l.idxOf y - 1,
        List.getElem?_eq_getElem (by omega), by
          rw [show l.idxOf y - 1 + 1 = l.idxOf y by omega, List.getElem?_eq_getElem hklen,
            List.getElem_idxOf]⟩
      have hidz := hnd.idxOf_getElem (l.idxOf y - 1) (by omega)
      have hzS : l[l.idxOf y - 1]'(by omega) ∈ P.S := (hext.2.1 _).1 (List.getElem_mem _)
      show rk l y = rk l x + 1
      rcases hz1 with hlt | hnot
      · exfalso
        have hzx : P.lt (l[l.idxOf y - 1]'(by omega)) x :=
          ((P.mem_below).1 (hD ((P.mem_below).2 ⟨hzS, hlt⟩))).2
        have := P.rk_lt_rk hl hzS hx hzx
        unfold rk at this
        omega
      · have hxz : x = l[l.idxOf y - 1]'(by omega) := by
          by_contra hne
          apply hnot
          rw [Finset.mem_erase, List.mem_toFinset]
          exact ⟨hne, (list_mem_take_iff hxl _).2 hA⟩
        unfold rk
        rw [hxz, hidz]
        omega
  have hb : 0 < P.Pr (fun l => rk l y = rk l x + 1) :=
    lt_of_lt_of_le (mul_pos hpf (by linarith)) h123
  -- Lemma 12.2 with `D = D_y`, `u = x`, `v = y`
  have hIdeal : P.IsIdeal (P.below y) :=
    ⟨Finset.filter_subset _ _, fun a ha z hz hza =>
      (P.mem_below).2 ⟨hz, P.trans hza ((P.mem_below).1 ha).2⟩⟩
  have hxD : x ∉ P.below y := fun h => hxy_nlt ((P.mem_below).1 h).2
  have hyD : y ∉ P.below y := fun h => P.irrefl y ((P.mem_below).1 h).2
  have hC : ∀ l ∈ P.ext,
      (P.below y).sup (rk l) < rk l x ∧ (P.below y).sup (rk l) < rk l y := by
    intro l hl
    have hb0 : ∀ a, (⊥ : ℕ) < rk l a := fun a => by
      rw [Nat.bot_eq_zero]
      exact Nat.succ_pos _
    constructor
    · rw [Finset.sup_lt_iff (hb0 x)]
      intro u hu
      exact P.rk_lt_rk hl ((P.mem_below).1 hu).1 hx ((P.mem_below).1 (hD hu)).2
    · rw [Finset.sup_lt_iff (hb0 y)]
      intro u hu
      exact P.rk_lt_rk hl ((P.mem_below).1 hu).1 hy ((P.mem_below).1 hu).2
  have hCpr : P.Pr (fun l =>
      (P.below y).sup (rk l) < rk l x ∧ (P.below y).sup (rk l) < rk l y) = 1 := by
    rw [← P.Pr_true]
    exact P.Pr_congr (fun l hl => ⟨fun _ => trivial, fun _ => hC l hl⟩)
  have h122 := (I.bc122 P (P.below y) x y hIdeal hx hy hxD hyD hxy (by rw [hCpr]; norm_num)).1
  have hpf_eq : P.Pr (fun l =>
      ((P.below y).sup (rk l) < rk l x ∧ (P.below y).sup (rk l) < rk l y) ∧
        rk l y = (P.below y).sup (rk l) + 1) = P.pf y := by
    unfold FP.pf
    exact P.Pr_congr (fun l hl => ⟨fun h => h.2, fun h => ⟨hC l hl, h⟩⟩)
  have hp_eq : P.Pr (fun l =>
      ((P.below y).sup (rk l) < rk l x ∧ (P.below y).sup (rk l) < rk l y) ∧
        rk l y < rk l x) = P.prec y x := by
    unfold FP.prec
    exact P.Pr_congr (fun l hl => ⟨fun h => h.2, fun h => ⟨hC l hl, h⟩⟩)
  have hEx_eq : P.Ex (fun l =>
      if (P.below y).sup (rk l) < rk l x ∧ (P.below y).sup (rk l) < rk l y then
        ((min (rk l x) (rk l y) : ℕ) : ℝ) - (((P.below y).sup (rk l) : ℕ) : ℝ) else 0) =
      P.h x - P.Ex (fun l => ((rk l x - rk l y : ℕ) : ℝ)) - P.Ex (fun l => (P.T y l : ℝ)) := by
    unfold FP.h
    rw [← P.Ex_sub, ← P.Ex_sub]
    apply P.Ex_congr
    intro l hl
    rw [ite_eq_left (hC l hl)]
    unfold FP.T
    rcases le_total (rk l x) (rk l y) with h | h
    · rw [min_eq_left h, Nat.sub_eq_zero_of_le h]
      simp
    · rw [min_eq_right h, Nat.cast_sub h]
      ring
  rw [hCpr, hpf_eq, hEx_eq, hp_eq, div_one] at h122
  -- the rank-difference distribution
  have hn : 1 ≤ P.S.card := Finset.card_pos.2 ⟨x, hx⟩
  have hKx : ∀ l ∈ P.ext, rk l x < ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card
      + 1 + P.S.card := fun l hl => by have := P.rk_le hl hx; omega
  have hKy : ∀ l ∈ P.ext, rk l y < ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card
      + 1 + P.S.card := fun l hl => by have := P.rk_le hl hy; omega
  have hsumN := P.b4_sum_Pr_shift (fun l => rk l x) (fun l => rk l y) _ hKx
  have hsumP := P.b4_sum_Pr_shift (fun l => rk l y) (fun l => rk l x) _ hKy
  have hExN := P.b4_sum_mul_Pr_shift (fun l => rk l x) (fun l => rk l y) _ hKx
  have hExP := P.b4_sum_mul_Pr_shift (fun l => rk l y) (fun l => rk l x) _ hKy
  have hleN : P.Pr (fun l => rk l y ≤ rk l x) = P.prec y x := by
    unfold FP.prec
    exact P.Pr_congr (fun l hl => ⟨fun h => lt_of_le_of_ne h (Ne.symm (hrk_ne l hl)),
      fun h => h.le⟩)
  have hleP : P.Pr (fun l => rk l x ≤ rk l y) = 1 - P.prec y x := by
    rw [← hprec]
    unfold FP.prec
    exact P.Pr_congr (fun l hl => ⟨fun h => lt_of_le_of_ne h (hrk_ne l hl), fun h => h.le⟩)
  have hgap : P.h y - P.h x =
      P.Ex (fun l => ((rk l y - rk l x : ℕ) : ℝ)) - P.Ex (fun l => ((rk l x - rk l y : ℕ) : ℝ)) := by
    unfold FP.h
    rw [← P.Ex_sub, ← P.Ex_sub]
    apply P.Ex_congr
    intro l _
    rcases le_total (rk l x) (rk l y) with h | h
    · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h]
      simp
    · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h]
      simp
  have hbj : ∀ j, 1 ≤ j → j ≤ ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card + 1 →
      P.Pr (fun l => rk l y = rk l x + 1) ≤ P.Pr (fun l => rk l x = rk l y + j) :=
    fun j hj hjm => P.b4_atom_neg_ge hx hy hxy hyx_nlt hD hj hjm
  have hlc : ∀ j, 1 ≤ j → P.Pr (fun l => rk l x = rk l y + j) *
      P.Pr (fun l => rk l x = rk l y + (j + 2)) ≤ P.Pr (fun l => rk l x = rk l y + (j + 1)) ^ 2 := by
    intro j hj
    have hks := I.ks P y x hy hx (Ne.symm hxy) hxy_nlt ((j : ℤ) + 1) (by omega)
    have e1 : (fun l => dif y x l = (j : ℤ) + 1 - 1) = (fun l => rk l x = rk l y + j) := by
      funext l
      apply propext
      unfold dif
      constructor <;> intro h <;> omega
    have e2 : (fun l => dif y x l = (j : ℤ) + 1 + 1) = (fun l => rk l x = rk l y + (j + 2)) := by
      funext l
      apply propext
      unfold dif
      constructor <;> intro h <;> omega
    have e3 : (fun l => dif y x l = (j : ℤ) + 1) = (fun l => rk l x = rk l y + (j + 1)) := by
      funext l
      apply propext
      unfold dif
      constructor <;> intro h <;> omega
    rw [e1, e2, e3] at hks
    unfold FP.Pr
    rw [div_mul_div_comm, div_pow, sq (P.e : ℝ)]
    exact div_le_div_of_nonneg_right hks (by positivity)
  have hnz : ∀ j, 1 ≤ j → 0 < P.Pr (fun l => rk l x = rk l y + (j + 1)) →
      0 < P.Pr (fun l => rk l x = rk l y + j) := by
    intro j hj hpos
    obtain ⟨l, hl, hE⟩ := P.b4_exists_of_Pr_pos hpos
    obtain ⟨l2, hl2, hE2⟩ := P.b4_no_gap hy hx (Ne.symm hxy) hyx_nlt hl hj hE
    exact P.b4_Pr_pos_of_mem hl2 hE2
  have hNB := neg_bound (fun j => P.Pr (fun l => rk l x = rk l y + j))
    (P.Pr (fun l => rk l y = rk l x + 1)) (P.prec y x)
    ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card P.S.card hb
    (fun j => P.Pr_nonneg _) hbj hlc hnz (le_of_eq (hsumN.trans hleN))
  have hSB := sum_ge_of_bj (fun j => P.Pr (fun l => rk l x = rk l y + j))
    (P.Pr (fun l => rk l y = rk l x + 1))
    ((P.below x).filter (fun v => P.below y ⊆ P.below v)).card P.S.card hn
    (fun j => P.Pr_nonneg _) hbj
  have ha0 : P.Pr (fun l => rk l y = rk l x + 0) = 0 := by
    rw [← P.Pr_false]
    exact P.Pr_congr (fun l hl => ⟨fun h => hrk_ne l hl (by omega), fun h => h.elim⟩)
  have hPB := pos_bound (fun j => P.Pr (fun l => rk l y = rk l x + j))
    (P.Pr (fun l => rk l y = rk l x + 1)) (fun j => P.Pr_nonneg _) ha0
    (fun j hj => P.b4_atom_pos_le hx hy hxy hD hj)
    (((P.below x).filter (fun v => P.below y ⊆ P.below v)).card + 1 + P.S.card)
  rw [hExN] at hNB
  rw [hsumP, hleP, hExP] at hPB
  rw [hsumN, hleN] at hSB
  have hfin := final_alg (P.Pr (fun l => rk l y = rk l x + 1)) (P.prec y x) (P.pf y)
    (((P.below x).filter (fun v => P.below y ⊆ P.below v)).card : ℝ)
    (P.h x - P.Ex (fun l => (P.T y l : ℝ))) (P.Ex (fun l => ((rk l x - rk l y : ℕ) : ℝ)))
    (P.Ex (fun l => ((rk l y - rk l x : ℕ) : ℝ))) (P.h y - P.h x) hb hp hpf
    (Nat.cast_nonneg _) (by linarith) hNB hPB (by linarith) h123 hgap
  exact ⟨hb, hbpf, by linarith, hfin.1, hfin.2.1, hfin.2.2⟩

end FP

end OneThird
