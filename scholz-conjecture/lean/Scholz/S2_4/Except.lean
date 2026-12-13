module

public import Scholz.S2_4.Recover6

@[expose] public section

/-!
# 2.3 节：(7)

记 x_i = log₂ S_{i+1} − log₂ S_i − 1 = log₂(S_{i+1}/(2S_i))。
* Σ_{i<b} x_i = log₂(S_b/S_0) − b ≥ −2^{16}K（用 S_b ≥ n > 2^c 与 b ≤ c + 2^{15}K）；
* x_i ≤ 1；i ≥ 2^{18}K 时 S_i ≥ 2^{⌊i/4⌋}（由 (4)），且 x_i ≤ (2^{20}K + 16i)(1/2)^{⌊i/4⌋}；
* 故 Σ x_i⁺ ≤ 2^{25}K，Σ|x_i| ≤ 2^{27}K；
* 例外下标（S_i ≥ 2^{100}K 而 |t_i/S_i − 1| > 2^{−100}）处 |x_i| ≥ 2^{−102}；
* 合计：例外下标少于 2^{140}K 个。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

lemma sum_range_four (f : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range (4 * M), f i =
      ∑ k ∈ Finset.range M, (f (4 * k) + f (4 * k + 1) + f (4 * k + 2) + f (4 * k + 3)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun k => f (4 * k) + f (4 * k + 1) + f (4 * k + 2) + f (4 * k + 3)) m]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]

/-- S_b ≥ n。 -/
lemma S_full_ge : (P.n : ℝ) ≤ P.Sval (P.C.nF 10) := by
  have h1 := P.R_ge (le_refl (P.C.nF 10))
  have hR : P.Rval (P.C.nF 10) = (1 / 2 : ℝ) ^ P.n := by
    unfold Rval Yi
    rw [P.Iset_full]
    have : P.C.Ycnt 10 (P.C.Fset 10) = P.C.a P.C.N := by
      unfold Chain.Ycnt; rw [P.C.a_N_eq_sum 10]
    rw [this, P.hY, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [one_div_pow]; field_simp; ring
  rw [hR] at h1
  have : P.n ≤ P.Sval (P.C.nF 10) := by
    by_contra hcon; rw [not_le] at hcon
    have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hcon
    linarith
  exact_mod_cast this

/-- (4) 用于第 i 个跨度：i + 1 ≤ 2^{17}K + 2 log₂(t_i + 2^{17}K)。 -/
lemma index_le {i : ℕ} (hi : i < P.C.nF 10) :
    ((i + 1 : ℕ) : ℝ) ≤ 2 ^ 17 * P.K + 2 * Real.logb 2 (P.C.l 10 (P.gate i) + 2 ^ 17 * P.K) := by
  classical
  have hsub : P.Iset (i + 1) ⊆
      (P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ (P.C.l 10 (P.gate i) : ℝ)) := by
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨P.Iset_sub (i + 1) (by omega) hj, ?_⟩
    exact_mod_cast P.l_le_of_mem hi hj
  have hc := Finset.card_le_card hsub
  rw [P.card_Iset (i + 1) (by omega)] at hc
  have h4 := P.count_l_le (P.C.l 10 (P.gate i)) (Nat.cast_nonneg _)
  have : ((i + 1 : ℕ) : ℝ) ≤ (((P.C.Fset 10).filter
      (fun j => (P.C.l 10 j : ℝ) ≤ (P.C.l 10 (P.gate i) : ℝ))).card : ℝ) := by exact_mod_cast hc
  linarith

/-- S_{i+1} ≤ 4 S_i。 -/
lemma S_succ_le {i : ℕ} (hi : i < P.C.nF 10) : (P.Sval (i + 1) : ℝ) ≤ 4 * P.Sval i := by
  have h6 := P.l_le_S hi
  have hs := P.Sval_succ hi
  have hS := P.Sval_ge i
  have hK := P.K_ge
  have hS' : (2 : ℝ) ^ 20 * P.K ≤ P.Sval i := by exact_mod_cast hS
  have hl := logb_le_shift ((P.Sval i : ℝ) + 2) (by positivity) 10
  have : (P.Sval (i + 1) : ℝ) = P.Sval i + P.C.l 10 (P.gate i) + 1 := by
    rw [hs]; push_cast; ring
  rw [this]
  push_cast at hl
  nlinarith

/-- S_m ≤ 4^m S_0。 -/
lemma S_le_pow (m : ℕ) (hm : m ≤ P.C.nF 10) : (P.Sval m : ℝ) ≤ 4 ^ m * (2 ^ 20 * P.K) := by
  induction m with
  | zero => rw [P.Sval_zero]; push_cast; ring_nf; rfl
  | succ k ih =>
    have := P.S_succ_le (show k < P.C.nF 10 by omega)
    have := ih (by omega)
    rw [pow_succ]; nlinarith

/-- 2^{18}K ≤ m ≤ b 时 log₂ S_m ≥ m/4。 -/
lemma log_S_ge {m : ℕ} (hm : m ≤ P.C.nF 10) (hm2 : 2 ^ 18 * P.K ≤ m) (hm1 : 1 ≤ m) :
    (m : ℝ) / 4 ≤ Real.logb 2 (P.Sval m) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have hi : i < P.C.nF 10 := by omega
  have h4 := P.index_le hi
  have hs := P.Sval_succ hi
  have hS := P.Sval_ge i
  have hK := P.K_ge
  have hle : (P.C.l 10 (P.gate i) : ℝ) + 2 ^ 17 * P.K ≤ P.Sval (i + 1) := by
    rw [hs]; push_cast
    have : (2 : ℝ) ^ 20 * P.K ≤ P.Sval i := by exact_mod_cast hS
    nlinarith
  have hpos : (0 : ℝ) < (P.C.l 10 (P.gate i) : ℝ) + 2 ^ 17 * P.K := by positivity
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle
  have hm2' : (2 : ℝ) ^ 18 * P.K ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hm2
  push_cast at h4 hm2' ⊢
  nlinarith

/-- 2^{18}K ≤ m ≤ b 时 S_m ≥ 2^{⌊m/4⌋}。 -/
lemma S_ge_pow {m : ℕ} (hm : m ≤ P.C.nF 10) (hm2 : 2 ^ 18 * P.K ≤ m) (hm1 : 1 ≤ m) :
    (2 : ℝ) ^ (m / 4) ≤ P.Sval m := by
  have h := P.log_S_ge hm hm2 hm1
  have hS : (0 : ℝ) < P.Sval m := by exact_mod_cast P.Sval_pos m
  have h2 : ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m 4
  have h3 : ((m / 4 : ℕ) : ℝ) ≤ Real.logb 2 (P.Sval m) := le_trans h2 h
  rw [Real.le_logb_iff_rpow_le (by norm_num) hS, Real.rpow_natCast] at h3
  exact h3

/-- x_i = log₂ S_{i+1} − log₂ S_i − 1。 -/
noncomputable def xval (i : ℕ) : ℝ :=
  Real.logb 2 (P.Sval (i + 1)) - Real.logb 2 (P.Sval i) - 1

lemma xval_eq (i : ℕ) : P.xval i =
    Real.logb 2 ((P.Sval (i + 1) : ℝ) / (2 * P.Sval i)) := by
  have h1 : (0 : ℝ) < P.Sval (i + 1) := by exact_mod_cast P.Sval_pos _
  have h2 : (0 : ℝ) < P.Sval i := by exact_mod_cast P.Sval_pos _
  unfold xval
  rw [Real.logb_div h1.ne' (by positivity), Real.logb_mul (by norm_num) h2.ne',
    Real.logb_self_eq_one (by norm_num)]
  ring

lemma xval_le_one {i : ℕ} (hi : i < P.C.nF 10) : P.xval i ≤ 1 := by
  have h := P.S_succ_le hi
  have h1 : (0 : ℝ) < P.Sval (i + 1) := by exact_mod_cast P.Sval_pos _
  have h2 : (0 : ℝ) < P.Sval i := by exact_mod_cast P.Sval_pos _
  rw [xval_eq]
  have : (P.Sval (i + 1) : ℝ) / (2 * P.Sval i) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc Real.logb 2 ((P.Sval (i + 1) : ℝ) / (2 * P.Sval i)) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) this
    _ = 1 := Real.logb_self_eq_one (by norm_num)

/-- 2^{18}K ≤ i < b 时 x_i ≤ (2^{20}K + 16i)(1/2)^{⌊i/4⌋}。 -/
lemma xval_le_tail {i : ℕ} (hi : i < P.C.nF 10) (hi2 : 2 ^ 18 * P.K ≤ i) :
    P.xval i ≤ (2 ^ 20 * P.K + 16 * i) * (1 / 2 : ℝ) ^ (i / 4) := by
  have hK := P.K_ge
  have hS0 : (0 : ℝ) < P.Sval i := by exact_mod_cast P.Sval_pos _
  have hSpow := P.S_ge_pow hi.le hi2 (by have := P.hK; have : 0 < 2 ^ 18 * P.K := (by positivity); omega)
  have hSup := P.S_le_pow i hi.le
  have h6 := P.l_le_S hi
  have hs := P.Sval_succ hi
  -- log₂(S_i + 2) ≤ 2i + 21 + 2K/2^{20}·… ≤ 2i + 2^{14}·…
  have hlogS : Real.logb 2 ((P.Sval i : ℝ) + 2) ≤ 2 * i + 41 + P.K / 2 ^ 19 := by
    have h4 : (4 : ℝ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
    rw [h4] at hSup
    have hle : (P.Sval i : ℝ) + 2 ≤ 2 ^ (2 * i + 21) * P.K := by
      have e : (2 : ℝ) ^ (2 * i + 21) * P.K = 2 * (2 ^ (2 * i) * (2 ^ 20 * P.K)) := by
        rw [pow_add]; ring
      rw [e]
      have : (1 : ℝ) ≤ 2 ^ (2 * i) := one_le_pow₀ (by norm_num)
      nlinarith
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h1
    have h2 := logb_le_shift (P.K : ℝ) (by positivity) 20
    push_cast at h1 h2
    have : (2 : ℝ) * (P.K / 2 ^ 20) = P.K / 2 ^ 19 := by ring
    linarith
  -- x_i ≤ log₂(1 + E/(2S)) ≤ E/S
  set E : ℝ := 2 ^ 19 * P.K + 8 * Real.logb 2 ((P.Sval i : ℝ) + 2) + 1 with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.logb 2 ((P.Sval i : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    rw [hE]; positivity
  have hratio : (P.Sval (i + 1) : ℝ) / (2 * P.Sval i) ≤ 1 + E / (2 * P.Sval i) := by
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), hs]
    push_cast; linarith
  have hx := P.xval_eq i
  have hpos : (0 : ℝ) < (P.Sval (i + 1) : ℝ) / (2 * P.Sval i) := by
    have : (0 : ℝ) < P.Sval (i + 1) := by exact_mod_cast P.Sval_pos _
    positivity
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hratio
  have h2 := logb_one_add_le_two_mul (E / (2 * P.Sval i)) (by positivity)
  have h3 : 2 * (E / (2 * P.Sval i)) = E / P.Sval i := by field_simp
  -- E ≤ 2^{20}K + 16i，1/S_i ≤ (1/2)^{⌊i/4⌋}
  have hEle : E ≤ 2 ^ 20 * P.K + 16 * i := by rw [hE]; nlinarith
  have hinv : 1 / (P.Sval i : ℝ) ≤ (1 / 2 : ℝ) ^ (i / 4) := by
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]; exact hSpow
  have : E / P.Sval i ≤ (2 ^ 20 * P.K + 16 * i) * (1 / 2 : ℝ) ^ (i / 4) := by
    rw [div_eq_mul_one_div]
    apply mul_le_mul hEle hinv (by positivity) (by positivity)
  linarith

/-- Σ_{i<b} x_i⁺ ≤ 2^{25} K。 -/
lemma sum_pos_part_le :
    ∑ i ∈ Finset.range (P.C.nF 10), max (P.xval i) 0 ≤ 2 ^ 25 * P.K := by
  classical
  have hK := P.K_ge
  set b := P.C.nF 10
  set I0 := 2 ^ 18 * P.K with hI0def
  set g : ℕ → ℝ := fun i => (2 ^ 20 * P.K + 16 * i) * (1 / 2 : ℝ) ^ (i / 4) with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i => by simp only [hg]; positivity
  -- 逐项界
  have hterm : ∀ i ∈ Finset.range b, max (P.xval i) 0 ≤
      (if i < I0 then (1 : ℝ) else 0) + g i := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h : i < I0
    · rw [if_pos h]
      have := P.xval_le_one hi
      have := hg0 i
      exact max_le (by linarith) (by linarith)
    · rw [if_neg h, zero_add]
      have := P.xval_le_tail hi (by omega)
      exact max_le this (hg0 i)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range b, (if i < I0 then (1 : ℝ) else 0) ≤ I0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ((Finset.range b).filter (fun i => i < I0)).card ≤ I0 := by
      calc ((Finset.range b).filter (fun i => i < I0)).card ≤ (Finset.range I0).card := by
            apply Finset.card_le_card; intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact hx.2
        _ = I0 := Finset.card_range _
    exact_mod_cast this
  have h2 : ∑ i ∈ Finset.range b, g i ≤ ∑ i ∈ Finset.range (4 * b), g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => hg0 i)
  have h3 : ∑ i ∈ Finset.range (4 * b), g i =
      ∑ k ∈ Finset.range b, ((4 * (2 ^ 20 * P.K) + 96) * (1 / 2 : ℝ) ^ k +
        256 * ((k : ℝ) * (1 / 2 : ℝ) ^ k)) := by
    rw [sum_range_four]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hg]
    have e0 : (4 * k) / 4 = k := by omega
    have e1 : (4 * k + 1) / 4 = k := by omega
    have e2 : (4 * k + 2) / 4 = k := by omega
    have e3 : (4 * k + 3) / 4 = k := by omega
    rw [e0, e1, e2, e3]
    push_cast; ring
  rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have g1 := geom_sum_le 0 b
  have g2 := geom_sum_mul_le 0 b
  simp only [zero_add, Nat.Ico_zero_eq_range, pow_zero, Nat.cast_zero, mul_one] at g1 g2
  have hI0 : (I0 : ℝ) = 2 ^ 18 * P.K := by rw [hI0def]; push_cast; ring
  have hA : (0 : ℝ) ≤ 4 * (2 ^ 20 * P.K) + 96 := by positivity
  have := mul_le_mul_of_nonneg_left g1 hA
  rw [hI0] at h1
  nlinarith

/-- Σ_{i<b} x_i ≥ −2^{16} K。 -/
lemma sum_xval_ge : -(2 ^ 16 * P.K : ℝ) ≤ ∑ i ∈ Finset.range (P.C.nF 10), P.xval i := by
  have hK := P.K_ge
  have htel : ∑ i ∈ Finset.range (P.C.nF 10), P.xval i =
      Real.logb 2 (P.Sval (P.C.nF 10)) - Real.logb 2 (P.Sval 0) - P.C.nF 10 := by
    unfold xval
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => Real.logb 2 (P.Sval i))]
    simp
  rw [htel]
  have hSb := P.S_full_ge
  have hn : (2 : ℝ) ^ P.c < P.n := by exact_mod_cast P.hn
  have hlogn : (P.c : ℝ) < Real.logb 2 (P.n) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by have := P.n_pos; positivity),
      Real.rpow_natCast]; exact hn
  have hnpos : (0 : ℝ) < P.n := by exact_mod_cast P.n_pos
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hnpos hSb
  have hbc := P.b_le_c
  have hS0 : (P.Sval 0 : ℝ) = 2 ^ 20 * P.K := by rw [P.Sval_zero]; push_cast; ring
  have hl0 := logb_le_shift ((2 : ℝ) ^ 20 * P.K) (by positivity) 20
  push_cast at hl0
  rw [hS0]
  have : (2 : ℝ) * ((2 : ℝ) ^ 20 * P.K / 2 ^ 20) = 2 * P.K := by field_simp
  have A : Real.logb 2 ((2 : ℝ) ^ 20 * P.K) ≤ 20 + 2 * P.K := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    have := logb_le_two_mul (P.K : ℝ) (by positivity)
    push_cast; linarith
  have B : (P.c : ℝ) < Real.logb 2 (P.Sval (P.C.nF 10)) := lt_of_lt_of_le hlogn h1
  have C : (2 : ℝ) ^ 16 * P.K ≥ 2 ^ 15 * P.K + 2 * P.K + 20 := by nlinarith
  linarith [A, B, hbc, C]

/-- 例外下标处 |x_i| ≥ 2^{−102}。 -/
lemma abs_xval_ge {i : ℕ} (hi : i < P.C.nF 10) (hS : (2 : ℝ) ^ 100 * P.K ≤ P.Sval i)
    (hex : (1 / 2 : ℝ) ^ 100 < |(P.C.l 10 (P.gate i) : ℝ) / P.Sval i - 1|) :
    (1 / 2 : ℝ) ^ 102 ≤ |P.xval i| := by
  have hK := P.K_ge
  set S : ℝ := (P.Sval i : ℝ) with hSdef
  set t : ℝ := (P.C.l 10 (P.gate i) : ℝ) with htdef
  have hS0 : 0 < S := by rw [hSdef]; exact_mod_cast P.Sval_pos _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hsucc : (P.Sval (i + 1) : ℝ) = S + t + 1 := by
    rw [P.Sval_succ hi]; push_cast; ring
  rw [xval_eq, hsucc]
  set ρ := (S + t + 1) / (2 * S) with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  rcases lt_or_gt_of_ne (show t / S - 1 ≠ 0 by
      intro h0; rw [h0, abs_zero] at hex; linarith [show (0 : ℝ) < (1 / 2) ^ 100 by positivity])
    with hneg | hpos
  · -- t 偏小：ρ ≤ 1 − 2^{−102}
    rw [abs_of_neg hneg] at hex
    have htS : t < (1 - (1 / 2) ^ 100) * S := by
      have : t / S < 1 - (1 / 2) ^ 100 := by linarith
      rwa [div_lt_iff₀ hS0] at this
    have hSbig : (2 : ℝ) ^ 101 ≤ S := by
      have : (2 : ℝ) ^ 101 ≤ 2 ^ 100 * 2 ^ 20 := by norm_num
      nlinarith
    have hρle : ρ ≤ 1 - (1 / 2) ^ 102 := by
      rw [hρ, div_le_iff₀ (by positivity)]
      have e1 : (1 / 2 : ℝ) ^ 100 = 4 * (1 / 2) ^ 102 := by norm_num
      have e2 : (1 : ℝ) ≤ (1 / 2) ^ 102 * S := by
        have : (1 / 2 : ℝ) ^ 102 * 2 ^ 101 = 1 / 2 := by norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2) ^ 102 by positivity]
      nlinarith
    have hlogρ := Real.log_le_sub_one_of_pos hρ0
    have hneg' : Real.logb 2 ρ ≤ -(1 / 2) ^ 102 := by
      rw [Real.logb, div_le_iff₀ hlog2]
      have : (0 : ℝ) < (1 / 2) ^ 102 := by positivity
      nlinarith
    rw [abs_of_neg (by linarith [show (0 : ℝ) < (1 / 2) ^ 102 by positivity])]
    linarith
  · -- t 偏大：ρ ≥ 1 + 2^{−101}
    rw [abs_of_pos hpos] at hex
    have htS : (1 + (1 / 2) ^ 100) * S < t := by
      have : 1 + (1 / 2) ^ 100 < t / S := by linarith
      rwa [lt_div_iff₀ hS0] at this
    have hρge : 1 + (1 / 2) ^ 101 ≤ ρ := by
      rw [hρ, le_div_iff₀ (by positivity)]
      have e1 : (1 / 2 : ℝ) ^ 100 = 2 * (1 / 2) ^ 101 := by norm_num
      nlinarith
    have hlogρ := Real.one_sub_inv_le_log_of_pos hρ0
    have hy : (0 : ℝ) < (1 / 2) ^ 101 := by positivity
    have hy1 : (1 / 2 : ℝ) ^ 101 ≤ 1 := by
      exact pow_le_one₀ (by norm_num) (by norm_num)
    -- 1 − 1/ρ ≥ y/(1+y) ≥ y/2
    have hinv : 1 - ρ⁻¹ ≥ (1 / 2) ^ 101 / 2 := by
      have : ρ⁻¹ ≤ 1 / (1 + (1 / 2) ^ 101) := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hρge
      have h2 : 1 / (1 + (1 / 2 : ℝ) ^ 101) ≤ 1 - (1 / 2) ^ 101 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hpos' : (1 / 2 : ℝ) ^ 102 ≤ Real.logb 2 ρ := by
      rw [Real.logb, le_div_iff₀ hlog2]
      have e : (1 / 2 : ℝ) ^ 102 = (1 / 2) ^ 101 / 2 := by norm_num
      nlinarith
    rw [abs_of_pos (by linarith [show (0 : ℝ) < (1 / 2) ^ 102 by positivity])]
    exact hpos'

/-- (7) 的例外下标。 -/
def Exc (i : ℕ) : Prop :=
  (P.Sval i : ℝ) < 2 ^ 100 * P.K ∨
    (1 / 2 : ℝ) ^ 100 < |(P.C.l 10 (P.gate i) : ℝ) / P.Sval i - 1|

open Classical in
/-- (7)：例外下标不超过 2^{140} K 个。 -/
theorem card_exc_le :
    (((Finset.range (P.C.nF 10)).filter (fun i => P.Exc i)).card : ℝ) ≤ 2 ^ 140 * P.K := by
  classical
  have hK := P.K_ge
  set b := P.C.nF 10
  -- 小 S 的下标都 < 2^{18}K
  have hsmall : ∀ i ∈ Finset.range b, (P.Sval i : ℝ) < 2 ^ 100 * P.K → i < 2 ^ 18 * P.K := by
    intro i hi hlt
    rw [Finset.mem_range] at hi
    by_contra hcon; rw [not_lt] at hcon
    have hi1 : 1 ≤ i := by have := P.hK; have : 0 < 2 ^ 18 * P.K := (by positivity); omega
    have h := P.S_ge_pow hi.le hcon hi1
    have hq : 100 + P.K ≤ i / 4 := by have := P.hK; omega
    have hKp : (P.K : ℝ) < 2 ^ P.K := by exact_mod_cast Nat.lt_two_pow_self
    have : (2 : ℝ) ^ 100 * P.K < 2 ^ (i / 4) := by
      calc (2 : ℝ) ^ 100 * P.K < 2 ^ 100 * 2 ^ P.K := by
            apply mul_lt_mul_of_pos_left hKp (by positivity)
        _ = 2 ^ (100 + P.K) := by rw [pow_add]
        _ ≤ 2 ^ (i / 4) := pow_le_pow_right₀ (by norm_num) hq
    linarith
  -- 拆成两部分
  have hsplit : (Finset.range b).filter (fun i => P.Exc i) ⊆
      (Finset.range (2 ^ 18 * P.K)) ∪ (Finset.range b).filter
        (fun i => (2 : ℝ) ^ 100 * P.K ≤ P.Sval i ∧
          (1 / 2 : ℝ) ^ 100 < |(P.C.l 10 (P.gate i) : ℝ) / P.Sval i - 1|) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases h : (P.Sval i : ℝ) < 2 ^ 100 * P.K
    · exact Or.inl (hsmall i hi.1 h)
    · rw [not_lt] at h
      exact Or.inr ⟨hi.1, h, hi.2.resolve_left (not_lt.mpr h)⟩
  have hc := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  set T := (Finset.range b).filter
        (fun i => (2 : ℝ) ^ 100 * P.K ≤ P.Sval i ∧
          (1 / 2 : ℝ) ^ 100 < |(P.C.l 10 (P.gate i) : ℝ) / P.Sval i - 1|) with hT
  -- T 的大小由 Σ|x| 控制
  have habs : ∑ i ∈ Finset.range b, |P.xval i| ≤ 2 ^ 27 * P.K := by
    have e : ∀ i, |P.xval i| = 2 * max (P.xval i) 0 - P.xval i := by
      intro i
      rcases le_or_gt 0 (P.xval i) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_neg h, max_eq_right h.le]; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have := P.sum_pos_part_le
    have := P.sum_xval_ge
    nlinarith
  have hT1 : (T.card : ℝ) * (1 / 2) ^ 102 ≤ ∑ i ∈ Finset.range b, |P.xval i| := by
    calc (T.card : ℝ) * (1 / 2) ^ 102 = ∑ i ∈ T, (1 / 2 : ℝ) ^ 102 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, |P.xval i| := by
          apply Finset.sum_le_sum
          intro i hi
          rw [hT, Finset.mem_filter, Finset.mem_range] at hi
          exact P.abs_xval_ge hi.1 hi.2.1 hi.2.2
      _ ≤ ∑ i ∈ Finset.range b, |P.xval i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => abs_nonneg _)
  have hT2 : (T.card : ℝ) ≤ 2 ^ 129 * P.K := by
    have : (T.card : ℝ) * (1 / 2) ^ 102 ≤ 2 ^ 27 * P.K := le_trans hT1 habs
    have e : (2 : ℝ) ^ 129 * P.K = 2 ^ 27 * P.K * 2 ^ 102 := by ring
    rw [e]
    have h2 : (T.card : ℝ) = T.card * (1 / 2) ^ 102 * 2 ^ 102 := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hc' : (((Finset.range b).filter (fun i => P.Exc i)).card : ℝ) ≤
      (2 ^ 18 * P.K : ℕ) + T.card := by exact_mod_cast hc
  push_cast at hc'
  nlinarith

end Scholz.Setting
