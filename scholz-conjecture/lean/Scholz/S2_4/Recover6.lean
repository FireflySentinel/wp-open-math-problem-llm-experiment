module

public import Scholz.S2_4.Recover

@[expose] public section

/-!
# 2.3 节：(6)

i < b，t = l(gate i)（正文的 l_{i+1}）：
* R_i ≤ 2^{2^{15}K} (1/2)^t (2^{18}K + 4 log₂(t + 2^{17}K) + 9)；
* t ≤ S_i + 2^{19}K + 8 log₂(S_i + 2)。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

lemma sv_div_bv_le {j : ℕ} (hj : j ∈ P.C.Fset 10) :
    (P.C.sv j : ℝ) / P.C.bv j ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ P.C.l 10 j := by
  obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp hj
  have hs : (0 : ℝ) < P.C.sv j := by exact_mod_cast P.C.sv_pos h0 hN
  have hb : (0 : ℝ) < P.C.bv j := by exact_mod_cast P.C.bv_pos h0 hN
  have hg := P.abs_l_sub_g hj
  rw [abs_le] at hg
  have hrp : (2 : ℝ) ^ P.C.g j = (P.C.bv j : ℝ) / P.C.sv j := by
    unfold Chain.g; exact Real.rpow_logb (by norm_num) (by norm_num) (div_pos hb hs)
  have e1 : (P.C.sv j : ℝ) / P.C.bv j = (2 : ℝ) ^ (-P.C.g j) := by
    rw [Real.rpow_neg (by norm_num), hrp, inv_div]
  have e2 : (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ P.C.l 10 j =
      (2 : ℝ) ^ (((2 ^ 15 * P.K : ℕ) : ℝ) - (P.C.l 10 j : ℝ)) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, one_div_pow]
    ring
  rw [e1, e2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [hg.1, hg.2]

lemma l_le_H {j : ℕ} (hj : j ∈ P.C.Fset 10) : P.C.l 10 j ≤ P.C.H 10 := by
  obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp hj
  unfold Chain.l Chain.H
  have := P.C.h_mono 10 hN
  omega

/-- Σ_{j ∈ F∖I_i} (1/2)^{l_j} ≤ (1/2)^t (2^{18}K + 4 log₂(t + 2^{17}K) + 8)。 -/
lemma sum_half_pow_le {i : ℕ} (hi : i < P.C.nF 10) :
    ∑ j ∈ P.C.Fset 10 \ P.Iset i, (1 / 2 : ℝ) ^ P.C.l 10 j ≤
      (1 / 2 : ℝ) ^ P.C.l 10 (P.gate i) *
        (2 ^ 18 * P.K + 4 * Real.logb 2 (P.C.l 10 (P.gate i) + 2 ^ 17 * P.K) + 8) := by
  classical
  set t := P.C.l 10 (P.gate i) with ht
  set M : ℝ := 2 ^ 17 * P.K with hM
  have hK := P.K_ge
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; nlinarith
  have hmaps : ∀ j ∈ P.C.Fset 10 \ P.Iset i, P.C.l 10 j - t ∈ Finset.range (P.C.H 10 + 1) := by
    intro j hj
    have := P.l_le_H (Finset.mem_sdiff.mp hj).1
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ a ∈ Finset.range (P.C.H 10 + 1),
      ∑ j ∈ (P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a), (1 / 2 : ℝ) ^ P.C.l 10 j
        ≤ (1 / 2 : ℝ) ^ t * ((1 / 2 : ℝ) ^ a * (M + 2 * Real.logb 2 (t + M) + 4 * a)) := by
    intro a _
    have hl : ∀ j ∈ (P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a),
        P.C.l 10 j = t + a := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_sdiff] at hj
      have := P.l_ge_of_not_mem hi hj.1.1 hj.1.2
      omega
    rw [Finset.sum_congr rfl (fun j hj => by rw [hl j hj]), Finset.sum_const, nsmul_eq_mul]
    -- 个数 ≤ (4) 的界
    have hsub : (P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a) ⊆
        (P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ (t + a : ℕ)) := by
      intro j hj
      have := hl j hj
      rw [Finset.mem_filter, Finset.mem_sdiff] at hj
      rw [Finset.mem_filter]
      exact ⟨hj.1.1, by rw [this]⟩
    have hc := Finset.card_le_card hsub
    have h4 := P.count_l_le ((t + a : ℕ) : ℝ) (Nat.cast_nonneg _)
    have hc' : (((P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a)).card : ℝ) ≤
        M + 2 * Real.logb 2 ((t + a : ℕ) + M) := by
      have : (((P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a)).card : ℝ) ≤
          (((P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ (t + a : ℕ))).card : ℝ) := by
        exact_mod_cast hc
      rw [hM]; linarith
    -- log₂(t + a + M) ≤ log₂(t + M) + 2a
    have hlog : Real.logb 2 ((t + a : ℕ) + M) ≤ Real.logb 2 (t + M) + 2 * a := by
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have h1 : ((t + a : ℕ) : ℝ) + M ≤ (t + M) * (1 + a) := by push_cast; nlinarith
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
      rw [Real.logb_mul (by positivity) (by positivity)] at h2
      have h3 := logb_one_add_le_two_mul (a : ℝ) ha0
      linarith
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (t + a) := by positivity
    rw [pow_add]
    have : (((P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a)).card : ℝ) ≤
        M + 2 * Real.logb 2 (t + M) + 4 * a := by linarith
    have hpa : (0 : ℝ) ≤ (1 / 2) ^ t * (1 / 2) ^ a := by positivity
    calc (((P.C.Fset 10 \ P.Iset i).filter (fun j => P.C.l 10 j - t = a)).card : ℝ) *
          ((1 / 2) ^ t * (1 / 2) ^ a)
        ≤ (M + 2 * Real.logb 2 (t + M) + 4 * a) * ((1 / 2) ^ t * (1 / 2) ^ a) :=
          mul_le_mul_of_nonneg_right this hpa
      _ = _ := by ring
  refine le_trans (Finset.sum_le_sum hfib) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g1 := geom_sum_le 0 (P.C.H 10 + 1)
  have g2 := geom_sum_mul_le 0 (P.C.H 10 + 1)
  simp only [zero_add, Nat.Ico_zero_eq_range, pow_zero, Nat.cast_zero, mul_one] at g1 g2
  have e : ∑ a ∈ Finset.range (P.C.H 10 + 1),
      ((1 / 2 : ℝ) ^ a * (M + 2 * Real.logb 2 (t + M) + 4 * a)) =
      (M + 2 * Real.logb 2 (t + M)) * ∑ a ∈ Finset.range (P.C.H 10 + 1), (1 / 2 : ℝ) ^ a +
        4 * ∑ a ∈ Finset.range (P.C.H 10 + 1), (a : ℝ) * (1 / 2 : ℝ) ^ a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [e]
  have hlogtM : 0 ≤ Real.logb 2 (t + M) := by
    apply Real.logb_nonneg (by norm_num); have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith
  have hM0 : 0 ≤ M + 2 * Real.logb 2 (t + M) := by linarith
  have := mul_le_mul_of_nonneg_left g1 hM0
  rw [hM] at this ⊢
  nlinarith

/-- (6) 第一式。 -/
theorem R_le_six {i : ℕ} (hi : i < P.C.nF 10) :
    P.Rval i ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2 : ℝ) ^ P.C.l 10 (P.gate i) *
      (2 ^ 18 * P.K + 4 * Real.logb 2 (P.C.l 10 (P.gate i) + 2 ^ 17 * P.K) + 9) := by
  set t := P.C.l 10 (P.gate i)
  set E : ℝ := (2 : ℝ) ^ (2 ^ 15 * P.K)
  have h5 := P.R_le hi.le
  have hsum : ∑ j ∈ P.C.Fset 10 \ P.Iset i, (P.C.sv j : ℝ) / P.C.bv j ≤
      E * ∑ j ∈ P.C.Fset 10 \ P.Iset i, (1 / 2 : ℝ) ^ P.C.l 10 j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => P.sv_div_bv_le (Finset.mem_sdiff.mp hj).1)
  have hs := P.sum_half_pow_le hi
  have hE0 : (0 : ℝ) ≤ E := by positivity
  -- (1/2)^n ≤ E (1/2)^t
  have hn : (1 / 2 : ℝ) ^ P.n ≤ E * (1 / 2) ^ t := by
    have htH := P.l_le_H (P.gate_mem hi)
    have hHn := P.H_le_n
    have htn : t ≤ P.n + 2 ^ 15 * P.K := by
      have : (P.C.H 10 : ℝ) ≤ P.n + 2 ^ 15 * P.K := hHn
      have : P.C.H 10 ≤ P.n + 2 ^ 15 * P.K := by exact_mod_cast this
      omega
    have : (1 / 2 : ℝ) ^ (P.n + 2 ^ 15 * P.K) ≤ (1 / 2) ^ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) htn
    rw [pow_add] at this
    have e : E * (1 / 2 : ℝ) ^ (2 ^ 15 * P.K) = 1 := by
      simp only [E, one_div_pow]; field_simp
    calc (1 / 2 : ℝ) ^ P.n = (1 / 2) ^ P.n * (E * (1 / 2) ^ (2 ^ 15 * P.K)) := by rw [e, mul_one]
      _ = E * ((1 / 2) ^ P.n * (1 / 2) ^ (2 ^ 15 * P.K)) := by ring
      _ ≤ E * (1 / 2) ^ t := mul_le_mul_of_nonneg_left this hE0
  have hEt : (0 : ℝ) ≤ E * (1 / 2) ^ t := by positivity
  have := mul_le_mul_of_nonneg_left hs hE0
  nlinarith

/-- (6) 第二式：t ≤ S_i + 2^{19}K + 8 log₂(S_i + 2)。 -/
theorem l_le_S {i : ℕ} (hi : i < P.C.nF 10) :
    (P.C.l 10 (P.gate i) : ℝ) ≤ P.Sval i + 2 ^ 19 * P.K + 8 * Real.logb 2 (P.Sval i + 2) := by
  set t : ℕ := P.C.l 10 (P.gate i) with ht
  set S : ℕ := P.Sval i with hS
  set Q : ℝ := 2 ^ 18 * P.K + 4 * Real.logb 2 ((t : ℝ) + 2 ^ 17 * P.K) + 9 with hQ
  have hK := P.K_ge
  have hS20 : (2 : ℝ) ^ 20 * P.K ≤ S := by exact_mod_cast P.Sval_ge i
  have hlogt : 0 ≤ Real.logb 2 ((t : ℝ) + 2 ^ 17 * P.K) := by
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; nlinarith
  have hQ0 : 0 < Q := by rw [hQ]; nlinarith
  have h1 := P.R_ge hi.le
  have h2 := P.R_le_six hi
  -- 2^t ≤ 2^{S+E} Q
  have h3 : (1 / 2 : ℝ) ^ S ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ t * Q := le_trans h1 h2
  have h4 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (S + 2 ^ 15 * P.K) * Q := by
    rw [one_div_pow, one_div_pow] at h3
    rw [div_le_iff₀ (by positivity)] at h3
    have e : (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2 ^ t) * Q * 2 ^ S * 2 ^ t =
        (2 : ℝ) ^ (S + 2 ^ 15 * P.K) * Q := by
      rw [pow_add]; field_simp
    have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 ^ t by positivity)
    rw [one_mul, e] at this
    exact this
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
  rw [Real.logb_pow, Real.logb_mul (by positivity) hQ0.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at h5
  push_cast at h5
  -- h5 : t ≤ S + 2^15 K + log₂ Q
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  -- 先证 t ≤ 4S
  have ht4 : (t : ℝ) ≤ 4 * S := by
    by_contra hcon
    rw [not_le] at hcon
    have hl1 := logb_le_shift ((t : ℝ) + 2 ^ 17 * P.K) (by nlinarith) 10
    have hQt : Q ≤ (t : ℝ) / 4 := by
      rw [hQ]; push_cast at hl1; nlinarith
    have hl2 := logb_le_shift Q hQ0 3
    push_cast at hl2
    nlinarith
  -- 再代回
  have hlog5 : Real.logb 2 ((t : ℝ) + 2 ^ 17 * P.K) ≤ 3 + Real.logb 2 ((S : ℝ) + 2) := by
    have h6 : (t : ℝ) + 2 ^ 17 * P.K ≤ 2 ^ 3 * ((S : ℝ) + 2) := by nlinarith
    have h7 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by nlinarith) h6
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h7
    push_cast at h7; linarith
  have hl3 := logb_le_shift Q hQ0 20
  have hlogS : 0 ≤ Real.logb 2 ((S : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num); linarith
  push_cast at hl3
  have hQle : Q ≤ 2 ^ 18 * P.K + 21 + 4 * Real.logb 2 ((S : ℝ) + 2) := by rw [hQ]; linarith
  linarith

end Scholz.Setting
