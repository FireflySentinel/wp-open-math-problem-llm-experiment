module

public import Scholz.S2_4.Sec3y

@[expose] public section

/-!
# 3.3（续）：R_m 为二次幂时向后推一步

step_pow：好位置 m，m−1、m、m+1 都非例外，R_m 为二次幂，则
Lf·Rf = 1（无相互作用），R_m = 2^{−w_m}，R_{m+1} = R_m^2。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- 相邻两个非例外下标：19 l_j ≤ 10 l_{j+1}。 -/
lemma l_growth {j : ℕ} (hj : j + 1 < P.C.nF 10) (h0 : ¬ P.Exc j) (h1 : ¬ P.Exc (j + 1)) :
    19 * (P.C.l 10 (P.gate j) : ℝ) ≤ 10 * P.C.l 10 (P.gate (j + 1)) := by
  obtain ⟨a1, a2⟩ := P.t_bounds h0
  obtain ⟨b1, b2⟩ := P.t_bounds h1
  have hS := P.Sval_succ (i := j) (by omega)
  have hSr : (P.Sval (j + 1) : ℝ) = P.Sval j + P.C.l 10 (P.gate j) + 1 := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ P.Sval j := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ P.C.l 10 (P.gate j) := Nat.cast_nonneg _
  norm_num at a1 a2 b1 b2
  linarith

/-- 非例外下标的跨度很大：2^{99} K ≤ l_j。 -/
lemma l_large {j : ℕ} (h : ¬ P.Exc j) : (2 : ℝ) ^ 99 * P.K ≤ P.C.l 10 (P.gate j) := by
  obtain ⟨a1, -⟩ := P.t_bounds h
  have hS := (P.nonexc_bounds h).1
  have hK : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  norm_num at a1 hS ⊢
  linarith

/-- (6) 中的对数因子 ≤ 2^{l/8}。 -/
lemma F_le_l {j : ℕ} (h : (2 : ℝ) ^ 90 * P.K ≤ P.C.l 10 (P.gate j)) :
    (2 ^ 18 * P.K + 4 * Real.logb 2 (P.C.l 10 (P.gate j) + 2 ^ 17 * P.K) + 9 : ℝ) ≤
      2 ^ (P.C.l 10 (P.gate j) / 8) := by
  have hK := P.K_ge
  have hy : (0 : ℝ) < P.C.l 10 (P.gate j) + 2 ^ 17 * P.K := by positivity
  have hlog := logb_le_two_mul _ hy
  have hF : (2 ^ 18 * P.K + 4 * Real.logb 2 (P.C.l 10 (P.gate j) + 2 ^ 17 * P.K) + 9 : ℝ) ≤
      2 ^ 25 * P.C.l 10 (P.gate j) := by nlinarith
  set l := P.C.l 10 (P.gate j) with hl
  have hl110 : (2 : ℝ) ^ 110 ≤ l := by
    calc (2 : ℝ) ^ 110 = (2 : ℝ) ^ 90 * (2 : ℝ) ^ 20 := by norm_num
      _ ≤ (2 : ℝ) ^ 90 * (P.K : ℝ) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ (l : ℝ) := h
  have hl110n : 2 ^ 110 ≤ l := by exact_mod_cast hl110
  set k := l / 8 with hk
  have hk128 : 128 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by norm_num)]
    calc 128 * 8 ≤ 2 ^ 110 := by norm_num
      _ ≤ l := hl110n
  have hlt := Nat.lt_mul_div_succ l (show 0 < 8 by norm_num)
  rw [← hk] at hlt
  have hnat : 2 ^ 25 * l ≤ 2 ^ k := by
    calc 2 ^ 25 * l ≤ 2 ^ 25 * (8 * (k + 1)) := Nat.mul_le_mul_left _ hlt.le
      _ ≤ 2 ^ 87 * (k + 1) := by
          rw [← mul_assoc]; apply Nat.mul_le_mul_right; norm_num
      _ ≤ 2 ^ k := lin_le_pow hk128
  have : (2 : ℝ) ^ 25 * l ≤ 2 ^ k := by exact_mod_cast hnat
  linarith

/-- R_{m+1} ≤ (1/2)^{l_m + 5}（m、m+1 非例外）。 -/
lemma R_next_small {m : ℕ} (hm : m + 1 < P.C.nF 10) (h1 : ¬ P.Exc m) (h2 : ¬ P.Exc (m + 1)) :
    P.Rval (m + 1) ≤ (1 / 2 : ℝ) ^ (P.C.l 10 (P.gate m) + 5) := by
  have h6 := P.R_le_six hm
  have hg := P.l_growth hm h1 h2
  have hL1 := P.l_large h1
  have hL2 := P.l_large h2
  have hK := P.K_ge
  have hF := P.F_le_l (j := m + 1) (by
    have : (2 : ℝ) ^ 90 * P.K ≤ 2 ^ 99 * P.K :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith)
  set l := P.C.l 10 (P.gate m) with hl
  set l' := P.C.l 10 (P.gate (m + 1)) with hl'
  have hexp : 2 ^ 15 * P.K + l' / 8 + (l + 5) ≤ l' := by
    have hd : ((l' / 8 : ℕ) : ℝ) ≤ (l' : ℝ) / 8 := Nat.cast_div_le
    have : ((2 ^ 15 * P.K + l' / 8 + (l + 5) : ℕ) : ℝ) ≤ (l' : ℝ) := by
      push_cast
      norm_num at hL1 hd ⊢
      linarith
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ (2 ^ 15 * P.K + l' / 8 + (l + 5)) ≤ 2 ^ l' :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hF0 : (0 : ℝ) ≤ 2 ^ 18 * P.K + 4 * Real.logb 2 (l' + 2 ^ 17 * P.K) + 9 := by
    have : (0 : ℝ) ≤ Real.logb 2 (l' + 2 ^ 17 * P.K) := by
      apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ 2 ^ 17 * P.K := by nlinarith
      have : (0 : ℝ) ≤ l' := Nat.cast_nonneg _
      linarith
    positivity
  calc P.Rval (m + 1)
      ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ l' *
          (2 ^ 18 * P.K + 4 * Real.logb 2 (l' + 2 ^ 17 * P.K) + 9) := h6
    _ ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ l' * 2 ^ (l' / 8) := by gcongr
    _ = 2 ^ (2 ^ 15 * P.K + l' / 8 + (l + 5)) * (1 / 2) ^ l' * (1 / 2) ^ (l + 5) := by
        rw [pow_add, pow_add]
        have : (2 : ℝ) ^ (l + 5) * (1 / 2) ^ (l + 5) = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ l' * 2 ^ (l' / 8)
            = (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ l' * 2 ^ (l' / 8) *
                ((2 : ℝ) ^ (l + 5) * (1 / 2) ^ (l + 5)) := by rw [this, mul_one]
          _ = _ := by ring
    _ ≤ 2 ^ l' * (1 / 2) ^ l' * (1 / 2) ^ (l + 5) := by gcongr
    _ = (1 / 2) ^ (l + 5) := by rw [← mul_pow]; norm_num

/-- R 的递推：R_{m+1} = R_m + R_m x L − x L。 -/
lemma R_succ_rel {m : ℕ} (hG : P.Good m) :
    P.Rval (m + 1) = P.Rval m + P.Rval m * ((1 / 2 : ℝ) ^ P.wexp m * (P.Lf m * P.Rf m)) -
      (1 / 2 : ℝ) ^ P.wexp m * (P.Lf m * P.Rf m) := by
  obtain ⟨hi, hg, he, -⟩ := hG
  have hq := P.Q_nine hi hg he
  unfold Rval
  rw [hq]
  have hN : (2 : ℝ) ^ P.n ≠ 0 := by positivity
  field_simp
  ring

/-- 一步：R_m 为二次幂 ⇒ 乘子精确且 R_{m+1} = R_m^2。 -/
theorem step_pow {m : ℕ} (hG : P.Good m) (hm1 : 1 ≤ m) (hm : m + 1 < P.C.nF 10)
    (h0 : ¬ P.Exc (m - 1)) (h1 : ¬ P.Exc m) (h2 : ¬ P.Exc (m + 1)) {e : ℕ}
    (hR : P.Rval m = (1 / 2 : ℝ) ^ e) :
    P.Lf m * P.Rf m = 1 ∧ P.Rval m = (1 / 2 : ℝ) ^ P.wexp m ∧
      P.Rval (m + 1) = ((1 / 2 : ℝ) ^ P.wexp m) ^ 2 := by
  have hrel := P.R_succ_rel hG
  obtain ⟨Lge, hc⟩ := P.eta_cases hG
  have Lle := P.Lr_le hG
  have hR' := P.R_next_small hm h1 h2
  have hR'pos : 0 < P.Rval (m + 1) := lt_of_lt_of_le (by positivity) (P.R_ge (i := m + 1) hm.le)
  have hlL := P.l_large h1
  have hK := P.K_ge
  have hl8 : (8 : ℝ) ≤ P.C.l 10 (P.gate m) := by
    have : (8 : ℝ) ≤ 2 ^ 99 * 2 ^ 20 := by norm_num
    have : (2 : ℝ) ^ 99 * 2 ^ 20 ≤ 2 ^ 99 * P.K := mul_le_mul_of_nonneg_left hK (by positivity)
    linarith
  -- w ∈ {l, l+1}
  have he1 := hG.2.2.1
  have he2 := P.epsv_le_two (P.gate m)
  have hw1 : P.C.l 10 (P.gate m) ≤ P.wexp m := by unfold wexp; omega
  have hw2 : P.wexp m ≤ P.C.l 10 (P.gate m) + 1 := by unfold wexp; omega
  obtain ⟨L, hL⟩ : ∃ L, L = P.Lf m * P.Rf m := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 / 2) ^ P.wexp m := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = P.Rval m := ⟨_, rfl⟩
  obtain ⟨R', hR'd⟩ : ∃ R', R' = P.Rval (m + 1) := ⟨_, rfl⟩
  rw [← hL] at hrel Lge hc Lle ⊢
  rw [← hx] at hrel ⊢
  rw [← hRd] at hrel hR ⊢
  rw [← hR'd] at hrel hR' hR'pos ⊢
  set l := P.C.l 10 (P.gate m) with hl
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxl : x ≤ (1 / 2) ^ l := by rw [hx]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw1
  have hxl1 : (1 / 2 : ℝ) ^ (l + 1) ≤ x := by
    rw [hx]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw2
  have hl3 : (1 / 2 : ℝ) ^ l ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ l ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by exact_mod_cast (by linarith : (3:ℝ) ≤ l))
      _ = 1 / 8 := by norm_num
  have h5 : (1 / 2 : ℝ) ^ (l + 5) = (1 / 2) ^ (l + 1) / 16 := by ring
  have hRpos : 0 < R := by rw [hR]; positivity
  have hs : (3 : ℝ) * (1 / 2) ^ 21 ≤ 1 / 1000 := by norm_num
  -- R (1 + x L) = R' + x L
  have hmain : R * (1 + x * L) = R' + x * L := by linarith
  have hxL1 : x ≤ x * L := le_mul_of_one_le_right hx0.le Lge
  have hxL2 : x * L ≤ x * (1 + 1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
  -- 比值
  have hlow : 3 / 4 * x < R := by
    have h1' : x < R * (1 + x * L) := by linarith
    have h2' : R * (1 + x * L) ≤ R * (4 / 3) := mul_le_mul_of_nonneg_left (by linarith) hRpos.le
    linarith
  have hhigh : R < 5 / 4 * x := by
    have h1' : R ≤ R * (1 + x * L) := le_mul_of_one_le_right hRpos.le (by nlinarith)
    linarith
  have hew : e = P.wexp m := half_pow_eq_of_ratio (by rw [← hR, ← hx]; exact hlow)
    (by rw [← hR, ← hx]; exact hhigh)
  have hRx : R = x := by rw [hR, hew, hx]
  -- L ≤ 1 + 2x
  have hL1 : L - 1 ≤ 2 * x := by
    rw [hRx] at hmain
    have : x * L * (1 - x) ≤ x * 1 := by nlinarith
    have hLx : L * (1 - x) ≤ 1 := by
      have := le_of_mul_le_mul_left (by linarith : x * (L * (1 - x)) ≤ x * 1) hx0
      exact this
    nlinarith
  have hLeq : L = 1 := by
    rcases hc with h | ⟨f, hfI, -, -, lo, -⟩
    · exact h
    · exfalso
      have hm' : m - 1 + 1 = m := by omega
      have hfI' : f ∈ P.Iset (m - 1 + 1) := by rw [hm']; exact hfI
      have hlf := P.l_le_of_mem (i := m - 1) (by omega) hfI'
      have hgr := P.l_growth (j := m - 1) (by omega) h0 (by rw [hm']; exact h1)
      rw [hm'] at hgr
      have hlf4 : P.C.l 10 f + 4 ≤ l := by
        have : ((P.C.l 10 f + 4 : ℕ) : ℝ) ≤ l := by
          have : (P.C.l 10 f : ℝ) ≤ P.C.l 10 (P.gate (m - 1)) := by exact_mod_cast hlf
          push_cast; linarith
        exact_mod_cast this
      have hp : (1 / 2 : ℝ) ^ l ≤ (1 / 2) ^ (P.C.l 10 f + 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlf4
      have e4 : (1 / 2 : ℝ) ^ (P.C.l 10 f + 4) = (1 / 2) ^ (P.C.l 10 f + 2) / 4 := by ring
      have hpos : (0 : ℝ) < (1 / 2) ^ (P.C.l 10 f + 2) := by positivity
      linarith
  refine ⟨hLeq, hRx, ?_⟩
  rw [hLeq, hRx] at hmain
  nlinarith

end Scholz.Setting
