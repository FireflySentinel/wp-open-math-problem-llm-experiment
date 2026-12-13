module

public import Scholz.S2_4.Heights

@[expose] public section

/-!
# 2.2 节 (4)

对实数 x ≥ 0：#{j ∈ F(10) : l_j ≤ x} ≤ 2^{17} K + 2 log₂(x + 2^{17} K)。
证明：这些门的 g_j < z' := ⌈x⌉ + 2^{15}K + 11，故个数不超过 b(10) − b(z')，
再用 b(10) ≤ c + K + J(10) 与 c < b(z') + log₂((2z'+4) m_B(z') + 1)。
-/

namespace Scholz

open Finset

namespace Setting

variable (P : Setting)

theorem count_l_le (x : ℝ) (hx : 0 ≤ x) :
    ((((P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ x)).card : ℕ) : ℝ) ≤
      2 ^ 17 * P.K + 2 * Real.logb 2 (x + 2 ^ 17 * P.K) := by
  classical
  have hK := P.K_ge
  set z' : ℕ := ⌈x⌉₊ + 2 ^ 15 * P.K + 11 with hz'
  have hz'10 : 10 ≤ z' := by omega
  have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hz'r : (z' : ℝ) = (⌈x⌉₊ : ℝ) + 2 ^ 15 * P.K + 11 := by rw [hz']; push_cast; ring
  have hceil2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  -- A ⊆ F(10) \ F(z')
  have hsub : (P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ x) ⊆
      P.C.Fset 10 \ P.C.Fset z' := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_sdiff]
    refine ⟨hj.1, fun hjz => ?_⟩
    have h1 := ((P.C.mem_Fset).mp hjz).2
    have h2 := P.abs_l_sub_g hj.1
    rw [abs_le] at h2
    linarith [h2.1, h2.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (P.C.Fset_anti hz'10)] at hcard
  have hcard' : (((P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ x)).card : ℝ) ≤
      (P.C.nF 10 : ℝ) - P.C.nF z' := by
    have hle : P.C.nF z' ≤ P.C.nF 10 := Finset.card_le_card (P.C.Fset_anti hz'10)
    have : (((P.C.Fset 10).filter (fun j => (P.C.l 10 j : ℝ) ≤ x)).card : ℝ) ≤
        ((P.C.nF 10 - P.C.nF z' : ℕ) : ℝ) := by exact_mod_cast hcard
    rwa [Nat.cast_sub hle] at this
  -- b(10) 的上界与 b(z') 的下界
  have hb10 := P.nF_le 10
  have hJ10 := P.J_le' 10 le_rfl
  have hD10 := P.C.Dsum_nonneg 10
  have hcz := P.c_lt z' (by omega)
  have hBz := P.nB_le' z' hz'10
  set Y : ℝ := x + 2 ^ 17 * P.K with hY
  have hY1 : (1 : ℝ) ≤ Y := by rw [hY]; nlinarith
  have hzY : (P.K : ℝ) + z' + 20 ≤ Y := by rw [hz'r, hY]; nlinarith
  have hzY2 : 2 * (z' : ℝ) + 4 ≤ 2 * Y := by rw [hz'r, hY]; nlinarith
  have hB0 : (0 : ℝ) ≤ P.C.nB z' := Nat.cast_nonneg _
  have hz0 : (0 : ℝ) ≤ z' := Nat.cast_nonneg _
  have hX : (2 * (z' : ℝ) + 4) * P.C.nB z' + 1 ≤ 2 ^ 8 * Y ^ 2 := by
    have h1 : (P.C.nB z' : ℝ) ≤ 2 ^ 6 * Y := by nlinarith
    have h2 : (2 * (z' : ℝ) + 4) * P.C.nB z' ≤ (2 * Y) * (2 ^ 6 * Y) := by
      apply mul_le_mul hzY2 h1 hB0 (by nlinarith)
    nlinarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hX
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast at hlog hcz
  have hK0 : (0 : ℝ) ≤ P.K := by positivity
  nlinarith

end Setting

end Scholz
