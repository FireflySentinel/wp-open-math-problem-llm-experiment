import SpherePack.ParamsX
import SpherePack.MainAux

/-!
# Auxiliary lemmas for MainX.lean (asymptotic inequalities in `d` and the final estimate)
-/

open Module Real Filter
noncomputable section
namespace SpherePack
namespace X
namespace MainXAux

lemma Cstar_pos : 0 < Cstar := by unfold Cstar; positivity

/-- `Ξ(H) = 1 - (76/273) log H/H + (32/91) log log H/H + C₂/H` -/
def Xi (C₂ H : ℝ) : ℝ :=
  1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H + C₂ / H

/-- the exponent `C_* T^{2/3} H^{1/3} Ξ(H)`, `H = log T` -/
def expo (C₂ T : ℝ) : ℝ :=
  Cstar * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3) * Xi C₂ (Real.log T)

lemma log_le_half {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h1 : y ≤ Real.exp (y / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ y / 2)
    nlinarith [sq_nonneg (y - 2)]
  calc Real.log y ≤ Real.log (Real.exp (y / 2)) := Real.log_le_log hy h1
    _ = y / 2 := Real.log_exp _

lemma one_le_log_of_exp_le {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hx

lemma eventually_Xi_le_two (C₂ : ℝ) : ∀ᶠ H : ℝ in atTop, Xi C₂ H ≤ 2 := by
  filter_upwards [eventually_ge_atTop (max (Real.exp 1) (2 * |C₂| + 1))] with H hH
  have hHe : Real.exp 1 ≤ H := le_of_max_le_left hH
  have hHC : 2 * |C₂| + 1 ≤ H := le_of_max_le_right hH
  have hH0 : 0 < H := lt_of_lt_of_le (Real.exp_pos 1) hHe
  have hlogH : 1 ≤ Real.log H := one_le_log_of_exp_le hHe
  have hll : Real.log (Real.log H) ≤ Real.log H - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlH : Real.log H ≤ H - 1 := Real.log_le_sub_one_of_pos hH0
  unfold Xi
  have t1 : 0 ≤ 76 / 273 * Real.log H / H :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith)) hH0.le
  have t2 : 32 / 91 * Real.log (Real.log H) / H ≤ 32 / 91 := by
    rw [div_le_iff₀ hH0]
    linarith
  have t3 : C₂ / H ≤ 1 / 2 := by
    rw [div_le_iff₀ hH0]
    linarith [le_abs_self C₂]
  linarith

lemma eventually_Xi_le_one (C₂ : ℝ) : ∀ᶠ H : ℝ in atTop, Xi C₂ H ≤ 1 := by
  filter_upwards [eventually_ge_atTop (Real.exp (10 * |C₂| + 1))] with H hH
  have hH0 : 0 < H := lt_of_lt_of_le (Real.exp_pos _) hH
  have hy : 10 * |C₂| + 1 ≤ Real.log H := by
    rw [← Real.log_exp (10 * |C₂| + 1)]
    exact Real.log_le_log (Real.exp_pos _) hH
  have hy0 : 0 < Real.log H := by linarith [abs_nonneg C₂]
  have hly := log_le_half hy0
  have key : 32 / 91 * Real.log (Real.log H) + C₂ ≤ 76 / 273 * Real.log H := by
    linarith [le_abs_self C₂, abs_nonneg C₂]
  unfold Xi
  have h2 : 32 / 91 * Real.log (Real.log H) / H + C₂ / H ≤ 76 / 273 * Real.log H / H := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right key hH0.le
  linarith

lemma eventually_Z : ∀ᶠ T : ℝ in atTop,
    Real.log 4 + 9 ≤ Cstar * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3) * (1 / Real.log T) := by
  have hK0 : 0 < Real.log 4 + 9 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).def
    (div_pos Cstar_pos hK0)
  filter_upwards [ho, eventually_ge_atTop (Real.exp 1)] with T hT hTe
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  have hl1 : 1 ≤ Real.log T := one_le_log_of_exp_le hTe
  have hA0 : 0 ≤ T ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hT0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hA0] at hT
  have hs : 1 ≤ Real.log T ^ ((1 : ℝ) / 3) := Real.one_le_rpow hl1 (by norm_num)
  have hKne : Real.log 4 + 9 ≠ 0 := hK0.ne'
  have h1 : Real.log T * (Real.log 4 + 9) ≤ Cstar * T ^ ((2 : ℝ) / 3) := by
    have := mul_le_mul_of_nonneg_right hT hK0.le
    calc Real.log T * (Real.log 4 + 9)
        ≤ Cstar / (Real.log 4 + 9) * T ^ ((2 : ℝ) / 3) * (Real.log 4 + 9) := this
      _ = Cstar * T ^ ((2 : ℝ) / 3) := by field_simp
  rw [mul_one_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.log T ^ ((1 : ℝ) / 3)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log T) hK0.le)
      (by linarith : (0 : ℝ) ≤ Real.log T ^ ((1 : ℝ) / 3) - 1)]

lemma tendsto_log_nat : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_loglog_nat : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

/-- the asymptotic facts used in `main_explicit` -/
lemma eventually_main (C₂ : ℝ) : ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧
    4 * (d : ℝ) ^ ((19 : ℝ) / 10) ≤ (d : ℝ) ^ 2 * Real.exp (-(expo C₂ (Real.log d))) ∧
    Real.log 4 + 9 ≤ Cstar * Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) *
      (1 / Real.log (Real.log d)) := by
  have hX := tendsto_loglog_nat.eventually (eventually_Xi_le_two C₂)
  have hZ := tendsto_log_nat.eventually eventually_Z
  have hT1 := tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ))
  have hm := eventually_m_bound (2 * Cstar) (by have := Cstar_pos; positivity)
  filter_upwards [hX, hZ, hT1, hm, eventually_ge_atTop 1] with d hXd hZd hT1d hmd hd1
  refine ⟨hd1, ?_, hZd⟩
  have hl1 : 1 ≤ Real.log d := hT1d
  have hll : 0 ≤ Real.log (Real.log d) := Real.log_nonneg hl1
  have hab : 0 ≤ Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hll _)
  have hexpo : expo C₂ (Real.log d) ≤
      2 * Cstar * (Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3)) := by
    unfold expo
    have := mul_le_mul_of_nonneg_left hXd (mul_nonneg Cstar_pos.le hab)
    nlinarith
  calc 4 * (d : ℝ) ^ ((19 : ℝ) / 10)
      ≤ (d : ℝ) ^ 2 * Real.exp (-(2 * Cstar) * Real.log d ^ ((2 : ℝ) / 3) *
          Real.log (Real.log d) ^ ((1 : ℝ) / 3)) := hmd
    _ ≤ (d : ℝ) ^ 2 * Real.exp (-(expo C₂ (Real.log d))) := by
        gcongr
        nlinarith

/-- the asymptotic facts used in `main_explicit_clean` -/
lemma eventually_clean (C₂ : ℝ) : ∀ᶠ d : ℕ in atTop, Xi C₂ (Real.log (Real.log d)) ≤ 1 ∧
    0 ≤ Real.log d ^ ((2 : ℝ) / 3) * Real.log (Real.log d) ^ ((1 : ℝ) / 3) := by
  have hX := tendsto_loglog_nat.eventually (eventually_Xi_le_one C₂)
  have hT1 := tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hX, hT1] with d hXd hT1d
  have hl1 : 1 ≤ Real.log d := hT1d
  have hll : 0 ≤ Real.log (Real.log d) := Real.log_nonneg hl1
  exact ⟨hXd, mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hll _)⟩

/-- the real-arithmetic part of the final estimate -/
lemma final_estimate_X {d : ℕ} {Y Z A M m V K : ℝ} (hZ : Real.log 4 + 9 ≤ Z) (hV : 0 < V)
    (hK : 0 < K) (hM : 0 < M) (hm0 : 0 < m) (hprod : (d : ℝ) ^ 3 * Real.exp (-Y) ≤ A ^ 2 * M)
    (hm : A ^ 2 / 4 ≤ m) (hKle : K ≤ Real.exp 9 * V / (m * M)) :
    (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 * Real.exp (-(Y + Z)) ≤ (1 / 2) ^ d * V / K := by
  have h2d : (2 : ℝ) ^ (-(d : ℝ)) = (1 / 2) ^ d := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hsplit : Real.exp (-(Y + Z)) = Real.exp (-Y) * Real.exp (-Z) := by
    rw [← Real.exp_add]
    ring_nf
  have hZe : Real.exp (-Z) ≤ Real.exp (-(Real.log 4 + 9)) := Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (-(Real.log 4 + 9)) = 1 / (4 * Real.exp 9) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), one_div]
  have hY : (d : ℝ) ^ 3 * Real.exp (-Y) ≤ 4 * m * M := by
    have := mul_le_mul_of_nonneg_right (show A ^ 2 ≤ 4 * m by linarith) hM.le
    linarith
  have hp : (0 : ℝ) < (1 / 2) ^ d := by positivity
  have hmM : 0 < m * M := mul_pos hm0 hM
  have h4mM : 0 < 4 * m * M := mul_pos (mul_pos (by norm_num) hm0) hM
  have hE9 : 0 < Real.exp 9 := Real.exp_pos 9
  calc (2 : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ 3 * Real.exp (-(Y + Z))
      = (1 / 2) ^ d * ((d : ℝ) ^ 3 * Real.exp (-Y)) * Real.exp (-Z) := by
        rw [h2d, hsplit]
        ring
    _ ≤ (1 / 2) ^ d * (4 * m * M) * (1 / (4 * Real.exp 9)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hY hp.le) (hZe.trans he.le) (Real.exp_pos _).le
          (mul_pos hp h4mM).le
    _ = (1 / 2) ^ d * V / (Real.exp 9 * V / (m * M)) := by
        field_simp
    _ ≤ (1 / 2) ^ d * V / K := div_le_div_of_nonneg_left (by positivity) hK hKle

lemma card_Grp (c : Config) [Fintype (Multiplicative c.Grp)] :
    Fintype.card (Multiplicative c.Grp) = c.M := by
  rw [Fintype.card_eq_nat_card,
    show Nat.card (Multiplicative c.Grp) = Nat.card c.Grp from Nat.card_congr Multiplicative.toAdd]
  simp [Config.Grp, Config.M]

end MainXAux
end X
end SpherePack
