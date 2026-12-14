import SpherePack.PrimesX6Aux7
import Mathlib.NumberTheory.Chebyshev

/-!
# Parameter facts from `Good` (§2.1 of the proof with explicit constants)

* `log D_m ≤ 6 m` (Chebyshev);
* the window `L = (2/3) H + (1/3) log H + log log H + O(1)`;
* the counts `T - 11D ≤ n D` and `n (D - E/2) ≤ T - 10 D`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-- `log D_m ≤ 6 m` -/
lemma log_lcmUpTo_le (m : ℕ) : Real.log (lcmUpTo m) ≤ 6 * m := by
  have e : (lcmUpTo m : ℝ) = (Nat.lcmUpto m : ℝ) := rfl
  rw [e, ← Chebyshev.psi_eq_log_lcmUpto]
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp [Chebyshev.psi_zero]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hm1
  have h2 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ m by linarith)
  have h3 : Real.log m ≤ 2 * √(m : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < m by linarith))
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have h4 : 2 * √(m : ℝ) * Real.log m ≤ 4 * m := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ m by linarith)
    have hs0 := Real.sqrt_nonneg (m : ℝ)
    calc 2 * √(m : ℝ) * Real.log m ≤ 2 * √(m : ℝ) * (2 * √(m : ℝ)) := by gcongr
      _ = 4 * (√(m : ℝ)) ^ 2 := by ring
      _ = 4 * m := by rw [hs]
  have h5 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have := (abs_le.1 h1).2
  nlinarith

lemma lcmUpTo_pos (m : ℕ) : 0 < lcmUpTo m := Nat.lcmUpto_pos m

namespace PXc
variable {Pm : PX}

/-- basic facts extracted from `Good` -/
structure GoodFacts (Pm : PX) (d : ℕ) : Prop where
  hT : Pm.T = Real.log d
  hCX : 1 ≤ Pm.CX
  heps0 : 0 < Pm.eps
  heps1 : Pm.eps ≤ 1 / 16
  hn : 1 ≤ Pm.c.n
  hp : ∀ j, Pm.Xw ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ 16 * Pm.Xw ∧ Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w
  hk : ∀ j, Pm.c.k j = Pm.Dh * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊
  hsum1 : Pm.T - 11 * Pm.D ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j
  hsum2 : ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.T - 10 * Pm.D
  hd : d = (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
        Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) + Pm.R0 * Pm.U + Pm.Rm1
  hR : Pm.R Pm.c.n = d / Pm.Cb Pm.c.n le_rfl

lemma goodFacts {d : ℕ} (hg : Pm.Good d) : GoodFacts Pm d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- `log M = ∑ k_j L_j` -/
lemma log_M (Pm : PX) : Real.log Pm.c.M = ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
  unfold Config.M PX.Lj
  push_cast
  rw [Real.log_prod (fun j _ => by
    have := (Pm.c.prime j).pos
    positivity)]
  apply sum_congr rfl; intro j _
  rw [Real.log_pow]

/-- `k_j L_j ≤ D` and `D - D_h L_j ≤ k_j L_j` -/
lemma kL_bounds (Pm : PX) {d : ℕ} (hg : GoodFacts Pm d) (j : Fin Pm.c.n) (hLj : 0 < Pm.Lj j)
    (hD : 0 ≤ Pm.D) :
    (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.D ∧ Pm.D - Pm.Dh * Pm.Lj j ≤ (Pm.c.k j : ℝ) * Pm.Lj j := by
  have hk := hg.hk j
  have hDh : (0 : ℝ) < Pm.Dh := by exact_mod_cast lcmUpTo_pos _
  set x := Pm.D / Pm.Lj j / Pm.Dh with hx
  have hx0 : 0 ≤ x := by positivity
  have hkx : (Pm.c.k j : ℝ) = Pm.Dh * ⌊x⌋₊ := by rw [hk]; push_cast; rfl
  have hf1 := Nat.floor_le hx0
  have hf2 := Nat.lt_floor_add_one x
  constructor
  · rw [hkx]
    calc (Pm.Dh : ℝ) * ⌊x⌋₊ * Pm.Lj j ≤ Pm.Dh * x * Pm.Lj j := by gcongr
      _ = Pm.D := by rw [hx]; field_simp
  · rw [hkx]
    have : (Pm.Dh : ℝ) * (x - 1) * Pm.Lj j ≤ Pm.Dh * ⌊x⌋₊ * Pm.Lj j := by gcongr; linarith
    have e : (Pm.Dh : ℝ) * (x - 1) * Pm.Lj j = Pm.D - Pm.Dh * Pm.Lj j := by rw [hx]; field_simp
    linarith

end PXc

lemma xstar_cube : xstar ^ 3 = 2 * π / 91 := by
  unfold xstar
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma xstar_pos : 0 < xstar := by unfold xstar; positivity

lemma xstar_bounds : 0.4 ≤ xstar ∧ xstar ≤ 1 := by
  have h3 := xstar_cube
  have hp := xstar_pos
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  constructor
  · by_contra h
    push_neg at h
    have : xstar ^ 3 < 0.4 ^ 3 := by
      apply pow_lt_pow_left₀ h hp.le (by norm_num)
    rw [h3] at this; nlinarith
  · by_contra h
    push_neg at h
    have : 1 ^ 3 < xstar ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [h3] at this; nlinarith

namespace PXc
variable {Pm : PX}

/-- the window for `L` -/
lemma L_window {d : ℕ} (hg : GoodFacts Pm d) (CXmax : ℝ) (hCX : Pm.CX ≤ CXmax)
    (hT0 : 1 < Pm.T) (hH0 : 1 < Pm.H) (hw1 : Pm.w ≤ 1) (hw0 : 0 < Pm.w) :
    (2 / 3) * Pm.H + Real.log Pm.H / 3 + Real.log (Real.log Pm.H) - 1 ≤ Pm.L ∧
    Pm.L ≤ (2 / 3) * Pm.H + Real.log Pm.H / 3 + Real.log (Real.log Pm.H) +
      (Real.log CXmax + Real.log 16) := by
  obtain ⟨j₀⟩ : Nonempty (Fin Pm.c.n) := ⟨⟨0, by have := hg.hn; omega⟩⟩
  obtain ⟨hp1, hp2, hL1, hL2⟩ := hg.hp j₀
  have hT : 0 < Pm.T := by linarith
  have hH : 0 < Pm.H := by linarith
  have hlH : 0 < Real.log Pm.H := Real.log_pos hH0
  have hCX0 : 0 < Pm.CX := by linarith [hg.hCX]
  have hXw : 0 < Pm.Xw := by unfold PX.Xw; positivity
  have hlogXw : Real.log Pm.Xw = Real.log Pm.CX + (2 / 3) * Pm.H + Real.log Pm.H / 3 +
      Real.log (Real.log Pm.H) := by
    unfold PX.Xw
    rw [Real.log_mul (by positivity) hlH.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul hCX0.ne' (by positivity), Real.log_rpow hT, Real.log_rpow hH]
    unfold PX.H; ring
  have hpj : (0 : ℝ) < Pm.c.p j₀ := by exact_mod_cast (Pm.c.prime j₀).pos
  have hlp1 : Real.log Pm.Xw ≤ Pm.Lj j₀ := by
    unfold PX.Lj; exact Real.log_le_log hXw hp1
  have hlp2 : Pm.Lj j₀ ≤ Real.log 16 + Real.log Pm.Xw := by
    unfold PX.Lj
    rw [← Real.log_mul (by norm_num) hXw.ne']; exact Real.log_le_log hpj hp2
  have hlCX0 : 0 ≤ Real.log Pm.CX := Real.log_nonneg hg.hCX
  have hlCX1 : Real.log Pm.CX ≤ Real.log CXmax := Real.log_le_log hCX0 hCX
  constructor <;> linarith

/-- `T/L = x_*³ K³` and `T/D = x_*³ K²` -/
lemma T_div (hT : 0 < Pm.T) (hL : 0 < Pm.L) :
    Pm.T / Pm.D = xstar ^ 3 * Pm.K ^ 2 := by
  have hx := xstar_pos
  have hB : Pm.B0 ^ 3 = Pm.T / Pm.L := by
    unfold PX.B0; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hB0 : 0 < Pm.B0 := by unfold PX.B0; positivity
  unfold PX.D PX.K
  rw [div_eq_iff (by positivity)]
  have : Pm.T = Pm.B0 ^ 3 * Pm.L := by rw [hB]; field_simp
  rw [this]; field_simp

/-- `K` in terms of `e^{H/3}` -/
lemma K_bounds (hT : 1 < Pm.T) (hTH : Pm.T = Real.exp Pm.H) (hL1 : 1 ≤ Pm.L) (hLH : Pm.L ≤ Pm.H) :
    Real.exp (Pm.H / 3) / Pm.H ≤ Pm.K ∧ Pm.K ≤ 2.5 * Real.exp (Pm.H / 3) := by
  have hx := xstar_bounds
  have hxp := xstar_pos
  have hH : 1 ≤ Pm.H := le_trans hL1 hLH
  have hB : Pm.B0 = Real.exp (Pm.H / 3) / Pm.L ^ ((1 : ℝ) / 3) := by
    unfold PX.B0
    rw [Real.div_rpow (by positivity) (by linarith), hTH, ← Real.exp_mul]
    ring_nf
  have hL13 : 1 ≤ Pm.L ^ ((1 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hL13' : Pm.L ^ ((1 : ℝ) / 3) ≤ Pm.H := by
    calc Pm.L ^ ((1 : ℝ) / 3) ≤ Pm.H ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith) hLH (by norm_num)
      _ ≤ Pm.H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
      _ = Pm.H := Real.rpow_one _
  have he := Real.exp_pos (Pm.H / 3)
  unfold PX.K
  rw [hB]
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.exp (Pm.H / 3) * (Pm.L ^ ((1 : ℝ) / 3) * xstar) ≤ Real.exp (Pm.H / 3) * (Pm.H * 1) := by
          gcongr; exact hx.2
      _ = Real.exp (Pm.H / 3) * Pm.H := by ring
  · rw [div_div, div_le_iff₀ (by positivity)]
    calc Real.exp (Pm.H / 3) = Real.exp (Pm.H / 3) * 1 := by ring
      _ ≤ 2.5 * Real.exp (Pm.H / 3) * (1 * 0.4) := by nlinarith
      _ ≤ 2.5 * Real.exp (Pm.H / 3) * (Pm.L ^ ((1 : ℝ) / 3) * xstar) := by gcongr; exact hx.1

/-- `D_h ≤ e^{0.06 L}`, `E ≤ 2 e^{0.06 L}(L+1)` -/
lemma E_bounds (hL : 0 ≤ Pm.L) (hw1 : Pm.w ≤ 1) (hw0 : 0 ≤ Pm.w) :
    0 ≤ Pm.E ∧ Pm.E ≤ 2 * Real.exp (0.06 * Pm.L) * (Pm.L + 1) := by
  have hDh : (Pm.Dh : ℝ) ≤ Real.exp (0.06 * Pm.L) := by
    have h1 := log_lcmUpTo_le Pm.hstar
    have hpos : (0 : ℝ) < lcmUpTo Pm.hstar := by exact_mod_cast lcmUpTo_pos _
    have h2 : (Pm.hstar : ℝ) ≤ Pm.L / 100 := Nat.floor_le (by positivity)
    unfold PX.Dh
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2; linarith
  have hDh0 : (0 : ℝ) ≤ Pm.Dh := Nat.cast_nonneg _
  unfold PX.E PX.Lp
  constructor
  · positivity
  · calc 2 * (Pm.Dh : ℝ) * (Pm.L + Pm.w) ≤ 2 * Real.exp (0.06 * Pm.L) * (Pm.L + 1) := by gcongr

/-- the counts for `n` -/
lemma n_bounds {d : ℕ} (hg : GoodFacts Pm d) (hD : 0 < Pm.D) (hLpos : 0 < Pm.L)
    (hE : Pm.E ≤ Pm.D) (hw1 : Pm.w ≤ 1) (hw0 : 0 < Pm.w) :
    Pm.T / Pm.D - 11 ≤ Pm.c.n ∧ (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) ≤ Pm.T - 10 * Pm.D := by
  have hLj : ∀ j, 0 < Pm.Lj j := fun j => by linarith [(hg.hp j).2.2.1]
  constructor
  · have h1 : ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.c.n * Pm.D := by
      calc ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ ∑ _j : Fin Pm.c.n, Pm.D :=
            sum_le_sum fun j _ => (kL_bounds Pm hg j (hLj j) hD.le).1
        _ = Pm.c.n * Pm.D := by simp
    have := hg.hsum1
    rw [div_sub' (by positivity), div_le_iff₀ hD]
    linarith
  · have h1 : (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
      calc (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) = ∑ _j : Fin Pm.c.n, (Pm.D - Pm.E / 2) := by simp; ring
        _ ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
            apply sum_le_sum; intro j _
            have := (kL_bounds Pm hg j (hLj j) hD.le).2
            have hDh0 : (0 : ℝ) ≤ Pm.Dh := Nat.cast_nonneg _
            have : (Pm.Dh : ℝ) * Pm.Lj j ≤ Pm.E / 2 := by
              unfold PX.E PX.Lp
              have := (hg.hp j).2.2.2
              nlinarith
            linarith
    linarith [hg.hsum2]

end PXc
end PrimesX6Aux
end X
end SpherePack
