import SpherePack.PrimesXAuxU

/-!
# Asymptotic facts for §2.1 of the proof with explicit constants: from `Good d` and `d` large to the regime
-/

open Finset Real Filter
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

/-! ### `D_m = lcm(1, …, m)` and `x_*` -/

lemma lcmUpTo_eq (m : ℕ) : lcmUpTo m = Nat.lcmUpto m := rfl

lemma lcmUpTo_pos (m : ℕ) : 0 < lcmUpTo m := Nat.lcmUpto_pos m

lemma log_lcmUpTo_le (m : ℕ) : Real.log (lcmUpTo m) ≤ 5.4 * m := by
  rw [lcmUpTo_eq, ← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (by positivity)
  have h4 : Real.log 4 < 1.39 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have : (0 : ℝ) ≤ m := by positivity
  nlinarith

lemma xstar_pos : 0 < xstar := by unfold xstar; positivity

lemma xstar_cube : xstar ^ 3 = 2 * π / 91 := by
  unfold xstar
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma xstar_bounds : 0.4 ≤ xstar ∧ xstar ≤ 1 / 2 := by
  have h3 := xstar_cube
  have hp := xstar_pos
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  constructor
  · by_contra hc
    push Not at hc
    have : xstar ^ 3 < 0.4 ^ 3 := by
      exact pow_lt_pow_left₀ hc hp.le (by norm_num)
    rw [h3] at this
    nlinarith
  · by_contra hc
    push Not at hc
    have : (1 / 2 : ℝ) ^ 3 < xstar ^ 3 := by
      exact pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    rw [h3] at this
    nlinarith

lemma log_xstar_bounds : -2 ≤ Real.log xstar ∧ Real.log xstar ≤ 0 := by
  obtain ⟨h1, h2⟩ := xstar_bounds
  constructor
  · rw [Real.le_log_iff_exp_le xstar_pos]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp (-2) = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
    rw [this, div_le_iff₀ (Real.exp_pos 2)]
    nlinarith
  · exact Real.log_nonpos xstar_pos.le (by linarith)

lemma exp_three_ge : (20 : ℝ) ≤ Real.exp 3 := by
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [h3]
  calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3

/-! ### the eventual inequalities in `H = log log d` -/

/-- the numerical facts about `H` used below -/
structure HBig (Cm : ℝ) (p0 k0 : ℕ) (H : ℝ) : Prop where
  big : 10 ^ 5 ≤ H
  logH : Real.log H ≤ H / 1000
  logH1 : 1 ≤ Real.log H
  C : Cm ≤ H / 1000
  p0 : (p0 : ℝ) ≤ Real.exp (H / 2)
  k0 : (k0 : ℝ) + 16 ≤ Real.exp (H / 4)

lemma eventually_HBig (Cm : ℝ) (p0 k0 : ℕ) : ∀ᶠ H in atTop, HBig Cm p0 k0 H := by
  have h1 := eventually_ge_atTop (10 ^ 5 : ℝ)
  have h2 := (Real.isLittleO_log_id_atTop).bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  have h3 := eventually_ge_atTop (Real.exp 1)
  have h4 := eventually_ge_atTop (1000 * Cm)
  have h5 := (tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (show (0 : ℝ) < 1 / 2 by norm_num))).eventually_ge_atTop (p0 : ℝ)
  have h6 := (tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (show (0 : ℝ) < 1 / 4 by norm_num))).eventually_ge_atTop ((k0 : ℝ) + 16)
  filter_upwards [h1, h2, h3, h4, h5, h6] with H hH1 hH2 hH3 hH4 hH5 hH6
  have hH0 : 0 < H := by linarith
  have hlog0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  refine ⟨hH1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, id, abs_of_pos hH0] at hH2
    linarith
  · rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hH3
  · linarith
  · simpa [Function.comp, div_eq_mul_inv] using hH5
  · simpa [Function.comp, div_eq_mul_inv] using hH6

/-! ### the inputs from `Good d` -/

/-- the part of the inputs that only involves `T`, `L`, `CX`, `eps` -/
structure Base (Pm : PX) (CXmax eps₀ : ℝ) (p0 k0 : ℕ) : Prop where
  T1 : 1 < Pm.T
  CX1 : 1 ≤ Pm.CX
  CX2 : Pm.CX ≤ CXmax
  e0 : 0 < eps₀
  eps0 : eps₀ ≤ Pm.eps
  eps1 : Pm.eps ≤ 1 / 16
  Lw1 : Real.log Pm.Xw - Pm.w ≤ Pm.L
  Lw2 : Pm.L ≤ Real.log 16 + Real.log Pm.Xw
  H : HBig (Real.log CXmax + Real.log (1 / eps₀) + 20) p0 k0 Pm.H

/-- what `Good d`, `eps₀ ≤ eps`, `CX ≤ CXmax` and `d` large give -/
structure Inp (Pm : PX) (CXmax eps₀ : ℝ) (p0 k0 : ℕ) : Prop extends Base Pm CXmax eps₀ p0 k0 where
  n1 : 1 ≤ Pm.c.n
  pw : ∀ j, Pm.Xw ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ 16 * Pm.Xw ∧ Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w
  kf : ∀ j, Pm.c.k j = Pm.Dh * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊
  sum1 : Pm.T - 11 * Pm.D ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j
  sum2 : ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.T - 10 * Pm.D

section BaseS
variable {Pm : PX} {CXmax eps₀ : ℝ} {p0 k0 : ℕ} (h : Base Pm CXmax eps₀ p0 k0)
include h

lemma Base.H_eq : Pm.H = Real.log Pm.T := rfl

lemma Base.T_eq : Pm.T = Real.exp Pm.H := by
  rw [h.H_eq, Real.exp_log (by linarith [h.T1])]

lemma Base.Hbig : 10 ^ 5 ≤ Pm.H := h.H.big

lemma Base.logH : Real.log Pm.H ≤ Pm.H / 1000 := h.H.logH

lemma Base.logH1 : 1 ≤ Real.log Pm.H := h.H.logH1

lemma Base.CXmax1 : 1 ≤ CXmax := le_trans h.CX1 h.CX2

lemma Base.logC : Real.log CXmax ≤ Pm.H / 1000 := by
  have hc := h.H.C
  have h1 : 0 ≤ Real.log (1 / eps₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h.e0]; linarith [h.eps0, h.eps1]
  linarith

lemma Base.logeps : Real.log (1 / eps₀) ≤ Pm.H / 1000 := by
  have hc := h.H.C
  have : 0 ≤ Real.log CXmax := Real.log_nonneg h.CXmax1
  linarith

lemma Base.w_eq : Pm.w = 1 / Real.log Pm.H := rfl

lemma Base.w0 : 0 < Pm.w := by rw [h.w_eq]; have := h.logH1; positivity

lemma Base.w1 : Pm.w ≤ 1 := by
  rw [h.w_eq, div_le_one (by linarith [h.logH1])]; exact h.logH1

lemma Base.logXw : Real.log Pm.Xw =
    Real.log Pm.CX + 2 / 3 * Pm.H + 1 / 3 * Real.log Pm.H + Real.log (Real.log Pm.H) := by
  have hT : 0 < Pm.T := by linarith [h.T1]
  have hH : 0 < Pm.H := by linarith [h.Hbig]
  have hlH : 0 < Real.log Pm.H := by linarith [h.logH1]
  have hC : 0 < Pm.CX := by linarith [h.CX1]
  unfold PX.Xw
  rw [Real.log_mul (by positivity) hlH.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC.ne' (by positivity), Real.log_rpow hT, Real.log_rpow hH, ← h.H_eq]

lemma Base.Xw_pos : 0 < Pm.Xw := by
  have hT : 0 < Pm.T := by linarith [h.T1]
  have hH : 0 < Pm.H := by linarith [h.Hbig]
  have hlH : 0 < Real.log Pm.H := by linarith [h.logH1]
  have hC : 0 < Pm.CX := by linarith [h.CX1]
  unfold PX.Xw; positivity

/-- `(2/3) H - 1 ≤ L ≤ 0.7 H` -/
lemma Base.L_bounds : 2 / 3 * Pm.H - 1 ≤ Pm.L ∧ Pm.L ≤ 0.7 * Pm.H := by
  have hX := h.Xw_pos
  have hlX := h.logXw
  have hl1 := h.Lw1
  have hl2 := h.Lw2
  have hlogC0 : 0 ≤ Real.log Pm.CX := Real.log_nonneg h.CX1
  have hlogC : Real.log Pm.CX ≤ Real.log CXmax := Real.log_le_log (by linarith [h.CX1]) h.CX2
  have hll0 : 0 ≤ Real.log (Real.log Pm.H) := Real.log_nonneg h.logH1
  have hll : Real.log (Real.log Pm.H) ≤ Real.log Pm.H :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith [h.logH1])) (by linarith)
  have h16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [exp_three_ge]
  have hlH := h.logH
  have hlC := h.logC
  have hw1 := h.w1
  have hlH0 : 0 ≤ Real.log Pm.H := by linarith [h.logH1]
  have hHb := h.Hbig
  constructor <;> nlinarith

lemma Base.L4000 : 4000 ≤ Pm.L := by linarith [h.L_bounds.1, h.Hbig]

lemma Base.L0 : 0 < Pm.L := by linarith [h.L4000]

lemma Base.logL : 0 ≤ Real.log Pm.L ∧ Real.log Pm.L ≤ Real.log Pm.H := by
  have := h.L_bounds
  constructor
  · exact Real.log_nonneg (by linarith [h.L4000])
  · exact Real.log_le_log h.L0 (by linarith [h.Hbig])

lemma Base.K_eq : Pm.K = (Pm.T / Pm.L) ^ ((1 : ℝ) / 3) / xstar := rfl

/-- `T = K³ x_*³ L` -/
lemma Base.T_K : Pm.T = Pm.K ^ 3 * xstar ^ 3 * Pm.L := by
  have hT : 0 < Pm.T := by linarith [h.T1]
  have hx := xstar_pos
  rw [h.K_eq, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by have := h.L0; positivity)]
  norm_num
  field_simp [h.L0.ne']

lemma Base.logK : (Pm.H - Real.log Pm.H) / 3 ≤ Real.log Pm.K ∧ Real.log Pm.K ≤ Pm.H / 3 + 2 := by
  have hT : 0 < Pm.T := by linarith [h.T1]
  have hL := h.L0
  have hx := xstar_pos
  have hlx := log_xstar_bounds
  have hlL := h.logL
  rw [h.K_eq, Real.log_div (by positivity) hx.ne', Real.log_rpow (by positivity),
    Real.log_div hT.ne' hL.ne', ← h.H_eq]
  constructor <;> nlinarith

lemma Base.K_pos : 0 < Pm.K := by
  rw [h.K_eq]; have := h.L0; have := xstar_pos; have : 0 < Pm.T := by linarith [h.T1]
  positivity

lemma Base.K_ge_exp : Real.exp (0.33 * Pm.H) ≤ Pm.K := by
  rw [← Real.exp_log h.K_pos]
  apply Real.exp_le_exp.mpr
  have := h.logK.1
  have := h.logH
  have := h.Hbig
  nlinarith

lemma Base.K_le_exp : Pm.K ≤ Real.exp (Pm.H / 3 + 2) := by
  rw [← Real.exp_log h.K_pos]
  exact Real.exp_le_exp.mpr h.logK.2

lemma Base.D_eq : Pm.D = Pm.K * Pm.L := rfl

lemma Base.hstar_le : (Pm.hstar : ℝ) ≤ Pm.L / 100 :=
  Nat.floor_le (by have := h.L0; positivity)

lemma Base.Dh_pos : (1 : ℝ) ≤ Pm.Dh := by
  unfold PX.Dh; exact_mod_cast lcmUpTo_pos _

lemma Base.Dh_le : 4000 * (Pm.Dh : ℝ) ≤ Pm.K := by
  have hDh : Real.log (Pm.Dh : ℝ) ≤ 5.4 * Pm.hstar := log_lcmUpTo_le _
  have hhs := h.hstar_le
  have hLb := h.L_bounds
  have hlK := h.logK.1
  have hlH := h.logH
  have hHb := h.Hbig
  have h4000 : Real.log 4000 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h3 := exp_three_ge
    have e9 : Real.exp 9 = Real.exp 3 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e9]
    calc (4000 : ℝ) ≤ 20 ^ 3 := by norm_num
      _ ≤ Real.exp 3 ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
  rw [← Real.exp_log h.K_pos, ← Real.exp_log (show (0 : ℝ) < 4000 * Pm.Dh by
    have := h.Dh_pos; positivity), Real.exp_le_exp, Real.log_mul (by norm_num)
    (by have := h.Dh_pos; positivity)]
  nlinarith

lemma Base.E_le : Pm.E ≤ Pm.D / 1000 := by
  have hDh := h.Dh_le
  have hL := h.L4000
  have hw := h.w1
  have hD1 := h.Dh_pos
  unfold PX.E PX.Lp
  rw [h.D_eq]
  have : (Pm.Dh : ℝ) * (Pm.L + Pm.w) ≤ Pm.Dh * (2 * Pm.L) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  nlinarith

lemma Base.E_ge : 2 ≤ Pm.E := by
  have hD1 := h.Dh_pos
  have hL := h.L4000
  have hw := h.w0
  unfold PX.E PX.Lp
  nlinarith

lemma Base.K_ge_H : 1000 * Pm.H ≤ Pm.K := by
  have hK := h.K_ge_exp
  have hH := h.Hbig
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 0.33 * Pm.H by positivity)
  nlinarith

lemma Base.kgen (ℓ : ℝ) (hℓ1 : Pm.L ≤ ℓ) (hℓ2 : ℓ ≤ Pm.L + Pm.w) :
    1 ≤ Pm.Dh * ⌊Pm.D / ℓ / Pm.Dh⌋₊ ∧
      Pm.D - Pm.E / 2 ≤ ((Pm.Dh * ⌊Pm.D / ℓ / Pm.Dh⌋₊ : ℕ) : ℝ) * ℓ ∧
      ((Pm.Dh * ⌊Pm.D / ℓ / Pm.Dh⌋₊ : ℕ) : ℝ) * ℓ ≤ Pm.D := by
  have hL := h.L0
  have hℓ : 0 < ℓ := lt_of_lt_of_le hL hℓ1
  have hD1 := h.Dh_pos
  have hDh := h.Dh_le
  have hK := h.K_pos
  have hw := h.w1
  have hL4 := h.L4000
  have hD0 : 0 ≤ Pm.D / ℓ / Pm.Dh := by rw [h.D_eq]; positivity
  have hy : Pm.D / ℓ = Pm.Dh * (Pm.D / ℓ / Pm.Dh) := by field_simp
  have hup : (Pm.Dh : ℝ) * ⌊Pm.D / ℓ / Pm.Dh⌋₊ ≤ Pm.D / ℓ := by
    calc (Pm.Dh : ℝ) * ⌊Pm.D / ℓ / Pm.Dh⌋₊ ≤ Pm.Dh * (Pm.D / ℓ / Pm.Dh) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le hD0) (by linarith)
      _ = Pm.D / ℓ := hy.symm
  have hlow : Pm.D / ℓ - Pm.Dh ≤ (Pm.Dh : ℝ) * ⌊Pm.D / ℓ / Pm.Dh⌋₊ := by
    have hlt := Nat.lt_floor_add_one (Pm.D / ℓ / Pm.Dh)
    calc Pm.D / ℓ - Pm.Dh = Pm.Dh * (Pm.D / ℓ / Pm.Dh - 1) := by rw [mul_sub, ← hy, mul_one]
      _ ≤ Pm.Dh * ⌊Pm.D / ℓ / Pm.Dh⌋₊ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hDℓ : 0.9995 * Pm.K ≤ Pm.D / ℓ := by
    rw [h.D_eq, le_div_iff₀ hℓ]
    nlinarith
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (Pm.Dh : ℝ) * ⌊Pm.D / ℓ / Pm.Dh⌋₊ := by linarith
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right hlow hℓ.le
    have e : (Pm.D / ℓ - Pm.Dh) * ℓ = Pm.D - Pm.Dh * ℓ := by field_simp
    rw [e] at this
    unfold PX.E PX.Lp
    nlinarith
  · have := mul_le_mul_of_nonneg_right hup hℓ.le
    rwa [div_mul_cancel₀ _ hℓ.ne'] at this

lemma Base.T_ge_D : 11 * Pm.D ≤ Pm.T := by
  have hT := h.T_K
  have hK := h.K_pos
  have hL := h.L0
  have hKb := h.K_ge_H
  have hHb := h.Hbig
  have hx := xstar_bounds
  rw [hT, h.D_eq]
  have hx3 : (0.064 : ℝ) ≤ xstar ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx.1 3; norm_num at this ⊢; linarith
  have hK2 : (1000 : ℝ) ≤ Pm.K ^ 2 := by nlinarith
  have : 11 ≤ Pm.K ^ 2 * xstar ^ 3 := by nlinarith
  have hKL : 0 < Pm.K * Pm.L := by positivity
  nlinarith

lemma Base.Xw_big : 10 ^ 12 ≤ Pm.Xw := by
  rw [← Real.exp_log h.Xw_pos, h.logXw]
  have := Real.log_nonneg h.CX1
  have := Real.log_nonneg h.logH1
  have := h.logH1
  have hHb := h.Hbig
  have h28 : (10 : ℝ) ^ 12 ≤ Real.exp 28 := by
    have e : Real.exp 28 = Real.exp 1 ^ 28 := by rw [← Real.exp_nat_mul]; norm_num
    have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [e]
    calc (10 : ℝ) ^ 12 ≤ 2.718 ^ 28 := by norm_num
      _ ≤ Real.exp 1 ^ 28 := pow_le_pow_left₀ (by norm_num) he 28
  refine le_trans h28 (Real.exp_le_exp.mpr ?_)
  nlinarith

/-- the selection inequality: the primes of the window carry more than `T` -/
lemma Base.select : Pm.T * (((⌊Real.log 16 / Pm.w⌋₊ : ℝ) + 1) * Real.log (16 * Pm.Xw)) <
    8 * Pm.D * Pm.Xw := by
  have hT0 : 0 < Pm.T := by linarith [h.T1]
  have hX := h.Xw_pos
  have hK := h.K_pos
  have hL := h.L0
  have hlH1 := h.logH1
  have hlH := h.logH
  have hHb := h.Hbig
  have hLb := h.L_bounds
  have hlC := h.logC
  have hx := xstar_bounds
  set N : ℝ := (⌊Real.log 16 / Pm.w⌋₊ : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hl16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [exp_three_ge]
  have hNle : N ≤ 4 * Real.log Pm.H := by
    have h1 : (⌊Real.log 16 / Pm.w⌋₊ : ℝ) ≤ Real.log 16 / Pm.w :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by norm_num)) h.w0.le)
    have h2 : Real.log 16 / Pm.w = Real.log 16 * Real.log Pm.H := by rw [h.w_eq]; field_simp
    have h1' : (⌊Real.log 16 / Pm.w⌋₊ : ℝ) ≤ Real.log 16 * Real.log Pm.H := h1.trans (le_of_eq h2)
    rw [hN]; nlinarith
  set ℓ₁ := Real.log (16 * Pm.Xw) with hℓ₁
  have hℓ₁ : ℓ₁ = Real.log 16 + Real.log Pm.Xw := by rw [hℓ₁, Real.log_mul (by norm_num) hX.ne']
  have hll : Real.log (Real.log Pm.H) ≤ Real.log Pm.H :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hlogC0 : Real.log Pm.CX ≤ Real.log CXmax := Real.log_le_log (by linarith [h.CX1]) h.CX2
  have hℓ0 : 0 < ℓ₁ := by
    rw [hℓ₁, h.logXw]
    have := Real.log_nonneg h.CX1; have := Real.log_nonneg hlH1
    have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    nlinarith
  have hℓH : ℓ₁ ≤ Pm.H := by
    rw [hℓ₁, h.logXw]; nlinarith
  -- logarithms
  have hlogK : Real.log Pm.K = (Pm.H - Real.log Pm.L) / 3 - Real.log xstar := by
    rw [h.K_eq, Real.log_div (by positivity) xstar_pos.ne', Real.log_rpow (by positivity),
      Real.log_div hT0.ne' hL.ne', ← h.H_eq]
    ring
  have hlx : Real.log xstar ≤ -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_le_log xstar_pos (by linarith [hx.2])
  have hlL : Real.log Pm.H - Real.log 2 ≤ Real.log Pm.L := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl4 : Real.log 4 ≤ 1.39 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hl8 : 2.07 ≤ Real.log 8 := by
    have := Real.log_two_gt_d9
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have hl2 := Real.log_two_gt_d9
  have hlN : Real.log N ≤ Real.log 4 + Real.log (Real.log Pm.H) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hN0 hNle
  have hlℓ : Real.log ℓ₁ ≤ Real.log Pm.H := Real.log_le_log hℓ0 hℓH
  have hlX := h.logXw
  have hlCX := Real.log_nonneg h.CX1
  rw [← Real.exp_log (show 0 < Pm.T * (N * ℓ₁) by positivity),
    ← Real.exp_log (show 0 < 8 * Pm.D * Pm.Xw by rw [h.D_eq]; positivity), Real.exp_lt_exp,
    Real.log_mul hT0.ne' (by positivity), Real.log_mul hN0.ne' hℓ0.ne',
    Real.log_mul (by rw [h.D_eq]; positivity) hX.ne', Real.log_mul (by norm_num)
      (by rw [h.D_eq]; positivity), h.D_eq, Real.log_mul hK.ne' hL.ne', hlogK, ← h.H_eq]
  nlinarith

end BaseS

section Inp
variable {Pm : PX} {CXmax eps₀ : ℝ} {p0 k0 : ℕ} (h : Inp Pm CXmax eps₀ p0 k0)
include h

lemma Inp.Lj_pos (j : Fin Pm.c.n) : 0 < Pm.Lj j := lt_of_lt_of_le h.L0 (h.pw j).2.2.1

lemma Inp.k_le (j : Fin Pm.c.n) : (Pm.c.k j : ℝ) ≤ Pm.D / Pm.Lj j := by
  have hD1 := h.Dh_pos
  have hD : 0 ≤ Pm.D / Pm.Lj j / Pm.Dh := by
    have := h.K_pos; have := h.L0; have := h.Lj_pos j; rw [h.D_eq]; positivity
  rw [h.kf j]
  push_cast
  calc (Pm.Dh : ℝ) * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊ ≤ Pm.Dh * (Pm.D / Pm.Lj j / Pm.Dh) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hD) (by linarith)
    _ = Pm.D / Pm.Lj j := by field_simp

lemma Inp.k_ge (j : Fin Pm.c.n) : Pm.D / Pm.Lj j - Pm.Dh ≤ (Pm.c.k j : ℝ) := by
  have hD1 := h.Dh_pos
  have hlt := Nat.lt_floor_add_one (Pm.D / Pm.Lj j / Pm.Dh)
  have hy : Pm.D / Pm.Lj j = Pm.Dh * (Pm.D / Pm.Lj j / Pm.Dh) := by field_simp
  rw [h.kf j]
  push_cast
  calc Pm.D / Pm.Lj j - Pm.Dh = Pm.Dh * (Pm.D / Pm.Lj j / Pm.Dh - 1) := by
        rw [mul_sub, ← hy, mul_one]
    _ ≤ Pm.Dh * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma Inp.kL (j : Fin Pm.c.n) :
    Pm.D - Pm.E / 2 ≤ (Pm.c.k j : ℝ) * Pm.Lj j ∧ (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.D := by
  have hLj := h.Lj_pos j
  have h1 := h.k_le j
  have h2 := h.k_ge j
  have hLw := (h.pw j).2.2.2
  have hD1 := h.Dh_pos
  constructor
  · have : (Pm.D / Pm.Lj j - Pm.Dh) * Pm.Lj j ≤ (Pm.c.k j : ℝ) * Pm.Lj j :=
      mul_le_mul_of_nonneg_right h2 hLj.le
    have e : (Pm.D / Pm.Lj j - Pm.Dh) * Pm.Lj j = Pm.D - Pm.Dh * Pm.Lj j := by field_simp
    rw [e] at this
    unfold PX.E PX.Lp
    nlinarith
  · have := mul_le_mul_of_nonneg_right h1 hLj.le
    rwa [div_mul_cancel₀ _ hLj.ne'] at this

lemma Inp.k_K (j : Fin Pm.c.n) : 0.99 * Pm.K ≤ (Pm.c.k j : ℝ) ∧ (Pm.c.k j : ℝ) ≤ Pm.K := by
  have hLj := h.Lj_pos j
  have hL := h.L0
  have h1 := h.k_le j
  have h2 := h.k_ge j
  have hLw := (h.pw j).2.2.2
  have hLl := (h.pw j).2.2.1
  have hDh := h.Dh_le
  have hK := h.K_pos
  have hw := h.w1
  have hL4 := h.L4000
  constructor
  · have : Pm.D / (Pm.L + Pm.w) ≤ Pm.D / Pm.Lj j := by
      apply div_le_div_of_nonneg_left (by rw [h.D_eq]; positivity) hLj hLw
    have h3 : 0.9995 * Pm.K ≤ Pm.D / (Pm.L + Pm.w) := by
      rw [h.D_eq, le_div_iff₀ (by linarith [h.w0])]
      nlinarith
    linarith
  · calc (Pm.c.k j : ℝ) ≤ Pm.D / Pm.Lj j := h1
      _ ≤ Pm.D / Pm.L := div_le_div_of_nonneg_left (by rw [h.D_eq]; positivity) hL hLl
      _ = Pm.K := by rw [h.D_eq]; field_simp

lemma Inp.n_le_T : (Pm.c.n : ℝ) ≤ Pm.T := by
  have hs := h.sum2
  have hD : 0 ≤ Pm.D := by rw [h.D_eq]; have := h.K_pos; have := h.L0; positivity
  have : (Pm.c.n : ℝ) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
    have : ∑ _j : Fin Pm.c.n, (1 : ℝ) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
      apply sum_le_sum
      intro j _
      have hk : (1 : ℝ) ≤ Pm.c.k j := by exact_mod_cast Pm.c.one_le_k j
      have hL1 : (1 : ℝ) ≤ Pm.Lj j := by linarith [(h.pw j).2.2.1, h.L4000]
      nlinarith
    simpa using this
  linarith

lemma Inp.log_n (hn : 1 ≤ Pm.c.n) : Real.log Pm.c.n ≤ Pm.H := by
  rw [h.H_eq]
  exact Real.log_le_log (by exact_mod_cast hn) h.n_le_T

lemma Inp.nK : 11 * (Pm.c.n : ℝ) ≤ Pm.K ^ 2 := by
  have hs := h.sum2
  have hE := h.E_le
  have hD0 : 0 < Pm.D := by rw [h.D_eq]; have := h.K_pos; have := h.L0; positivity
  have hlow : (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
    have : ∑ _j : Fin Pm.c.n, (Pm.D - Pm.E / 2) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j :=
      sum_le_sum fun j _ => (h.kL j).1
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hT := h.T_K
  have hx := xstar_cube
  have hpi := Real.pi_lt_d2
  have hK := h.K_pos
  have hL := h.L0
  have hn0 : (0 : ℝ) ≤ Pm.c.n := by positivity
  have h1 : (Pm.c.n : ℝ) * (0.9995 * Pm.D) ≤ Pm.K ^ 3 * xstar ^ 3 * Pm.L := by
    have : (Pm.c.n : ℝ) * (0.9995 * Pm.D) ≤ (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    have hD10 : 0 ≤ 10 * Pm.D := by linarith
    linarith
  rw [hx, h.D_eq] at h1
  have h2 : (Pm.c.n : ℝ) * 0.9995 ≤ Pm.K ^ 2 * (2 * π / 91) := by
    have hKL : 0 < Pm.K * Pm.L := by positivity
    have e : Pm.K ^ 3 * (2 * π / 91) * Pm.L = Pm.K ^ 2 * (2 * π / 91) * (Pm.K * Pm.L) := by ring
    rw [e] at h1
    have e2 : (Pm.c.n : ℝ) * (0.9995 * (Pm.K * Pm.L)) = ((Pm.c.n : ℝ) * 0.9995) * (Pm.K * Pm.L) := by
      ring
    rw [e2] at h1
    exact le_of_mul_le_mul_right h1 hKL
  nlinarith

lemma Inp.log4 : Real.log 4 ≤ 1.4 := by
  have := Real.log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith

lemma Inp.L4' : Pm.L ^ (-(4 : ℝ)) = 1 / Pm.L ^ 4 := by
  rw [Real.rpow_neg h.L0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

lemma Inp.reg_BF2 : 0 ≤ Pm.BF 2 ∧ Pm.BF 2 ≤ Pm.K / 100 := by
  have hHb := h.Hbig
  have hlH := h.logH
  have hlL := h.logL
  have hlK := h.logK
  have hK := h.K_pos
  have hL := h.L0
  have hKH := h.K_ge_H
  have hE := h.E_le
  have hD : Pm.D = Pm.K * Pm.L := rfl
  have hln := h.log_n h.n1
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hlog4 := h.log4
  have hL4 := h.L4'
  have hb : Pm.betaF 2 = Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) := by
    unfold PX.betaF
    rw [if_pos rfl, hL4]
    push_cast
    field_simp
    ring
  have hq : 4 * Pm.K / Pm.betaF 2 = 4 * Pm.K * Pm.L ^ 4 * Pm.c.n ^ 2 * Real.exp (2 * Pm.E) := by
    rw [hb, div_div_eq_mul_div]
    have : Real.exp (-2 * Pm.E) = (Real.exp (2 * Pm.E))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [this]
    field_simp
  have hlog : Real.log (4 * Pm.K / Pm.betaF 2) =
      Real.log 4 + Real.log Pm.K + 4 * Real.log Pm.L + 2 * Real.log Pm.c.n + 2 * Pm.E := by
    rw [hq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow]
    push_cast; ring
  unfold PX.BF
  rw [hlog]
  have hE2 := h.E_ge
  have hlK0 : 0 ≤ Real.log Pm.K := Real.log_nonneg (by linarith)
  have hlog40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hln0 : 0 ≤ Real.log Pm.c.n := Real.log_nonneg hn1
  constructor
  · apply div_nonneg _ hL.le; nlinarith
  · rw [div_le_iff₀ hL]
    have hL4000 := h.L4000
    nlinarith

lemma Inp.reg_BF3 (l : ℕ) (h3 : 3 ≤ l) (hln' : l ≤ Pm.c.n) : 0 ≤ Pm.BF l ∧ Pm.BF l ≤ 3 := by
  have hHb := h.Hbig
  have hlH := h.logH
  have hLb := h.L_bounds
  have hlL := h.logL
  have hlK := h.logK
  have hK := h.K_pos
  have hL := h.L0
  have hKH := h.K_ge_H
  have hln := h.log_n h.n1
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hlog4 := h.log4
  have hL4 := h.L4'
  have hl1 : (2 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (3 : ℝ) ≤ l := by exact_mod_cast h3
    linarith
  have hl1n : (l : ℝ) - 1 ≤ Pm.c.n := by
    have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln'
    linarith
  have hb : Pm.betaF l = ((l : ℝ) - 1) / (Pm.L ^ 4 * Pm.c.n) := by
    unfold PX.betaF
    rw [if_neg (by omega), hL4]
    field_simp
  have hq : 4 * Pm.K / Pm.betaF l = 4 * Pm.K * Pm.L ^ 4 * (Pm.c.n / ((l : ℝ) - 1)) := by
    rw [hb]; field_simp
  have hq1 : 1 ≤ (Pm.c.n : ℝ) / ((l : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hq2 : (Pm.c.n : ℝ) / ((l : ℝ) - 1) ≤ Pm.c.n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold PX.BF
  rw [hq]
  have hpos : 0 < 4 * Pm.K * Pm.L ^ 4 := by positivity
  have hA : 1 ≤ 4 * Pm.K * Pm.L ^ 4 := by
    have : 1 ≤ Pm.K := by linarith
    have : 1 ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith [h.L4000])
    nlinarith
  constructor
  · apply div_nonneg _ hL.le
    apply Real.log_nonneg
    nlinarith
  · rw [div_le_iff₀ hL]
    have hle : Real.log (4 * Pm.K * Pm.L ^ 4 * (Pm.c.n / ((l : ℝ) - 1))) ≤
        Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) := by
      apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left hq2 hpos.le
    have he : Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) =
        Real.log 4 + Real.log Pm.K + 4 * Real.log Pm.L + Real.log Pm.c.n := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    nlinarith

lemma Inp.reg_Bb (l : ℕ) (h2 : 2 ≤ l) (hln' : l ≤ Pm.c.n) (δ : ℝ) (hδ1 : 10 / (16 * Pm.L) ≤ δ)
    (hδ2 : δ ≤ 1 / 8) :
    0 ≤ Real.log (4 / Pm.betaB l δ) ∧ Real.log (4 / Pm.betaB l δ) / Pm.L ≤ 3 := by
  have hHb := h.Hbig
  have hlH := h.logH
  have hLb := h.L_bounds
  have hlL := h.logL
  have hL := h.L0
  have hln := h.log_n h.n1
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hl1n : (l : ℝ) - 1 ≤ Pm.c.n := by
    have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln'
    linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ1
  have heps0 : 0 < Pm.eps := lt_of_lt_of_le h.e0 h.eps0
  have he0 := h.e0
  have hq : 4 / Pm.betaB l δ = 4 * Pm.c.n / (Pm.eps * ((l : ℝ) - 1) * δ) := by
    unfold PX.betaB; rw [div_div_eq_mul_div]
  have hden0 : 0 < Pm.eps * ((l : ℝ) - 1) * δ := by positivity
  constructor
  · apply Real.log_nonneg
    rw [hq, le_div_iff₀ hden0]
    have h1 : Pm.eps * ((l : ℝ) - 1) * δ ≤ 1 / 16 * Pm.c.n * (1 / 8) :=
      mul_le_mul (mul_le_mul h.eps1 hl1n (by linarith) (by norm_num)) hδ2 hδ0.le (by positivity)
    nlinarith
  · rw [div_le_iff₀ hL]
    have h1 : eps₀ * (10 / (16 * Pm.L)) ≤ Pm.eps * ((l : ℝ) - 1) * δ := by
      calc eps₀ * (10 / (16 * Pm.L)) ≤ Pm.eps * 1 * δ := by
            rw [mul_one]; exact mul_le_mul h.eps0 hδ1 (by positivity) heps0.le
        _ ≤ Pm.eps * ((l : ℝ) - 1) * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ0.le
            exact mul_le_mul_of_nonneg_left hl1 heps0.le
    have hden1 : 0 < eps₀ * (10 / (16 * Pm.L)) := by positivity
    have hup : 4 / Pm.betaB l δ ≤ 6.4 * Pm.c.n * Pm.L * (1 / eps₀) := by
      rw [hq]
      calc 4 * (Pm.c.n : ℝ) / (Pm.eps * ((l : ℝ) - 1) * δ) ≤ 4 * Pm.c.n / (eps₀ * (10 / (16 * Pm.L))) :=
            div_le_div_of_nonneg_left (by positivity) hden1 h1
        _ = 6.4 * Pm.c.n * Pm.L * (1 / eps₀) := by field_simp; ring
    have hbpos : 0 < 4 / Pm.betaB l δ := by rw [hq]; positivity
    have hle := Real.log_le_log hbpos hup
    have he : Real.log (6.4 * Pm.c.n * Pm.L * (1 / eps₀)) =
        Real.log 6.4 + Real.log Pm.c.n + Real.log Pm.L + Real.log (1 / eps₀) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have h64 : Real.log 6.4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [e2]
      calc (6.4 : ℝ) ≤ 2.718 ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
    have hle2 := h.logeps
    nlinarith

lemma Inp.reg_lam : 0 ≤ Pm.lam ∧ Pm.lam ≤ 1 / 2 := by
  have hHb := h.Hbig
  have hlH := h.logH
  have hLb := h.L_bounds
  have hlK := h.logK
  have hK := h.K_pos
  have hL := h.L0
  have hlK1 : 1 ≤ Real.log Pm.K := by nlinarith
  unfold PX.lam
  constructor
  · apply div_nonneg _ (by positivity)
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have := Real.log_le_sub_one_of_pos hK
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have : Real.log (Pm.K / Real.log Pm.K) ≤ Real.log Pm.K := by
      rw [Real.log_div hK.ne' (by linarith)]
      have := Real.log_nonneg hlK1
      linarith
    nlinarith

/-- the layer regime -/
lemma Inp.reg : Reg Pm := by
  have hHb := h.Hbig
  have hlH := h.logH
  have hLb := h.L_bounds
  have hKH := h.K_ge_H
  refine ⟨h.n1, h.L4000, h.w0, h.w1, fun j => ⟨(h.pw j).2.2.1, (h.pw j).2.2.2⟩,
    lt_of_lt_of_le h.e0 h.eps0, h.eps1, by linarith, ?_, h.reg_BF2, h.reg_BF3, h.reg_Bb,
    h.reg_lam.1, h.reg_lam.2, h.nK⟩
  have := h.hstar_le
  nlinarith

lemma Inp.p_pos (j : Fin Pm.c.n) : (2 : ℝ) ≤ Pm.c.p j := by
  exact_mod_cast (Pm.c.prime j).two_le

lemma Inp.pk_eq (j : Fin Pm.c.n) : (Pm.c.p j : ℝ) ^ (Pm.c.k j) = Real.exp ((Pm.c.k j : ℝ) * Pm.Lj j) := by
  have hp := h.p_pos j
  unfold PX.Lj
  rw [← Real.log_pow, Real.exp_log (by positivity)]

lemma Inp.regU : RegU Pm := by
  have hE := h.E_le
  have hE2 := h.E_ge
  have hD0 : 0 < Pm.D := by rw [h.D_eq]; have := h.K_pos; have := h.L0; positivity
  refine ⟨h.reg, ?_, ?_, ?_, by linarith, ?_, ?_⟩
  · intro j
    rw [h.pk_eq j]
    exact Real.exp_le_exp.mpr (h.kL j).2
  · intro j
    have hp := h.p_pos j
    have hk : 1 ≤ Pm.c.k j := Pm.c.one_le_k j
    have hpk2 : (2 : ℝ) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
      le_trans hp (le_self_pow₀ (by linarith) (by omega))
    unfold PX.Aj
    have h1 : (Pm.c.p j : ℝ) ^ (Pm.c.k j) / 2 ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) - 1 := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num)] at h2
    have hl : Real.log ((Pm.c.p j : ℝ) ^ (Pm.c.k j)) = (Pm.c.k j : ℝ) * Pm.Lj j := by
      rw [h.pk_eq j, Real.log_exp]
    rw [hl] at h2
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith [(h.kL j).1]
  · intro j
    have hp := h.p_pos j
    have hk : 1 ≤ Pm.c.k j := Pm.c.one_le_k j
    have hpk2 : (2 : ℝ) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
      le_trans hp (le_self_pow₀ (by linarith) (by omega))
    unfold PX.Aj; linarith
  · have hn := h.n_le_T
    rw [h.T_eq] at hn
    have hn0 : (0 : ℝ) ≤ Pm.c.n := by positivity
    have h3 : (Pm.c.n : ℝ) ^ 3 ≤ Real.exp (Pm.H) ^ 3 := pow_le_pow_left₀ hn0 hn 3
    rw [← Real.exp_nat_mul] at h3
    refine le_trans h3 (Real.exp_le_exp.mpr ?_)
    rw [h.D_eq]
    have := h.K_ge_H
    have := h.L4000
    have := h.Hbig
    push_cast
    nlinarith
  · unfold PX.U
    have h1 : 1 ≤ ⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0
      rw [Nat.ceil_eq_zero] at h0
      have : 0 < Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) := by
        have := h.T1; positivity
      linarith
    have h2 := lcmUpTo_pos ⌈Pm.K⌉₊
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

lemma Inp.U_low : Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) ≤ Pm.U := by
  unfold PX.U
  push_cast
  have h1 := Nat.le_ceil (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E))
  have h2 : (1 : ℝ) ≤ lcmUpTo ⌈Pm.K⌉₊ := by exact_mod_cast lcmUpTo_pos _
  have h0 : 0 ≤ Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) := by have := h.T1; positivity
  nlinarith

lemma Inp.U_up : 6 * (Pm.U : ℝ) ≤ Real.exp (10 * Pm.D) := by
  unfold PX.U
  push_cast
  have hT := h.T_eq
  have hE := h.E_le
  have hK := h.K_pos
  have hKH := h.K_ge_H
  have hL := h.L4000
  have hHb := h.Hbig
  set x := Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) with hx
  have hx1 : 1 ≤ x := by
    rw [hx]
    have hT1 : 1 ≤ Pm.T ^ (8 : ℕ) := one_le_pow₀ h.T1.le
    have : 1 ≤ Real.exp (4 * Pm.E) := Real.one_le_exp (by linarith [h.E_ge])
    nlinarith
  have hc : (⌈x⌉₊ : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x); linarith
  have hl : (lcmUpTo ⌈Pm.K⌉₊ : ℝ) ≤ Real.exp (5.4 * (Pm.K + 1)) := by
    rw [← Real.exp_log (show (0 : ℝ) < lcmUpTo ⌈Pm.K⌉₊ by exact_mod_cast lcmUpTo_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := log_lcmUpTo_le ⌈Pm.K⌉₊
    have h2 := (Nat.ceil_lt_add_one hK.le).le
    nlinarith
  have hxe : x = Real.exp (8 * Pm.H + 4 * Pm.E) := by
    rw [hx, hT, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hl0 : (0 : ℝ) ≤ lcmUpTo ⌈Pm.K⌉₊ := by positivity
  calc 6 * ((⌈x⌉₊ : ℝ) * lcmUpTo ⌈Pm.K⌉₊) ≤ 6 * (2 * x * Real.exp (5.4 * (Pm.K + 1))) := by
        gcongr
    _ = Real.exp (Real.log 12 + 8 * Pm.H + 4 * Pm.E + 5.4 * (Pm.K + 1)) := by
        rw [hxe]
        simp only [Real.exp_add, Real.exp_log (show (0 : ℝ) < 12 by norm_num)]
        ring
    _ ≤ Real.exp (10 * Pm.D) := by
        apply Real.exp_le_exp.mpr
        have hl12 : Real.log 12 ≤ 3 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [exp_three_ge]
        rw [h.D_eq] at hE ⊢
        nlinarith

lemma Inp.betaU_front (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : Pm.K ≤ Pm.betaF l * Pm.U := by
  have hL := h.L0
  have hn := h.n_le_T
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hT1 := h.T1
  have hU := h.U_low
  have hL4 := h.L4'
  have hLT : Pm.L ≤ Pm.T := by
    rw [h.T_eq]; have := h.L_bounds; have := Real.add_one_le_exp Pm.H; linarith
  have hE0 : 0 ≤ Pm.E := by linarith [h.E_ge]
  -- β_l ≥ e^{-2E}/(L⁴ n²)
  have hb : Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) ≤ Pm.betaF l := by
    unfold PX.betaF
    rw [hL4]
    by_cases hl : l = 2
    · subst hl; rw [if_pos rfl]; push_cast; field_simp; ring_nf; rfl
    · rw [if_neg hl, mul_one]
      have hl3 : (2 : ℝ) ≤ (l : ℝ) - 1 := by
        have : (3 : ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
        linarith
      have he : Real.exp (-2 * Pm.E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have e : 1 / Pm.L ^ 4 * ((l : ℝ) - 1) / Pm.c.n * (Pm.L ^ 4 * Pm.c.n ^ 2) = ((l : ℝ) - 1) * Pm.c.n := by
        field_simp
      rw [e]
      nlinarith
  have hpos : 0 < Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) := by positivity
  calc Pm.K ≤ Pm.T ^ 2 := by
        rw [h.T_eq, ← Real.exp_nat_mul]
        refine le_trans h.K_le_exp (Real.exp_le_exp.mpr ?_)
        have := h.Hbig; push_cast; linarith
    _ ≤ Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) * (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)) := by
        have e : Real.exp (-2 * Pm.E) / (Pm.L ^ 4 * Pm.c.n ^ 2) * (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)) =
            Pm.T ^ 8 / (Pm.L ^ 4 * Pm.c.n ^ 2) * (Real.exp (-2 * Pm.E) * Real.exp (4 * Pm.E)) := by
          ring
        have he2 : Real.exp (-2 * Pm.E) * Real.exp (4 * Pm.E) = Real.exp (2 * Pm.E) := by
          rw [← Real.exp_add]; ring_nf
        rw [e, he2]
        have hq : Pm.T ^ 2 ≤ Pm.T ^ 8 / (Pm.L ^ 4 * Pm.c.n ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : Pm.L ^ 4 * (Pm.c.n : ℝ) ^ 2 ≤ Pm.T ^ 4 * Pm.T ^ 2 := by
            apply mul_le_mul (pow_le_pow_left₀ hL.le hLT 4) (pow_le_pow_left₀ (by positivity) hn 2)
              (by positivity) (by positivity)
          have hT0 : 0 < Pm.T := by linarith
          calc Pm.T ^ 2 * (Pm.L ^ 4 * Pm.c.n ^ 2) ≤ Pm.T ^ 2 * (Pm.T ^ 4 * Pm.T ^ 2) := by gcongr
            _ = Pm.T ^ 8 := by ring
        have h2 : (1 : ℝ) ≤ Real.exp (2 * Pm.E) := Real.one_le_exp (by linarith)
        have : 0 ≤ Pm.T ^ 8 / (Pm.L ^ 4 * Pm.c.n ^ 2) := by positivity
        nlinarith
    _ ≤ Pm.betaF l * Pm.U := mul_le_mul hb hU (by positivity) (le_trans hpos.le hb)

lemma Inp.betaU_back (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) (δ : ℝ) (hδ : 10 / (16 * Pm.L) ≤ δ) :
    Pm.K ≤ Pm.betaB l δ * Pm.U := by
  have hL := h.L0
  have hn := h.n_le_T
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hT1 := h.T1
  have hU := h.U_low
  have hLT : Pm.L ≤ Pm.T := by
    rw [h.T_eq]; have := h.L_bounds; have := Real.add_one_le_exp Pm.H; linarith
  have he0 := h.e0
  have heps0 : 0 < Pm.eps := lt_of_lt_of_le h.e0 h.eps0
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hb : eps₀ / (2 * Pm.T ^ 2) ≤ Pm.betaB l δ := by
    unfold PX.betaB
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : eps₀ * (10 / (16 * Pm.L)) ≤ Pm.eps * ((l : ℝ) - 1) * δ := by
      calc eps₀ * (10 / (16 * Pm.L)) ≤ Pm.eps * 1 * δ := by
            rw [mul_one]; exact mul_le_mul h.eps0 hδ (by positivity) heps0.le
        _ ≤ Pm.eps * ((l : ℝ) - 1) * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ0.le
            exact mul_le_mul_of_nonneg_left hl1 heps0.le
    have h2' : eps₀ * Pm.c.n ≤ eps₀ * (10 / (16 * Pm.L)) * (2 * Pm.T ^ 2) := by
      have e : eps₀ * (10 / (16 * Pm.L)) * (2 * Pm.T ^ 2) = eps₀ * (1.25 * Pm.T ^ 2 / Pm.L) := by
        field_simp; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ he0.le
      rw [le_div_iff₀ hL]
      have : (Pm.c.n : ℝ) * Pm.L ≤ Pm.T * Pm.T := mul_le_mul hn hLT hL.le (by linarith)
      nlinarith
    nlinarith
  have hT0 : 0 < Pm.T := by linarith
  have hpos : 0 < eps₀ / (2 * Pm.T ^ 2) := by positivity
  have hTe : 2 / eps₀ ≤ Pm.T ^ 4 := by
    rw [h.T_eq, ← Real.exp_nat_mul, ← Real.exp_log (show (0 : ℝ) < 2 / eps₀ by positivity),
      Real.exp_le_exp, Real.log_div (by norm_num) he0.ne']
    have h1 := h.logeps
    have h2 : Real.log (1 / eps₀) = -Real.log eps₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have := h.Hbig
    push_cast
    linarith
  calc Pm.K ≤ Pm.T ^ 2 := by
        rw [h.T_eq, ← Real.exp_nat_mul]
        refine le_trans h.K_le_exp (Real.exp_le_exp.mpr ?_)
        have := h.Hbig; push_cast; linarith
    _ ≤ eps₀ / (2 * Pm.T ^ 2) * Pm.T ^ (8 : ℕ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 2 ≤ eps₀ * Pm.T ^ 4 := by rw [div_le_iff₀ he0] at hTe; linarith
        have e : eps₀ * Pm.T ^ (8 : ℕ) = (eps₀ * Pm.T ^ 4) * Pm.T ^ 4 := by ring
        rw [e]
        have : 0 ≤ Pm.T ^ 4 := by positivity
        nlinarith
    _ ≤ Pm.betaB l δ * Pm.U := by
        apply mul_le_mul hb _ (by positivity) (le_trans hpos.le hb)
        refine le_trans ?_ hU
        have : (1 : ℝ) ≤ Real.exp (4 * Pm.E) := Real.one_le_exp (by linarith [h.E_ge])
        have : 0 ≤ Pm.T ^ (8 : ℕ) := by positivity
        nlinarith

lemma Inp.logk (j : Fin Pm.c.n) : 5.1 * (Pm.hstar : ℝ) + 82 ≤ Real.log (Pm.c.k j) := by
  have hk := (h.k_K j).1
  have hK := h.K_pos
  have hlK := h.logK.1
  have hlH := h.logH
  have hHb := h.Hbig
  have hhs := h.hstar_le
  have hLb := h.L_bounds
  have h1 : Real.log (0.99 * Pm.K) ≤ Real.log (Pm.c.k j) := Real.log_le_log (by positivity) hk
  rw [Real.log_mul (by norm_num) hK.ne'] at h1
  have h099 : -1 ≤ Real.log 0.99 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_gt_d9
    have : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

lemma Inp.p_ge (j : Fin Pm.c.n) : Real.exp (2 / 3 * Pm.H) ≤ Pm.c.p j := by
  have hX := h.Xw_pos
  have hp := (h.pw j).1
  refine le_trans ?_ hp
  rw [← Real.exp_log hX, Real.exp_le_exp, h.logXw]
  have := Real.log_nonneg h.CX1
  have := Real.log_nonneg h.logH1
  have := h.logH1
  nlinarith

lemma Inp.k_le_p (j : Fin Pm.c.n) : (Pm.c.k j : ℝ) ≤ (Pm.c.p j : ℝ) ^ ((2 : ℝ) / 3) := by
  have hp := h.p_ge j
  have hp0 : (0 : ℝ) < Pm.c.p j := lt_of_lt_of_le (Real.exp_pos _) hp
  have hk := (h.k_K j).2
  have hK := h.K_le_exp
  rw [Real.rpow_def_of_pos hp0]
  refine le_trans hk (le_trans hK (Real.exp_le_exp.mpr ?_))
  have := Real.log_le_log (Real.exp_pos _) hp
  rw [Real.log_exp] at this
  have := h.Hbig
  nlinarith

lemma Inp.k0_le (j : Fin Pm.c.n) : (k0 : ℝ) + 16 ≤ Pm.c.k j := by
  have hk := (h.k_K j).1
  have hK := h.K_ge_exp
  have hk0 := h.H.k0
  have : Real.exp (Pm.H / 4) ≤ 0.99 * Real.exp (0.33 * Pm.H) := by
    have : Real.exp (0.33 * Pm.H) = Real.exp (Pm.H / 4) * Real.exp (0.08 * Pm.H) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have h1 : 2 ≤ Real.exp (0.08 * Pm.H) := by
      have := Real.add_one_le_exp (0.08 * Pm.H); have := h.Hbig; linarith
    have := Real.exp_pos (Pm.H / 4)
    nlinarith
  linarith

lemma Inp.p0_le (j : Fin Pm.c.n) : (p0 : ℝ) ≤ Pm.c.p j := by
  refine le_trans h.H.p0 (le_trans (Real.exp_le_exp.mpr ?_) (h.p_ge j))
  have := h.Hbig; linarith

lemma Inp.logp_le (j : Fin Pm.c.n) : Real.log (Pm.c.p j) ≤ 2 * Pm.L := by
  have := (h.pw j).2.2.2
  have := h.w1
  have := h.L4000
  show Pm.Lj j ≤ 2 * Pm.L
  linarith

lemma Inp.k_dvd_U (j : Fin Pm.c.n) : Pm.c.k j ∣ Pm.U := by
  have hk1 : 1 ≤ Pm.c.k j := Pm.c.one_le_k j
  have hkK : Pm.c.k j ≤ ⌈Pm.K⌉₊ := by
    have := (h.k_K j).2
    exact_mod_cast le_trans this (Nat.le_ceil _)
  have h1 : Pm.c.k j ∣ lcmUpTo ⌈Pm.K⌉₊ := by
    unfold lcmUpTo
    exact Finset.dvd_lcm (s := Finset.Icc 1 ⌈Pm.K⌉₊) (f := id) (Finset.mem_Icc.2 ⟨hk1, hkK⟩)
  unfold PX.U
  exact Dvd.dvd.mul_left h1 _

end Inp

end PrimesXAux
end X
end SpherePack
