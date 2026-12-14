import SpherePack.ParamsX
import SpherePack.EntXAsym

/-!
# Basic sizes from `Good` for large `t = log T`
-/

open Finset Real

noncomputable section
namespace SpherePack.X.EntXAux

lemma xstar_cube : xstar ^ 3 = 2 * π / 91 := by
  unfold xstar
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma xstar_pos : 0 < xstar := by unfold xstar; positivity

lemma xstar_cube_bounds : 68 / 1000 ≤ xstar ^ 3 ∧ xstar ^ 3 ≤ 7 / 100 := by
  rw [xstar_cube]
  constructor
  · have := Real.pi_gt_d2; linarith
  · have := Real.pi_lt_d2; linarith

/-- the basic sizes -/
structure Basic (Pm : PX) (t : ℝ) : Prop where
  ht : 200000 ≤ t
  hT : Pm.T = Real.exp t
  hL1 : 2 / 3 * t - 1 ≤ Pm.L
  hL2 : Pm.L ≤ t
  hw0 : 0 < Pm.w
  hw1 : Pm.w ≤ 1
  hLj1 : ∀ j, Pm.L ≤ Pm.Lj j
  hLj2 : ∀ j, Pm.Lj j ≤ Pm.L + Pm.w
  hKcube : Pm.T = xstar ^ 3 * Pm.K ^ 3 * Pm.L
  hK0 : 0 < Pm.K
  hK1 : Real.exp (t / 4) ≤ Pm.K
  hK2 : Pm.K ≤ 3 * Real.exp (t / 3)
  hh1 : t / 200 - 1 ≤ (Pm.hstar : ℝ)
  hh2 : (Pm.hstar : ℝ) ≤ t / 100
  hE1 : 2 * Pm.L ≤ Pm.E
  hE2 : Pm.E ≤ Real.exp (6 / 100 * t)
  hkL1 : ∀ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.D
  hkL2 : ∀ j, Pm.D - Pm.E / 2 ≤ (Pm.c.k j : ℝ) * Pm.Lj j
  hn1 : 1 ≤ Pm.c.n
  hn2 : (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) ≤ Pm.T
  hn3 : Pm.T - 11 * Pm.D ≤ Pm.c.n * Pm.D
  heps0 : 0 < Pm.eps
  heps1 : Pm.eps ≤ 1 / 16
  hU : 1 ≤ Pm.U

lemma lcm_le (h : ℕ) : (lcmUpTo h : ℝ) ≤ Real.exp (54 / 10 * h) := by
  have hpos : (0 : ℝ) < lcmUpTo h := by
    have := Nat.lcmUpto_pos h
    unfold lcmUpTo; exact_mod_cast this
  have h1 : Real.log (lcmUpTo h) ≤ (Real.log 4 + 4) * h := by
    have := Chebyshev.psi_le_const_mul_self (x := (h : ℝ)) (by positivity)
    rw [Chebyshev.psi_eq_psi_coe_floor, Nat.floor_natCast, Chebyshev.psi_eq_log_lcmUpto] at this
    exact this
  have h2 : Real.log 4 + 4 ≤ 54 / 10 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.2
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  nlinarith

lemma lcm_ge (h : ℕ) : (1 : ℝ) ≤ lcmUpTo h := by
  have := Nat.lcmUpto_pos h
  unfold lcmUpTo; exact_mod_cast this

section
variable (Pm : PX) {Cerr eps₀ CXmax : ℝ}

lemma t_facts (hT1 : 1 < Pm.T) (r1 : 200000 ≤ Real.log Pm.T) :
    Pm.T = Real.exp (Real.log Pm.T) ∧ 1 ≤ Real.log (Real.log Pm.T) ∧
      Real.log (Real.log Pm.T) ≤ Real.log Pm.T ∧ 0 < Pm.w ∧ Pm.w ≤ 1 := by
  set t := Real.log Pm.T with ht
  have hT0 : 0 < Pm.T := by linarith
  have hlogt : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]; apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hlogt2 : Real.log t ≤ t := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < t); linarith
  have hw : Pm.w = 1 / Real.log t := rfl
  refine ⟨(Real.exp_log hT0).symm, hlogt, hlogt2, by rw [hw]; positivity, ?_⟩
  rw [hw, div_le_one (by linarith)]; exact hlogt

lemma X_bounds (hCX1 : 1 ≤ Pm.CX) (hCX : Pm.CX ≤ CXmax) (hT1 : 1 < Pm.T)
    (r1 : 200000 ≤ Real.log Pm.T) :
    Real.exp (2 / 3 * Real.log Pm.T) ≤ Pm.Xw ∧
      Pm.Xw ≤ CXmax * Real.exp (2 / 3 * Real.log Pm.T) * (Real.log Pm.T) ^ 2 := by
  obtain ⟨-, hlogt, hlogt2, -, -⟩ := t_facts Pm hT1 r1
  set t := Real.log Pm.T with ht
  have hT0 : 0 < Pm.T := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hH : Pm.H = t := rfl
  have hT23 : Pm.T ^ ((2 : ℝ) / 3) = Real.exp (2 / 3 * t) := by
    rw [Real.rpow_def_of_pos hT0, ← ht]; ring_nf
  have hH13a : (1 : ℝ) ≤ Pm.H ^ ((1 : ℝ) / 3) := by rw [hH]; exact Real.one_le_rpow ht1 (by norm_num)
  have hH13b : Pm.H ^ ((1 : ℝ) / 3) ≤ t := by rw [hH]; exact Real.rpow_le_self_of_one_le ht1 (by norm_num)
  have hlogH : Real.log Pm.H = Real.log t := by rw [hH]
  have he := Real.exp_pos (2 / 3 * t)
  unfold PX.Xw
  rw [hT23, hlogH]
  constructor
  · have hc0 : 0 ≤ Pm.CX := by linarith
    have hH0 : 0 ≤ Pm.H ^ ((1 : ℝ) / 3) := le_trans zero_le_one hH13a
    have h1 : 1 * Real.exp (2 / 3 * t) * 1 * 1 ≤
        Pm.CX * Real.exp (2 / 3 * t) * Pm.H ^ ((1 : ℝ) / 3) * Real.log t :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hCX1 he.le) hH13a (by norm_num)
        (mul_nonneg hc0 he.le)) hlogt (by norm_num) (mul_nonneg (mul_nonneg hc0 he.le) hH0)
    linarith
  · have hCm : 0 ≤ CXmax := by linarith
    have ht0 : 0 ≤ t := by linarith
    calc Pm.CX * Real.exp (2 / 3 * t) * Pm.H ^ ((1 : ℝ) / 3) * Real.log t
        ≤ CXmax * Real.exp (2 / 3 * t) * t * t := by
          apply mul_le_mul _ hlogt2 (by linarith) (mul_nonneg (mul_nonneg hCm he.le) ht0)
          apply mul_le_mul _ hH13b (le_trans zero_le_one hH13a) (mul_nonneg hCm he.le)
          exact mul_le_mul_of_nonneg_right hCX he.le
      _ = CXmax * Real.exp (2 / 3 * t) * t ^ 2 := by ring

lemma L_bounds (hG : ∀ j, Pm.Xw ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ 16 * Pm.Xw ∧ Pm.L ≤ Pm.Lj j ∧
      Pm.Lj j ≤ Pm.L + Pm.w) (hn1 : 1 ≤ Pm.c.n) (hCX1 : 1 ≤ Pm.CX) (hCX : Pm.CX ≤ CXmax)
    (hT1 : 1 < Pm.T) (r1 : 200000 ≤ Real.log Pm.T)
    (r3 : 16 * CXmax * (Real.log Pm.T + 1) ^ 2 ≤ Real.exp (1 / 3 * Real.log Pm.T)) :
    2 / 3 * Real.log Pm.T - 1 ≤ Pm.L ∧ Pm.L ≤ Real.log Pm.T := by
  obtain ⟨-, -, -, -, hw1⟩ := t_facts Pm hT1 r1
  obtain ⟨hXlo, hXhi⟩ := X_bounds Pm hCX1 hCX hT1 r1
  set t := Real.log Pm.T with ht
  set j0 : Fin Pm.c.n := ⟨0, hn1⟩
  obtain ⟨hpj1, hpj2, hLj1, hLj2⟩ := hG j0
  have hXpos : 0 < Pm.Xw := lt_of_lt_of_le (Real.exp_pos _) hXlo
  have hLj0lo : 2 / 3 * t ≤ Pm.Lj j0 := by
    unfold PX.Lj
    rw [← Real.log_exp (2 / 3 * t)]
    exact Real.log_le_log (Real.exp_pos _) (hXlo.trans hpj1)
  have hLj0hi : Pm.Lj j0 ≤ t := by
    unfold PX.Lj
    have hp0 : (0 : ℝ) < Pm.c.p j0 := lt_of_lt_of_le hXpos hpj1
    rw [← Real.log_exp t]
    apply Real.log_le_log hp0
    have hCXm : 0 ≤ CXmax := by linarith
    have h3 : 16 * CXmax * t ^ 2 ≤ Real.exp (1 / 3 * t) := by
      have h4 : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 16 * CXmax)
      linarith
    have e : Real.exp t = Real.exp (1 / 3 * t) * Real.exp (2 / 3 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc (Pm.c.p j0 : ℝ) ≤ 16 * Pm.Xw := hpj2
      _ ≤ 16 * (CXmax * Real.exp (2 / 3 * t) * t ^ 2) := by linarith
      _ = (16 * CXmax * t ^ 2) * Real.exp (2 / 3 * t) := by ring
      _ ≤ Real.exp (1 / 3 * t) * Real.exp (2 / 3 * t) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp t := e.symm
  exact ⟨by linarith, le_trans hLj1 hLj0hi⟩

lemma K_bounds (hT1 : 1 < Pm.T) (r1 : 200000 ≤ Real.log Pm.T)
    (r4 : 1 * (Real.log Pm.T + 1) ^ 3 ≤ Real.exp (1 / 4 * Real.log Pm.T))
    (hL1 : 2 / 3 * Real.log Pm.T - 1 ≤ Pm.L) (hL2 : Pm.L ≤ Real.log Pm.T) :
    Pm.T = xstar ^ 3 * Pm.K ^ 3 * Pm.L ∧ 0 < Pm.K ∧ Real.exp (Real.log Pm.T / 4) ≤ Pm.K ∧
      Pm.K ≤ 3 * Real.exp (Real.log Pm.T / 3) := by
  obtain ⟨hT, -, -, -, -⟩ := t_facts Pm hT1 r1
  set t := Real.log Pm.T with ht
  have hT0 : 0 < Pm.T := by linarith
  have hL0 : 0 < Pm.L := by linarith
  have hx := xstar_cube_bounds
  have hxs := xstar_pos
  have hB0 : Pm.B0 ^ 3 = Pm.T / Pm.L := by
    unfold PX.B0
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hK0 : 0 < Pm.K := by unfold PX.K PX.B0; positivity
  have hKcube : Pm.T = xstar ^ 3 * Pm.K ^ 3 * Pm.L := by
    have : Pm.K ^ 3 = Pm.B0 ^ 3 / xstar ^ 3 := by unfold PX.K; rw [div_pow]
    rw [this, hB0]; field_simp
  refine ⟨hKcube, hK0, ?_, ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have h1 : Pm.K ^ 3 < Real.exp (t / 4) ^ 3 := pow_lt_pow_left₀ hc hK0.le (by norm_num)
    have e : Real.exp (t / 4) ^ 3 = Real.exp (3 / 4 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [e] at h1
    have h2 : Pm.T ≤ 7 / 100 * Real.exp (3 / 4 * t) * t := by
      rw [hKcube]
      apply mul_le_mul _ hL2 hL0.le (by positivity)
      exact mul_le_mul hx.2 h1.le (by positivity) (by norm_num)
    have h3 : t ≤ Real.exp (1 / 4 * t) := by
      have : t + 1 ≤ (t + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h4 : 7 / 100 * Real.exp (3 / 4 * t) * t < Real.exp t := by
      have e2 : Real.exp t = Real.exp (3 / 4 * t) * Real.exp (1 / 4 * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [e2]
      have h5 := Real.exp_pos (3 / 4 * t)
      have h6 : 7 / 100 * Real.exp (3 / 4 * t) * t ≤ 7 / 100 * Real.exp (3 / 4 * t) * Real.exp (1 / 4 * t) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 0 < Real.exp (3 / 4 * t) * Real.exp (1 / 4 * t) := by positivity
      linarith
    linarith
  · by_contra hc
    rw [not_le] at hc
    have h1 : (3 * Real.exp (t / 3)) ^ 3 < Pm.K ^ 3 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
    have e : (3 * Real.exp (t / 3)) ^ 3 = 27 * Real.exp t := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [e] at h1
    have hL1' : (1 : ℝ) ≤ Pm.L := by linarith
    have h2 : 68 / 1000 * (27 * Real.exp t) * 1 ≤ Pm.T := by
      rw [hKcube]
      apply mul_le_mul _ hL1' (by norm_num) (by positivity)
      exact mul_le_mul hx.1 h1.le (by positivity) (by positivity)
    rw [hT] at h2
    have := Real.exp_pos t
    linarith

lemma h_bounds (hL1 : 2 / 3 * Real.log Pm.T - 1 ≤ Pm.L) (hL2 : Pm.L ≤ Real.log Pm.T)
    (r1 : 200000 ≤ Real.log Pm.T) :
    Real.log Pm.T / 200 - 1 ≤ (Pm.hstar : ℝ) ∧ (Pm.hstar : ℝ) ≤ Real.log Pm.T / 100 := by
  have hL0 : 0 ≤ Pm.L / 100 := by apply div_nonneg _ (by norm_num); linarith
  constructor
  · unfold PX.hstar
    have := Nat.lt_floor_add_one (Pm.L / 100)
    linarith
  · unfold PX.hstar
    have := Nat.floor_le hL0
    linarith

lemma E_bounds (hT1 : 1 < Pm.T) (r1 : 200000 ≤ Real.log Pm.T)
    (r2 : 2 * (Real.log Pm.T + 1) ^ 1 ≤ Real.exp (6 / 1000 * Real.log Pm.T))
    (hL1 : 2 / 3 * Real.log Pm.T - 1 ≤ Pm.L) (hL2 : Pm.L ≤ Real.log Pm.T)
    (hh2 : (Pm.hstar : ℝ) ≤ Real.log Pm.T / 100) :
    2 * Pm.L ≤ Pm.E ∧ Pm.E ≤ Real.exp (6 / 100 * Real.log Pm.T) := by
  obtain ⟨-, -, -, hw0, hw1⟩ := t_facts Pm hT1 r1
  set t := Real.log Pm.T with ht
  have hDh1 := lcm_ge Pm.hstar
  have hDh2 := lcm_le Pm.hstar
  have hL0 : 0 < Pm.L := by linarith
  constructor
  · unfold PX.E PX.Dh PX.Lp
    have h1 : 2 * 1 * Pm.L ≤ 2 * (lcmUpTo Pm.hstar : ℝ) * (Pm.L + Pm.w) :=
      mul_le_mul (by linarith) (by linarith) hL0.le (by positivity)
    linarith
  · unfold PX.E PX.Dh PX.Lp
    have h1 : Real.exp (54 / 10 * (Pm.hstar : ℝ)) ≤ Real.exp (54 / 1000 * t) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : 2 * (lcmUpTo Pm.hstar : ℝ) * (Pm.L + Pm.w) ≤ 2 * Real.exp (54 / 1000 * t) * (t + 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have e : Real.exp (6 / 100 * t) = Real.exp (54 / 1000 * t) * Real.exp (6 / 1000 * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have h3 := Real.exp_pos (54 / 1000 * t)
    have r2' : 2 * (t + 1) ≤ Real.exp (6 / 1000 * t) := by simpa using r2
    have h4 : Real.exp (54 / 1000 * t) * (2 * (t + 1)) ≤ Real.exp (54 / 1000 * t) * Real.exp (6 / 1000 * t) :=
      mul_le_mul_of_nonneg_left r2' h3.le
    linarith

lemma kL_bounds (hp : ∀ j, Pm.Xw ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ 16 * Pm.Xw ∧ Pm.L ≤ Pm.Lj j ∧
      Pm.Lj j ≤ Pm.L + Pm.w) (hk : ∀ j, Pm.c.k j = Pm.Dh * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊)
    (hL0 : 0 < Pm.L) (hK0 : 0 < Pm.K) (j : Fin Pm.c.n) :
    (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.D ∧ Pm.D - Pm.E / 2 ≤ (Pm.c.k j : ℝ) * Pm.Lj j := by
  obtain ⟨-, -, hl1, hl2⟩ := hp j
  have hLj : 0 < Pm.Lj j := by linarith
  have hDh1 := lcm_ge Pm.hstar
  have hDh0 : (0 : ℝ) < Pm.Dh := by unfold PX.Dh; linarith
  have hD0 : 0 ≤ Pm.D := by unfold PX.D; positivity
  rw [hk j]
  push_cast
  constructor
  · have h1 : (⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊ : ℝ) ≤ Pm.D / Pm.Lj j / Pm.Dh :=
      Nat.floor_le (by positivity)
    have h2 : (Pm.Dh : ℝ) * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊ ≤ Pm.D / Pm.Lj j := by
      have := mul_le_mul_of_nonneg_left h1 hDh0.le
      rwa [mul_div_cancel₀ _ hDh0.ne'] at this
    have := mul_le_mul_of_nonneg_right h2 hLj.le
    rwa [div_mul_cancel₀ _ hLj.ne'] at this
  · have h1 : Pm.D / Pm.Lj j / Pm.Dh - 1 < (⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : Pm.D / Pm.Lj j - Pm.Dh ≤ (Pm.Dh : ℝ) * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊ := by
      have := mul_le_mul_of_nonneg_left h1.le hDh0.le
      rw [mul_sub, mul_div_cancel₀ _ hDh0.ne', mul_one] at this
      exact this
    have h3 := mul_le_mul_of_nonneg_right h2 hLj.le
    rw [sub_mul, div_mul_cancel₀ _ hLj.ne'] at h3
    have hE : Pm.E / 2 = Pm.Dh * Pm.Lp := by unfold PX.E; ring
    have h4 : (Pm.Dh : ℝ) * Pm.Lj j ≤ Pm.Dh * Pm.Lp := by
      unfold PX.Lp; exact mul_le_mul_of_nonneg_left hl2 hDh0.le
    linarith

lemma U_ge (hT1 : 1 < Pm.T) : 1 ≤ Pm.U := by
  unfold PX.U
  have h1 : 1 ≤ ⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ := by
    rw [Nat.one_le_ceil_iff]
    have : 1 ≤ Pm.T ^ (8 : ℕ) := one_le_pow₀ hT1.le
    have : 0 < Real.exp (4 * Pm.E) := Real.exp_pos _
    have : 0 < Pm.T ^ (8 : ℕ) := by positivity
    positivity
  have h2 : 1 ≤ lcmUpTo ⌈Pm.K⌉₊ := by
    have := Nat.lcmUpto_pos ⌈Pm.K⌉₊
    unfold lcmUpTo; exact this
  exact one_le_mul h1 h2

end

theorem basic_of_good {Cerr eps₀ CXmax : ℝ} (Pm : PX) (d : ℕ) (hG : Pm.Good d)
    (hCX : Pm.CX ≤ CXmax) (hT1 : 1 < Pm.T) (hR : Reg Cerr eps₀ CXmax (Real.log Pm.T)) :
    Basic Pm (Real.log Pm.T) := by
  obtain ⟨-, hCX1, heps0, heps1, hn1, hp, hk, hs1, hs2, -, -, -⟩ := hG
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hR
  obtain ⟨hT, -, -, hw0, hw1⟩ := t_facts Pm hT1 r1
  obtain ⟨hL1, hL2⟩ := L_bounds Pm hp hn1 hCX1 hCX hT1 r1 r3
  have hL0 : 0 < Pm.L := by linarith
  obtain ⟨hKcube, hK0, hK1, hK2⟩ := K_bounds Pm hT1 r1 r4 hL1 hL2
  obtain ⟨hh1, hh2⟩ := h_bounds Pm hL1 hL2 r1
  obtain ⟨hE1, hE2⟩ := E_bounds Pm hT1 r1 r2 hL1 hL2 hh2
  have hkL := kL_bounds Pm hp hk hL0 hK0
  have hn2 : (Pm.c.n : ℝ) * (Pm.D - Pm.E / 2) ≤ Pm.T := by
    have h1 : ∑ _j : Fin Pm.c.n, (Pm.D - Pm.E / 2) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j :=
      Finset.sum_le_sum (fun j _ => (hkL j).2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hD0 : 0 ≤ 10 * Pm.D := by unfold PX.D; positivity
    linarith
  have hn3 : Pm.T - 11 * Pm.D ≤ Pm.c.n * Pm.D := by
    have h1 : ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ ∑ _j : Fin Pm.c.n, Pm.D :=
      Finset.sum_le_sum (fun j _ => (hkL j).1)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  exact
    { ht := r1, hT := hT, hL1 := hL1, hL2 := hL2, hw0 := hw0, hw1 := hw1
      hLj1 := fun j => (hp j).2.2.1, hLj2 := fun j => (hp j).2.2.2
      hKcube := hKcube, hK0 := hK0, hK1 := hK1, hK2 := hK2, hh1 := hh1, hh2 := hh2
      hE1 := hE1, hE2 := hE2, hkL1 := fun j => (hkL j).1, hkL2 := fun j => (hkL j).2
      hn1 := hn1, hn2 := hn2, hn3 := hn3, heps0 := heps0, heps1 := heps1, hU := U_ge Pm hT1 }

end SpherePack.X.EntXAux
