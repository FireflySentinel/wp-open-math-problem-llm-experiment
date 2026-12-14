import SpherePack.AsyXAux
import SpherePack.PrimesX

/-!
# Parameter estimates used in AsyX.lean (the proof with explicit constants, sections 2.1-2.2, 4.1)

With C_X bounded and T large: L ≥ 12, n ≤ T, M Q^10 ≤ d (from (6)), U ≤ Q^2 (log D_m ≤ (log 4 + 4) m,
Mathlib's Chebyshev bound), T^4 ≤ Q, p_j^2 ≥ T; from PrimesX.good_facts: u is monotone and
u_I ≤ U ∏_{j ∈ I} p_j^{k_j - 2}.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace AsyXAux

lemma lcmUpTo_le_exp (m : ℕ) : (lcmUpTo m : ℝ) ≤ Real.exp (27 / 5 * m) := by
  have hpos : (0 : ℝ) < (lcmUpTo m : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos m)
  have h1 : Real.log (lcmUpTo m : ℝ) = Chebyshev.psi m := (Chebyshev.psi_eq_log_lcmUpto m).symm
  have h2 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) m)
  have h3 : Real.log 4 < 7 / 5 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 := mul_le_mul_of_nonneg_right (by linarith : Real.log 4 + 4 ≤ 27 / 5) hm
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [h1]
  linarith

lemma xstar_pos : 0 < xstar := Real.rpow_pos_of_pos (by positivity) _

lemma xstar_le_one : xstar ≤ 1 :=
  Real.rpow_le_one (by positivity)
    (by rw [div_le_one (by norm_num)]; linarith [Real.pi_le_four]) (by norm_num)

set_option maxHeartbeats 1000000 in
theorem params (CXmax : ℝ) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (d : ℕ) (Pm : PX), Pm.Good d → Pm.CX ≤ CXmax →
    T₀ ≤ Pm.T →
    12 ≤ Pm.L ∧ (Pm.c.n : ℝ) ≤ Pm.T ∧ (Pm.c.M : ℝ) * Pm.Q ^ 10 ≤ d ∧ (Pm.U : ℝ) ≤ Pm.Q ^ 2 ∧
    Pm.T ^ 4 ≤ Pm.Q ∧ (∀ j, Pm.T ≤ (Pm.c.p j : ℝ) ^ 2) ∧ 0 ≤ Pm.E := by
  obtain ⟨CXm, hCXm1, hCXm⟩ : ∃ CXm : ℝ, 1 ≤ CXm ∧ CXmax ≤ CXm :=
    ⟨max CXmax 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = Real.log (16 * CXm) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; exact Real.log_nonneg (by linarith)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = max 16 (16 * (c1 + 19) * Real.exp (c1 / 18)) := ⟨_, rfl⟩
  have ht₀16 : (16 : ℝ) ≤ t₀ := by rw [ht₀]; exact le_max_left _ _
  have ht₀c : 16 * (c1 + 19) * Real.exp (c1 / 18) ≤ t₀ := by rw [ht₀]; exact le_max_right _ _
  refine ⟨t₀ ^ 9, one_le_pow₀ (by linarith), ?_⟩
  intro d Pm hgood hCX hT₀
  obtain ⟨hT, hCX1, -, -, hn1, hp, -, -, hsum_hi, -, -, -⟩ := hgood
  have hT1 : 1 ≤ Pm.T := le_trans (one_le_pow₀ (by linarith)) hT₀
  have hT0 : 0 < Pm.T := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Pm.T ^ ((1 : ℝ) / 9) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [htdef]; exact Real.rpow_nonneg hT0.le _
  have htT : t ^ 9 = Pm.T := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have htt₀ : t₀ ≤ t := by
    have h1 : t₀ = (t₀ ^ 9) ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h1, htdef]
    exact Real.rpow_le_rpow (by positivity) hT₀ (by norm_num)
  have ht16 : 16 ≤ t := le_trans ht₀16 htt₀
  have htc : 16 * (c1 + 19) * Real.exp (c1 / 18) ≤ t := le_trans ht₀c htt₀
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have htt : 256 ≤ t * t := by nlinarith
  have h256 : 256 * t ≤ t ^ 3 := by
    calc 256 * t ≤ (t * t) * t := mul_le_mul_of_nonneg_right htt htpos.le
      _ = t ^ 3 := by ring
  -- logarithms
  have hlogT : Real.log Pm.T = 9 * Real.log t := by rw [← htT, Real.log_pow]; norm_num
  have hlogt1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have hlogT9 : Real.log Pm.T ≤ 9 * t := by rw [hlogT]; linarith
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlog2' : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have hlogt16 : (27 / 10 : ℝ) ≤ Real.log t := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) ht16
    linarith
  -- H and w
  have hH3 : 3 ≤ Pm.H := by
    show 3 ≤ Real.log Pm.T
    rw [hlogT]; linarith
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hlogH : 1 ≤ Real.log Pm.H := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hw0 : 0 < Pm.w := by
    show 0 < 1 / Real.log Pm.H; exact div_pos one_pos (by linarith)
  have hw1 : Pm.w ≤ 1 := by
    show 1 / Real.log Pm.H ≤ 1; rw [div_le_one (by linarith)]; exact hlogH
  -- powers of T
  have hT23 : Pm.T ^ ((2 : ℝ) / 3) = t ^ 6 := by
    rw [← htT, ← Real.rpow_natCast t 9, ← Real.rpow_mul ht0]; norm_num
  have hT13 : Pm.T ^ ((1 : ℝ) / 3) = t ^ 3 := by
    rw [← htT, ← Real.rpow_natCast t 9, ← Real.rpow_mul ht0]; norm_num
  -- Xw
  have hH1 : 1 ≤ Pm.H := by linarith
  have h6 : 0 < t ^ 6 := by positivity
  have hXw_lo : t ^ 6 ≤ Pm.Xw := by
    show t ^ 6 ≤ Pm.CX * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) * Real.log Pm.H
    rw [hT23]
    have h1 : 1 ≤ Pm.H ^ ((1 : ℝ) / 3) := Real.one_le_rpow hH1 (by norm_num)
    have a0 : 0 ≤ Pm.CX * t ^ 6 := mul_nonneg (by linarith) h6.le
    have a1 : t ^ 6 ≤ Pm.CX * t ^ 6 := le_mul_of_one_le_left h6.le hCX1
    have a2 : Pm.CX * t ^ 6 ≤ Pm.CX * t ^ 6 * Pm.H ^ ((1 : ℝ) / 3) := le_mul_of_one_le_right a0 h1
    have a3 : Pm.CX * t ^ 6 * Pm.H ^ ((1 : ℝ) / 3) ≤
        Pm.CX * t ^ 6 * Pm.H ^ ((1 : ℝ) / 3) * Real.log Pm.H :=
      le_mul_of_one_le_right (mul_nonneg a0 (by linarith)) hlogH
    linarith
  have hHT : Pm.H ≤ Pm.T := by
    show Real.log Pm.T ≤ Pm.T; have := Real.log_le_sub_one_of_pos hT0; linarith
  have hXw_hi : Pm.Xw ≤ CXm * Pm.T ^ 2 := by
    show Pm.CX * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) * Real.log Pm.H ≤ CXm * Pm.T ^ 2
    have h1 : Pm.H ^ ((1 : ℝ) / 3) ≤ Pm.T ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) hHT (by norm_num)
    have h2 : Real.log Pm.H ≤ Pm.T := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < Pm.H); linarith
    have h3 : Pm.T ^ ((2 : ℝ) / 3) * Pm.T ^ ((1 : ℝ) / 3) = Pm.T := by
      rw [← Real.rpow_add hT0]; norm_num
    have hA : 0 ≤ Pm.T ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hT0.le _
    have hB : 0 ≤ Pm.H ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    have hlogH0 : 0 ≤ Real.log Pm.H := by linarith
    have s1 : Pm.CX * Pm.T ^ ((2 : ℝ) / 3) ≤ CXm * Pm.T ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (le_trans hCX hCXm) hA
    have s2 : Pm.CX * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) ≤
        CXm * Pm.T ^ ((2 : ℝ) / 3) * Pm.T ^ ((1 : ℝ) / 3) :=
      mul_le_mul s1 h1 hB (mul_nonneg (by linarith) hA)
    have s3 := mul_le_mul s2 h2 hlogH0
      (mul_nonneg (mul_nonneg (by linarith) hA) (Real.rpow_nonneg hT0.le _))
    calc _ ≤ CXm * Pm.T ^ ((2 : ℝ) / 3) * Pm.T ^ ((1 : ℝ) / 3) * Pm.T := s3
      _ = CXm * (Pm.T ^ ((2 : ℝ) / 3) * Pm.T ^ ((1 : ℝ) / 3)) * Pm.T := by ring
      _ = CXm * Pm.T ^ 2 := by rw [h3]; ring
  -- a prime and the bounds on L
  have j0 : Fin Pm.c.n := ⟨0, hn1⟩
  have hpj_lo : ∀ j, t ^ 6 ≤ (Pm.c.p j : ℝ) := fun j => le_trans hXw_lo (hp j).1
  have hL12 : 12 ≤ Pm.L := by
    have h1 := (hp j0).2.2.2
    have h2 : Real.log (t ^ 6) ≤ Pm.Lj j0 := Real.log_le_log h6 (hpj_lo j0)
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hLlog : Pm.L ≤ c1 + 2 * Real.log Pm.T := by
    have h1 := (hp j0).2.2.1
    have hXw0 : 0 < Pm.Xw := lt_of_lt_of_le h6 hXw_lo
    have h2 : Pm.Lj j0 ≤ Real.log (16 * Pm.Xw) :=
      Real.log_le_log (lt_of_lt_of_le h6 (hpj_lo j0)) (hp j0).2.1
    have h3 : Real.log (16 * Pm.Xw) ≤ Real.log (16 * (CXm * Pm.T ^ 2)) :=
      Real.log_le_log (mul_pos (by norm_num) hXw0) (by linarith)
    have h4 : Real.log (16 * (CXm * Pm.T ^ 2)) = c1 + 2 * Real.log Pm.T := by
      rw [← mul_assoc, Real.log_mul (mul_pos (by norm_num) (by linarith)).ne'
        (pow_pos hT0 2).ne', Real.log_pow, hc1]
      push_cast; ring
    linarith
  have hLt : Pm.L ≤ c1 + 18 * t := by linarith
  have hct : c1 + 19 ≤ t := by
    have h1 : 1 ≤ Real.exp (c1 / 18) := Real.one_le_exp (by positivity)
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 16 * (c1 + 19))
    linarith
  have hLT : Pm.L ≤ Pm.T := by
    rw [← htT]
    have h1 : t ^ 2 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hct htpos.le
    have h3 := mul_le_mul_of_nonneg_left ht1 hc10
    linarith
  -- K and D
  have hxs0 := xstar_pos
  have hxs1 := xstar_le_one
  have hL0 : 0 < Pm.L := by linarith
  have hB0 : Pm.B0 = Pm.T ^ ((1 : ℝ) / 3) / Pm.L ^ ((1 : ℝ) / 3) := Real.div_rpow hT0.le hL0.le _
  have hL13 : Pm.L ^ ((1 : ℝ) / 3) ≤ Pm.L := by
    calc Pm.L ^ ((1 : ℝ) / 3) ≤ Pm.L ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Pm.L := Real.rpow_one _
  have hL13pos : 0 < Pm.L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL0 _
  have hB0L : t ^ 3 ≤ Pm.B0 * Pm.L := by
    rw [hB0, hT13, div_mul_eq_mul_div, le_div_iff₀ hL13pos]
    exact mul_le_mul_of_nonneg_left hL13 (by positivity)
  have hB0nn : 0 ≤ Pm.B0 := Real.rpow_nonneg (div_nonneg hT0.le hL0.le) _
  have hDB : Pm.B0 * Pm.L ≤ Pm.D := by
    show Pm.B0 * Pm.L ≤ Pm.B0 / xstar * Pm.L
    rw [div_mul_eq_mul_div, le_div_iff₀ hxs0]
    exact mul_le_of_le_one_right (mul_nonneg hB0nn hL0.le) hxs1
  have hDt3 : t ^ 3 ≤ Pm.D := le_trans hB0L hDB
  have hK1 : 1 ≤ Pm.K := by
    show 1 ≤ Pm.B0 / xstar
    have h1 : 1 ≤ Pm.B0 :=
      Real.one_le_rpow (by rw [le_div_iff₀ hL0, one_mul]; exact hLT) (by norm_num)
    rw [le_div_iff₀ hxs0, one_mul]; linarith
  have hDK : Pm.D = Pm.K * Pm.L := rfl
  -- D_{h_*} and E
  have hDh : (Pm.Dh : ℝ) ≤ Real.exp (c1 / 18) * t := by
    have h1 := lcmUpTo_le_exp Pm.hstar
    have h2 : (Pm.hstar : ℝ) ≤ Pm.L / 100 := Nat.floor_le (div_nonneg hL0.le (by norm_num))
    have h3 : Real.exp (Pm.L / 18) ≤ Real.exp (c1 / 18) * t := by
      have e1 : t = Real.exp (Real.log Pm.T / 9) := by
        rw [htdef, Real.rpow_def_of_pos hT0]; congr 1; ring
      rw [e1, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    calc (Pm.Dh : ℝ) = (lcmUpTo Pm.hstar : ℝ) := rfl
      _ ≤ Real.exp (27 / 5 * Pm.hstar) := h1
      _ ≤ Real.exp (Pm.L / 18) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := h3
  have hLp : Pm.Lp ≤ (c1 + 19) * t := by
    show Pm.L + Pm.w ≤ (c1 + 19) * t
    have := mul_le_mul_of_nonneg_left ht1 hc10
    linarith
  have hLp0 : 0 ≤ Pm.Lp := by show 0 ≤ Pm.L + Pm.w; linarith
  have hDh0 : (0 : ℝ) ≤ Pm.Dh := Nat.cast_nonneg _
  have hE0 : 0 ≤ Pm.E := by
    show 0 ≤ 2 * (Pm.Dh : ℝ) * Pm.Lp
    exact mul_nonneg (mul_nonneg (by norm_num) hDh0) hLp0
  have h4E : 4 * Pm.E ≤ t ^ 3 / 2 := by
    show 4 * (2 * (Pm.Dh : ℝ) * Pm.Lp) ≤ t ^ 3 / 2
    have h1 : (Pm.Dh : ℝ) * Pm.Lp ≤ (Real.exp (c1 / 18) * t) * ((c1 + 19) * t) :=
      mul_le_mul hDh hLp hLp0 (mul_nonneg (Real.exp_pos _).le ht0)
    have h3 : (16 * (c1 + 19) * Real.exp (c1 / 18)) * t ^ 2 ≤ t * t ^ 2 :=
      mul_le_mul_of_nonneg_right htc (by positivity)
    have e1 : 4 * (2 * (Pm.Dh : ℝ) * Pm.Lp) = 8 * ((Pm.Dh : ℝ) * Pm.Lp) := by ring
    have e2 : 8 * ((Real.exp (c1 / 18) * t) * ((c1 + 19) * t)) =
        (16 * (c1 + 19) * Real.exp (c1 / 18)) * t ^ 2 / 2 := by ring
    have e3 : t * t ^ 2 = t ^ 3 := by ring
    rw [e1]
    linarith
  have hlog2T : Real.log 2 + 8 * Real.log Pm.T ≤ t ^ 3 / 2 := by linarith
  -- U ≤ Q^2
  have hU : (Pm.U : ℝ) ≤ Pm.Q ^ 2 := by
    have hy1 : 1 ≤ Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (Real.one_le_exp (by linarith))
    have hceil : (⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ : ℝ) ≤
        2 * (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)) := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E))
      linarith
    have h2y : 2 * (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)) =
        Real.exp (Real.log 2 + 8 * Real.log Pm.T + 4 * Pm.E) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos,
        show (8 : ℝ) * Real.log Pm.T = ((8 : ℕ) : ℝ) * Real.log Pm.T by norm_num, Real.exp_nat_mul,
        Real.exp_log hT0]
      ring
    have hKc : (⌈Pm.K⌉₊ : ℝ) ≤ Pm.K + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hlcm : (lcmUpTo ⌈Pm.K⌉₊ : ℝ) ≤ Real.exp Pm.D := by
      refine le_trans (lcmUpTo_le_exp _) (Real.exp_le_exp.mpr ?_)
      rw [hDK]
      have := mul_le_mul_of_nonneg_left hL12 (by linarith : (0 : ℝ) ≤ Pm.K)
      linarith
    have hA : (⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ : ℝ) ≤ Real.exp Pm.D := by
      rw [h2y] at hceil; exact le_trans hceil (Real.exp_le_exp.mpr (by linarith))
    show ((⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ * lcmUpTo ⌈Pm.K⌉₊ : ℕ) : ℝ) ≤ Real.exp Pm.D ^ 2
    push_cast
    rw [sq]
    exact mul_le_mul hA hlcm (Nat.cast_nonneg _) (Real.exp_pos _).le
  -- Q ≥ T^4
  have hQ4 : Pm.T ^ 4 ≤ Pm.Q := by
    have e : Pm.T ^ 4 = Real.exp (4 * Real.log Pm.T) := by
      rw [show (4 : ℝ) * Real.log Pm.T = ((4 : ℕ) : ℝ) * Real.log Pm.T by norm_num, Real.exp_nat_mul,
        Real.exp_log hT0]
    show Pm.T ^ 4 ≤ Real.exp Pm.D
    rw [e]; apply Real.exp_le_exp.mpr
    linarith
  -- n ≤ T
  have hn : (Pm.c.n : ℝ) ≤ Pm.T := by
    have h1 : (Pm.c.n : ℝ) ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
      calc (Pm.c.n : ℝ) = ∑ _j : Fin Pm.c.n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
          have hk1 : (1 : ℝ) ≤ Pm.c.k j := by exact_mod_cast Pm.c.one_le_k j
          have hLj : 1 ≤ Pm.Lj j := by linarith [(hp j).2.2.1]
          exact one_le_mul_of_one_le_of_one_le hk1 hLj
    have hD0 : 0 ≤ Pm.D := le_trans (by positivity) hDt3
    linarith
  -- M Q^10 ≤ d
  have hd0 : (0 : ℝ) < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso; rw [h] at hT; simp at hT; linarith
    · exact_mod_cast h
  have hM : (Pm.c.M : ℝ) * Pm.Q ^ 10 ≤ d := by
    have hMpos : (0 : ℝ) < Pm.c.M := by
      unfold Config.M; exact_mod_cast Finset.prod_pos fun j _ => pow_pos (Pm.c.prime j).pos _
    have hlogM : Real.log (Pm.c.M : ℝ) = ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j := by
      unfold Config.M; push_cast
      rw [Real.log_prod (fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Pm.c.prime j).ne_zero))]
      exact Finset.sum_congr rfl fun j _ => Real.log_pow _ _
    have hQ10 : Pm.Q ^ 10 = Real.exp (10 * Pm.D) := by
      show Real.exp Pm.D ^ 10 = _
      rw [← Real.exp_nat_mul]; norm_num
    rw [hQ10, ← Real.exp_log hMpos, ← Real.exp_add, ← Real.exp_log hd0]
    apply Real.exp_le_exp.mpr
    rw [hlogM, ← hT]
    linarith
  -- p_j^2 ≥ T
  have hp2 : ∀ j, Pm.T ≤ (Pm.c.p j : ℝ) ^ 2 := by
    intro j
    have h1 : t ^ 12 ≤ (Pm.c.p j : ℝ) ^ 2 := by
      calc t ^ 12 = (t ^ 6) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ h6.le (hpj_lo j) 2
    have h2 : t ^ 9 ≤ t ^ 12 := pow_le_pow_right₀ ht1 (by norm_num)
    linarith
  exact ⟨hL12, hn, hM, hU, hQ4, hp2, hE0⟩

lemma betaF_le_one (Pm : PX) (l : ℕ) (hl2 : 2 ≤ l) (hln : l ≤ Pm.c.n) (hL1 : 1 ≤ Pm.L)
    (hE0 : 0 ≤ Pm.E) : Pm.betaF l ≤ 1 := by
  unfold PX.betaF
  have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast (le_trans (by omega) hln)
  have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hln' : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln
  have h1 : Pm.L ^ (-(4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have h1' : 0 ≤ Pm.L ^ (-(4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h2 : ((l : ℝ) - 1) / Pm.c.n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2' : 0 ≤ ((l : ℝ) - 1) / Pm.c.n := div_nonneg (by linarith) (by linarith)
  have h3 : (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) ≤ 1 := by
    split_ifs
    · rw [div_le_one (by linarith)]
      have : Real.exp (-2 * Pm.E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · exact le_rfl
  have h3' : 0 ≤ (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by
    split_ifs
    · exact div_nonneg (Real.exp_pos _).le (by linarith)
    · exact zero_le_one
  calc Pm.L ^ (-(4 : ℝ)) * ((l : ℝ) - 1) / Pm.c.n * (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1)
      = Pm.L ^ (-(4 : ℝ)) * (((l : ℝ) - 1) / Pm.c.n) *
          (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by ring
    _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 h2' zero_le_one) h3 h3' (by norm_num)
    _ = 1 := by norm_num

theorem u_facts (eps₀ CXmax : ℝ) (heps₀ : 0 < eps₀) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Pm : PX,
    Pm.Good d → eps₀ ≤ Pm.eps → Pm.CX ≤ CXmax → 1 ≤ Pm.L → 0 ≤ Pm.E →
    (∀ j, 2 ≤ Pm.c.k j) ∧ (∀ I J, I ⊆ J → Pm.u I ≤ Pm.u J) ∧
    (∀ I, (Pm.u I : ℝ) ≤ Pm.U * ∏ j ∈ I, (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2)) := by
  obtain ⟨d₀, hd₀⟩ := PX.good_facts 0 0 1 eps₀ CXmax one_pos heps₀
  refine ⟨d₀, fun d hd Pm hgood heps hCX hL1 hE0 => ?_⟩
  have heps8 : Pm.eps ≤ 8 * 1 := by linarith [hgood.2.2.2.1]
  obtain ⟨-, -, -, -, hpk, -, -, -, -, hfib⟩ := hd₀ d hd Pm hgood heps heps8 hCX
  have hk16 : ∀ j, 16 ≤ Pm.c.k j := fun j => (hpk j).2.1
  have hcard1 : ∀ I : Finset (Fin Pm.c.n), I.card ≤ 1 → Pm.u I = Pm.U := by
    intro I hI; simp [PX.u, hI]
  -- the one-step facts
  have hstep : ∀ j I, j ∈ I → Pm.u (I.erase j) ≤ Pm.u I ∧
      (2 ≤ I.card → (Pm.u I : ℝ) ≤ Pm.u (I.erase j) * (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2)) := by
    intro j I hj
    have hf := hfib j I hj
    dsimp only [PX.fpar] at hf
    obtain ⟨hf1, hf2, hf3⟩ := hf
    have hp1 : (1 : ℝ) ≤ Pm.c.p j := by exact_mod_cast (Pm.c.prime j).one_le
    have hu0 : (0 : ℝ) ≤ Pm.u (I.erase j) := Nat.cast_nonneg _
    have hk : (16 : ℝ) ≤ Pm.c.k j := by exact_mod_cast hk16 j
    have hIn : I.card ≤ Pm.c.n := by
      calc I.card ≤ (Finset.univ : Finset (Fin Pm.c.n)).card := Finset.card_le_univ _
        _ = Pm.c.n := by simp
    rcases Nat.lt_or_ge I.card 2 with hlt | hge
    · have hc1 : I.card = 1 := by
        have := Finset.card_pos.mpr ⟨j, hj⟩; omega
      obtain ⟨hv, -, -⟩ := hf1 hc1
      exact ⟨le_of_eq hv.symm, fun h => absurd h (by omega)⟩
    · by_cases hb : I.card ≤ Pm.bstar
      · obtain ⟨hs2, -, -, -, -, -, huv, -, hceil⟩ := hf2 hge (decide_eq_true hb)
        refine ⟨huv, fun _ => ?_⟩
        have hβ : Pm.beta I.card ≤ 1 := by
          rw [PX.beta, if_pos hb]; exact betaF_le_one Pm _ hge hIn hL1 hE0
        set s := Pm.s I.card j
        have hps : 0 < (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) := pow_pos (by linarith) _
        have h1 : (Pm.u I : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) ≤
            ⌈(Pm.u I : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s)⌉₊ := Nat.le_ceil _
        have hx0 : 0 ≤ (Pm.u I : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) :=
          div_nonneg (Nat.cast_nonneg _) hps.le
        have h2 : (Pm.c.k j : ℝ) * ((Pm.u I : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s)) ≤
            2 * Pm.u (I.erase j) := by
          have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ Pm.c.k j)
          have a2 : 2 * Pm.beta I.card * Pm.u (I.erase j) ≤ 2 * 1 * Pm.u (I.erase j) :=
            mul_le_mul_of_nonneg_right (by linarith) hu0
          linarith
        have h3 : (Pm.u I : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) ≤ Pm.u (I.erase j) := by
          have := mul_le_mul_of_nonneg_right hk hx0
          linarith
        have h4 : (Pm.u I : ℝ) ≤ Pm.u (I.erase j) * (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) :=
          (div_le_iff₀ hps).mp h3
        have h5 : (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) :=
          pow_le_pow_right₀ hp1 (by omega)
        exact le_trans h4 (mul_le_mul_of_nonneg_left h5 hu0)
      · obtain ⟨hs2, -, -, -, -, -, -, huv, hβ0, hβ1, hv, -⟩ := hf3 hge (decide_eq_false hb)
        refine ⟨huv, fun _ => ?_⟩
        set s := Pm.s I.card j
        have hkpos : (0 : ℝ) < Pm.c.k j := by linarith
        have hsq : √(Real.log (Pm.c.k j) / (Pm.c.k j)) ≤ 1 := by
          apply Real.sqrt_le_one.mpr
          rw [div_le_one hkpos]
          have := Real.log_le_sub_one_of_pos hkpos; linarith
        have hsq0 : 0 ≤ √(Real.log (Pm.c.k j) / (Pm.c.k j)) := Real.sqrt_nonneg _
        have h5 : (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) :=
          pow_le_pow_right₀ hp1 (by omega)
        have hps : 0 ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) := pow_nonneg (by linarith) _
        calc (Pm.u I : ℝ) ≤ Pm.beta I.card * Pm.u (I.erase j) * (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) *
              √(Real.log (Pm.c.k j) / (Pm.c.k j)) := hv
          _ ≤ 1 * Pm.u (I.erase j) * (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2) * 1 := by
              apply mul_le_mul _ hsq hsq0 (by positivity)
              apply mul_le_mul _ h5 hps (by positivity)
              exact mul_le_mul_of_nonneg_right hβ1 hu0
          _ = _ := by ring
  refine ⟨fun j => le_trans (by norm_num) (hk16 j), u_mono_of Pm.u fun j I hj => (hstep j I hj).1, ?_⟩
  exact u_le_prod_of Pm.u (Pm.U : ℝ) (fun j => (Pm.c.p j : ℝ) ^ (Pm.c.k j - 2))
    (fun I hI => by rw [hcard1 I hI]) (Nat.cast_nonneg _)
    (fun j => one_le_pow₀ (by exact_mod_cast (Pm.c.prime j).one_le))
    (fun j I hj h2 => (hstep j I hj).2 h2)

lemma numericX (c₀ T Q U L n Rn K : ℝ) (hc₀ : 0 < c₀) (hT : 3 + 132 / c₀ ≤ T) (hT1 : 1 ≤ T)
    (hQ : T ^ 4 ≤ Q) (hU1 : 1 ≤ U) (hUQ : U ≤ Q ^ 2) (hn : n ≤ T) (hn0 : 0 ≤ n) (hL : 1 ≤ L)
    (hRn0 : 0 ≤ Rn) (hRn : Q ^ 10 ≤ (Rn + 1) * (3 * U)) (hK : K ≤ U * (4 * n * Q + U)) :
    (5 / 2 * T + 2) + (T + 1) * K + (3 * T + 4) ≤ c₀ * L / Q * Rn / 2 := by
  have hQ1 : 1 ≤ Q := le_trans (one_le_pow₀ hT1) hQ
  have hQ0 : 0 < Q := by linarith
  have hcT : 132 + 3 * c₀ ≤ c₀ * T := by
    have := mul_le_mul_of_nonneg_left hT hc₀.le
    have e : c₀ * (3 + 132 / c₀) = 3 * c₀ + 132 := by
      rw [mul_add, mul_div_cancel₀ _ hc₀.ne']; ring
    linarith
  have hQQ : Q ≤ Q ^ 2 := by nlinarith
  have hQ2 : 0 ≤ Q ^ 2 := by positivity
  have a1 : 4 * n * Q + U ≤ 5 * T * Q ^ 2 := by
    have s1 : n * Q ≤ T * Q := mul_le_mul_of_nonneg_right hn hQ0.le
    have s2 : T * Q ≤ T * Q ^ 2 := mul_le_mul_of_nonneg_left hQQ (by linarith)
    have s3 : Q ^ 2 ≤ T * Q ^ 2 := le_mul_of_one_le_left hQ2 hT1
    linarith
  have a2 : U * (4 * n * Q + U) ≤ Q ^ 2 * (5 * T * Q ^ 2) :=
    mul_le_mul hUQ a1 (by positivity) hQ2
  have hK' : K ≤ 5 * T * Q ^ 4 := by
    have e : Q ^ 2 * (5 * T * Q ^ 2) = 5 * T * Q ^ 4 := by ring
    linarith
  have hQ4' : 1 ≤ Q ^ 4 := one_le_pow₀ hQ1
  have b1 : (T + 1) * K ≤ (T + 1) * (5 * T * Q ^ 4) := mul_le_mul_of_nonneg_left hK' (by linarith)
  have b2 : (T + 1) * (5 * T * Q ^ 4) ≤ 2 * T * (5 * T * Q ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b3 : T ≤ T ^ 2 * Q ^ 4 := by
    have : T ≤ T ^ 2 := by nlinarith
    have : T ^ 2 ≤ T ^ 2 * Q ^ 4 := le_mul_of_one_le_right (by positivity) hQ4'
    linarith
  have e2 : 2 * T * (5 * T * Q ^ 4) = 10 * (T ^ 2 * Q ^ 4) := by ring
  have hLHS : (5 / 2 * T + 2) + (T + 1) * K + (3 * T + 4) ≤ 22 * (T ^ 2 * Q ^ 4) := by linarith
  -- the right side
  have c1 : Q ^ 8 ≤ 3 * (Rn + 1) := by
    have h1 : (Rn + 1) * (3 * U) ≤ (Rn + 1) * (3 * Q ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : Q ^ 8 * Q ^ 2 ≤ (3 * (Rn + 1)) * Q ^ 2 := by
      have e : Q ^ 8 * Q ^ 2 = Q ^ 10 := by ring
      have e' : (Rn + 1) * (3 * Q ^ 2) = (3 * (Rn + 1)) * Q ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have c2 : T ^ 12 ≤ Q ^ 3 := by
    calc T ^ 12 = (T ^ 4) ^ 3 := by ring
      _ ≤ Q ^ 3 := pow_le_pow_left₀ (by positivity) hQ 3
  have hT11 : T ^ 2 ≤ T ^ 11 := pow_le_pow_right₀ hT1 (by norm_num)
  have hQ5 : 1 ≤ Q ^ 5 := one_le_pow₀ hQ1
  have hT11' : 1 ≤ T ^ 11 := one_le_pow₀ hT1
  have d1 : c₀ * (Q ^ 5 * T ^ 12) ≤ c₀ * Q ^ 8 := by
    apply mul_le_mul_of_nonneg_left _ hc₀.le
    calc Q ^ 5 * T ^ 12 ≤ Q ^ 5 * Q ^ 3 := mul_le_mul_of_nonneg_left c2 (by positivity)
      _ = Q ^ 8 := by ring
  have d2 : (132 + 3 * c₀) * (T ^ 11 * Q ^ 5) ≤ c₀ * T * (T ^ 11 * Q ^ 5) :=
    mul_le_mul_of_nonneg_right hcT (by positivity)
  have d3 : 132 * (T ^ 2 * Q ^ 5) ≤ 132 * (T ^ 11 * Q ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT11 (by positivity)) (by norm_num)
  have d4 : 3 * c₀ ≤ 3 * c₀ * (T ^ 11 * Q ^ 5) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hT11' hQ5)
  have e3 : c₀ * T * (T ^ 11 * Q ^ 5) = c₀ * (Q ^ 5 * T ^ 12) := by ring
  have d5 : c₀ * Q ^ 8 ≤ c₀ * (3 * (Rn + 1)) := mul_le_mul_of_nonneg_left c1 hc₀.le
  have hR : 44 * (T ^ 2 * Q ^ 5) ≤ c₀ * Rn := by nlinarith
  have hRHS : 22 * (T ^ 2 * Q ^ 4) ≤ c₀ * Rn / (2 * Q) := by
    rw [le_div_iff₀ (by positivity)]
    have e : 22 * (T ^ 2 * Q ^ 4) * (2 * Q) = 44 * (T ^ 2 * Q ^ 5) := by ring
    linarith
  have hLR : c₀ * Rn / (2 * Q) ≤ c₀ * L / Q * Rn / 2 := by
    have e : c₀ * L / Q * Rn / 2 = L * (c₀ * Rn / (2 * Q)) := by field_simp
    rw [e]
    have h0 : 0 ≤ c₀ * Rn / (2 * Q) := by positivity
    nlinarith
  linarith

end AsyXAux
end X
end SpherePack
