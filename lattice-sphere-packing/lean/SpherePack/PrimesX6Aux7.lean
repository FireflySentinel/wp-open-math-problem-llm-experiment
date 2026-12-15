import SpherePack.PrimesX6Aux6

/-!
# Proposition 8.1: `F_n ≤ (3+λ) n + π K²/(16(2-λ)) + C n/L`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc

/-- the conditions used for Proposition 8.1: Lemma 7.3 and a few sizes -/
structure NumHyp (Pm : PX) (eps₀ : ℝ) : Prop where
  hr : Pm.RecHyp
  hL : 10 ^ 10 ≤ Pm.L
  hEK : Pm.E ≤ Pm.K
  hwlog : Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar) ≤ 3
  heps₀ : 0 < eps₀
  heps : eps₀ ≤ Pm.eps

variable {Pm : PX} {eps₀ : ℝ}

lemma NumHyp.hLL (h : NumHyp Pm eps₀) : Pm.L ^ 3 ≤ Pm.c.n := by
  have hr := h.hr
  have hL := h.hL
  have hLp := rec_Lpos hr
  have hL1 : (1 : ℝ) ≤ Pm.L := by linarith
  have h30 : (30 : ℝ) ≤ Pm.L ^ 3 := by
    calc (30 : ℝ) ≤ Pm.L := by linarith
      _ ≤ Pm.L ^ 3 := by
        calc Pm.L = Pm.L * 1 * 1 := by ring
          _ ≤ Pm.L * Pm.L * Pm.L := by gcongr
          _ = Pm.L ^ 3 := by ring
  have h6 : Pm.L ^ 6 ≤ Pm.K ^ 2 := by
    calc Pm.L ^ 6 = (Pm.L ^ 3) ^ 2 := by ring
      _ ≤ Pm.K ^ 2 := pow_le_pow_left₀ (by positivity) hr.KL3 2
  have h6' : 30 * Pm.L ^ 3 ≤ Pm.L ^ 6 := by
    calc 30 * Pm.L ^ 3 ≤ Pm.L ^ 3 * Pm.L ^ 3 := by gcongr
      _ = Pm.L ^ 6 := by ring
  have := hr.nK2
  linarith

/-- `L ∑ s_l ε_l ≤ (2000 + 27 log(4/ε₀)) n` -/
lemma NumHyp.sum_eps_le' (h : NumHyp Pm eps₀) :
    Pm.L * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
      (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n := by
  have hr := h.hr
  have hS := sum_eps_le hr h.hL h.hEK
  refine hS.trans ?_
  have hL := h.hL
  have hLp := rec_Lpos hr
  have hn := rec_npos hr
  have hK0 : 0 ≤ Pm.K := le_trans (by positivity) hr.KL3
  have hKn := hr.nK2
  have hLL := h.hLL
  have hsn := Real.sq_sqrt hn.le
  have hKsq : Pm.K ≤ 6 * √(Pm.c.n : ℝ) := by
    rw [show 6 * √(Pm.c.n : ℝ) = √(36 * Pm.c.n) by
      rw [Real.sqrt_mul (by norm_num), show √(36 : ℝ) = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    rw [Real.le_sqrt hK0 (by positivity)]; linarith
  have hKn' : Pm.K * √(Pm.c.n : ℝ) ≤ 6 * Pm.c.n := by
    calc Pm.K * √(Pm.c.n : ℝ) ≤ (6 * √(Pm.c.n : ℝ)) * √(Pm.c.n : ℝ) := by gcongr
      _ = 6 * (√(Pm.c.n : ℝ)) ^ 2 := by ring
      _ = 6 * Pm.c.n := by rw [hsn]
  have hbpos : 2 ≤ Pm.bstar := rec_bstar_two hr
  have hxb : 3 < Pm.xiL Pm.bstar := xi_gt3 hr Pm.bstar (by omega) hr.bn.le
  have hxs := hr.xi_bstar
  have hhs : (Pm.hstar : ℝ) ≤ Pm.L / 100 := Nat.floor_le (by positivity)
  set M := Pm.xiL Pm.bstar / 2 + 1 with hMdef
  have hMle : M ≤ Pm.L / 100 + 1 := by rw [hMdef]; linarith
  have hM0' : 0 ≤ M := by rw [hMdef]; linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have hlog16 : Real.log 16 ≤ 3 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have hlogL : Real.log (Pm.L / 10) ≤ Pm.L := by
    have := Real.log_le_sub_one_of_pos (show 0 < Pm.L / 10 by positivity); linarith
  have hlogL0 : 0 ≤ Real.log (Pm.L / 10) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hle : Real.log (4 / Pm.eps) ≤ Real.log (4 / eps₀) := by
    apply Real.log_le_log (by have := hr.eps0; positivity)
    exact div_le_div_of_nonneg_left (by norm_num) h.heps₀ h.heps
  have hle0 : 0 ≤ Real.log (4 / Pm.eps) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hr.eps0]; linarith [hr.eps1]
  have hw := hr.w1
  have hw0 := hr.w0
  have hwl := h.hwlog
  have hpos : 0 ≤ 10 * (Pm.c.n : ℝ) + 2 * Pm.K * √(Pm.c.n : ℝ) :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hK0) (Real.sqrt_nonneg _))
  have hcn2 : 10 * (Pm.c.n : ℝ) + 2 * Pm.K * √(Pm.c.n : ℝ) ≤ 22 * Pm.c.n := by linarith
  have p1 : Pm.w * (200 * Pm.c.n + 2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) ≤
      380 * Pm.c.n := by
    have hA1 : Pm.w * (2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) ≤ (180 : ℝ) * Pm.c.n := by
      have e : Pm.w * (2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) =
          2 * Pm.K ^ 2 * (Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar)) := by ring
      rw [e]
      have h1 : 2 * Pm.K ^ 2 * (Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar)) ≤
          2 * Pm.K ^ 2 * 3 := mul_le_mul_of_nonneg_left hwl (by positivity)
      linarith
    have hA2 : Pm.w * (200 * (Pm.c.n : ℝ)) ≤ 200 * Pm.c.n := by
      have := mul_le_mul_of_nonneg_right hw (show (0 : ℝ) ≤ 200 * Pm.c.n by positivity)
      linarith
    have e : Pm.w * (200 * Pm.c.n + 2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) =
        Pm.w * (200 * (Pm.c.n : ℝ)) + Pm.w * (2 * Pm.K ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) := by
      ring
    rw [e]; linarith
  have p2 : (Real.log (4 / Pm.eps) + 10) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) ≤
      (Real.log (4 / eps₀) + 10) * (22 * Pm.c.n) := by
    calc (Real.log (4 / Pm.eps) + 10) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ))
        ≤ (Real.log (4 / eps₀) + 10) * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ ≤ (Real.log (4 / eps₀) + 10) * (22 * Pm.c.n) := by
          apply mul_le_mul_of_nonneg_left hcn2; linarith
  have p3 : 10 * (Pm.c.n : ℝ) + 16 * Pm.K * √(Pm.c.n : ℝ) ≤ 106 * Pm.c.n := by linarith
  have p4 : M * Real.log 8 ≤ Pm.c.n := by
    have hL3 : Pm.L ≤ Pm.L ^ 3 := by
      calc Pm.L = Pm.L * 1 * 1 := by ring
        _ ≤ Pm.L * Pm.L * Pm.L := by gcongr <;> linarith
        _ = Pm.L ^ 3 := by ring
    calc M * Real.log 8 ≤ (Pm.L / 100 + 1) * 3 := by
          apply mul_le_mul hMle hlog8 (Real.log_nonneg (by norm_num)) (by positivity)
      _ ≤ Pm.L := by linarith
      _ ≤ Pm.L ^ 3 := hL3
      _ ≤ Pm.c.n := hLL
  have p5 : Real.log 16 * (10 * Pm.c.n + 2 * Pm.K * √(Pm.c.n : ℝ)) ≤ 3 * (22 * Pm.c.n) :=
    mul_le_mul hlog16 hcn2 hpos (by norm_num)
  have p6 : (1000 * (Pm.c.n : ℝ) + 10 * Pm.K ^ 2) * (3 / 4) ≤ 975 * Pm.c.n := by linarith
  have p7 : M * Real.log (Pm.L / 10) * (M + 1) ≤ Pm.c.n := by
    calc M * Real.log (Pm.L / 10) * (M + 1) ≤ (Pm.L / 100 + 1) * Pm.L * (Pm.L / 100 + 1 + 1) := by
          apply mul_le_mul (mul_le_mul hMle hlogL hlogL0 (by positivity)) (by linarith)
            (by linarith) (by positivity)
      _ ≤ Pm.L ^ 3 := by
          have h1 : Pm.L / 100 + 1 ≤ Pm.L := by linarith
          have h2 : Pm.L / 100 + 1 + 1 ≤ Pm.L := by linarith
          calc (Pm.L / 100 + 1) * Pm.L * (Pm.L / 100 + 1 + 1) ≤ Pm.L * Pm.L * Pm.L := by
                gcongr
            _ = Pm.L ^ 3 := by ring
      _ ≤ Pm.c.n := hLL
  have hl0 : 0 ≤ Real.log (4 / eps₀) := le_trans hle0 hle
  have hln : 0 ≤ Real.log (4 / eps₀) * Pm.c.n := mul_nonneg hl0 hn.le
  have e1 : (Real.log (4 / eps₀) + 10) * (22 * (Pm.c.n : ℝ)) =
      22 * (Real.log (4 / eps₀) * Pm.c.n) + 220 * Pm.c.n := by ring
  have e2 : (2000 + 27 * Real.log (4 / eps₀)) * (Pm.c.n : ℝ) =
      2000 * Pm.c.n + 27 * (Real.log (4 / eps₀) * Pm.c.n) := by ring
  linarith

/-- Proposition 8.1: `F_n ≤ (3+λ) n + π K²/(16(2-λ)) + C n/L` -/
theorem NumHyp.F_n_final (h : NumHyp Pm eps₀) :
    Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
      (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
  have hr := h.hr
  have hLp := rec_Lpos hr
  have hn := rec_npos hr
  have hL := h.hL
  have hlam0 := hr.lam0
  have hlam1 := hr.lam1
  have h2l : (0 : ℝ) < 2 - Pm.lam := by linarith
  have hle0 : 0 ≤ Real.log (4 / eps₀) := by
    apply Real.log_nonneg; rw [le_div_iff₀ h.heps₀]
    have := h.heps; have := hr.eps1; linarith
  have hF := F_n_le hr
  have h1 := bstar_Psi_le hr h.hL h.hEK
  have hbpos : 2 ≤ Pm.bstar := rec_bstar_two hr
  have hxb : 3 < Pm.xiL Pm.bstar := xi_gt3 hr Pm.bstar (by omega) hr.bn.le
  have hxs := hr.xi_bstar
  have hhs : (Pm.hstar : ℝ) ≤ Pm.L / 100 := Nat.floor_le (by positivity)
  have hM : Pm.xiL Pm.bstar / 2 + 1 ≤ Pm.L / 10 := by linarith
  have hM0 : 0 ≤ Pm.xiL Pm.bstar / 2 + 1 := by linarith
  have hLL := h.hLL
  have h2 : 2 * (Pm.xiL Pm.bstar / 2 + 1) ^ 2 ≤ Pm.c.n / Pm.L := by
    rw [le_div_iff₀ hLp]
    have h1' : (Pm.xiL Pm.bstar / 2 + 1) ^ 2 ≤ (Pm.L / 10) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have h2' := mul_le_mul_of_nonneg_right h1' hLp.le
    have e : (Pm.L / 10) ^ 2 * Pm.L = Pm.L ^ 3 / 100 := by ring
    have : 0 ≤ Pm.L ^ 3 := by positivity
    linarith
  have h3 := h.sum_eps_le'
  have h3' : ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
      (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
    rw [le_div_iff₀ hLp, mul_comm]; exact h3
  have hsum : Pm.bstar * Psi Pm.lam (Pm.xiL Pm.bstar) + 2 * (Pm.xiL Pm.bstar / 2 + 1) ^ 2 +
      ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
      π * Pm.K ^ 2 / 16 + (52001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
    have e : (52001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L =
        50000 * Pm.c.n / Pm.L + Pm.c.n / Pm.L +
          (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
      ring
    linarith
  calc Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n +
        (Pm.bstar * Psi Pm.lam (Pm.xiL Pm.bstar) + 2 * (Pm.xiL Pm.bstar / 2 + 1) ^ 2 +
          ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l) / (2 - Pm.lam) := hF
    _ ≤ (3 + Pm.lam) * Pm.c.n +
        (π * Pm.K ^ 2 / 16 + (52001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L) / (2 - Pm.lam) := by
        gcongr
    _ = (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
        (52001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L / (2 - Pm.lam) := by
        field_simp
        ring
    _ ≤ (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
        (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
        have hA : (52001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L / (2 - Pm.lam) ≤
            (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
          rw [div_le_iff₀ h2l]
          have hx : 0 ≤ (Pm.c.n : ℝ) / Pm.L := by positivity
          rw [show (52001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L =
              (52001 + 27 * Real.log (4 / eps₀)) * (Pm.c.n / Pm.L) by ring,
            show (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L * (2 - Pm.lam) =
              ((100000 + 16 * Real.log (4 / eps₀)) * (2 - Pm.lam)) * (Pm.c.n / Pm.L) by ring]
          apply mul_le_mul_of_nonneg_right _ hx
          nlinarith
        linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
