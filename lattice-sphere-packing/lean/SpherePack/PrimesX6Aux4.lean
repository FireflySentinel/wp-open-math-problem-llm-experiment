import SpherePack.PrimesX6Aux3

/-!
# The front segment at `b_*`: with `F_{b_*} = K' P_{b_*} + 16 b_*` ((7.4), `K' = K + 3ϖ/L`),
`b_* Ψ(ξ_{b_*}) ≤ π K²/16 + 50000 n/L`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}

lemma Pl_nonneg' (l : ℕ) : 0 ≤ Pl l := by
  unfold Pl
  apply Finset.prod_nonneg
  intro i hi
  have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
  apply div_nonneg <;> linarith

/-- `P ≤ 201 K/L` -/
lemma P_le (K L h b P : ℝ) (hL0 : 0 < L) (hh0 : 0 < h) (hK0 : 0 < K) (hLK : L ≤ K)
    (hLh : L ≤ 200 * h) (hKh : 100 * h ≤ K)
    (hb2 : b < K ^ 2 / h ^ 2 + 1) (hb10 : 10000 ≤ b)
    (hP : P ^ 2 ≤ π * (2 * b + 1) / 8) : P ≤ 201 * K / L := by
  have hP1 : P ≤ K / h + 1 := by
    by_contra hc
    rw [not_le] at hc
    have hQ0 : 0 ≤ K / h + 1 := by positivity
    have e1 : π * (2 * b + 1) / 8 ≤ b + 1 / 2 := by
      have := mul_le_mul_of_nonneg_right Real.pi_le_four (by linarith : (0 : ℝ) ≤ 2 * b + 1)
      linarith
    have e2 : (K / h + 1) ^ 2 = K ^ 2 / h ^ 2 + 2 * (K / h) + 1 := by
      rw [add_sq, div_pow]; ring
    have e3 : 100 ≤ K / h := by rw [le_div_iff₀ hh0]; linarith
    have hP2 : P ^ 2 ≤ (K / h + 1) ^ 2 := by linarith
    have := mul_pos (sub_pos.2 hc) (by linarith : 0 < P + (K / h + 1))
    nlinarith
  have h1 : K / h ≤ 200 * K / L := by
    rw [div_le_div_iff₀ hh0 hL0]
    nlinarith [mul_le_mul_of_nonneg_left hLh hK0.le]
  have h2 : 1 ≤ K / L := by rw [le_div_iff₀ hL0]; linarith
  calc P ≤ K / h + 1 := hP1
    _ ≤ 200 * K / L + K / L := by linarith
    _ = 201 * K / L := by ring

set_option maxHeartbeats 1000000 in
/-- the real-number core of `bstar_Psi_le` -/
lemma core_bound (K L n E h b P : ℝ) (hL : 10 ^ 10 ≤ L) (hE0 : 0 ≤ E) (hEK : E ≤ K)
    (hh40 : 40 ≤ h) (hLh : L ≤ 200 * h) (hhL : h ≤ L / 100) (hKh : 100 * h ≤ K)
    (hKL3 : L ^ 3 ≤ K) (hnK2 : K ^ 2 ≤ 30 * n)
    (hb1 : K ^ 2 / h ^ 2 ≤ b) (hb2 : b < K ^ 2 / h ^ 2 + 1) (hb10 : 10000 ≤ b)
    (hP0 : 0 ≤ P) (hP : P ^ 2 ≤ π * (2 * b + 1) / 8) :
    b * (((K + 3 * E / L) * P + 16 * b) / b + 10 / L) ^ 2 / 4 ≤
      π * K ^ 2 / 16 + 50000 * n / L := by
  have hL' : (10000000000 : ℝ) ≤ L := by
    have : (10 : ℝ) ^ 10 = 10000000000 := by norm_num
    linarith
  have hL0 : 0 < L := by linarith
  have hh0 : 0 < h := by linarith
  have hb0 : 0 < b := by linarith
  have hK0 : 0 < K := by linarith
  have hn0 : 0 ≤ n := by nlinarith [sq_nonneg K]
  have hLL3 : L ≤ L ^ 3 := by
    have : 0 ≤ L * (L ^ 2 - 1) := mul_nonneg hL0.le (by nlinarith)
    nlinarith
  have hLK : L ≤ K := by linarith
  set Kp : ℝ := K + 3 * E / L with hKp
  have hKp0 : 0 ≤ Kp := by rw [hKp]; positivity
  have hKp1 : Kp ≤ K + 3 * K / L := by rw [hKp]; gcongr
  have hKp2 : Kp ≤ 1001 / 1000 * K := by
    have : 3 * K / L ≤ K / 1000 := by
      rw [div_le_iff₀ hL0]
      nlinarith [mul_nonneg hK0.le (by linarith : (0 : ℝ) ≤ L - 3000)]
    linarith
  have hKp3 : Kp ^ 2 ≤ K ^ 2 + 7 * K ^ 2 / L := by
    have h1 : Kp ^ 2 ≤ (K + 3 * K / L) ^ 2 := pow_le_pow_left₀ hKp0 hKp1 2
    have e : (K + 3 * K / L) ^ 2 = K ^ 2 + 6 * K ^ 2 / L + 9 * K ^ 2 / L ^ 2 := by
      field_simp; ring
    have h2 : 9 * K ^ 2 / L ^ 2 ≤ K ^ 2 / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg K) hL0.le) (by linarith : (0 : ℝ) ≤ L - 9)]
    have e2 : 7 * K ^ 2 / L = 6 * K ^ 2 / L + K ^ 2 / L := by ring
    linarith
  have hKp4 : Kp ^ 2 ≤ 2 * K ^ 2 := by
    have : 7 * K ^ 2 / L ≤ K ^ 2 := by
      rw [div_le_iff₀ hL0]
      nlinarith [mul_nonneg (sq_nonneg K) (by linarith : (0 : ℝ) ≤ L - 7)]
    linarith
  -- sizes of `n/L`
  have hnL3 : L ^ 3 ≤ n := by
    have h6 : (L ^ 3) ^ 2 ≤ 30 * n := by
      calc (L ^ 3) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hKL3 2
        _ ≤ 30 * n := hnK2
    have h3 : 30 ≤ L ^ 3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ L ^ 3)]
  have hL2u : L ^ 2 ≤ n / L := by
    rw [le_div_iff₀ hL0]; nlinarith [hnL3]
  have hu1 : 1 ≤ n / L := by
    have : 1 ≤ L ^ 2 := by nlinarith
    linarith
  have hK2L : K ^ 2 / L ≤ 30 * (n / L) := by
    have : K ^ 2 / L ≤ 30 * n / L := by gcongr
    calc K ^ 2 / L ≤ 30 * n / L := this
      _ = 30 * (n / L) := by ring
  -- `b ≤ n/L + 1`
  have hh2 : 30 * L ≤ h ^ 2 := by
    have h1 : L ^ 2 ≤ (200 * h) ^ 2 := pow_le_pow_left₀ hL0.le hLh 2
    nlinarith [mul_le_mul_of_nonneg_right hL' hL0.le]
  have hb_u : b ≤ n / L + 1 := by
    have : K ^ 2 / h ^ 2 ≤ n / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]
      nlinarith [mul_le_mul_of_nonneg_right hnK2 hL0.le, mul_le_mul_of_nonneg_left hh2 hn0]
    linarith
  have hP2 : P ≤ 201 * K / L := P_le K L h b P hL0 hh0 hK0 hLK hLh hKh hb2 hb10 hP
  have hc0 : 16 + 10 / L ≤ 16001 / 1000 := by
    have : 10 / L ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    linarith
  have hc00 : 0 ≤ 16 + 10 / L := by positivity
  have hid : b * ((Kp * P + 16 * b) / b + 10 / L) ^ 2 / 4 =
      (Kp * P) ^ 2 / (4 * b) + Kp * P * (16 + 10 / L) / 2 + (16 + 10 / L) ^ 2 * b / 4 := by
    field_simp; ring
  have t1 : (Kp * P) ^ 2 / (4 * b) ≤ π * Kp ^ 2 / 16 + π * Kp ^ 2 / (32 * b) := by
    calc (Kp * P) ^ 2 / (4 * b) = Kp ^ 2 * P ^ 2 / (4 * b) := by ring
      _ ≤ Kp ^ 2 * (π * (2 * b + 1) / 8) / (4 * b) := by gcongr
      _ = π * Kp ^ 2 / 16 + π * Kp ^ 2 / (32 * b) := by field_simp; ring
  have hπK : π * K ^ 2 ≤ 120 * n := by
    have := mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg K)
    linarith
  have t1a : π * Kp ^ 2 / 16 ≤ π * K ^ 2 / 16 + 53 * (n / L) := by
    calc π * Kp ^ 2 / 16 ≤ π * (K ^ 2 + 7 * K ^ 2 / L) / 16 := by gcongr
      _ = π * K ^ 2 / 16 + 7 * (π * K ^ 2) / L / 16 := by ring
      _ ≤ π * K ^ 2 / 16 + 7 * (120 * n) / L / 16 := by gcongr
      _ = π * K ^ 2 / 16 + 105 / 2 * (n / L) := by ring
      _ ≤ π * K ^ 2 / 16 + 53 * (n / L) := by linarith
  have t1b : π * Kp ^ 2 / (32 * b) ≤ n / L := by
    have hKb : K ^ 2 ≤ b * h ^ 2 := by
      have := hb1; rwa [div_le_iff₀ (by positivity)] at this
    have h1 : π * Kp ^ 2 / (32 * b) ≤ h ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have a1 : π * Kp ^ 2 ≤ 4 * Kp ^ 2 :=
        mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg _)
      nlinarith [mul_nonneg hb0.le (sq_nonneg h)]
    have h2 : h ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hh0.le (by linarith) 2
    linarith
  have t2 : Kp * P * (16 + 10 / L) / 2 ≤ 48300 * (n / L) := by
    have hc : (201201 * 16001 / 2000000 : ℝ) ≤ 1610 := by norm_num
    have hKL0 : 0 ≤ K ^ 2 / L := by positivity
    calc Kp * P * (16 + 10 / L) / 2
        ≤ (1001 / 1000 * K) * (201 * K / L) * (16001 / 1000) / 2 := by gcongr
      _ = 201201 * 16001 / 2000000 * (K ^ 2 / L) := by ring
      _ ≤ 1610 * (K ^ 2 / L) := mul_le_mul_of_nonneg_right hc hKL0
      _ ≤ 1610 * (30 * (n / L)) := by gcongr
      _ = 48300 * (n / L) := by ring
  have t3 : (16 + 10 / L) ^ 2 * b / 4 ≤ 130 * (n / L) := by
    have h1 : (16 + 10 / L) ^ 2 ≤ (16001 / 1000) ^ 2 := pow_le_pow_left₀ hc00 hc0 2
    have h2 : (16 + 10 / L) ^ 2 * b ≤ (16001 / 1000) ^ 2 * b :=
      mul_le_mul_of_nonneg_right h1 hb0.le
    have h3 : b ≤ 2 * (n / L) := by linarith
    nlinarith
  rw [hid]
  have e : 50000 * n / L = 50000 * (n / L) := by ring
  rw [e]
  linarith [t1, t1a, t1b, t2, t3]

/-- `b_* Ψ(ξ_{b_*}) ≤ b_* ξ_{b_*}²/4 ≤ π K²/16 + 50000 n/L` -/
theorem bstar_Psi_le (h : Pm.RecHyp) (hL : 10 ^ 10 ≤ Pm.L) (hEK : Pm.E ≤ Pm.K) :
    (Pm.bstar : ℝ) * Psi Pm.lam (Pm.xiL Pm.bstar) ≤ π * Pm.K ^ 2 / 16 + 50000 * Pm.c.n / Pm.L := by
  have hb10 := rec_bstar_ge h
  have hb2 := rec_bstar_two h
  have hLp := rec_Lpos h
  have hhs : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.h40
  have hhL : (Pm.hstar : ℝ) ≤ Pm.L / 100 := by
    unfold PX.hstar
    exact Nat.floor_le (by positivity)
  have hK0 : 0 < Pm.K := by have := h.hK; linarith
  have hxi3 := xi_gt3 h Pm.bstar (by omega) h.bn.le
  have hPsi : Psi Pm.lam (Pm.xiL Pm.bstar) ≤ (Pm.xiL Pm.bstar) ^ 2 / 4 :=
    Psi_le_sq _ (by linarith [h.lam0]) (by linarith [h.lam1]) (by linarith)
  have hb1 : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar := Nat.le_ceil _
  have hb2' : (Pm.bstar : ℝ) < Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hxi : Pm.xiL Pm.bstar =
      ((Pm.K + 3 * Pm.E / Pm.L) * Pl Pm.bstar + 16 * Pm.bstar) / Pm.bstar + 10 / Pm.L := by
    unfold PX.xiL
    rw [(Pm.F_front Pm.bstar hb2 le_rfl).1]
    unfold PX.FF PX.Kp
    rfl
  have hP := (PX.Pl_sq Pm.bstar (by omega)).2
  have hcore := core_bound Pm.K Pm.L Pm.c.n Pm.E (Pm.hstar : ℝ) (Pm.bstar : ℝ) (Pl Pm.bstar) hL
    h.E0 hEK hhs h.hL hhL h.hK h.KL3 h.nK2 hb1 hb2' hb10 (Pl_nonneg' _) hP
  calc (Pm.bstar : ℝ) * Psi Pm.lam (Pm.xiL Pm.bstar)
      ≤ (Pm.bstar : ℝ) * ((Pm.xiL Pm.bstar) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hPsi (by positivity)
    _ = (Pm.bstar : ℝ) * (Pm.xiL Pm.bstar) ^ 2 / 4 := by ring
    _ ≤ _ := by rw [hxi]; exact hcore

end PXc
end PrimesX6Aux
end X
end SpherePack
