import SpherePack.PrimesX6Aux4

/-!
# The back range: `s_l ≤ 10 + K/√(2l-1)` (from the bound `F_l ≤ K' P_l + 16 l` of the proof of Lemma 7.3 and Wallis), the monotonicity of `s_l`,
and the decomposition of `L s_l ε_l` used in (8.3).
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}

/-- the real-variable core of `s_bound`: `K' P_{l-1}/(2(l-1)) ≤ K/√(2l-1)` from `P_{l-1}² ≤ π(2l-1)/8`,
`2l-1 ≤ 3(l-1)`, `K' ≤ (1 + 3/L) K` and `9π(1+3/L)² ≤ 32` -/
lemma s_core (K Kp P t : ℝ) (ht : 2 ≤ t) (hK : 0 < K) (hKp0 : 0 ≤ Kp)
    (hKp : Kp ≤ K + 3 * K / 10 ^ 10) (hP : P ^ 2 ≤ π * (2 * t - 1) / 8) :
    Kp * P / (2 * (t - 1)) ≤ K / √(2 * t - 1) := by
  have h1 : (0 : ℝ) < 2 * t - 1 := by linarith
  have hs : 0 < √(2 * t - 1) := Real.sqrt_pos.2 h1
  have hs2 : √(2 * t - 1) ^ 2 = 2 * t - 1 := Real.sq_sqrt h1.le
  have h2 : (0 : ℝ) < 2 * (t - 1) := by linarith
  rw [div_le_div_iff₀ h2 hs]
  set s := √(2 * t - 1) with hsdef
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hKp' : Kp ≤ 1.000001 * K := by
    have : 3 * K / 10 ^ 10 ≤ 0.000001 * K := by
      have : 3 * K / 10 ^ 10 = 0.0000000003 * K := by ring
      rw [this]; nlinarith
    linarith
  have hKp2 : Kp ^ 2 ≤ 1.00001 * K ^ 2 := by
    have := pow_le_pow_left₀ hKp0 hKp' 2
    nlinarith [sq_nonneg K]
  have hB : π * Kp ^ 2 ≤ 3.15 * (1.00001 * K ^ 2) := by
    have hpi0 : 0 ≤ π := Real.pi_pos.le
    calc π * Kp ^ 2 ≤ 3.15 * Kp ^ 2 := by nlinarith [sq_nonneg Kp]
      _ ≤ 3.15 * (1.00001 * K ^ 2) := by linarith
  have hY2 : (Kp * P * s) ^ 2 ≤ Kp ^ 2 * (π * (2 * t - 1) / 8) * (2 * t - 1) := by
    have e : (Kp * P * s) ^ 2 = Kp ^ 2 * P ^ 2 * s ^ 2 := by ring
    rw [e, hs2]
    have := mul_le_mul_of_nonneg_left hP (sq_nonneg Kp)
    exact mul_le_mul_of_nonneg_right this h1.le
  have hY3 : Kp ^ 2 * (π * (2 * t - 1) / 8) * (2 * t - 1) ≤ (K * (2 * (t - 1))) ^ 2 := by
    have hA : (2 * t - 1) ^ 2 ≤ 9 * (t - 1) ^ 2 := by nlinarith
    have hpi0 : 0 ≤ π := Real.pi_pos.le
    calc Kp ^ 2 * (π * (2 * t - 1) / 8) * (2 * t - 1)
        = (π * Kp ^ 2) * (2 * t - 1) ^ 2 / 8 := by ring
      _ ≤ (3.15 * (1.00001 * K ^ 2)) * (9 * (t - 1) ^ 2) / 8 := by
          have h0 : 0 ≤ π * Kp ^ 2 := by positivity
          have h3 : 0 ≤ 3.15 * (1.00001 * K ^ 2) := by positivity
          have := mul_le_mul hB hA (sq_nonneg _) h3
          linarith
      _ ≤ (K * (2 * (t - 1))) ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (t - 1))]
  have hY : |Kp * P * s| ≤ K * (2 * (t - 1)) :=
    abs_le_of_sq_le_sq (hY2.trans hY3) (by positivity)
  exact (le_abs_self _).trans hY

/-- `s_l ≤ 10 + K/√(2l-1)` on the back range -/
theorem s_bound (h : Pm.RecHyp) (hL : 10 ^ 10 ≤ Pm.L) (hEK : Pm.E ≤ Pm.K) :
    ∀ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) ≤ 10 + Pm.K / √(2 * (l : ℝ) - 1) := by
  intro l hl
  have hl' := mem_Ioc.1 hl
  have hb2 := rec_bstar_two h
  have hLp := rec_Lpos h
  have hl2 : 2 ≤ l := by omega
  have hm1 : 1 ≤ l - 1 := by omega
  have hmn : l - 1 ≤ Pm.c.n := by omega
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hpos : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l)]; simp
  have hK : 0 < Pm.K := by
    have hh : (40 : ℝ) ≤ Pm.hstar := by exact_mod_cast h.h40
    have := h.hK
    linarith
  have hxi := xi_gt3 h (l - 1) hm1 hmn
  have hceil : (sS Pm l : ℝ) < Pm.xiL (l - 1) / 2 + 1 := by
    rw [sS_eq l (by omega)]
    exact Nat.ceil_lt_add_one (by linarith)
  have hF := h.F_upper (l - 1) hm1 hmn
  rw [hcast] at hF
  have hxi_eq : Pm.xiL (l - 1) / 2 = Pm.F (l - 1) / (2 * ((l : ℝ) - 1)) + 5 / Pm.L := by
    unfold PX.xiL; rw [hcast]; field_simp; ring
  have hF2 : Pm.F (l - 1) / (2 * ((l : ℝ) - 1)) ≤
      Pm.Kp * Pl (l - 1) / (2 * ((l : ℝ) - 1)) + 8 := by
    have e : (Pm.Kp * Pl (l - 1) + 16 * ((l : ℝ) - 1)) / (2 * ((l : ℝ) - 1)) =
        Pm.Kp * Pl (l - 1) / (2 * ((l : ℝ) - 1)) + 8 := by
      field_simp; ring
    rw [← e]
    gcongr
  have hKp : Pm.Kp ≤ Pm.K + 3 * Pm.K / 10 ^ 10 := by
    unfold PX.Kp
    have h1 : 3 * Pm.E / Pm.L ≤ 3 * Pm.K / 10 ^ 10 := by
      rw [div_le_div_iff₀ hLp (by norm_num)]
      nlinarith [mul_nonneg hK.le (sub_nonneg.2 hL),
        mul_nonneg (sub_nonneg.2 hEK) (by norm_num : (0 : ℝ) ≤ 10 ^ 10)]
    linarith
  have hKp0 : 0 ≤ Pm.Kp := by
    unfold PX.Kp
    have : 0 ≤ 3 * Pm.E / Pm.L := div_nonneg (by linarith [h.E0]) hLp.le
    linarith
  have hP : Pl (l - 1) ^ 2 ≤ π * (2 * (l : ℝ) - 1) / 8 := by
    have := (PX.Pl_sq (l - 1) hm1).2
    rw [hcast] at this
    calc Pl (l - 1) ^ 2 ≤ π * (2 * ((l : ℝ) - 1) + 1) / 8 := this
      _ = π * (2 * (l : ℝ) - 1) / 8 := by ring
  have hcore := s_core Pm.K Pm.Kp (Pl (l - 1)) (l : ℝ) hlr hK hKp0 hKp hP
  have h5 : 5 / Pm.L ≤ 1 := by rw [div_le_one hLp]; linarith
  linarith

lemma s_mono (h : Pm.RecHyp) (l : ℕ) (hl : Pm.bstar + 1 < l) (hln : l ≤ Pm.c.n) :
    sS Pm l ≤ sS Pm (l - 1) := by
  have := (backHyp h).s_anti (l - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at this

lemma delta_pos (h : Pm.RecHyp) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n) : 0 < Pm.delta l := by
  have hLp := rec_Lpos h
  have := (h.room l hl hln ⟨0, by have := h.n1; omega⟩).2.2.1
  have : 0 < 1 / (2 * Pm.L) := by positivity
  linarith

lemma decomp (h : Pm.RecHyp) (l : ℕ) (hl : l ∈ Ioc Pm.bstar Pm.c.n) :
    Pm.L * ((sS Pm l : ℝ) * epsL Pm l) =
      (sS Pm l : ℝ) ^ 2 * Pm.w + (sS Pm l : ℝ) * Real.log (4 / Pm.eps) +
        (sS Pm l : ℝ) * Real.log (Pm.c.n / ((l : ℝ) - 1)) +
        (sS Pm l : ℝ) * Real.log (1 / Pm.delta (l - 1)) + 10 * (sS Pm l : ℝ) := by
  have hl' := mem_Ioc.1 hl
  have hb2 := rec_bstar_two h
  have hLp := rec_Lpos h
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  have hδ := delta_pos h (l - 1) (by omega) (by omega)
  have he := h.eps0
  have hnpos := rec_npos h
  have hβ : 4 / Pm.beta l =
      (4 / Pm.eps) * (Pm.c.n / ((l : ℝ) - 1)) * (1 / Pm.delta (l - 1)) := by
    rw [Pm.beta_back l hl'.1]
    unfold PX.betaB
    have : (l : ℝ) - 1 ≠ 0 := by linarith
    have : Pm.delta (l - 1) ≠ 0 := hδ.ne'
    field_simp
  have hl1pos : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hx1 : (4 / Pm.eps) * (Pm.c.n / ((l : ℝ) - 1)) ≠ 0 := by positivity
  have hx2 : 1 / Pm.delta (l - 1) ≠ 0 := by positivity
  have hx3 : 4 / Pm.eps ≠ 0 := by positivity
  have hx4 : (Pm.c.n : ℝ) / ((l : ℝ) - 1) ≠ 0 := by positivity
  unfold epsL
  rw [hβ, Real.log_mul hx1 hx2, Real.log_mul hx3 hx4]
  field_simp
  ring

/-- `log(1/δ_{l-1}) = log 16 + log⁺(1/(2 s_{l-1} - ξ_{l-2} + 10/L))` for `l - 1 > b_*` -/
lemma log_delta_eq (h : Pm.RecHyp) (l : ℕ) (hl : Pm.bstar + 1 < l) :
    Real.log (1 / Pm.delta (l - 1)) =
      Real.log 16 + logp (2 * sS Pm (l - 1) - Pm.xiL (l - 1 - 1) + 10 / Pm.L) := by
  have hLp := rec_Lpos h
  have hb2 := rec_bstar_two h
  have hδ : Pm.delta (l - 1) = Pm.deltaB (l - 1) (Pm.F (l - 1 - 1)) :=
    (Pm.F_back (l - 1) (by omega) (by omega)).2
  have hx : 2 * (Pm.sB (l - 1) (Pm.F (l - 1 - 1)) : ℝ) - Pm.F (l - 1 - 1) / (((l - 1 : ℕ) : ℝ) - 1) =
      2 * sS Pm (l - 1) - Pm.xiL (l - 1 - 1) + 10 / Pm.L := by
    unfold sS PX.xiL
    have : ((l - 1 - 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ l - 1)]; simp
    rw [this]; ring
  have hpos : 0 < 2 * (sS Pm (l - 1) : ℝ) - Pm.xiL (l - 1 - 1) + 10 / Pm.L := by
    rw [← hx]
    have : (Pm.F (l - 1 - 1) / (((l - 1 : ℕ) : ℝ) - 1) + 10 / Pm.L) / 2 ≤
        (Pm.sB (l - 1) (Pm.F (l - 1 - 1)) : ℝ) := Nat.le_ceil _
    have : 0 < 10 / Pm.L := by positivity
    linarith
  rw [hδ]
  unfold PX.deltaB
  rw [hx]
  set x := 2 * (sS Pm (l - 1) : ℝ) - Pm.xiL (l - 1 - 1) + 10 / Pm.L with hxdef
  have hmin : 0 < min 1 x := lt_min (by norm_num) hpos
  rw [one_div_div, Real.log_div (by norm_num) hmin.ne']
  unfold logp
  rcases le_total x 1 with hx1 | hx1
  · rw [min_eq_right hx1, max_eq_right (by have := Real.log_nonpos hpos.le hx1; linarith)]
    ring
  · rw [min_eq_left hx1, Real.log_one, max_eq_left (by have := Real.log_nonneg hx1; linarith)]
    ring

end PXc
end PrimesX6Aux
end X
end SpherePack
