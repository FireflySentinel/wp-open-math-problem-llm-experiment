import SpherePack.PrimesX6Aux6

/-!
# `F_n ≤ (3+λ) n + π K²/(16(2-λ)) + C n/L` (31), from explicit numerical conditions.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc

/-- the numerical conditions used for (31) -/
structure NumHyp (Pm : PX) (B₂ eps₀ : ℝ) : Prop where
  hyp : Hyp Pm
  hb2 : 2 ≤ Pm.bstar
  hbn : Pm.bstar < Pm.c.n
  hB : ∀ l, 3 ≤ l → Pm.BF l ≤ 10
  hB2 : Pm.BF 2 ≤ B₂
  hB20 : 0 ≤ B₂
  hB2K : (2 * B₂ + 4) * Pm.hstar ≤ Pm.K
  hh1 : Pm.L / 200 ≤ Pm.hstar
  hKL : Pm.L ^ 3 ≤ Pm.K
  hL : 10 ^ 10 ≤ Pm.L
  hKn1 : Pm.K ^ 2 ≤ 30 * Pm.c.n
  hKn2 : 32 * (Pm.c.n : ℝ) ≤ π * Pm.K ^ 2
  hlogE : Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) ≤ Pm.L / 10
  hwlog : Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar) ≤ 3
  heps₀ : 0 < eps₀
  heps : eps₀ ≤ Pm.eps

variable {Pm : PX} {B₂ eps₀ : ℝ}

lemma NumHyp.hstar_le (h : NumHyp Pm B₂ eps₀) : (Pm.hstar : ℝ) ≤ Pm.L / 100 :=
  Nat.floor_le (by have := h.hyp.hLpos; positivity)

lemma NumHyp.hstar_pos (h : NumHyp Pm B₂ eps₀) : (0 : ℝ) < Pm.hstar := by
  have := h.hh1; have := h.hL; linarith

lemma NumHyp.KL (h : NumHyp Pm B₂ eps₀) : Pm.L ≤ Pm.K := by
  have h3 := h.hKL; have hL := h.hL
  have h1 : (1 : ℝ) ≤ Pm.L := by linarith
  have : Pm.L ≤ Pm.L ^ 3 := by
    calc Pm.L = Pm.L * 1 * 1 := by ring
      _ ≤ Pm.L * Pm.L * Pm.L := by gcongr <;> linarith
      _ = Pm.L ^ 3 := by ring
  linarith

lemma NumHyp.bstar_ge (h : NumHyp Pm B₂ eps₀) : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar :=
  Nat.le_ceil _

lemma NumHyp.bstar_le (h : NumHyp Pm B₂ eps₀) : (Pm.bstar : ℝ) ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

lemma NumHyp.sqrt_bstar_ge (h : NumHyp Pm B₂ eps₀) : Pm.K / Pm.hstar ≤ √(Pm.bstar : ℝ) := by
  have hK : 0 < Pm.K := by linarith [h.hyp.hK]
  rw [show Pm.K / Pm.hstar = √((Pm.K / Pm.hstar) ^ 2) by
    rw [Real.sqrt_sq (by have := h.hstar_pos; positivity)]]
  apply Real.sqrt_le_sqrt; rw [div_pow]; exact h.bstar_ge

lemma NumHyp.sqrt_bstar_le (h : NumHyp Pm B₂ eps₀) : √(Pm.bstar : ℝ) ≤ 201 * Pm.K / Pm.L := by
  have hK : 0 < Pm.K := by linarith [h.hyp.hK]
  have hhs := h.hstar_pos
  have hLp := h.hyp.hLpos
  have h1 : √(Pm.bstar : ℝ) ≤ Pm.K / Pm.hstar + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := h.bstar_le
    have e : (Pm.K / Pm.hstar + 1) ^ 2 = Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 2 * (Pm.K / Pm.hstar) + 1 := by ring
    rw [e]; have : 0 ≤ Pm.K / Pm.hstar := by positivity
    linarith
  have h2 : Pm.K / Pm.hstar ≤ 200 * Pm.K / Pm.L := by
    rw [div_le_div_iff₀ hhs hLp]; have := h.hh1; nlinarith
  have h3 : 1 ≤ Pm.K / Pm.L := by rw [le_div_iff₀ hLp]; linarith [h.KL]
  have : 200 * Pm.K / Pm.L + 1 ≤ 201 * Pm.K / Pm.L := by
    rw [show 201 * Pm.K / Pm.L = 200 * Pm.K / Pm.L + Pm.K / Pm.L by ring]; linarith
  linarith

lemma NumHyp.bstar_pos (h : NumHyp Pm B₂ eps₀) : (0 : ℝ) < Pm.bstar := by
  have := h.hb2; have : (2 : ℝ) ≤ Pm.bstar := by exact_mod_cast this
  linarith

/-- `Δ₀ = 2B₂ + 4 + 28√b_* ≤ 5828 K/L` -/
lemma NumHyp.Delta0_le (h : NumHyp Pm B₂ eps₀) :
    2 * B₂ + 4 + 28 * √(Pm.bstar : ℝ) ≤ 5828 * Pm.K / Pm.L := by
  have hhs := h.hstar_pos
  have hLp := h.hyp.hLpos
  have h1 : 2 * B₂ + 4 ≤ Pm.K / Pm.hstar := by rw [le_div_iff₀ hhs]; exact h.hB2K
  have h2 : Pm.K / Pm.hstar ≤ 200 * Pm.K / Pm.L := by
    rw [div_le_div_iff₀ hhs hLp]; have := h.hh1; have : 0 < Pm.K := by linarith [h.hyp.hK]
    nlinarith
  have h3 := h.sqrt_bstar_le
  have : 200 * Pm.K / Pm.L + 28 * (201 * Pm.K / Pm.L) = 5828 * Pm.K / Pm.L := by ring
  linarith

lemma NumHyp.Qw_le (h : NumHyp Pm B₂ eps₀) : Qw Pm.bstar ≤ 2.2 * √(Pm.bstar : ℝ) := by
  have hb := h.bstar_pos
  have hQ := Qw_sq_le Pm.bstar
  have hb1 : (1 : ℝ) ≤ Pm.bstar := by linarith [show (2 : ℝ) ≤ Pm.bstar by exact_mod_cast h.hb2]
  rw [show Qw Pm.bstar = √(Qw Pm.bstar ^ 2) by rw [Real.sqrt_sq (Qw_pos _).le]]
  rw [show 2.2 * √(Pm.bstar : ℝ) = √(2.2 ^ 2 * Pm.bstar) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  have := Real.pi_lt_d2
  nlinarith

/-- `ξ_{b_*} ≤ 1.2 h_* + 1` -/
lemma NumHyp.xi_bstar_le (h : NumHyp Pm B₂ eps₀) : xi Pm Pm.bstar ≤ 1.2 * Pm.hstar + 1 := by
  have hF := h.hyp.F_bstar_le (by have := h.hb2; omega) h.hB B₂ (fun _ => h.hB2) h.hB20
  have hb := h.bstar_pos
  have hLp := h.hyp.hLpos
  have hK : 0 < Pm.K := by linarith [h.hyp.hK]
  have hhs := h.hstar_pos
  have hsb := Real.sqrt_pos.2 hb
  have hQ := h.Qw_le
  have hΔ := h.Delta0_le
  have hsq := Real.sq_sqrt hb.le
  have hsge := h.sqrt_bstar_ge
  unfold xi
  have h10 : 10 / Pm.L ≤ 1 := by rw [div_le_one hLp]; linarith [h.hL]
  have hin : Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ) ≤ Pm.K / 2 + 5828 * Pm.K / Pm.L := by
    linarith
  have hin0 : 0 ≤ Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ) := by
    have := h.hB20; positivity
  have hF' : Pm.F Pm.bstar / Pm.bstar ≤ 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) / √(Pm.bstar : ℝ) := by
    rw [div_le_div_iff₀ hb hsb]
    calc Pm.F Pm.bstar * √(Pm.bstar : ℝ) ≤
        (Qw Pm.bstar * (Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ))) * √(Pm.bstar : ℝ) :=
          mul_le_mul_of_nonneg_right hF hsb.le
      _ ≤ (2.2 * √(Pm.bstar : ℝ) * (Pm.K / 2 + 5828 * Pm.K / Pm.L)) * √(Pm.bstar : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hsb.le
          exact mul_le_mul hQ hin hin0 (by positivity)
      _ = 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) * (√(Pm.bstar : ℝ)) ^ 2 := by ring
      _ = 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) * Pm.bstar := by rw [hsq]
  have h2 : 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) / √(Pm.bstar : ℝ) ≤
      2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) / (Pm.K / Pm.hstar) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsge
  have h3 : 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) / (Pm.K / Pm.hstar) =
      Pm.hstar * (1.1 + 12821.6 / Pm.L) := by field_simp; ring
  have h4 : (Pm.hstar : ℝ) * (1.1 + 12821.6 / Pm.L) ≤ 1.2 * Pm.hstar := by
    have : 12821.6 / Pm.L ≤ 0.1 := by rw [div_le_iff₀ hLp]; linarith [h.hL]
    nlinarith
  linarith

lemma NumHyp.xi_bstar_le' (h : NumHyp Pm B₂ eps₀) : xi Pm Pm.bstar ≤ Pm.L / 50 := by
  have := h.xi_bstar_le; have := h.hstar_le; have := h.hL; linarith

lemma NumHyp.epsNum (h : NumHyp Pm B₂ eps₀) : EpsNum Pm := by
  unfold EpsNum
  have hLp := h.hyp.hLpos
  have hx := h.xi_bstar_le'
  have hL := h.hL
  have hmax : max (xi Pm Pm.bstar) 3 ≤ Pm.L / 50 := max_le hx (by linarith)
  have hw1 := h.hyp.hw1
  have hw0 := h.hyp.hw0
  have h1 : (max (xi Pm Pm.bstar) 3 / 2 + 1) * Pm.w / Pm.L ≤ 1 / 50 := by
    rw [div_le_iff₀ hLp]
    have : 0 ≤ max (xi Pm Pm.bstar) 3 / 2 + 1 := by
      have := le_max_right (xi Pm Pm.bstar) 3; linarith
    nlinarith
  have h2 : Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) / Pm.L ≤ 1 / 10 := by
    rw [div_le_iff₀ hLp]; linarith [h.hlogE]
  have h3 : 10 / Pm.L ≤ 1 / 50 := by rw [div_le_iff₀ hLp]; linarith
  linarith

/-- `b_* Ψ(ξ_{b_*}) ≤ π K²/16 + 142100 n/L` (case A) -/
lemma NumHyp.bstar_Psi_le (h : NumHyp Pm B₂ eps₀) (hx2 : 2 < xi Pm Pm.bstar) :
    (Pm.bstar : ℝ) * Psi Pm.lam (xi Pm Pm.bstar) ≤ π * Pm.K ^ 2 / 16 + 143000 * Pm.c.n / Pm.L := by
  have hF := h.hyp.F_bstar_le (by have := h.hb2; omega) h.hB B₂ (fun _ => h.hB2) h.hB20
  have hb := h.bstar_pos
  have hLp := h.hyp.hLpos
  have hK : 0 < Pm.K := by linarith [h.hyp.hK]
  have hhs := h.hstar_pos
  have hsb := Real.sqrt_pos.2 hb
  have hsq := Real.sq_sqrt hb.le
  have hΔ := h.Delta0_le
  have hsbl := h.sqrt_bstar_le
  have hPsi := Psi_le_sq Pm.lam h.hyp.hlam0 (by linarith [h.hyp.hlam1]) hx2
  have hQ0 := Qw_pos Pm.bstar
  have hQge : √(Pm.bstar : ℝ) ≤ Qw Pm.bstar := by
    have := Qw_ge Pm.bstar
    have : √(Pm.bstar : ℝ) ≤ √(π * Pm.bstar) := Real.sqrt_le_sqrt (by
      have := Real.pi_gt_three; nlinarith)
    linarith
  set Δ' := 5828 * Pm.K / Pm.L + √(Pm.bstar : ℝ) with hΔ'
  have hΔ'le : Δ' ≤ 6029 * Pm.K / Pm.L := by
    rw [hΔ']; have : 5828 * Pm.K / Pm.L + 201 * Pm.K / Pm.L = 6029 * Pm.K / Pm.L := by ring
    linarith
  have hΔ'0 : 0 ≤ Δ' := by positivity
  -- `F + 10 b/L ≤ Qw (K/2 + Δ')`
  have hFb : Pm.F Pm.bstar + 10 * Pm.bstar / Pm.L ≤ Qw Pm.bstar * (Pm.K / 2 + Δ') := by
    have h1 : 10 * (Pm.bstar : ℝ) / Pm.L ≤ Qw Pm.bstar * √(Pm.bstar : ℝ) := by
      calc 10 * (Pm.bstar : ℝ) / Pm.L ≤ Pm.bstar := by
            rw [div_le_iff₀ hLp]; nlinarith [h.hL]
        _ = √(Pm.bstar : ℝ) * √(Pm.bstar : ℝ) := by rw [← sq, hsq]
        _ ≤ Qw Pm.bstar * √(Pm.bstar : ℝ) := by gcongr
    have h2 : Qw Pm.bstar * (Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ)) ≤
        Qw Pm.bstar * (Pm.K / 2 + 5828 * Pm.K / Pm.L) := by
      apply mul_le_mul_of_nonneg_left _ hQ0.le; linarith
    have : Qw Pm.bstar * (Pm.K / 2 + Δ') = Qw Pm.bstar * (Pm.K / 2 + 5828 * Pm.K / Pm.L) +
        Qw Pm.bstar * √(Pm.bstar : ℝ) := by rw [hΔ']; ring
    linarith
  have hxi : (Pm.bstar : ℝ) * (xi Pm Pm.bstar) ^ 2 / 4 =
      (Pm.F Pm.bstar + 10 * Pm.bstar / Pm.L) ^ 2 / (4 * Pm.bstar) := by
    unfold xi; field_simp
  have hF0 : 0 ≤ Pm.F Pm.bstar + 10 * Pm.bstar / Pm.L := by
    have := h.hyp.F_nonneg Pm.bstar (by have := h.hb2; omega) h.hbn.le
    positivity
  have hQsq := Qw_sq_le Pm.bstar
  calc (Pm.bstar : ℝ) * Psi Pm.lam (xi Pm Pm.bstar) ≤ (Pm.bstar : ℝ) * (xi Pm Pm.bstar) ^ 2 / 4 := by
        rw [mul_div_assoc]; gcongr
    _ = (Pm.F Pm.bstar + 10 * Pm.bstar / Pm.L) ^ 2 / (4 * Pm.bstar) := hxi
    _ ≤ (Qw Pm.bstar * (Pm.K / 2 + Δ')) ^ 2 / (4 * Pm.bstar) := by gcongr
    _ = Qw Pm.bstar ^ 2 * (Pm.K / 2 + Δ') ^ 2 / (4 * Pm.bstar) := by ring
    _ ≤ (2 * Pm.bstar + 1) * (π / 2) * (Pm.K / 2 + Δ') ^ 2 / (4 * Pm.bstar) := by gcongr
    _ = π * Pm.K ^ 2 / 16 + π / 8 * (2 * Pm.K * Δ' + 2 * Δ' ^ 2 + (Pm.K / 2 + Δ') ^ 2 / Pm.bstar) := by
        field_simp; ring
    _ ≤ π * Pm.K ^ 2 / 16 + 143000 * Pm.c.n / Pm.L := by
        have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by have := h.hbn; omega)
        have hKn := h.hKn1
        -- the three pieces
        have p1 : 2 * Pm.K * Δ' ≤ 361740 * Pm.c.n / Pm.L := by
          calc 2 * Pm.K * Δ' ≤ 2 * Pm.K * (6029 * Pm.K / Pm.L) := by gcongr
            _ = 12058 * Pm.K ^ 2 / Pm.L := by ring
            _ ≤ 12058 * (30 * Pm.c.n) / Pm.L := by gcongr
            _ = 361740 * Pm.c.n / Pm.L := by ring
        have p2 : 2 * Δ' ^ 2 ≤ Pm.c.n / Pm.L := by
          calc 2 * Δ' ^ 2 ≤ 2 * (6029 * Pm.K / Pm.L) ^ 2 := by gcongr
            _ = 2 * 6029 ^ 2 * Pm.K ^ 2 / Pm.L ^ 2 := by ring
            _ ≤ 2 * 6029 ^ 2 * (30 * Pm.c.n) / Pm.L ^ 2 := by gcongr
            _ ≤ Pm.c.n / Pm.L := by
                rw [div_le_div_iff₀ (by positivity) hLp]
                have h1 : (2 * 6029 ^ 2 * 30 : ℝ) ≤ Pm.L := by linarith [h.hL]
                calc 2 * 6029 ^ 2 * (30 * (Pm.c.n : ℝ)) * Pm.L = (2 * 6029 ^ 2 * 30) * (Pm.c.n * Pm.L) := by ring
                  _ ≤ Pm.L * (Pm.c.n * Pm.L) := by gcongr
                  _ = Pm.c.n * Pm.L ^ 2 := by ring
        have p3 : (Pm.K / 2 + Δ') ^ 2 / Pm.bstar ≤ Pm.c.n / Pm.L := by
          have hb' := h.bstar_ge
          have hKD : Pm.K / 2 + Δ' ≤ Pm.K := by
            have : 6029 * Pm.K / Pm.L ≤ Pm.K / 2 := by
              rw [div_le_iff₀ hLp]; nlinarith [h.hL]
            linarith
          calc (Pm.K / 2 + Δ') ^ 2 / Pm.bstar ≤ Pm.K ^ 2 / (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2) := by
                gcongr
            _ = (Pm.hstar : ℝ) ^ 2 := by field_simp
            _ ≤ (Pm.L / 100) ^ 2 := by gcongr; exact h.hstar_le
            _ ≤ Pm.c.n / Pm.L := by
                rw [le_div_iff₀ hLp]
                have hK3 := h.hKL
                have h6 : Pm.L ^ 6 ≤ Pm.K ^ 2 := by
                  calc Pm.L ^ 6 = (Pm.L ^ 3) ^ 2 := by ring
                    _ ≤ Pm.K ^ 2 := by gcongr
                have hL1 : (1 : ℝ) ≤ Pm.L := by linarith [h.hL]
                have hL3 : (0 : ℝ) ≤ Pm.L ^ 3 := by positivity
                have h7 : (Pm.L / 100) ^ 2 * Pm.L = Pm.L ^ 3 / 10000 := by ring
                have h8 : Pm.L ^ 3 / 10000 ≤ Pm.L ^ 6 / 30 := by
                  have : Pm.L ^ 3 ≤ Pm.L ^ 6 := by
                    calc Pm.L ^ 3 = Pm.L ^ 3 * 1 := by ring
                      _ ≤ Pm.L ^ 3 * Pm.L ^ 3 := by gcongr; exact one_le_pow₀ hL1
                      _ = Pm.L ^ 6 := by ring
                  linarith
                rw [h7]; linarith
        have hpi := Real.pi_lt_d2
        have : π / 8 * (2 * Pm.K * Δ' + 2 * Δ' ^ 2 + (Pm.K / 2 + Δ') ^ 2 / Pm.bstar) ≤
            π / 8 * (361742 * Pm.c.n / Pm.L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 361740 * (Pm.c.n : ℝ) / Pm.L + Pm.c.n / Pm.L + Pm.c.n / Pm.L = 361742 * Pm.c.n / Pm.L := by
            ring
          linarith
        have : π / 8 * (361742 * Pm.c.n / Pm.L) ≤ 143000 * Pm.c.n / Pm.L := by
          rw [show π / 8 * (361742 * (Pm.c.n : ℝ) / Pm.L) = π * 361742 / 8 * (Pm.c.n / Pm.L) by ring,
            show 143000 * (Pm.c.n : ℝ) / Pm.L = 143000 * (Pm.c.n / Pm.L) by ring]
          have hp : π * 361742 / 8 ≤ 143000 := by linarith
          exact mul_le_mul_of_nonneg_right hp (by positivity)
        linarith

/-- `c ≤ 2K` -/
lemma NumHyp.cxi_le (h : NumHyp Pm B₂ eps₀) : cxi Pm ≤ 2 * Pm.K := by
  have hF := h.hyp.F_bstar_le (by have := h.hb2; omega) h.hB B₂ (fun _ => h.hB2) h.hB20
  have hb := h.bstar_pos
  have hLp := h.hyp.hLpos
  have hK : 0 < Pm.K := by linarith [h.hyp.hK]
  have hsb := Real.sqrt_pos.2 hb
  have hsq := Real.sq_sqrt hb.le
  have hΔ := h.Delta0_le
  have hQ := h.Qw_le
  have hsbl := h.sqrt_bstar_le
  unfold cxi
  have hb1 : (1 : ℝ) ≤ Pm.bstar := by linarith [show (2 : ℝ) ≤ Pm.bstar by exact_mod_cast h.hb2]
  have h2b : √(2 * (Pm.bstar : ℝ) + 1) ≤ 2 * √(Pm.bstar : ℝ) := by
    rw [show 2 * √(Pm.bstar : ℝ) = √(4 * Pm.bstar) by
      rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt; linarith
  -- `ξ √b ≤ 1.2 K`
  have hxi : xi Pm Pm.bstar * √(Pm.bstar : ℝ) ≤ 1.2 * Pm.K := by
    unfold xi
    have hin : Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ) ≤ Pm.K / 2 + 5828 * Pm.K / Pm.L := by
      linarith
    have hin0 : 0 ≤ Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ) := by
      have := h.hB20; positivity
    have h1 : Pm.F Pm.bstar / Pm.bstar * √(Pm.bstar : ℝ) ≤ 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      calc Pm.F Pm.bstar * √(Pm.bstar : ℝ) ≤
          (Qw Pm.bstar * (Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ))) * √(Pm.bstar : ℝ) :=
            mul_le_mul_of_nonneg_right hF hsb.le
        _ ≤ (2.2 * √(Pm.bstar : ℝ) * (Pm.K / 2 + 5828 * Pm.K / Pm.L)) * √(Pm.bstar : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hsb.le
            exact mul_le_mul hQ hin hin0 (by positivity)
        _ = 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) * (√(Pm.bstar : ℝ)) ^ 2 := by ring
        _ = 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) * Pm.bstar := by rw [hsq]
    have h2 : 10 / Pm.L * √(Pm.bstar : ℝ) ≤ 201 * Pm.K / Pm.L := by
      calc 10 / Pm.L * √(Pm.bstar : ℝ) ≤ 1 * √(Pm.bstar : ℝ) := by
            gcongr; rw [div_le_one hLp]; linarith [h.hL]
        _ ≤ 201 * Pm.K / Pm.L := by linarith
    have h3 : 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) + 201 * Pm.K / Pm.L ≤ 1.2 * Pm.K := by
      have h31 : (2.2 * 5828 + 201) * Pm.K / Pm.L ≤ 0.1 * Pm.K := by
        rw [div_le_iff₀ hLp]
        have hc : (2.2 * 5828 + 201 : ℝ) ≤ 0.1 * Pm.L := by linarith [h.hL]
        have := mul_le_mul_of_nonneg_right hc hK.le
        linarith
      have e : 2.2 * (Pm.K / 2 + 5828 * Pm.K / Pm.L) + 201 * Pm.K / Pm.L =
          1.1 * Pm.K + (2.2 * 5828 + 201) * Pm.K / Pm.L := by ring
      linarith
    rw [add_mul]; linarith
  have hx := h.xi_bstar_le
  have hxpos : 0 ≤ xi Pm Pm.bstar := xi_nonneg h.hyp Pm.bstar (by have := h.hb2; omega) h.hbn.le
  rcases le_or_gt (xi Pm Pm.bstar) 3 with h3 | h3
  · have : (xi Pm Pm.bstar - 3) / 2 * √(2 * (Pm.bstar : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  calc (xi Pm Pm.bstar - 3) / 2 * √(2 * (Pm.bstar : ℝ) + 1)
      ≤ xi Pm Pm.bstar / 2 * (2 * √(Pm.bstar : ℝ)) := by gcongr; linarith
    _ = xi Pm Pm.bstar * √(Pm.bstar : ℝ) := by ring
    _ ≤ 2 * Pm.K := by linarith

/-- `L ∑ s_l ε_l ≤ (2000 + 27 log(4/ε₀)) n` (case A) -/
lemma NumHyp.sum_eps_le' (h : NumHyp Pm B₂ eps₀) (hA : CaseA Pm) :
    Pm.L * ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
      (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n := by
  have hS := h.hyp.sum_eps_le h.hb2 h.hbn h.epsNum hA
  refine hS.trans ?_
  have hLp := h.hyp.hLpos
  have hK : 0 < Pm.K := by linarith [h.hyp.hK]
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by have := h.hbn; omega)
  have hc0 := Hyp.cxi_nonneg hA h.hbn
  have hc := h.cxi_le
  have hKn := h.hKn1
  have hc2 : cxi Pm ^ 2 ≤ 120 * Pm.c.n := by
    calc cxi Pm ^ 2 ≤ (2 * Pm.K) ^ 2 := by gcongr
      _ = 4 * Pm.K ^ 2 := by ring
      _ ≤ 120 * Pm.c.n := by linarith
  have hsn := Real.sq_sqrt hn.le
  have hKsq : Pm.K ≤ 6 * √(Pm.c.n : ℝ) := by
    rw [show 6 * √(Pm.c.n : ℝ) = √(36 * Pm.c.n) by
      rw [Real.sqrt_mul (by norm_num), show √(36 : ℝ) = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    rw [Real.le_sqrt hK.le (by positivity)]; linarith
  have hcn : cxi Pm * √(Pm.c.n : ℝ) ≤ 12 * Pm.c.n := by
    calc cxi Pm * √(Pm.c.n : ℝ) ≤ (2 * Pm.K) * √(Pm.c.n : ℝ) := by gcongr
      _ ≤ (2 * (6 * √(Pm.c.n : ℝ))) * √(Pm.c.n : ℝ) := by gcongr
      _ = 12 * (√(Pm.c.n : ℝ)) ^ 2 := by ring
      _ = 12 * Pm.c.n := by rw [hsn]
  have hM := h.xi_bstar_le'
  have hM0 : 0 ≤ xi Pm Pm.bstar := xi_nonneg h.hyp Pm.bstar (by have := h.hb2; omega) h.hbn.le
  set M := xi Pm Pm.bstar / 2 + 1 with hMdef
  have hMle : M ≤ Pm.L / 100 + 1 := by rw [hMdef]; linarith
  have hM0' : 0 ≤ M := by rw [hMdef]; linarith
  have hL := h.hL
  -- `n ≥ L⁶/30`
  have hn6 : Pm.L ^ 6 ≤ 30 * Pm.c.n := by
    have h6 : Pm.L ^ 6 ≤ Pm.K ^ 2 := by
      calc Pm.L ^ 6 = (Pm.L ^ 3) ^ 2 := by ring
        _ ≤ Pm.K ^ 2 := by gcongr; exact h.hKL
    linarith
  have hL1 : (1 : ℝ) ≤ Pm.L := by linarith
  have hLL : Pm.L ^ 3 ≤ Pm.c.n := by
    have : 30 * Pm.L ^ 3 ≤ Pm.L ^ 6 := by
      have : (30 : ℝ) ≤ Pm.L ^ 3 := by
        calc (30 : ℝ) ≤ Pm.L := by linarith
          _ ≤ Pm.L ^ 3 := by
            calc Pm.L = Pm.L * 1 * 1 := by ring
              _ ≤ Pm.L * Pm.L * Pm.L := by gcongr <;> linarith
              _ = Pm.L ^ 3 := by ring
      calc 30 * Pm.L ^ 3 ≤ Pm.L ^ 3 * Pm.L ^ 3 := by gcongr
        _ = Pm.L ^ 6 := by ring
    linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have hlog16 : Real.log 16 ≤ 3 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have hlog16' : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hlogL : Real.log (Pm.L / 10) ≤ Pm.L := by
    have := Real.log_le_sub_one_of_pos (show 0 < Pm.L / 10 by positivity); linarith
  have hlogL0 : 0 ≤ Real.log (Pm.L / 10) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hle : Real.log (4 / Pm.eps) ≤ Real.log (4 / eps₀) := by
    apply Real.log_le_log (by have := h.hyp.heps0; positivity)
    exact div_le_div_of_nonneg_left (by norm_num) h.heps₀ h.heps
  have hle0 : 0 ≤ Real.log (4 / Pm.eps) := by
    apply Real.log_nonneg; rw [le_div_iff₀ h.hyp.heps0]; linarith [h.hyp.heps1]
  have hw := h.hyp.hw1
  have hw0 := h.hyp.hw0
  have hwl := h.hwlog
  have hlogb : 0 ≤ Real.log Pm.c.n - Real.log Pm.bstar := by
    rw [sub_nonneg]; apply Real.log_le_log h.bstar_pos
    exact_mod_cast h.hbn.le
  -- the pieces
  have hpos : 0 ≤ 2.5 * (Pm.c.n : ℝ) + 2 * cxi Pm * √(Pm.c.n : ℝ) :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hc0) (Real.sqrt_nonneg _))
  have p1 : Pm.w * (12.5 * Pm.c.n + 2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) ≤
      732.5 * Pm.c.n := by
    have hA1 : Pm.w * (2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) ≤ (720 : ℝ) * Pm.c.n := by
      have e : Pm.w * (2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) =
          2 * cxi Pm ^ 2 * (Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar)) := by ring
      rw [e]
      have h1 : 2 * cxi Pm ^ 2 * (Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar)) ≤
          2 * cxi Pm ^ 2 * 3 := mul_le_mul_of_nonneg_left hwl (by positivity)
      linarith
    have hA2 : Pm.w * (12.5 * (Pm.c.n : ℝ)) ≤ 12.5 * Pm.c.n := by
      have := mul_le_mul_of_nonneg_right hw (show (0 : ℝ) ≤ 12.5 * Pm.c.n by positivity)
      linarith
    have e : Pm.w * (12.5 * Pm.c.n + 2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) =
        Pm.w * (12.5 * (Pm.c.n : ℝ)) + Pm.w * (2 * cxi Pm ^ 2 * (Real.log Pm.c.n - Real.log Pm.bstar)) := by
      ring
    rw [e]; linarith
  have hcn2 : 2.5 * (Pm.c.n : ℝ) + 2 * cxi Pm * √(Pm.c.n : ℝ) ≤ 26.5 * Pm.c.n := by linarith
  have p2 : (Real.log (4 / Pm.eps) + 10) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) ≤
      (Real.log (4 / eps₀) + 10) * (26.5 * Pm.c.n) := by
    calc (Real.log (4 / Pm.eps) + 10) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ))
        ≤ (Real.log (4 / eps₀) + 10) * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ ≤ (Real.log (4 / eps₀) + 10) * (26.5 * Pm.c.n) := by
          apply mul_le_mul_of_nonneg_left hcn2; linarith
  have p3 : 2.5 * (Pm.c.n : ℝ) + 16 * cxi Pm * √(Pm.c.n : ℝ) ≤ 194.5 * Pm.c.n := by linarith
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
  have p5 : Real.log 16 * (2.5 * Pm.c.n + 2 * cxi Pm * √(Pm.c.n : ℝ)) ≤ 3 * (26.5 * Pm.c.n) :=
    mul_le_mul hlog16 hcn2 hpos (by norm_num)
  have p6 : (75 * Pm.c.n + 12 * cxi Pm ^ 2) * (4 / 9) ≤ 673.4 * Pm.c.n := by linarith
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
  have : 732.5 * (Pm.c.n : ℝ) + (Real.log (4 / eps₀) + 10) * (26.5 * Pm.c.n) + 194.5 * Pm.c.n +
      (Pm.c.n + 3 * (26.5 * Pm.c.n) + (673.4 * Pm.c.n + Pm.c.n)) ≤
      (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n := by
    have hl0 : 0 ≤ Real.log (4 / eps₀) := le_trans hle0 hle
    have hln : 0 ≤ Real.log (4 / eps₀) * Pm.c.n := mul_nonneg hl0 hn.le
    have e1 : (Real.log (4 / eps₀) + 10) * (26.5 * (Pm.c.n : ℝ)) =
        26.5 * (Real.log (4 / eps₀) * Pm.c.n) + 265 * Pm.c.n := by ring
    have e2 : (2000 + 27 * Real.log (4 / eps₀)) * (Pm.c.n : ℝ) =
        2000 * Pm.c.n + 27 * (Real.log (4 / eps₀) * Pm.c.n) := by ring
    rw [e1, e2]
    linarith
  linarith

/-- (31): `F_n ≤ (3+λ) n + π K²/(16(2-λ)) + C n/L` -/
theorem NumHyp.F_n_final (h : NumHyp Pm B₂ eps₀) :
    Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
      (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
  have hLp := h.hyp.hLpos
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast (show 0 < Pm.c.n by have := h.hbn; omega)
  have hlam0 := h.hyp.hlam0
  have hlam1 := h.hyp.hlam1
  have h2l : (0 : ℝ) < 2 - Pm.lam := by linarith
  have hle0 : 0 ≤ Real.log (4 / eps₀) := by
    apply Real.log_nonneg; rw [le_div_iff₀ h.heps₀]
    have := h.heps; have := h.hyp.heps1; linarith
  have herr0 : 0 ≤ (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by positivity
  rcases h.hyp.F_n_le h.hb2 h.hbn h.epsNum with hB | ⟨hA, hF⟩
  · -- `F_n ≤ 4 n`
    have : 2 * (Pm.c.n : ℝ) / (2 - Pm.lam) ≤ π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) := by
      rw [div_le_div_iff₀ h2l (by positivity)]
      have := h.hKn2
      nlinarith
    have : (Pm.c.n : ℝ) ≤ 2 * Pm.c.n / (2 - Pm.lam) := by
      rw [le_div_iff₀ h2l]; nlinarith
    nlinarith
  · have hxb : 4 < xi Pm Pm.bstar := by simpa using hA (Pm.bstar + 1) (by have := h.hbn; omega) (by have := h.hbn; omega)
    have h1 := h.bstar_Psi_le (by linarith)
    have hM := h.xi_bstar_le'
    have hM0 : 0 ≤ xi Pm Pm.bstar := by linarith
    have hL := h.hL
    have hn6 : Pm.L ^ 6 ≤ 30 * Pm.c.n := by
      have h6 : Pm.L ^ 6 ≤ Pm.K ^ 2 := by
        calc Pm.L ^ 6 = (Pm.L ^ 3) ^ 2 := by ring
          _ ≤ Pm.K ^ 2 := by gcongr; exact h.hKL
      linarith [h.hKn1]
    have h2 : (xi Pm Pm.bstar / 2 + 1) ^ 2 ≤ Pm.c.n / Pm.L := by
      rw [le_div_iff₀ hLp]
      have : (xi Pm Pm.bstar / 2 + 1) ^ 2 ≤ (Pm.L / 100 + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have : (Pm.L / 100 + 1) ^ 2 * Pm.L ≤ Pm.L ^ 6 / 30 := by
        have hL1 : (2 : ℝ) ≤ Pm.L := by linarith
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL1 3]
      nlinarith
    have h3 := h.sum_eps_le' hA
    have h3' : ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
        (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
      rw [le_div_iff₀ hLp, mul_comm]; exact h3
    have hsum : Pm.bstar * Psi Pm.lam (xi Pm Pm.bstar) + (xi Pm Pm.bstar / 2 + 1) ^ 2 +
        ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l ≤
        π * Pm.K ^ 2 / 16 + (145001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
      have e : (145001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L =
          143000 * Pm.c.n / Pm.L + Pm.c.n / Pm.L + (2000 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
        ring
      linarith
    calc Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n +
          (Pm.bstar * Psi Pm.lam (xi Pm Pm.bstar) + (xi Pm Pm.bstar / 2 + 1) ^ 2 +
            ∑ l ∈ Ioc Pm.bstar Pm.c.n, (sS Pm l : ℝ) * epsL Pm l) / (2 - Pm.lam) := hF
      _ ≤ (3 + Pm.lam) * Pm.c.n +
          (π * Pm.K ^ 2 / 16 + (145001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L) / (2 - Pm.lam) := by
          gcongr
      _ = (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
          (145001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L / (2 - Pm.lam) := by
          field_simp
          ring
      _ ≤ (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
          (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
          have hA : (145001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L / (2 - Pm.lam) ≤
              (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L := by
            rw [div_le_iff₀ h2l]
            have hx : 0 ≤ (Pm.c.n : ℝ) / Pm.L := by positivity
            rw [show (145001 + 27 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L =
                (145001 + 27 * Real.log (4 / eps₀)) * (Pm.c.n / Pm.L) by ring,
              show (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L * (2 - Pm.lam) =
                ((100000 + 16 * Real.log (4 / eps₀)) * (2 - Pm.lam)) * (Pm.c.n / Pm.L) by ring]
            apply mul_le_mul_of_nonneg_right _ hx
            nlinarith
          linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
