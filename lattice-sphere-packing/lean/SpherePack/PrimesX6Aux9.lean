import SpherePack.PrimesX6Aux8

/-!
# §6.3 of the proof with explicit constants: the expansion in `H`

`λ = 1/4 - (9/8) log H/H - (3/8) log log H/H + O(1/H)`, `A(t) = (3+t) x_* + π/(16(2-t) x_*²)`,
`2(2/3)^{1/3} A(1/4) = C_*`, `A'(1/4)/A(1/4) = 36/91`, and
`2 L^{1/3} A(λ) ≤ C_* H^{1/3} (1 - (76/273) log H/H + (32/91) log log H/H + c/H)`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-- `A(t) = (3+t) x_* + π/(16(2-t) x_*²)` -/
def Afun (t : ℝ) : ℝ := (3 + t) * xstar + π / (16 * (2 - t) * xstar ^ 2)

lemma pi_div_xstar_sq : π / xstar ^ 2 = 91 * xstar / 2 := by
  have h3 := xstar_cube
  have hx := xstar_pos
  rw [div_eq_iff (by positivity)]
  have : π = 91 * xstar ^ 3 / 2 := by rw [h3]; ring
  rw [this]; ring

lemma Afun_quarter : Afun (1 / 4) = 39 / 8 * xstar := by
  unfold Afun
  have hx := xstar_pos
  have e : π / (16 * (2 - 1 / 4) * xstar ^ 2) = (π / xstar ^ 2) / 28 := by field_simp; ring
  rw [e, pi_div_xstar_sq]; ring

/-- the exact expansion of `A` around `1/4` -/
lemma Afun_expand (h : ℝ) (hh : h < 7 / 4) :
    Afun (1 / 4 + h) = 39 / 8 * xstar * (1 + 36 / 91 * h + 16 / 147 * h ^ 2 / (1 - 4 * h / 7)) := by
  unfold Afun
  have hx := xstar_pos
  have hpi : π = 91 * xstar ^ 3 / 2 := by rw [xstar_cube]; ring
  have h1 : (1 : ℝ) - 4 * h / 7 ≠ 0 := by intro e; linarith
  have h2 : (2 : ℝ) - (1 / 4 + h) ≠ 0 := by intro e; linarith
  have h3 : (7 : ℝ) - 4 * h ≠ 0 := by intro e; linarith
  have h4 : (7 : ℝ) - h * 4 ≠ 0 := by intro e; linarith
  have h5 : (7 : ℝ) - 4 * h ≠ 0 := by intro e; linarith
  have e1 : (1 : ℝ) - 4 * h / 7 = (7 - 4 * h) / 7 := by ring
  have e2 : (2 : ℝ) - (1 / 4 + h) = (7 - 4 * h) / 4 := by ring
  rw [hpi, e1, e2]
  field_simp
  ring

lemma Afun_le (h : ℝ) (hh1 : -1 / 4 ≤ h) (hh2 : h ≤ 1 / 4) :
    Afun (1 / 4 + h) ≤ 39 / 8 * xstar * (1 + 36 / 91 * h + 8 / 63 * h ^ 2) := by
  rw [Afun_expand h (by linarith)]
  have hx := xstar_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : 6 / 7 ≤ 1 - 4 * h / 7 := by linarith
  have : 16 / 147 * h ^ 2 / (1 - 4 * h / 7) ≤ 8 / 63 * h ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := sq_nonneg h
    nlinarith
  linarith

/-- `C_* = 2 (2/3)^{1/3} A(1/4)` -/
lemma Cstar_eq : Cstar = 2 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * Afun (1 / 4) := by
  rw [Afun_quarter]
  unfold Cstar xstar
  have h27 : (3 : ℝ) = (27 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h39 : (39 / 4 : ℝ) = ((39 / 4 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hL : (3 : ℝ) * (169 * π / 336) ^ ((1 : ℝ) / 3) = (27 * (169 * π / 336)) ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← h27]
  have hR : 2 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (39 / 8 * (2 * π / 91) ^ ((1 : ℝ) / 3)) =
      ((39 / 4 : ℝ) ^ (3 : ℝ) * ((2 / 3) * (2 * π / 91))) ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← h39,
      Real.mul_rpow (by norm_num) (by positivity)]
    ring
  rw [hL, hR]
  congr 1
  rw [show (39 / 4 : ℝ) ^ (3 : ℝ) = (39 / 4) ^ (3 : ℕ) by norm_cast]
  ring

lemma Cstar_pos : 0 < Cstar := by unfold Cstar; positivity

lemma Cstar_ge : 3 ≤ Cstar := by
  unfold Cstar
  have hpi := Real.pi_gt_three
  have : (1 : ℝ) ≤ (169 * π / 336) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by nlinarith) (by norm_num)
  linarith

/-- `λ` bounds. `ℓ = log H`, `ℓ₂ = log log H`. -/
lemma lam_bounds (H L K cL : ℝ) (hcL : 0 ≤ cL) (hK0 : 0 < K)
    (hlogK : Real.log K = (H - Real.log L) / 3 - Real.log xstar)
    (hL1 : (2 / 3) * H + Real.log H / 3 + Real.log (Real.log H) - 1 ≤ L)
    (hL2 : L ≤ (2 / 3) * H + Real.log H / 3 + Real.log (Real.log H) + cL)
    (hH : 100 ≤ H)
    (hl1 : 3 ≤ Real.log H)
    (hl2 : 3 / 2 ≤ Real.log (Real.log H))
    (hl3 : Real.log (Real.log H) ≤ Real.log H)
    (hl4 : 9 * Real.log H ^ 2 ≤ H)
    (hl5 : Real.log (Real.log H) + cL + 1 ≤ (2 / 3) * Real.log H)
    (hl6 : 4 * Real.log H ≤ H) :
    let lam := Real.log (K / Real.log K) / (2 * L)
    lam ≤ 1 / 4 - 9 / 8 * Real.log H / H - 3 / 8 * Real.log (Real.log H) / H + 3 / H ∧
      1 / 4 - 3 * Real.log H / H ≤ lam := by
  intro lam
  set ℓ := Real.log H with hℓ
  set ℓ₂ := Real.log (Real.log H) with hℓ₂
  have hHpos : 0 < H := by linarith
  have hx := xstar_bounds
  have hxp := xstar_pos
  have hlx1 : -1 ≤ Real.log xstar := by
    have := Real.log_le_log (by norm_num) hx.1
    have h4 : Real.log 0.4 ≥ -1 := by
      have := Real.add_one_le_exp (-1 : ℝ)
      rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hlx2 : Real.log xstar ≤ 0 := Real.log_nonpos hxp.le hx.2
  have hLge : (2 / 3) * H ≤ L := by linarith
  have hLle : L ≤ H := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL1 : Real.log L ≤ ℓ := Real.log_le_log hLpos hLle
  have hlogL2 : ℓ - Real.log (3 / 2) ≤ Real.log L := by
    have := Real.log_le_log (by positivity) hLge
    rw [Real.log_mul (by norm_num) hHpos.ne', show Real.log (2 / 3) = -Real.log (3 / 2) by
      rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]] at this
    linarith
  have hl32 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num); linarith
  have hl4' : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  -- `log K`
  have hK1 : H / 4 ≤ Real.log K := by rw [hlogK]; nlinarith
  have hK2 : Real.log K ≤ H / 3 - ℓ / 3 + 1 / 6 + 1 := by rw [hlogK]; linarith
  have hK3 : (H - ℓ) / 3 ≤ Real.log K := by rw [hlogK]; linarith
  have hKpos : 0 < Real.log K := by linarith
  have hloglogK1 : ℓ - Real.log 4 ≤ Real.log (Real.log K) := by
    have := Real.log_le_log (by positivity) hK1
    rw [Real.log_div hHpos.ne' (by norm_num)] at this; linarith
  have hloglogK2 : Real.log (Real.log K) ≤ ℓ := by
    apply Real.log_le_log hKpos; linarith
  have hlam_eq : lam = (Real.log K - Real.log (Real.log K)) / (2 * L) := by
    show Real.log (K / Real.log K) / (2 * L) = _
    rw [Real.log_div hK0.ne' hKpos.ne']
  constructor
  · -- upper bound
    rw [hlam_eq]
    set Nl := Real.log K - Real.log (Real.log K)
    have hN : Nl ≤ H / 3 - 4 / 3 * ℓ + 3.1 := by
      have : Real.log K ≤ H / 3 - ℓ / 3 + 1 / 6 + 1 := hK2
      linarith
    have hN0 : 0 ≤ Nl := by linarith
    have hLlo : 0 < (2 / 3) * H + ℓ / 3 + ℓ₂ - 1 := by linarith
    set Llo := (2 / 3) * H + ℓ / 3 + ℓ₂ - 1
    have step1 : Nl / (2 * L) ≤ Nl / (2 * Llo) := by
      apply div_le_div_of_nonneg_left hN0 (by positivity) (by linarith)
    have target : Nl ≤ (1 / 4 - 9 / 8 * ℓ / H - 3 / 8 * ℓ₂ / H + 3 / H) * (2 * Llo) := by
      have e : (1 / 4 - 9 / 8 * ℓ / H - 3 / 8 * ℓ₂ / H + 3 / H) * (2 * Llo) =
          H / 3 - 4 / 3 * ℓ - 1 / 2 + 4 + (- 9 / 8 * ℓ - 3 / 8 * ℓ₂ + 3) * (2 / 3 * ℓ + 2 * ℓ₂ - 2) / H := by
        simp only [Llo]; field_simp; ring
      rw [e]
      have hcross : -(1 / 2 : ℝ) ≤ (- 9 / 8 * ℓ - 3 / 8 * ℓ₂ + 3) * (2 / 3 * ℓ + 2 * ℓ₂ - 2) / H := by
        rw [le_div_iff₀ hHpos]
        have ha : -(3 / 2) * ℓ ≤ - 9 / 8 * ℓ - 3 / 8 * ℓ₂ + 3 := by linarith
        have hb0 : 0 ≤ 2 / 3 * ℓ + 2 * ℓ₂ - 2 := by linarith
        have hb1 : 2 / 3 * ℓ + 2 * ℓ₂ - 2 ≤ 3 * ℓ := by linarith
        have hc : 0 ≤ ℓ := by linarith
        nlinarith
      linarith
    have : Nl / (2 * Llo) ≤ 1 / 4 - 9 / 8 * ℓ / H - 3 / 8 * ℓ₂ / H + 3 / H := by
      rw [div_le_iff₀ (by positivity)]; exact target
    linarith
  · -- lower bound
    rw [hlam_eq, le_div_iff₀ (by positivity)]
    have hN : H / 3 - 4 / 3 * ℓ ≤ Real.log K - Real.log (Real.log K) := by linarith
    have h2L : 2 * L ≤ 4 / 3 * H + 3 * ℓ := by linarith
    have hpos : 0 ≤ 1 / 4 - 3 * ℓ / H := by
      have : 12 * ℓ ≤ 9 * ℓ ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_iff₀ hHpos]; linarith
    calc (1 / 4 - 3 * ℓ / H) * (2 * L) ≤ (1 / 4 - 3 * ℓ / H) * (4 / 3 * H + 3 * ℓ) :=
          mul_le_mul_of_nonneg_left h2L hpos
      _ = H / 3 + 3 / 4 * ℓ - 4 * ℓ - 9 * ℓ ^ 2 / H := by field_simp; ring
      _ ≤ H / 3 - 4 / 3 * ℓ := by
          have : 0 ≤ 9 * ℓ ^ 2 / H := by positivity
          linarith
      _ ≤ _ := hN

end PrimesX6Aux
end X
end SpherePack
