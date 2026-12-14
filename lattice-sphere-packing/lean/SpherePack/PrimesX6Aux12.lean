import SpherePack.PrimesX6Aux11

/-!
# The parameter facts for `Good` parameters with `H` large
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}


lemma n_upper_aux (T D E H n q : ℝ) (hH : 1 ≤ H) (hD : 0 < D) (hE0 : 0 ≤ E) (hEH : E * H ≤ D)
    (hn : n * (D - E / 2) ≤ T - 10 * D) (hTD : T / D = q) (hq : 0 ≤ q) :
    n ≤ q * (1 + 1 / H) := by
  have hHpos : 0 < H := by linarith
  set y := E / (2 * D) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : 2 * y ≤ 1 / H := by
    rw [hy, show 2 * (E / (2 * D)) = E / D by field_simp, div_le_div_iff₀ hD hHpos]; linarith
  have hy2 : y ≤ 1 / 2 := by
    have : 1 / H ≤ 1 := by rw [div_le_one hHpos]; exact hH
    linarith
  have hDy : D - E / 2 = D * (1 - y) := by rw [hy]; field_simp
  have h1y : 0 < 1 - y := by linarith
  have hT : T = q * D := by rw [← hTD]; field_simp
  have hn' : n * (1 - y) ≤ q := by
    have : n * (D * (1 - y)) ≤ q * D := by rw [← hDy, ← hT]; linarith
    have : (n * (1 - y)) * D ≤ q * D := by linarith
    exact le_of_mul_le_mul_right this hD
  have hn'' : n ≤ q / (1 - y) := by rw [le_div_iff₀ h1y]; exact hn'
  have h2 : q / (1 - y) ≤ q * (1 + 2 * y) := by
    rw [div_le_iff₀ h1y]
    have : 0 ≤ q * (y - 2 * y ^ 2) := mul_nonneg hq (by nlinarith)
    nlinarith
  have h3 : q * (1 + 2 * y) ≤ q * (1 + 1 / H) := by gcongr
  linarith

/-- the parameter facts -/
structure PFacts (Pm : PX) (eps₀ CXmax : ℝ) : Prop where
  hT0 : 0 < Pm.T
  hTH : Pm.T = Real.exp Pm.H
  hH : 2 * 10 ^ 10 ≤ Pm.H
  hw0 : 0 < Pm.w
  hw1 : Pm.w ≤ 1
  hwl : Pm.w * Real.log Pm.H = 1
  hL1 : (2 / 3) * Pm.H + Real.log Pm.H / 3 + Real.log (Real.log Pm.H) - 1 ≤ Pm.L
  hL2 : Pm.L ≤ (2 / 3) * Pm.H + Real.log Pm.H / 3 + Real.log (Real.log Pm.H) + cLc CXmax
  hLge : (2 / 3) * Pm.H ≤ Pm.L
  hLle : Pm.L ≤ Pm.H
  hK1 : Real.exp (Pm.H / 3) / Pm.H ≤ Pm.K
  hK2 : Pm.K ≤ 2.5 * Real.exp (Pm.H / 3)
  hE0 : 0 ≤ Pm.E
  hE1 : Pm.E ≤ 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1)
  hTD : Pm.T / Pm.D = xstar ^ 3 * Pm.K ^ 2
  hn1 : xstar ^ 3 * Pm.K ^ 2 - 11 ≤ Pm.c.n
  hn2 : (Pm.c.n : ℝ) ≤ xstar ^ 3 * Pm.K ^ 2 * (1 + 1 / Pm.H)
  hlam1 : Pm.lam ≤ 1 / 4 - 9 / 8 * Real.log Pm.H / Pm.H - 3 / 8 * Real.log (Real.log Pm.H) / Pm.H +
    3 / Pm.H
  hlam2 : 1 / 4 - 3 * Real.log Pm.H / Pm.H ≤ Pm.lam
  hB : Pm.K * xstar = (Pm.T / Pm.L) ^ ((1 : ℝ) / 3)

theorem pfacts {d : ℕ} (hg : GoodFacts Pm d) (eps₀ CXmax : ℝ) (hCX : Pm.CX ≤ CXmax)
    (hHB : HBig Pm.H eps₀ CXmax) : PFacts Pm eps₀ CXmax := by
  obtain ⟨hF, hH1, hQ4, hQ5, hQ6, hQ7, hQ8, hQ9⟩ := hHB
  have hF' := hF
  obtain ⟨hcL, hH, hl1, hl2, hl3, hl4, hl5, hl6⟩ := hF'
  -- `T`
  have hTnn : 0 ≤ Pm.T := by rw [hg.hT]; exact Real.log_natCast_nonneg d
  have hT0 : 0 < Pm.T := by
    rcases eq_or_lt_of_le hTnn with h | h
    · exfalso; unfold PX.H at hH1; rw [← h, Real.log_zero] at hH1; norm_num at hH1
    · exact h
  have hTH : Pm.T = Real.exp Pm.H := by unfold PX.H; rw [Real.exp_log hT0]
  have hHpos : 0 < Pm.H := by linarith
  have hT1 : 1 < Pm.T := by rw [hTH]; exact Real.one_lt_exp_iff.2 hHpos
  -- `w`
  have hlHpos : 0 < Real.log Pm.H := by linarith
  have hw : Pm.w = 1 / Real.log Pm.H := rfl
  have hw0 : 0 < Pm.w := by rw [hw]; positivity
  have hw1 : Pm.w ≤ 1 := by rw [hw, div_le_one hlHpos]; linarith
  have hwl : Pm.w * Real.log Pm.H = 1 := by rw [hw]; field_simp
  -- `L`
  obtain ⟨hL1, hL2⟩ := L_window hg CXmax hCX hT1 (by linarith) hw1 hw0
  have hL2' : Pm.L ≤ (2 / 3) * Pm.H + Real.log Pm.H / 3 + Real.log (Real.log Pm.H) + cLc CXmax := hL2
  clear hL2
  have hL2 := hL2'
  have hLge : (2 / 3) * Pm.H ≤ Pm.L := by linarith
  have hLle : Pm.L ≤ Pm.H := by
    have : Real.log Pm.H / 3 + Real.log (Real.log Pm.H) + cLc CXmax ≤ Pm.H / 3 := by linarith
    linarith
  have hLpos : 0 < Pm.L := by linarith
  have hL1' : 1 ≤ Pm.L := by linarith
  -- `K`
  obtain ⟨hK1, hK2⟩ := K_bounds hT1 hTH hL1' hLle
  have hKpos : 0 < Pm.K := lt_of_lt_of_le (by positivity) hK1
  -- `E`
  obtain ⟨hE0, hE1⟩ := E_bounds hLpos.le hw1 hw0.le
  have hE1' : Pm.E ≤ 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) := by
    calc Pm.E ≤ 2 * Real.exp (0.06 * Pm.L) * (Pm.L + 1) := hE1
      _ ≤ 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) := by gcongr
  -- `D`
  have hD : Pm.D = Pm.K * Pm.L := rfl
  have hDpos : 0 < Pm.D := by rw [hD]; positivity
  have hEH : Pm.E * Pm.H ≤ Pm.D := by
    have h1 : Pm.E * Pm.H ≤ 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) * Pm.H := by gcongr
    have h2 : 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) * Pm.H ≤ Real.exp (Pm.H / 3) / Pm.H := by
      rw [le_div_iff₀ hHpos]
      have h0 : 0 ≤ (Pm.H + 10) * Pm.H := by positivity
      have e : (2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) * Pm.H + Pm.H + 10) * Pm.H =
          2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) * Pm.H * Pm.H + (Pm.H + 10) * Pm.H := by ring
      linarith
    have h3 : Pm.K ≤ Pm.D := by
      rw [hD]
      have := mul_le_mul_of_nonneg_left hL1' hKpos.le
      linarith
    linarith
  -- `n`
  have hTD := T_div (Pm := Pm) hT0 hLpos
  have hEleD : Pm.E ≤ Pm.D := by
    have : Pm.E ≤ Pm.E * Pm.H := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Pm.H by linarith) hE0
      linarith
    linarith
  obtain ⟨hn1, hn2⟩ := n_bounds hg hDpos hLpos hEleD hw1 hw0
  rw [hTD] at hn1
  have hn2' : (Pm.c.n : ℝ) ≤ xstar ^ 3 * Pm.K ^ 2 * (1 + 1 / Pm.H) :=
    n_upper_aux Pm.T Pm.D Pm.E Pm.H Pm.c.n (xstar ^ 3 * Pm.K ^ 2) (by linarith) hDpos hE0 hEH hn2 hTD
      (by have := xstar_pos; positivity)
  -- `λ`
  have hB : Pm.K * xstar = (Pm.T / Pm.L) ^ ((1 : ℝ) / 3) := by
    unfold PX.K PX.B0; field_simp [xstar_pos.ne']
  have hlogK : Real.log Pm.K = (Pm.H - Real.log Pm.L) / 3 - Real.log xstar := by
    have : Pm.K = (Pm.T / Pm.L) ^ ((1 : ℝ) / 3) / xstar := by rw [← hB]; field_simp [xstar_pos.ne']
    rw [this, Real.log_div (by positivity) xstar_pos.ne', Real.log_rpow (by positivity),
      Real.log_div hT0.ne' hLpos.ne']
    unfold PX.H; ring
  obtain ⟨hlam1, hlam2⟩ := lam_bounds Pm.H Pm.L Pm.K (cLc CXmax) hcL hKpos hlogK hL1 hL2 hH hl1 hl2
    hl3 hl4 hl5 (by linarith)
  exact ⟨hT0, hTH, hH1, hw0, hw1, hwl, hL1, hL2, hLge, hLle, hK1, hK2, hE0, hE1', hTD, hn1, hn2', hlam1,
    hlam2, hB⟩

end PXc
end PrimesX6Aux
end X
end SpherePack
