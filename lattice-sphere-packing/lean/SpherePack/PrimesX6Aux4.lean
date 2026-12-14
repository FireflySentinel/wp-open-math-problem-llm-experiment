import SpherePack.PrimesX6Aux3

/-!
# The front segment of the layer recursion: `F_{b_*} ≤ Qw(b_*) (K/2 + Δ)` and
`b_* Ψ(ξ_{b_*}) ≤ π K²/16 + error`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}

/-- `a_l ≤ B_l + y_l + L_+/L` on the front segment -/
lemma Hyp.aF_le (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hln : l ≤ Pm.c.n) (Fp : ℝ) (hFp : 0 ≤ Fp) :
    Pm.aF l Fp ≤ Pm.BF l + Pm.yF l Fp + Pm.Lp / Pm.L := by
  unfold PX.aF
  have hB := h.BF_nonneg l hl hln
  haveI := h.nonempty
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h2l : (0 : ℝ) < 2 * l - 1 := by linarith
  have hy0 : 0 ≤ Pm.yF l Fp := by
    unfold PX.yF; apply div_nonneg _ h2l.le; linarith
  have : (⨆ j : Fin Pm.c.n, (Pm.sF l Fp j : ℝ) * Pm.Lj j / Pm.L) ≤ Pm.yF l Fp + Pm.Lp / Pm.L := by
    apply ciSup_le
    intro j
    have hLj := h.Lj_pos j
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Pm.yF l Fp * Pm.L / Pm.Lj j by
      have := h.hLpos; positivity)
    unfold PX.sF
    have hLjle : Pm.Lj j ≤ Pm.Lp := (h.hLj j).2
    calc (⌈Pm.yF l Fp * Pm.L / Pm.Lj j⌉₊ : ℝ) * Pm.Lj j / Pm.L
        ≤ (Pm.yF l Fp * Pm.L / Pm.Lj j + 1) * Pm.Lj j / Pm.L := by
          apply div_le_div_of_nonneg_right _ h.hLpos.le
          exact mul_le_mul_of_nonneg_right hc.le hLj.le
      _ = Pm.yF l Fp + Pm.Lj j / Pm.L := by
          have := h.hLpos; field_simp
      _ ≤ Pm.yF l Fp + Pm.Lp / Pm.L := by
          linarith [div_le_div_of_nonneg_right hLjle h.hLpos.le]
  linarith

/-- the front recursion with the additive term `2 B_l + 4` -/
lemma Hyp.F_front_upper (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) (hlb : l ≤ Pm.bstar) :
    Pm.F l ≤ (2 * l / (2 * l - 1)) * Pm.F (l - 1) + (2 * Pm.BF l + 4) := by
  have hln : l ≤ Pm.c.n := hlb.trans h.hbn
  have hF := h.F_nonneg (l - 1) (by omega) (by omega)
  rw [F_succ Pm l hl, if_pos hlb]
  have ha := h.aF_le l hl hln (Pm.F (l - 1)) hF
  have hB := h.BF_nonneg l hl hln
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h2l : (0 : ℝ) < 2 * l - 1 := by linarith
  have hLp : Pm.Lp / Pm.L ≤ 2 := by
    unfold PX.Lp; rw [div_le_iff₀ h.hLpos]; linarith [h.hw1, h.hL]
  have hy : Pm.yF l (Pm.F (l - 1)) ≤ Pm.F (l - 1) / (2 * l - 1) + Pm.BF l + 2 := by
    unfold PX.yF
    rw [div_le_iff₀ h2l, add_mul, add_mul, div_mul_cancel₀ _ h2l.ne']
    nlinarith
  have e : (2 * (l : ℝ) / (2 * l - 1)) * Pm.F (l - 1) = Pm.F (l - 1) + Pm.F (l - 1) / (2 * l - 1) := by
    field_simp; ring
  linarith

/-- `B_l ≤ (log (4 K L⁴ n) + [l = 2] (log n + 2E)) / L` -/
lemma Hyp.BF_le (h : Hyp Pm) (l : ℕ) (hl : 2 ≤ l) :
    Pm.BF l ≤ (Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) +
      (if l = 2 then Real.log Pm.c.n + 2 * Pm.E else 0)) / Pm.L := by
  unfold PX.BF
  apply div_le_div_of_nonneg_right _ h.hLpos.le
  have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.hn
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hL := h.hLpos
  have hK : 0 < Pm.K := by linarith [h.hK]
  have hL4 : Pm.L ^ (-(4 : ℝ)) = (Pm.L ^ 4)⁻¹ := by
    rw [Real.rpow_neg hL.le]; norm_cast
  unfold PX.betaF
  rw [hL4]
  split_ifs with h2
  · subst h2
    have e : 4 * Pm.K / ((Pm.L ^ 4)⁻¹ * ((2 : ℕ) - 1 : ℝ) / Pm.c.n * (Real.exp (-2 * Pm.E) / Pm.c.n)) =
        (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) * (Pm.c.n * Real.exp (2 * Pm.E)) := by
      rw [show (-2 * Pm.E) = -(2 * Pm.E) by ring, Real.exp_neg]
      push_cast
      norm_num
      field_simp
    rw [e, Real.log_mul (x := 4 * Pm.K * Pm.L ^ 4 * Pm.c.n) (by positivity) (by positivity),
      Real.log_mul (x := (Pm.c.n : ℝ)) (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  · have e : 4 * Pm.K / ((Pm.L ^ 4)⁻¹ * ((l : ℝ) - 1) / Pm.c.n * 1) =
        (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) / ((l : ℝ) - 1) := by
      field_simp
    rw [e, add_zero]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 4 * Pm.K * Pm.L ^ 4 * Pm.c.n := by positivity
    nlinarith

/-- the front bound: `F_{b_*} ≤ Qw(b_*) (K/2 + c₂/Qw 2 + 24·(2√b_*)/√π)` when `B_l ≤ 10` for `l ≥ 3` -/
theorem Hyp.F_bstar_le (h : Hyp Pm) (hb1 : 1 ≤ Pm.bstar)
    (hB : ∀ l, 3 ≤ l → Pm.BF l ≤ 10) (B₂ : ℝ) (hB2 : 2 ≤ Pm.bstar → Pm.BF 2 ≤ B₂) (hB20 : 0 ≤ B₂) :
    Pm.F Pm.bstar ≤ Qw Pm.bstar * (Pm.K / 2 + (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ)) := by
  have hfu := front_upper Pm.F (fun l => 2 * Pm.BF l + 4) Pm.bstar
    (fun l h2 hN => h.F_front_upper l h2 hN) Pm.bstar hb1 le_rfl
  rw [F_one, Qw_one] at hfu
  have hQ := Qw_pos Pm.bstar
  rw [div_le_iff₀ hQ] at hfu
  -- bound the sum
  have hsum : ∑ l ∈ Icc 2 Pm.bstar, (2 * Pm.BF l + 4) / Qw l ≤ (2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ) := by
    rcases Nat.lt_or_ge Pm.bstar 2 with hb | hb
    · have : Icc 2 Pm.bstar = ∅ := by ext x; simp; omega
      rw [this, sum_empty]; positivity
    have h2 : Icc 2 Pm.bstar = insert 2 (Icc 3 Pm.bstar) := by
      ext x; simp; omega
    rw [h2, sum_insert (by simp)]
    have hQ2 : Qw 2 = 8 / 3 := by
      show Qw (1 + 1) = 8 / 3
      rw [Qw_succ 1, Qw_one]; norm_num
    have hfirst : (2 * Pm.BF 2 + 4) / Qw 2 ≤ 2 * B₂ + 4 := by
      rw [hQ2, div_le_iff₀ (by norm_num)]
      have := hB2 hb
      have := h.BF_nonneg 2 le_rfl (by have := h.hbn; omega)
      nlinarith
    have hrest : ∑ l ∈ Icc 3 Pm.bstar, (2 * Pm.BF l + 4) / Qw l ≤ 28 * √(Pm.bstar : ℝ) := by
      have hterm : ∀ l ∈ Icc 3 Pm.bstar, (2 * Pm.BF l + 4) / Qw l ≤ 24 / √π * (1 / √(l : ℝ)) := by
        intro l hl
        have hl3 : 3 ≤ l := (mem_Icc.1 hl).1
        have hQl := Qw_ge l
        have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
        have hsq : √(π * l) = √π * √(l : ℝ) := Real.sqrt_mul (by positivity) _
        have hBl := hB l hl3
        have hB0 := h.BF_nonneg l (by omega) ((mem_Icc.1 hl).2.trans h.hbn)
        have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
        have hsl : 0 < √(l : ℝ) := Real.sqrt_pos.2 hlpos
        calc (2 * Pm.BF l + 4) / Qw l ≤ 24 / Qw l := by
              apply div_le_div_of_nonneg_right _ (Qw_pos l).le; linarith
          _ ≤ 24 / √(π * l) := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hQl
          _ = 24 / √π * (1 / √(l : ℝ)) := by rw [hsq]; field_simp
      calc ∑ l ∈ Icc 3 Pm.bstar, (2 * Pm.BF l + 4) / Qw l
          ≤ ∑ l ∈ Icc 3 Pm.bstar, 24 / √π * (1 / √(l : ℝ)) := sum_le_sum hterm
        _ = 24 / √π * ∑ l ∈ Icc 3 Pm.bstar, 1 / √(l : ℝ) := by rw [mul_sum]
        _ ≤ 24 / √π * ∑ l ∈ Icc 1 Pm.bstar, 1 / √(l : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx; simp at hx ⊢; omega
            · intro i _ _; positivity
        _ ≤ 24 / √π * (2 * √(Pm.bstar : ℝ)) := by
            gcongr; exact sum_inv_sqrt_le _
        _ ≤ 28 * √(Pm.bstar : ℝ) := by
            have hpi : (1.75 : ℝ) ≤ √π := by
              rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
              have := Real.pi_gt_d2; nlinarith
            have hs := Real.sqrt_nonneg (Pm.bstar : ℝ)
            rw [show 24 / √π * (2 * √(Pm.bstar : ℝ)) = (48 / √π) * √(Pm.bstar : ℝ) by ring]
            gcongr
            rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have : Pm.F Pm.bstar ≤ (Pm.K / 2 + ((2 * B₂ + 4) + 28 * √(Pm.bstar : ℝ))) * Qw Pm.bstar := by
    calc Pm.F Pm.bstar ≤ (Pm.K / 2 + ∑ l ∈ Icc 2 Pm.bstar, (2 * Pm.BF l + 4) / Qw l) * Qw Pm.bstar :=
          hfu
      _ ≤ _ := by gcongr
  linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
