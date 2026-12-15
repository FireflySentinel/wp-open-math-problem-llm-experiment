import SpherePack.ParamsX
import SpherePack.PrimesX6Aux14
import SpherePack.RecXHyp

/-!
# §8 of the paper: the layer sum and the final count

Proposition 8.1 `F_n ≤ (3+λ) n + π K²/(16(2-λ)) + O(n/L)` (the piecewise linear `Ψ`, Lemma 7.3 from `RecX`),
`log(C/u_{[n]}) = F_n L + o(1)`,
`r₀ ≥ R_n u_{[n]}`, and with `L = (2H + log H)/3 + log log H + O(1)`, `λ = 1/4 - (9/8) log H/H - (3/8) log log H/H + O(1/H)`:
`r₀² M ≥ d³ exp(-C_* T^{2/3} H^{1/3} (1 - (76/273) log H/H + (32/91) log log H/H + C₂/H))`.

The constant `C_X` of §7 (before Lemma 7.1) is an absolute constant; the window `L = (2H + log H)/3 + log log H + O(1)` needs
`C_X ≤ C_X^{max}`, which is part of the hypotheses (the constant `C₂` depends on `ε₀` and `C_X^{max}`).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace PX

open PrimesX6Aux PrimesX6Aux.PXc in
theorem final_count' : ∀ eps₀ : ℝ, 0 < eps₀ → ∀ CXmax : ℝ, 1 ≤ CXmax → ∃ C₂ : ℝ, ∃ d₀ : ℕ,
    ∀ d : ℕ, d₀ ≤ d → ∀ Pm : PX,
    Pm.Good d → eps₀ ≤ Pm.eps → Pm.CX ≤ CXmax →
    (d : ℝ) ^ 3 * Real.exp (-Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log Pm.H / Pm.H + 32 / 91 * Real.log (Real.log Pm.H) / Pm.H + C₂ / Pm.H)) ≤
      (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
  intro eps₀ heps₀ CXmax hCX
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.1 (ev_HBig eps₀ CXmax hCX)
  obtain ⟨d₁, hd₁⟩ := rechyp_eventually eps₀ CXmax heps₀
  set H₁ := max H₀ 1 with hH₁
  refine ⟨cLc CXmax / 2 + 7 + 2 * CF eps₀, max (⌈Real.exp (Real.exp H₁)⌉₊ + 1) d₁, ?_⟩
  intro d hd' Pm hGood heps hCXle
  have hd : ⌈Real.exp (Real.exp H₁)⌉₊ + 1 ≤ d := le_trans (le_max_left _ _) hd'
  -- Lemma 7.3
  have hr : Pm.RecHyp := hd₁ d (le_trans (le_max_right _ _) hd') Pm hGood heps hCXle
  have hg := goodFacts hGood
  -- `H ≥ H₀`
  have hHge : H₀ ≤ Pm.H := by
    have hd' : Real.exp (Real.exp H₁) < d := by
      exact Nat.lt_of_ceil_lt (show ⌈Real.exp (Real.exp H₁)⌉₊ < d by omega)
    have h1 : Real.exp H₁ < Real.log d := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (Real.exp H₁)])]; exact hd'
    have h2 : H₁ < Real.log (Real.log d) := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos H₁])]; exact h1
    unfold PX.H; rw [hg.hT]
    have : H₀ ≤ H₁ := le_max_left _ _
    linarith
  have hHB : HBig Pm.H eps₀ CXmax := hH₀ _ hHge
  have hp := pfacts hg eps₀ CXmax hCXle hHB
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hN := hp.numHyp hg hHB hr heps₀ heps
  have hFn := hN.F_n_final
  obtain ⟨hCpos, h2C, hCn⟩ := hp.Cn_le hg hHB hr heps₀ heps
  have hfl := hp.floor_arg hg hHB hr heps₀ heps
  have hsm := hp.small hHB
  have hn2 : 2 ≤ Pm.c.n := by have := hp.bstar_range hHB; omega
  have hn0 : (0 : ℝ) ≤ Pm.c.n := Nat.cast_nonneg _
  have hCF0 : 0 ≤ CF eps₀ := by
    unfold CF
    have : 0 ≤ Real.log (4 / eps₀) := by
      apply Real.log_nonneg; rw [le_div_iff₀ heps₀]; have := hg.heps1; linarith
    linarith
  -- the final real inequality
  have hfr := final_real Pm.H Pm.T Pm.L Pm.lam Pm.K Pm.c.n Pm.D (CF eps₀) (cLc CXmax) hHB.hF hp.hT0
    hLpos hKpos hp.hL1 hp.hL2 hp.hlam1 hp.hlam2 hp.hB hp.hn2 hn0 hCF0 hsm
  have hCnat : 0 < Pm.Cb Pm.c.n le_rfl := by exact_mod_cast hCpos
  have hX0 : 0 ≤ Real.exp (-Pm.F Pm.c.n * Pm.L) * ∏ j, Pm.Aj j := by linarith
  -- notation
  set X := Real.exp (-Pm.F Pm.c.n * Pm.L) * ∏ j, Pm.Aj j with hX
  set C := (Pm.Cb Pm.c.n le_rfl : ℝ) with hC
  have hApos : 0 < ∏ j, Pm.Aj j :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le zero_lt_one (Aj_ge_one Pm j)
  have hUpos : (0 : ℝ) < Pm.U := by
    have : 0 < Pm.U := by
      unfold PX.U
      exact Nat.mul_pos (Nat.ceil_pos.2 (by have := hp.hT0; positivity)) (lcmUpTo_pos _)
    exact_mod_cast this
  have hdpos : (0 : ℝ) < d := by linarith
  have hd : (d : ℝ) = Real.exp Pm.T := by rw [hg.hT, Real.exp_log hdpos]
  -- `R_n ≥ d/(2 C)`
  have hR : (d : ℝ) / (2 * C) ≤ Pm.R Pm.c.n := by
    rw [hg.hR]
    have h1 := Nat.div_add_mod d (Pm.Cb Pm.c.n le_rfl)
    have h2 := Nat.mod_lt d hCnat
    have h1' : C * ((d / Pm.Cb Pm.c.n le_rfl : ℕ) : ℝ) + ((d % Pm.Cb Pm.c.n le_rfl : ℕ) : ℝ) = d := by
      rw [hC]; exact_mod_cast h1
    have h2' : ((d % Pm.Cb Pm.c.n le_rfl : ℕ) : ℝ) < C := by rw [hC]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (d : ℝ) - C ≤ C * ((d / Pm.Cb Pm.c.n le_rfl : ℕ) : ℝ) := by linarith
    nlinarith
  -- `u_{[n]} ≥ U X/2`
  have hu : (Pm.U : ℝ) * X / 2 ≤ Pm.u Finset.univ := by
    rw [u_univ Pm hn2]
    push_cast
    have := Nat.sub_one_lt_floor X
    have : X / 2 ≤ (⌊X⌋₊ : ℝ) := by linarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this hUpos.le
  -- `r₀ ≥ d e^{-F_n L}/(4(2n+4))`
  have hr : (d : ℝ) * Real.exp (-Pm.F Pm.c.n * Pm.L) / (4 * (2 * Pm.c.n + 4)) ≤ Pm.mult Pm.c.allTriv := by
    have hm := mult_allTriv_ge Pm hg.hn
    have hR0 : (0 : ℝ) ≤ d / (2 * C) := by positivity
    calc (d : ℝ) * Real.exp (-Pm.F Pm.c.n * Pm.L) / (4 * (2 * Pm.c.n + 4))
        = (d / (2 * (Pm.U * (∏ j, Pm.Aj j) * (2 * Pm.c.n + 4)))) * (Pm.U * X / 2) := by
          rw [hX]; field_simp; ring
      _ ≤ (d / (2 * C)) * (Pm.U * X / 2) := by
          gcongr
      _ ≤ (Pm.R Pm.c.n : ℝ) * Pm.u Finset.univ := by
          apply mul_le_mul hR hu (by positivity) (Nat.cast_nonneg _)
      _ ≤ Pm.mult Pm.c.allTriv := hm
  -- `M ≥ e^{T - 11 D}`
  have hM : Real.exp (Pm.T - 11 * Pm.D) ≤ Pm.c.M := by
    have hMpos : (0 : ℝ) < Pm.c.M := by
      unfold Config.M; push_cast
      apply Finset.prod_pos; intro j _; have := (Pm.c.prime j).pos; positivity
    rw [← Real.exp_log hMpos, log_M]
    exact Real.exp_le_exp.2 hg.hsum1
  -- `log (16 (2n+4)²) ≤ 4 H`
  have hlog : Real.log (16 * (2 * Pm.c.n + 4) ^ 2) ≤ 4 * Pm.H := by
    have h1 : 2 * (Pm.c.n : ℝ) + 4 ≤ 6 * Real.exp Pm.H := by
      have : Real.exp (2 * Pm.H / 3) ≤ Real.exp Pm.H := Real.exp_le_exp.2 (by linarith)
      have : 1 ≤ Real.exp Pm.H := Real.one_le_exp (by linarith)
      linarith
    have h2 : 16 * (2 * (Pm.c.n : ℝ) + 4) ^ 2 ≤ 576 * Real.exp (2 * Pm.H) := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      have e : (6 * Real.exp Pm.H) ^ 2 = 36 * Real.exp (2 * Pm.H) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      linarith
    have h3 : Real.log (576 * Real.exp (2 * Pm.H)) = Real.log 576 + 2 * Pm.H := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h4 : Real.log 576 ≤ 2 * Pm.H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 576 by norm_num)
      linarith [hp.hH]
    calc Real.log (16 * (2 * Pm.c.n + 4) ^ 2) ≤ Real.log (576 * Real.exp (2 * Pm.H)) :=
          Real.log_le_log (by positivity) h2
      _ ≤ 4 * Pm.H := by rw [h3]; linarith
  -- assemble
  have hr0 : 0 ≤ (d : ℝ) * Real.exp (-Pm.F Pm.c.n * Pm.L) / (4 * (2 * Pm.c.n + 4)) := by positivity
  have hsq : ((d : ℝ) * Real.exp (-Pm.F Pm.c.n * Pm.L) / (4 * (2 * Pm.c.n + 4))) ^ 2 ≤
      (Pm.mult Pm.c.allTriv : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hexpo : -(Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
      (1 - 76 / 273 * Real.log Pm.H / Pm.H + 32 / 91 * Real.log (Real.log Pm.H) / Pm.H +
        (cLc CXmax / 2 + 7 + 2 * CF eps₀) / Pm.H)) ≤
      -(2 * Pm.F Pm.c.n * Pm.L + 11 * Pm.D + Real.log (16 * (2 * Pm.c.n + 4) ^ 2)) := by
    have h2F : 2 * Pm.F Pm.c.n * Pm.L ≤ 2 * Pm.L * ((3 + Pm.lam) * Pm.c.n +
        π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) + CF eps₀ * Pm.c.n / Pm.L) := by
      have hF' : Pm.F Pm.c.n ≤ (3 + Pm.lam) * Pm.c.n + π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) +
          CF eps₀ * Pm.c.n / Pm.L := by
        unfold CF; exact hFn
      calc 2 * Pm.F Pm.c.n * Pm.L = 2 * Pm.L * Pm.F Pm.c.n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hF' (by positivity)
    linarith only [h2F, hfr, hlog]
  calc (d : ℝ) ^ 3 * Real.exp (-Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log Pm.H / Pm.H + 32 / 91 * Real.log (Real.log Pm.H) / Pm.H +
          (cLc CXmax / 2 + 7 + 2 * CF eps₀) / Pm.H))
      ≤ (d : ℝ) ^ 3 * Real.exp (-(2 * Pm.F Pm.c.n * Pm.L + 11 * Pm.D +
          Real.log (16 * (2 * Pm.c.n + 4) ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        have e : -Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
            (1 - 76 / 273 * Real.log Pm.H / Pm.H + 32 / 91 * Real.log (Real.log Pm.H) / Pm.H +
              (cLc CXmax / 2 + 7 + 2 * CF eps₀) / Pm.H) =
            -(Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
            (1 - 76 / 273 * Real.log Pm.H / Pm.H + 32 / 91 * Real.log (Real.log Pm.H) / Pm.H +
              (cLc CXmax / 2 + 7 + 2 * CF eps₀) / Pm.H)) := by ring
        rw [e]; exact hexpo
    _ = ((d : ℝ) * Real.exp (-Pm.F Pm.c.n * Pm.L) / (4 * (2 * Pm.c.n + 4))) ^ 2 *
          Real.exp (Pm.T - 11 * Pm.D) := by
        rw [show -(2 * Pm.F Pm.c.n * Pm.L + 11 * Pm.D + Real.log (16 * (2 * Pm.c.n + 4) ^ 2)) =
          2 * (-Pm.F Pm.c.n * Pm.L) + (Pm.T - 11 * Pm.D) - Real.log (16 * (2 * Pm.c.n + 4) ^ 2) - Pm.T by ring]
        rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), ← hd,
          show Real.exp (2 * (-Pm.F Pm.c.n * Pm.L)) = Real.exp (-Pm.F Pm.c.n * Pm.L) ^ 2 by
            rw [← Real.exp_nat_mul]; ring_nf]
        field_simp
        ring
    _ ≤ (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
        apply mul_le_mul hsq hM (Real.exp_pos _).le (by positivity)

theorem final_count : ∀ eps₀ CXmax : ℝ, 0 < eps₀ → ∃ C₂ : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ Pm : PX, Pm.Good d → eps₀ ≤ Pm.eps → Pm.CX ≤ CXmax →
    (d : ℝ) ^ 3 * Real.exp (-Cstar * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log Pm.H / Pm.H + 32 / 91 * Real.log (Real.log Pm.H) / Pm.H + C₂ / Pm.H)) ≤
      (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
  intro eps₀ CXmax heps
  obtain ⟨C₂, d₀, h⟩ := final_count' eps₀ heps (max CXmax 1) (le_max_right _ _)
  exact ⟨C₂, d₀, fun d hd Pm hG he hC => h d hd Pm hG he (hC.trans (le_max_left _ _))⟩

end PX
end X
end SpherePack
