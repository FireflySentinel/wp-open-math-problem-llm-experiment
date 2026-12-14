import SpherePack.Defs

/-!
# Stirling-type bounds for `vball` (used in `Asy.lean`)
-/

open Real

noncomputable section
namespace SpherePack
namespace AsyAux

lemma half_floor_bounds (j : ℕ) :
    ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) / 2 ∧ (j : ℝ) / 2 ≤ ((j / 2 : ℕ) : ℝ) + 1 / 2 := by
  have h := Nat.div_add_mod j 2
  have hm : j % 2 ≤ 1 := by omega
  have hr : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) + ((j % 2 : ℕ) : ℝ) := by exact_mod_cast h.symm
  have hm' : ((j % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ ((j % 2 : ℕ) : ℝ) := by positivity
  constructor <;> linarith

/-- `log Γ(x+1) ≥ x log x - x - (1/2) log x` at `x = j/2`, `j ≥ 2`. -/
lemma log_Gamma_half_ge (j : ℕ) (hj : 2 ≤ j) :
    (j / 2 : ℝ) * log (j / 2) - j / 2 - 1 / 2 * log (j / 2) ≤ log (Real.Gamma (j / 2 + 1)) := by
  obtain ⟨hk1, hk2⟩ := half_floor_bounds j
  set k : ℕ := j / 2 with hk
  have hk1' : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1'
  set x : ℝ := (j : ℝ) / 2 with hx
  have hx1 : 1 ≤ x := le_trans hkR hk1
  have hmono : Real.Gamma ((k : ℝ) + 1) ≤ Real.Gamma (x + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at hmono
  have hfac : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ exp k := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have hfpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (k : ℝ) ^ k ≤ exp k * (Nat.factorial k : ℝ) := by
    rw [div_le_iff₀ hfpos] at hfac; linarith
  have hlogfac : (k : ℝ) * log k - k ≤ log (Nat.factorial k : ℝ) := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    linarith
  have hlogG : log (Nat.factorial k : ℝ) ≤ log (Real.Gamma (x + 1)) := Real.log_le_log hfpos hmono
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogx : 0 ≤ log x := Real.log_nonneg hx1
  have hl : log (x / k) ≤ x / k - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hl
  have hl2 : (k : ℝ) * (log x - log k) ≤ x - k := by
    have := mul_le_mul_of_nonneg_left hl hkpos.le
    have e : (k : ℝ) * (x / k - 1) = x - k := by field_simp
    linarith
  have h3 : (x - k) * log x ≤ 1 / 2 * log x := mul_le_mul_of_nonneg_right (by linarith) hlogx
  nlinarith

/-- `log Γ(x+1) ≤ x log x - x + 2 log (x+1) + 2` at `x = j/2`, `j ≥ 2`. -/
lemma log_Gamma_half_le (j : ℕ) (hj : 2 ≤ j) :
    log (Real.Gamma (j / 2 + 1)) ≤ (j / 2 : ℝ) * log (j / 2) - j / 2 + 2 * log (j / 2 + 1) + 2 := by
  obtain ⟨hk1, hk2⟩ := half_floor_bounds j
  set k : ℕ := j / 2 with hk
  have hk1' : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1'
  set x : ℝ := (j : ℝ) / 2 with hx
  have hx1 : 1 ≤ x := le_trans hkR hk1
  have hmono : Real.Gamma (x + 1) ≤ Real.Gamma ((k : ℝ) + 2) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hG : Real.Gamma ((k : ℝ) + 2) = (Nat.factorial (k + 1) : ℝ) := by
    rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact Real.Gamma_nat_eq_factorial (k + 1)
  rw [hG] at hmono
  have hGpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hlogG : log (Real.Gamma (x + 1)) ≤ log (Nat.factorial (k + 1) : ℝ) := Real.log_le_log hGpos hmono
  -- Stirling upper bound for (k+1)!
  have hS : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have hL := Real.log_le_log (Stirling.stirlingSeq'_pos k) hS
  have hS1 : log (Stirling.stirlingSeq 1) ≤ 1 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (by positivity) (by positivity), Real.log_exp]
    have : 0 ≤ log (√2) := Real.log_nonneg (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    linarith
  rw [Stirling.log_stirlingSeq_formula] at hL
  set m : ℝ := ((k + 1 : ℕ) : ℝ) with hm
  have hm1 : m = (k : ℝ) + 1 := by rw [hm]; push_cast; ring
  have hmpos : 0 < m := by linarith
  have hlog2 : log (2 * m) = log 2 + log m := Real.log_mul (by norm_num) hmpos.ne'
  have hlogme : log (m / exp 1) = log m - 1 := by
    rw [Real.log_div hmpos.ne' (by positivity), Real.log_exp]
  rw [hlog2, hlogme] at hL
  have hl2lt : log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hfacb : log (Nat.factorial (k + 1) : ℝ) ≤ m * log m - m + 1 / 2 * log m + 3 / 2 := by
    nlinarith
  -- compare m log m - m with x log x - x
  have hxpos : 0 < x := by linarith
  have hl : log (m / x) ≤ m / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hmpos.ne' hxpos.ne'] at hl
  have hl2 : x * (log m - log x) ≤ m - x := by
    have := mul_le_mul_of_nonneg_left hl hxpos.le
    have e : x * (m / x - 1) = m - x := by field_simp
    linarith
  have hlogm : 0 ≤ log m := Real.log_nonneg (by linarith)
  have hmx : m ≤ x + 1 := by linarith
  have hlogm2 : log m ≤ log (x + 1) := Real.log_le_log hmpos hmx
  have h3 : (m - x) * log m ≤ 1 * log m := mul_le_mul_of_nonneg_right (by linarith) hlogm
  nlinarith

lemma vball_pos (j : ℕ) : 0 < vball j := by
  unfold vball
  have : 0 < Real.Gamma ((j : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

lemma log_vball (j : ℕ) : log (vball j) = (j / 2 : ℝ) * log π - log (Real.Gamma (j / 2 + 1)) := by
  unfold vball
  have hG : 0 < Real.Gamma ((j : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.log_div (by positivity) hG.ne', Real.log_pow, Real.log_sqrt Real.pi_pos.le]
  ring

lemma log_vball_le (j : ℕ) (hj : 2 ≤ j) :
    log (vball j) ≤ (j / 2 : ℝ) * log π - (j / 2 : ℝ) * log (j / 2) + j / 2 + 1 / 2 * log (j / 2) := by
  rw [log_vball]; have := log_Gamma_half_ge j hj; linarith

lemma log_vball_ge (j : ℕ) (hj : 2 ≤ j) :
    (j / 2 : ℝ) * log π - (j / 2 : ℝ) * log (j / 2) + j / 2 - 2 * log (j / 2 + 1) - 2 ≤ log (vball j) := by
  rw [log_vball]; have := log_Gamma_half_le j hj; linarith

end AsyAux
end SpherePack
