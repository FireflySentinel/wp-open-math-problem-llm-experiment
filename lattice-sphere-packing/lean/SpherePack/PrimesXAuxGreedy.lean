import Mathlib

/-!
# The greedy decomposition of the proof of Lemma 8.2: `d = ∑_{b=1}^n R_b C_b + R₀ U + R₋₁`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

/-- remainders of the greedy division by `C_n, C_{n-1}, …` -/
def grem (C : ℕ → ℕ) (d n : ℕ) : ℕ → ℕ
  | 0 => d
  | t + 1 => grem C d n t % C (n - t)

/-- the greedy quotients `R_b` -/
def gR (C : ℕ → ℕ) (d n b : ℕ) : ℕ := grem C d n (n - b) / C b

theorem greedy_sum (C : ℕ → ℕ) (d n : ℕ) : ∀ t, t ≤ n →
    d = (∑ b ∈ Ico (n - t + 1) (n + 1), gR C d n b * C b) + grem C d n t := by
  intro t
  induction t with
  | zero => intro _; simp [grem]
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    have hb1 : n - (t + 1) + 1 = n - t := by omega
    rw [hb1, sum_eq_sum_Ico_succ_bot (show n - t < n + 1 by omega)]
    have hgR : gR C d n (n - t) = grem C d n t / C (n - t) := by
      unfold gR; rw [show n - (n - t) = t by omega]
    have hq := Nat.div_add_mod' (grem C d n t) (C (n - t))
    have hgr : grem C d n (t + 1) = grem C d n t % C (n - t) := rfl
    rw [hgR, hgr]
    omega

theorem greedy_total (C : ℕ → ℕ) (U d n : ℕ) :
    d = (∑ b ∈ Icc 1 n, gR C d n b * C b) + (grem C d n n / U) * U + grem C d n n % U := by
  have h := greedy_sum C d n n le_rfl
  rw [show n - n + 1 = 1 by omega] at h
  have hI : Icc 1 n = Ico 1 (n + 1) := by ext b; simp only [mem_Icc, mem_Ico]; omega
  have hq := Nat.div_add_mod' (grem C d n n) U
  rw [hI]
  omega

lemma gR_top (C : ℕ → ℕ) (d n : ℕ) : gR C d n n = d / C n := by
  unfold gR; rw [Nat.sub_self]; rfl

lemma gR_mul_lt (C : ℕ → ℕ) (d n b : ℕ) (hbn : b < n) (hC : 0 < C (b + 1)) :
    gR C d n b * C b < C (b + 1) := by
  have h1 : gR C d n b * C b ≤ grem C d n (n - b) := Nat.div_mul_le_self _ _
  have h2 : grem C d n (n - b) = grem C d n (n - (b + 1)) % C (b + 1) := by
    rw [show n - b = (n - (b + 1)) + 1 by omega]
    show grem C d n (n - (b + 1)) % C (n - (n - (b + 1))) = _
    rw [show n - (n - (b + 1)) = b + 1 by omega]
  have h3 : grem C d n (n - b) < C (b + 1) := by rw [h2]; exact Nat.mod_lt _ hC
  omega

lemma R0_mul_lt (C : ℕ → ℕ) (U d n : ℕ) (hn : 1 ≤ n) (hC : 0 < C 1) :
    grem C d n n / U * U < C 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : grem C d (m + 1) (m + 1) / U * U ≤ grem C d (m + 1) (m + 1) := Nat.div_mul_le_self _ _
  have h2 : grem C d (m + 1) (m + 1) = grem C d (m + 1) m % C 1 := by
    show grem C d (m + 1) m % C (m + 1 - m) = _
    rw [show m + 1 - m = 1 by omega]
  have h3 : grem C d (m + 1) (m + 1) < C 1 := by rw [h2]; exact Nat.mod_lt _ hC
  omega

/-- the size of the remaining parts of the greedy decomposition -/
theorem greedy_rest_le (C : ℕ → ℕ) (U d n : ℕ) (ρ ρ' : ℝ) (hn : 1 ≤ n) (hU : 0 < U)
    (hpos : ∀ b, 1 ≤ b → b ≤ n → 0 < C b)
    (hρ : ∀ b, 1 ≤ b → b < n → (C (b + 1) : ℝ) ≤ ρ * C b) (hρ' : (C 1 : ℝ) ≤ ρ' * U) :
    (((∑ b ∈ Ico 1 n, gR C d n b : ℕ) : ℝ) + ((grem C d n n / U : ℕ) : ℝ) +
      ((grem C d n n % U : ℕ) : ℝ)) ≤ ρ * (n - 1) + ρ' + U := by
  have h1 : ∀ b ∈ Ico 1 n, (gR C d n b : ℝ) ≤ ρ := by
    intro b hb
    rw [mem_Ico] at hb
    have hlt := gR_mul_lt C d n b hb.2 (hpos (b + 1) (by omega) (by omega))
    have hCb : (0 : ℝ) < C b := by exact_mod_cast hpos b hb.1 (by omega)
    have hlt' : (gR C d n b : ℝ) * C b < C (b + 1) := by exact_mod_cast hlt
    have := hρ b hb.1 hb.2
    by_contra hcon
    push Not at hcon
    have : ρ * C b < gR C d n b * C b := mul_lt_mul_of_pos_right hcon hCb
    linarith
  have h2 : (grem C d n n / U : ℕ) ≤ ρ' := by
    have hlt := R0_mul_lt C U d n hn (hpos 1 le_rfl hn)
    have hlt' : ((grem C d n n / U : ℕ) : ℝ) * U < C 1 := by exact_mod_cast hlt
    have hU' : (0 : ℝ) < U := by exact_mod_cast hU
    by_contra hcon
    push Not at hcon
    have : ρ' * U < ((grem C d n n / U : ℕ) : ℝ) * U := mul_lt_mul_of_pos_right hcon hU'
    linarith
  have h3 : ((grem C d n n % U : ℕ) : ℝ) ≤ U := by
    exact_mod_cast (Nat.mod_lt _ hU).le
  have hsum : (∑ b ∈ Ico 1 n, (gR C d n b : ℝ)) ≤ ∑ _b ∈ Ico 1 n, ρ := sum_le_sum h1
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at hsum
  rw [Nat.cast_sum]
  linarith [hsum, h2, h3]

end PrimesXAux
end X
end SpherePack
