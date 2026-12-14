import SpherePack.Params
import SpherePack.EntMain
import SpherePack.EntAsym

/-!
# The section inequality (Lemmas 4, 5 of the proof, §3)

For every prefix `b` and every set `S` of its indices, the fibre sum of any section functions satisfying the
fibre bounds (9) (`SP.rhs9`) is at least `c(S) log(W/c(S)) + c₀ L P^{-k} min(c(S), W - c(S))` (13).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace Params

theorem lemma5 : ∀ Cerr : ℝ, 0 ≤ Cerr → ∃ (c₀ : ℝ) (d₀ : ℕ), 0 < c₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    ∀ Pm : Params, Pm.Good d → ∀ (b : ℕ) (hb : b ≤ Pm.c.n), 1 ≤ b →
    ∀ Hs : (j : Fin (Pm.c.pre b hb).n) → ℕ → Finset (Line ((Pm.c.pre b hb).p j) Pm.c.k) → Bool → ℝ,
    (∀ j l 𝓛 e, 1 ≤ l → l ≤ b →
      SP.rhs9 ((Pm.c.pre b hb).p j) Pm.c.k l (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Pm.Ly.s l) Cerr 𝓛 e ≤
        Hs j l 𝓛 e) →
    ∀ S : Finset (Pm.c.pre b hb).Comp,
      ((Pm.c.pre b hb).dS ((Pm.c.pre b hb).multL Pm.Ly) S : ℝ) *
          Real.log ((Pm.c.pre b hb).dimL Pm.Ly / (Pm.c.pre b hb).dS ((Pm.c.pre b hb).multL Pm.Ly) S) +
        c₀ * Pm.L * Pm.P ^ (-(Pm.c.k : ℝ)) *
          min ((Pm.c.pre b hb).dS ((Pm.c.pre b hb).multL Pm.Ly) S : ℝ)
            ((Pm.c.pre b hb).dimL Pm.Ly - (Pm.c.pre b hb).dS ((Pm.c.pre b hb).multL Pm.Ly) S) ≤
      (Pm.c.pre b hb).fiberSum Hs S := by
  intro Cerr hCerr
  set T₀ : ℝ := max (2 * 10 ^ 13) (2304 * Cerr + 3) with hT₀
  refine ⟨1 / 200, ⌈Real.exp T₀⌉₊, by norm_num, ?_⟩
  intro d hd Pm hgood b hb hb1 Hs hHs S
  obtain ⟨hTd, hkdef, hXP, -, -, hp, hsum, -, hs, hU, -, hg1, hg, -, -, -⟩ := hgood
  -- the size of T = log d
  have hTge : T₀ ≤ Pm.T := by
    have h1 : Real.exp T₀ ≤ (d : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hd)
    rw [hTd, ← Real.log_exp T₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hT13 : 2 * 10 ^ 13 ≤ Pm.T := le_trans (le_max_left _ _) hTge
  have hTC : 2304 * Cerr + 3 ≤ Pm.T := le_trans (le_max_right _ _) hTge
  have hT3 : 3 ≤ Pm.T := by linarith
  have hlogT : 1 ≤ Real.log Pm.T := by
    have h1 : Real.exp 1 ≤ Pm.T := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hCT : 2304 * Cerr ≤ Pm.T ^ 2 := by nlinarith
  have hk16 : 16 ≤ Pm.c.k := by
    rw [hkdef]; unfold Params.X; exact EntAux.k_ge_16 Pm.T hT13
  have hXP' : Pm.T ^ (400 : ℕ) ≤ Pm.P := by unfold Params.X at hXP; exact hXP
  have hP1 : 1 ≤ Pm.P := le_trans (one_le_pow₀ (by linarith)) hXP'
  have hL0 : 0 ≤ Pm.L := by unfold Params.L; exact Real.log_nonneg hP1
  have hk0 : (0 : ℝ) ≤ Pm.c.k := by positivity
  have hnkL : (b : ℝ) * Pm.c.k * Pm.L ≤ Pm.T := by
    have h1 : ∑ _j : Fin Pm.c.n, (Pm.c.k : ℝ) * Pm.L ≤ ∑ j, (Pm.c.k : ℝ) * Real.log (Pm.c.p j) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (by unfold Params.L; exact Real.log_le_log (by linarith) (hp j).1) hk0)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (b : ℝ) ≤ Pm.c.n := by exact_mod_cast hb
    have h3 : (b : ℝ) * (Pm.c.k * Pm.L) ≤ Pm.c.n * (Pm.c.k * Pm.L) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hk0 hL0)
    have h4 : 0 ≤ 10 * (Pm.c.k : ℝ) * Pm.L := by positivity
    nlinarith
  have hN : EntAux.Num5 (Pm.c.pre b hb) Pm.Ly Pm.P Pm.T Cerr :=
    { hT := hT3
      hlogT := hlogT
      hP := hXP'
      hk := hk16
      hnkL := hnkL
      hp := fun j => hp (Fin.castLE hb j)
      hs := hs
      hU := by rw [hU]; exact Nat.le_ceil _
      hg1 := hg1
      hg := hg
      hCerr := hCerr
      hCT := hCT }
  exact EntAux.block5 hN Hs hHs S

end Params
end SpherePack
