import SpherePack.RecX

/-!
# The layer facts used in Proposition 7.2, from Lemma 7.3 (`RecX`)

`Sz Pm` collects the sizes of `k_j L_j`, `ϖ = E`, `n`, `U` that are not contained in `RecHyp` and hold for large `d`
(`EntXSz`). From `RecHyp` (Lemma 7.3) we derive, for `1 ≤ l ≤ n`: `1/(2L) ≤ δ_l ≤ 1/8`, `δ_l l L ≥ 4`, `a_l ≥ 2`,
`F̄_l + 4δ_l ≤ z_{l,j}`, `z_{l,j} + δ_l ≤ 2K`, `F_l ≤ l(K - ϖ/L) - 1`, and `β_l ≤ e^{-4L}` for `l ≤ b_*`.
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable (Pm : PX)

/-- the size hypotheses not contained in `RecHyp` -/
structure Sz : Prop where
  kL_ge : ∀ j, Pm.D - Pm.E / 2 ≤ (Pm.c.k j : ℝ) * Pm.Lj j
  E_log2 : 2 * Real.log 2 ≤ Pm.E
  nKL : 16 * Pm.c.n * Pm.K * Pm.L ≤ Real.exp (2 * Pm.L)
  nDE : 4 * Pm.c.n ≤ Real.exp (Pm.D - Pm.E)
  U1 : 1 ≤ Pm.U

variable {Pm}

lemma delta_front (l : ℕ) (h1 : 1 ≤ l) (hl : l ≤ Pm.bstar) : Pm.delta l = 1 / 8 := by
  by_cases h : l = 1
  · subst h; exact PX.delta_one Pm
  · exact (PX.F_front Pm l (by omega) hl).2

lemma beta_pos_front (l : ℕ) (hl : l ≤ Pm.bstar) : 0 < Pm.beta l := by
  rw [PX.beta_front Pm l hl]; unfold PX.betaF; exact Real.exp_pos _

section
variable (hR : Pm.RecHyp)
include hR

lemma L_pos : 0 < Pm.L := by linarith [hR.L_big]

lemma n_pos : (0 : ℝ) < Pm.c.n := by exact_mod_cast hR.n1

lemma K_ge_L : Pm.L ≤ Pm.K := by
  have hL : (1 : ℝ) ≤ Pm.L := by linarith [hR.L_big]
  exact (le_self_pow₀ hL (by norm_num : (3 : ℕ) ≠ 0)).trans hR.KL3

lemma K_big : 10000 ≤ Pm.K := le_trans (by linarith [hR.L_big]) (K_ge_L hR)

lemma K_pos : 0 < Pm.K := by linarith [K_big hR]

lemma hstar_pos : (0 : ℝ) < Pm.hstar := by
  have := hR.h40
  exact_mod_cast (show 0 < Pm.hstar by omega)

lemma bstar_ge : 8 ≤ Pm.bstar := by
  have hh := hstar_pos hR
  have h1 : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar := Nat.le_ceil _
  have h2 : (10000 : ℝ) ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hR.hK 2
    nlinarith
  have : (8 : ℝ) ≤ Pm.bstar := by linarith
  exact_mod_cast this

lemma n_ge_two : 2 ≤ Pm.c.n := by have := bstar_ge hR; have := hR.bn; omega

lemma lay_delta (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) :
    1 / (2 * Pm.L) ≤ Pm.delta l ∧ Pm.delta l ≤ 1 / 8 := by
  by_cases h : l = 1
  · subst h
    rw [PX.delta_one]
    refine ⟨?_, le_rfl⟩
    rw [div_le_div_iff₀ (by linarith [L_pos hR]) (by norm_num)]
    linarith [hR.L_big]
  · obtain ⟨-, -, h3, h4, -⟩ := hR.room l (by omega) hln ⟨0, hR.n1⟩
    exact ⟨h3, h4⟩

lemma delta_nonneg (l : ℕ) (hln : l ≤ Pm.c.n) : 0 ≤ Pm.delta l := by
  by_cases h : l = 0
  · subst h; simp [PX.delta, PX.layer]
  · have := (lay_delta hR l (by omega) hln).1
    have hL := L_pos hR
    have : 0 < 1 / (2 * Pm.L) := by positivity
    linarith

lemma lay_dL (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) : 4 ≤ Pm.delta l * l * Pm.L := by
  have hL := L_pos hR
  have hLb := hR.L_big
  by_cases h : l ≤ Pm.bstar
  · rw [delta_front l h1 h]
    have : (1 : ℝ) ≤ l := by exact_mod_cast h1
    nlinarith
  · have h4 := (lay_delta hR l h1 hln).1
    have hl8 : (8 : ℝ) ≤ l := by exact_mod_cast (show 8 ≤ l by have := bstar_ge hR; omega)
    have h5 : 1 / 2 ≤ Pm.delta l * Pm.L := by
      have := mul_le_mul_of_nonneg_right h4 hL.le
      have e : 1 / (2 * Pm.L) * Pm.L = 1 / 2 := by field_simp
      linarith
    nlinarith

lemma lay_a (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : 2 ≤ Pm.F l - Pm.F (l - 1) :=
  (hR.room l h2 hln ⟨0, hR.n1⟩).2.2.2.2.2.1

/-- `F_l ≤ K + 0.34 K (l - 1)` (from `a_l ≤ 0.34 K`) -/
lemma F_le : ∀ l, 1 ≤ l → l ≤ Pm.c.n → Pm.F l ≤ Pm.K + 34 / 100 * Pm.K * ((l : ℝ) - 1) := by
  intro l hl1
  induction l, hl1 using Nat.le_induction with
  | base => intro _; rw [PX.F_one]; simp
  | succ l hl ih =>
    intro hln
    have ih' := ih (by omega)
    have ha := (hR.room (l + 1) (by omega) hln ⟨0, hR.n1⟩).2.2.2.2.2.2
    have e : Pm.aL (l + 1) = Pm.F (l + 1) - Pm.F l := rfl
    have e2 : (0.34 : ℝ) = 34 / 100 := by norm_num
    rw [e, e2] at ha
    push_cast
    linarith

lemma F_le_lK (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) : Pm.F l ≤ l * Pm.K := by
  have h := F_le hR l h1 hln
  have hK := K_pos hR
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast h1
  nlinarith [mul_nonneg hK.le (sub_nonneg.2 hl)]

lemma Fbar_le (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) : Pm.F l / l ≤ Pm.K := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  rw [div_le_iff₀ hl]
  linarith [F_le_lK hR l h1 hln]

/-- the floor condition: `F_l ≤ l(K - ϖ/L) - 1` -/
lemma lay_floor (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : Pm.F l ≤ l * (Pm.K - Pm.E / Pm.L) - 1 := by
  have h := F_le hR l (by omega) hln
  have hL := L_pos hR
  have hK := K_big hR
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hEL : Pm.E / Pm.L ≤ Pm.K / 1000 := by
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith [hR.EK]
  have h3 : (l : ℝ) * (Pm.E / Pm.L) ≤ l * (Pm.K / 1000) := mul_le_mul_of_nonneg_left hEL (by linarith)
  have h4 : 0 ≤ Pm.K * ((l : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma lay_z (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) (j : Fin Pm.c.n) :
    Pm.F l / l + 4 * Pm.delta l ≤ Pm.z l j := by
  by_cases h : l ≤ Pm.bstar
  · rw [PX.z_front Pm l h2 h j]
    have := (hR.room l h2 hln j).2.2.2.2.1
    unfold PX.Fbar at this
    linarith
  · have hb : Pm.bstar < l := by omega
    have hL := L_pos hR
    have hl1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [PX.z_back Pm l h2 hb j, PX.s_back Pm l hb j, (PX.F_back Pm l h2 hb).2]
    unfold PX.deltaB
    have hs : (Pm.F (l - 1) / ((l : ℝ) - 1) + 10 / Pm.L) / 2 ≤ (Pm.sB l (Pm.F (l - 1)) : ℝ) := by
      unfold PX.sB; exact Nat.le_ceil _
    obtain ⟨-, hxi, -⟩ := hR.back l hb hln
    unfold PX.xiL at hxi
    rw [hl1] at hxi
    have hm := min_le_right (1 : ℝ) (2 * (Pm.sB l (Pm.F (l - 1)) : ℝ) - Pm.F (l - 1) / ((l : ℝ) - 1))
    have h10 : 0 < 10 / Pm.L := by positivity
    linarith

lemma lay_zd (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) (j : Fin Pm.c.n) :
    Pm.z l j + Pm.delta l ≤ 2 * Pm.K := by
  have hK := K_big hR
  by_cases h : l ≤ Pm.bstar
  · rw [PX.z_front Pm l h2 h j]
    have h1 := (hR.front_s l h2 h j).2
    unfold PX.Fbar at h1
    have h3 := Fbar_le hR l (by omega) hln
    have e : 2 * (Pm.s l j : ℝ) * Pm.Lj j / Pm.L = 2 * ((Pm.s l j : ℝ) * Pm.Lj j / Pm.L) := by ring
    rw [e]
    linarith
  · have hb : Pm.bstar < l := by omega
    rw [PX.z_back Pm l h2 hb j, PX.s_back Pm l hb j]
    obtain ⟨-, -, -, hsh, -⟩ := hR.back l hb hln
    have hsh' : (Pm.sB l (Pm.F (l - 1)) : ℝ) ≤ Pm.hstar := by exact_mod_cast hsh
    have := hR.hK
    have := hstar_pos hR
    linarith

lemma lay_Fpos (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) : 0 < Pm.F l :=
  lt_of_lt_of_le (K_pos hR) (hR.F_pos l h1 hln)

lemma lay_z0 (l : ℕ) (h1 : 1 ≤ l) (hln : l ≤ Pm.c.n) (j : Fin Pm.c.n) : 0 ≤ Pm.z l j := by
  by_cases h : l = 1
  · subst h
    rw [PX.z_one]
    have hL := L_pos hR
    have hLj : 0 ≤ Pm.Lj j := by linarith [(hR.Lj j).1]
    exact add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hLj) hL.le) (by norm_num)
  · have h2 : 2 ≤ l := by omega
    have h3 := lay_z hR l h2 hln j
    have h4 := (lay_delta hR l h1 hln).1
    have hL := L_pos hR
    have : 0 < 1 / (2 * Pm.L) := by positivity
    have : 0 ≤ Pm.F l / l := div_nonneg (lay_Fpos hR l h1 hln).le (Nat.cast_nonneg _)
    linarith

lemma betaF_le (l : ℕ) : Pm.betaF l ≤ Real.exp (-(4 * Pm.L)) := by
  unfold PX.betaF
  apply Real.exp_le_exp.2
  have : 0 ≤ (if l = 2 then 2 * Pm.E else 0) := by split_ifs <;> linarith [hR.E0]
  linarith

lemma beta_nonneg (l : ℕ) (h2 : 2 ≤ l) (hln : l ≤ Pm.c.n) : 0 ≤ Pm.beta l := by
  by_cases hl : l ≤ Pm.bstar
  · exact (beta_pos_front l hl).le
  · rw [PX.beta_back Pm l (by omega)]
    unfold PX.betaB
    have := delta_nonneg hR (l - 1) (by omega)
    have := hR.eps0
    have := n_pos hR
    have : (0 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast h2
      linarith
    positivity

end

end SpherePack.X.EntXAux
