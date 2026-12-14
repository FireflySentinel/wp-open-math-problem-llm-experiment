import SpherePack.EntXBack

/-!
# The facts (7) for all layers `1 ≤ l ≤ n`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hS : Sz Pm)
include hS

lemma f_back_le (l : ℕ) (hl : Pm.bstar ≤ l) (hln : l ≤ Pm.c.n) :
    Pm.F l / l ≤ 2 * Pm.hstar + 3 / 20 * Pm.K + C2 Pm * Pm.hstar ^ 2 / 6 := by
  obtain ⟨-, -, h3, -, -⟩ := back_inv hS l hl hln
  have hb := bs_pos hS
  have hC2 := C2_nonneg hS
  have h1 : ((l : ℝ) - Pm.bstar) / Pm.bstar ≤ (Pm.hstar : ℝ) ^ 2 / 6 := by
    have := n_div_bs hS
    have hln' : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln
    have : ((l : ℝ) - Pm.bstar) / Pm.bstar ≤ (Pm.c.n : ℝ) / Pm.bstar :=
      div_le_div_of_nonneg_right (by linarith) hb.le
    linarith
  have h2 : C2 Pm * ((l : ℝ) - Pm.bstar) / Pm.bstar ≤ C2 Pm * Pm.hstar ^ 2 / 6 := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hC2
  linarith

lemma f_back_le' (l : ℕ) (hl : Pm.bstar ≤ l) (hln : l ≤ Pm.c.n) :
    Pm.F l / l + C2 Pm + Pm.E / Pm.L + 3 ≤ 9 / 20 * Pm.K := by
  have h1 := f_back_le hS l hl hln
  have h2 := hS.hC2
  have hh := hstar_pos hS
  have hC2 := C2_nonneg hS
  have : C2 Pm * (Pm.hstar : ℝ) ^ 2 / 6 ≤ C2 Pm * Pm.hstar ^ 2 := by
    have : 0 ≤ C2 Pm * (Pm.hstar : ℝ) ^ 2 := by positivity
    linarith
  linarith

/-- `a / l ≤ 6/L` for `a ≤ (9/20) K`, `l ≥ b_*` -/
lemma small_ratio (a l : ℝ) (ha : a ≤ 9 / 20 * Pm.K) (hl : (Pm.bstar : ℝ) ≤ l) : a / l ≤ 6 / Pm.L := by
  have hL := L_pos hS
  have hK := hS.K_pos
  have hh := hstar_pos hS
  have hb := bs_pos hS
  have hl0 : 0 < l := lt_of_lt_of_le hb hl
  have hbs := hS.bs_ge
  have hkh : 0 < Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by positivity
  have h1 : a / l ≤ 9 / 20 * Pm.K / l := div_le_div_of_nonneg_right ha hl0.le
  have h2 : 9 / 20 * Pm.K / l ≤ 9 / 20 * Pm.K / (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hkh (hbs.trans hl)
  have e : 9 / 20 * Pm.K / (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2) = 9 / 20 * ((Pm.hstar : ℝ) ^ 2 / Pm.K) := by
    field_simp
  have h3 : (Pm.hstar : ℝ) ^ 2 / Pm.K ≤ 12 / Pm.L := by
    rw [div_le_div_iff₀ hK hL]; linarith [hS.hhL]
  have h4 : 9 / 20 * (12 / Pm.L) ≤ 6 / Pm.L := by
    rw [mul_div_assoc', div_le_div_iff₀ hL hL]; nlinarith
  rw [e] at h2
  have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 9 / 20)
  linarith

/-- data of the back step at `l` (`b_* < l ≤ n`): `f = f_{l-1}`, `s = s_l`, `a = a_l` -/
lemma back_data (l : ℕ) (hl : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    2 ≤ Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) ∧
      Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) + C2 Pm + Pm.E / Pm.L + 3 ≤ 9 / 20 * Pm.K ∧
      (Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) + 10 / Pm.L) / 2 ≤ (Pm.sB l (Pm.F (l - 1)) : ℝ) ∧
      (Pm.sB l (Pm.F (l - 1)) : ℝ) < (Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) + 10 / Pm.L) / 2 + 1 ∧
      (Pm.sB l (Pm.F (l - 1)) : ℝ) ≤ Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1)) ∧
      Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1)) ≤ Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) + C2 Pm := by
  have hL := L_pos hS
  obtain ⟨-, hpos, -, hδ1, hδ2⟩ := back_inv hS (l - 1) (by omega) (by omega)
  have hl8 : (8 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (le_trans hS.bs8 (by omega))
  obtain ⟨hsq, -, -, -, -⟩ := back_inv hS (l - 1) (by omega) (by omega)
  set f := Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) with hf
  have hfle := f_back_le' hS (l - 1) (by omega) (by omega)
  rw [← hf] at hfle
  have hf2 : 2 ≤ f := by
    have hn' : ((l - 1 : ℕ) : ℝ) ≤ Pm.K ^ 2 / 6 := by
      have : ((l - 1 : ℕ) : ℝ) ≤ Pm.c.n := by exact_mod_cast (by omega : l - 1 ≤ Pm.c.n)
      linarith [hS.nK]
    have h1 : 4 * (((l - 1 : ℕ) : ℝ)) ^ 2 ≤ Pm.F (l - 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn' (by positivity : (0 : ℝ) ≤ 4 * ((l - 1 : ℕ) : ℝ))
      nlinarith
    have : 2 * ((l - 1 : ℕ) : ℝ) ≤ Pm.F (l - 1) :=
      le_of_sq_le' hS (by positivity) hpos.le (by nlinarith)
    rw [hf, le_div_iff₀ (by linarith)]; linarith
  have hstep := back_step hS (l - 1) (by have := hS.bs8; omega) (by omega) (Pm.F (l - 1))
    (Pm.delta (l - 1)) (by rw [← hf]; linarith) hδ1 hδ2
  rw [show l - 1 + 1 = l by omega, ← hf] at hstep
  obtain ⟨hs_ge, hs_lt, ha_ge, ha_le⟩ := hstep
  have hwL : f * Pm.w / (2 * Pm.L) ≤ f / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : f * Pm.w ≤ f * Pm.L :=
      mul_le_mul_of_nonneg_left (by linarith [hS.L_big, hS.w_le]) (by linarith)
    have e : f / 2 * (2 * Pm.L) = f * Pm.L := by ring
    linarith
  exact ⟨hf2, hfle, hs_ge, hs_lt, ha_ge, by linarith⟩

lemma back_floor (l : ℕ) (hl : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    Pm.F l ≤ l * (Pm.K - Pm.E / Pm.L) - 1 := by
  have hL := L_pos hS
  have hl0 : (0 : ℝ) < l := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast (by have := hS.bs8; omega : 1 ≤ l)
    linarith
  have h := f_back_le' hS l hl.le hln
  have : 0 ≤ C2 Pm := C2_nonneg hS
  have h2 : Pm.F l / l ≤ Pm.K - Pm.E / Pm.L - 1 := by have := hS.K_pos; linarith
  rw [div_le_iff₀ hl0] at h2
  have : (1 : ℝ) ≤ l := by exact_mod_cast (by have := hS.bs8; omega : 1 ≤ l)
  nlinarith

lemma back_s2 (l : ℕ) (hl : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    (2 : ℝ) ≤ Pm.sB l (Pm.F (l - 1)) := by
  obtain ⟨hf2, -, hs_ge, -, -, -⟩ := back_data hS l hl hln
  have hL := L_pos hS
  have h1 : (1 : ℝ) < Pm.sB l (Pm.F (l - 1)) := by
    have : 0 < 10 / Pm.L := by positivity
    linarith
  have : 1 < Pm.sB l (Pm.F (l - 1)) := by exact_mod_cast h1
  exact_mod_cast (show 2 ≤ Pm.sB l (Pm.F (l - 1)) by omega)

lemma back_a (l : ℕ) (hl : Pm.bstar < l) (hln : l ≤ Pm.c.n) : 2 ≤ Pm.F l - Pm.F (l - 1) := by
  obtain ⟨hF, -⟩ := layer_back Pm l (by have := hS.bs8; omega) hl
  obtain ⟨-, -, -, -, ha_ge, -⟩ := back_data hS l hl hln
  have := back_s2 hS l hl hln
  rw [hF]; linarith

lemma back_zs (l : ℕ) (hl : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    2 * (Pm.sB l (Pm.F (l - 1)) : ℝ) ≤ 2 * Pm.K := by
  obtain ⟨-, hfle, -, hs_lt, -, -⟩ := back_data hS l hl hln
  have hL := L_pos hS
  have h10 : 10 / Pm.L ≤ 1 := by rw [div_le_one hL]; linarith [hS.L_big]
  have hK := hS.K_pos
  have : 0 ≤ C2 Pm := C2_nonneg hS
  have : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 hL.le
  linarith

lemma back_z (l : ℕ) (hl : Pm.bstar < l) (hln : l ≤ Pm.c.n) :
    Pm.F l / l + 4 * Pm.delta l ≤ 2 * (Pm.sB l (Pm.F (l - 1)) : ℝ) - Pm.delta l := by
  have hL := L_pos hS
  have hl2 : 2 ≤ l := by have := hS.bs8; omega
  obtain ⟨hF, hd⟩ := layer_back Pm l hl2 hl
  obtain ⟨hf2, hfle, hs_ge, -, -, ha_le⟩ := back_data hS l hl hln
  have hlm : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set f := Pm.F (l - 1) / ((l - 1 : ℕ) : ℝ) with hf
  set s := Pm.sB l (Pm.F (l - 1)) with hs
  set a := Pm.aB l (Pm.F (l - 1)) (Pm.delta (l - 1)) with ha
  have hl0 : (0 : ℝ) < l := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    linarith
  have hE : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 hL.le
  have hC := C2_nonneg hS
  have hal : a / l ≤ 6 / Pm.L :=
    small_ratio hS a l (by linarith) (by exact_mod_cast hl.le)
  have hl1 : (l : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    linarith
  have hlF : Pm.F (l - 1) = ((l : ℝ) - 1) * f := by
    rw [hf, hlm]; field_simp
  have hfl' : Pm.F l / l ≤ f + a / l := by
    rw [hF, hlF, add_div]
    have : ((l : ℝ) - 1) * f / l ≤ f := by
      rw [div_le_iff₀ hl0]; nlinarith
    linarith
  have hδl : Pm.delta l = min 1 (2 * (s : ℝ) - f) / 16 := by
    rw [hd]; unfold PX.deltaB; rw [← hs, ← hlm, ← hf]
  set m := min 1 (2 * (s : ℝ) - f) with hm
  have hg : 10 / Pm.L ≤ 2 * (s : ℝ) - f := by linarith
  have h10L : 10 / Pm.L ≤ 1 := by rw [div_le_one hL]; linarith [hS.L_big]
  have hm1 : 10 / Pm.L ≤ m := le_min h10L hg
  have hm2 : m ≤ 2 * (s : ℝ) - f := min_le_right _ _
  have e1 : 10 / Pm.L = 10 * (1 / Pm.L) := by ring
  have e2 : 6 / Pm.L = 6 * (1 / Pm.L) := by ring
  rw [e1] at hm1; rw [e2] at hal
  have hu : 0 < 1 / Pm.L := by positivity
  rw [hδl]
  linarith

end SpherePack.X.EntXAux
