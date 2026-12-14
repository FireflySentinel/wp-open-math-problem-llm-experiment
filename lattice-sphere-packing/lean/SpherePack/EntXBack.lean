import SpherePack.EntXFront

/-!
# The back segment `b_* < l ≤ n`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hS : Sz Pm)
include hS

lemma C2_nonneg : 0 ≤ C2 Pm := by
  unfold C2; have := hS.Lam0; have := L_pos hS; positivity

lemma bs_pos : (0 : ℝ) < Pm.bstar := by
  have : (8 : ℝ) ≤ Pm.bstar := by exact_mod_cast hS.bs8
  linarith

/-- `n / b_* ≤ h_*² / 6` -/
lemma n_div_bs : (Pm.c.n : ℝ) / Pm.bstar ≤ (Pm.hstar : ℝ) ^ 2 / 6 := by
  have hb := bs_pos hS
  have hh := hstar_pos hS
  have hK := hS.K_pos
  rw [div_le_div_iff₀ hb (by norm_num)]
  have h1 := hS.bs_ge
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 := hS.nK
  nlinarith

/-- the starting bound `f_{b_*} ≤ 2 h_* + (3/20) K` -/
lemma f_bs_le : Pm.F Pm.bstar / Pm.bstar ≤ 2 * Pm.hstar + 3 / 20 * Pm.K := by
  obtain ⟨-, hpos, h3⟩ := front_inv hS Pm.bstar (by have := hS.bs8; omega) le_rfl
  have hF := h3 (by have := hS.bs8; omega)
  set s := √(Pm.bstar : ℝ) with hs
  have hb := bs_pos hS
  have hs2 : s ^ 2 = Pm.bstar := Real.sq_sqrt hb.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hb
  have hh := hstar_pos hS
  have hK := hS.K_pos
  have hcb := cbar_nonneg hS
  have hc2 := c2_nonneg hS
  have hc2K : c2 Pm ≤ Pm.K := by
    have := hS.hc2; have : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 (L_pos hS).le; linarith
  -- s h ≥ K and s h ≤ (3/2) K
  have hsK1 : Pm.K ≤ s * Pm.hstar := by
    have h1 := hS.bs_ge
    rw [div_le_iff₀ (by positivity)] at h1
    exact le_of_sq_le' hS hK.le (by positivity) (by rw [mul_pow, hs2]; linarith)
  have hsK2 : s * Pm.hstar ≤ 3 / 2 * Pm.K := by
    have h1 := hS.bs_le
    rw [le_div_iff₀ (by positivity)] at h1
    exact le_of_sq_le' hS (by positivity) (by positivity) (by rw [mul_pow, hs2]; nlinarith)
  have hscb : s * cbar Pm ≤ 3 / 20 * Pm.K := by
    have hcbh := hS.hcbar
    have : s * cbar Pm * Pm.hstar ≤ 3 / 20 * Pm.K * Pm.hstar := by nlinarith
    exact le_of_mul_le_mul_right this hh
  have hbs2 : (Pm.bstar : ℝ) - 2 ≤ s ^ 2 := by rw [hs2]; linarith
  rw [div_le_iff₀ hb]
  -- F ≤ s (K + c₂) + s (bs - 2) cbar ≤ s² (2h) + s² (3/20 K)
  have k1 : s * (Pm.K + c2 Pm) ≤ s ^ 2 * (2 * Pm.hstar) := by
    have : Pm.K + c2 Pm ≤ 2 * (s * Pm.hstar) := by linarith
    nlinarith
  have k2 : s * (((Pm.bstar : ℝ) - 2) * cbar Pm) ≤ s ^ 2 * (3 / 20 * Pm.K) := by
    have : s * (((Pm.bstar : ℝ) - 2) * cbar Pm) ≤ s * (s ^ 2 * cbar Pm) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbs2 hcb) hs0.le
    have e : s * (s ^ 2 * cbar Pm) = s ^ 2 * (s * cbar Pm) := by ring
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_left hscb (by positivity))
  rw [← hs2]
  nlinarith

/-- one step of the back recursion: bounds on `s_{l+1}` and `a_{l+1}` -/
lemma back_step (l : ℕ) (hl1 : 1 ≤ l) (hln : l + 1 ≤ Pm.c.n) (Fp δp : ℝ) (hf0 : 0 ≤ Fp / l)
    (hδ1 : 10 / (16 * Pm.L) ≤ δp) (hδ2 : δp ≤ 1 / 8) :
    (Fp / l + 10 / Pm.L) / 2 ≤ (Pm.sB (l + 1) Fp : ℝ) ∧
      (Pm.sB (l + 1) Fp : ℝ) < (Fp / l + 10 / Pm.L) / 2 + 1 ∧
      (Pm.sB (l + 1) Fp : ℝ) ≤ Pm.aB (l + 1) Fp δp ∧
      Pm.aB (l + 1) Fp δp ≤ Fp / l / 2 + Fp / l * Pm.w / (2 * Pm.L) + C2 Pm := by
  have hL := L_pos hS
  have hn := n_pos hS
  have hLb := hS.L_big
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hln' : (l : ℝ) + 1 ≤ Pm.c.n := by exact_mod_cast hln
  have hcast : ((l + 1 : ℕ) : ℝ) - 1 = l := by push_cast; ring
  set f := Fp / l with hf
  have hsdef : Pm.sB (l + 1) Fp = ⌈(f + 10 / Pm.L) / 2⌉₊ := by unfold PX.sB; rw [hcast]
  have hs_ge : (f + 10 / Pm.L) / 2 ≤ (Pm.sB (l + 1) Fp : ℝ) := by rw [hsdef]; exact Nat.le_ceil _
  have hs_lt : (Pm.sB (l + 1) Fp : ℝ) < (f + 10 / Pm.L) / 2 + 1 := by
    rw [hsdef]; exact Nat.ceil_lt_add_one (by positivity)
  set β := Pm.betaB (l + 1) δp with hβ
  have hβdef : β = Pm.eps * l * δp / Pm.c.n := by rw [hβ]; unfold PX.betaB; rw [hcast]
  have heps := hS.eps0
  have hδ0 : 0 < δp := lt_of_lt_of_le (by positivity) hδ1
  have hβ0 : 0 < β := by rw [hβdef]; positivity
  have hβ4 : β ≤ 4 := by
    rw [hβdef, div_le_iff₀ hn]
    have h1 : (l : ℝ) ≤ Pm.c.n := by linarith
    have : Pm.eps * l * δp ≤ 1 / 16 * Pm.c.n * (1 / 8) :=
      mul_le_mul (mul_le_mul hS.eps1 h1 (by positivity) (by norm_num)) hδ2 hδ0.le (by positivity)
    linarith
  have hlog0 : 0 ≤ Real.log (4 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
  have hlogL : Real.log (4 / β) ≤ Lam Pm := by
    unfold Lam
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hβ0 heps, hβdef]
    have hLδ : 10 / 16 ≤ Pm.L * δp := by
      have := mul_le_mul_of_nonneg_left hδ1 hL.le
      have e : Pm.L * (10 / (16 * Pm.L)) = 10 / 16 := by field_simp
      linarith
    have e : 8 * (Pm.c.n : ℝ) * Pm.L * (Pm.eps * l * δp / Pm.c.n) =
        8 * Pm.eps * l * (Pm.L * δp) := by field_simp
    rw [e]
    have : 8 * Pm.eps * 1 * (10 / 16) ≤ 8 * Pm.eps * l * (Pm.L * δp) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl1' (by positivity)) hLδ (by norm_num) (by positivity)
    linarith
  have hw := hS.w_pos
  have hw1 := hS.w_le
  refine ⟨hs_ge, hs_lt, ?_, ?_⟩
  · unfold PX.aB
    rw [← hβ]
    have : (Pm.sB (l + 1) Fp : ℝ) ≤ Pm.sB (l + 1) Fp * Pm.Lp / Pm.L := by
      rw [le_div_iff₀ hL]
      unfold PX.Lp
      have := Nat.cast_nonneg (α := ℝ) (Pm.sB (l + 1) Fp)
      nlinarith
    have := hS.lam0
    have : 0 ≤ Real.log (4 / β) / Pm.L := div_nonneg hlog0 hL.le
    linarith
  · unfold PX.aB C2
    rw [← hβ]
    have h1 : (Pm.sB (l + 1) Fp : ℝ) * Pm.Lp / Pm.L ≤ ((f + 10 / Pm.L) / 2 + 1) * (1 + Pm.w / Pm.L) := by
      have e : (Pm.sB (l + 1) Fp : ℝ) * Pm.Lp / Pm.L = Pm.sB (l + 1) Fp * (1 + Pm.w / Pm.L) := by
        unfold PX.Lp; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hs_lt.le (by positivity)
    have hwL : Pm.w / Pm.L ≤ 1 / 10000 := by rw [div_le_iff₀ hL]; linarith
    have h5 : 5 / Pm.L ≤ 1 / 2000 := by rw [div_le_iff₀ hL]; linarith
    have e : ((f + 10 / Pm.L) / 2 + 1) * (1 + Pm.w / Pm.L) =
        f / 2 + f * Pm.w / (2 * Pm.L) + (5 / Pm.L + 1) * (1 + Pm.w / Pm.L) := by
      field_simp; ring
    have hm : (5 / Pm.L + 1) * (1 + Pm.w / Pm.L) ≤ (1 / 2000 + 1) * (1 + 1 / 10000) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have h3 : Real.log (4 / β) / Pm.L ≤ Lam Pm / Pm.L := div_le_div_of_nonneg_right hlogL hL.le
    have := hS.lam1
    rw [e] at h1
    norm_num at hm
    linarith

/-- the back invariants -/
lemma back_inv : ∀ l, Pm.bstar ≤ l → l ≤ Pm.c.n →
    2 / 3 * Pm.K ^ 2 * l ≤ (Pm.F l) ^ 2 ∧ 0 < Pm.F l ∧
      Pm.F l / l ≤ 2 * Pm.hstar + 3 / 20 * Pm.K + C2 Pm * ((l : ℝ) - Pm.bstar) / Pm.bstar ∧
      10 / (16 * Pm.L) ≤ Pm.delta l ∧ Pm.delta l ≤ 1 / 8 := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨h1, h2, -⟩ := front_inv hS Pm.bstar (by have := hS.bs8; omega) le_rfl
    obtain ⟨-, hd⟩ := layer_front Pm Pm.bstar (by have := hS.bs8; omega) le_rfl
    have hb := bs_pos hS
    refine ⟨by nlinarith [sq_nonneg Pm.K], h2, ?_, ?_, ?_⟩
    · have := f_bs_le hS; simp only [sub_self, mul_zero, zero_div, add_zero]; exact this
    · rw [hd, div_le_iff₀ (by linarith [L_pos hS])]; linarith [hS.L_big]
    · rw [hd]
  | succ l hl ih =>
    intro hln
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih (by omega)
    obtain ⟨hF, hd⟩ := layer_back Pm (l + 1) (by have := hS.bs8; omega) (by omega)
    rw [show l + 1 - 1 = l from rfl] at hF hd
    have hL := L_pos hS
    have hn := n_pos hS
    have hb := bs_pos hS
    have hl8 : (8 : ℝ) ≤ l := by exact_mod_cast (hS.bs8.trans hl)
    have hl0 : (0 : ℝ) < l := by linarith
    have hlb : (Pm.bstar : ℝ) ≤ l := by exact_mod_cast hl
    have hln' : (l : ℝ) + 1 ≤ Pm.c.n := by exact_mod_cast hln
    set f := Pm.F l / l with hf
    have hcast : ((l + 1 : ℕ) : ℝ) - 1 = l := by push_cast; ring
    -- f ≥ 2
    have hf2 : 2 ≤ f := by
      have h1 : 4 * (l : ℝ) ^ 2 ≤ Pm.F l ^ 2 := by
        have := hS.nK
        have : (l : ℝ) ≤ Pm.K ^ 2 / 6 := by linarith
        nlinarith
      have : 2 * (l : ℝ) ≤ Pm.F l := le_of_sq_le' hS (by positivity) ih2.le (by nlinarith)
      rw [hf, le_div_iff₀ hl0]; linarith
    obtain ⟨hs_ge, hs_lt, ha_ge, ha_le⟩ :=
      back_step hS l (by have := hS.bs8; omega) hln (Pm.F l) (Pm.delta l) (by linarith) ih4 ih5
    rw [← hf] at hs_ge hs_lt ha_le
    set s := Pm.sB (l + 1) (Pm.F l) with hs
    have h10L : 10 / Pm.L ≤ 1 := by rw [div_le_one hL]; linarith [hS.L_big]
    have h10L0 : 0 < 10 / Pm.L := by positivity
    have hC2 := C2_nonneg hS
    have hFl : Pm.F l = l * f := by rw [hf]; field_simp
    set a := Pm.aB (l + 1) (Pm.F l) (Pm.delta l) with ha
    have hhalf : f / 2 ≤ a := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- F(l+1) · 2l ≥ F l (2l + 1)
      have h2a : Pm.F l ≤ 2 * l * a := by
        have := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * l)
        rw [hFl]; linarith
      have hlow : Pm.F l * (2 * l + 1) ≤ Pm.F (l + 1) * (2 * l) := by rw [hF]; linarith
      have h1 : (Pm.F l * (2 * l + 1)) ^ 2 ≤ (Pm.F (l + 1) * (2 * l)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlow 2
      rw [mul_pow, mul_pow] at h1
      have h2 : 2 / 3 * Pm.K ^ 2 * l * (2 * l + 1) ^ 2 ≤ Pm.F l ^ 2 * (2 * l + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right ih1 (by positivity)
      have h3 : 2 / 3 * Pm.K ^ 2 * ((l : ℝ) + 1) * (2 * l) ^ 2 ≤
          2 / 3 * Pm.K ^ 2 * l * (2 * l + 1) ^ 2 := by
        have h4 : ((l : ℝ) + 1) * (2 * l) ^ 2 ≤ l * (2 * l + 1) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 / 3 * Pm.K ^ 2)
        linarith
      have hsq : 0 < (2 * (l : ℝ)) ^ 2 := by positivity
      have h5 : 2 / 3 * Pm.K ^ 2 * ((l : ℝ) + 1) * (2 * l) ^ 2 ≤ Pm.F (l + 1) ^ 2 * (2 * l) ^ 2 := by
        linarith
      push_cast
      exact le_of_mul_le_mul_right h5 hsq
    · rw [hF]; linarith [ha_ge, Nat.cast_nonneg (α := ℝ) s]
    · -- f(l+1) ≤ f + C₂/(l+1)
      have hfC : f * Pm.w / (2 * Pm.L) ≤ f / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : f * Pm.w ≤ f * Pm.L :=
          mul_le_mul_of_nonneg_left (by linarith [hS.L_big, hS.w_le]) (by linarith)
        have e : f / 2 * (2 * Pm.L) = f * Pm.L := by ring
        linarith
      have hA : Pm.F (l + 1) ≤ ((l : ℝ) + 1) * f + C2 Pm := by rw [hF, hFl]; linarith
      have hdiv : Pm.F (l + 1) / ((l : ℝ) + 1) ≤ f + C2 Pm / ((l : ℝ) + 1) := by
        rw [div_le_iff₀ (by linarith)]
        have e : (f + C2 Pm / ((l : ℝ) + 1)) * ((l : ℝ) + 1) = ((l : ℝ) + 1) * f + C2 Pm := by
          field_simp
        linarith
      have hC : C2 Pm / ((l : ℝ) + 1) ≤ C2 Pm / Pm.bstar :=
        div_le_div_of_nonneg_left hC2 hb (by linarith)
      have e : C2 Pm * ((l : ℝ) + 1 - Pm.bstar) / Pm.bstar =
          C2 Pm * ((l : ℝ) - Pm.bstar) / Pm.bstar + C2 Pm / Pm.bstar := by ring
      push_cast
      rw [e]
      linarith
    · -- δ ≥ 10/(16 L)
      rw [hd]
      unfold PX.deltaB
      rw [← hs, hcast, ← hf]
      have hg : 10 / Pm.L ≤ 2 * (s : ℝ) - f := by linarith
      have hm : 10 / Pm.L ≤ min 1 (2 * (s : ℝ) - f) := le_min h10L hg
      have e : 10 / (16 * Pm.L) = (10 / Pm.L) / 16 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right hm (by norm_num)
    · rw [hd]
      unfold PX.deltaB
      have : min 1 (2 * (Pm.sB (l + 1) (Pm.F l) : ℝ) - Pm.F l / ((↑(l + 1) : ℝ) - 1)) ≤ 1 :=
        min_le_left _ _
      linarith

end SpherePack.X.EntXAux
