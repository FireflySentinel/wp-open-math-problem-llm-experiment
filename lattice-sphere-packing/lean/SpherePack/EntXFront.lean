import SpherePack.EntXLayer

/-!
# The front segment `2 ≤ l ≤ b_*`
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

variable {Pm : PX} (hS : Sz Pm)
include hS

lemma le_of_sq_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy (by norm_num)).1 h

lemma c2_nonneg : 0 ≤ c2 Pm := by
  unfold c2; have := BF_nonneg hS 2 le_rfl (by have := hS.bs8; omega); linarith

lemma cbar_nonneg : 0 ≤ cbar Pm := by unfold cbar; linarith [hS.Bbar_nonneg]

lemma yF_nonneg (l : ℕ) (hl1 : 2 ≤ l) (hl : l ≤ Pm.bstar) (Fp : ℝ) (hF : 0 ≤ Fp) :
    0 ≤ Pm.yF l Fp := by
  unfold PX.yF
  have := BF_nonneg hS l hl1 hl
  have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hl1
  apply div_nonneg _ (by linarith)
  linarith

/-- the front invariants -/
lemma front_inv : ∀ l, 1 ≤ l → l ≤ Pm.bstar →
    Pm.K ^ 2 * (2 * l + 1) / 3 ≤ (Pm.F l) ^ 2 ∧ 0 < Pm.F l ∧
      (2 ≤ l → Pm.F l ≤ √l * (Pm.K + c2 Pm + ((l : ℝ) - 2) * cbar Pm)) := by
  intro l hl1
  induction l, hl1 using Nat.le_induction with
  | base =>
    intro _
    rw [F_one]
    refine ⟨by norm_num, hS.K_pos, fun h => absurd h (by norm_num)⟩
  | succ l hl ih =>
    intro hlb
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    obtain ⟨hF, -⟩ := layer_front Pm (l + 1) (by omega) hlb
    rw [show l + 1 - 1 = l from rfl] at hF
    set Fp := Pm.F l with hFp
    have hy0 := yF_nonneg hS (l + 1) (by omega) hlb Fp ih2.le
    have hlo := aF_ge hS (l + 1) Fp hy0
    have hhi := aF_le hS (l + 1) Fp hy0
    have hBF := BF_nonneg hS (l + 1) (by omega) hlb
    have hw : Pm.w / Pm.L ≤ 1 := by
      rw [div_le_one (L_pos hS)]; linarith [hS.w_le, hS.L_big]
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hy : Pm.yF (l + 1) Fp = (Fp + Pm.BF (l + 1) + (l + 3)) / (2 * l + 1) := by
      unfold PX.yF; push_cast; ring_nf
    have hyl : Fp ≤ Pm.yF (l + 1) Fp * (2 * l + 1) := by
      rw [hy, div_mul_cancel₀ _ (by linarith)]; linarith
    -- lower bound
    have hlow : Fp * (2 * l + 2) ≤ Pm.F (l + 1) * (2 * l + 1) := by
      rw [hF]; nlinarith
    have hF1 : 0 < Pm.F (l + 1) := by
      have : 0 < Fp * (2 * l + 2) := by positivity
      nlinarith
    refine ⟨?_, hF1, fun _ => ?_⟩
    · have h1 : (Fp * (2 * l + 2)) ^ 2 ≤ (Pm.F (l + 1) * (2 * l + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlow 2
      have h2 : Pm.K ^ 2 * (2 * l + 1) / 3 * (2 * l + 2) ^ 2 ≤ Fp ^ 2 * (2 * l + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right ih1 (by positivity)
      push_cast
      have h3 : Pm.K ^ 2 * (2 * (l + 1) + 1) / 3 * (2 * l + 1) ^ 2 ≤
          Pm.K ^ 2 * (2 * l + 1) / 3 * (2 * l + 2) ^ 2 := by
        have : (2 * ((l : ℝ) + 1) + 1) * (2 * l + 1) ^ 2 ≤ (2 * l + 1) * (2 * l + 2) ^ 2 := by
          nlinarith
        have hK2 := sq_nonneg Pm.K
        nlinarith
      have hsq : 0 < (2 * (l : ℝ) + 1) ^ 2 := by positivity
      by_contra hc
      push_neg at hc
      have := mul_lt_mul_of_pos_right hc hsq
      nlinarith
    · -- upper bound
      have hup : Pm.F (l + 1) ≤ Fp * (2 * l + 2) / (2 * l + 1) + (2 * Pm.BF (l + 1) + 4) := by
        rw [hF]
        have e : Pm.yF (l + 1) Fp = Fp / (2 * l + 1) + (Pm.BF (l + 1) + (l + 3)) / (2 * l + 1) := by
          rw [hy]; ring
        have h1 : (Pm.BF (l + 1) + (l + 3)) / (2 * l + 1) ≤ Pm.BF (l + 1) + 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have e2 : Fp * (2 * l + 2) / (2 * l + 1) = Fp + Fp / (2 * l + 1) := by
          field_simp; ring
        rw [e2]
        linarith
      push_cast
      by_cases hl2 : l = 1
      · subst hl2
        rw [hFp, F_one] at hup
        have hK := hS.K_pos
        have hc := c2_nonneg hS
        have hs2 : (4 : ℝ) / 3 ≤ √2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hup' : Pm.F 2 ≤ 4 / 3 * Pm.K + c2 Pm := by
          have e : Pm.K * (2 * ((1 : ℕ) : ℝ) + 2) / (2 * ((1 : ℕ) : ℝ) + 1) = 4 / 3 * Pm.K := by
            push_cast; ring
          rw [e] at hup
          unfold c2
          simpa using hup
        have goal : Pm.F 2 ≤ √2 * (Pm.K + c2 Pm) := by
          have k1 := mul_le_mul_of_nonneg_right hs2 hK.le
          have k2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ √2 by linarith) hc
          nlinarith
        have e4 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
        rw [e4]
        simpa using goal
      · have hl2' : 2 ≤ l := by omega
        have hBb := BF_le_Bbar hS (l + 1) (by omega) hlb
        have hcb : 2 * Pm.BF (l + 1) + 4 ≤ cbar Pm := by unfold cbar; linarith
        have ih3' := ih3 hl2'
        set M := Pm.K + c2 Pm + ((l : ℝ) - 2) * cbar Pm with hM
        have hM0 : 0 ≤ M := by
          have := c2_nonneg hS; have := cbar_nonneg hS; have := hS.K_pos
          have : (0 : ℝ) ≤ (l : ℝ) - 2 := by
            have : (2 : ℝ) ≤ l := by exact_mod_cast hl2'
            linarith
          positivity
        -- √l (2l+2)/(2l+1) ≤ √(l+1)
        have hsq : √(l : ℝ) * (2 * l + 2) / (2 * l + 1) ≤ √((l : ℝ) + 1) := by
          rw [div_le_iff₀ (by linarith)]
          have hx : 0 ≤ √(l : ℝ) * (2 * l + 2) := by positivity
          have hy : 0 ≤ √((l : ℝ) + 1) * (2 * l + 1) := by positivity
          apply le_of_sq_le' hS hx hy
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          nlinarith
        have hs1 : 1 ≤ √((l : ℝ) + 1) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        have hcb0 := cbar_nonneg hS
        have h1 : Fp * (2 * l + 2) / (2 * l + 1) ≤ √((l : ℝ) + 1) * M := by
          have : Fp * (2 * l + 2) / (2 * l + 1) ≤ √(l : ℝ) * M * (2 * l + 2) / (2 * l + 1) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            exact mul_le_mul_of_nonneg_right ih3' (by linarith)
          have e : √(l : ℝ) * M * (2 * l + 2) / (2 * l + 1) = (√(l : ℝ) * (2 * l + 2) / (2 * l + 1)) * M := by
            ring
          rw [e] at this
          exact this.trans (mul_le_mul_of_nonneg_right hsq hM0)
        have e2 : Pm.K + c2 Pm + ((l : ℝ) + 1 - 2) * cbar Pm = M + cbar Pm := by rw [hM]; ring
        rw [e2]
        nlinarith

end SpherePack.X.EntXAux

namespace SpherePack.X.EntXAux

variable {Pm : PX} (hS : Sz Pm)
include hS

lemma BF_le_K20 (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) : Pm.BF l ≤ Pm.K / 20 := by
  have hc := hS.hc2
  have hE : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 (L_pos hS).le
  by_cases h : l = 2
  · subst h; unfold c2 at hc; linarith
  · have := BF_le_Bbar hS l (by omega) hl
    have h1 := hS.hcbar
    have h2 := K_ge_h hS
    unfold cbar at h1
    linarith

/-- the floor condition on the front segment -/
lemma front_floor (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) :
    Pm.F l ≤ l * (Pm.K - Pm.E / Pm.L) - 1 := by
  obtain ⟨-, -, h3⟩ := front_inv hS l (by omega) hl
  have hF := h3 h2
  set s := √(l : ℝ) with hs
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hs2 : s ^ 2 = l := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs43 : 4 / 3 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hh := hstar_pos hS
  have hK := hS.K_pos
  have hbs := hS.bs_le
  have hlb : (l : ℝ) ≤ Pm.bstar := by exact_mod_cast hl
  -- s h ≤ (3/2) K
  have hsK : s * Pm.hstar ≤ 3 / 2 * Pm.K := by
    have h1 : (s * Pm.hstar) ^ 2 ≤ (3 / 2 * Pm.K) ^ 2 := by
      rw [mul_pow, hs2]
      have : (l : ℝ) * (Pm.hstar : ℝ) ^ 2 ≤ 2 * Pm.K ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hlb.trans hbs) (sq_nonneg (Pm.hstar : ℝ))
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    exact le_of_sq_le' hS (by positivity) (by positivity) h1
  have hcb := cbar_nonneg hS
  have hc2 := c2_nonneg hS
  have hcbh := hS.hcbar
  -- s cbar ≤ (3/20) K
  have hscb : s * cbar Pm ≤ 3 / 20 * Pm.K := by
    have : s * cbar Pm * Pm.hstar ≤ 3 / 20 * Pm.K * Pm.hstar := by
      have := mul_le_mul_of_nonneg_left hcbh (by positivity : (0 : ℝ) ≤ s * (3 / 20) * Pm.K / 1)
      nlinarith
    exact le_of_mul_le_mul_right this hh
  have k1 : s * (Pm.K + c2 Pm) ≤ 3 / 4 * s ^ 2 * (Pm.K + c2 Pm) := by
    have : s ≤ 3 / 4 * s ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have k2 : s * (((l : ℝ) - 2) * cbar Pm) ≤ s ^ 2 * (3 / 20 * Pm.K) := by
    have : s * (((l : ℝ) - 2) * cbar Pm) ≤ s * (s ^ 2 * cbar Pm) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      apply mul_le_mul_of_nonneg_right _ hcb
      rw [hs2]; linarith
    have e : s * (s ^ 2 * cbar Pm) = s ^ 2 * (s * cbar Pm) := by ring
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_left hscb (by positivity))
  have hcE := hS.hc2
  have hE : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 (L_pos hS).le
  have k3 : s ^ 2 * (3 / 4 * c2 Pm + 1 + Pm.E / Pm.L) ≤ s ^ 2 * (Pm.K / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [← hs2]
  nlinarith

lemma front_le_lK (l : ℕ) (h1 : 1 ≤ l) (hl : l ≤ Pm.bstar) : Pm.F l ≤ l * Pm.K := by
  by_cases h : l = 1
  · subst h; rw [F_one]; simp
  · have := front_floor hS l (by omega) hl
    have hE : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 (L_pos hS).le
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith

lemma front_y (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) :
    3 ≤ Pm.yF l (Pm.F (l - 1)) ∧ Pm.yF l (Pm.F (l - 1)) ≤ Pm.K := by
  obtain ⟨hsq, hpos, -⟩ := front_inv hS (l - 1) (by omega) (by omega)
  have hBF := BF_nonneg hS l h2 hl
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hlm : ((l - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hlm] at hsq
  have hden : 0 < 2 * (l : ℝ) - 1 := by linarith
  have hy : Pm.yF l (Pm.F (l - 1)) = (Pm.F (l - 1) + Pm.BF l + 2 + l) / (2 * l - 1) := rfl
  constructor
  · -- q = F(l-1)/(2l-1) ≥ 3
    have hq : Pm.F (l - 1) / (2 * l - 1) ≤ Pm.yF l (Pm.F (l - 1)) := by
      rw [hy]; apply div_le_div_of_nonneg_right _ hden.le; linarith
    have hh := hstar_pos hS
    have h20 := hS.h20
    have hbs := hS.bs_le
    have hlb : (l : ℝ) ≤ Pm.bstar := by exact_mod_cast hl
    have hK := hS.K_pos
    -- (2l - 1) h² ≤ 4 K²
    have h1 : (2 * (l : ℝ) - 1) * (Pm.hstar : ℝ) ^ 2 ≤ 4 * Pm.K ^ 2 := by
      have := mul_le_mul_of_nonneg_right (hlb.trans hbs) (sq_nonneg (Pm.hstar : ℝ))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have h2' : 9 * (2 * (l : ℝ) - 1) ^ 2 ≤ Pm.F (l - 1) ^ 2 := by
      -- F² ≥ K²(2l-1)/3 and K² ≥ 27 (2l-1)
      have hh2 : (400 : ℝ) ≤ (Pm.hstar : ℝ) ^ 2 := by nlinarith
      have h3' := mul_le_mul_of_nonneg_left hh2 hden.le
      have h3 : 27 * (2 * (l : ℝ) - 1) ≤ Pm.K ^ 2 := by nlinarith
      have h4 : Pm.K ^ 2 * (2 * (l - 1) + 1) / 3 = Pm.K ^ 2 * (2 * l - 1) / 3 := by ring
      rw [h4] at hsq
      nlinarith
    have h5 : 3 * (2 * (l : ℝ) - 1) ≤ Pm.F (l - 1) :=
      le_of_sq_le' hS (by positivity) hpos.le (by nlinarith)
    have : 3 ≤ Pm.F (l - 1) / (2 * l - 1) := by rw [le_div_iff₀ hden]; linarith
    linarith
  · have hFl : Pm.F (l - 1) ≤ ((l : ℝ) - 1) * Pm.K := by
      have := front_le_lK hS (l - 1) (by omega) (by omega)
      rwa [hlm] at this
    have hB := BF_le_K20 hS l h2 hl
    have hK := hS.K_pos
    have hK30 : 30 ≤ Pm.K := by
      have := hS.hc2; have := c2_nonneg hS
      have hE : 0 ≤ Pm.E / Pm.L := div_nonneg hS.E0 (L_pos hS).le
      linarith
    rw [hy, div_le_iff₀ hden]
    nlinarith

lemma front_a (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) :
    Pm.BF l + 3 ≤ Pm.F l - Pm.F (l - 1) := by
  obtain ⟨hF, -⟩ := layer_front Pm l h2 hl
  have hy := front_y hS l h2 hl
  have := aF_ge hS l (Pm.F (l - 1)) (by linarith [hy.1])
  rw [hF]; linarith [hy.1]

lemma front_z (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ Pm.bstar) :
    Pm.F l / l + 1 / 2 ≤ 2 * Pm.yF l (Pm.F (l - 1)) - 1 / 8 := by
  obtain ⟨hF, -⟩ := layer_front Pm l h2 hl
  have hy := front_y hS l h2 hl
  have hup := aF_le hS l (Pm.F (l - 1)) (by linarith [hy.1])
  have hw : Pm.w / Pm.L ≤ 1 := by
    rw [div_le_one (L_pos hS)]; linarith [hS.w_le, hS.L_big]
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hyd : Pm.yF l (Pm.F (l - 1)) * (2 * l - 1) = Pm.F (l - 1) + Pm.BF l + 2 + l := by
    unfold PX.yF; rw [div_mul_cancel₀ _ (by linarith)]
  have hFl : Pm.F l ≤ 2 * l * Pm.yF l (Pm.F (l - 1)) - l := by
    rw [hF]; nlinarith
  rw [div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

end SpherePack.X.EntXAux
