module

public import Mathlib
public import Scholz.S5_8.Sec7a

@[expose] public section

/-!
# §7, part B: the limit M → ∞ (high B's = M, B_i = 1/M)

The assignment yM M takes the value 1/M on B_i, M on the high B_p (i0 ≤ p < i) and y0 elsewhere.
Every formal vector x then has z(x) = aC x + bC x · M + cC x · (1/M).
-/

open Finset Filter Topology

namespace Scholz.S58

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- The high unit columns B_p, i0 ≤ p < i. -/
def Hi (T : TruncData) (i0 i : ℕ) : Finset (Option T.σ) :=
  (Icc i0 (i - 1)).image (fun p => some (T.B p))

/-- The assignment of the limit. -/
noncomputable def yM (T : TruncData) (i0 i : ℕ) (y0 : Option T.σ → ℝ) (M : ℝ) : Option T.σ → ℝ :=
  fun o => if o = some (T.B i) then 1 / M else if o ∈ T.Hi i0 i then M else y0 o

theorem yM_none {i0 i : ℕ} (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1) (M : ℝ) :
    T.yM i0 i y0 M none = 1 := by
  simp [yM, Hi, hy0]

variable (C) in
/-- The constant part. -/
noncomputable def aC (i0 i : ℕ) (y0 : Option T.σ → ℝ) (x : ZV T.σ) : ℝ :=
  ∑ o ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i), (C.cz x o : ℝ) * y0 o

variable (C) in
/-- The coefficient of M. -/
noncomputable def bC (i0 i : ℕ) (x : ZV T.σ) : ℝ :=
  ∑ o ∈ C.Bs.filter (fun o => o ∈ T.Hi i0 i), (C.cz x o : ℝ)

variable (C) in
/-- The coefficient of 1/M. -/
noncomputable def cC (i : ℕ) (x : ZV T.σ) : ℝ := (C.cz x (some (T.B i)) : ℝ)

theorem Bi_not_Hi {i0 i : ℕ} (H : Low T C i0) (hi : i ≤ T.r) (hi1 : 1 ≤ i) :
    some (T.B i) ∉ T.Hi i0 i := by
  simp only [Hi, Finset.mem_image, Finset.mem_Icc, Option.some.injEq, not_exists, not_and]
  intro p hp1 h
  have := H.hBinj p i (by have := H.hi0; omega) (by omega) hi1 hi h
  omega

theorem z_yM {i0 i : ℕ} (H : Low T C i0) (hi : i ≤ T.r) (hi1 : 1 ≤ i)
    (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1) {M : ℝ} (x : ZV T.σ) :
    (C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z x =
      aC C i0 i y0 x + bC C i0 i x * M + cC C i x * (1 / M) := by
  classical
  rw [C.assign_z_eq]
  unfold linS aC bC cC
  have hBi : some (T.B i) ∈ C.Bs := H.hB i hi1 hi
  have hnH := Bi_not_Hi H hi hi1
  -- split off B_i, then the high part
  rw [← Finset.add_sum_erase _ _ hBi]
  have hyBi : T.yM i0 i y0 M (some (T.B i)) = 1 / M := by simp [yM]
  rw [hyBi]
  rw [← Finset.sum_filter_add_sum_filter_not (C.Bs.erase (some (T.B i))) (fun o => o ∈ T.Hi i0 i)]
  have h1 : ∑ o ∈ (C.Bs.erase (some (T.B i))).filter (fun o => o ∈ T.Hi i0 i),
      (C.cz x o : ℝ) * T.yM i0 i y0 M o =
      (∑ o ∈ C.Bs.filter (fun o => o ∈ T.Hi i0 i), (C.cz x o : ℝ)) * M := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr
    · ext o; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => hnH (h ▸ h2), h1⟩, h2⟩
    · intro o ho
      have hoH := (Finset.mem_filter.mp ho).2
      have hoB : o ≠ some (T.B i) := fun h => hnH (h ▸ hoH)
      simp [yM, hoB, hoH]
  have h2 : ∑ o ∈ (C.Bs.erase (some (T.B i))).filter (fun o => ¬ o ∈ T.Hi i0 i),
      (C.cz x o : ℝ) * T.yM i0 i y0 M o =
      ∑ o ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i), (C.cz x o : ℝ) * y0 o := by
    apply Finset.sum_congr
    · ext o; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
    · intro o ho
      have := (Finset.mem_filter.mp ho).2
      simp [yM, this.1, this.2]
  rw [h1, h2]
  ring

/-- The limit factor of a passed marker j ≤ i. -/
noncomputable def lam {i0 : ℕ} (H : Low T C i0) (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1)
    (j : ℕ) : ℝ :=
  if j < i0 then (1 - (2:ℝ) ^ (-y0 (some (T.B j)))) /
      (1 - (2:ℝ) ^ (-(C.assign H.hnone y0 hy0).z (T.e (T.A j))))
  else if j = i0 then 1 / (1 - (2:ℝ) ^ (-(C.assign H.hnone y0 hy0).z (T.e (T.A j))))
  else 1

/-- The limit factor including the vanishing factor at j = i. -/
noncomputable def mu {i0 : ℕ} (H : Low T C i0) (i : ℕ) (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1)
    (j : ℕ) : ℝ := if j = i then 0 else lam H y0 hy0 j

section ColLimit

variable {i0 i : ℕ} (H : Low T C i0) (K : ColHyp C i0 i)
  (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1)

include H K

theorem col_i1 : 1 ≤ i := by have := H.hi0; have := K.hi0i; omega

/-- The value of yM on B_j. -/
theorem yM_B {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ i) (M : ℝ) :
    T.yM i0 i y0 M (some (T.B j)) = if j = i then 1 / M else if i0 ≤ j then M else y0 (some (T.B j)) := by
  have hi1 := col_i1 H K
  have hir := K.hir
  simp only [yM]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : some (T.B j) ≠ some (T.B i) := by
      intro h; exact hji (H.hBinj j i hj1 (by omega) hi1 hir (Option.some_injective _ h))
    rw [if_neg hne, if_neg hji]
    by_cases hj0 : i0 ≤ j
    · rw [if_pos (by simp only [Hi, Finset.mem_image, Finset.mem_Icc]; exact ⟨j, ⟨hj0, by omega⟩, rfl⟩),
        if_pos hj0]
    · rw [if_neg, if_neg hj0]
      simp only [Hi, Finset.mem_image, Finset.mem_Icc, Option.some.injEq, not_exists, not_and]
      intro p hp h
      have := H.hBinj p j (by have := H.hi0; omega) (by omega) hj1 (by omega) h
      omega

/-- For a low A_j (j ≤ i0) the value does not depend on M. -/
theorem z_A_low {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ i0) (M : ℝ) :
    (C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.A j)) =
      (C.assign H.hnone y0 hy0).z (T.e (T.A j)) := by
  rw [C.assign_z_eq, C.assign_z_eq]
  unfold linS
  apply Finset.sum_congr rfl
  intro o ho
  have hG := H.hgood j hj1 (by have := H.hi0r; omega)
  by_cases hon : o = none
  · subst hon; rw [yM_none y0 hy0, hy0]
  · by_cases hoP : o ∈ T.PosSet j
    · obtain ⟨p, hp1, hp2, rfl⟩ := T.mem_PosSet.mp hoP
      rw [yM_B H K y0 hp1 (by have := K.hi0i; omega), if_neg (by have := K.hi0i; omega),
        if_neg (by omega)]
    · rw [hG.1 o ho hon hoP]; simp

/-- For a high A_j (i0 < j ≤ i) the value is a + b M with b ≥ 1. -/
theorem z_A_high {j : ℕ} (hj1 : i0 < j) (hj : j ≤ i) :
    ∃ a b : ℝ, 1 ≤ b ∧ ∀ M : ℝ,
      (C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.A j)) = a + b * M := by
  classical
  have hi1 := col_i1 H K
  have hG := H.hgood j (by have := H.hi0; omega) (by have := K.hir; omega)
  refine ⟨aC C i0 i y0 (T.e (T.A j)), bC C i0 i (T.e (T.A j)), ?_, ?_⟩
  · unfold bC
    have hBj : some (T.B (j - 1)) ∈ C.Bs := H.hB (j - 1) (by have := H.hi0; omega) (by have := K.hir; omega)
    have hHj : some (T.B (j - 1)) ∈ T.Hi i0 i := by
      simp only [Hi, Finset.mem_image, Finset.mem_Icc]; exact ⟨j - 1, ⟨by omega, by omega⟩, rfl⟩
    have h1 : (1:ℝ) ≤ C.cz (T.e (T.A j)) (some (T.B (j - 1))) := by
      exact_mod_cast hG.2.2.2 (by have := H.hi0; omega)
    calc (1:ℝ) ≤ C.cz (T.e (T.A j)) (some (T.B (j - 1))) := h1
      _ ≤ ∑ o ∈ C.Bs.filter (fun o => o ∈ T.Hi i0 i), (C.cz (T.e (T.A j)) o : ℝ) :=
          Finset.single_le_sum (f := fun o => (C.cz (T.e (T.A j)) o : ℝ))
            (fun o ho => by exact_mod_cast hG.2.1 o (Finset.mem_filter.mp ho).1)
            (Finset.mem_filter.mpr ⟨hBj, hHj⟩)
  · intro M
    rw [z_yM H K.hir hi1 y0 hy0]
    have hc : cC C i (T.e (T.A j)) = 0 := by
      unfold cC
      have hBi := H.hB i hi1 K.hir
      have : some (T.B i) ∉ T.PosSet j := by
        intro h
        obtain ⟨p, hp1, hp2, hpe⟩ := T.mem_PosSet.mp h
        have := H.hBinj i p hi1 K.hir hp1 (by have := K.hir; omega) (Option.some_injective _ hpe)
        omega
      rw [hG.1 _ hBi (by simp) this]; simp
    rw [hc]; ring


theorem tendsto_frac (hy0pos : ∀ s, 1 ≤ s → s < i0 → 0 < y0 (some (T.B s)))
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ i) :
    Tendsto (fun M : ℝ =>
      (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.B j)))) /
      (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.A j)))))
      atTop (𝓝 (mu H i y0 hy0 j)) := by
  classical
  have hi1 := col_i1 H K
  have hBj := H.hB j hj1 (by have := K.hir; omega)
  have hzB : ∀ M, (C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.B j)) =
      if j = i then 1 / M else if i0 ≤ j then M else y0 (some (T.B j)) := by
    intro M; rw [z_eB H.hnone hBj, yM_B H K y0 hj1 hj]
  simp only [hzB]
  have hpos0 : ∀ j', 1 ≤ j' → j' ≤ i0 → 0 < (C.assign H.hnone y0 hy0).z (T.e (T.A j')) := by
    intro j' h1 h2
    apply good_pos H.hnone H.hB h1 (by have := H.hi0r; omega) (H.hgood j' h1 (by have := H.hi0r; omega))
    intro o ho
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    exact hy0pos q hq1 (by omega)
  have hden0 : ∀ u : ℝ, 0 < u → 1 - (2:ℝ) ^ (-u) ≠ 0 := by
    intro u hu h
    have : (2:ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  -- the denominator
  have hD : ∃ Dlim : ℝ, Dlim ≠ 0 ∧
      Tendsto (fun M : ℝ => 1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z
        (T.e (T.A j)))) atTop (𝓝 Dlim) ∧
      (j ≤ i0 → Dlim = 1 - (2:ℝ) ^ (-(C.assign H.hnone y0 hy0).z (T.e (T.A j)))) ∧
      (i0 < j → Dlim = 1) := by
    by_cases hj0 : j ≤ i0
    · refine ⟨1 - (2:ℝ) ^ (-(C.assign H.hnone y0 hy0).z (T.e (T.A j))), hden0 _ (hpos0 j hj1 hj0),
        ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
      simp only [z_A_low H K y0 hy0 hj1 hj0]
      exact tendsto_const_nhds
    · push_neg at hj0
      obtain ⟨a, b, hb, hz⟩ := z_A_high H K y0 hy0 hj0 hj
      refine ⟨1, one_ne_zero, ?_, fun h => absurd h (by omega), fun _ => rfl⟩
      simp only [hz]
      have := tendsto_pow_affine_zero (a := a) (b := b) (c := 0) (by linarith)
      have h2 : Tendsto (fun M : ℝ => 1 - (2:ℝ) ^ (-(a + b * M + 0 * (1 / M)))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub this
      simp only [zero_mul, add_zero, sub_zero] at h2
      exact h2
  obtain ⟨Dlim, hDne, hDt, hDlow, hDhigh⟩ := hD
  unfold mu lam
  by_cases hji : j = i
  · -- numerator → 0
    subst hji
    simp only [if_true]
    have hN : Tendsto (fun M : ℝ => 1 - (2:ℝ) ^ (-(1 / M))) atTop (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => (2:ℝ) ^ (-x)) :=
        (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
      have := (hc.tendsto 0).comp tendsto_inv_atTop'
      simp only [neg_zero, Real.rpow_zero, Function.comp_def] at this
      have := tendsto_const_nhds (x := (1:ℝ)) |>.sub this
      simpa using this
    have := hN.div hDt hDne
    rw [zero_div] at this
    exact this
  · simp only [hji, if_false]
    by_cases hj0 : i0 ≤ j
    · have hN : Tendsto (fun M : ℝ => 1 - (2:ℝ) ^ (-M)) atTop (𝓝 1) := by
        have := tendsto_const_nhds (x := (1:ℝ)) |>.sub tendsto_two_rpow_neg_atTop
        simpa using this
      simp only [hj0, if_true]
      have := hN.div hDt hDne
      rw [if_neg (show ¬ j < i0 by omega)]
      by_cases hjeq : j = i0
      · rw [if_pos hjeq]
        rw [hDlow (by omega)] at this
        exact this
      · rw [if_neg hjeq]
        rw [hDhigh (by omega), div_one] at this
        exact this
    · push_neg at hj0
      simp only [show ¬ i0 ≤ j by omega, if_false, if_pos hj0]
      rw [← hDlow (by omega)]
      exact tendsto_const_nhds.div hDt hDne

/-- §7, the limit identity: for every assignment y0 positive on the low B's,
  1 - 2^{-a(U_t - B_i)} = ∑_{π new} [b(E_π) = 0] 2^{-a(E_π)} ∏_{j ∈ I_π, j ≤ i} μ_j,
where μ_i = 0, μ_j = 1 for i0 < j < i, μ_{i0} = 1/(1 - 2^{-A_{i0}}), and μ_j is the fraction itself
for low j. -/
theorem limit16 (Bd : T.TransferBounds R) {t : T.Tr} (ht : T.col t = i)
    (hy0pos : ∀ s, 1 ≤ s → s < i0 → 0 < y0 (some (T.B s))) :
    1 - (2:ℝ) ^ (-aC C i0 i y0 (T.e (T.U t) - T.e (T.B i))) =
      ∑ π ∈ T.newTerms t,
        (if bC C i0 i (T.d π - T.e (T.B i)) = 0 then
          (2:ℝ) ^ (-aC C i0 i y0 (T.d π - T.e (T.B i))) else 0) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i y0 hy0 j := by
  classical
  have hi1 := col_i1 H K
  have hir := K.hir
  have heB : T.eB i = T.e (T.B i) := by unfold eB; rw [if_neg (by omega)]
  -- the identity for every M > 0
  have hid : ∀ M : ℝ, 0 < M →
      ∑ π ∈ T.newTerms t, (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z
          (T.d π - T.e (T.B i))) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i),
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.B j)))) /
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.A j)))) =
      1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z
          (T.e (T.U t) - T.e (T.B i))) := by
    intro M hM
    have hposM : ∀ j, 1 ≤ j → j ≤ i → ∀ p ∈ T.PosSet j, 0 < T.yM i0 i y0 M p := by
      intro j h1 h2 o ho
      obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
      rw [yM_B H K y0 hq1 (by omega)]
      split_ifs with ha hb
      · positivity
      · exact hM
      · exact hy0pos q hq1 (by omega)
    have hH := T.frac16_transfer Bd t (C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)) (by
      intro j hj
      rw [frac16_Den]
      have hj' : 1 ≤ j ∧ j ≤ T.col t := by simpa using hj
      rw [ht] at hj'
      exact (good_pos H.hnone H.hB hj'.1 (by omega) (H.hgood j hj'.1 (by omega)) _ _
        (hposM j hj'.1 hj'.2)).ne')
    unfold FracId.Holds FracId.lhs FracId.rhs at hH
    simp only [frac16_P, frac16_E, frac16_I, frac16_Num, frac16_Den, frac16_F, ht, heB] at hH
    exact hH
  -- limits
  have hshape := U_shape H Bd K ht
  have hbF : bC C i0 i (T.e (T.U t) - T.e (T.B i)) = 0 := by
    unfold bC
    apply Finset.sum_eq_zero
    intro o ho
    obtain ⟨hoB, hoH⟩ := Finset.mem_filter.mp ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hoH
    rw [Finset.mem_Icc] at hp
    have : C.cz (T.e (T.U t) - T.e (T.B i)) (some (T.B p)) = 0 := by
      apply hshape.1 _ hoB
      · intro h
        have := H.hBinj p i (by have := H.hi0; omega) (by omega) hi1 hir (Option.some_injective _ h)
        omega
      · intro s hs1 hs2 h
        have := H.hBinj p s (by have := H.hi0; omega) (by omega) hs1 (by have := H.hi0r; omega)
          (Option.some_injective _ h)
        omega
    rw [this]; simp
  have hLHS : Tendsto (fun M : ℝ => 1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M)
      (yM_none y0 hy0 M)).z (T.e (T.U t) - T.e (T.B i)))) atTop
      (𝓝 (1 - (2:ℝ) ^ (-aC C i0 i y0 (T.e (T.U t) - T.e (T.B i))))) := by
    simp only [z_yM H hir hi1 y0 hy0, hbF]
    exact tendsto_const_nhds.sub (tendsto_pow_affine_const _ _)
  have hRHS : Tendsto (fun M : ℝ => ∑ π ∈ T.newTerms t,
      (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.d π - T.e (T.B i))) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i),
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.B j)))) /
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.A j)))))
      atTop (𝓝 (∑ π ∈ T.newTerms t,
        (if bC C i0 i (T.d π - T.e (T.B i)) = 0 then
          (2:ℝ) ^ (-aC C i0 i y0 (T.d π - T.e (T.B i))) else 0) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i y0 hy0 j)) := by
    apply tendsto_finsetSum
    intro π hπ
    apply Tendsto.mul
    · simp only [z_yM H hir hi1 y0 hy0]
      apply tendsto_pow_affine
      -- nonnegative high coordinates of E_π
      have hgood : ∀ j, 1 ≤ j → j ≤ T.col t → T.Good C j := fun j h1 h2 =>
        H.hgood j h1 (by rw [ht] at h2; omega)
      have hts := (trunc_shape H.hnone H.hB Bd t (by rw [ht]; exact hi1) hgood).2 π hπ
      rw [ht] at hts
      unfold bC
      apply Finset.sum_nonneg
      intro o ho
      obtain ⟨hoB, hoH⟩ := Finset.mem_filter.mp ho
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hoH
      rw [Finset.mem_Icc] at hp
      have := hts.2 _ (T.mem_PosSet.mpr ⟨p, by have := H.hi0; omega, by omega, rfl⟩) hoB
      exact_mod_cast this
    · apply tendsto_finset_prod
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact tendsto_frac H K y0 hy0 hy0pos hj'.1 hj'.2
  have hev : (fun M : ℝ => ∑ π ∈ T.newTerms t,
      (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.d π - T.e (T.B i))) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i),
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.B j)))) /
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z (T.e (T.A j))))) =ᶠ[atTop]
      (fun M : ℝ => 1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yM i0 i y0 M) (yM_none y0 hy0 M)).z
        (T.e (T.U t) - T.e (T.B i)))) := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact hid M hM
  exact (tendsto_nhds_unique (hRHS.congr' hev) hLHS).symm

end ColLimit

end TruncData

end Scholz.S58
