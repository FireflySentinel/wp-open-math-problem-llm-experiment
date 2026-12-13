module

public import Mathlib
public import Scholz.S5_8.Sec7b
public import Scholz.S5_8.Balanced25

@[expose] public section

/-!
# §7, part C: the surviving terms of the limit identity

"留下的项还必须漏掉第 i0 个标记。……令全部低端变量 B_s 趋零时还会有严格正的项，而左边趋零。
……空的低端前缀也由同一理由排除。"

Instead of a second limit we use explicit bounds at B_s = δ (all low s): the left side is at most
δ ∑ h_s, while a term with empty low prefix, or passing i0, is bounded below independently of δ.
-/

open Finset

namespace Scholz.S58

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- The low unit columns B_1, …, B_{i0-1}. -/
def LowS (T : TruncData) (i0 : ℕ) : Finset (Option T.σ) :=
  (Icc 1 (i0 - 1)).image (fun s => some (T.B s))

/-- The assignment with all low B's equal to δ and everything else 1. -/
noncomputable def yδ (T : TruncData) (i0 : ℕ) (δ : ℝ) : Option T.σ → ℝ :=
  fun o => if o ∈ T.LowS i0 then δ else 1

theorem yδ_none (i0 : ℕ) (δ : ℝ) : T.yδ i0 δ none = 1 := by
  simp [yδ, LowS]

theorem yδ_low {i0 : ℕ} (δ : ℝ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < i0) :
    T.yδ i0 δ (some (T.B s)) = δ := by
  have hm : some (T.B s) ∈ T.LowS i0 :=
    Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, rfl⟩
  simp only [yδ]
  rw [if_pos hm]

theorem yδ_bounds {i0 : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (o : Option T.σ) :
    0 < T.yδ i0 δ o ∧ T.yδ i0 δ o ≤ 1 := by
  simp only [yδ]; split_ifs <;> constructor <;> linarith

/-- 2^{-a} ≥ 2^{-∑ |coefficients|} for values in (0,1]. -/
theorem aC_le_abs (i0 i : ℕ) {y : Option T.σ → ℝ} (hy : ∀ o, 0 < y o ∧ y o ≤ 1) (x : ZV T.σ) :
    aC C i0 i y x ≤ ∑ o ∈ C.Bs, |(C.cz x o : ℝ)| := by
  unfold aC
  calc ∑ o ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i), (C.cz x o : ℝ) * y o
      ≤ ∑ o ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i), |(C.cz x o : ℝ)| := by
        apply Finset.sum_le_sum
        intro o _
        calc (C.cz x o : ℝ) * y o ≤ |(C.cz x o : ℝ)| * y o :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hy o).1.le
          _ ≤ |(C.cz x o : ℝ)| * 1 := mul_le_mul_of_nonneg_left (hy o).2 (abs_nonneg _)
          _ = _ := mul_one _
    _ ≤ ∑ o ∈ C.Bs, |(C.cz x o : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)

/-- Bernoulli: 1 - x^n ≤ n (1 - x) for 0 ≤ x ≤ 1. -/
theorem one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) : 1 - x ^ n ≤ n * (1 - x) := by
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ x - 1 by linarith) n
  simp only [add_sub_cancel] at this
  linarith

/-- Every term passing some low marker j passes 1 (prefix property). -/
theorem pass_one {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R) {π : T.Term}
    (hπ : π ∈ T.pres (T.en T.r)) : ∀ j, 1 ≤ j → j ≤ i0 → j ∈ T.I π → 1 ∈ T.I π := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj hjI
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; exact hjI
    · exact ih h0 (by omega) (prefix_step H.hnone H.hB H.hBinj Bd H.hgood h0
        (by have := H.hi0r; omega) (H.hlow j h0 (by omega)) hπ hjI)

theorem newTerms_final {π : T.Term} {t : T.Tr} (hπ : π ∈ T.newTerms t) : π ∈ T.pres (T.en T.r) := by
  apply T.pres_final t
  unfold newTerms at hπ; split_ifs at hπ
  · exact hπ
  · exact (Finset.mem_sdiff.mp hπ).1

/-- The product of the low fractions up to i0 - 1, divided by 1 - 2^{-A_{i0}}, is at least
1/∏ k_s (for the assignment yδ). -/
theorem pass_i0_lower {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / ∏ s ∈ Icc 1 (i0 - 1), kk C s ≤
      (∏ j ∈ Icc 1 (i0 - 1), (1 - (2:ℝ) ^ (-T.yδ i0 δ (some (T.B j)))) /
        (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yδ i0 δ) (yδ_none i0 δ)).z (T.e (T.A j))))) *
      (1 / (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yδ i0 δ) (yδ_none i0 δ)).z (T.e (T.A i0))))) := by
  classical
  obtain ⟨hbox1, _⟩ := box20 H Bd hA1R hA1
  set A := C.assign H.hnone (T.yδ i0 δ) (yδ_none i0 δ) with hA
  set D : ℕ → ℝ := fun j => (2:ℝ) ^ (-A.z (T.e (T.A j))) with hD
  set X : ℕ → ℝ := fun j => (2:ℝ) ^ (-T.yδ i0 δ (some (T.B j))) with hX
  have hlt1 : ∀ u : ℝ, 0 < u → 0 < 1 - (2:ℝ) ^ (-u) := by
    intro u hu
    have : (2:ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hyδ : ∀ s, 1 ≤ s → s < i0 → T.yδ i0 δ (some (T.B s)) = δ := fun s h1 h2 => yδ_low δ h1 h2
  have hAj : ∀ j, 1 ≤ j → j ≤ i0 → 0 < A.z (T.e (T.A j)) := by
    intro j h1 h2
    apply good_pos H.hnone H.hB h1 (by have := H.hi0r; omega) (H.hgood j h1 (by have := H.hi0r; omega))
    intro o ho
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    rw [hyδ q hq1 (by omega)]; exact hδ0
  have hDne : ∀ j, 1 ≤ j → j ≤ i0 - 1 + 1 → 1 - D j ≠ 0 := by
    intro j h1 h2
    have h3 : j ≤ i0 := by have := H.hi0; omega
    exact (hlt1 _ (hAj j h1 h3)).ne'
  have hXne : ∀ j, 1 ≤ j → j ≤ i0 - 1 → 1 - X j ≠ 0 := by
    intro j h1 h2
    show 1 - (2:ℝ) ^ (-T.yδ i0 δ (some (T.B j))) ≠ 0
    rw [hyδ j h1 (by omega)]; exact (hlt1 δ hδ0).ne'
  have htel := telescope19 D X (i0 - 1) hDne hXne
  have hi0 : i0 - 1 + 1 = i0 := by have := H.hi0; omega
  rw [hi0] at htel
  -- the factors (1 - D_{s+1}) / (1 - X_s) are at most k_s
  have hfac : ∀ s ∈ Icc 1 (i0 - 1), (1 - D (s + 1)) / (1 - X s) ≤ kk C s := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    obtain ⟨n, _, hn, _⟩ := hbox1 s hs'.1 (by omega)
    have hDs : D (s + 1) = X s ^ n := by
      simp only [hD, hX]
      rw [zA_low H _ (yδ_none i0 δ) hs'.1 (by omega), hyδ s hs'.1 (by omega), hn,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [hDs, hn, div_le_iff₀]
    · exact one_sub_pow_le (by positivity) n
    · show 0 < 1 - (2:ℝ) ^ (-T.yδ i0 δ (some (T.B s)))
      rw [hyδ s hs'.1 (by omega)]; exact hlt1 δ hδ0
  have hfacpos : ∀ s ∈ Icc 1 (i0 - 1), 0 < (1 - D (s + 1)) / (1 - X s) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    apply div_pos
    · exact hlt1 _ (hAj (s + 1) (by omega) (by omega))
    · show 0 < 1 - (2:ℝ) ^ (-T.yδ i0 δ (some (T.B s)))
      rw [hyδ s hs'.1 (by omega)]; exact hlt1 δ hδ0
  have hQle : ∏ s ∈ Icc 1 (i0 - 1), (1 - D (s + 1)) / (1 - X s) ≤ ∏ s ∈ Icc 1 (i0 - 1), kk C s :=
    Finset.prod_le_prod₀ (fun s hs => (hfacpos s hs).le) hfac
  have hQpos : 0 < ∏ s ∈ Icc 1 (i0 - 1), (1 - D (s + 1)) / (1 - X s) := Finset.prod_pos hfacpos
  have hD1 : 0 < 1 - D 1 := hlt1 _ (hAj 1 le_rfl H.hi0)
  have hD1le : 1 - D 1 ≤ 1 := by
    have : 0 < D 1 := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hDi0 : 0 < 1 - D i0 := hlt1 _ (hAj i0 H.hi0 le_rfl)
  -- the product P equals (1 - D i0) / ((1 - D 1) Q)
  set P := ∏ j ∈ Icc 1 (i0 - 1), (1 - X j) / (1 - D j)
  set Q := ∏ s ∈ Icc 1 (i0 - 1), (1 - D (s + 1)) / (1 - X s)
  have hD1Q : (1 - D 1) * Q ≠ 0 := (mul_pos hD1 hQpos).ne'
  have hP : P = (1 - D i0) / ((1 - D 1) * Q) := by
    rw [← htel]; field_simp
  have hPQ : P * (1 / (1 - D i0)) = 1 / ((1 - D 1) * Q) := by
    rw [hP]; field_simp
  rw [hPQ]
  apply one_div_le_one_div_of_le (mul_pos hD1 hQpos)
  calc (1 - D 1) * Q ≤ 1 * Q := mul_le_mul_of_nonneg_right hD1le hQpos.le
    _ = Q := one_mul _
    _ ≤ _ := hQle

theorem lam_nonneg {i0 : ℕ} (H : Low T C i0) (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1)
    (hy0pos : ∀ s, 1 ≤ s → s < i0 → 0 < y0 (some (T.B s))) {j : ℕ} (hj1 : 1 ≤ j) :
    0 ≤ lam H y0 hy0 j := by
  have hlt1 : ∀ u : ℝ, 0 < u → 0 < 1 - (2:ℝ) ^ (-u) := by
    intro u hu
    have : (2:ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hAj : ∀ j', 1 ≤ j' → j' ≤ i0 → 0 < (C.assign H.hnone y0 hy0).z (T.e (T.A j')) := by
    intro j' h1 h2
    apply good_pos H.hnone H.hB h1 (by have := H.hi0r; omega) (H.hgood j' h1 (by have := H.hi0r; omega))
    intro o ho
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    exact hy0pos q hq1 (by omega)
  unfold lam
  split_ifs with h1 h2
  · exact (div_pos (hlt1 _ (hy0pos j hj1 h1)) (hlt1 _ (hAj j hj1 h1.le))).le
  · exact (div_pos one_pos (hlt1 _ (hAj j hj1 h2.le))).le
  · norm_num

theorem mu_nonneg {i0 : ℕ} (H : Low T C i0) (i : ℕ) (y0 : Option T.σ → ℝ) (hy0 : y0 none = 1)
    (hy0pos : ∀ s, 1 ≤ s → s < i0 → 0 < y0 (some (T.B s))) {j : ℕ} (hj1 : 1 ≤ j) :
    0 ≤ mu H i y0 hy0 j := by
  unfold mu; split_ifs
  · exact le_refl _
  · exact lam_nonneg H y0 hy0 hy0pos hj1

/-- §7: the surviving terms of the limit identity pass B_1 and do not pass B_{i0}. -/
theorem survivors {i0 i : ℕ} (H : Low T C i0) (K : ColHyp C i0 i) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1)) {t : T.Tr} (ht : T.col t = i)
    {π : T.Term} (hπ : π ∈ T.newTerms t) (hb : bC C i0 i (T.d π - T.e (T.B i)) = 0)
    (hiI : i ∉ T.I π) : 1 < i0 ∧ 1 ∈ T.I π ∧ i0 ∉ T.I π := by
  classical
  have hi1 := col_i1 H K
  have hir := K.hir
  have hπfin := newTerms_final hπ
  set SE : ℝ := ∑ o ∈ C.Bs, |(C.cz (T.d π - T.e (T.B i)) o : ℝ)| with hSE
  set SF : ℝ := ∑ o ∈ C.Bs, |(C.cz (T.e (T.U t) - T.e (T.B i)) o : ℝ)| with hSF
  have hSF0 : 0 ≤ SF := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set Kp : ℝ := ∏ s ∈ Icc 1 (i0 - 1), kk C s with hKp
  have hKp1 : 1 ≤ Kp := by
    have h1 : ∀ s ∈ Icc 1 (i0 - 1), 1 ≤ kk C s := by
      intro s hs
      have hs' := Finset.mem_Icc.mp hs
      have := (H.hgood (s + 1) (by omega) (by have := H.hi0r; omega)).2.2.2 (by omega)
      simp only [Nat.add_sub_cancel] at this
      unfold kk; exact_mod_cast this
    calc (1:ℝ) = ∏ _s ∈ Icc 1 (i0 - 1), (1:ℝ) := by simp
      _ ≤ Kp := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h1
  set L0 : ℝ := (2:ℝ) ^ (-SE) / Kp with hL0
  have hL0pos : 0 < L0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith)
  -- the term for an assignment yδ
  have hterm_le : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (2:ℝ) ^ (-aC C i0 i (T.yδ i0 δ) (T.d π - T.e (T.B i))) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i (T.yδ i0 δ) (yδ_none i0 δ) j ≤ δ * SF := by
    intro δ hδ0 hδ1
    have hpos : ∀ s, 1 ≤ s → s < i0 → 0 < T.yδ i0 δ (some (T.B s)) := by
      intro s h1 h2; rw [yδ_low δ h1 h2]; exact hδ0
    have hlim := limit16 H K (T.yδ i0 δ) (yδ_none i0 δ) Bd ht hpos
    have hnn : ∀ π' ∈ T.newTerms t, 0 ≤ (if bC C i0 i (T.d π' - T.e (T.B i)) = 0 then
        (2:ℝ) ^ (-aC C i0 i (T.yδ i0 δ) (T.d π' - T.e (T.B i))) else 0) *
        ∏ j ∈ (T.I π').filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i (T.yδ i0 δ) (yδ_none i0 δ) j := by
      intro π' _
      apply mul_nonneg
      · split_ifs
        · exact (Real.rpow_pos_of_pos (by norm_num) _).le
        · exact le_refl _
      · apply Finset.prod_nonneg
        intro j hj
        exact mu_nonneg H i _ _ hpos (Finset.mem_filter.mp hj).2.1
    have h1 := Finset.single_le_sum hnn hπ
    rw [← hlim, if_pos hb] at h1
    -- the left side
    have hshape := U_shape H Bd K ht
    have haF0 : 0 ≤ aC C i0 i (T.yδ i0 δ) (T.e (T.U t) - T.e (T.B i)) := by
      unfold aC
      apply Finset.sum_nonneg
      intro o ho
      exact mul_nonneg (by exact_mod_cast hshape.2.1 o (Finset.mem_filter.mp ho).1)
        (yδ_bounds hδ0 hδ1 o).1.le
    have haF : aC C i0 i (T.yδ i0 δ) (T.e (T.U t) - T.e (T.B i)) ≤ δ * SF := by
      unfold aC
      rw [hSF, Finset.mul_sum]
      calc ∑ o ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i),
            (C.cz (T.e (T.U t) - T.e (T.B i)) o : ℝ) * T.yδ i0 δ o
          ≤ ∑ o ∈ C.Bs.filter (fun o => o ≠ some (T.B i) ∧ o ∉ T.Hi i0 i),
            δ * |(C.cz (T.e (T.U t) - T.e (T.B i)) o : ℝ)| := by
            apply Finset.sum_le_sum
            intro o ho
            obtain ⟨hoB, hoBi, _⟩ := Finset.mem_filter.mp ho
            by_cases hlow : ∃ s, 1 ≤ s ∧ s < i0 ∧ o = some (T.B s)
            · obtain ⟨s, hs1, hs2, rfl⟩ := hlow
              rw [yδ_low δ hs1 hs2, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_abs_self _) hδ0.le
            · push_neg at hlow
              rw [hshape.1 o hoB hoBi (fun s h1 h2 h => hlow s h1 h2 h)]
              simp only [Rat.cast_zero, zero_mul, abs_zero, mul_zero, le_refl]
        _ ≤ ∑ o ∈ C.Bs, δ * |(C.cz (T.e (T.U t) - T.e (T.B i)) o : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg hδ0.le (abs_nonneg _))
    have hLHS := one_sub_two_rpow_neg_le haF0
    linarith
  -- the lower bound in the two bad cases
  have hbad : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (i0 ∈ T.I π ∨ (∀ j, 1 ≤ j → j ≤ i0 → j ∉ T.I π)) →
      L0 ≤ (2:ℝ) ^ (-aC C i0 i (T.yδ i0 δ) (T.d π - T.e (T.B i))) *
        ∏ j ∈ (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i), mu H i (T.yδ i0 δ) (yδ_none i0 δ) j := by
    intro δ hδ0 hδ1 hcase
    have hpos : ∀ s, 1 ≤ s → s < i0 → 0 < T.yδ i0 δ (some (T.B s)) := by
      intro s h1 h2; rw [yδ_low δ h1 h2]; exact hδ0
    have h2E : (2:ℝ) ^ (-SE) ≤ (2:ℝ) ^ (-aC C i0 i (T.yδ i0 δ) (T.d π - T.e (T.B i))) :=
      (two_rpow_le_two_rpow_iff).mpr (by
        have := aC_le_abs (C := C) i0 i (y := T.yδ i0 δ) (yδ_bounds (T := T) (i0 := i0) hδ0 hδ1)
          (T.d π - T.e (T.B i))
        linarith)
    -- split the product at i0
    set I' := (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i) with hI'
    have hsplit := Finset.prod_filter_mul_prod_filter_not I' (fun j => j ≤ i0)
      (fun j => mu H i (T.yδ i0 δ) (yδ_none i0 δ) j)
    have hhigh : ∏ j ∈ I'.filter (fun j => ¬ j ≤ i0), mu H i (T.yδ i0 δ) (yδ_none i0 δ) j = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjI := (Finset.mem_filter.mp hj'.1)
      have hji : j ≠ i := fun h => hiI (h ▸ hjI.1)
      unfold mu lam
      rw [if_neg hji, if_neg (by omega), if_neg (by omega)]
    rw [← hsplit, hhigh, mul_one]
    rcases hcase with hB | hA
    · -- passing i0
      have hall : ∀ j, 1 ≤ j → j ≤ i0 → j ∈ T.I π := pass_all_low H Bd hπfin hB
      have hi0i : i0 < i := by
        rcases lt_or_eq_of_le K.hi0i with h | h
        · exact h
        · exact absurd (h ▸ hB) hiI
      have hlowset : I'.filter (fun j => j ≤ i0) = Icc 1 i0 := by
        ext j; simp only [hI', Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨_, h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨hall j h1 h3, h1, by omega⟩, h3⟩
      rw [hlowset]
      have hIcc : Icc 1 i0 = insert i0 (Icc 1 (i0 - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; constructor
        · intro h; by_cases hj : j = i0
          · exact Or.inl hj
          · exact Or.inr ⟨h.1, by omega⟩
        · rintro (h | h)
          · subst h; exact ⟨H.hi0, le_rfl⟩
          · exact ⟨h.1, by omega⟩
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
      have hmu_low : ∀ j ∈ Icc 1 (i0 - 1), mu H i (T.yδ i0 δ) (yδ_none i0 δ) j =
          (1 - (2:ℝ) ^ (-T.yδ i0 δ (some (T.B j)))) /
          (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yδ i0 δ) (yδ_none i0 δ)).z (T.e (T.A j)))) := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        unfold mu lam; rw [if_neg (by omega), if_pos (by omega)]
      have hmu_i0 : mu H i (T.yδ i0 δ) (yδ_none i0 δ) i0 =
          1 / (1 - (2:ℝ) ^ (-(C.assign H.hnone (T.yδ i0 δ) (yδ_none i0 δ)).z (T.e (T.A i0)))) := by
        unfold mu lam; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      rw [Finset.prod_congr rfl hmu_low, hmu_i0]
      have hlow := pass_i0_lower H Bd hA1R hA1 hδ0 hδ1
      calc L0 = (2:ℝ) ^ (-SE) * (1 / Kp) := by rw [hL0]; ring
        _ ≤ _ := mul_le_mul h2E hlow (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = _ := by ring
    · -- no low marker and not i0
      have hlowset : I'.filter (fun j => j ≤ i0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hji0
        have hj' := Finset.mem_filter.mp hj
        exact hA j hj'.2.1 hji0 hj'.1
      rw [hlowset, Finset.prod_empty, mul_one]
      calc L0 = (2:ℝ) ^ (-SE) / Kp := rfl
        _ ≤ (2:ℝ) ^ (-SE) := div_le_self (Real.rpow_pos_of_pos (by norm_num) _).le hKp1
        _ ≤ _ := h2E
  -- conclude
  by_contra hgoal
  have hcase : i0 ∈ T.I π ∨ (∀ j, 1 ≤ j → j ≤ i0 → j ∉ T.I π) := by
    by_cases hB : i0 ∈ T.I π
    · exact Or.inl hB
    · right
      intro j hj1 hj hjI
      have h1 := pass_one H Bd hπfin j hj1 hj hjI
      apply hgoal
      refine ⟨?_, h1, hB⟩
      by_contra hle; push_neg at hle
      have : i0 = 1 := by have := H.hi0; omega
      exact hB (this ▸ h1)
  set δ : ℝ := min 1 (L0 / (2 * (SF + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hL0pos (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ L0 / (2 * (SF + 1)) := min_le_right _ _
  have h1 := hbad δ hδ0 hδ1 hcase
  have h2 := hterm_le δ hδ0 hδ1
  have h3 : δ * SF < L0 := by
    have : δ * SF ≤ L0 / (2 * (SF + 1)) * SF := mul_le_mul_of_nonneg_right hδ2 hSF0
    have h4 : L0 / (2 * (SF + 1)) * SF < L0 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  linarith

end TruncData

end Scholz.S58
