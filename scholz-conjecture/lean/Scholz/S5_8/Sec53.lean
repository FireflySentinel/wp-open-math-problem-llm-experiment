module

public import Mathlib
public import Scholz.S5_8.Sec52b

@[expose] public section

/-!
# §5.3 of COUNTEREXAMPLE.md: the order of passing the markers

"对于任何低端 j，路径若经过长串 j+1 就必须经过 j。在整个等式中单独令 B_j 趋于零。因
A_{j+1} = k_j B_j，上面的分式会有正极点，只有同项的分子 1 − 2^{−B_j} 能消去它。……左端有界，
每项为正，故不能漏掉 j。于是每项在前 i_0 个标记上只取前缀。"

We use (15) at the last truncation en r (every term is present there). A transition j is
MainOnly if A_{j+1} = k_j B_j exactly (no constant and no other B in its coordinates).
-/

open Finset

namespace Scholz.S58

/-- 1 - 2^{-x} ≤ x for x ≥ 0. -/
theorem one_sub_two_rpow_neg_le {x : ℝ} (hx : 0 ≤ x) : 1 - (2:ℝ) ^ (-x) ≤ x := by
  have h1 : (2:ℝ) ^ (-x) = Real.exp (-x * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have h2 := Real.add_one_le_exp (-x * Real.log 2)
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [h1]
  nlinarith

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

variable (C) in
/-- A_{j+1} = k_j B_j exactly. -/
def MainOnly (j : ℕ) : Prop :=
  ∀ o ∈ C.Bs, o ≠ some (T.B j) → C.cz (T.e (T.A (j + 1))) o = 0

/-- The assignment with B_j = t and every other unit column equal to 1. -/
noncomputable def yPole (j : ℕ) (t : ℝ) : Option T.σ → ℝ :=
  Function.update (fun _ => 1) (some (T.B j)) t

theorem yPole_none (j : ℕ) (t : ℝ) : yPole (T := T) j t none = 1 := by
  simp [yPole, Function.update_of_ne (show (none : Option T.σ) ≠ some (T.B j) by simp)]

/-- §5.3: for a low j (A_{j+1} = k_j B_j), every term passing j+1 passes j. -/
theorem prefix_step (hnone : none ∈ C.Bs) (hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs)
    (hBinj : ∀ p q, 1 ≤ p → p ≤ T.r → 1 ≤ q → q ≤ T.r → T.B p = T.B q → p = q)
    (Bd : T.TransferBounds R) (hgood : ∀ j, 1 ≤ j → j ≤ T.r + 1 → T.Good C j)
    {j : ℕ} (hj1 : 1 ≤ j) (hjr : j + 1 ≤ T.r) (hmain : MainOnly C j)
    {π : T.Term} (hπ : π ∈ T.pres (T.en T.r)) (hj1I : j + 1 ∈ T.I π) : j ∈ T.I π := by
  classical
  by_contra hjI
  set M : ℝ := ∑ o ∈ C.Bs, |(C.cz (T.d π) o : ℝ)| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  set k : ℝ := (C.cz (T.e (T.A (j + 1))) (some (T.B j)) : ℝ) with hk
  have hk1 : 1 ≤ k := by
    have := (hgood (j + 1) (by omega) (by omega)).2.2.2 (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [hk]; exact_mod_cast this
  set t : ℝ := min (1 / 2) ((2:ℝ) ^ (-M) * (1 / 2) ^ (T.r + 2) / k) with ht
  have htpos : 0 < t := by
    apply lt_min (by norm_num)
    apply div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ (2:ℝ) ^ (-M) * (1 / 2) ^ (T.r + 2) / k := min_le_right _ _
  set y := yPole (T := T) j t with hy
  have hy0 : y none = 1 := yPole_none j t
  set A := C.assign hnone y hy0 with hA
  -- values on the B's
  have hyB : ∀ p, 1 ≤ p → p ≤ T.r → y (some (T.B p)) = if p = j then t else 1 := by
    intro p hp1 hp2
    simp only [hy, yPole]
    split_ifs with hpj
    · subst hpj; simp
    · rw [Function.update_of_ne]
      intro h
      exact hpj (hBinj p j hp1 hp2 hj1 (by omega) (Option.some_injective _ h))
  have hzB : ∀ p, 1 ≤ p → p ≤ T.r → A.z (T.e (T.B p)) = if p = j then t else 1 := by
    intro p hp1 hp2
    rw [hA, z_eB hnone (hB p hp1 hp2) y hy0, hyB p hp1 hp2]
  have hypos : ∀ p ∈ T.PosSet (T.r + 1), 0 < y p := by
    intro o ho
    obtain ⟨p, hp1, hp2, rfl⟩ := T.mem_PosSet.mp ho
    rw [hyB p hp1 (by omega)]
    split_ifs <;> linarith
  have hzA : ∀ p, 1 ≤ p → p ≤ T.r + 1 → 0 < A.z (T.e (T.A p)) := by
    intro p hp1 hp2
    apply good_pos hnone hB hp1 hp2 (hgood p hp1 hp2) y hy0
    intro o ho
    apply hypos
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    exact T.mem_PosSet.mpr ⟨q, hq1, by omega, rfl⟩
  -- A_{j+1} = k t
  have hzAj : A.z (T.e (T.A (j + 1))) = k * t := by
    rw [hA, C.assign_z_eq hnone y hy0]
    unfold linS
    rw [Finset.sum_eq_single (some (T.B j))]
    · rw [hyB j hj1 (by omega), if_pos rfl]
    · intro o ho hne
      rw [hmain o ho hne]; simp
    · intro h; exact absurd (hB j hj1 (by omega)) h
  -- (15) at en r under A
  have hcol : T.col (T.en T.r) = T.r := T.col_en T.r le_rfl
  have hH := T.frac15_transfer Bd (T.en T.r) A (by
    intro p hp
    rw [frac15_Den]
    have hp' : 1 ≤ p ∧ p ≤ T.col (T.en T.r) := by simpa using hp
    rw [hcol] at hp'
    exact (hzA p hp'.1 (by omega)).ne')
  unfold FracId.Holds FracId.lhs FracId.rhs at hH
  simp only [frac15_P, frac15_E, frac15_I, frac15_Num, frac15_Den, frac15_F, hcol] at hH
  have hIf : ∀ π', (T.I π').filter (fun p => 1 ≤ p ∧ p ≤ T.r) = T.I π' := by
    intro π'
    apply Finset.filter_true_of_mem
    intro p hp
    have := T.I_sub π' hp
    simpa using this
  simp only [hIf] at hH
  -- every term is positive
  have hfr : ∀ π', ∀ p ∈ T.I π', 0 < (1 - (2:ℝ) ^ (-A.z (T.e (T.B p)))) /
      (1 - (2:ℝ) ^ (-A.z (T.e (T.A p)))) := by
    intro π' p hp
    have hp' := Finset.mem_Icc.mp (T.I_sub π' hp)
    apply frac_pos
    · rw [hzB p hp'.1 hp'.2]; split_ifs <;> linarith
    · exact hzA p hp'.1 (by omega)
  have hterm : ∀ π' ∈ T.pres (T.en T.r), 0 ≤ (2:ℝ) ^ (-A.z (T.d π')) *
      ∏ p ∈ T.I π', (1 - (2:ℝ) ^ (-A.z (T.e (T.B p)))) / (1 - (2:ℝ) ^ (-A.z (T.e (T.A p)))) :=
    fun π' _ => (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Finset.prod_pos (fun p hp => hfr π' p hp))).le
  have hle := Finset.single_le_sum hterm hπ
  rw [hH] at hle
  have hlt1 : (2:ℝ) ^ (-A.z (T.d π)) *
      ∏ p ∈ T.I π, (1 - (2:ℝ) ^ (-A.z (T.e (T.B p)))) / (1 - (2:ℝ) ^ (-A.z (T.e (T.A p)))) < 1 := by
    have : 0 < (2:ℝ) ^ (-A.z (T.e (T.U (T.en T.r)))) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  -- lower bound for the bad term
  have hdz : A.z (T.d π) ≤ M := by
    rw [hA, C.assign_z_eq hnone y hy0]
    unfold linS
    apply Finset.sum_le_sum
    intro o _
    have hyo : 0 ≤ y o ∧ y o ≤ 1 := by
      simp only [hy, yPole]
      rw [Function.update_apply]
      split_ifs <;> constructor <;> linarith
    calc (C.cz (T.d π) o : ℝ) * y o ≤ |(C.cz (T.d π) o : ℝ)| * y o :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hyo.1
      _ ≤ |(C.cz (T.d π) o : ℝ)| * 1 := mul_le_mul_of_nonneg_left hyo.2 (abs_nonneg _)
      _ = _ := mul_one _
  have h2d : (2:ℝ) ^ (-M) ≤ (2:ℝ) ^ (-A.z (T.d π)) :=
    (two_rpow_le_two_rpow_iff).mpr (by linarith)
  have hsplit := Finset.mul_prod_erase (T.I π)
    (fun p => (1 - (2:ℝ) ^ (-A.z (T.e (T.B p)))) / (1 - (2:ℝ) ^ (-A.z (T.e (T.A p))))) hj1I
  have hbig : (1 / 2) / (k * t) ≤ (1 - (2:ℝ) ^ (-A.z (T.e (T.B (j + 1))))) /
      (1 - (2:ℝ) ^ (-A.z (T.e (T.A (j + 1))))) := by
    rw [hzB (j + 1) (by omega) hjr, if_neg (by omega), hzAj]
    have hkt : 0 < k * t := by positivity
    have hden : 0 < 1 - (2:ℝ) ^ (-(k * t)) := by
      have := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (show -(k * t) < 0 by linarith)
      linarith
    have hnum : (1:ℝ) - (2:ℝ) ^ (-1:ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    rw [hnum]
    apply div_le_div_of_nonneg_left (by norm_num) hden (one_sub_two_rpow_neg_le hkt.le)
  have hrest : ((1:ℝ) / 2) ^ T.r ≤ ∏ p ∈ (T.I π).erase (j + 1),
      (1 - (2:ℝ) ^ (-A.z (T.e (T.B p)))) / (1 - (2:ℝ) ^ (-A.z (T.e (T.A p)))) := by
    have hcard : ((T.I π).erase (j + 1)).card ≤ T.r := by
      have := Finset.card_le_card (T.I_sub π)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact (Finset.card_erase_le).trans this
    calc ((1:ℝ) / 2) ^ T.r ≤ ((1:ℝ) / 2) ^ ((T.I π).erase (j + 1)).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ = ∏ _p ∈ (T.I π).erase (j + 1), (1:ℝ) / 2 := by rw [Finset.prod_const]
      _ ≤ _ := by
          apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
          intro p hp
          have hpI := Finset.mem_of_mem_erase hp
          have hp' := Finset.mem_Icc.mp (T.I_sub π hpI)
          have hpj : p ≠ j := fun h => hjI (h ▸ hpI)
          apply frac_ge_half
          · rw [hzB p hp'.1 hp'.2, if_neg hpj]
          · exact hzA p hp'.1 (by omega)
  have hprod : (1 / 2) / (k * t) * ((1:ℝ) / 2) ^ T.r ≤
      ∏ p ∈ T.I π, (1 - (2:ℝ) ^ (-A.z (T.e (T.B p)))) / (1 - (2:ℝ) ^ (-A.z (T.e (T.A p)))) := by
    rw [← hsplit]
    apply mul_le_mul hbig hrest (by positivity)
    exact (hfr π (j + 1) hj1I).le
  have hfinal : 1 ≤ (2:ℝ) ^ (-M) * ((1 / 2) / (k * t) * ((1:ℝ) / 2) ^ T.r) := by
    have hkt : 0 < k * t := by positivity
    have hkt2 : k * t ≤ (2:ℝ) ^ (-M) * (1 / 2) ^ (T.r + 2) := by
      have := mul_le_mul_of_nonneg_left ht2 (by linarith : (0:ℝ) ≤ k)
      rw [mul_div_cancel₀ _ (by linarith)] at this
      linarith
    have key : (2:ℝ) ^ (-M) * ((1 / 2) / (k * t) * ((1:ℝ) / 2) ^ T.r) =
        ((2:ℝ) ^ (-M) * (1 / 2) ^ (T.r + 2)) * 2 / (k * t) := by ring
    rw [key, le_div_iff₀ hkt]
    linarith
  have := mul_le_mul h2d hprod (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le
  linarith

/-- The standing hypotheses of §5.3: a coordinate system containing 𝟏 and the B's, (17), and
the low transitions j < i0 with A_{j+1} = k_j B_j. -/
structure Low (T : TruncData) (C : Coords T.val R) (i0 : ℕ) : Prop where
  hnone : none ∈ C.Bs
  hB : ∀ p, 1 ≤ p → p ≤ T.r → some (T.B p) ∈ C.Bs
  hBinj : ∀ p q, 1 ≤ p → p ≤ T.r → 1 ≤ q → q ≤ T.r → T.B p = T.B q → p = q
  hgood : ∀ j, 1 ≤ j → j ≤ T.r + 1 → T.Good C j
  hi0 : 1 ≤ i0
  hi0r : i0 ≤ T.r
  hlow : ∀ j, 1 ≤ j → j < i0 → MainOnly C j

/-- Every term passing i0 passes all of 1, …, i0. -/
theorem pass_all_low {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    {π : T.Term} (hπ : π ∈ T.pres (T.en T.r)) (hi0I : i0 ∈ T.I π) :
    ∀ j, 1 ≤ j → j ≤ i0 → j ∈ T.I π := by
  intro j hj1 hj2
  induction hd : i0 - j generalizing j with
  | zero => have : j = i0 := by omega
            subst this; exact hi0I
  | succ m ih =>
    have hj1I := ih (j + 1) (by omega) (by omega) (by omega)
    exact prefix_step H.hnone H.hB H.hBinj Bd H.hgood hj1 (by have := H.hi0r; omega)
      (H.hlow j hj1 (by omega)) hπ hj1I

/-- The truncation before the first high long string. -/
def t0 (T : TruncData) (i0 : ℕ) : T.Tr := T.en (i0 - 1)

theorem col_t0 {i0 : ℕ} (H : Low T C i0) : T.col (T.t0 i0) = i0 - 1 :=
  T.col_en _ (by have := H.hi0r; omega)

/-- §5.3: the terms of 𝓛 pass every low marker. -/
theorem t0_pass {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R) {π : T.Term}
    (hπ : π ∈ T.pres (T.t0 i0)) : ∀ j, 1 ≤ j → j ≤ i0 → j ∈ T.I π := by
  apply pass_all_low H Bd (T.pres_final _ hπ)
  apply T.pass_later _ π hπ
  · rw [col_t0 H]; have := H.hi0; omega
  · exact H.hi0r

/-- (19) before the substitution: under every assignment positive on B_1, …, B_{i0-1},
  ∑_{π ∈ 𝓛} 2^{-d_π} ∏_{j < i0} (1 - 2^{-B_j}) / (1 - 2^{-A_j}) = 1 - 2^{-A_{i0}}. -/
theorem eq19_raw {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (y : Option T.σ → ℝ) (hy : y none = 1) (hpos : ∀ p ∈ T.PosSet i0, 0 < y p) :
    (∑ π ∈ T.pres (T.t0 i0), (2:ℝ) ^ (-(C.assign H.hnone y hy).z (T.d π))) *
      ∏ j ∈ Icc 1 (i0 - 1), (1 - (2:ℝ) ^ (-(C.assign H.hnone y hy).z (T.e (T.B j)))) /
        (1 - (2:ℝ) ^ (-(C.assign H.hnone y hy).z (T.e (T.A j)))) =
      1 - (2:ℝ) ^ (-(C.assign H.hnone y hy).z (T.e (T.A i0))) := by
  classical
  have hcol := col_t0 H
  have hU : T.U (T.t0 i0) = T.A i0 := by
    have := T.U_en (i0 - 1) (by have := H.hi0r; omega)
    rw [show i0 - 1 + 1 = i0 by have := H.hi0; omega] at this
    exact this
  have hH := T.frac15_transfer Bd (T.t0 i0) (C.assign H.hnone y hy) (by
    intro j hj
    rw [frac15_Den]
    have hj' : 1 ≤ j ∧ j ≤ T.col (T.t0 i0) := by simpa using hj
    rw [hcol] at hj'
    apply (good_pos H.hnone H.hB hj'.1 (by have := H.hi0r; omega)
      (H.hgood j hj'.1 (by have := H.hi0r; omega)) y hy _).ne'
    intro o ho
    apply hpos
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    exact T.mem_PosSet.mpr ⟨q, hq1, by omega, rfl⟩)
  unfold FracId.Holds FracId.lhs FracId.rhs at hH
  simp only [frac15_P, frac15_E, frac15_I, frac15_Num, frac15_Den, frac15_F, hcol, hU] at hH
  rw [← hH, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π hπ
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro h; exact ⟨t0_pass H Bd hπ j h.1 (by omega), h⟩
  · rintro ⟨_, h⟩; exact h

end TruncData

end Scholz.S58
