module

public import Mathlib
public import Scholz.S5_8.CoordsExist

@[expose] public section

/-!
# §5.1: 𝟏, B_1, …, B_r are linearly independent modulo the relations

"𝟏, B_1, …, B_r 线性无关。否则……得到实际整数间一个非零关系，系数绝对值至多 R*_4。……
由 B_1 ≥ 2^{G_*}，B_{i+1} ≥ 2^{G_*} B_i 不可能有此关系。"

scale_sep_no_relation: integer values b_0 < b_1 < ⋯ < b_{r-1} with b_j > H (r+1) b_{j-1}
(b_{-1} := 1) admit no nonzero integer relation y + ∑ y_j b_j = 0 with coefficients at most H.

coords_of_scale_sep: hence the coordinate system of exists_coords contains 𝟏 and all B_j among
its unit columns.
-/

open Finset

namespace Scholz.S58

/-- The previous value b_{j-1}, with b_{-1} = 1. -/
def prevVal (b : ℕ → ℤ) (j : ℕ) : ℤ := if j = 0 then 1 else b (j - 1)

theorem scale_sep_pos (b : ℕ → ℤ) (r : ℕ) (H : ℤ) (hH : 1 ≤ H)
    (hsep : ∀ j < r, H * (r + 1) * prevVal b j < b j) : ∀ j < r, prevVal b j < b j ∧ 1 ≤ b j := by
  intro j
  induction j with
  | zero =>
    intro hj
    have := hsep 0 hj
    simp only [prevVal, if_true, mul_one] at this ⊢
    constructor <;> nlinarith
  | succ k ih =>
    intro hj
    have h1 := (ih (by omega)).2
    have := hsep (k+1) hj
    simp only [prevVal, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at this ⊢
    have hHr : 1 ≤ H * ((r:ℤ) + 1) := by
      have : (0:ℤ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h2 : b k ≤ H * ((r:ℤ) + 1) * b k := by nlinarith
    constructor <;> linarith

theorem scale_sep_no_relation (b : ℕ → ℤ) (r : ℕ) (H : ℤ) (hH : 1 ≤ H)
    (hsep : ∀ j < r, H * (r + 1) * prevVal b j < b j)
    (y0 : ℤ) (y : ℕ → ℤ) (hy0 : |y0| ≤ H) (hy : ∀ j < r, |y j| ≤ H)
    (hrel : y0 + ∑ j ∈ range r, y j * b j = 0) : y0 = 0 ∧ ∀ j < r, y j = 0 := by
  classical
  have hpos := scale_sep_pos b r H hH hsep
  -- monotonicity of b
  have hmono : ∀ i j, i ≤ j → j < r → b i ≤ b j := by
    intro i j hij hj
    induction j with
    | zero => have : i = 0 := by omega
              rw [this]
    | succ k ih =>
      rcases Nat.lt_or_ge i (k+1) with h | h
      · have := ih (by omega) (by omega)
        have h2 := (hpos (k+1) hj).1
        simp only [prevVal, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h2
        linarith
      · have : i = k + 1 := by omega
        rw [this]
  by_contra hcon
  have hex : ∃ j < r, y j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hcon
    refine ⟨?_, hall⟩
    have : ∑ j ∈ range r, y j * b j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hall j (Finset.mem_range.mp hj), zero_mul])
    linarith
  set S := (range r).filter (fun j => y j ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨j, hj, hyj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hyj⟩⟩
  set m := S.max' hSne with hm
  have hmS : m ∈ S := Finset.max'_mem _ _
  have hmr : m < r := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
  have hym : y m ≠ 0 := (Finset.mem_filter.mp hmS).2
  have habove : ∀ j < r, m < j → y j = 0 := by
    intro j hj hmj
    by_contra hne
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩
    have := Finset.le_max' S j this
    omega
  -- split the relation at m
  have hsplit : ∑ j ∈ range r, y j * b j = ∑ j ∈ range m, y j * b j + y m * b m := by
    have h1 : ∑ j ∈ range r, y j * b j = ∑ j ∈ range (m + 1), y j * b j := by
      symm
      apply Finset.sum_subset
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j hj hj'
        simp only [Finset.mem_range] at hj hj'
        rw [habove j hj (by omega), zero_mul]
    rw [h1, Finset.sum_range_succ]
  rw [hsplit] at hrel
  -- the lower part is small
  have hlow : |y0 + ∑ j ∈ range m, y j * b j| ≤ H * (m + 1) * prevVal b m := by
    have hp1 : 1 ≤ prevVal b m := by
      unfold prevVal
      split_ifs with h0
      · exact le_refl _
      · exact (hpos (m - 1) (by omega)).2
    have hterm : ∀ j ∈ range m, |y j * b j| ≤ H * prevVal b m := by
      intro j hj
      have hjm := Finset.mem_range.mp hj
      rw [abs_mul]
      have hbj : 0 ≤ b j := by linarith [(hpos j (by omega)).2]
      have hbm : b j ≤ prevVal b m := by
        unfold prevVal
        rw [if_neg (by omega)]
        exact hmono j (m - 1) (by omega) (by omega)
      rw [abs_of_nonneg hbj]
      calc |y j| * b j ≤ H * b j := mul_le_mul_of_nonneg_right (hy j (by omega)) hbj
        _ ≤ H * prevVal b m := mul_le_mul_of_nonneg_left hbm (by linarith)
    calc |y0 + ∑ j ∈ range m, y j * b j| ≤ |y0| + ∑ j ∈ range m, |y j * b j| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ H * prevVal b m + ∑ j ∈ range m, H * prevVal b m := by
          gcongr with j hj
          · calc |y0| ≤ H := hy0
              _ = H * 1 := by ring
              _ ≤ H * prevVal b m := mul_le_mul_of_nonneg_left hp1 (by linarith)
          · exact hterm j hj
      _ = H * (m + 1) * prevVal b m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hbig : b m ≤ |y m * b m| := by
    rw [abs_mul, abs_of_pos (by linarith [(hpos m hmr).2] : (0:ℤ) < b m)]
    have : 1 ≤ |y m| := Int.one_le_abs hym
    nlinarith [(hpos m hmr).2]
  have hsepm := hsep m hmr
  have hcmp : H * (m + 1) * prevVal b m ≤ H * (r + 1) * prevVal b m := by
    have hp1 : 0 ≤ prevVal b m := by
      unfold prevVal
      split_ifs with h0
      · norm_num
      · linarith [(hpos (m - 1) (by omega)).2]
    have : (m:ℤ) + 1 ≤ r + 1 := by exact_mod_cast (by omega : m + 1 ≤ r + 1)
    apply mul_le_mul_of_nonneg_right _ hp1
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have : y m * b m = -(y0 + ∑ j ∈ range m, y j * b j) := by linarith
  rw [this, abs_neg] at hbig
  linarith

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The value of an integer formal vector supported on 𝟏 and the symbols B 0, …, B (r-1). -/
theorem evZ_of_support (val : σ → ℤ) (r : ℕ) (B : ℕ → σ) (hB : Set.InjOn B (Set.Iio r))
    (y : ZV σ) (hy : ∀ o, o ∉ insert none ((range r).image (fun j => some (B j))) → y o = 0) :
    evZ val y = y none + ∑ j ∈ range r, y (some (B j)) * val (B j) := by
  classical
  unfold evZ
  rw [Fintype.sum_option]
  simp only [valO, Option.elim_none, mul_one, Option.elim_some]
  congr 1
  have hsub : ∀ s : σ, s ∉ (range r).image B → y (some s) * val s = 0 := by
    intro s hs
    rw [hy (some s) (by
      simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image, Option.some.injEq]
      rintro ⟨j, hj, rfl⟩; exact hs (Finset.mem_image_of_mem _ hj)), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ((range r).image B)) (fun s _ hs => hsub s hs)]
  rw [Finset.sum_image]
  intro i hi j hj hij
  exact hB (by simpa using Finset.mem_coe.mpr hi) (by simpa using Finset.mem_coe.mpr hj) hij

/-- §5.1: under scale separation the coordinate system contains 𝟏 and every B_j among its unit
columns, i.e. 𝟏, B_0, …, B_{r-1} are independent modulo the relations. -/
theorem coords_of_scale_sep (val : σ → ℤ) (R : ℕ) (r : ℕ) (B : ℕ → σ)
    (hB : Set.InjOn B (Set.Iio r))
    (hsep : ∀ j < r, ((Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ))
      * (r + 1) * prevVal (fun j => val (B j)) j < val (B j)) :
    ∃ C : Coords val R, none ∈ C.Bs ∧ ∀ j < r, some (B j) ∈ C.Bs := by
  classical
  set P := insert none ((range r).image (fun j => some (B j))) with hP
  obtain ⟨C, hC⟩ := exists_coords val R P
  set H : ℤ := (Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ)
  have hH : 1 ≤ H := by
    have h1 : (1:ℤ) ≤ entBound R := le_max_right _ _
    have h2 : (1:ℤ) ≤ (Fintype.card (Option σ)).factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (1:ℤ) ≤ entBound R ^ Fintype.card (Option σ) := one_le_pow₀ h1
    nlinarith
  have key : ∀ p ∈ P, p ∈ C.Bs := by
    intro p hp
    by_contra hpB
    obtain ⟨y, hyp, hysupp, hyval, hybd⟩ := hC p hp hpB
    rw [evZ_of_support val r B hB y hysupp] at hyval
    have := scale_sep_no_relation (fun j => val (B j)) r H hH hsep (y none)
      (fun j => y (some (B j))) (hybd none) (fun j _ => hybd _) hyval
    apply hyp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact this.1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
      exact this.2 j (Finset.mem_range.mp hj)
  exact ⟨C, key none (Finset.mem_insert_self _ _), fun j hj =>
    key _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))⟩

end Scholz.S58
