module

public import Mathlib
public import Scholz.S5_8.Sec7d

@[expose] public section

/-!
# §6: a path skipping exactly the markers p+1, …, i, (21)

"先给出每个 h_{pi} > 0 的一个经过标记的取法。用 (16) 的终点式，从 B_i 起倒着依次让所有高端变量趋于零，
低端暂取正值。含任何高端标记（标号不大于 i）的项都消失。……因此有一条路径恰好跳过标记
p+1, …, i."  (21)

We use the single family yE: β on B_p (p ≥ 1), ε on the other low B's, ε^{j+1} on the high B_j
(i0 ≤ j ≤ i), and let ε → 0. A term passing a high marker j ≤ i is at most a constant times ε;
a term passing exactly the low prefix 1, …, q with q ∉ {0, p} is at most a constant times ε;
the terms passing no marker ≤ i converge. Comparing β = 1 and β = 2 gives (21).
-/

open Finset Filter Topology

namespace Scholz.S58

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- 1 - 2^{-x} ≥ x/3 on [0, 1]. -/
theorem one_sub_two_rpow_neg_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 3 ≤ 1 - (2:ℝ) ^ (-x) := by
  have h1 : (2:ℝ) ^ x = Real.exp (Real.log 2 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  have hl : (1/2:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h2 : 1 + x / 2 ≤ (2:ℝ) ^ x := by
    rw [h1]; have := Real.add_one_le_exp (Real.log 2 * x); nlinarith
  have hpos : 0 < (2:ℝ) ^ x := by positivity
  have h3 : (2:ℝ) ^ (-x) = 1 / (2:ℝ) ^ x := by rw [Real.rpow_neg (by norm_num)]; ring
  have h4 : 1 ≤ (1 - x / 3) * (2:ℝ) ^ x := by nlinarith
  have h5 : 1 / (2:ℝ) ^ x ≤ 1 - x / 3 := by
    rw [div_le_iff₀ hpos]; linarith
  rw [h3]; linarith

open Classical in
/-- The assignment of (21). -/
noncomputable def yE (T : TruncData) (i0 i p : ℕ) (β ε : ℝ) : Option T.σ → ℝ := fun o =>
  if o = none then 1
  else if 1 ≤ p ∧ o = some (T.B p) then β
  else if ∃ s, 1 ≤ s ∧ s < i0 ∧ o = some (T.B s) then ε
  else if h : ∃ j, i0 ≤ j ∧ j ≤ i ∧ o = some (T.B j) then ε ^ (Classical.choose h + 1)
  else 1

theorem yE_none (i0 i p : ℕ) (β ε : ℝ) : T.yE i0 i p β ε none = 1 := by simp [yE]

section YE

variable {i0 : ℕ} (H : Low T C i0) {i p : ℕ} (hir : i ≤ T.r)
include H hir

theorem yE_p (hp1 : 1 ≤ p) (hp : p < i0) (β ε : ℝ) : T.yE i0 i p β ε (some (T.B p)) = β := by
  simp [yE, hp1]

theorem yE_low (β ε : ℝ) (hp : p < i0) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < i0) (hsp : s ≠ p) :
    T.yE i0 i p β ε (some (T.B s)) = ε := by
  have hne : ¬ (1 ≤ p ∧ T.B s = T.B p) := by
    rintro ⟨hp1, h⟩
    exact hsp (H.hBinj s p hs1 (by have := H.hi0r; omega) hp1 (by have := H.hi0r; omega) h)
  simp only [yE, reduceCtorEq, if_false, Option.some.injEq]
  rw [if_neg hne, if_pos ⟨s, hs1, hs, rfl⟩]

theorem yE_high (β ε : ℝ) (hp : p < i0) {j : ℕ} (hj0 : i0 ≤ j) (hj : j ≤ i) :
    T.yE i0 i p β ε (some (T.B j)) = ε ^ (j + 1) := by
  have hi0 := H.hi0
  have hne1 : ¬ (1 ≤ p ∧ T.B j = T.B p) := by
    rintro ⟨hp1, h⟩
    have := H.hBinj j p (by omega) (by omega) hp1 (by omega) h
    omega
  have hne2 : ¬ ∃ s, 1 ≤ s ∧ s < i0 ∧ some (T.B j) = some (T.B s) := by
    rintro ⟨s, hs1, hs, h⟩
    have := H.hBinj j s (by omega) (by omega) hs1 (by omega) (Option.some_injective _ h)
    omega
  have hex : ∃ j', i0 ≤ j' ∧ j' ≤ i ∧ some (T.B j) = some (T.B j') := ⟨j, hj0, hj, rfl⟩
  simp only [yE, reduceCtorEq, if_false]
  rw [if_neg (by simpa using hne1), if_neg hne2, dif_pos hex]
  have hspec := Classical.choose_spec hex
  have : Classical.choose hex = j :=
    (H.hBinj j _ (by omega) (by omega) (by omega) (by omega) (Option.some_injective _ hspec.2.2)).symm
  rw [this]

end YE

theorem yE_nonneg {i0 i p : ℕ} {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (o : Option T.σ) :
    0 ≤ T.yE i0 i p β ε o := by
  unfold yE
  split_ifs
  · norm_num
  · exact hβ
  · exact hε
  · exact pow_nonneg hε _
  · norm_num

theorem yE_pos {i0 i p : ℕ} {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (o : Option T.σ) :
    0 < T.yE i0 i p β ε o := by
  unfold yE
  split_ifs
  · norm_num
  · exact hβ
  · exact hε
  · exact pow_pos hε _
  · norm_num

theorem yE_continuous (i0 i p : ℕ) (β : ℝ) (o : Option T.σ) :
    Continuous (fun ε => T.yE i0 i p β ε o) := by
  unfold yE
  split_ifs <;> first | exact continuous_const | exact continuous_id | exact continuous_pow _

/-- The value of z at a vector supported on 𝟏 and B_1, …, B_i, at ε = 0. -/
theorem linS_yE_zero {i0 : ℕ} (H : Low T C i0) {i p : ℕ} (hir : i ≤ T.r) (hp : p < i0)
    (hi0i : i0 ≤ i) (β : ℝ) (c : Option T.σ → ℚ)
    (hc : ∀ o ∈ C.Bs, o ≠ none → o ∉ T.PosSet (i + 1) → c o = 0) :
    linS C.Bs c (T.yE i0 i p β 0) = (c none : ℝ) + (if 1 ≤ p then (c (some (T.B p)) : ℝ) * β else 0) := by
  classical
  unfold linS
  rw [← Finset.add_sum_erase _ _ H.hnone, yE_none, mul_one]
  congr 1
  by_cases hp1 : 1 ≤ p
  · rw [if_pos hp1]
    have hBp : some (T.B p) ∈ C.Bs.erase none :=
      Finset.mem_erase.mpr ⟨by simp, H.hB p hp1 (by have := H.hi0r; omega)⟩
    rw [← Finset.add_sum_erase _ _ hBp, yE_p H hir hp1 hp]
    have : ∑ o ∈ (C.Bs.erase none).erase (some (T.B p)), (c o : ℝ) * T.yE i0 i p β 0 o = 0 := by
      apply Finset.sum_eq_zero
      intro o ho
      have ho1 := Finset.mem_erase.mp ho
      have ho2 := Finset.mem_erase.mp ho1.2
      by_cases hP : o ∈ T.PosSet (i + 1)
      · obtain ⟨j, hj1, hj2, rfl⟩ := T.mem_PosSet.mp hP
        by_cases hjl : j < i0
        · rw [yE_low H hir β 0 hp hj1 hjl (fun h => ho1.1 (by rw [h]))]; ring
        · rw [yE_high H hir β 0 hp (by omega) (by omega)]; simp
      · rw [hc o ho2.2 ho2.1 hP]; simp
    rw [this, add_zero]
  · rw [if_neg hp1]
    apply Finset.sum_eq_zero
    intro o ho
    have ho2 := Finset.mem_erase.mp ho
    by_cases hP : o ∈ T.PosSet (i + 1)
    · obtain ⟨j, hj1, hj2, rfl⟩ := T.mem_PosSet.mp hP
      by_cases hjl : j < i0
      · rw [yE_low H hir β 0 hp hj1 hjl (by omega)]; ring
      · rw [yE_high H hir β 0 hp (by omega) (by omega)]; simp
    · rw [hc o ho2.2 ho2.1 hP]; simp

/-- A_j ≥ B_{j-1} under a nonnegative assignment (j ≥ 2). -/
theorem zA_ge_prev (hnone : none ∈ C.Bs) {j : ℕ} (hj : 2 ≤ j) (hBj : some (T.B (j - 1)) ∈ C.Bs)
    (hG : T.Good C j) (y : Option T.σ → ℝ) (hy : y none = 1) (hy0 : ∀ o, 0 ≤ y o) :
    y (some (T.B (j - 1))) ≤ (C.assign hnone y hy).z (T.e (T.A j)) := by
  rw [C.assign_z_eq hnone y hy]
  unfold linS
  have hterm : ∀ o ∈ C.Bs, 0 ≤ (C.cz (T.e (T.A j)) o : ℝ) * y o := fun o ho =>
    mul_nonneg (by exact_mod_cast hG.2.1 o ho) (hy0 o)
  have h1 := Finset.single_le_sum hterm hBj
  have h2 : (1:ℝ) ≤ C.cz (T.e (T.A j)) (some (T.B (j - 1))) := by exact_mod_cast hG.2.2.2 hj
  have h3 := hy0 (some (T.B (j - 1)))
  nlinarith

section Eq21

variable {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
  (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1))
  {i p : ℕ} (hi0i : i0 ≤ i) (hir : i ≤ T.r) (hp : p < i0)

/-- z under the assignment yE. -/
noncomputable def zE (H : Low T C i0) (i p : ℕ) (β ε : ℝ) (x : ZV T.σ) : ℝ :=
  (C.assign H.hnone (T.yE i0 i p β ε) (yE_none i0 i p β ε)).z x

/-- The factor of a passed marker. -/
noncomputable def Fr (H : Low T C i0) (i p : ℕ) (β ε : ℝ) (j : ℕ) : ℝ :=
  (1 - (2:ℝ) ^ (-zE H i p β ε (T.e (T.B j)))) / (1 - (2:ℝ) ^ (-zE H i p β ε (T.e (T.A j))))

/-- The passed markers up to i. -/
def Qf (T : TruncData) (i : ℕ) (π : T.Term) : Finset ℕ := (T.I π).filter (fun j => 1 ≤ j ∧ j ≤ i)

/-- A term of (16) at the end of transition i. -/
noncomputable def tv (H : Low T C i0) (i p : ℕ) (β ε : ℝ) (π : T.Term) : ℝ :=
  (2:ℝ) ^ (-zE H i p β ε (T.d π - T.e (T.B i))) * ∏ j ∈ Qf T i π, Fr H i p β ε j

theorem zE_eq (β ε : ℝ) (x : ZV T.σ) :
    zE H i p β ε x = linS C.Bs (C.cz x) (T.yE i0 i p β ε) := rfl

include hir in
theorem zE_eB (β ε : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ T.r) :
    zE H i p β ε (T.e (T.B j)) = T.yE i0 i p β ε (some (T.B j)) :=
  z_eB H.hnone (H.hB j hj1 hj) _ _

include hA1R in
theorem zE_A1 (β ε : ℝ) : zE H i p β ε (T.e (T.A 1)) = T.val (T.A 1) := zA_one H hA1R _ _

theorem zE_Alow (β ε : ℝ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < i0) :
    zE H i p β ε (T.e (T.A (s + 1))) = kk C s * T.yE i0 i p β ε (some (T.B s)) :=
  zA_low H _ _ hs1 hs

include hi0i hir in
theorem zE_A_pos {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ i) :
    0 < zE H i p β ε (T.e (T.A j)) := by
  apply good_pos H.hnone H.hB hj1 (by omega) (H.hgood j hj1 (by omega))
  intro o _; exact yE_pos hβ hε o

theorem one_sub_two_rpow_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - (2:ℝ) ^ (-u) := by
  have : (2:ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

include hi0i hir in
theorem Fr_nonneg {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ i) :
    0 ≤ Fr H i p β ε j := by
  unfold Fr
  apply div_nonneg
  · rw [zE_eB H hir β ε hj1 (by omega)]
    exact (one_sub_two_rpow_pos (yE_pos hβ hε _)).le
  · exact (one_sub_two_rpow_pos (zE_A_pos H hi0i hir hβ hε hj1 hj)).le

include hi0i hir hp in
/-- A high factor is at most 3ε. -/
theorem Fr_high_le {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 3) {j : ℕ}
    (hj0 : i0 < j) (hj : j ≤ i) : Fr H i p β ε j ≤ 3 * ε := by
  unfold Fr
  have hj1 : 1 ≤ j := by have := H.hi0; omega
  rw [zE_eB H hir β ε hj1 (by omega), yE_high H hir β ε hp (by omega) hj]
  have hεj : 0 < ε ^ j := pow_pos hε j
  have hεj1 : ε ^ j ≤ 1 := pow_le_one₀ hε.le (by linarith)
  -- A_j ≥ B_{j-1} = ε^j
  have hAj : ε ^ j ≤ zE H i p β ε (T.e (T.A j)) := by
    have h := zA_ge_prev H.hnone (j := j) (by have := H.hi0; omega)
      (H.hB (j - 1) (by have := H.hi0; omega) (by omega)) (H.hgood j hj1 (by omega))
      (T.yE i0 i p β ε) (yE_none i0 i p β ε) (fun o => (yE_pos hβ hε o).le)
    rw [yE_high H hir β ε hp (by omega) (by omega), show j - 1 + 1 = j by omega] at h
    exact h
  have hden : ε ^ j / 3 ≤ 1 - (2:ℝ) ^ (-zE H i p β ε (T.e (T.A j))) := by
    have h1 := one_sub_two_rpow_neg_ge hεj.le hεj1
    have h2 : (2:ℝ) ^ (-zE H i p β ε (T.e (T.A j))) ≤ (2:ℝ) ^ (-(ε ^ j)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hnum : 1 - (2:ℝ) ^ (-(ε ^ (j + 1))) ≤ ε ^ (j + 1) :=
    one_sub_two_rpow_neg_le (pow_pos hε _).le
  have hdpos : 0 < ε ^ j / 3 := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hdpos hden)]
  calc 1 - (2:ℝ) ^ (-(ε ^ (j + 1))) ≤ ε ^ (j + 1) := hnum
    _ = 3 * ε * (ε ^ j / 3) := by ring
    _ ≤ 3 * ε * (1 - (2:ℝ) ^ (-zE H i p β ε (T.e (T.A j)))) := by
        apply mul_le_mul_of_nonneg_left hden; positivity

include Bd hA1R hA1 hi0i hir in
/-- The low prefix product: ∏_{j ≤ q} F_j ≤ (1 - 2^{-B_q}) / (1 - 2^{-A_1}) for q ≤ i0. -/
theorem low_prod_le {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∀ q, 1 ≤ q → q ≤ i0 →
      ∏ j ∈ Icc 1 q, Fr H i p β ε j ≤
        (1 - (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B q)))) / (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) := by
  obtain ⟨hbox1, _⟩ := box20 H Bd hA1R hA1
  have hA1p : 0 < 1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) :=
    one_sub_two_rpow_pos (by exact_mod_cast hA1)
  intro q hq1 hq
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0
      simp only [zero_add, Finset.Icc_self, Finset.prod_singleton]
      unfold Fr
      rw [zE_eB H hir β ε le_rfl (by have := H.hi0r; omega), zE_A1 H hA1R β ε]
    · rw [Finset.prod_Icc_succ_top (by omega)]
      have ih' := ih hq0 (by omega)
      have hF0 : 0 ≤ Fr H i p β ε (q + 1) := Fr_nonneg H hi0i hir hβ hε (by omega) (by omega)
      obtain ⟨n, hn1, hn, _⟩ := hbox1 q hq0 (by omega)
      set X := (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B q))) with hX
      have hX0 : 0 < X := by positivity
      have hX1 : X < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (by linarith [yE_pos (i0 := i0) (i := i) (p := p) hβ hε (some (T.B q))])
      have hFq : Fr H i p β ε (q + 1) =
          (1 - (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B (q + 1))))) / (1 - X ^ n) := by
        unfold Fr
        rw [zE_eB H hir β ε (by omega) (by have := H.hi0r; omega), zE_Alow H β ε hq0 (by omega), hn]
        congr 2
        rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have hXn : 1 - X ≤ 1 - X ^ n := by
        have : X ^ n ≤ X := by
          calc X ^ n ≤ X ^ 1 := pow_le_pow_of_le_one hX0.le hX1.le hn1
            _ = X := pow_one X
        linarith
      have h1X : 0 < 1 - X := by linarith
      have hnum : 0 ≤ 1 - (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B (q + 1)))) :=
        (one_sub_two_rpow_pos (yE_pos hβ hε _)).le
      calc (∏ j ∈ Icc 1 q, Fr H i p β ε j) * Fr H i p β ε (q + 1)
          ≤ ((1 - X) / (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)))) * Fr H i p β ε (q + 1) :=
            mul_le_mul_of_nonneg_right ih' hF0
        _ = (1 - (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B (q + 1))))) /
              (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) * ((1 - X) / (1 - X ^ n)) := by
            rw [hFq]; ring
        _ ≤ (1 - (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B (q + 1))))) /
              (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hnum hA1p.le)
            rw [div_le_one (by linarith)]; exact hXn
        _ = _ := mul_one _

include Bd hi0i hir in
/-- (16) at the end of transition i under yE. -/
theorem eq16_yE {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∑ π ∈ T.newTerms (T.en i), tv H i p β ε π =
      1 - (2:ℝ) ^ (-zE H i p β ε (T.e (T.U (T.en i)) - T.e (T.B i))) := by
  have hcol : T.col (T.en i) = i := T.col_en i hir
  have hi1 : 1 ≤ i := by have := H.hi0; omega
  have heB : T.eB i = T.e (T.B i) := by unfold eB; rw [if_neg (by omega)]
  have hH := T.frac16_transfer Bd (T.en i)
    (C.assign H.hnone (T.yE i0 i p β ε) (yE_none i0 i p β ε)) (by
      intro j hj
      rw [frac16_Den]
      have hj' : 1 ≤ j ∧ j ≤ T.col (T.en i) := by simpa using hj
      rw [hcol] at hj'
      exact (zE_A_pos H hi0i hir hβ hε hj'.1 hj'.2).ne')
  unfold FracId.Holds FracId.lhs FracId.rhs at hH
  simp only [frac16_P, frac16_E, frac16_I, frac16_Num, frac16_Den, frac16_F, hcol, heB] at hH
  exact hH

theorem linS_ge_none (c : Option T.σ → ℚ) (y : Option T.σ → ℝ) (hnone : none ∈ C.Bs)
    (h : ∀ o ∈ C.Bs, o ≠ none → 0 ≤ (c o : ℝ) * y o) :
    (c none : ℝ) * y none ≤ linS C.Bs c y := by
  unfold linS
  rw [← Finset.add_sum_erase _ _ hnone]
  have : 0 ≤ ∑ o ∈ C.Bs.erase none, (c o : ℝ) * y o :=
    Finset.sum_nonneg (fun o ho => h o (Finset.mem_erase.mp ho).2 (Finset.mem_erase.mp ho).1)
  linarith

include H Bd hi0i hir in
/-- The shape of a new term at the end of transition i. -/
theorem new_shape {π : T.Term} (hπ : π ∈ T.newTerms (T.en i)) :
    (∀ o ∈ C.Bs, o ∉ T.PosSet (i + 1) → o ≠ none → C.cz (T.d π - T.e (T.B i)) o = 0) ∧
    (∀ o ∈ T.PosSet (i + 1), o ∈ C.Bs → 0 ≤ C.cz (T.d π - T.e (T.B i)) o) := by
  have hcol : T.col (T.en i) = i := T.col_en i hir
  have hs := trunc_shape H.hnone H.hB Bd (T.en i) (by rw [hcol]; have := H.hi0; omega)
    (fun j h1 h2 => H.hgood j h1 (by rw [hcol] at h2; omega))
  rw [hcol] at hs
  exact hs.2 π hπ

include Bd hi0i hir in
theorem expo_le {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {π : T.Term} (hπ : π ∈ T.newTerms (T.en i)) :
    (2:ℝ) ^ (-zE H i p β ε (T.d π - T.e (T.B i))) ≤
      (2:ℝ) ^ (-(C.cz (T.d π - T.e (T.B i)) none : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hs := new_shape H Bd hi0i hir hπ
  have := linS_ge_none (C := C) (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β ε) H.hnone (by
    intro o ho hon
    by_cases hP : o ∈ T.PosSet (i + 1)
    · exact mul_nonneg (by exact_mod_cast hs.2 o hP ho) (yE_pos hβ hε o).le
    · rw [hs.1 o ho hP hon]; simp)
  rw [yE_none, mul_one] at this
  rw [zE_eq]; linarith

include H Bd hi0i in
/-- The low part of the passed markers is a prefix. -/
theorem Qf_low {π : T.Term} (hπ : π ∈ T.pres (T.en T.r)) :
    (Qf T i π).filter (· < i0) = Icc 1 (T.qL i0 π) ∧ T.qL i0 π + 1 ≤ i0 ∧
      (i0 ∈ T.I π → T.qL i0 π + 1 = i0) := by
  have hq : T.qL i0 π + 1 ≤ i0 := by
    unfold qL
    have : (T.I π).filter (fun j => 1 ≤ j ∧ j < i0) ⊆ Ico 1 i0 := by
      intro j hj; simp only [Finset.mem_filter] at hj; simp only [Finset.mem_Ico]; omega
    have := Finset.card_le_card this
    simp only [Nat.card_Ico] at this
    have := H.hi0; omega
  refine ⟨?_, hq, ?_⟩
  · ext j
    simp only [Qf, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hjI, hj1, _⟩, hj0⟩
      exact ⟨hj1, (mem_I_iff_le_qL H Bd hπ hj1 hj0).mp hjI⟩
    · rintro ⟨hj1, hjq⟩
      have hj0 : j < i0 := by omega
      exact ⟨⟨(mem_I_iff_le_qL H Bd hπ hj1 hj0).mpr hjq, hj1, by omega⟩, hj0⟩
  · intro hi0I
    have hall := pass_all_low H Bd hπ hi0I
    have : (T.I π).filter (fun j => 1 ≤ j ∧ j < i0) = Ico 1 i0 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hall j h1 h2.le, h1, h2⟩
    unfold qL; rw [this, Nat.card_Ico]; have := H.hi0; omega

include Bd hA1R hA1 hi0i hir hp in
/-- Every term other than those passing no marker ≤ i or exactly 1, …, p is O(ε). -/
theorem tv_le {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 3) {π : T.Term}
    (hπ : π ∈ T.newTerms (T.en i)) (hne : Qf T i π ≠ ∅) (hnp : Qf T i π ≠ Icc 1 p) :
    0 ≤ tv H i p β ε π ∧
      tv H i p β ε π ≤ (2:ℝ) ^ (-(C.cz (T.d π - T.e (T.B i)) none : ℝ)) *
        (3 * ε / (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)))) := by
  classical
  have hπr := newTerms_final hπ
  obtain ⟨hlow, hq, hqi0⟩ := Qf_low H Bd hi0i hπr (i := i)
  set q := T.qL i0 π with hqdef
  set F := Fr H i p β ε with hFdef
  set E := (2:ℝ) ^ (-zE H i p β ε (T.d π - T.e (T.B i))) with hEdef
  set c := (2:ℝ) ^ (-(C.cz (T.d π - T.e (T.B i)) none : ℝ)) with hcdef
  set Ad := 1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) with hAd
  have hAd0 : 0 < Ad := one_sub_two_rpow_pos (by exact_mod_cast hA1)
  have hAd1 : Ad ≤ 1 := by have : 0 < (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) := by positivity
                           linarith
  have hE0 : 0 < E := by positivity
  have hEc : E ≤ c := expo_le H Bd hi0i hir hβ hε hπ
  have hc0 : 0 < c := by positivity
  set high := (Qf T i π).filter (fun j => ¬ j < i0) with hhigh
  have hsplit : ∏ j ∈ Qf T i π, F j = (∏ j ∈ Icc 1 q, F j) * ∏ j ∈ high, F j := by
    rw [← hlow, Finset.prod_filter_mul_prod_filter_not]
  have hmemQ : ∀ j ∈ Qf T i π, 1 ≤ j ∧ j ≤ i := by
    intro j hj; simp only [Qf, Finset.mem_filter] at hj; exact hj.2
  have hF0 : ∀ j ∈ Qf T i π, 0 ≤ F j := fun j hj =>
    Fr_nonneg H hi0i hir hβ hε (hmemQ j hj).1 (hmemQ j hj).2
  have hhighQ : ∀ j ∈ high, j ∈ Qf T i π ∧ i0 ≤ j := by
    intro j hj; rw [hhigh, Finset.mem_filter] at hj; exact ⟨hj.1, by omega⟩
  have hFh : ∀ j ∈ high, j ≠ i0 → F j ≤ 3 * ε := by
    intro j hj hji0
    obtain ⟨hjQ, hj0⟩ := hhighQ j hj
    exact Fr_high_le H hi0i hir hp hβ hε hε1 (by omega) (hmemQ j hjQ).2
  have hL0 : 0 ≤ ∏ j ∈ Icc 1 q, F j := Finset.prod_nonneg (fun j hj => by
    have := Finset.mem_Icc.mp hj
    exact Fr_nonneg H hi0i hir hβ hε this.1 (by omega))
  have hH0 : 0 ≤ ∏ j ∈ high, F j := Finset.prod_nonneg (fun j hj => hF0 j (hhighQ j hj).1)
  have hLle : ∏ j ∈ Icc 1 q, F j ≤ 1 / Ad := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0]; simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.prod_empty]
      rw [le_div_iff₀ hAd0]; linarith
    · have := low_prod_le H Bd hA1R hA1 hi0i hir (p := p) hβ hε q h0 (by omega)
      have hX : 0 < (2:ℝ) ^ (-T.yE i0 i p β ε (some (T.B q))) := by positivity
      calc ∏ j ∈ Icc 1 q, F j ≤ _ := this
        _ ≤ 1 / Ad := by apply div_le_div_of_nonneg_right _ hAd0.le; linarith
  have htv : tv H i p β ε π = E * ((∏ j ∈ Icc 1 q, F j) * ∏ j ∈ high, F j) := by
    unfold tv; rw [← hsplit]
  rw [htv]
  refine ⟨mul_nonneg hE0.le (mul_nonneg hL0 hH0), ?_⟩
  -- the bound for the product
  have hprod : (∏ j ∈ Icc 1 q, F j) * ∏ j ∈ high, F j ≤ 3 * ε / Ad := by
    by_cases hh : high = ∅
    · have hQ : Qf T i π = Icc 1 q := by
        rw [← hlow]; ext j; simp only [Finset.mem_filter]
        constructor
        · intro hj; refine ⟨hj, ?_⟩
          by_contra hlt
          have : j ∈ high := by rw [hhigh, Finset.mem_filter]; exact ⟨hj, hlt⟩
          rw [hh] at this; simp at this
        · intro hj; exact hj.1
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · exfalso; apply hne; rw [hQ, h0]; rfl
        · exact h0
      have hqp : q ≠ p := fun h => hnp (by rw [hQ, h])
      rw [hh, Finset.prod_empty, mul_one]
      have := low_prod_le H Bd hA1R hA1 hi0i hir (p := p) hβ hε q hq1 (by omega)
      rw [yE_low H hir β ε hp hq1 (by omega) hqp] at this
      have h1 := one_sub_two_rpow_neg_le hε.le
      calc ∏ j ∈ Icc 1 q, F j ≤ _ := this
        _ ≤ ε / Ad := div_le_div_of_nonneg_right h1 hAd0.le
        _ ≤ 3 * ε / Ad := div_le_div_of_nonneg_right (by linarith) hAd0.le
    · by_cases hi0h : i0 ∈ high
      · have hi0I : i0 ∈ T.I π := by
          have := (hhighQ i0 hi0h).1; simp only [Qf, Finset.mem_filter] at this; exact this.1
        have hq' := hqi0 hi0I
        rw [← Finset.mul_prod_erase high F hi0h, ← mul_assoc]
        have hLi0 : (∏ j ∈ Icc 1 q, F j) * F i0 = ∏ j ∈ Icc 1 i0, F j := by
          rw [← hq', Finset.prod_Icc_succ_top (by omega)]
        rw [hLi0]
        have hA := low_prod_le H Bd hA1R hA1 hi0i hir (p := p) hβ hε i0 H.hi0 le_rfl
        rw [yE_high H hir β ε hp le_rfl hi0i] at hA
        have h1 := one_sub_two_rpow_neg_le (pow_pos hε (i0 + 1)).le
        have h2 : ε ^ (i0 + 1) ≤ ε := pow_le_of_le_one hε.le (by linarith) (by omega)
        have hR1 : ∏ j ∈ high.erase i0, F j ≤ 1 := by
          apply Finset.prod_le_one₀
          · intro j hj; exact hF0 j (hhighQ j (Finset.mem_of_mem_erase hj)).1
          · intro j hj
            have := hFh j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj); linarith
        have hR0 : 0 ≤ ∏ j ∈ high.erase i0, F j :=
          Finset.prod_nonneg (fun j hj => hF0 j (hhighQ j (Finset.mem_of_mem_erase hj)).1)
        have hP0 : 0 ≤ ∏ j ∈ Icc 1 i0, F j := Finset.prod_nonneg (fun j hj => by
          have := Finset.mem_Icc.mp hj
          exact Fr_nonneg H hi0i hir hβ hε this.1 (by omega))
        calc (∏ j ∈ Icc 1 i0, F j) * ∏ j ∈ high.erase i0, F j
            ≤ (∏ j ∈ Icc 1 i0, F j) * 1 := mul_le_mul_of_nonneg_left hR1 hP0
          _ ≤ ε / Ad := by
            rw [mul_one]
            calc ∏ j ∈ Icc 1 i0, F j ≤ _ := hA
              _ ≤ ε / Ad := div_le_div_of_nonneg_right (by linarith) hAd0.le
          _ ≤ 3 * ε / Ad := div_le_div_of_nonneg_right (by linarith) hAd0.le
      · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hh
        have hj0ne : j0 ≠ i0 := fun h => hi0h (h ▸ hj0)
        rw [← Finset.mul_prod_erase high F hj0]
        have hR1 : ∏ j ∈ high.erase j0, F j ≤ 1 := by
          apply Finset.prod_le_one₀
          · intro j hj; exact hF0 j (hhighQ j (Finset.mem_of_mem_erase hj)).1
          · intro j hj
            have hjne : j ≠ i0 := fun h => hi0h (h ▸ Finset.mem_of_mem_erase hj)
            have := hFh j (Finset.mem_of_mem_erase hj) hjne; linarith
        have hR0 : 0 ≤ ∏ j ∈ high.erase j0, F j :=
          Finset.prod_nonneg (fun j hj => hF0 j (hhighQ j (Finset.mem_of_mem_erase hj)).1)
        have hFj0 := hFh j0 hj0 hj0ne
        have hFj00 := hF0 j0 (hhighQ j0 hj0).1
        have : F j0 * ∏ j ∈ high.erase j0, F j ≤ 3 * ε := by
          calc F j0 * ∏ j ∈ high.erase j0, F j ≤ F j0 * 1 := mul_le_mul_of_nonneg_left hR1 hFj00
            _ ≤ 3 * ε := by linarith
        calc (∏ j ∈ Icc 1 q, F j) * (F j0 * ∏ j ∈ high.erase j0, F j)
            ≤ (1 / Ad) * (3 * ε) := mul_le_mul hLle this (mul_nonneg hFj00 hR0) (by positivity)
          _ = 3 * ε / Ad := by ring
  calc E * ((∏ j ∈ Icc 1 q, F j) * ∏ j ∈ high, F j) ≤ c * (3 * ε / Ad) :=
        mul_le_mul hEc hprod (mul_nonneg hL0 hH0) hc0.le

theorem linS_yE_continuous (i p : ℕ) (β : ℝ) (x : ZV T.σ) :
    Continuous (fun ε => (2:ℝ) ^ (-linS C.Bs (C.cz x) (T.yE i0 i p β ε))) := by
  have h : Continuous (fun ε => linS C.Bs (C.cz x) (T.yE i0 i p β ε)) := by
    unfold linS
    exact continuous_finset_sum _ (fun o _ => continuous_const.mul (yE_continuous i0 i p β o))
  exact Continuous.rpow continuous_const h.neg (fun _ => Or.inl (by norm_num))

include H Bd hA1R hA1 hi0i hir hp in
/-- The limit ε → 0 of (16) under yE, when no new term passes exactly 1, …, p among 1, …, i. -/
theorem eq21_limit {β : ℝ} (hβ : 0 < β) (hno : ∀ π ∈ T.newTerms (T.en i), Qf T i π ≠ Icc 1 p) :
    ∑ π ∈ (T.newTerms (T.en i)).filter (fun π => Qf T i π = ∅),
        (2:ℝ) ^ (-linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β 0)) =
      1 - (2:ℝ) ^ (-linS C.Bs (C.cz (T.e (T.U (T.en i)) - T.e (T.B i))) (T.yE i0 i p β 0)) := by
  classical
  set S := T.newTerms (T.en i)
  set g : ℝ → ℝ := fun ε => ∑ π ∈ S, tv H i p β ε π with hg
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ 1 / 3 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0:ℝ)) (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 3))]
      with ε hε
    exact ⟨hε.1, hε.2⟩
  -- g equals the right side near 0
  have hgeq : ∀ᶠ ε in 𝓝[>] (0:ℝ), g ε =
      1 - (2:ℝ) ^ (-linS C.Bs (C.cz (T.e (T.U (T.en i)) - T.e (T.B i))) (T.yE i0 i p β ε)) := by
    filter_upwards [hev] with ε hε
    exact eq16_yE H Bd hi0i hir hβ hε.1
  -- split g
  have hsplit : ∀ ε, g ε = ∑ π ∈ S.filter (fun π => Qf T i π = ∅),
        (2:ℝ) ^ (-linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β ε)) +
      ∑ π ∈ S.filter (fun π => ¬ Qf T i π = ∅), tv H i p β ε π := by
    intro ε
    rw [hg]; simp only
    rw [← Finset.sum_filter_add_sum_filter_not S (fun π => Qf T i π = ∅)]
    congr 1
    apply Finset.sum_congr rfl
    intro π hπ
    have h0 := (Finset.mem_filter.mp hπ).2
    unfold tv; rw [h0, Finset.prod_empty, mul_one]; rfl
  have hA : Tendsto (fun ε => ∑ π ∈ S.filter (fun π => Qf T i π = ∅),
        (2:ℝ) ^ (-linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β ε))) (𝓝[>] 0)
      (𝓝 (∑ π ∈ S.filter (fun π => Qf T i π = ∅),
        (2:ℝ) ^ (-linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β 0)))) := by
    apply tendsto_finsetSum
    intro π _
    exact ((linS_yE_continuous (C := C) i p β _).tendsto 0).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun ε => ∑ π ∈ S.filter (fun π => ¬ Qf T i π = ∅), tv H i p β ε π) (𝓝[>] 0)
      (𝓝 0) := by
    have hB' : Tendsto (fun ε => ∑ π ∈ S.filter (fun π => ¬ Qf T i π = ∅), tv H i p β ε π)
        (𝓝[>] 0) (𝓝 (∑ π ∈ S.filter (fun π => ¬ Qf T i π = ∅), (0:ℝ))) := by
      apply tendsto_finsetSum
      intro π hπ
      have hπ' := Finset.mem_filter.mp hπ
      set M := (2:ℝ) ^ (-(C.cz (T.d π - T.e (T.B i)) none : ℝ)) *
        (3 / (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))))
      have hM : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => M * ε) := continuous_const.mul continuous_id
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))
        simpa using this
      apply squeeze_zero' _ _ hM
      · filter_upwards [hev] with ε hε
        exact (tv_le H Bd hA1R hA1 hi0i hir hp hβ hε.1 hε.2 hπ'.1 hπ'.2 (hno π hπ'.1)).1
      · filter_upwards [hev] with ε hε
        have := (tv_le H Bd hA1R hA1 hi0i hir hp hβ hε.1 hε.2 hπ'.1 hπ'.2 (hno π hπ'.1)).2
        calc tv H i p β ε π ≤ _ := this
          _ = M * ε := by simp only [M]; ring
    rw [Finset.sum_const_zero] at hB'
    exact hB'
  have hlim1 : Tendsto g (𝓝[>] 0) (𝓝 (∑ π ∈ S.filter (fun π => Qf T i π = ∅),
        (2:ℝ) ^ (-linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β 0)) + 0)) := by
    have := hA.add hB
    exact this.congr (fun ε => (hsplit ε).symm)
  have hlim2 : Tendsto g (𝓝[>] 0) (𝓝 (1 - (2:ℝ) ^ (-linS C.Bs (C.cz (T.e (T.U (T.en i)) -
      T.e (T.B i))) (T.yE i0 i p β 0)))) := by
    have hc0 : Continuous (fun ε => 1 - (2:ℝ) ^ (-linS C.Bs (C.cz (T.e (T.U (T.en i)) -
        T.e (T.B i))) (T.yE i0 i p β ε))) :=
      continuous_const.sub (linS_yE_continuous (C := C) (i0 := i0) i p β _)
    exact ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds).congr' (hgeq.mono (fun ε h => h.symm))
  have := tendsto_nhds_unique hlim1 hlim2
  rw [add_zero] at this
  exact this

include H Bd hA1R hA1 hi0i hir hp in
/-- (21): if h_{0i} > 0 (p = 0) or h_{pi} > 0 (p ≥ 1, low), some term added in transition i passes
exactly the markers 1, …, p among 1, …, i (and, as every term there, all markers after i). -/
theorem eq21
    (hh : (p = 0 ∧ 0 < C.cz (T.e (T.A (i + 1))) none) ∨
      (1 ≤ p ∧ 0 < C.cz (T.e (T.A (i + 1))) (some (T.B p)))) :
    ∃ π ∈ T.newTerms (T.en i), Qf T i π = Icc 1 p := by
  classical
  by_contra hcon
  push_neg at hcon
  have hcol : T.col (T.en i) = i := T.col_en i hir
  have hi1 : 1 ≤ i := by have := H.hi0; omega
  have hU : T.U (T.en i) = T.A (i + 1) := T.U_en i hir
  have hBi : some (T.B i) ∈ C.Bs := H.hB i hi1 hir
  have hts := trunc_shape H.hnone H.hB Bd (T.en i) (by rw [hcol]; exact hi1)
    (fun j h1 h2 => H.hgood j h1 (by rw [hcol] at h2; omega))
  rw [hcol, hU] at hts
  have hXz := hts.1.1
  have hXnone : C.cz (T.e (T.A (i + 1)) - T.e (T.B i)) none = C.cz (T.e (T.A (i + 1))) none := by
    rw [C.cz_sub]
    have : C.cz (T.e (T.B i)) none = 0 := by
      rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl, C.cz_unit hBi H.hnone]; simp
    rw [this, sub_zero]
  have hlim := fun β (hβ : (0:ℝ) < β) => eq21_limit H Bd hA1R hA1 hi0i hir hp hβ hcon
  rw [hU] at hlim
  -- evaluate at ε = 0
  have hev : ∀ β, linS C.Bs (C.cz (T.e (T.A (i + 1)) - T.e (T.B i))) (T.yE i0 i p β 0) =
      (C.cz (T.e (T.A (i + 1)) - T.e (T.B i)) none : ℝ) +
        (if 1 ≤ p then (C.cz (T.e (T.A (i + 1)) - T.e (T.B i)) (some (T.B p)) : ℝ) * β else 0) :=
    fun β => linS_yE_zero H hir hp hi0i β _ (fun o ho hon hP => hXz o ho hP hon)
  have hevπ : ∀ β, ∀ π ∈ T.newTerms (T.en i),
      linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β 0) =
        (C.cz (T.d π - T.e (T.B i)) none : ℝ) +
          (if 1 ≤ p then (C.cz (T.d π - T.e (T.B i)) (some (T.B p)) : ℝ) * β else 0) := by
    intro β π hπ
    exact linS_yE_zero H hir hp hi0i β _ (fun o ho hon hP =>
      (new_shape H Bd hi0i hir hπ).1 o ho hP hon)
  rcases hh with ⟨hp0, h0⟩ | ⟨hp1, hpos⟩
  · -- p = 0: no term passes no marker ≤ i
    subst hp0
    have hempty : (T.newTerms (T.en i)).filter (fun π => Qf T i π = ∅) = ∅ := by
      apply Finset.filter_false_of_mem
      intro π hπ h
      exact hcon π hπ (by rw [h]; rfl)
    have h1 := hlim 1 one_pos
    rw [hempty, Finset.sum_empty, hev 1, if_neg (by omega), add_zero, hXnone] at h1
    have : (2:ℝ) ^ (-(C.cz (T.e (T.A (i + 1))) none : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (0:ℝ) < C.cz (T.e (T.A (i + 1))) none := by exact_mod_cast h0
        linarith)
    linarith
  · -- p ≥ 1: compare β = 1 and β = 2
    have hBp : some (T.B p) ∈ C.Bs := H.hB p hp1 (by have := H.hi0r; omega)
    have hXp : C.cz (T.e (T.A (i + 1)) - T.e (T.B i)) (some (T.B p)) =
        C.cz (T.e (T.A (i + 1))) (some (T.B p)) := by
      rw [C.cz_sub]
      have hne : some (T.B i) ≠ some (T.B p) := by
        intro h
        have := H.hBinj i p hi1 hir hp1 (by have := H.hi0r; omega) (Option.some_injective _ h)
        omega
      have : C.cz (T.e (T.B i)) (some (T.B p)) = 0 := by
        rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl, C.cz_unit hBi hBp, if_neg hne]
      rw [this, sub_zero]
    set S0 := (T.newTerms (T.en i)).filter (fun π => Qf T i π = ∅)
    have hL : ∀ β, ∑ π ∈ S0, (2:ℝ) ^ (-linS C.Bs (C.cz (T.d π - T.e (T.B i))) (T.yE i0 i p β 0)) =
        ∑ π ∈ S0, (2:ℝ) ^ (-((C.cz (T.d π - T.e (T.B i)) none : ℝ) +
          (C.cz (T.d π - T.e (T.B i)) (some (T.B p)) : ℝ) * β)) := by
      intro β
      apply Finset.sum_congr rfl
      intro π hπ
      rw [hevπ β π (Finset.mem_filter.mp hπ).1, if_pos hp1]
    have h1 := hlim 1 one_pos
    have h2 := hlim 2 two_pos
    rw [hL, hev, if_pos hp1, hXnone, hXp] at h1 h2
    set h0 := (C.cz (T.e (T.A (i + 1))) none : ℝ)
    set hpp := (C.cz (T.e (T.A (i + 1))) (some (T.B p)) : ℝ)
    have hpp0 : 0 < hpp := by simp only [hpp]; exact_mod_cast hpos
    have hmono : ∑ π ∈ S0, (2:ℝ) ^ (-((C.cz (T.d π - T.e (T.B i)) none : ℝ) +
          (C.cz (T.d π - T.e (T.B i)) (some (T.B p)) : ℝ) * 2)) ≤
        ∑ π ∈ S0, (2:ℝ) ^ (-((C.cz (T.d π - T.e (T.B i)) none : ℝ) +
          (C.cz (T.d π - T.e (T.B i)) (some (T.B p)) : ℝ) * 1)) := by
      apply Finset.sum_le_sum
      intro π hπ
      have hf : (0:ℝ) ≤ C.cz (T.d π - T.e (T.B i)) (some (T.B p)) := by
        have := (new_shape H Bd hi0i hir (Finset.mem_filter.mp hπ).1).2 (some (T.B p))
          (T.mem_PosSet.mpr ⟨p, hp1, by omega, rfl⟩) hBp
        exact_mod_cast this
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    have hlt : (2:ℝ) ^ (-(h0 + hpp * 2)) < (2:ℝ) ^ (-(h0 + hpp * 1)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith

end Eq21

end TruncData

end Scholz.S58
