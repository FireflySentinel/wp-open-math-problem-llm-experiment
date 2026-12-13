module

public import Mathlib
public import Scholz.S5_8.Sec8b
public import Scholz.S5_8.Pair
public import Scholz.S9_12.Input
public import Scholz.S9_12.Num

@[expose] public section

/-!
# 第 7、10、11 节到 `Input912` 的桥接

本文件在 `Sec8b` 之上完成 `Input912` 剩余的全部字段构造与证明：
* 10.1 节：坏列 `Bad1` 与非中央段向量 `Nv`；
* 10.2 节：对 `i ∉ Bad1` 的非中央外出段证明 `last ξ ∉ D`、`gateCol (last ξ) = i`、(33) 与不跳过任何标记，
  进而构造 `Sl`、`δ`、`Exc = ∅`、`Xh = PD.Xh`、`Bad2` 并证明 `i ∉ Bad1 ∪ Bad2` 时末槽唯一决定非中央段；
* 第 7 节：证明同列截断 `U(t)` 低端坐标的单调性 `U_cz_mono`，构造流家族 `F i j` 与首次出现段 `fo`，
  并证明可比较坐标 `Cmp s` 上高端短串小项贡献为零；
* 11 节开头：`GapRows i`（至多 `2 · dp i` 行）与 `hdp`；
* 11.1 节：行/列标签 `RL`/`CL`（含 `card` 界）、`RowModel`、`ColModel`（含必经点分解、自由替换与箱界）。
-/

open Finset

namespace Scholz.S58

namespace TruncData

namespace Sec1011

open Scholz.S9_12 HiProj Sec8b

section Core

variable {T : TruncData} {i0 : ℕ} (PD : PathData T i0) {C : Coords T.val PD.Rr}

/-! ## 一、10.1 节：坏列 `Bad1` 与非中央段向量 `Nv` -/

/-- `ξ` 是第 `i` 列某个截断的 `(25)` 中出现的非中央外出段。 -/
def IsNonCentralIn (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (ξ : PD.Ξ) : Prop :=
  ∃ t : T.Tr, T.col t = i ∧ ∃ π ∈ (colFlow C i0 i hi02 t).T,
    (∃ b ∈ PD.seg π, b.1 = ξ) ∧ ¬ IsCentral PD ξ

open Classical in
/-- 10.1 节的坏列 `Bad1`：无常数项且存在附加第 `i` 坐标非零的非中央外出段。 -/
noncomputable def Bad1 (HP : HiProj PD C) (hi02 : 2 ≤ i0) : Finset ℕ :=
  ((Hset (T.expData C) T.r).image Prod.snd).filter (fun i =>
    (0, i) ∉ Hset (T.expData C) T.r ∧
    ∃ ξ : PD.Ξ, IsNonCentralIn PD C hi02 i ξ ∧ (vecOfExc PD HP ξ).2 i ≠ 0)

open Classical in
/-- 10.1 节给每个 `i ∈ Bad1` 选取的非中央段向量 `Nv i`。 -/
noncomputable def Nv (HP : HiProj PD C) (hi02 : 2 ≤ i0) (i : ℕ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  if h : ∃ ξ : PD.Ξ, IsNonCentralIn PD C hi02 i ξ ∧ (vecOfExc PD HP ξ).2 i ≠ 0 then
    vecOfExc PD HP h.choose
  else 0

/-- 任意非中央外出段在列 `i` 的 `(25)` 中的基本高投影与标记性质。 -/
lemma nonCentralIn_basic (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {i : ℕ} (K : ColHyp C i0 i) {ξ : PD.Ξ} (hnc : IsNonCentralIn PD C hi02 i ξ) :
    PD.excCol ξ = i ∧
    (∀ k, k ≠ i → HP.pr (toQ (PD.dx ξ)) k = 0) ∧
    1 ≤ HP.pr (toQ (PD.dx ξ)) i ∧
    (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) < (PD.ht (PD.xt ξ) - PD.ht (PD.xs ξ) : ℝ) ∧
    (PD.ht (PD.xt ξ) - PD.ht (PD.xs ξ) : ℝ) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) ∧
    (¬ ∃ g ∈ PD.slots ξ, i ∈ PD.μ g) ∧
    (∀ j, 1 ≤ j → j ≤ i0 → ∀ g ∈ PD.slots ξ, j ∉ PD.μ g) ∧
    (∀ j, i < j → j ≤ T.r → ¬ ∃ g ∈ PD.slots ξ, j ∈ PD.μ g) := by
  obtain ⟨t, ht, π, hπ, ⟨b, hb, rfl⟩, hnotc⟩ := hnc
  have hprops := HP.term_exc_props H Bd hA1R hA1 K hi02 ht hπ
  obtain ⟨hexc, hpr_ne, hge1, hlo, hhi⟩ := hprops.2.1 b hb
  obtain ⟨hiff, hlow⟩ := hprops.2.2.2 b hb
  have hnot_i : ¬ ∃ g ∈ PD.slots b.1, i ∈ PD.μ g := fun h => hnotc (hiff.mpr h)
  have hπpres : π ∈ T.pres t := by
    have hnew := (Finset.mem_filter.mp hπ).1
    unfold newTerms at hnew
    rw [ht, if_neg (by have := H.hi0; have := K.hi0i; omega)] at hnew
    exact (Finset.mem_sdiff.mp hnew).1
  have hno_later : ∀ j, i < j → j ≤ T.r → ¬ ∃ g ∈ PD.slots b.1, j ∈ PD.μ g := by
    intro j hj hjr
    have hjI := T.pass_later t π hπpres j (by rw [ht]; exact hj) hjr
    exact (PD.I_eq π j (by have := H.hi0; have := K.hi0i; omega) hjr).mp hjI b hb
  exact ⟨hexc, hpr_ne, hge1, hlo, hhi, hnot_i, hlow hnotc, hno_later⟩

lemma bad1_props (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    (∀ i ∈ Bad1 PD HP hi02, i0 ≤ i) ∧
    (∀ i ∈ Bad1 PD HP hi02, (Nv PD HP hi02 i).1 i = 0) ∧
    (∀ i ∈ Bad1 PD HP hi02, (Nv PD HP hi02 i).2 i ≠ 0) ∧
    (∀ i ∈ Bad1 PD HP hi02, ∀ j, i < j → (Nv PD HP hi02 i).1 j = 0 ∧ (Nv PD HP hi02 i).2 j = 0) ∧
    (∀ i ∈ Bad1 PD HP hi02, Nv PD HP hi02 i ∈ Img PD HP) := by
  classical
  have hmem : ∀ i ∈ Bad1 PD HP hi02, i0 ≤ i ∧ i ≤ T.r ∧ (0, i) ∉ Hset (T.expData C) T.r ∧
      ∃ ξ : PD.Ξ, IsNonCentralIn PD C hi02 i ξ ∧ (vecOfExc PD HP ξ).2 i ≠ 0 := by
    intro i hi
    obtain ⟨himg, h0, hex⟩ := Finset.mem_filter.mp hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨(hrc e he).2, (mem_Hset.mp he).2.1, h0, hex⟩
  refine ⟨fun i hi => (hmem i hi).1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi0, hir, h0, hex⟩ := hmem i hi
    have K := hColHyp i hi0 hir h0
    have hb := nonCentralIn_basic PD HP H Bd hA1R hA1 hi02 K hex.choose_spec.1
    simp only [Nv, dif_pos hex, vecOfExc_fst, if_neg hb.2.2.2.2.2.1]
  · intro i hi
    obtain ⟨-, -, -, hex⟩ := hmem i hi
    simp only [Nv, dif_pos hex]
    exact hex.choose_spec.2
  · intro i hi j hj
    obtain ⟨hi0, hir, h0, hex⟩ := hmem i hi
    have K := hColHyp i hi0 hir h0
    have hb := nonCentralIn_basic PD HP H Bd hA1R hA1 hi02 K hex.choose_spec.1
    simp only [Nv, dif_pos hex]
    constructor
    · rw [vecOfExc_fst, if_neg]
      rintro ⟨g, hg, hμ⟩
      have hjr : j ≤ T.r := ((PD.μ_iff g j).mp hμ).2.1
      exact hb.2.2.2.2.2.2.2 j hj hjr ⟨g, hg, hμ⟩
    · exact vecOfExc_snd_zero_above PD HP H Bd hA1R hA1 _ (by rw [hb.1]; exact hj)
  · intro i hi
    obtain ⟨-, -, -, hex⟩ := hmem i hi
    simp only [Nv, dif_pos hex]
    exact vecOfExc_mem_Img PD HP _

/-! ## 二、10.2 节：`i ∉ Bad1` 的非中央段性质、(33)、`Sl` 与 `Bad2` -/

/-- `i ∉ Bad1` 时，列 `i` 任一非中央外出段满足末槽不在 `𝒟`、末槽在列 `i` 恢复、(33) 且不取 `𝒫` 槽。 -/
lemma nonCentral_good_props (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)
    {i : ℕ} (hi_img : i ∈ (Hset (T.expData C) T.r).image Prod.snd)
    (h0not : (0, i) ∉ Hset (T.expData C) T.r) (hnotB1 : i ∉ Bad1 PD HP hi02)
    {ξ : PD.Ξ} (hnc : IsNonCentralIn PD C hi02 i ξ) :
    PD.last ξ ∉ PD.D ∧
    PD.gateCol (PD.last ξ) = i ∧
    0 ≤ (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) ∧
    (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) ∧
    (∀ g ∈ PD.slots ξ, g ∉ PD.P) := by
  classical
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hi_img
  have hi0 := (hrc e0 he0).2
  have hir := (mem_Hset.mp he0).2.1
  have K := hColHyp e0.2 hi0 hir h0not
  have hbas := nonCentralIn_basic PD HP H Bd hA1R hA1 hi02 K hnc
  have hv0 : (vecOfExc PD HP ξ).2 e0.2 = 0 := by
    by_contra hne
    exact hnotB1 (Finset.mem_filter.mpr ⟨hi_img, h0not, ⟨ξ, hnc, hne⟩⟩)
  have hdx := HP.dx_props H Bd hA1R hA1 ξ
  have hsp := HP.span_last_props H Bd hA1R hA1 ξ
  have hlast_notD : PD.last ξ ∉ PD.D := by
    intro hlD
    rw [vecOfExc_snd PD HP ξ, if_pos hlD] at hv0
    linarith [hbas.2.2.1]
  have hpr_sp_i : HP.pr (toQ (PD.span (PD.last ξ))) e0.2 = HP.pr (toQ (PD.dx ξ)) e0.2 := by
    rw [vecOfExc_snd PD HP ξ, if_neg hlast_notD, Pi.sub_apply] at hv0
    linarith
  have hgate_col : PD.gateCol (PD.last ξ) = e0.2 := by
    have hle : PD.gateCol (PD.last ξ) ≤ e0.2 := hbas.1 ▸ PD.gateCol_last_le ξ
    by_contra hne
    have hlt : PD.gateCol (PD.last ξ) < e0.2 := by omega
    have hz := hsp.2.2.1 e0.2 hlt
    linarith [hbas.2.2.1]
  -- (33)：考察 w = (hZ (xt ξ) - hZ (xs ξ)) - span (last ξ)
  set w : ZV T.σ := (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ)) - PD.span (PD.last ξ) with hw_def
  have hw_Vhi : toQ w ∈ HP.Vhi := by
    rw [hw_def, toQ_sub]
    exact Submodule.sub_mem HP.Vhi hdx.2.1 hsp.1
  have hw_bd : ∀ o, |w o| ≤ 4 * (PD.Rc : ℤ) := by
    intro o
    have h1 := PD.hZ_coef (PD.xt ξ) o
    have h2 := PD.hZ_coef (PD.xs ξ) o
    have h3 := PD.span_coef (PD.last ξ) o
    have hRc : (0 : ℤ) ≤ PD.Rc := Int.natCast_nonneg _
    simp only [hw_def, Pi.sub_apply]
    have t1 := abs_sub (PD.hZ (PD.xt ξ) o - PD.hZ (PD.xs ξ) o) (PD.span (PD.last ξ) o)
    have t2 := abs_sub (PD.hZ (PD.xt ξ) o) (PD.hZ (PD.xs ξ) o)
    linarith
  have hw_ev : evZ T.val w = PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) := by
    rw [hw_def, evZ_sub, evZ_sub, PD.hZ_val, PD.hZ_val, PD.span_val, PD.head_last]
    ring
  have hw_nn : 0 ≤ evZ T.val w := by
    rw [hw_ev]
    have hpos := (PD.slots_in ξ (PD.last ξ) (PD.last_mem ξ)).1
    have := PD.ht_mono _ _ hpos
    omega
  have hw_pr_le : ∀ k, HP.pr (toQ w) k ≤ 0 := by
    intro k
    rw [hw_def, toQ_sub, map_sub, Pi.sub_apply, ← hdx.2.2.1]
    by_cases hk : k = e0.2
    · rw [hk, hpr_sp_i, sub_self]
    · rw [hbas.2.1 k hk, zero_sub]
      linarith [hsp.2.1 k]
  have hw_pr_zero : ∀ j, i0 ≤ j → j ≤ T.r → HP.pr (toQ w) j = 0 := by
    by_contra hnot
    push Not at hnot
    let S := (Icc i0 T.r).filter (fun j => HP.pr (toQ w) j ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj1, hj2, hne⟩ := hnot
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hne⟩⟩
    let jmax := S.max' hSne
    have hjm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjm.1
    have htop : ∀ j, jmax < j → j ≤ T.r → HP.pr (toQ w) j = 0 := by
      intro j hgt hjr
      by_contra hne
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjr⟩, hne⟩
      have := Finset.le_max' S j hmem
      omega
    have hneg : HP.pr (toQ w) jmax < 0 := lt_of_le_of_ne (hw_pr_le jmax) hjm.2
    have hlt := (HP.scale_nonzero w hw_Vhi hw_bd jmax hj1 hj2 hjm.2 htop).2 hneg
    have hBpos : (0 : ℝ) < (T.val (T.B jmax) : ℝ) := by exact_mod_cast B_pos_high PD hj1 hj2
    have hR7pos : (0 : ℝ) < (PD.R7 : ℝ) := by exact_mod_cast (show 0 < PD.R7 by have := PD.hR7_pos; omega)
    have hdiv : (0 : ℝ) < (T.val (T.B jmax) : ℝ) / (PD.R7 : ℝ) := div_pos hBpos hR7pos
    have hnnR : (0 : ℝ) ≤ (evZ T.val w : ℝ) := by exact_mod_cast hw_nn
    rw [neg_div] at hlt
    linarith
  have h33_abs := HP.eq28_B12 hw_Vhi hw_bd hw_pr_zero
  rw [hw_ev] at h33_abs
  have h33_nn : 0 ≤ (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) := by
    have : (0 : ℝ) ≤ (evZ T.val w : ℝ) := by exact_mod_cast hw_nn
    rw [hw_ev] at this
    exact_mod_cast this
  have h33_lt : (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) <
      (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) := by
    have h1 : (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) ≤
        |(PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ)| := le_abs_self _
    have h2 : |((PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℤ) : ℝ)| =
        |(PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ)| := by push_cast; rfl
    rw [h2] at h33_abs
    linarith
  -- 不跳过任何标记 j ∈ [1, T.r]，故不取 𝒫 槽
  have hno_skip : ∀ j, 1 ≤ j → j ≤ T.r → ∀ g ∈ PD.slots ξ, j ∉ PD.μ g := by
    intro j hj1 hjr g hg hμ
    by_cases hjle : j ≤ i0
    · exact hbas.2.2.2.2.2.2.1 j hj1 hjle g hg hμ
    · by_cases hjeq : j = e0.2
      · rw [hjeq] at hμ
        exact hbas.2.2.2.2.2.1 ⟨g, hg, hμ⟩
      · by_cases hjgt : e0.2 < j
        · exact hbas.2.2.2.2.2.2.2 j hjgt hjr ⟨g, hg, hμ⟩
        · -- i0 < j < e0.2
          have hj_gt_i0 : i0 < j := by omega
          have hg_ne : g ≠ PD.last ξ := by
            intro heq; rw [heq] at hμ
            exact hlast_notD (PD.P_sub_D (PD.μ_P (PD.last ξ) ⟨j, hμ⟩))
          have hdisj := PD.slots_disj ξ g hg (PD.last ξ) (PD.last_mem ξ) hg_ne
          have hhead_le : PD.pos (PD.head g) ≤ PD.pos (PD.sparent (PD.last ξ)) := by
            rcases hdisj with h1 | h2
            · exact h1
            · have := PD.sparent_lt g
              have := (PD.slots_in ξ g hg).2
              have hhl : PD.pos (PD.head (PD.last ξ)) = PD.pos (PD.xt ξ) :=
                congrArg PD.pos (PD.head_last ξ)
              omega
          have hμ' := (PD.μ_iff g j).mp hμ
          have hsp_ge := (PD.slots_in ξ g hg).1
          have hhi := PD.hiMk_span j hj_gt_i0 hjr (PD.xs ξ) (PD.sparent (PD.last ξ))
            (le_trans hsp_ge hμ'.2.2.1) (le_trans hμ'.2.2.2 hhead_le)
          have hhiR : (T.val (T.B i0) : ℝ) ≤
              2 * (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) + 2 := by
            exact_mod_cast hhi
          have hR12 : (16 : ℝ) ≤ (PD.R12 : ℝ) := by exact_mod_cast PD.hR12_pos
          have hBi0_ge : (16 : ℤ) ≤ T.val (T.B i0) := by
            have h1 := PD.hBi0_ge
            have h2 := PD.hAi0_pos
            have h3 : (16 : ℤ) < (2 : ℤ) ^ PD.Gstar := by
              have := PD.hR6_G; have := PD.hR6_pos; have := PD.hR12_pos
              have : 16 ≤ PD.R6 * PD.R12 := by nlinarith
              exact_mod_cast (show 16 < 2 ^ PD.Gstar by omega)
            nlinarith
          have hBi0R : (16 : ℝ) ≤ (T.val (T.B i0) : ℝ) := by exact_mod_cast hBi0_ge
          have hdiv_le : (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) ≤ (T.val (T.B i0) : ℝ) / 16 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hR12
          linarith
  exact ⟨hlast_notD, hgate_col, h33_nn, h33_lt, PD.slots_no_skip_not_P ξ hno_skip⟩

open Classical in
/-- 10.2 节的末槽集合 `Sl`：`i ∉ Bad1` 的非中央段可能使用的末槽。 -/
noncomputable def Sl (HP : HiProj PD C) (hi02 : 2 ≤ i0) : Finset PD.Gate :=
  Finset.univ.filter (fun g : PD.Gate =>
    g ∉ PD.D ∧
    ∃ i ∈ (Hset (T.expData C) T.r).image Prod.snd,
      (0, i) ∉ Hset (T.expData C) T.r ∧ i ∉ Bad1 PD HP hi02 ∧
      ∃ ξ : PD.Ξ, IsNonCentralIn PD C hi02 i ξ ∧ PD.last ξ = g)

/-- 10.2 节的间隔参数 `δ = 2 B_{i0} / R12`。 -/
noncomputable def delta10 : ℝ := 2 * ((T.val (T.B i0) : ℝ) / (PD.R12 : ℝ))

/-- `Sl` 中不同末槽的小父层高两两相差至少 `δ`。 -/
lemma Sl_hsep (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0) :
    ∀ g₁ ∈ Sl PD HP hi02, ∀ g₂ ∈ Sl PD HP hi02, g₁ ≠ g₂ →
      delta10 PD ≤ |(PD.ht (PD.sparent g₁) : ℝ) - (PD.ht (PD.sparent g₂) : ℝ)| := by
  classical
  have hspan_gt : ∀ g ∈ Sl PD HP hi02,
      (T.val (T.B i0) : ℝ) / 2 < (PD.ht (PD.head g) - PD.ht (PD.sparent g) : ℝ) := by
    intro g hg
    obtain ⟨-, -, -, -, -, -, ξ, -, rfl⟩ := Finset.mem_filter.mp hg
    exact (HP.span_last_props H Bd hA1R hA1 ξ).2.2.2.2
  have hδ_le : delta10 PD ≤ (T.val (T.B i0) : ℝ) / 2 := by
    unfold delta10
    have hBi0 : (0 : ℝ) < (T.val (T.B i0) : ℝ) := by
      exact_mod_cast B_pos_high PD le_rfl H.hi0r
    have hR12 : (16 : ℝ) ≤ (PD.R12 : ℝ) := by exact_mod_cast PD.hR12_pos
    have hdiv : (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) ≤ (T.val (T.B i0) : ℝ) / 16 :=
      div_le_div_of_nonneg_left hBi0.le (by norm_num) hR12
    linarith
  intro g₁ hg₁ g₂ hg₂ hne
  have hg₁D : g₁ ∉ PD.D := (Finset.mem_filter.mp hg₁).2.1
  have hg₂D : g₂ ∉ PD.D := (Finset.mem_filter.mp hg₂).2.1
  rcases PD.head_inj_notD g₁ g₂ hg₁D hg₂D hne with h12 | h21
  · have hmono : (PD.ht (PD.head g₁) : ℝ) ≤ (PD.ht (PD.sparent g₂) : ℝ) := by
      exact_mod_cast PD.ht_mono _ _ h12
    have hsp := hspan_gt g₁ hg₁
    have habs : (PD.ht (PD.sparent g₂) : ℝ) - (PD.ht (PD.sparent g₁) : ℝ) ≤
        |(PD.ht (PD.sparent g₁) : ℝ) - (PD.ht (PD.sparent g₂) : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hmono : (PD.ht (PD.head g₂) : ℝ) ≤ (PD.ht (PD.sparent g₁) : ℝ) := by
      exact_mod_cast PD.ht_mono _ _ h21
    have hsp := hspan_gt g₂ hg₂
    have habs : (PD.ht (PD.sparent g₁) : ℝ) - (PD.ht (PD.sparent g₂) : ℝ) ≤
        |(PD.ht (PD.sparent g₁) : ℝ) - (PD.ht (PD.sparent g₂) : ℝ)| := le_abs_self _
    linarith

open Classical in
/-- 10.2 节的坏列 `Bad2`：末槽的小父离 `Xh` 中某个例外头不足 `δ / 2`。 -/
noncomputable def Bad2 (HP : HiProj PD C) (hi02 : 2 ≤ i0) : Finset ℕ :=
  ((Hset (T.expData C) T.r).image Prod.snd).filter (fun i =>
    (0, i) ∉ Hset (T.expData C) T.r ∧ i ∉ Bad1 PD HP hi02 ∧
    ∃ g ∈ Sl PD HP hi02, PD.gateCol g = i ∧
      ∃ x ∈ PD.Xh, |(PD.ht x : ℝ) - (PD.ht (PD.sparent g) : ℝ)| < delta10 PD / 2)

/-- `i ∉ Bad1 ∪ Bad2` 时，列 `i` 任一非中央外出段由其末槽唯一决定。 -/
lemma nonCentral_unique (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)
    {i : ℕ} (hi_img : i ∈ (Hset (T.expData C) T.r).image Prod.snd)
    (h0not : (0, i) ∉ Hset (T.expData C) T.r)
    (hnotB1 : i ∉ Bad1 PD HP hi02) (hnotB2 : i ∉ Bad2 PD HP hi02)
    {ξ₁ ξ₂ : PD.Ξ} (hnc₁ : IsNonCentralIn PD C hi02 i ξ₁) (hnc₂ : IsNonCentralIn PD C hi02 i ξ₂)
    (hlast : PD.last ξ₁ = PD.last ξ₂) : ξ₁ = ξ₂ := by
  classical
  have hp₁ := nonCentral_good_props PD HP H Bd hA1R hA1 hi02 hrc hColHyp hi_img h0not hnotB1 hnc₁
  have hp₂ := nonCentral_good_props PD HP H Bd hA1R hA1 hi02 hrc hColHyp hi_img h0not hnotB1 hnc₂
  have hdisj : ∀ ξ, IsNonCentralIn PD C hi02 i ξ →
      PD.last ξ ∉ PD.D → PD.gateCol (PD.last ξ) = i →
      (PD.ht (PD.sparent (PD.last ξ)) - PD.ht (PD.xs ξ) : ℝ) < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) →
      Disjoint (PD.intNodes ξ) PD.Xh := by
    intro ξ hnc hlD hgc h33
    rw [Finset.disjoint_left]
    intro x hxI hxX
    have hxh := PD.intNodes_ht ξ x hxI
    have hx1 : (PD.ht (PD.xs ξ) : ℝ) ≤ (PD.ht x : ℝ) := by exact_mod_cast hxh.1
    have hx2 : (PD.ht x : ℝ) ≤ (PD.ht (PD.sparent (PD.last ξ)) : ℝ) := by exact_mod_cast hxh.2
    have hdist : |(PD.ht x : ℝ) - (PD.ht (PD.sparent (PD.last ξ)) : ℝ)| < delta10 PD / 2 := by
      rw [abs_of_nonpos (by linarith)]
      unfold delta10
      linarith
    have hgSl : PD.last ξ ∈ Sl PD HP hi02 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlD, i, hi_img, h0not, hnotB1, ξ, hnc, rfl⟩
    exact hnotB2 (Finset.mem_filter.mpr ⟨hi_img, h0not, hnotB1, PD.last ξ, hgSl, hgc, x, hxX, hdist⟩)
  exact PD.unique_of_no_Xh ξ₁ ξ₂ hlast hp₁.1 hp₁.2.2.2.2 hp₂.2.2.2.2
    (hdisj ξ₁ hnc₁ hp₁.1 hp₁.2.1 hp₁.2.2.2.1) (hdisj ξ₂ hnc₂ hp₂.1 hp₂.2.1 hp₂.2.2.2.1)

/-! ## 三、第 7 节：`U(t)` 低端坐标单调性、流家族 `F i j` 与首次出现段 `fo` -/

/-- 同次转移中两个截断满足 `pres t0 ⊆ pres t` 时，`U(t) - U(t0)` 在所有 `B_j (j ≤ col t)` 上坐标非负。 -/
lemma U_cz_mono (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    {t0 t : T.Tr} (hi : 1 ≤ T.col t) (hcol : T.col t0 = T.col t) (hsub : T.pres t0 ⊆ T.pres t) :
    (∀ p ∈ T.PosSet (T.col t + 1), p ∈ C.Bs → 0 ≤ C.cz (T.e (T.U t) - T.e (T.U t0)) p) := by
  classical
  set i := T.col t with hidef
  have hir : i ≤ T.r := T.col_le t
  have hPos : ∀ y : Option T.σ → ℝ, (∀ p ∈ T.PosSet (i + 1), 0 < y p) →
      ∀ j', 1 ≤ j' → j' ≤ i → ∀ p ∈ T.PosSet j', 0 < y p := by
    intro y hy j' _ hj' p hp
    apply hy
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp hp
    exact T.mem_PosSet.mpr ⟨q, hq1, by omega, rfl⟩
  have hBpos : ∀ j', 1 ≤ j' → j' ≤ i → some (T.B j') ∈ T.PosSet (i + 1) := fun j' h1 h2 =>
    T.mem_PosSet.mpr ⟨j', h1, by omega, rfl⟩
  have hJ : ∀ j' ∈ (T.fracPair t0 t).J, 1 ≤ j' ∧ j' ≤ i := fun j' hj' => by simpa using hj'
  have hIJ : ∀ π ∈ (T.fracPair t0 t).P, ∀ j' ∈ (T.fracPair t0 t).I π, 1 ≤ j' ∧ j' ≤ i := by
    intro π _ j' hj'
    simp only [fracPair_I, Finset.mem_filter] at hj'
    exact hj'.2
  have res := C.step_positivity H.hnone (T.fracPair t0 t) (T.PosSet (i + 1)) (T.none_not_mem_PosSet _)
    (by
      intro y hy hpos
      apply T.fracPair_transfer Bd t0 t hcol hsub
      intro j' hj'
      rw [fracPair_Den]
      obtain ⟨h1, h2⟩ := hJ j' hj'
      exact (good_pos H.hnone H.hB h1 (by omega) (H.hgood j' h1 (by omega)) y hy
        (hPos y hpos j' h1 h2)).ne')
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [fracPair_Num, z_eB H.hnone (H.hB j' h1 (by omega)) y hy]
      exact hpos _ (hBpos j' h1 h2))
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [fracPair_Num, z_eB H.hnone (H.hB j' h1 (by omega)) y hy]
      exact hpos _ (hBpos j' h1 h2))
    (by
      intro y hy hpos π hπ j' hj'
      obtain ⟨h1, h2⟩ := hIJ π hπ j' hj'
      rw [fracPair_Den]
      exact good_pos H.hnone H.hB h1 (by omega) (H.hgood j' h1 (by omega)) y hy (hPos y hpos j' h1 h2))
  simpa only [fracPair_F] using res.1.2.1

/-- `colFlow` 中低端行的 `h s` 等于 `C.cz (T.e (T.U t)) (T.lowB s)`。 -/
lemma colFlow_h_eq (H : Low T C i0) {i : ℕ} (hi0 : i0 ≤ i) (hir : i ≤ T.r) (hi02 : 2 ≤ i0)
    (t : T.Tr) (s : Fin (i0 - 1)) :
    (colFlow C i0 i hi02 t).h s = (C.cz (T.e (T.U t)) (T.lowB s) : ℝ) := by
  show (C.cz (T.e (T.U t) - T.e (T.B i)) (T.lowB s) : ℝ) = _
  rw [C.cz_sub]
  have hBi := H.hB i (by omega) hir
  have hBs := H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega)
  have hne : some (T.B i) ≠ T.lowB s := fun h => by
    have := H.hBinj i (s.1 + 1) (by omega) hir (by omega) (by have := H.hi0r; omega)
      (Option.some_injective _ h)
    have := s.2; omega
  rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
    show T.lowB s = some (T.B (s.1 + 1)) from rfl, C.cz_unit hBi hBs,
    if_neg (by simpa [lowB] using hne), sub_zero]

/-- 统一的低端箱宽向量 `kVec`。 -/
noncomputable def kVec (C : Coords T.val PD.Rr) : Fin (i0 - 1) → ℕ :=
  fun s => ⌊kk C (s.1 + 1)⌋₊

/-- 空平衡流（用于非目标列或超界段编号）。 -/
noncomputable def emptyFlow (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) : FlowData (i0 - 1) T.Term where
  k := kVec PD C
  h := 0
  T := ∅
  c _ := 1
  f _ _ := 0
  p _ := ⟨0, by omega⟩

lemma emptyFlow_pos (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0) :
    (emptyFlow PD C hi02).Pos :=
  ⟨fun s => (kk_floor H Bd hA1R hA1 s).2, fun _ h => absurd h (Finset.notMem_empty _)⟩

lemma emptyFlow_balanced (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0) :
    (emptyFlow PD C hi02).Balanced := by
  apply FlowData.balanced_of_eq25 _ (emptyFlow_pos PD H Bd hA1R hA1 hi02)
  intro X _
  simp [emptyFlow, mono]

open Classical in
/-- 第 7 节各列各段的流家族 `F i j`。 -/
noncomputable def Ffam (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i j : ℕ) :
    FlowData (i0 - 1) T.Term :=
  if i ∈ (Hset (T.expData C) T.r).image Prod.snd ∧ (0, i) ∉ Hset (T.expData C) T.r ∧ j < PD.nrun i then
    colFlow C i0 i hi02 (PD.run i j)
  else
    emptyFlow PD C hi02

/-- 若 `(s + 1, i) ∈ Hset` 且 `(0, i) ∉ Hset`，则存在 `j < PD.nrun i` 使 `(Ffam i j).h s > 0`。 -/
lemma exists_run_h_pos (H : Low T C i0) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    {s : Fin (i0 - 1)} {i : ℕ}
    (he : (s.1 + 1, i) ∈ Hset (T.expData C) T.r) (h0 : (0, i) ∉ Hset (T.expData C) T.r) :
    ∃ j, j < PD.nrun i ∧ 0 < (Ffam PD C hi02 i j).h s := by
  have hi0 : i0 ≤ i := (hrc _ he).2
  have hir : i ≤ T.r := (mem_Hset.mp he).2.1
  have hApos : 0 < C.cz (T.e (T.A (i + 1))) (T.lowB s) := by
    have hpos := (mem_Hset.mp he).2.2
    have hlt : s.1 + 1 < i := by have := s.2; omega
    show 0 < C.cz (T.e (T.A (i + 1))) (some (T.B (s.1 + 1)))
    rw [← T.expData_h (C := C) (by omega) hlt hir]
    exact hpos
  obtain ⟨k, hk⟩ := PD.en_rel i hi0 hir
  have hBs := H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega)
  have hrel := C.coord_rel hk hBs
  change C.cz (T.e (T.U (T.en i)) - (2 ^ k : ℤ) • T.e (T.U (if PD.nrun i = 0 then T.st i
    else PD.run i (PD.nrun i - 1)))) (T.lowB s) = 0 at hrel
  rw [C.cz_sub, C.cz_smul, T.U_en i hir] at hrel
  have hpos_last : 0 < C.cz (T.e (T.U (if PD.nrun i = 0 then T.st i
      else PD.run i (PD.nrun i - 1)))) (T.lowB s) := by
    have h2k : (0 : ℚ) < ((2 ^ k : ℤ) : ℚ) := by positivity
    nlinarith
  have hnrun_pos : 0 < PD.nrun i := by
    by_contra hz
    have h0' : PD.nrun i = 0 := by omega
    rw [if_pos h0', T.U_st i (by omega) hir] at hpos_last
    have hBi := H.hB i (by omega) hir
    have hne : some (T.B i) ≠ T.lowB s := fun h => by
      have := H.hBinj i (s.1 + 1) (by omega) hir (by omega) (by have := H.hi0r; omega)
        (Option.some_injective _ h)
      have := s.2; omega
    rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
      show T.lowB s = some (T.B (s.1 + 1)) from rfl, C.cz_unit hBi hBs,
      if_neg (by simpa [lowB] using hne)] at hpos_last
    exact lt_irrefl 0 hpos_last
  rw [if_neg (by omega)] at hpos_last
  refine ⟨PD.nrun i - 1, by omega, ?_⟩
  have himg : i ∈ (Hset (T.expData C) T.r).image Prod.snd := Finset.mem_image_of_mem _ he
  unfold Ffam
  rw [if_pos ⟨himg, h0, by omega⟩, colFlow_h_eq PD H hi0 hir hi02]
  exact_mod_cast hpos_last

open Classical in
/-- 对 `(p, i)` 首次使低端行 `p` 活跃的段编号 `fo (p, i)`。 -/
noncomputable def foFun (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (e : ℕ × ℕ) : ℕ :=
  if h : ∃ hs : e.1 - 1 < i0 - 1, ∃ j, j < PD.nrun e.2 ∧
      0 < (Ffam PD C hi02 e.2 j).h ⟨e.1 - 1, hs⟩ then
    Nat.find h.choose_spec
  else 0

lemma Ffam_props (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    (∀ i j, (Ffam PD C hi02 i j).k = kVec PD C) ∧
    (∀ i j, (Ffam PD C hi02 i j).Pos) ∧
    (∀ i j, (Ffam PD C hi02 i j).Balanced) ∧
    (∀ e, e ∈ Hset (T.expData C) T.r → 1 ≤ e.1 → (0, e.2) ∉ Hset (T.expData C) T.r →
      foFun PD C hi02 e < PD.nrun e.2) ∧
    (∀ (s : Fin (i0 - 1)) i, (s.1 + 1, i) ∈ Hset (T.expData C) T.r →
      (0, i) ∉ Hset (T.expData C) T.r →
      0 < (Ffam PD C hi02 i (foFun PD C hi02 (s.1 + 1, i))).h s) ∧
    (∀ i j (s : Fin (i0 - 1)), 0 < (Ffam PD C hi02 i j).h s →
      (s.1 + 1, i) ∈ Hset (T.expData C) T.r) ∧
    (∀ (s : Fin (i0 - 1)) i j', (s.1 + 1, i) ∈ Hset (T.expData C) T.r →
      (0, i) ∉ Hset (T.expData C) T.r → j' < foFun PD C hi02 (s.1 + 1, i) →
      (Ffam PD C hi02 i j').h s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; unfold Ffam; split_ifs <;> rfl
  · intro i j; unfold Ffam; split_ifs
    · exact colFlow_pos H Bd hA1R hA1 hi02 _
    · exact emptyFlow_pos PD H Bd hA1R hA1 hi02
  · intro i j; unfold Ffam; split_ifs with h
    · obtain ⟨himg, h0, hjn⟩ := h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himg
      exact colFlow_balanced H (hColHyp _ (hrc e he).2 (mem_Hset.mp he).2.1 h0) Bd hA1R hA1 hi02
        (PD.run_col _ j hjn)
    · exact emptyFlow_balanced PD H Bd hA1R hA1 hi02
  · intro e he he1 h0
    have hpi0 := (hrc e he).1
    let s : Fin (i0 - 1) := ⟨e.1 - 1, by omega⟩
    have he' : (s.1 + 1, e.2) ∈ Hset (T.expData C) T.r := by
      have : s.1 + 1 = e.1 := by dsimp only [s]; omega
      rwa [this]
    have hex_j := exists_run_h_pos PD H hi02 hrc he' h0
    have hex : ∃ hs : e.1 - 1 < i0 - 1, ∃ j, j < PD.nrun e.2 ∧
        0 < (Ffam PD C hi02 e.2 j).h ⟨e.1 - 1, hs⟩ := ⟨by omega, hex_j⟩
    unfold foFun; rw [dif_pos hex]
    exact (Nat.find_spec hex.choose_spec).1
  · intro s i he h0
    have hex_j := exists_run_h_pos PD H hi02 hrc he h0
    have hex : ∃ hs : (s.1 + 1) - 1 < i0 - 1, ∃ j, j < PD.nrun i ∧
        0 < (Ffam PD C hi02 i j).h ⟨(s.1 + 1) - 1, hs⟩ := by
      refine ⟨by have := s.2; omega, ?_⟩
      simpa only [show (⟨(s.1 + 1) - 1, by have := s.2; omega⟩ : Fin (i0 - 1)) = s from
        Fin.ext (by simp)] using hex_j
    unfold foFun; rw [dif_pos hex]
    have hsp := (Nat.find_spec hex.choose_spec).2
    simpa only [show (⟨(s.1 + 1) - 1, hex.choose⟩ : Fin (i0 - 1)) = s from Fin.ext (by simp)] using hsp
  · intro i j s hpos
    unfold Ffam at hpos
    split_ifs at hpos with h
    · obtain ⟨himg, h0, hjn⟩ := h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himg
      have hi0 := (hrc e he).2
      have hir := (mem_Hset.mp he).2.1
      rw [colFlow_h_eq PD H hi0 hir hi02] at hpos
      have hcol_run := PD.run_col e.2 j hjn
      have hcol_en := T.col_en e.2 hir
      have hmono := U_cz_mono PD H Bd (t0 := PD.run e.2 j) (t := T.en e.2)
        (by rw [hcol_en]; omega) (by rw [hcol_run, hcol_en]) (PD.run_en e.2 j hjn)
        (T.lowB s) (by rw [hcol_en]; exact T.mem_PosSet.mpr ⟨s.1 + 1, by omega, by have := s.2; omega, rfl⟩)
        (H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega))
      rw [C.cz_sub, T.U_en e.2 hir] at hmono
      have hposQ : (0 : ℚ) < C.cz (T.e (T.U (PD.run e.2 j))) (T.lowB s) := by exact_mod_cast hpos
      have hApos : (0 : ℚ) < C.cz (T.e (T.A (e.2 + 1))) (T.lowB s) := by linarith
      rw [mem_Hset]
      refine ⟨by have := s.2; omega, hir, ?_⟩
      rw [T.expData_h (C := C) (by omega) (by have := s.2; omega) hir]
      exact hApos
    · simp [emptyFlow] at hpos
  · intro s i j' he h0 hlt
    have hex_j := exists_run_h_pos PD H hi02 hrc he h0
    have hex : ∃ hs : (s.1 + 1) - 1 < i0 - 1, ∃ j, j < PD.nrun i ∧
        0 < (Ffam PD C hi02 i j).h ⟨(s.1 + 1) - 1, hs⟩ := by
      refine ⟨by have := s.2; omega, ?_⟩
      simpa only [show (⟨(s.1 + 1) - 1, by have := s.2; omega⟩ : Fin (i0 - 1)) = s from
        Fin.ext (by simp)] using hex_j
    unfold foFun at hlt; rw [dif_pos hex] at hlt
    have hnot := Nat.find_min hex.choose_spec hlt
    have hjn_fo := (Nat.find_spec hex.choose_spec).1
    have hjn' : j' < PD.nrun i := lt_trans hlt hjn_fo
    have hnot_pos : ¬ 0 < (Ffam PD C hi02 i j').h s := by
      intro hp
      apply hnot
      refine ⟨hjn', ?_⟩
      simpa only [show (⟨(s.1 + 1) - 1, hex.choose⟩ : Fin (i0 - 1)) = s from Fin.ext (by simp)] using hp
    have himg : i ∈ (Hset (T.expData C) T.r).image Prod.snd := Finset.mem_image_of_mem _ he
    have hi0 := (hrc _ he).2
    have hir := (mem_Hset.mp he).2.1
    have hnn : 0 ≤ (Ffam PD C hi02 i j').h s := by
      unfold Ffam; rw [if_pos ⟨himg, h0, hjn'⟩]
      have hcol := PD.run_col i j' hjn'
      have hts := (trunc_shape H.hnone H.hB Bd (PD.run i j') (by rw [hcol]; omega)
        (fun j₁ hj₁ hjc => H.hgood j₁ hj₁ (by rw [hcol] at hjc; omega))).1.2.1
      rw [hcol] at hts
      have hqnn := hts (T.lowB s) (T.mem_PosSet.mpr ⟨s.1 + 1, by omega, by have := s.2; omega, rfl⟩)
        (H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega))
      show (0 : ℝ) ≤ (C.cz (T.e (T.U (PD.run i j')) - T.e (T.B i)) (T.lowB s) : ℝ)
      exact_mod_cast hqnn
    linarith

/-- 可比较坐标 `s` 上，`(25)` 中任一项的高端短串小项的 `lowB s` 坐标必为零。 -/
lemma shT_cz_zero_of_cmp (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)
    {i j : ℕ} (himg : i ∈ (Hset (T.expData C) T.r).image Prod.snd)
    (h0 : (0, i) ∉ Hset (T.expData C) T.r) (hjn : j < PD.nrun i)
    {π : T.Term} (hπ : π ∈ (colFlow C i0 i hi02 (PD.run i j)).T)
    {s : Fin (i0 - 1)}
    (hcmp : ((s.1 + 1, i) ∈ Hset (T.expData C) T.r ∧ foFun PD C hi02 (s.1 + 1, i) = j) ∨
      (Ffam PD C hi02 i j).h s = 0)
    {x : T.Tr × ℕ} (hx : x ∈ PD.shT π) :
    C.cz (T.e (T.U x.1)) (T.lowB s) = 0 := by
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp himg
  have hi0 := (hrc e0 he0).2
  have hir := (mem_Hset.mp he0).2.1
  have K := hColHyp e0.2 hi0 hir h0
  have hcol := PD.run_col e0.2 j hjn
  have hprops := HP.term_exc_props H Bd hA1R hA1 K hi02 hcol hπ
  have hxcol : T.col x.1 = e0.2 := hprops.1 x hx
  have hπpres : π ∈ T.pres (PD.run e0.2 j) := by
    have hnew := (Finset.mem_filter.mp hπ).1
    unfold newTerms at hnew
    rw [hcol, if_neg (by omega)] at hnew
    exact (Finset.mem_sdiff.mp hnew).1
  have hBs := H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega)
  have hBi := H.hB e0.2 (by omega) hir
  rcases PD.sh_run e0.2 j hjn π hπpres x hx hxcol with hst | ⟨j', hj'lt, hj'eq⟩
  · rw [hst, T.U_st e0.2 (by omega) hir]
    have hne : some (T.B e0.2) ≠ T.lowB s := fun h => by
      have := H.hBinj e0.2 (s.1 + 1) (by omega) hir (by omega) (by have := H.hi0r; omega)
        (Option.some_injective _ h)
      have := s.2; omega
    rw [show T.e (T.B e0.2) = Pi.single (some (T.B e0.2)) 1 from rfl,
      show T.lowB s = some (T.B (s.1 + 1)) from rfl, C.cz_unit hBi hBs,
      if_neg (by simpa [lowB] using hne)]
  · rw [hj'eq]
    have hj'n : j' < PD.nrun e0.2 := lt_trans hj'lt hjn
    have hFzero : (Ffam PD C hi02 e0.2 j').h s = 0 := by
      rcases hcmp with ⟨heS, hfo⟩ | hhz
      · exact (Ffam_props PD H Bd hA1R hA1 hi02 hrc hColHyp).2.2.2.2.2.2 s e0.2 j' heS h0
          (hfo.symm ▸ hj'lt)
      · have hnn : 0 ≤ (Ffam PD C hi02 e0.2 j').h s := by
          unfold Ffam; rw [if_pos ⟨himg, h0, hj'n⟩]
          have hcol' := PD.run_col e0.2 j' hj'n
          have hts := (trunc_shape H.hnone H.hB Bd (PD.run e0.2 j') (by rw [hcol']; omega)
            (fun j₁ hj₁ hjc => H.hgood j₁ hj₁ (by rw [hcol'] at hjc; omega))).1.2.1
          rw [hcol'] at hts
          have hqnn := hts (T.lowB s) (T.mem_PosSet.mpr ⟨s.1 + 1, by omega, by have := s.2; omega, rfl⟩) hBs
          show (0 : ℝ) ≤ (C.cz (T.e (T.U (PD.run e0.2 j')) - T.e (T.B e0.2)) (T.lowB s) : ℝ)
          exact_mod_cast hqnn
        have hle : (Ffam PD C hi02 e0.2 j').h s ≤ (Ffam PD C hi02 e0.2 j).h s := by
          unfold Ffam; rw [if_pos ⟨himg, h0, hj'n⟩, if_pos ⟨himg, h0, hjn⟩,
            colFlow_h_eq PD H hi0 hir hi02, colFlow_h_eq PD H hi0 hir hi02]
          have hmono := U_cz_mono PD H Bd (t0 := PD.run e0.2 j') (t := PD.run e0.2 j)
            (by rw [hcol]; omega) (by rw [PD.run_col e0.2 j' hj'n, hcol])
            (PD.run_mono e0.2 j' j hj'lt.le hjn) (T.lowB s)
            (by rw [hcol]; exact T.mem_PosSet.mpr ⟨s.1 + 1, by omega, by have := s.2; omega, rfl⟩) hBs
          rw [C.cz_sub] at hmono
          have : C.cz (T.e (T.U (PD.run e0.2 j'))) (T.lowB s) ≤
              C.cz (T.e (T.U (PD.run e0.2 j))) (T.lowB s) := by linarith
          exact_mod_cast this
        linarith
    unfold Ffam at hFzero
    rw [if_pos ⟨himg, h0, hj'n⟩, colFlow_h_eq PD H hi0 hir hi02] at hFzero
    exact_mod_cast hFzero

/-! ## 四、第 11 节开头：`GapRows` 与 `hdp` -/

open Classical in
/-- 第 11 节开头：列 `i` 按空档略去的行（每个非中央段的两端点各至多涉及一行）。 -/
noncomputable def GapRows (HP : HiProj PD C) (hi02 : 2 ≤ i0) (i : ℕ) : Finset ℕ :=
  if i ∈ (Hset (T.expData C) T.r).image Prod.snd ∧ (0, i) ∉ Hset (T.expData C) T.r ∧
      i ∉ Bad1 PD HP hi02 ∧ i ∉ Bad2 PD HP hi02 then
    (Finset.univ.filter fun g : PD.Gate => PD.gateCol g = i).biUnion fun g =>
      if h : ∃ ξ : PD.Ξ, IsNonCentralIn PD C hi02 i ξ ∧ PD.last ξ = g then
        let sd := decide (PD.pos (PD.xt h.choose) < PD.midPos)
        {pFromEnd PD (PD.xs h.choose) sd, pFromEnd PD (PD.xt h.choose) sd}
      else ∅
  else ∅

lemma card_GapRows_le (HP : HiProj PD C) (hi02 : 2 ≤ i0) (i : ℕ) :
    (GapRows PD HP hi02 i).card ≤ 2 * PD.dp i := by
  classical
  unfold GapRows
  split_ifs with h
  · calc ((Finset.univ.filter fun g : PD.Gate => PD.gateCol g = i).biUnion _).card
        ≤ ∑ g ∈ Finset.univ.filter (fun g : PD.Gate => PD.gateCol g = i),
            (if h' : ∃ ξ : PD.Ξ, IsNonCentralIn PD C hi02 i ξ ∧ PD.last ξ = g then
              ({pFromEnd PD (PD.xs h'.choose) (decide (PD.pos (PD.xt h'.choose) < PD.midPos)),
                pFromEnd PD (PD.xt h'.choose) (decide (PD.pos (PD.xt h'.choose) < PD.midPos))} : Finset ℕ)
             else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ Finset.univ.filter (fun g : PD.Gate => PD.gateCol g = i), 2 := by
          apply Finset.sum_le_sum; intro g _
          split_ifs
          · exact Finset.card_le_two
          · simp
      _ = 2 * (Finset.univ.filter fun g : PD.Gate => PD.gateCol g = i).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * PD.dp i := Nat.mul_le_mul_left 2 (PD.card_gateCol_le i)
  · simp

lemma mem_GapRows_of_nonCentral (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)
    {i : ℕ} (himg : i ∈ (Hset (T.expData C) T.r).image Prod.snd)
    (h0 : (0, i) ∉ Hset (T.expData C) T.r)
    (hnotB1 : i ∉ Bad1 PD HP hi02) (hnotB2 : i ∉ Bad2 PD HP hi02)
    {ξ : PD.Ξ} (hnc : IsNonCentralIn PD C hi02 i ξ) :
    pFromEnd PD (PD.xs ξ) (decide (PD.pos (PD.xt ξ) < PD.midPos)) ∈ GapRows PD HP hi02 i ∧
    pFromEnd PD (PD.xt ξ) (decide (PD.pos (PD.xt ξ) < PD.midPos)) ∈ GapRows PD HP hi02 i := by
  classical
  have hgp := nonCentral_good_props PD HP H Bd hA1R hA1 hi02 hrc hColHyp himg h0 hnotB1 hnc
  have hex : ∃ ξ' : PD.Ξ, IsNonCentralIn PD C hi02 i ξ' ∧ PD.last ξ' = PD.last ξ := ⟨ξ, hnc, rfl⟩
  have hch : hex.choose = ξ :=
    nonCentral_unique PD HP H Bd hA1R hA1 hi02 hrc hColHyp himg h0 hnotB1 hnotB2
      hex.choose_spec.1 hnc hex.choose_spec.2
  have hgmem : PD.last ξ ∈ Finset.univ.filter (fun g : PD.Gate => PD.gateCol g = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp.2.1⟩
  unfold GapRows
  rw [if_pos ⟨himg, h0, hnotB1, hnotB2⟩]
  constructor
  · exact Finset.mem_biUnion.mpr ⟨PD.last ξ, hgmem, by
      rw [dif_pos hex, hch]; exact Finset.mem_insert_self _ _⟩
  · exact Finset.mem_biUnion.mpr ⟨PD.last ξ, hgmem, by
      rw [dif_pos hex, hch]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

lemma sum_dp_le (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2) (hi0 : 1 ≤ i0) :
    ∑ i ∈ (Hset (T.expData C) T.r).image Prod.snd, PD.dp i ≤ 2 ^ 300 * K := by
  have hsub : (Hset (T.expData C) T.r).image Prod.snd ⊆ Icc 1 T.r := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨by have := (hrc e he).2; omega, (mem_Hset.mp he).2.1⟩
  exact le_trans (Finset.sum_le_sum_of_subset hsub) PD.hdp

/-! ## 五、第 11.1 节：行/列标签、`RowModel` 与列表/桥接工具 -/

/-- `⌊λ / 1000⌋₊`，列标签中非中央末槽集合的编码容量。 -/
noncomputable def M1000 : ℕ := ⌊S9_12.lam q / 1000⌋₊

/-- 行标签类型：与 `Bnd PD` 同构，包含 `none` 兜底值。 -/
abbrev RL (PD : PathData T i0) := Bnd PD

/-- 列标签类型：`none` 或 `(远端 b, 所在侧, 非中央末槽集合编码)`。 -/
abbrev CL (PD : PathData T i0) :=
  Option (({x : PD.Node // x ∈ PD.Ends} × Bool) × Finset (Fin M1000))

lemma card_RL_le : (Fintype.card (RL PD) : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4 :=
  card_Bnd_le PD

lemma card_CL_le :
    (Fintype.card (CL PD) : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000) := by
  have hcard : Fintype.card (CL PD) = 1 + 2 * PD.Ends.card * 2 ^ M1000 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_bool, Fintype.card_finset, Fintype.card_fin]
    ring
  rw [hcard]; push_cast
  have hq1 : 1 ≤ q := one_le_q H30_q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := by
    have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    exact_mod_cast this
  have h2M : (2 : ℝ) ^ M1000 ≤ (q : ℝ) ^ ((100 : ℝ) / 100000) := by
    have hfl : (M1000 : ℝ) ≤ S9_12.lam q / 1000 :=
      Nat.floor_le (div_nonneg (S9_12.lam_nonneg H30_q) (by norm_num))
    calc (2 : ℝ) ^ M1000
        = (2 : ℝ) ^ ((M1000 : ℕ) : ℝ) := (Real.rpow_natCast 2 M1000).symm
      _ ≤ (2 : ℝ) ^ (S9_12.lam q / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
      _ = ((2 : ℝ) ^ (Real.logb 2 (q : ℝ))) ^ ((1 : ℝ) / 1000) := by
          unfold S9_12.lam; rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (q : ℝ) ^ ((100 : ℝ) / 100000) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hq_pos]; congr 1; norm_num
  have hq_rpow : (q : ℝ) ^ 4 * (q : ℝ) ^ ((100 : ℝ) / 100000) =
      (q : ℝ) ^ ((400100 : ℝ) / 100000) := by
    rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_add hq_pos]
    congr 1; norm_num
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((400100 : ℝ) / 100000) := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ ((100 : ℝ) / 100000) :=
      Real.one_le_rpow (by exact_mod_cast hq1) (by norm_num)
    rw [← hq_rpow]; nlinarith
  have hE := PD.ends_card
  have hKlt : (K : ℝ) < 3 * (q : ℝ) ^ 4 := by exact_mod_cast K_lt
  have hp1 : (2 : ℝ) ^ 340 ≤ (2 : ℝ) ^ 990 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ 990 := one_le_pow₀ (by norm_num)
  have hpow : (6 : ℝ) * (2 : ℝ) ^ 340 + 1 ≤ (2 : ℝ) ^ 1000 := by
    calc (6 : ℝ) * (2 : ℝ) ^ 340 + 1
        ≤ 6 * (2 : ℝ) ^ 990 + (2 : ℝ) ^ 990 := by gcongr
      _ = 7 * (2 : ℝ) ^ 990 := by ring
      _ ≤ (2 : ℝ) ^ 10 * (2 : ℝ) ^ 990 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ 1000 := by rw [← pow_add]
  have h1 : 2 * (PD.Ends.card : ℝ) ≤ 6 * (2 : ℝ) ^ 340 * (q : ℝ) ^ 4 := by
    calc 2 * (PD.Ends.card : ℝ)
        ≤ 2 * ((2 : ℝ) ^ 340 * (K : ℝ)) := by gcongr
      _ ≤ 2 * ((2 : ℝ) ^ 340 * (3 * (q : ℝ) ^ 4)) := by gcongr
      _ = 6 * (2 : ℝ) ^ 340 * (q : ℝ) ^ 4 := by ring
  calc (1 : ℝ) + 2 * (PD.Ends.card : ℝ) * (2 : ℝ) ^ M1000
      ≤ (q : ℝ) ^ ((400100 : ℝ) / 100000) +
          (6 * (2 : ℝ) ^ 340 * (q : ℝ) ^ 4) * (q : ℝ) ^ ((100 : ℝ) / 100000) := by
        exact add_le_add hq_ge1 (mul_le_mul h1 h2M (by positivity) (by positivity))
    _ = ((6 : ℝ) * (2 : ℝ) ^ 340 + 1) * (q : ℝ) ^ ((400100 : ℝ) / 100000) := by
        rw [mul_assoc, hq_rpow]; ring
    _ ≤ (2 : ℝ) ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)

/-- 11.1 节的行模型 `RowModel (i0 - 1) PD.Node PD.Ω (RL PD)`。 -/
noncomputable def mkRM (C : Coords T.val PD.Rr) :
    RowModel (i0 - 1) PD.Node PD.Ω (RL PD) where
  Lp u v := Finset.univ.filter (fun o : PD.Ω => PD.os o = u ∧ PD.ot o = v)
  cost o s := (C.cz (PD.dl o) (T.lowB s) : ℝ)
  Mand u w v := PD.Mand u w v ∨ (u = w ∧ u = PD.src) ∨ (w = v ∧ v = PD.snk)
  split₁ := by
    intro u w v hm o ho
    obtain ⟨hos, hot⟩ := (Finset.mem_filter.mp ho).2
    rcases hm with hM | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨o₁, o₂, hs₁, ht₁, hs₂, ht₂, hdl⟩ := PD.split u w v hM o hos hot
      refine ⟨o₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁, ht₁⟩,
        o₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂, ht₂⟩, ?_⟩
      funext s; simp only [Pi.add_apply, hdl, C.cz_add]; push_cast; rfl
    · obtain ⟨o₁, hs₁, ht₁⟩ := PD.Lsrc PD.src PD.Lconn_src
      refine ⟨o₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁, ht₁⟩, o, ho, ?_⟩
      funext s
      have hz := PD.dl_self o₁ (hs₁.trans ht₁.symm)
      simp only [Pi.add_apply, hz]
      have hc0 : C.cz (0 : ZV T.σ) (T.lowB s) = 0 := by
        have h0 := C.cz_add 0 0 (T.lowB s); rw [add_zero] at h0; linarith
      rw [hc0]; simp
    · obtain ⟨o₂, hs₂, ht₂⟩ := PD.Lsnk PD.snk PD.Lconn_snk
      refine ⟨o, ho, o₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂, ht₂⟩, ?_⟩
      funext s
      have hz := PD.dl_self o₂ (hs₂.trans ht₂.symm)
      simp only [Pi.add_apply, hz]
      have hc0 : C.cz (0 : ZV T.σ) (T.lowB s) = 0 := by
        have h0 := C.cz_add 0 0 (T.lowB s); rw [add_zero] at h0; linarith
      rw [hc0]; simp
  split₂ := by
    intro u w v hm o₁ ho₁ o₂ ho₂
    obtain ⟨hs₁, ht₁⟩ := (Finset.mem_filter.mp ho₁).2
    obtain ⟨hs₂, ht₂⟩ := (Finset.mem_filter.mp ho₂).2
    obtain ⟨o, hs, ht, hdl⟩ := PD.concat o₁ o₂ (ht₁.trans hs₂.symm)
    refine ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.trans hs₁, ht.trans ht₂⟩, ?_⟩
    funext s; simp only [Pi.add_apply, hdl, C.cz_add]; push_cast; rfl
  src := PD.src
  snk := PD.snk
  nodeOf
    | some (x, _) => x.1
    | none => PD.src
  leftA
    | some (_, side) => side
    | none => true
  κA
    | some (x, side) => fun s =>
        if side then -(C.cz (PD.hZ x.1) (T.lowB s) : ℝ) else (C.cz (PD.hZ x.1) (T.lowB s) : ℝ)
    | none => fun _ => 0

open Classical in
/-- 行标签到行号 `Fin (i0 - 1)` 的映射。 -/
noncomputable def rowOfFun (hi02 : 2 ≤ i0) : RL PD → Fin (i0 - 1)
  | some (x, side) => ⟨min (pFromEnd PD x.1 side - 1) (i0 - 2), by omega⟩
  | none => ⟨0, by omega⟩

open Classical in
/-- 列标签到列号 `ℕ` 的映射：由远端 `b` 唯一确定列号。 -/
noncomputable def colOfFun : CL PD → ℕ
  | some ((b, _), _) =>
      if h : ∃ i, i0 ≤ i ∧ i ≤ T.r ∧ IsFar PD i b.1 ∧
          distMid PD b.1 < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) then h.choose else 0
  | none => 0

open Classical in
/-- 把列 `i`（当 `dp i ≤ λ/1000`）的门单射编码进 `Fin M1000`。 -/
noncomputable def encGate (i : ℕ) (hdp : (PD.dp i : ℝ) ≤ S9_12.lam q / 1000) :
    {g : PD.Gate // g ∈ Finset.univ.filter (fun g : PD.Gate => PD.gateCol g = i)} ↪ Fin M1000 :=
  have hle : (Finset.univ.filter fun g : PD.Gate => PD.gateCol g = i).card ≤ M1000 :=
    le_trans (PD.card_gateCol_le i) (Nat.le_floor hdp)
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hle))

/-- 严格递增键值的无重复列表由其元素集合唯一确定。 -/
lemma pairwise_lt_unique {α : Type*} (f : α → ℕ) :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise (fun x y => f x < f y) →
      l₂.Pairwise (fun x y => f x < f y) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, hp₁, hp₂, h => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      by_contra hne
      have ha2 : a ∈ t₂ := by
        rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | h'
        · exact absurd rfl hne
        · exact h'
      have hb1 : b ∈ t₁ := by
        rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | h'
        · exact absurd rfl hne
        · exact h'
      have := hp₁.1 b hb1
      have := hp₂.1 a ha2
      omega
    subst hab
    congr 1
    apply pairwise_lt_unique f hp₁.2 hp₂.2
    intro x
    have hxa1 : a ∉ t₁ := fun hx => lt_irrefl _ (hp₁.1 a hx)
    have hxa2 : a ∉ t₂ := fun hx => lt_irrefl _ (hp₂.1 a hx)
    constructor
    · intro hx
      have hne : x ≠ a := fun heq => hxa1 (heq ▸ hx)
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with rfl | h'
      · exact absurd rfl hne
      · exact h'
    · intro hx
      have hne : x ≠ a := fun heq => hxa2 (heq ▸ hx)
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with rfl | h'
      · exact absurd rfl hne
      · exact h'

open Classical in
/-- 把外出段有限集按 `pos (xs ·)` 严格升序排成列表（若存在）。 -/
noncomputable def sortedExc (S : Finset PD.Ξ) : List PD.Ξ :=
  if h : ∃ l : List PD.Ξ, l.Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) ∧
      ∀ x, x ∈ l ↔ x ∈ S then
    h.choose
  else []

lemma sortedExc_eq {S : Finset PD.Ξ} {l : List PD.Ξ}
    (hp : l.Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)))
    (hmem : ∀ x, x ∈ l ↔ x ∈ S) :
    sortedExc PD S = l := by
  have hex : ∃ l' : List PD.Ξ, l'.Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) ∧
      ∀ x, x ∈ l' ↔ x ∈ S := ⟨l, hp, hmem⟩
  unfold sortedExc; rw [dif_pos hex]
  exact pairwise_lt_unique (fun ξ => PD.pos (PD.xs ξ)) hex.choose_spec.1 hp
    (fun x => (hex.choose_spec.2 x).trans (hmem x).symm)

/-- 给定起点 `u`、外出段列表 `es`、终点 `v`，对应的全部 `𝓛`-子路径端点对列表。 -/
def chainPairs (u : PD.Node) : List PD.Ξ → PD.Node → List (PD.Node × PD.Node)
  | [], v => [(u, v)]
  | ξ :: rest, v => (u, PD.xs ξ) :: chainPairs (PD.xt ξ) rest v

/-- `chainPairs u es v` 去掉最后一段 `(lastXt u es, v)`。 -/
def chainPairsInit (u : PD.Node) : List PD.Ξ → List (PD.Node × PD.Node)
  | [] => []
  | ξ :: rest => (u, PD.xs ξ) :: chainPairsInit (PD.xt ξ) rest

/-- `chainPairs u es v` 去掉第一段 `(u, firstXs es v)`。 -/
def chainPairsTail : List PD.Ξ → PD.Node → List (PD.Node × PD.Node)
  | [], _ => []
  | ξ :: rest, v => chainPairs PD (PD.xt ξ) rest v

/-- 列表 `es` 最后一个外出段的出口，空列表时返回 `u`。 -/
def lastXt (u : PD.Node) (es : List PD.Ξ) : PD.Node :=
  (es.getLast?.map PD.xt).getD u

/-- 列表 `es` 第一个外出段的入口，空列表时返回 `v`。 -/
def firstXs (es : List PD.Ξ) (v : PD.Node) : PD.Node :=
  (es.head?.map PD.xs).getD v

lemma chainPairs_append (u : PD.Node) (L : List PD.Ξ) (ξ : PD.Ξ) (R : List PD.Ξ) (v : PD.Node) :
    chainPairs PD u (L ++ ξ :: R) v =
      chainPairs PD u L (PD.xs ξ) ++ chainPairs PD (PD.xt ξ) R v := by
  induction L generalizing u with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, chainPairs, ih]

lemma chainPairs_eq_init_append (u : PD.Node) (L : List PD.Ξ) (v : PD.Node) :
    chainPairs PD u L v = chainPairsInit PD u L ++ [(lastXt PD u L, v)] := by
  induction L generalizing u with
  | nil => simp [chainPairs, chainPairsInit, lastXt]
  | cons a t ih =>
    cases t with
    | nil => simp [chainPairs, chainPairsInit, lastXt]
    | cons b t' =>
      simp only [chainPairs, chainPairsInit, List.cons_append]
      congr 1
      have hlast : lastXt PD u (a :: b :: t') = lastXt PD (PD.xt a) (b :: t') := by
        have hne : b :: t' ≠ [] := List.cons_ne_nil _ _
        simp [lastXt, List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]
      rw [hlast]
      exact ih (PD.xt a)

lemma chainPairs_eq_cons_tail (u : PD.Node) (R : List PD.Ξ) (v : PD.Node) :
    chainPairs PD u R v = (u, firstXs PD R v) :: chainPairsTail PD R v := by
  cases R with
  | nil => simp [chainPairs, chainPairsTail, firstXs]
  | cons a t => simp [chainPairs, chainPairsTail, firstXs]

/-- 项 `π` 的全部 `𝓛`-子路径列表：`lp0 π :: (seg π).map Prod.snd`。 -/
def allPaths (π : T.Term) : List PD.Ω :=
  PD.lp0 π :: (PD.seg π).map Prod.snd

/-- `allPaths π` 的端点对列表恰好是 `chainPairs src ((seg π).map fst) snk`。 -/
lemma allPaths_endpoints (π : T.Term) :
    (allPaths PD π).map (fun o => (PD.os o, PD.ot o)) =
      chainPairs PD PD.src ((PD.seg π).map Prod.fst) PD.snk := by
  have aux : ∀ (l : List (PD.Ξ × PD.Ω)) (o₀ : PD.Ω),
      (∀ h : 0 < l.length, PD.xs (l[0]'h).1 = PD.ot o₀) →
      (∀ b ∈ l, PD.xt b.1 = PD.os b.2) →
      (∀ k (h : k + 1 < l.length), PD.ot (l[k]'(by omega)).2 = PD.xs (l[k + 1]'h).1) →
      (l.getLast?.map (fun b => PD.ot b.2)).getD (PD.ot o₀) = PD.snk →
      (o₀ :: l.map Prod.snd).map (fun o => (PD.os o, PD.ot o)) =
        chainPairs PD (PD.os o₀) (l.map Prod.fst) PD.snk := by
    intro l
    induction l with
    | nil =>
      intro o₀ _ _ _ hlast
      simp only [List.getLast?_nil, Option.map_none, Option.getD_none] at hlast
      simp [chainPairs, hlast]
    | cons a t ih =>
      intro o₀ hhead hin hnext hlast
      have ha_xs : PD.xs a.1 = PD.ot o₀ := hhead (by simp)
      have ha_xt : PD.xt a.1 = PD.os a.2 := hin a List.mem_cons_self
      simp only [List.map_cons, chainPairs, ha_xs]
      congr 1
      rw [ha_xt]
      apply ih a.2
      · intro ht
        have := hnext 0 (by simp; omega)
        simpa using this.symm
      · intro b hb; exact hin b (List.mem_cons_of_mem _ hb)
      · intro k hk
        have := hnext (k + 1) (by simp; omega)
        simpa using this
      · cases t with
        | nil => simpa using hlast
        | cons b t' =>
          simp only [List.getLast?_cons_cons] at hlast ⊢
          exact hlast
  simpa only [allPaths, PD.os_lp0] using
    aux (PD.seg π) (PD.lp0 π) (PD.seg_head π) (PD.seg_in π) (PD.seg_next π) (PD.seg_last π)

/-- 对任意端点对列表 `ps`，所有合法 `𝓛`-子路径元组的 `cost` 之和的集合。 -/
noncomputable def sumCosts (C : Coords T.val PD.Rr) :
    List (PD.Node × PD.Node) → Finset (Fin (i0 - 1) → ℝ)
  | [] => {0}
  | (u, v) :: rest =>
      (((mkRM PD C).Lp u v) ×ˢ sumCosts C rest).image (fun p => (mkRM PD C).cost p.1 + p.2)

lemma mem_sumCosts_iff (ps : List (PD.Node × PD.Node)) (v : Fin (i0 - 1) → ℝ) :
    v ∈ sumCosts PD C ps ↔
      ∃ os : List PD.Ω, os.map (fun o => (PD.os o, PD.ot o)) = ps ∧
        v = (os.map (mkRM PD C).cost).sum := by
  induction ps generalizing v with
  | nil =>
    simp only [sumCosts, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp⟩
    · rintro ⟨os, hos, rfl⟩
      cases os with
      | nil => simp
      | cons _ _ => simp at hos
  | cons p rest ih =>
    rcases p with ⟨u, w⟩
    simp only [sumCosts, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨o, v', ⟨ho, hv'⟩, rfl⟩
      obtain ⟨hos, hot⟩ := (Finset.mem_filter.mp ho).2
      obtain ⟨os, hos_eq, rfl⟩ := (ih v').mp hv'
      exact ⟨o :: os, by simp [hos, hot, hos_eq], by simp⟩
    · rintro ⟨os, hos_eq, rfl⟩
      cases os with
      | nil => simp at hos_eq
      | cons o os' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hos_eq
        refine ⟨o, (os'.map (mkRM PD C).cost).sum,
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hos_eq.1.1, hos_eq.1.2⟩,
            (ih _).mpr ⟨os', hos_eq.2, rfl⟩⟩, by simp⟩

/-- 把沿 `chainPairs u es v` 的 `𝓛`-子路径与各外出段的固定 `𝓛`-桥 `brs` 拼接成一条 `u → v` 的 `𝓛`-路径。 -/
lemma concat_chainPairs (u v : PD.Node) (es : List PD.Ξ) :
    ∀ (os brs : List PD.Ω),
      os.map (fun o => (PD.os o, PD.ot o)) = chainPairs PD u es v →
      brs.map (fun o => (PD.os o, PD.ot o)) = es.map (fun ξ => (PD.xs ξ, PD.xt ξ)) →
      ∃ o : PD.Ω, PD.os o = u ∧ PD.ot o = v ∧
        PD.dl o = (os.map PD.dl).sum + (brs.map PD.dl).sum := by
  induction es generalizing u with
  | nil =>
    intro os brs hos hbr
    cases os with
    | nil => simp [chainPairs] at hos
    | cons o₁ os' =>
      cases os' with
      | nil =>
        cases brs with
        | nil =>
          simp only [List.map_cons, List.map_nil, chainPairs, List.cons.injEq, Prod.mk.injEq] at hos
          exact ⟨o₁, hos.1.1, hos.1.2, by simp⟩
        | cons _ _ => simp at hbr
      | cons _ _ => simp [chainPairs] at hos
  | cons ξ rest ih =>
    intro os brs hos hbr
    cases os with
    | nil => simp [chainPairs] at hos
    | cons o₁ os' =>
      cases brs with
      | nil => simp at hbr
      | cons b₁ brs' =>
        simp only [List.map_cons, chainPairs, List.cons.injEq, Prod.mk.injEq] at hos hbr
        obtain ⟨o_rest, hs_r, ht_r, hdl_r⟩ := ih (PD.xt ξ) os' brs' hos.2 hbr.2
        obtain ⟨o₁₂, hs₁₂, ht₁₂, hdl₁₂⟩ := PD.concat o₁ b₁ (hos.1.2.trans hbr.1.1.symm)
        obtain ⟨o_all, hs_a, ht_a, hdl_a⟩ := PD.concat o₁₂ o_rest ((ht₁₂.trans hbr.1.2).trans hs_r.symm)
        refine ⟨o_all, hs_a.trans (hs₁₂.trans hos.1.1), ht_a.trans ht_r, ?_⟩
        rw [hdl_a, hdl₁₂, hdl_r]
        simp only [List.map_cons, List.sum_cons]
        abel

/-- 项 `π` 中所有外出段 `seg π` 的端点严格按链序递增。 -/
lemma seg_xs_pairwise (π : T.Term) :
    ((PD.seg π).map Prod.fst).Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) := by
  rw [List.pairwise_iff_getElem]
  intro k₁ k₂ hk₁ hk₂ hlt
  simp only [List.length_map] at hk₁ hk₂
  simp only [List.getElem_map]
  have h1 := PD.xs_lt ((PD.seg π)[k₁]'hk₁).1
  have h2 := seg_pos_mono PD π k₁ k₂ hk₁ hk₂ hlt
  omega

/-- 在 `Dom9` 且 `(Ffam i j).T` 中的项，在 `Cmp s` 坐标上有简洁的加法分解。 -/
lemma cz_d_eq_of_cmp (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)
    {i j : ℕ} (himg : i ∈ (Hset (T.expData C) T.r).image Prod.snd)
    (h0 : (0, i) ∉ Hset (T.expData C) T.r) (hjn : j < PD.nrun i)
    {π : T.Term} (hπ : π ∈ (colFlow C i0 i hi02 (PD.run i j)).T)
    {s : Fin (i0 - 1)}
    (hcmp : ((s.1 + 1, i) ∈ Hset (T.expData C) T.r ∧ foFun PD C hi02 (s.1 + 1, i) = j) ∨
      (Ffam PD C hi02 i j).h s = 0) :
    (colFlow C i0 i hi02 (PD.run i j)).f π s =
      (C.cz PD.dc (T.lowB s) : ℝ) +
      (((allPaths PD π).map (mkRM PD C).cost).sum s) +
      (((PD.seg π).map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum) := by
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp himg
  have hi0 := (hrc e0 he0).2
  have hir := (mem_Hset.mp he0).2.1
  have hBs := H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega)
  have hBi := H.hB e0.2 (by omega) hir
  have hne : some (T.B e0.2) ≠ T.lowB s := fun h => by
    have := H.hBinj e0.2 (s.1 + 1) (by omega) hir (by omega) (by have := H.hi0r; omega)
      (Option.some_injective _ h)
    have := s.2; omega
  have hcz_f : (colFlow C i0 e0.2 hi02 (PD.run e0.2 j)).f π s = (C.cz (T.d π) (T.lowB s) : ℝ) := by
    show (C.cz (T.d π - T.e (T.B e0.2)) (T.lowB s) : ℝ) = _
    rw [C.cz_sub, show T.e (T.B e0.2) = Pi.single (some (T.B e0.2)) 1 from rfl,
      show T.lowB s = some (T.B (s.1 + 1)) from rfl, C.cz_unit hBi hBs,
      if_neg (by simpa [lowB] using hne), sub_zero]
  rw [hcz_f]
  have hrel := C.coord_rel (PD.d_eq π) hBs
  change C.cz (T.d π - (PD.dc + PD.dl (PD.lp0 π) + ((PD.seg π).map (fun b => PD.dx b.1 + PD.dl b.2)).sum +
    ((PD.shT π).map (fun x => (2 ^ x.2 : ℤ) • T.e (T.U x.1))).sum)) (T.lowB s) = 0 at hrel
  have hcz_list : ∀ (l : List (ZV T.σ)), C.cz l.sum (T.lowB s) = (l.map (fun v => C.cz v (T.lowB s))).sum := by
    intro l; induction l with
    | nil =>
      simp only [List.sum_nil, List.map_nil]
      have h0' := C.cz_add 0 0 (T.lowB s); rw [add_zero] at h0'; linarith
    | cons a t ih => simp only [List.sum_cons, List.map_cons, C.cz_add, ih]
  have hcz_mset : ∀ (m : Multiset (ZV T.σ)), C.cz m.sum (T.lowB s) = (m.map (fun v => C.cz v (T.lowB s))).sum := by
    intro m; induction m using Multiset.induction_on with
    | empty =>
      simp only [Multiset.sum_zero, Multiset.map_zero]
      have h0' := C.cz_add 0 0 (T.lowB s); rw [add_zero] at h0'; linarith
    | cons a t ih => simp only [Multiset.sum_cons, Multiset.map_cons, C.cz_add, ih]
  have hsh0 : C.cz (((PD.shT π).map (fun x => (2 ^ x.2 : ℤ) • T.e (T.U x.1))).sum) (T.lowB s) = 0 := by
    rw [hcz_mset, Multiset.map_map]
    apply Multiset.sum_eq_zero
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hr
    simp only [Function.comp_apply, C.cz_smul,
      shT_cz_zero_of_cmp PD HP H Bd hA1R hA1 hi02 hrc hColHyp himg h0 hjn hπ hcmp hx, mul_zero]
  rw [C.cz_sub, C.cz_add, C.cz_add, C.cz_add, hsh0, add_zero, hcz_list, List.map_map] at hrel
  have hseg_split : ((PD.seg π).map (fun b => C.cz (PD.dx b.1 + PD.dl b.2) (T.lowB s))).sum =
      ((PD.seg π).map (fun b => C.cz (PD.dx b.1) (T.lowB s))).sum +
      ((PD.seg π).map (fun b => C.cz (PD.dl b.2) (T.lowB s))).sum := by
    induction PD.seg π with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
        C.cz_add, ih]
      ring
  have hcz_eq : C.cz (T.d π) (T.lowB s) =
      C.cz PD.dc (T.lowB s) + C.cz (PD.dl (PD.lp0 π)) (T.lowB s) +
      ((PD.seg π).map (fun b => C.cz (PD.dx b.1) (T.lowB s))).sum +
      ((PD.seg π).map (fun b => C.cz (PD.dl b.2) (T.lowB s))).sum := by
    have hcomp : ((PD.seg π).map ((fun v => C.cz v (T.lowB s)) ∘ fun b => PD.dx b.1 + PD.dl b.2)).sum =
        ((PD.seg π).map (fun b => C.cz (PD.dx b.1 + PD.dl b.2) (T.lowB s))).sum := rfl
    rw [hcomp, hseg_split] at hrel
    linarith
  have hcost_sum : (((allPaths PD π).map (mkRM PD C).cost).sum s) =
      (C.cz (PD.dl (PD.lp0 π)) (T.lowB s) : ℝ) +
      ((PD.seg π).map (fun b => (C.cz (PD.dl b.2) (T.lowB s) : ℝ))).sum := by
    have heval : ∀ (l : List PD.Ω), ((l.map (mkRM PD C).cost).sum) s =
        (l.map (fun o => (C.cz (PD.dl o) (T.lowB s) : ℝ))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]; rfl
    rw [allPaths, heval, List.map_cons, List.sum_cons, List.map_map]; rfl
  rw [hcz_eq, hcost_sum]
  push_cast
  rw [List.map_map, List.map_map]
  simp only [Function.comp_def]
  ring

/-- `C.cz (PD.dx ξ) (T.lowB s) = C.cz (PD.hZ (PD.xt ξ)) (T.lowB s) - C.cz (PD.hZ (PD.xs ξ)) (T.lowB s)`。 -/
lemma cz_dx_eq_hZ_sub (H : Low T C i0) (ξ : PD.Ξ) (s : Fin (i0 - 1)) :
    C.cz (PD.dx ξ) (T.lowB s) =
      C.cz (PD.hZ (PD.xt ξ)) (T.lowB s) - C.cz (PD.hZ (PD.xs ξ)) (T.lowB s) := by
  obtain ⟨κ, hκ⟩ := PD.dx_Δ ξ
  have hBs := H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega)
  have hrel := C.coord_rel hκ hBs
  change C.cz (PD.dx ξ - (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ)) - κ • oneZ) (T.lowB s) = 0 at hrel
  have hone : C.cz oneZ (T.lowB s) = 0 := by
    unfold oneZ
    rw [show T.lowB s = some (T.B (s.1 + 1)) from rfl, C.cz_unit H.hnone hBs, if_neg (by simp)]
  rw [C.cz_sub, C.cz_sub, C.cz_sub, C.cz_smul, hone, mul_zero, sub_zero] at hrel
  linarith

/-! ## 六、11.1 节：`rlab`、`clab`、标签性质与 `ColModel` -/

section Models

variable (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
  (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
  (V : Vec18Out (T.expData C) T.r)
  (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
  (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
  (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)

/-- 简记：`toSec9Data`。 -/
noncomputable abbrev D9Of :=
  toSec9Data PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp

/-- 简记：列 `i` 在第 `j` 段为 11.1 节所关注的合法列段。 -/
def ColSegOk (i j : ℕ) : Prop :=
  i ∈ (Hset (T.expData C) T.r).image Prod.snd ∧
  (0, i) ∉ Hset (T.expData C) T.r ∧
  i ∉ Bad1 PD HP hi02 ∧
  i ∉ Bad2 PD HP hi02 ∧
  (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 ∧
  j < PD.nrun i

open Classical in
/-- 项 `π` 的行标签 `rlab i j π`。 -/
noncomputable def rlabFun (_i _j : ℕ) (π : T.Term) : RL PD :=
  if h : ∃ b ∈ PD.seg π, IsCentral PD b.1 then
    let p := T.qL i0 π
    some (⟨aOf PD p h.choose.1, aOf_mem_Ends PD p h.choose.1⟩, sideOf PD p)
  else none

open Classical in
/-- 项 `π` 的列标签 `clab i j π`。 -/
noncomputable def clabFun (i _j : ℕ) (π : T.Term) : CL PD :=
  if h : (∃ b ∈ PD.seg π, IsCentral PD b.1) ∧ (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 ∧
      (∀ b ∈ PD.seg π, ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i) then
    let p := T.qL i0 π
    let ξc := h.1.choose.1
    let enc := encGate PD i h.2.1
    let σ : Finset (Fin M1000) :=
      ((PD.seg π).toFinset.filter (fun b => ¬ IsCentral PD b.1)).attach.image
        fun (b : {x : PD.Ξ × PD.Ω // x ∈ (PD.seg π).toFinset.filter (fun b => ¬ IsCentral PD b.1)}) =>
          let hb := Finset.mem_filter.mp b.2
          enc ⟨PD.last b.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h.2.2 b.1 (List.mem_toFinset.mp hb.1) hb.2⟩⟩
    some ((⟨bOf PD p ξc, bOf_mem_Ends PD p ξc⟩, sideOf PD p), σ)
  else none

/-- 在 `Dom9` 与 `(Ffam i j).T` 下的项 `π`，拥有唯一中央段并满足 `ColSegOk i j`。 -/
lemma dom9_term_info {i j : ℕ} {π : T.Term}
    (hπF : π ∈ (Ffam PD C hi02 i j).T)
    (hdom : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π : ℕ) + 1, i)) :
    ColSegOk PD HP hi02 i j ∧
    π ∈ (colFlow C i0 i hi02 (PD.run i j)).T ∧
    T.qL i0 π = ((Ffam PD C hi02 i j).p π : ℕ) + 1 ∧
    1 ≤ T.qL i0 π ∧ T.qL i0 π < i0 ∧
    (∃ b ∈ PD.seg π, IsCentral PD b.1) ∧
    (∀ b ∈ PD.seg π, ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i) := by
  have hcond : i ∈ (Hset (T.expData C) T.r).image Prod.snd ∧
      (0, i) ∉ Hset (T.expData C) T.r ∧ j < PD.nrun i := by
    by_contra hnot
    unfold Ffam at hπF; rw [if_neg hnot] at hπF
    simp [emptyFlow] at hπF
  have hπc : π ∈ (colFlow C i0 i hi02 (PD.run i j)).T := by
    unfold Ffam at hπF; rwa [if_pos hcond] at hπF
  have hok : ColSegOk PD HP hi02 i j :=
    ⟨hcond.1, hcond.2.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.2, hcond.2.2⟩
  obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hcond.1
  have hi0 : i0 ≤ i := he0i ▸ (hrc e0 he0).2
  have hir : i ≤ T.r := he0i ▸ (mem_Hset.mp he0).2.1
  have K := hColHyp i hi0 hir hcond.2.1
  have hcol := PD.run_col i j hcond.2.2
  have hprops := HP.term_exc_props H Bd hA1R hA1 K hi02 hcol hπc
  have hπ' := Finset.mem_filter.mp hπc
  have hsurv := survivors H K Bd hA1R hA1 hcol hπ'.1 hπ'.2.1 hπ'.2.2
  have hπfin := newTerms_final hπ'.1
  have hqL1 : 1 ≤ T.qL i0 π := by
    have := (mem_I_iff_le_qL H Bd hπfin le_rfl (by omega)).mp hsurv.2.1
    omega
  have hqLi0 : T.qL i0 π < i0 := by
    have : T.qL i0 π ≤ (Icc 1 (i0 - 1)).card := by
      apply Finset.card_le_card; intro x hx
      have := (Finset.mem_filter.mp hx).2; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    simp at this; omega
  have hp_eq : T.qL i0 π = ((Ffam PD C hi02 i j).p π : ℕ) + 1 := by
    have : ((Ffam PD C hi02 i j).p π : ℕ) = min (T.qL i0 π - 1) (i0 - 2) := by
      unfold Ffam; rw [if_pos hcond]; rfl
    omega
  have hgate : ∀ b ∈ PD.seg π, ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i := by
    intro b hb hnc
    have hncIn : IsNonCentralIn PD C hi02 i b.1 := ⟨PD.run i j, hcol, π, hπc, ⟨b, hb, rfl⟩, hnc⟩
    exact (nonCentral_good_props PD HP H Bd hA1R hA1 hi02 hrc hColHyp
      hcond.1 hcond.2.1 hdom.2.1 hncIn).2.1
  exact ⟨hok, hπc, hp_eq, hqL1, hqLi0, hprops.2.2.1, hgate⟩

lemma hrlab_proof {i j : ℕ} {π : T.Term}
    (hπF : π ∈ (Ffam PD C hi02 i j).T)
    (hdom : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π : ℕ) + 1, i)) :
    rowOfFun PD hi02 (rlabFun PD i j π) = (Ffam PD C hi02 i j).p π := by
  obtain ⟨hok, hπc, hp_eq, hq1, hqi0, hex_c, -⟩ :=
    dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
  obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hok.1
  have K := hColHyp i (he0i ▸ (hrc e0 he0).2) (he0i ▸ (mem_Hset.mp he0).2.1) hok.2.1
  have hcf : IsCentralFor PD C hi02 (T.qL i0 π) i hex_c.choose.1 :=
    ⟨PD.run i j, PD.run_col i j hok.2.2.2.2.2, π, hπc, rfl, ⟨hex_c.choose, hex_c.choose_spec.1, rfl⟩,
      hex_c.choose_spec.2⟩
  have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 hqi0 K hcf
  unfold rlabFun; rw [dif_pos hex_c]
  simp only [rowOfFun, hcp.2.2.2.2.2.2.2.2.1]
  apply Fin.ext
  have : ((Ffam PD C hi02 i j).p π : ℕ) < i0 - 1 := ((Ffam PD C hi02 i j).p π).2
  change min (T.qL i0 π - 1) (i0 - 2) = ((Ffam PD C hi02 i j).p π : ℕ)
  omega

lemma hclab_proof {i j : ℕ} {π : T.Term}
    (hπF : π ∈ (Ffam PD C hi02 i j).T)
    (hdom : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π : ℕ) + 1, i)) :
    colOfFun PD (clabFun PD i j π) = i := by
  obtain ⟨hok, hπc, hp_eq, hq1, hqi0, hex_c, hgate⟩ :=
    dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
  obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hok.1
  have hi0 : i0 ≤ i := he0i ▸ (hrc e0 he0).2
  have hir : i ≤ T.r := he0i ▸ (mem_Hset.mp he0).2.1
  have K := hColHyp i hi0 hir hok.2.1
  have hcf : IsCentralFor PD C hi02 (T.qL i0 π) i hex_c.choose.1 :=
    ⟨PD.run i j, PD.run_col i j hok.2.2.2.2.2, π, hπc, rfl, ⟨hex_c.choose, hex_c.choose_spec.1, rfl⟩,
      hex_c.choose_spec.2⟩
  have hg9 : Good9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp) (T.qL i0 π, i) := by
    rw [hp_eq]; exact hdom.1
  have hgp := good9_centralFor_props PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hg9 hcf
  have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 hqi0 K hcf
  have hb_lt : distMid PD (bOf PD (T.qL i0 π) hex_c.choose.1) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) := by
    unfold bOf; split_ifs
    · exact hcp.2.2.2.2.2.2.1
    · exact hcp.2.2.2.2.2.1
  have hcond_c : (∃ b ∈ PD.seg π, IsCentral PD b.1) ∧ (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 ∧
      (∀ b ∈ PD.seg π, ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i) :=
    ⟨hex_c, hok.2.2.2.2.1, hgate⟩
  unfold clabFun; rw [dif_pos hcond_c]
  simp only [colOfFun]
  have hex_i : ∃ i', i0 ≤ i' ∧ i' ≤ T.r ∧ IsFar PD i' (bOf PD (T.qL i0 π) hex_c.choose.1) ∧
      distMid PD (bOf PD (T.qL i0 π) hex_c.choose.1) < (PD.R7 : ℝ) * (T.val (T.B i') : ℝ) :=
    ⟨i, hi0, hir, hgp.2.1, hb_lt⟩
  rw [dif_pos hex_i]
  exact far_col_unique PD hex_i.choose_spec.1 hex_i.choose_spec.2.1 hi0 hir
    hex_i.choose_spec.2.2.1 hex_i.choose_spec.2.2.2 hgp.2.1 hb_lt

open Classical in
/-- 从列标签 `γ` 解码列 `i` 的非中央外出段集合。 -/
noncomputable def ncSetOf (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) :
    Finset PD.Ξ :=
  match γ with
  | none => ∅
  | some (_, σ) =>
      if hdp : (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 then
        Finset.univ.filter fun ξ : PD.Ξ =>
          IsNonCentralIn PD C hi02 i ξ ∧
          ∃ hg : PD.last ξ ∈ Finset.univ.filter (fun g : PD.Gate => PD.gateCol g = i),
            encGate PD i hdp ⟨PD.last ξ, hg⟩ ∈ σ
      else ∅

open Classical in
noncomputable def leftNC (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) :
    Finset PD.Ξ :=
  (ncSetOf PD C hi02 i γ).filter (fun ξ => PD.pos (PD.xt ξ) < PD.midPos)

open Classical in
noncomputable def rightNC (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) :
    Finset PD.Ξ :=
  (ncSetOf PD C hi02 i γ).filter (fun ξ => PD.midPos < PD.pos (PD.xs ξ))

/-- 列标签所记的侧。 -/
def leftGFun : CL PD → Bool
  | some ((_, side), _) => side
  | none => true

open Classical in
/-- `a` 一侧最近的非中央段端点（没有时为 `src` 或 `snk`）。 -/
noncomputable def yNFun (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) : PD.Node :=
  if leftGFun PD γ then lastXt PD PD.src (sortedExc PD (leftNC PD C hi02 i γ))
  else firstXs PD (sortedExc PD (rightNC PD C hi02 i γ)) PD.snk

open Classical in
/-- 从 `yN γ` 走向中点遇到的第一个低端标记（按链序最近，`yN γ = src/snk` 时取自身）。 -/
noncomputable def wNFun (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) : PD.Node :=
  let y := yNFun PD C hi02 i γ
  if leftGFun PD γ then
    if y = PD.src then PD.src
    else
      let S := lowMksBetween PD y true
      if h : ∃ j ∈ S, ∀ j' ∈ S, PD.mkL j ≤ PD.mkL j' then
        PD.mkIn h.choose
      else PD.src
  else
    if y = PD.snk then PD.snk
    else
      let S := lowMksBetween PD y false
      if h : ∃ j ∈ S, ∀ j' ∈ S, PD.mkR j' ≤ PD.mkR j then
        PD.mkOut h.choose
      else PD.snk

open Classical in
/-- 除与 `a` 相邻那一段外的全部 `𝓛`-子路径端点对列表（只依赖 `i, γ`）。 -/
noncomputable def otherPairs (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) :
    List (PD.Node × PD.Node) :=
  match γ with
  | none => []
  | some ((b, side), _) =>
      let L := sortedExc PD (leftNC PD C hi02 i γ)
      let R := sortedExc PD (rightNC PD C hi02 i γ)
      if side then chainPairsInit PD PD.src L ++ chainPairs PD b.1 R PD.snk
      else chainPairs PD PD.src L b.1 ++ chainPairsTail PD R PD.snk

open Classical in
/-- `γ` 的固定基准向量（`dc` + `b` 端层高 + 全部非中央段 `dx`）。 -/
noncomputable def baseVec (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) :
    Fin (i0 - 1) → ℝ :=
  match γ with
  | none => 0
  | some ((b, side), _) =>
      fun s =>
        (C.cz PD.dc (T.lowB s) : ℝ) +
        (if side then (C.cz (PD.hZ b.1) (T.lowB s) : ℝ) else -(C.cz (PD.hZ b.1) (T.lowB s) : ℝ)) +
        ∑ ξ ∈ ncSetOf PD C hi02 i γ, (C.cz (PD.dx ξ) (T.lowB s) : ℝ)

open Classical in
/-- 11.1 节列标签部分的所有可能取值 `Gs i γ`。 -/
noncomputable def GsFun (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (i : ℕ) (γ : CL PD) :
    Finset (Fin (i0 - 1) → ℝ) :=
  (sumCosts PD C (otherPairs PD C hi02 i γ)).image (fun v => baseVec PD C hi02 i γ + v)

/-- 给定 `π ∈ Q a γ`，精确拆解 `(PD.seg π).map Prod.fst = L ++ [ξ_c] ++ R` 与两端信息。 -/
lemma term_decomp_Q {i j : ℕ} {a : RL PD} {γ : CL PD} {π : T.Term}
    (hπF : π ∈ (Ffam PD C hi02 i j).T)
    (hdom : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π : ℕ) + 1, i))
    (ha : rlabFun PD i j π = a) (hγ : clabFun PD i j π = γ) :
    let L := sortedExc PD (leftNC PD C hi02 i γ)
    let R := sortedExc PD (rightNC PD C hi02 i γ)
    ∃ (ξc : PD.Ξ) (bN : {x : PD.Node // x ∈ PD.Ends}) (side : Bool) (σ : Finset (Fin M1000)),
      a = some (⟨aOf PD (T.qL i0 π) ξc, aOf_mem_Ends PD (T.qL i0 π) ξc⟩, side) ∧
      γ = some ((bN, side), σ) ∧
      bN.1 = bOf PD (T.qL i0 π) ξc ∧
      side = sideOf PD (T.qL i0 π) ∧
      IsCentral PD ξc ∧
      (PD.seg π).map Prod.fst = L ++ ξc :: R ∧
      (∀ ξ, ξ ∈ ncSetOf PD C hi02 i γ ↔ ξ ∈ L ∨ ξ ∈ R) ∧
      (∀ ξ, ξ ∈ L → PD.pos (PD.xt ξ) < PD.midPos) ∧
      (∀ ξ, ξ ∈ R → PD.midPos < PD.pos (PD.xs ξ)) ∧
      (L ++ R).Nodup := by
  classical
  obtain ⟨hok, hπc, hp_eq, hq1, hqi0, hex_c, hgate⟩ :=
    dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
  have hcond_c : (∃ b ∈ PD.seg π, IsCentral PD b.1) ∧ (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 ∧
      (∀ b ∈ PD.seg π, ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i) :=
    ⟨hex_c, hok.2.2.2.2.1, hgate⟩
  set ξc := hex_c.choose.1 with hξc_def
  set p := T.qL i0 π with hp_def
  have hξc_mem : hex_c.choose ∈ PD.seg π := hex_c.choose_spec.1
  have hξc_cent : IsCentral PD ξc := hex_c.choose_spec.2
  have ha_eq : a = some (⟨aOf PD p ξc, aOf_mem_Ends PD p ξc⟩, sideOf PD p) := by
    rw [← ha]; unfold rlabFun; rw [dif_pos hex_c]
  set σ : Finset (Fin M1000) :=
    ((PD.seg π).toFinset.filter (fun b => ¬ IsCentral PD b.1)).attach.image
      fun (b : {x : PD.Ξ × PD.Ω // x ∈ (PD.seg π).toFinset.filter (fun b => ¬ IsCentral PD b.1)}) =>
        let hb := Finset.mem_filter.mp b.2
        encGate PD i hok.2.2.2.2.1 ⟨PD.last b.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hgate b.1 (List.mem_toFinset.mp hb.1) hb.2⟩⟩
  have hγ_eq : γ = some ((⟨bOf PD p ξc, bOf_mem_Ends PD p ξc⟩, sideOf PD p), σ) := by
    rw [← hγ]; unfold clabFun; rw [dif_pos hcond_c]
  -- 证 ncSetOf PD C hi02 i γ 恰是 seg π 中的非中央外出段集合
  have hnc_iff : ∀ ξ : PD.Ξ, ξ ∈ ncSetOf PD C hi02 i γ ↔ (∃ x ∈ PD.seg π, x.1 = ξ) ∧ ¬ IsCentral PD ξ := by
    intro ξ
    rw [hγ_eq]; simp only [ncSetOf, dif_pos hok.2.2.2.2.1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hncIn, hg, hmemσ⟩
      obtain ⟨b', -, hb'eq⟩ := Finset.mem_image.mp hmemσ
      have hlast_eq : PD.last b'.1.1 = PD.last ξ := by
        have hinj := (encGate PD i hok.2.2.2.2.1).injective hb'eq
        exact congrArg Subtype.val hinj
      have hb'mem : b'.1 ∈ PD.seg π := List.mem_toFinset.mp (Finset.mem_filter.mp b'.2).1
      have hb'nc : ¬ IsCentral PD b'.1.1 := (Finset.mem_filter.mp b'.2).2
      have hnc' : IsNonCentralIn PD C hi02 i b'.1.1 :=
        ⟨PD.run i j, PD.run_col i j hok.2.2.2.2.2, π, hπc, ⟨b'.1, hb'mem, rfl⟩, hb'nc⟩
      have hξeq : b'.1.1 = ξ :=
        nonCentral_unique PD HP H Bd hA1R hA1 hi02 hrc hColHyp
          hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hnc' hncIn hlast_eq
      exact ⟨⟨b'.1, hb'mem, hξeq⟩, hξeq ▸ hb'nc⟩
    · rintro ⟨⟨x, hx, rfl⟩, hnotc⟩
      have hncIn : IsNonCentralIn PD C hi02 i x.1 :=
        ⟨PD.run i j, PD.run_col i j hok.2.2.2.2.2, π, hπc, ⟨x, hx, rfl⟩, hnotc⟩
      refine ⟨hncIn, hgate x hx hnotc, ?_⟩
      have hxF : x ∈ (PD.seg π).toFinset.filter (fun b => ¬ IsCentral PD b.1) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hnotc⟩
      exact Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩
  -- 在 seg π 中按中央段下标 idx_c 切分为 es = L0 ++ ξc :: R0
  obtain ⟨idx_c, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hξc_mem
  set es := (PD.seg π).map Prod.fst with hes_def
  have hlen : es.length = (PD.seg π).length := List.length_map _
  set L0 := es.take idx_c
  set R0 := es.drop (idx_c + 1)
  have hes_split : es = L0 ++ ξc :: R0 := by
    have h1 := List.take_append_drop idx_c es
    have h2 : es.drop idx_c = es[idx_c]'(by omega) :: es.drop (idx_c + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have h3 : es[idx_c]'(by omega) = ξc := by simp [hes_def, hidx_eq, hξc_def]
    rw [h2, h3] at h1
    exact h1.symm
  have hpw := seg_xs_pairwise PD π
  have hpw_split : (L0 ++ ξc :: R0).Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) :=
    hes_split ▸ hpw
  have hpw_L0 : L0.Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) :=
    (List.pairwise_append.mp hpw_split).1
  have hpw_R0 : R0.Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hpw_split).2.1).2
  have hmid := PD.mid_in
  have hcent_pos := (isCentral_iff PD H ξc).mp hξc_cent
  have hL0_pos : ∀ ξ ∈ L0, PD.pos (PD.xt ξ) < PD.midPos := by
    intro ξ hξ
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hξ
    have hk_lt : k < idx_c := by rw [List.length_take] at hk; omega
    have hget : ((PD.seg π)[k]'(by omega)).1 = ξ := by
      have : L0[k]'hk = es[k]'(by omega) := List.getElem_take
      rw [hkeq] at this; simpa [hes_def] using this.symm
    have hmono := seg_pos_mono PD π k idx_c (by omega) hidx_lt hk_lt
    rw [hget, hidx_eq, ← hξc_def] at hmono
    have hxs_le : PD.pos (PD.xs ξc) ≤ PD.mkL i0 := hcent_pos.1
    omega
  have hR0_pos : ∀ ξ ∈ R0, PD.midPos < PD.pos (PD.xs ξ) := by
    intro ξ hξ
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hξ
    have hk_lt : idx_c + 1 + k < (PD.seg π).length := by rw [List.length_drop, hlen] at hk; omega
    have hget : ((PD.seg π)[idx_c + 1 + k]'hk_lt).1 = ξ := by
      have : R0[k]'hk = es[idx_c + 1 + k]'(by omega) := List.getElem_drop
      rw [hkeq] at this; simpa [hes_def] using this.symm
    have hmono := seg_pos_mono PD π idx_c (idx_c + 1 + k) hidx_lt hk_lt (by omega)
    rw [hidx_eq, hget, ← hξc_def] at hmono
    have hxt_ge : PD.mkR i0 ≤ PD.pos (PD.xt ξc) := hcent_pos.2
    omega
  have hL0_nc : ∀ ξ ∈ L0, ¬ IsCentral PD ξ := fun ξ hξ hc => by
    have h1 := hL0_pos ξ hξ
    have h2 := ((isCentral_iff PD H ξ).mp hc).2
    omega
  have hR0_nc : ∀ ξ ∈ R0, ¬ IsCentral PD ξ := fun ξ hξ hc => by
    have h1 := hR0_pos ξ hξ
    have h2 := ((isCentral_iff PD H ξ).mp hc).1
    omega
  have hL0_mem : ∀ ξ, ξ ∈ L0 ↔ ξ ∈ leftNC PD C hi02 i γ := by
    intro ξ
    simp only [leftNC, Finset.mem_filter, hnc_iff]
    constructor
    · intro hξ
      have hmem_es : ξ ∈ es := by rw [hes_split]; exact List.mem_append_left _ hξ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem_es
      exact ⟨⟨⟨x, hx, rfl⟩, hL0_nc _ hξ⟩, hL0_pos _ hξ⟩
    · rintro ⟨⟨⟨x, hx, rfl⟩, hnotc⟩, hlt⟩
      have hmem_es : x.1 ∈ es := List.mem_map_of_mem hx
      rw [hes_split] at hmem_es
      rcases List.mem_append.mp hmem_es with hL | hR
      · exact hL
      · rcases List.mem_cons.mp hR with heq | hR'
        · exact absurd (heq ▸ hξc_cent) hnotc
        · have := hR0_pos _ hR'; have := PD.xs_lt x.1; omega
  have hR0_mem : ∀ ξ, ξ ∈ R0 ↔ ξ ∈ rightNC PD C hi02 i γ := by
    intro ξ
    simp only [rightNC, Finset.mem_filter, hnc_iff]
    constructor
    · intro hξ
      have hmem_es : ξ ∈ es := by
        rw [hes_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hξ)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem_es
      exact ⟨⟨⟨x, hx, rfl⟩, hR0_nc _ hξ⟩, hR0_pos _ hξ⟩
    · rintro ⟨⟨⟨x, hx, rfl⟩, hnotc⟩, hgt⟩
      have hmem_es : x.1 ∈ es := List.mem_map_of_mem hx
      rw [hes_split] at hmem_es
      rcases List.mem_append.mp hmem_es with hL | hR
      · have := hL0_pos _ hL; have := PD.xs_lt x.1; omega
      · rcases List.mem_cons.mp hR with heq | hR'
        · exact absurd (heq ▸ hξc_cent) hnotc
        · exact hR'
  have hL_eq : sortedExc PD (leftNC PD C hi02 i γ) = L0 := sortedExc_eq PD hpw_L0 hL0_mem
  have hR_eq : sortedExc PD (rightNC PD C hi02 i γ) = R0 := sortedExc_eq PD hpw_R0 hR0_mem
  have hnodup : (L0 ++ R0).Nodup := by
    have hp_LR : (L0 ++ R0).Pairwise (fun x y => PD.pos (PD.xs x) < PD.pos (PD.xs y)) := by
      rw [List.pairwise_append]
      refine ⟨hpw_L0, hpw_R0, fun x hx y hy => ?_⟩
      exact (List.pairwise_append.mp hpw_split).2.2 x hx y (List.mem_cons_of_mem _ hy)
    exact hp_LR.imp (fun h => fun heq => lt_irrefl _ (heq ▸ h))
  refine ⟨ξc, ⟨bOf PD p ξc, bOf_mem_Ends PD p ξc⟩, sideOf PD p, σ,
    ha_eq, hγ_eq, rfl, rfl, hξc_cent, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL_eq, hR_eq]; exact hes_split
  · intro ξ
    rw [hL_eq, hR_eq, hL0_mem, hR0_mem]
    simp only [leftNC, rightNC, Finset.mem_filter]
    constructor
    · intro hξ
      have hnotc := (hnc_iff ξ).mp hξ |>.2
      have h1 := PD.xs_out ξ i0
      have h2 := PD.xt_out ξ i0
      have h3 := PD.xs_lt ξ
      by_cases hlt : PD.pos (PD.xt ξ) < PD.midPos
      · left; exact ⟨hξ, hlt⟩
      · right; refine ⟨hξ, ?_⟩
        by_contra hle; push Not at hle
        have hxs_le : PD.pos (PD.xs ξ) ≤ PD.mkL i0 := by omega
        have hxt_ge : PD.mkR i0 ≤ PD.pos (PD.xt ξ) := by omega
        exact hnotc ((isCentral_iff PD H ξ).mpr ⟨hxs_le, hxt_ge⟩)
    · rintro (⟨hξ, _⟩ | ⟨hξ, _⟩) <;> exact hξ
  · rw [hL_eq]; exact hL0_pos
  · rw [hR_eq]; exact hR0_pos
  · rw [hL_eq, hR_eq]; exact hnodup

/-- 替换 `𝓛`-子路径保持项落在 `(CM i j).Q a γ` 中。 -/
lemma replace_mem_Q {i j : ℕ} {a : RL PD} {γ : CL PD} {π₀ : T.Term}
    (hπF : π₀ ∈ (Ffam PD C hi02 i j).T)
    (hdom : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π₀ : ℕ) + 1, i))
    (hfo : foFun PD C hi02 (((Ffam PD C hi02 i j).p π₀ : ℕ) + 1, i) = j)
    (ha : rlabFun PD i j π₀ = a) (hγ : clabFun PD i j π₀ = γ)
    {os : List PD.Ω}
    (hos : os.map (fun o => (PD.os o, PD.ot o)) =
      (allPaths PD π₀).map (fun o => (PD.os o, PD.ot o))) :
    ∃ π' ∈ (Ffam PD C hi02 i j).T,
      Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
        (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
        (((Ffam PD C hi02 i j).p π' : ℕ) + 1, i) ∧
      foFun PD C hi02 (((Ffam PD C hi02 i j).p π' : ℕ) + 1, i) = j ∧
      rlabFun PD i j π' = a ∧ clabFun PD i j π' = γ ∧
      allPaths PD π' = os ∧ (PD.seg π').map Prod.fst = (PD.seg π₀).map Prod.fst := by
  classical
  obtain ⟨hok, hπc, hp_eq, -, -, -, -⟩ :=
    dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
  obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hok.1
  have hi0 : i0 ≤ i := he0i ▸ (hrc e0 he0).2
  have hir : i ≤ T.r := he0i ▸ (mem_Hset.mp he0).2.1
  have hcol := PD.run_col i j hok.2.2.2.2.2
  cases os with
  | nil => simp [allPaths] at hos
  | cons o₀ l =>
    simp only [allPaths, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hos
    have hl_len : l.length = (PD.seg π₀).length := by
      have := congrArg List.length hos.2
      simp only [List.length_map] at this
      exact this
    have hπ₀new := (Finset.mem_filter.mp hπc).1
    have hπ₀bC := (Finset.mem_filter.mp hπc).2.1
    have hπ₀iI := (Finset.mem_filter.mp hπc).2.2
    obtain ⟨π', hπ'new, hlp0', hseg', hsh'⟩ := PD.replace (PD.run i j) (hcol.symm ▸ hi0)
      π₀ hπ₀new o₀ l hl_len (hos.1.1.trans (PD.os_lp0 π₀)) hos.1.2 (by
        intro k hk
        have hget := congrArg (fun xs => xs[k]?) hos.2
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (show k < ((PD.seg π₀).map Prod.snd).length by simp [hl_len] at hk ⊢; exact hk),
          List.getElem_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
        exact hget)
    have hfst : (PD.seg π').map Prod.fst = (PD.seg π₀).map Prod.fst := by
      rw [hseg', List.map_fst_zip (by simp [hl_len])]
    have hall' : allPaths PD π' = o₀ :: l := by
      unfold allPaths; rw [hlp0', hseg', List.map_snd_zip (by simp [hl_len])]
    -- I π' = I π₀ on [1, T.r]
    have hI_eq : ∀ m, 1 ≤ m → m ≤ T.r → (m ∈ T.I π' ↔ m ∈ T.I π₀) := by
      intro m hm1 hmr
      rw [PD.I_eq π' m hm1 hmr, PD.I_eq π₀ m hm1 hmr]
      have hmem_fst : ∀ ξ, (∃ b ∈ PD.seg π', b.1 = ξ) ↔ (∃ b ∈ PD.seg π₀, b.1 = ξ) := by
        intro ξ
        have h1 : (∃ b ∈ PD.seg π', b.1 = ξ) ↔ ξ ∈ (PD.seg π').map Prod.fst := List.mem_map.symm
        have h2 : (∃ b ∈ PD.seg π₀, b.1 = ξ) ↔ ξ ∈ (PD.seg π₀).map Prod.fst := List.mem_map.symm
        rw [h1, h2, hfst]
      constructor
      · intro h b hb; exact (fun hsk => by
          obtain ⟨b', hb', heq⟩ := (hmem_fst b.1).mpr ⟨b, hb, rfl⟩
          exact h b' hb' (heq ▸ hsk))
      · intro h b hb; exact (fun hsk => by
          obtain ⟨b', hb', heq⟩ := (hmem_fst b.1).mp ⟨b, hb, rfl⟩
          exact h b' hb' (heq ▸ hsk))
    have hqL_eq : T.qL i0 π' = T.qL i0 π₀ := by
      unfold qL; congr 1; ext m; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, h1, h2⟩; exact ⟨(hI_eq m h1 (by have := H.hi0r; omega)).mp hm, h1, h2⟩
      · rintro ⟨hm, h1, h2⟩; exact ⟨(hI_eq m h1 (by have := H.hi0r; omega)).mpr hm, h1, h2⟩
    have hi_not' : i ∉ T.I π' := fun h => hπ₀iI ((hI_eq i (by omega) hir).mp h)
    -- 证 bC C i0 i (T.d π' - T.e (T.B i)) = 0（高投影与 π₀ 相同）
    have hpr_eq : HP.pr (toQ (T.d π')) = HP.pr (toQ (T.d π₀)) := by
      have hpr_form : ∀ π : T.Term,
          HP.pr (toQ (T.d π)) =
            (((PD.seg π).map Prod.fst).map (fun ξ => HP.pr (toQ (PD.dx ξ)))).sum +
            ((PD.shT π).map (fun x => (2 ^ x.2 : ℚ) • HP.pr (toQ (T.e (T.U x.1))))).sum := by
        intro π
        have h0 := HP.pr_zero_of_rel (PD.d_eq π)
        have hpr_list : ∀ (l : List (PD.Ξ × PD.Ω)),
            HP.pr (toQ (l.map (fun b => PD.dx b.1 + PD.dl b.2)).sum) =
              ((l.map Prod.fst).map (fun ξ => HP.pr (toQ (PD.dx ξ)))).sum := by
          intro l; induction l with
          | nil =>
            have hz : toQ (0 : ZV T.σ) = 0 := by funext r; simp [toQ]
            simp [hz]
          | cons b t ih =>
            simp only [List.map_cons, List.sum_cons, toQ_add, map_add,
              HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub b.2), add_zero, ih]
        have hpr_mset : ∀ (m : Multiset (T.Tr × ℕ)),
            HP.pr (toQ (m.map (fun x => (2 ^ x.2 : ℤ) • T.e (T.U x.1))).sum) =
              (m.map (fun x => (2 ^ x.2 : ℚ) • HP.pr (toQ (T.e (T.U x.1))))).sum := by
          intro m; induction m using Multiset.induction_on with
          | empty =>
            have hz : toQ (0 : ZV T.σ) = 0 := by funext r; simp [toQ]
            simp [hz]
          | cons x t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, toQ_add, toQ_smul, map_add, map_smul, ih]
            push_cast; rfl
        rw [toQ_sub, toQ_add, toQ_add, toQ_add, map_sub, map_add, map_add, map_add,
          HP.pr_zero_of_Vsub _ (HP.dc_mem_Vsub H Bd hA1R hA1),
          HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub (PD.lp0 π)), zero_add, zero_add,
          hpr_list, hpr_mset] at h0
        exact sub_eq_zero.mp h0
      rw [hpr_form π', hpr_form π₀, hfst, hsh']
    have hbC' : bC C i0 i (T.d π' - T.e (T.B i)) = 0 := by
      have hsupp : ∀ π ∈ T.newTerms (PD.run i j), ∀ o ∈ C.Bs, o ≠ none →
          (∀ m, 1 ≤ m → m ≤ T.r → o ≠ some (T.B m)) → C.cz (T.d π) o = 0 := by
        intro π hπn o ho hon hnotB
        have hts := (trunc_shape H.hnone H.hB Bd (PD.run i j) (by rw [hcol]; omega)
          (fun m hm1 hmc => H.hgood m hm1 (by rw [hcol] at hmc; omega))).2 π hπn
        rw [hcol] at hts
        have hnotP : o ∉ T.PosSet (i + 1) := by
          intro hp; obtain ⟨m, hm1, hm2, rfl⟩ := T.mem_PosSet.mp hp
          exact hnotB m hm1 (by omega) rfl
        have h1 := hts.1 o ho hnotP hon
        have h2 : C.cz (T.e (T.B i)) o = 0 := by
          rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
            C.cz_unit (H.hB i (by omega) hir) ho, if_neg (Ne.symm (hnotB i (by omega) hir))]
        rw [C.cz_sub] at h1; linarith
      unfold bC at hπ₀bC ⊢
      rw [← hπ₀bC]
      apply Finset.sum_congr rfl
      intro o ho
      obtain ⟨hoB, hoH⟩ := Finset.mem_filter.mp ho
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hoH
      obtain ⟨hp0, hpi⟩ := Finset.mem_Icc.mp hp
      rw [C.cz_sub, C.cz_sub,
        ← HP.pr_eq_cz_of_supp (T.d π') (hsupp π' hπ'new) p hp0 (by omega),
        ← HP.pr_eq_cz_of_supp (T.d π₀) (hsupp π₀ hπ₀new) p hp0 (by omega), hpr_eq]
    have hπ'c : π' ∈ (colFlow C i0 i hi02 (PD.run i j)).T :=
      Finset.mem_filter.mpr ⟨hπ'new, hbC', hi_not'⟩
    have hπ'F : π' ∈ (Ffam PD C hi02 i j).T := by
      unfold Ffam; rw [if_pos ⟨hok.1, hok.2.1, hok.2.2.2.2.2⟩]; exact hπ'c
    have hp'_eq : (Ffam PD C hi02 i j).p π' = (Ffam PD C hi02 i j).p π₀ := by
      unfold Ffam; rw [if_pos ⟨hok.1, hok.2.1, hok.2.2.2.2.2⟩]
      apply Fin.ext; simp [colFlow, hqL_eq]
    have hdom' : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
        (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
        (((Ffam PD C hi02 i j).p π' : ℕ) + 1, i) := by rwa [hp'_eq]
    have hfo' : foFun PD C hi02 (((Ffam PD C hi02 i j).p π' : ℕ) + 1, i) = j := by rwa [hp'_eq]
    -- 证 rlab π' = rlab π₀, clab π' = clab π₀（因 (seg π').map fst = (seg π₀).map fst 且 qL 相同）
    obtain ⟨-, -, -, -, -, hex_c₀, hgate₀⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
    obtain ⟨-, -, -, -, -, hex_c', hgate'⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπ'F hdom'
    have hcent_eq : hex_c'.choose.1 = hex_c₀.choose.1 := by
      have hmem0 : hex_c'.choose.1 ∈ (PD.seg π₀).map Prod.fst := by
        rw [← hfst]; exact List.mem_map_of_mem hex_c'.choose_spec.1
      obtain ⟨b₀, hb₀, hbeq⟩ := List.mem_map.mp hmem0
      obtain ⟨k₁, hk₁, he₁⟩ := List.mem_iff_getElem.mp hb₀
      obtain ⟨k₂, hk₂, he₂⟩ := List.mem_iff_getElem.mp hex_c₀.choose_spec.1
      have hkeq := seg_central_unique PD H π₀ hk₁ hk₂
        (he₁.symm ▸ (hbeq.symm ▸ hex_c'.choose_spec.2)) (he₂.symm ▸ hex_c₀.choose_spec.2)
      subst hkeq
      rw [← hbeq, he₁.symm.trans he₂]
    have hrlab' : rlabFun PD i j π' = a := by
      rw [← ha]; unfold rlabFun; rw [dif_pos hex_c', dif_pos hex_c₀]
      dsimp only; congr 1
      apply Prod.ext
      · exact Subtype.ext (by dsimp only; rw [hqL_eq, hcent_eq])
      · dsimp only; rw [hqL_eq]
    have hclab' : clabFun PD i j π' = γ := by
      rw [← hγ]; unfold clabFun
      have hc' : (∃ b ∈ PD.seg π', IsCentral PD b.1) ∧ (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 ∧
          (∀ b ∈ PD.seg π', ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i) :=
        ⟨hex_c', hok.2.2.2.2.1, hgate'⟩
      have hc₀ : (∃ b ∈ PD.seg π₀, IsCentral PD b.1) ∧ (PD.dp i : ℝ) ≤ S9_12.lam q / 1000 ∧
          (∀ b ∈ PD.seg π₀, ¬ IsCentral PD b.1 → PD.gateCol (PD.last b.1) = i) :=
        ⟨hex_c₀, hok.2.2.2.2.1, hgate₀⟩
      rw [dif_pos hc', dif_pos hc₀]
      dsimp only; congr 1; apply Prod.ext
      · dsimp only; apply Prod.ext
        · exact Subtype.ext (by dsimp only; rw [hqL_eq, hcent_eq])
        · dsimp only; rw [hqL_eq]
      · ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨b, ⟨hb, hnc⟩, rfl⟩
          have hmem0 : b.1 ∈ (PD.seg π₀).map Prod.fst := by rw [← hfst]; exact List.mem_map_of_mem hb
          obtain ⟨b₀, hb₀, hbeq⟩ := List.mem_map.mp hmem0
          refine ⟨b₀, ⟨hb₀, hbeq ▸ hnc⟩, ?_⟩
          exact congrArg (encGate PD i hok.2.2.2.2.1) (Subtype.ext (by dsimp only; rw [hbeq]))
        · rintro ⟨b₀, ⟨hb₀, hnc⟩, rfl⟩
          have hmem' : b₀.1 ∈ (PD.seg π').map Prod.fst := by rw [hfst]; exact List.mem_map_of_mem hb₀
          obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem'
          refine ⟨b, ⟨hb, hbeq ▸ hnc⟩, ?_⟩
          exact congrArg (encGate PD i hok.2.2.2.2.1) (Subtype.ext (by dsimp only; rw [hbeq]))
    exact ⟨π', hπ'F, hdom', hfo', hrlab', hclab', hall', hfst⟩

/-- 若 `os.map f = ps₁ ++ ps₂`，则 `os` 拆为两段。 -/
lemma list_map_eq_append2 {α β : Type*} (f : α → β) {os : List α} {ps₁ ps₂ : List β}
    (h : os.map f = ps₁ ++ ps₂) :
    ∃ os₁ os₂ : List α, os = os₁ ++ os₂ ∧ os₁.map f = ps₁ ∧ os₂.map f = ps₂ := by
  refine ⟨os.take ps₁.length, os.drop ps₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have h1 := congrArg (List.take ps₁.length) h
    rw [← List.map_take, List.take_left] at h1
    exact h1
  · have h2 := congrArg (List.drop ps₁.length) h
    rw [← List.map_drop, List.drop_left] at h2
    exact h2

/-- 若 `os.map f = ps₁ ++ [p] ++ ps₂`，则 `os` 拆为三段 `os₁ ++ [o] ++ os₂`。 -/
lemma list_map_eq_append3 {α β : Type*} (f : α → β) {os : List α} {ps₁ ps₂ : List β} {p : β}
    (h : os.map f = ps₁ ++ [p] ++ ps₂) :
    ∃ (os₁ os₂ : List α) (o : α),
      os = os₁ ++ o :: os₂ ∧ os₁.map f = ps₁ ∧ f o = p ∧ os₂.map f = ps₂ := by
  have h' : os.map f = ps₁ ++ (p :: ps₂) := by simpa [List.append_assoc] using h
  obtain ⟨os₁, osRest, hos, h1, hrest⟩ := list_map_eq_append2 f h'
  cases osRest with
  | nil => simp at hrest
  | cons o os₂ =>
    simp only [List.map_cons, List.cons.injEq] at hrest
    exact ⟨os₁, os₂, o, hos, h1, hrest.1, hrest.2⟩

/-- 在 `Dom9` 下把 `otherPairs`、`allPaths` 和 `f π s` 拆成 `κA + cost o + baseVec + cost(os_other)`。 -/
lemma term_adj_split {i j : ℕ} {a : RL PD} {γ : CL PD} {π : T.Term}
    (hπF : π ∈ (Ffam PD C hi02 i j).T)
    (hdom : Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π : ℕ) + 1, i))
    (ha : rlabFun PD i j π = a) (hγ : clabFun PD i j π = γ) :
    ∃ (ξc : PD.Ξ) (bN : {x : PD.Node // x ∈ PD.Ends}) (side : Bool) (σ : Finset (Fin M1000))
      (psL psR : List (PD.Node × PD.Node)),
      a = some (⟨aOf PD (T.qL i0 π) ξc, aOf_mem_Ends PD (T.qL i0 π) ξc⟩, side) ∧
      γ = some ((bN, side), σ) ∧
      (mkRM PD C).leftA a = side ∧
      otherPairs PD C hi02 i γ = psL ++ psR ∧
      (allPaths PD π).map (fun o => (PD.os o, PD.ot o)) =
        psL ++ [(if side then (yNFun PD C hi02 i γ, (mkRM PD C).nodeOf a)
                 else ((mkRM PD C).nodeOf a, yNFun PD C hi02 i γ))] ++ psR ∧
      (∀ s : Fin (i0 - 1),
        (((PD.seg π).map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum) =
          (mkRM PD C).κA a s +
          (if side then (C.cz (PD.hZ bN.1) (T.lowB s) : ℝ) else -(C.cz (PD.hZ bN.1) (T.lowB s) : ℝ)) +
          ∑ ξ ∈ ncSetOf PD C hi02 i γ, (C.cz (PD.dx ξ) (T.lowB s) : ℝ)) := by
  classical
  obtain ⟨ξc, bN, side, σ, ha_eq, hγ_eq, hb_eq, hside_eq, hξc_cent, hfst, hnc_iff, -, -, hnodup⟩ :=
    term_decomp_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
  set L := sortedExc PD (leftNC PD C hi02 i γ)
  set R := sortedExc PD (rightNC PD C hi02 i γ)
  have hleftA : (mkRM PD C).leftA a = side := by rw [ha_eq]; rfl
  have hleftG : leftGFun PD γ = side := by rw [hγ_eq]; rfl
  have hsum_dx : ∀ s : Fin (i0 - 1),
      ((PD.seg π).map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum =
        (mkRM PD C).κA a s +
        (if side then (C.cz (PD.hZ bN.1) (T.lowB s) : ℝ) else -(C.cz (PD.hZ bN.1) (T.lowB s) : ℝ)) +
        ∑ ξ ∈ ncSetOf PD C hi02 i γ, (C.cz (PD.dx ξ) (T.lowB s) : ℝ) := by
    intro s
    have h1 : ((PD.seg π).map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum =
        (((PD.seg π).map Prod.fst).map (fun ξ => (C.cz (PD.dx ξ) (T.lowB s) : ℝ))).sum := by
      rw [List.map_map]; rfl
    rw [h1, hfst, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have hnc_sum : (L.map (fun ξ => (C.cz (PD.dx ξ) (T.lowB s) : ℝ))).sum +
        (R.map (fun ξ => (C.cz (PD.dx ξ) (T.lowB s) : ℝ))).sum =
        ∑ ξ ∈ ncSetOf PD C hi02 i γ, (C.cz (PD.dx ξ) (T.lowB s) : ℝ) := by
      rw [← List.sum_append, ← List.map_append]
      have hset : (L ++ R).toFinset = ncSetOf PD C hi02 i γ := by
        ext ξ; simp only [List.mem_toFinset, List.mem_append, hnc_iff]
      rw [← hset, List.sum_toFinset _ hnodup]
    have hxc : (C.cz (PD.dx ξc) (T.lowB s) : ℝ) =
        (mkRM PD C).κA a s +
        (if side then (C.cz (PD.hZ bN.1) (T.lowB s) : ℝ) else -(C.cz (PD.hZ bN.1) (T.lowB s) : ℝ)) := by
      rw [cz_dx_eq_hZ_sub PD H ξc s, Rat.cast_sub, ha_eq, hb_eq]
      cases side with
      | true =>
        simp only [mkRM, aOf, bOf, ← hside_eq, ↓reduceIte]; ring
      | false =>
        simp only [mkRM, aOf, bOf, ← hside_eq, Bool.false_eq_true, ↓reduceIte]; ring
    linarith
  have hend := allPaths_endpoints PD π
  rw [hfst, chainPairs_append] at hend
  cases side with
  | true =>
    have ha_node : (mkRM PD C).nodeOf a = PD.xs ξc := by
      rw [ha_eq]; simp [mkRM, aOf, ← hside_eq]
    have hb_node : bN.1 = PD.xt ξc := by rw [hb_eq]; simp [bOf, ← hside_eq]
    have hy_eq : yNFun PD C hi02 i γ = lastXt PD PD.src L := by simp [yNFun, hleftG, L]
    refine ⟨ξc, bN, true, σ, chainPairsInit PD PD.src L, chainPairs PD bN.1 R PD.snk,
      ha_eq, hγ_eq, hleftA, ?_, ?_, hsum_dx⟩
    · conv_lhs => rw [hγ_eq]
      simp only [otherPairs, ← hγ_eq, ↓reduceIte, L, R]
    · rw [hend, chainPairs_eq_init_append, ← hy_eq, ← ha_node, ← hb_node]
      simp only [↓reduceIte, List.append_assoc]
  | false =>
    have ha_node : (mkRM PD C).nodeOf a = PD.xt ξc := by
      rw [ha_eq]; simp [mkRM, aOf, ← hside_eq]
    have hb_node : bN.1 = PD.xs ξc := by rw [hb_eq]; simp [bOf, ← hside_eq]
    have hy_eq : yNFun PD C hi02 i γ = firstXs PD R PD.snk := by simp [yNFun, hleftG, R]
    refine ⟨ξc, bN, false, σ, chainPairs PD PD.src L bN.1, chainPairsTail PD R PD.snk,
      ha_eq, hγ_eq, hleftA, ?_, ?_, hsum_dx⟩
    · conv_lhs => rw [hγ_eq]
      simp only [otherPairs, ← hγ_eq, Bool.false_eq_true, ↓reduceIte, L, R]
    · rw [hend, chainPairs_eq_cons_tail PD (PD.xt ξc) R PD.snk, ← hy_eq, ← ha_node, ← hb_node]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]

open Classical in
/-- 11.1 节列模型 `ColModel (mkRM PD C) T.Term (CL PD)`。 -/
noncomputable def mkCM (i j : ℕ) :
    ColModel (mkRM PD C) T.Term (CL PD) where
  k := kVec PD C
  f := (Ffam PD C hi02 i j).f
  Cmp s := ((s.1 + 1, i) ∈ Hset (T.expData C) T.r ∧ foFun PD C hi02 (s.1 + 1, i) = j) ∨
    (Ffam PD C hi02 i j).h s = 0
  Q a γ := (Ffam PD C hi02 i j).T.filter fun π =>
    Dom9 (D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp)
      (Bad1 PD HP hi02) (Bad2 PD HP hi02) (GapRows PD HP hi02) PD.dp
      (((Ffam PD C hi02 i j).p π : ℕ) + 1, i) ∧
    foFun PD C hi02 (((Ffam PD C hi02 i j).p π : ℕ) + 1, i) = j ∧
    rlabFun PD i j π = a ∧ clabFun PD i j π = γ
  leftG := leftGFun PD
  side_eq := by
    intro a γ ⟨π, hπ⟩
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ
    obtain ⟨ξc, bN, side, σ, ha_eq, hγ_eq, -⟩ :=
      term_decomp_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    rw [ha_eq, hγ_eq]; rfl
  yN := yNFun PD C hi02 i
  wN := wNFun PD C hi02 i
  Gs := GsFun PD C hi02 i
  mand_left := by
    intro a γ ⟨π, hπ⟩ hleftA
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hok, hπc, hp_eq, hq1, hqi0, -, -⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
    obtain ⟨ξc, bN, side, σ, ha_eq, hγ_eq, -, hside_eq, hξc_cent, hfst, hnc_iff, hLpos, -⟩ :=
      term_decomp_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    have hside_t : side = true := by rw [ha_eq] at hleftA; exact hleftA
    have hleftG : leftGFun PD γ = true := by rw [hγ_eq, leftGFun]; exact hside_t
    have hnode : (mkRM PD C).nodeOf a = PD.xs ξc := by
      rw [ha_eq]; simp [mkRM, aOf, ← hside_eq, hside_t]
    set L := sortedExc PD (leftNC PD C hi02 i γ)
    have hyN : yNFun PD C hi02 i γ = lastXt PD PD.src L := by simp [yNFun, hleftG, L]
    by_cases hLnil : L = []
    · have hy_src : yNFun PD C hi02 i γ = PD.src := by rw [hyN, hLnil]; rfl
      have hw_src : wNFun PD C hi02 i γ = PD.src := by simp [wNFun, hleftG, hy_src]
      rw [hy_src, hw_src]
      exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · have hLne : L ≠ [] := hLnil
      set ξL := L.getLast hLne
      have hξL_mem : ξL ∈ L := List.getLast_mem hLne
      have hy_eq : yNFun PD C hi02 i γ = PD.xt ξL := by
        rw [hyN, lastXt, List.getLast?_eq_some_getLast hLne]; rfl
      have hy_ne_src : yNFun PD C hi02 i γ ≠ PD.src := by
        intro heq
        have h1 := PD.pos_src (PD.xs ξL)
        have h2 := PD.xs_lt ξL
        rw [hy_eq] at heq; rw [heq] at h2; omega
      have hξL_nc : IsNonCentralIn PD C hi02 i ξL := by
        have hmem_nc : ξL ∈ ncSetOf PD C hi02 i γ := (hnc_iff ξL).mpr (Or.inl hξL_mem)
        rw [hγ_eq] at hmem_nc
        simp only [ncSetOf, dif_pos hok.2.2.2.2.1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_nc
        exact hmem_nc.1
      have hξL_lt : PD.pos (PD.xt ξL) < PD.midPos := hLpos ξL hξL_mem
      have hgap := (mem_GapRows_of_nonCentral PD HP H Bd hA1R hA1 hi02 hrc hColHyp
        hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hξL_nc).2
      rw [decide_eq_true hξL_lt] at hgap
      obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hok.1
      have K := hColHyp i (he0i ▸ (hrc e0 he0).2) (he0i ▸ (mem_Hset.mp he0).2.1) hok.2.1
      have hcf : IsCentralFor PD C hi02 (T.qL i0 π) i ξc := by
        have hmem_seg : ξc ∈ (PD.seg π).map Prod.fst := by rw [hfst]; simp
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem_seg
        exact ⟨PD.run i j, PD.run_col i j hok.2.2.2.2.2, π, hπc, rfl, ⟨b, hb, rfl⟩, hξc_cent⟩
      have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 hqi0 K hcf
      have hp_a : pFromEnd PD (PD.xs ξc) true = T.qL i0 π := by
        have := hcp.2.2.2.2.2.2.2.2.1
        rw [← hside_eq, hside_t] at this
        simpa [aOf, ← hside_eq, hside_t] using this
      have hp_ne : pFromEnd PD (PD.xt ξL) true ≠ pFromEnd PD (PD.xs ξc) true := by
        rw [hp_a, hp_eq]
        intro heq; exact hdom.2.2.2.1 (heq ▸ hgap)
      have hend := allPaths_endpoints PD π
      rw [hfst, chainPairs_append, chainPairs_eq_init_append] at hend
      have hya_mem : (PD.xt ξL, PD.xs ξc) ∈ (allPaths PD π).map (fun o => (PD.os o, PD.ot o)) := by
        rw [hend, ← hyN, hy_eq]; simp
      obtain ⟨o_adj, -, ho_adj⟩ := List.mem_map.mp hya_mem
      have hos_adj : PD.os o_adj = PD.xt ξL := (Prod.mk.inj ho_adj).1
      have hot_adj : PD.ot o_adj = PD.xs ξc := (Prod.mk.inj ho_adj).2
      have hy_le_a : PD.pos (PD.xt ξL) ≤ PD.pos (PD.xs ξc) := by
        rw [← hos_adj, ← hot_adj]; exact PD.os_le_ot o_adj
      have hsub_mk : lowMksBetween PD (PD.xs ξc) true ⊆ lowMksBetween PD (PD.xt ξL) true := by
        intro m hm
        obtain ⟨hmI, hm1, hm2⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hmI, by simp only [↓reduceIte]; exact ⟨le_trans hy_le_a hm1, hm2⟩⟩
      have hne_set : lowMksBetween PD (PD.xt ξL) true ≠ lowMksBetween PD (PD.xs ξc) true := by
        intro heq; apply hp_ne; unfold pFromEnd; simp only [heq]
      have hex_j0 : ∃ j0 ∈ lowMksBetween PD (PD.xt ξL) true, j0 ∉ lowMksBetween PD (PD.xs ξc) true := by
        by_contra hall; push Not at hall
        exact hne_set (Finset.Subset.antisymm hall hsub_mk)
      obtain ⟨j0, hj0_in, hj0_out⟩ := hex_j0
      have hSne : (lowMksBetween PD (PD.xt ξL) true).Nonempty := ⟨j0, hj0_in⟩
      have hmin_ex : ∃ m ∈ lowMksBetween PD (PD.xt ξL) true,
          ∀ m' ∈ lowMksBetween PD (PD.xt ξL) true, PD.mkL m ≤ PD.mkL m' :=
        Finset.exists_min_image _ PD.mkL hSne
      set jstar := hmin_ex.choose
      have hjstar_in : jstar ∈ lowMksBetween PD (PD.xt ξL) true := hmin_ex.choose_spec.1
      have hjstar_min : PD.mkL jstar ≤ PD.mkL j0 := hmin_ex.choose_spec.2 j0 hj0_in
      obtain ⟨hj0_Icc, hj0_1, hj0_2⟩ := Finset.mem_filter.mp hj0_in
      obtain ⟨hj0_lo, hj0_hi⟩ := Finset.mem_Icc.mp hj0_Icc
      have hj0_mkR_le : PD.mkR j0 ≤ PD.pos (PD.xs ξc) := by
        have hnot : ¬ PD.pos (PD.xs ξc) ≤ PD.mkL j0 := fun hle =>
          hj0_out (Finset.mem_filter.mpr ⟨hj0_Icc, by simp only [↓reduceIte]; exact ⟨hle, hj0_2⟩⟩)
        have hout := PD.xs_out ξc j0
        omega
      obtain ⟨hjs_Icc, hjs_1, -⟩ := Finset.mem_filter.mp hjstar_in
      obtain ⟨hjs_lo, hjs_hi⟩ := Finset.mem_Icc.mp hjs_Icc
      have hjs_mkR_le : PD.mkR jstar ≤ PD.pos (PD.xs ξc) := by
        by_cases heq : jstar = j0
        · rwa [heq]
        · have hdisj := PD.mk_disj jstar j0 hjs_lo (by have := H.hi0r; omega)
            hj0_lo (by have := H.hi0r; omega) heq
          have hlt0 := PD.mk_lt j0
          rcases hdisj with h1 | h2
          · omega
          · omega
      have hw_eq : wNFun PD C hi02 i γ = PD.mkIn jstar := by
        unfold wNFun
        dsimp only
        rw [if_pos hleftG, if_neg hy_ne_src]
        have hS : lowMksBetween PD (yNFun PD C hi02 i γ) true = lowMksBetween PD (PD.xt ξL) true := by
          rw [hy_eq]
        simp only [hS, dif_pos hmin_ex]; rfl
      obtain ⟨o_src, hos_src, hot_src⟩ := PD.Lsrc (PD.xs ξc) (PD.xs_L ξc)
      rw [hy_eq, hw_eq, hnode]
      constructor
      · left
        have hm := PD.mand_mk jstar hjs_lo (by have := H.hi0r; omega) o_adj
          (by rw [hos_adj]; exact hjs_1) (by rw [hot_adj]; exact hjs_mkR_le)
        rw [hos_adj, hot_adj] at hm
        exact hm.1
      · left
        have hm := PD.mand_mk jstar hjs_lo (by have := H.hi0r; omega) o_src
          (by rw [hos_src]; exact le_trans (PD.pos_src _) hjs_1) (by rw [hot_src]; exact hjs_mkR_le)
        rw [hos_src, hot_src] at hm
        exact hm.1
  mand_right := by
    intro a γ ⟨π, hπ⟩ hleftA
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hok, hπc, hp_eq, hq1, hqi0, -, -⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
    obtain ⟨ξc, bN, side, σ, ha_eq, hγ_eq, -, hside_eq, hξc_cent, hfst, hnc_iff, -, hRpos, -⟩ :=
      term_decomp_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    have hside_f : side = false := by rw [ha_eq] at hleftA; exact hleftA
    have hleftG : leftGFun PD γ = false := by rw [hγ_eq, leftGFun]; exact hside_f
    have hnode : (mkRM PD C).nodeOf a = PD.xt ξc := by
      rw [ha_eq]; simp [mkRM, aOf, ← hside_eq, hside_f]
    set R := sortedExc PD (rightNC PD C hi02 i γ)
    have hyN : yNFun PD C hi02 i γ = firstXs PD R PD.snk := by simp [yNFun, hleftG, R]
    by_cases hRnil : R = []
    · have hy_snk : yNFun PD C hi02 i γ = PD.snk := by rw [hyN, hRnil]; rfl
      have hw_snk : wNFun PD C hi02 i γ = PD.snk := by simp [wNFun, hleftG, hy_snk]
      rw [hy_snk, hw_snk]
      exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · have hRne : R ≠ [] := hRnil
      set ξR := R.head hRne
      have hξR_mem : ξR ∈ R := List.head_mem hRne
      have hy_eq : yNFun PD C hi02 i γ = PD.xs ξR := by
        rw [hyN, firstXs, List.head?_eq_some_head hRne]; rfl
      have hy_ne_snk : yNFun PD C hi02 i γ ≠ PD.snk := by
        intro heq
        have h1 := PD.pos_snk (PD.xt ξR)
        have h2 := PD.xs_lt ξR
        rw [hy_eq] at heq; rw [heq] at h2; omega
      have hξR_nc : IsNonCentralIn PD C hi02 i ξR := by
        have hmem_nc : ξR ∈ ncSetOf PD C hi02 i γ := (hnc_iff ξR).mpr (Or.inr hξR_mem)
        rw [hγ_eq] at hmem_nc
        simp only [ncSetOf, dif_pos hok.2.2.2.2.1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_nc
        exact hmem_nc.1
      have hξR_gt : PD.midPos < PD.pos (PD.xs ξR) := hRpos ξR hξR_mem
      have hξR_not_lt : ¬ PD.pos (PD.xt ξR) < PD.midPos := by have := PD.xs_lt ξR; omega
      have hgap := (mem_GapRows_of_nonCentral PD HP H Bd hA1R hA1 hi02 hrc hColHyp
        hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hξR_nc).1
      rw [decide_eq_false hξR_not_lt] at hgap
      obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hok.1
      have K := hColHyp i (he0i ▸ (hrc e0 he0).2) (he0i ▸ (mem_Hset.mp he0).2.1) hok.2.1
      have hcf : IsCentralFor PD C hi02 (T.qL i0 π) i ξc := by
        have hmem_seg : ξc ∈ (PD.seg π).map Prod.fst := by rw [hfst]; simp
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem_seg
        exact ⟨PD.run i j, PD.run_col i j hok.2.2.2.2.2, π, hπc, rfl, ⟨b, hb, rfl⟩, hξc_cent⟩
      have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 hqi0 K hcf
      have hp_a : pFromEnd PD (PD.xt ξc) false = T.qL i0 π := by
        have := hcp.2.2.2.2.2.2.2.2.1
        rw [← hside_eq, hside_f] at this
        simpa [aOf, ← hside_eq, hside_f] using this
      have hp_ne : pFromEnd PD (PD.xs ξR) false ≠ pFromEnd PD (PD.xt ξc) false := by
        rw [hp_a, hp_eq]
        intro heq; exact hdom.2.2.2.1 (heq ▸ hgap)
      have hend := allPaths_endpoints PD π
      rw [hfst, chainPairs_append, chainPairs_eq_cons_tail PD (PD.xt ξc) R PD.snk] at hend
      have hay_mem : (PD.xt ξc, PD.xs ξR) ∈ (allPaths PD π).map (fun o => (PD.os o, PD.ot o)) := by
        rw [hend, ← hyN, hy_eq]; simp
      obtain ⟨o_adj, -, ho_adj⟩ := List.mem_map.mp hay_mem
      have hos_adj : PD.os o_adj = PD.xt ξc := (Prod.mk.inj ho_adj).1
      have hot_adj : PD.ot o_adj = PD.xs ξR := (Prod.mk.inj ho_adj).2
      have ha_le_y : PD.pos (PD.xt ξc) ≤ PD.pos (PD.xs ξR) := by
        rw [← hos_adj, ← hot_adj]; exact PD.os_le_ot o_adj
      have hsub_mk : lowMksBetween PD (PD.xt ξc) false ⊆ lowMksBetween PD (PD.xs ξR) false := by
        intro m hm
        obtain ⟨hmI, hm1, hm2⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hmI, by
          simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hm1, le_trans hm2 ha_le_y⟩⟩
      have hne_set : lowMksBetween PD (PD.xs ξR) false ≠ lowMksBetween PD (PD.xt ξc) false := by
        intro heq; apply hp_ne; unfold pFromEnd; simp only [heq]
      have hex_j0 : ∃ j0 ∈ lowMksBetween PD (PD.xs ξR) false, j0 ∉ lowMksBetween PD (PD.xt ξc) false := by
        by_contra hall; push Not at hall
        exact hne_set (Finset.Subset.antisymm hall hsub_mk)
      obtain ⟨j0, hj0_in, hj0_out⟩ := hex_j0
      have hSne : (lowMksBetween PD (PD.xs ξR) false).Nonempty := ⟨j0, hj0_in⟩
      have hmax_ex : ∃ m ∈ lowMksBetween PD (PD.xs ξR) false,
          ∀ m' ∈ lowMksBetween PD (PD.xs ξR) false, PD.mkR m' ≤ PD.mkR m :=
        Finset.exists_max_image _ PD.mkR hSne
      set jstar := hmax_ex.choose
      have hjstar_in : jstar ∈ lowMksBetween PD (PD.xs ξR) false := hmax_ex.choose_spec.1
      have hjstar_max : PD.mkR j0 ≤ PD.mkR jstar := hmax_ex.choose_spec.2 j0 hj0_in
      obtain ⟨hj0_Icc, hj0_1, hj0_2⟩ := Finset.mem_filter.mp hj0_in
      obtain ⟨hj0_lo, hj0_hi⟩ := Finset.mem_Icc.mp hj0_Icc
      have hj0_mkL_ge : PD.pos (PD.xt ξc) ≤ PD.mkL j0 := by
        have hnot : ¬ PD.mkR j0 ≤ PD.pos (PD.xt ξc) := fun hle =>
          hj0_out (Finset.mem_filter.mpr ⟨hj0_Icc, by
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hj0_1, hle⟩⟩)
        have hout := PD.xt_out ξc j0
        omega
      obtain ⟨hjs_Icc, -, hjs_2⟩ := Finset.mem_filter.mp hjstar_in
      obtain ⟨hjs_lo, hjs_hi⟩ := Finset.mem_Icc.mp hjs_Icc
      have hjs_mkL_ge : PD.pos (PD.xt ξc) ≤ PD.mkL jstar := by
        by_cases heq : jstar = j0
        · rwa [heq]
        · have hdisj := PD.mk_disj jstar j0 hjs_lo (by have := H.hi0r; omega)
            hj0_lo (by have := H.hi0r; omega) heq
          have hlt0 := PD.mk_lt jstar
          have hlt_j0 := PD.mk_lt j0
          rcases hdisj with h1 | h2
          · omega
          · omega
      have hw_eq : wNFun PD C hi02 i γ = PD.mkOut jstar := by
        unfold wNFun
        dsimp only
        rw [if_neg (by rw [hleftG]; decide), if_neg hy_ne_snk]
        have hS : lowMksBetween PD (yNFun PD C hi02 i γ) false = lowMksBetween PD (PD.xs ξR) false := by
          rw [hy_eq]
        simp only [hS, dif_pos hmax_ex]; rfl
      obtain ⟨o_snk, hos_snk, hot_snk⟩ := PD.Lsnk (PD.xt ξc) (PD.xt_L ξc)
      rw [hy_eq, hw_eq, hnode]
      constructor
      · left
        have hm := PD.mand_mk jstar hjs_lo (by have := H.hi0r; omega) o_adj
          (by rw [hos_adj]; exact hjs_mkL_ge) (by rw [hot_adj]; exact hjs_2)
        rw [hos_adj, hot_adj] at hm
        exact hm.2
      · left
        have hm := PD.mand_mk jstar hjs_lo (by have := H.hi0r; omega) o_snk
          (by rw [hos_snk]; exact hjs_mkL_ge) (by rw [hot_snk]; exact le_trans hjs_2 (PD.pos_snk _))
        rw [hos_snk, hot_snk] at hm
        exact hm.2
  repr := by
    intro a γ π hπ s hcmp
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ
    obtain ⟨hok, hπc, -⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
    obtain ⟨ξc, bN, side, σ, psL, psR, ha_eq, hγ_eq, hleftA, hother, hend, hdx_sum⟩ :=
      term_adj_split PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    obtain ⟨osL, osR, o_adj, hos_eq, hosL, ho_adj, hosR⟩ :=
      list_map_eq_append3 (fun o => (PD.os o, PD.ot o)) hend
    have hoadj_mem : o_adj ∈ (if (mkRM PD C).leftA a then (mkRM PD C).Lp (yNFun PD C hi02 i γ) ((mkRM PD C).nodeOf a)
        else (mkRM PD C).Lp ((mkRM PD C).nodeOf a) (yNFun PD C hi02 i γ)) := by
      rw [hleftA]
      cases side with
      | true =>
        simp only [↓reduceIte] at ho_adj ⊢
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj ho_adj).1, (Prod.mk.inj ho_adj).2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ho_adj ⊢
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj ho_adj).1, (Prod.mk.inj ho_adj).2⟩
    have hv_mem : ((osL ++ osR).map (mkRM PD C).cost).sum ∈ sumCosts PD C (otherPairs PD C hi02 i γ) := by
      rw [mem_sumCosts_iff]
      refine ⟨osL ++ osR, ?_, rfl⟩
      rw [List.map_append, hosL, hosR, hother]
    refine ⟨o_adj, hoadj_mem, baseVec PD C hi02 i γ + ((osL ++ osR).map (mkRM PD C).cost).sum,
      Finset.mem_image.mpr ⟨_, hv_mem, rfl⟩, ?_⟩
    have hF_eq : (Ffam PD C hi02 i j).f π s = (colFlow C i0 i hi02 (PD.run i j)).f π s := by
      unfold Ffam; rw [if_pos ⟨hok.1, hok.2.1, hok.2.2.2.2.2⟩]
    rw [hF_eq, cz_d_eq_of_cmp PD HP H Bd hA1R hA1 hi02 hrc hColHyp hok.1 hok.2.1 hok.2.2.2.2.2 hπc hcmp,
      hdx_sum s, hos_eq]
    have hcost : (((osL ++ o_adj :: osR).map (mkRM PD C).cost).sum s) =
        (mkRM PD C).cost o_adj s + (((osL ++ osR).map (mkRM PD C).cost).sum s) := by
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Pi.add_apply]; ring
    rw [hcost]
    conv_rhs => rw [Pi.add_apply, hγ_eq]
    simp only [baseVec, ← hγ_eq]
    ring
  realize := by
    intro a γ ⟨π₀, hπ₀⟩ s hcmp o ho g hg
    obtain ⟨hπF, hdom, hfo, ha, hγ⟩ := Finset.mem_filter.mp hπ₀
    obtain ⟨hok, -, -⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
    obtain ⟨ξc, bN, side, σ, psL, psR, ha_eq, hγ_eq, hleftA, hother, hend, hdx_sum⟩ :=
      term_adj_split PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨os_other, hos_other, rfl⟩ := (mem_sumCosts_iff PD (otherPairs PD C hi02 i γ) v).mp hv
    rw [hother] at hos_other
    obtain ⟨osL, osR, hos_split, hosL, hosR⟩ := list_map_eq_append2 (fun o => (PD.os o, PD.ot o)) hos_other
    have ho_end : (PD.os o, PD.ot o) = if side then (yNFun PD C hi02 i γ, (mkRM PD C).nodeOf a)
        else ((mkRM PD C).nodeOf a, yNFun PD C hi02 i γ) := by
      rw [hleftA] at ho
      cases side with
      | true =>
        simp only [↓reduceIte] at ho ⊢
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ho).2
        exact Prod.ext h1 h2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ho).2
        exact Prod.ext h1 h2
    have hosAll_end : (osL ++ o :: osR).map (fun o => (PD.os o, PD.ot o)) =
        (allPaths PD π₀).map (fun o => (PD.os o, PD.ot o)) := by
      rw [hend, List.map_append, List.map_cons, hosL, ho_end, hosR]
      simp [List.append_assoc]
    obtain ⟨π', hπ'F, hdom', hfo', ha', hγ', hall', hfst'⟩ :=
      replace_mem_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom hfo ha hγ hosAll_end
    refine ⟨π', Finset.mem_filter.mpr ⟨hπ'F, hdom', hfo', ha', hγ'⟩, ?_⟩
    have hπ'c : π' ∈ (colFlow C i0 i hi02 (PD.run i j)).T := by
      unfold Ffam at hπ'F; rwa [if_pos ⟨hok.1, hok.2.1, hok.2.2.2.2.2⟩] at hπ'F
    have hF_eq : (Ffam PD C hi02 i j).f π' s = (colFlow C i0 i hi02 (PD.run i j)).f π' s := by
      unfold Ffam; rw [if_pos ⟨hok.1, hok.2.1, hok.2.2.2.2.2⟩]
    have hdx_eq : ((PD.seg π').map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum =
        ((PD.seg π₀).map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum := by
      have h1 : ∀ π : T.Term, ((PD.seg π).map (fun b => (C.cz (PD.dx b.1) (T.lowB s) : ℝ))).sum =
          (((PD.seg π).map Prod.fst).map (fun ξ => (C.cz (PD.dx ξ) (T.lowB s) : ℝ))).sum := by
        intro π; rw [List.map_map]; rfl
      rw [h1 π', h1 π₀, hfst']
    rw [hF_eq, cz_d_eq_of_cmp PD HP H Bd hA1R hA1 hi02 hrc hColHyp hok.1 hok.2.1 hok.2.2.2.2.2 hπ'c hcmp,
      hdx_eq, hdx_sum s, hall']
    have hcost : (((osL ++ o :: osR).map (mkRM PD C).cost).sum s) =
        (mkRM PD C).cost o s + ((os_other.map (mkRM PD C).cost).sum s) := by
      rw [hos_split]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Pi.add_apply]; ring
    rw [hcost]
    conv_rhs => rw [Pi.add_apply, hγ_eq]
    simp only [baseVec, ← hγ_eq]
    ring
  box := by
    intro a γ ⟨π₀, hπ₀⟩ s hcmp
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ₀
    obtain ⟨hok, hπc, -⟩ :=
      dom9_term_info PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom
    obtain ⟨ξc, bN, side, σ, psL, psR, ha_eq, hγ_eq, hleftA, hother, hend, hdx_sum⟩ :=
      term_adj_split PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    obtain ⟨e0, he0, he0i⟩ := Finset.mem_image.mp hok.1
    have hi0 : i0 ≤ i := he0i ▸ (hrc e0 he0).2
    have hir : i ≤ T.r := he0i ▸ (mem_Hset.mp he0).2.1
    have K := hColHyp i hi0 hir hok.2.1
    have hprops := HP.term_exc_props H Bd hA1R hA1 K hi02 (PD.run_col i j hok.2.2.2.2.2) hπc
    -- 为 seg π₀ 的每个外出段取一条固定 𝓛-桥
    have hbr_ex : ∀ e ∈ (PD.seg π₀).map Prod.fst, ∃ o : PD.Ω, PD.os o = PD.xs e ∧ PD.ot o = PD.xt e := by
      intro e he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
      have hlo := (hprops.2.1 b hb).2.2.2.1
      have hBi0_le : (T.val (T.B i0) : ℝ) ≤ (T.val (T.B i) : ℝ) := by
        exact_mod_cast B_mono_high PD le_rfl hi0 hir
      have hR7pos : (0 : ℝ) < (PD.R7 : ℝ) := by exact_mod_cast (show 0 < PD.R7 by have := PD.hR7_pos; omega)
      have hfar_lt : ((PD.Rfar : ℤ) * T.val (T.A i0) : ℝ) < (PD.ht (PD.xt b.1) - PD.ht (PD.xs b.1) : ℝ) := by
        have h1 : (PD.Rfar : ℝ) * (PD.R7 : ℝ) < (2 : ℝ) ^ PD.Gstar := by exact_mod_cast PD.hRfar_G
        have h2 : (2 : ℝ) ^ PD.Gstar * (T.val (T.A i0) : ℝ) ≤ (T.val (T.B i0) : ℝ) := by
          exact_mod_cast PD.hBi0_ge
        have hA : (0 : ℝ) < (T.val (T.A i0) : ℝ) := by exact_mod_cast (show 0 < T.val (T.A i0) by have := PD.hAi0_pos; omega)
        have h3 : (PD.Rfar : ℝ) * (T.val (T.A i0) : ℝ) < (T.val (T.B i0) : ℝ) / (PD.R7 : ℝ) := by
          rw [lt_div_iff₀ hR7pos]
          have h4 := mul_lt_mul_of_pos_right h1 hA
          nlinarith
        have h4 : (T.val (T.B i0) : ℝ) / (PD.R7 : ℝ) ≤ (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) :=
          div_le_div_of_nonneg_right hBi0_le hR7pos.le
        push_cast; linarith
      exact PD.Lpath_far (PD.xs b.1) (PD.xt b.1) (PD.xs_L b.1) (PD.xt_L b.1) (PD.xs_lt b.1).le
        (by exact_mod_cast hfar_lt)
    let br : PD.Ξ → PD.Ω := fun e =>
      if h : ∃ o : PD.Ω, PD.os o = PD.xs e ∧ PD.ot o = PD.xt e then h.choose else PD.lp0 π₀
    let es := (PD.seg π₀).map Prod.fst
    let brs : List PD.Ω := es.map br
    have hbrs_end : brs.map (fun o => (PD.os o, PD.ot o)) =
        es.map (fun ξ => (PD.xs ξ, PD.xt ξ)) := by
      simp only [brs, List.map_map]
      apply List.map_congr_left
      intro e he
      have hex := hbr_ex e he
      simp only [Function.comp_apply, br, dif_pos hex]
      exact Prod.ext hex.choose_spec.1 hex.choose_spec.2
    -- 取固定偏移 φ
    let φ : ℝ :=
      ((brs.map (mkRM PD C).cost).sum s) -
      ((if side then (C.cz (PD.hZ bN.1) (T.lowB s) : ℝ) else -(C.cz (PD.hZ bN.1) (T.lowB s) : ℝ)) +
        ∑ ξ ∈ ncSetOf PD C hi02 i γ, (C.cz (PD.dx ξ) (T.lowB s) : ℝ))
    refine ⟨φ, ?_⟩
    intro o ho g hg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨os_other, hos_other, rfl⟩ := (mem_sumCosts_iff PD (otherPairs PD C hi02 i γ) v).mp hv
    rw [hother] at hos_other
    obtain ⟨osL, osR, hos_split, hosL, hosR⟩ := list_map_eq_append2 (fun o => (PD.os o, PD.ot o)) hos_other
    have ho_end : (PD.os o, PD.ot o) = if side then (yNFun PD C hi02 i γ, (mkRM PD C).nodeOf a)
        else ((mkRM PD C).nodeOf a, yNFun PD C hi02 i γ) := by
      rw [hleftA] at ho
      cases side with
      | true =>
        simp only [↓reduceIte] at ho ⊢
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ho).2
        exact Prod.ext h1 h2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ho ⊢
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ho).2
        exact Prod.ext h1 h2
    have hosAll_end : (osL ++ o :: osR).map (fun o => (PD.os o, PD.ot o)) =
        chainPairs PD PD.src ((PD.seg π₀).map Prod.fst) PD.snk := by
      rw [← allPaths_endpoints PD π₀, hend, List.map_append, List.map_cons, hosL, ho_end, hosR]
      simp [List.append_assoc]
    obtain ⟨o_full, hs_full, ht_full, hdl_full⟩ :=
      concat_chainPairs PD PD.src PD.snk ((PD.seg π₀).map Prod.fst) (osL ++ o :: osR) brs
        hosAll_end hbrs_end
    obtain ⟨π_full, hπ_full, hrel_full⟩ := PD.Lfull o_full hs_full ht_full
    have hBs := H.hB (s.1 + 1) (by omega) (by have := H.hi0r; omega)
    have hcz_full := C.coord_rel hrel_full hBs
    change C.cz (T.d π_full - (PD.dc + PD.dl o_full)) (T.lowB s) = 0 at hcz_full
    have hcz_list : ∀ (l : List PD.Ω),
        (C.cz (l.map PD.dl).sum (T.lowB s) : ℝ) = ((l.map (mkRM PD C).cost).sum s) := by
      intro l; induction l with
      | nil =>
        have hc0 : C.cz (0 : ZV T.σ) (T.lowB s) = 0 := by
          have h0 := C.cz_add 0 0 (T.lowB s); rw [add_zero] at h0; linarith
        simp [hc0]
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons, C.cz_add, Rat.cast_add, Pi.add_apply, ih]; rfl
    have hval_eq : (C.cz (T.d π_full) (T.lowB s) : ℝ) =
        φ + (mkRM PD C).cost o s + (baseVec PD C hi02 i γ + (os_other.map (mkRM PD C).cost).sum) s := by
      rw [C.cz_sub, C.cz_add] at hcz_full
      have h1 : (C.cz (T.d π_full) (T.lowB s) : ℝ) =
          (C.cz PD.dc (T.lowB s) : ℝ) + (C.cz (PD.dl o_full) (T.lowB s) : ℝ) := by
        exact_mod_cast (show C.cz (T.d π_full) (T.lowB s) =
          C.cz PD.dc (T.lowB s) + C.cz (PD.dl o_full) (T.lowB s) by linarith)
      rw [h1, hdl_full, C.cz_add, Rat.cast_add, hcz_list, hcz_list]
      have hcost : (((osL ++ o :: osR).map (mkRM PD C).cost).sum s) =
          (mkRM PD C).cost o s + ((os_other.map (mkRM PD C).cost).sum s) := by
        rw [hos_split]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Pi.add_apply]; ring
      rw [hcost]
      conv_rhs => rw [Pi.add_apply, hγ_eq]
      simp only [φ, baseVec, ← hγ_eq]
      ring
    rw [← hval_eq]
    obtain ⟨n, hn1, hkk_eq, hbox⟩ := (box20 H Bd hA1R hA1).1 (s.1 + 1) (by omega) (by have := s.2; omega)
    obtain ⟨b, hb_lt, hb_eq⟩ := hbox π_full hπ_full
    have hk_eq : kVec PD C s = n := by
      unfold kVec; rw [hkk_eq, Nat.floor_natCast]
    rw [show T.lowB s = some (T.B (s.1 + 1)) from rfl, hb_eq, hk_eq]
    have hb_le : b + 1 ≤ n := hb_lt
    have hb_leR : (b : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hb_le
    exact ⟨Nat.cast_nonneg b, by linarith⟩
  ne_src := by
    intro a γ ⟨π, hπ⟩ hleftA
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ
    obtain ⟨ξc, _, side, _, ha_eq, _, _, hside_eq, -⟩ :=
      term_decomp_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    have hside_t : side = true := by rw [ha_eq] at hleftA; exact hleftA
    have hnode : (mkRM PD C).nodeOf a = PD.xs ξc := by
      rw [ha_eq]; simp [mkRM, aOf, ← hside_eq, hside_t]
    obtain ⟨o, hos, hot⟩ := PD.Lsrc (PD.xs ξc) (PD.xs_L ξc)
    exact ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hos, hnode.symm ▸ hot⟩⟩
  ne_snk := by
    intro a γ ⟨π, hπ⟩ hleftA
    obtain ⟨hπF, hdom, -, ha, hγ⟩ := Finset.mem_filter.mp hπ
    obtain ⟨ξc, _, side, _, ha_eq, _, _, hside_eq, -⟩ :=
      term_decomp_Q PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπF hdom ha hγ
    have hside_f : side = false := by rw [ha_eq] at hleftA; exact hleftA
    have hnode : (mkRM PD C).nodeOf a = PD.xt ξc := by
      rw [ha_eq]; simp [mkRM, aOf, ← hside_eq, hside_f]
    obtain ⟨o, hos, hot⟩ := PD.Lsnk (PD.xt ξc) (PD.xt_L ξc)
    exact ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnode.symm ▸ hos, hot⟩⟩

end Models

end Core

end Sec1011

end TruncData

end Scholz.S58
