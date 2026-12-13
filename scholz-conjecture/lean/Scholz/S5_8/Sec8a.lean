module

public import Mathlib
public import Scholz.S5_8.PathIface
public import Scholz.S5_8.Sec7d
public import Scholz.S5_8.CoordsExist

@[expose] public section

/-!
# 第 8.1 节：高投影 `prHigh`、(28)、(29)、外出段高坐标与中央段唯一性

本文件在 `PathData T i0` 与 `Low T C i0` 上实现第 8.1 节：
* 用四步基扩充（`relSpace` → `V = ⟨𝟏, B_1..B_{i0-1}, {dl o}⟩` → 添上 `B_{i0}..B_r` → 扩成全空间基）
  得到整矩阵 `MZ` 与有界分母的线性高投影 `pr : QV T.σ →ₗ[ℚ] (ℕ → ℚ)`；
* 证明 `B_{i0}, …, B_r` 模 `V` 线性无关，从而 `pr` 在 `relSpace` 与 `V` 上为零、在 `B_j` 上为单位向量，
  且在由 `𝟏, B_1..B_r` 张成的向量上与 `C.cz` 的高端坐标一致；
* 证明 **(28)**（高投影为零时 `|evZ w| < R6 · A_{i0} < B_{i0} / R12`）与 **(29)**（高投影非零时的符号与尺度估计）；
* 证明外出段 `dx ξ` 与末槽 `span (last ξ)` 的高投影非负、在激活列处 `≥ 1`；
* 证明 `(25)` 中每一项的每个外出段都在当前列 `i` 激活、层距满足 (29)、高端短串只在当前列 `i`、
  且存在唯一的中央段（恰好漏掉 `i0` 与 `i`，其余外出段不漏任何低端标记、`i0` 或 `i`）。
-/

open Finset Matrix

namespace Scholz.S58

namespace TruncData

section Sec8a

variable {T : TruncData} {i0 : ℕ} (PD : PathData T i0) {C : Coords T.val PD.Rr}

/-! ## 一、尺度辅助不等式 -/

lemma B_pos_high (PD : PathData T i0) {j : ℕ} (hj0 : i0 ≤ j) (hjr : j ≤ T.r) :
    0 < T.val (T.B j) := by
  induction j with
  | zero =>
    have h0 : i0 = 0 := by omega
    subst h0
    have h1 := PD.hAi0_pos
    have h2 := PD.hBi0_ge
    have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ PD.Gstar := one_le_pow₀ (by norm_num)
    nlinarith
  | succ k ih =>
    rcases eq_or_lt_of_le hj0 with heq | hlt
    · rw [← heq]
      have h1 := PD.hAi0_pos
      have h2 := PD.hBi0_ge
      have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ PD.Gstar := one_le_pow₀ (by norm_num)
      nlinarith
    · have hk := ih (by omega) (by omega)
      have hstep := PD.hB_step k (by omega) (by omega)
      have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ PD.Gstar := one_le_pow₀ (by norm_num)
      nlinarith

lemma B_mono_high (PD : PathData T i0) {a b : ℕ} (ha : i0 ≤ a) (hab : a ≤ b) (hb : b ≤ T.r) :
    T.val (T.B a) ≤ T.val (T.B b) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := PD.hB_step k (by omega) (by omega)
      have hpos : (0 : ℤ) < T.val (T.B k) := B_pos_high PD (by omega) (by omega)
      have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ PD.Gstar := one_le_pow₀ (by norm_num)
      nlinarith

lemma B_step_of_lt (PD : PathData T i0) {a b : ℕ} (ha : i0 ≤ a) (hab : a < b) (hb : b ≤ T.r) :
    (2 : ℤ) ^ PD.Gstar * T.val (T.B a) ≤ T.val (T.B b) := by
  have h1 := PD.hB_step a ha (by omega)
  have h2 := B_mono_high PD (by omega) (show a + 1 ≤ b by omega) hb
  linarith

lemma hiMatBound_ge (PD : PathData T i0) :
    max 1 (max (PD.Rr : ℤ) (4 * (PD.Rc : ℤ))) ≤ hiMatBound T PD.Rr PD.Rc := by
  unfold hiMatBound
  have hd : (1 : ℤ) ≤ (Fintype.card (Option T.σ) : ℤ) := by
    have : 0 < Fintype.card (Option T.σ) := Fintype.card_pos
    omega
  have hHc : (1 : ℤ) ≤ T.Hc PD.Rr := T.one_le_Hc
  have hm : (1 : ℤ) ≤ max 1 (max (PD.Rr : ℤ) (4 * (PD.Rc : ℤ))) := le_max_left _ _
  have h1 : (1 : ℤ) ≤ (Fintype.card (Option T.σ) : ℤ) * T.Hc PD.Rr := by nlinarith
  nlinarith

lemma one_le_hiDetBound (PD : PathData T i0) : (1 : ℤ) ≤ hiDetBound T PD.Rr PD.Rc := by
  unfold hiDetBound
  have h1 : (1 : ℤ) ≤ ((Fintype.card (Option T.σ)).factorial : ℤ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card (Option T.σ))
  have h2 : (1 : ℤ) ≤ hiMatBound T PD.Rr PD.Rc := le_trans (le_max_left _ _) (hiMatBound_ge PD)
  have h3 : (1 : ℤ) ≤ (hiMatBound T PD.Rr PD.Rc) ^ Fintype.card (Option T.σ) := one_le_pow₀ h2
  nlinarith

/-! ## 二、高投影的构造与性质 -/

/-- 第 8.1 节的高投影结构（含子空间 `Vsub`、`Vhi` 以及 (28)/(29) 尺度界）。 -/
structure HiProj (PD : PathData T i0) (C : Coords T.val PD.Rr) where
  pr : QV T.σ →ₗ[ℚ] (ℕ → ℚ)
  Vsub : Submodule ℚ (QV T.σ)
  Vhi : Submodule ℚ (QV T.σ)
  Vsub_le_Vhi : Vsub ≤ Vhi
  rel_le_Vsub : relSpace T.val PD.Rr ≤ Vsub
  oneZ_mem_Vsub : toQ (oneZ (σ := T.σ)) ∈ Vsub
  lowB_mem_Vsub : ∀ s, 1 ≤ s → s < i0 → toQ (T.e (T.B s)) ∈ Vsub
  dl_mem_Vsub : ∀ o : PD.Ω, toQ (PD.dl o) ∈ Vsub
  hiB_mem_Vhi : ∀ j, i0 ≤ j → j ≤ T.r → toQ (T.e (T.B j)) ∈ Vhi
  pr_zero_of_Vsub : ∀ w ∈ Vsub, pr w = 0
  pr_hiB : ∀ j, i0 ≤ j → j ≤ T.r → pr (toQ (T.e (T.B j))) = Pi.single j 1
  pr_supp : ∀ w j, (j < i0 ∨ T.r < j) → pr w j = 0
  /-- 在仅支于 `𝟏, B_1..B_r` 的向量上，高投影与 `C.cz` 的高端坐标一致。 -/
  pr_eq_cz_of_supp : ∀ x : ZV T.σ,
    (∀ o ∈ C.Bs, o ≠ none → (∀ j, 1 ≤ j → j ≤ T.r → o ≠ some (T.B j)) → C.cz x o = 0) →
    ∀ j, i0 ≤ j → j ≤ T.r → pr (toQ x) j = C.cz x (some (T.B j))
  /-- (28)：高投影为零时的实际值上界。 -/
  eq28 : ∀ w : ZV T.σ, toQ w ∈ Vhi → (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) →
    (∀ j, i0 ≤ j → j ≤ T.r → pr (toQ w) j = 0) →
    (|evZ T.val w| : ℝ) < (PD.R6 : ℝ) * (T.val (T.A i0) : ℝ)
  /-- 非零高投影的符号与尺度界（涵盖 (29) 与 (33)）。 -/
  scale_nonzero : ∀ w : ZV T.σ, toQ w ∈ Vhi → (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) →
    ∀ j_max, i0 ≤ j_max → j_max ≤ T.r →
    pr (toQ w) j_max ≠ 0 → (∀ j, j_max < j → j ≤ T.r → pr (toQ w) j = 0) →
    (0 < pr (toQ w) j_max →
      (T.val (T.B j_max) : ℝ) / (PD.R7 : ℝ) < (evZ T.val w : ℝ) ∧
      (evZ T.val w : ℝ) < (PD.R7 : ℝ) * (T.val (T.B j_max) : ℝ)) ∧
    (pr (toQ w) j_max < 0 → (evZ T.val w : ℝ) < -(T.val (T.B j_max) : ℝ) / (PD.R7 : ℝ))
  /-- 若高投影处处非负且在 `j₀` 处至少为 1，则实际值大于 `B_{j₀} / 2`。 -/
  evZ_ge_half_of_ge_one : ∀ w : ZV T.σ, toQ w ∈ Vhi → (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) →
    (∀ j, 0 ≤ pr (toQ w) j) → ∀ j₀, i0 ≤ j₀ → j₀ ≤ T.r → 1 ≤ pr (toQ w) j₀ →
    (T.val (T.B j₀) : ℝ) / 2 < (evZ T.val w : ℝ)

private lemma scale_nonzero_pos_arith {d N err ev B H R7 : ℝ} {dZ NZ : ℤ}
    (hd : d = (dZ : ℝ)) (hN : N = (NZ : ℝ)) (hd_ne : dZ ≠ 0)
    (hmain : d * ev = N * B + err)
    (hpos : 0 < N / d) (hB : 0 < B) (hH1 : 1 ≤ H)
    (hd_ge : 1 ≤ |d|) (hd_le : |d| ≤ H)
    (hN_ge : 1 ≤ |N|) (hN_le : |N| ≤ H)
    (herr : 2 * |err| < B) (hR7 : 10 * H < R7) :
    B / R7 < ev ∧ ev < R7 * B := by
  have hd_neR : d ≠ 0 := by rw [hd]; exact_mod_cast hd_ne
  have hR7pos : 0 < R7 := by linarith
  have hprod : 0 < d * N := by
    have : d * N = (N / d) * d ^ 2 := by field_simp [hd_neR]
    rw [this]; exact mul_pos hpos (sq_pos_of_ne_zero hd_neR)
  have hmul_eq : |d| * ev = |N| * B + (if 0 < d then err else -err) := by
    by_cases hdp : 0 < d
    · have hnp : 0 < N := by nlinarith
      rw [if_pos hdp, abs_of_pos hdp, abs_of_pos hnp]; exact hmain
    · have hdn : d < 0 := lt_of_le_of_ne (not_lt.mp hdp) hd_neR
      have hnn : N < 0 := by nlinarith
      rw [if_neg hdp, abs_of_neg hdn, abs_of_neg hnn]; linarith
  have herr_lo : -|err| ≤ (if 0 < d then err else -err) := by
    split_ifs
    · exact neg_abs_le err
    · exact neg_le_neg (le_abs_self err)
  have herr_hi : (if 0 < d then err else -err) ≤ |err| := by
    split_ifs
    · exact le_abs_self err
    · exact neg_le.mp (neg_abs_le err)
  constructor
  · rw [div_lt_iff₀ hR7pos]
    have hlow : B / 2 < |d| * ev := by nlinarith
    nlinarith
  · have hup : |d| * ev < (H + 1) * B := by nlinarith
    have hev_pos : 0 < ev := by
      have hd_pos : 0 < |d| := abs_pos.mpr hd_neR
      have hlow : B / 2 < |d| * ev := by nlinarith
      nlinarith
    nlinarith

private lemma scale_nonzero_neg_arith {d N err ev B H R7 : ℝ} {dZ NZ : ℤ}
    (hd : d = (dZ : ℝ)) (hN : N = (NZ : ℝ)) (hd_ne : dZ ≠ 0)
    (hmain : d * ev = N * B + err)
    (hneg : N / d < 0) (hB : 0 < B) (hH1 : 1 ≤ H)
    (hd_le : |d| ≤ H) (hN_ge : 1 ≤ |N|)
    (herr : 2 * |err| < B) (hR7 : 10 * H < R7) :
    ev < -B / R7 := by
  have hd_neR : d ≠ 0 := by rw [hd]; exact_mod_cast hd_ne
  have hR7pos : 0 < R7 := by linarith
  have hprod : d * N < 0 := by
    have : d * N = (N / d) * d ^ 2 := by field_simp [hd_neR]
    rw [this]; exact mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hd_neR)
  have hmul_eq : |d| * ev = -|N| * B + (if 0 < d then err else -err) := by
    by_cases hdp : 0 < d
    · have hnn : N < 0 := by nlinarith
      rw [if_pos hdp, abs_of_pos hdp, abs_of_neg hnn]; linarith
    · have hdn : d < 0 := lt_of_le_of_ne (not_lt.mp hdp) hd_neR
      have hnp : 0 < N := by nlinarith
      rw [if_neg hdp, abs_of_neg hdn, abs_of_pos hnp]; linarith
  have herr_hi : (if 0 < d then err else -err) ≤ |err| := by
    split_ifs
    · exact le_abs_self err
    · exact neg_le.mp (neg_abs_le err)
  rw [lt_div_iff₀ hR7pos]
  have hup : |d| * ev < -B / 2 := by nlinarith
  have hev_neg : ev < 0 := by
    have hd_pos : 0 < |d| := abs_pos.mpr hd_neR
    nlinarith
  nlinarith

private structure HiCore (PD : PathData T i0) where
  pr : QV T.σ →ₗ[ℚ] (ℕ → ℚ)
  Vsub : Submodule ℚ (QV T.σ)
  Vhi : Submodule ℚ (QV T.σ)
  Vsub_le_Vhi : Vsub ≤ Vhi
  rel_le_Vsub : relSpace T.val PD.Rr ≤ Vsub
  oneZ_mem_Vsub : toQ (oneZ (σ := T.σ)) ∈ Vsub
  lowB_mem_Vsub : ∀ s, 1 ≤ s → s < i0 → toQ (T.e (T.B s)) ∈ Vsub
  dl_mem_Vsub : ∀ o : PD.Ω, toQ (PD.dl o) ∈ Vsub
  hiB_mem_Vhi : ∀ j, i0 ≤ j → j ≤ T.r → toQ (T.e (T.B j)) ∈ Vhi
  pr_zero_of_Vsub : ∀ w ∈ Vsub, pr w = 0
  pr_hiB : ∀ j, i0 ≤ j → j ≤ T.r → pr (toQ (T.e (T.B j))) = Pi.single j 1
  pr_supp : ∀ w j, (j < i0 ∨ T.r < j) → pr w j = 0
  detZ : ℤ
  hdetZ_ne : detZ ≠ 0
  hdet_bd : |detZ| ≤ hiDetBound T PD.Rr PD.Rc
  hdet_ge1 : 1 ≤ |detZ|
  cram : ZV T.σ → ℕ → ℤ
  remZ : ZV T.σ → ℤ
  hcram_eq : ∀ w j, i0 ≤ j → j ≤ T.r → (cram w j : ℚ) = (detZ : ℚ) * pr (toQ w) j
  hcram_bd : ∀ w, (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) → ∀ j, i0 ≤ j → j ≤ T.r →
    |cram w j| ≤ hiDetBound T PD.Rr PD.Rc
  hrem_lt : ∀ w, (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) → |remZ w| < (PD.R6 : ℤ) * T.val (T.A i0)
  hexpand : ∀ w, toQ w ∈ Vhi → detZ * evZ T.val w = remZ w + ∑ j ∈ Icc i0 T.r, cram w j * T.val (T.B j)
  htail_lt : ∀ (a : ℕ → ℤ) (rem : ℤ) (j_max : ℕ), i0 ≤ j_max → j_max ≤ T.r →
    (∀ j ∈ Ico i0 j_max, |a j| ≤ hiDetBound T PD.Rr PD.Rc) →
    |rem| < (PD.R6 : ℤ) * T.val (T.A i0) →
    2 * |∑ j ∈ Ico i0 j_max, a j * T.val (T.B j) + rem| < T.val (T.B j_max)

private theorem exists_HiCore (H : Low T C i0) : Nonempty (HiCore PD) := by
  classical
  -- 候选向量索引类型：小关系、𝓛 子路径、原单位向量
  let ι := (ZV T.σ ⊕ PD.Ω) ⊕ Option T.σ
  let candZ : ι → ZV T.σ := Sum.elim (Sum.elim id PD.dl) (fun o => Pi.single o 1)
  let candQ : ι → QV T.σ := fun i => toQ (candZ i)
  have hcand_unit : ∀ o : Option T.σ, candQ (Sum.inr o) = Pi.single o 1 := by
    intro o; funext r; simp [candQ, candZ, toQ, Pi.single_apply]
  let S0 : Set ι := (fun x => Sum.inl (Sum.inl x)) '' SRZ T.val PD.Rr
  let LowOpts : Finset (Option T.σ) :=
    insert none ((Icc 1 (i0 - 1)).image (fun s => some (T.B s)))
  let S1 : Set ι := (fun o => Sum.inl (Sum.inr o)) '' Set.univ ∪
    (fun o => Sum.inr o) '' (LowOpts : Set (Option T.σ))
  let HiOpts : Finset (Option T.σ) := (Icc i0 T.r).image (fun j => some (T.B j))
  let S2 : Set ι := (fun o => Sum.inr o) '' (HiOpts : Set (Option T.σ))
  let S3 : Set ι := Set.range Sum.inr
  -- 四步线性无关扩充
  obtain ⟨b0, hb0t, -, hb0span, hb0li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ candQ) (Set.empty_subset S0)
  obtain ⟨b1, hb1t, hb01, hb1span, hb1li⟩ := exists_linearIndepOn_extension hb0li
    (Set.subset_union_left : b0 ⊆ b0 ∪ S1)
  obtain ⟨b2, hb2t, hb12, hb2span, hb2li⟩ := exists_linearIndepOn_extension hb1li
    (Set.subset_union_left : b1 ⊆ b1 ∪ S2)
  obtain ⟨b3, hb3t, hb23, hb3span, hb3li⟩ := exists_linearIndepOn_extension hb2li
    (Set.subset_union_left : b2 ⊆ b2 ∪ S3)
  have hb3sub : b3 ⊆ S0 ∪ S1 ∪ S3 := by
    intro i hi
    rcases hb3t hi with h | h
    · rcases hb2t h with h' | h'
      · rcases hb1t h' with h'' | h''
        · exact Or.inl (Or.inl (hb0t h''))
        · exact Or.inl (Or.inr h'')
      · obtain ⟨o, _, rfl⟩ := h'; exact Or.inr ⟨o, rfl⟩
    · exact Or.inr h
  have hS0fin : S0.Finite := (SRZ_finite T.val PD.Rr).image _
  have hS1fin : S1.Finite := Set.Finite.union (Set.finite_univ.image _) ((LowOpts.finite_toSet).image _)
  have hS3fin : S3.Finite := Set.finite_range _
  have hfin : b3.Finite := Set.Finite.subset (Set.Finite.union (Set.Finite.union hS0fin hS1fin) hS3fin) hb3sub
  letI : Fintype b3 := hfin.fintype
  have hspan_top : (⊤ : Submodule ℚ (QV T.σ)) ≤ Submodule.span ℚ (Set.range (fun i : b3 => candQ (i : ι))) := by
    have hunits : ∀ o : Option T.σ, (Pi.single o 1 : QV T.σ) ∈
        Submodule.span ℚ (Set.range (fun i : b3 => candQ (i : ι))) := by
      intro o
      have hm : candQ (Sum.inr o) ∈ candQ '' (b2 ∪ S3) := ⟨Sum.inr o, Or.inr ⟨o, rfl⟩, rfl⟩
      have h2 := hb3span hm
      rw [Set.image_eq_range] at h2
      rwa [hcand_unit o] at h2
    intro x _
    have hx : x = ∑ o, x o • (Pi.single o 1 : QV T.σ) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ (fun o _ => Submodule.smul_mem _ _ (hunits o))
  let bb := Module.Basis.mk hb3li hspan_top
  have hcard : Fintype.card b3 = Fintype.card (Option T.σ) := by
    have h1 := Module.finrank_eq_card_basis bb
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : Option T.σ ≃ b3 := Fintype.equivOfCardEq hcard.symm
  let col : Option T.σ → ι := fun k => (e k : ι)
  let MZ : Matrix (Option T.σ) (Option T.σ) ℤ := Matrix.of fun r k => candZ (col k) r
  let MQ : Matrix (Option T.σ) (Option T.σ) ℚ := Matrix.of fun r k => (candZ (col k) r : ℚ)
  have hMQ_eq : MQ = MZ.map (Int.castRingHom ℚ) := by ext r k; simp [MQ, MZ]
  have hli : LinearIndependent ℚ (fun k => candQ (col k)) := hb3li.comp (fun k => e k) e.injective
  have hMQ_col : MQ.col = fun k => candQ (col k) := by
    funext k r; simp [Matrix.col, MQ, candQ, toQ]
  have hMQ_unit : IsUnit MQ := by rw [← linearIndependent_col_iff_isUnit, hMQ_col]; exact hli
  have hMQ_inj : Function.Injective MQ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hMQ_unit
  have hdetQ : MQ.det = (MZ.det : ℚ) := by
    rw [hMQ_eq]; exact (RingHom.map_det (Int.castRingHom ℚ) MZ).symm
  have hdetQ_ne : MQ.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det MQ).mp hMQ_unit |>.ne_zero
  have hdetZ_ne : MZ.det ≠ 0 := by intro h; apply hdetQ_ne; rw [hdetQ, h]; simp
  -- 矩阵元素界
  have hMZ_bd : ∀ r k, |MZ r k| ≤ hiMatBound T PD.Rr PD.Rc := by
    intro r k
    have hbd1 : max 1 (max (PD.Rr : ℤ) (4 * (PD.Rc : ℤ))) ≤ hiMatBound T PD.Rr PD.Rc :=
      hiMatBound_ge PD
    have hRc0 : (0 : ℤ) ≤ PD.Rc := Int.natCast_nonneg _
    have hk : col k ∈ b3 := (e k).2
    rcases hb3sub hk with (h | h) | h
    · obtain ⟨x, hx, heq⟩ := h
      simp only [MZ, Matrix.of_apply, ← heq, candZ, Sum.elim_inl, id]
      exact le_trans (hx.1 r) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbd1)
    · rcases h with ⟨o, -, heq⟩ | ⟨o, -, heq⟩
      · simp only [MZ, Matrix.of_apply, ← heq, candZ, Sum.elim_inl, Sum.elim_inr]
        have := PD.dl_coef o r
        have h4 : (PD.Rc : ℤ) ≤ 4 * (PD.Rc : ℤ) := by linarith
        exact le_trans this (le_trans (le_trans h4 (le_trans (le_max_right _ _) (le_max_right _ _))) hbd1)
      · simp only [MZ, Matrix.of_apply, ← heq, candZ, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp only [abs_one, abs_zero] <;> linarith [le_max_left (1 : ℤ) (max (PD.Rr : ℤ) (4 * (PD.Rc : ℤ)))]
    · obtain ⟨o, heq⟩ := h
      simp only [MZ, Matrix.of_apply, ← heq, candZ, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp only [abs_one, abs_zero] <;> linarith [le_max_left (1 : ℤ) (max (PD.Rr : ℤ) (4 * (PD.Rc : ℤ)))]
  have hdet_bd : |MZ.det| ≤ hiDetBound T PD.Rr PD.Rc := abs_det_le MZ _ hMZ_bd
  have hdet_ge1 : (1 : ℤ) ≤ |MZ.det| := Int.one_le_abs hdetZ_ne
  -- 坐标映射 coordH : QV T.σ →ₗ[ℚ] (Option T.σ → ℚ)
  let coordH : QV T.σ →ₗ[ℚ] (Option T.σ → ℚ) :=
    (MQ.det)⁻¹ • Matrix.cramer MQ
  have hMQ_coord : ∀ x : QV T.σ, MQ *ᵥ coordH x = x := by
    intro x
    simp only [coordH, LinearMap.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_cramer,
      smul_smul, inv_mul_cancel₀ hdetQ_ne, one_smul]
  have hcoord_col : ∀ k : Option T.σ, coordH (candQ (col k)) = Pi.single k 1 := by
    intro k
    apply hMQ_inj
    rw [hMQ_coord]
    funext r
    simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply, candQ, toQ]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Pi.single_apply, hk']
    · simp
  have hrep : ∀ s ⊆ b3, ∀ x ∈ Submodule.span ℚ (candQ '' s),
      ∀ k, col k ∉ s → coordH x k = 0 := by
    intro s hs x hx
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).mp hx
    have hmul : MQ *ᵥ (fun k => l (col k)) = Finsupp.linearCombination ℚ candQ l := by
      rw [← sum_equiv_linearCombination e l (fun i hi => hs (hl hi)) candQ]
      funext r
      simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, col, candQ, toQ]
      apply Finset.sum_congr rfl; intro k _; ring
    have heq : coordH (Finsupp.linearCombination ℚ candQ l) = fun k => l (col k) :=
      hMQ_inj (by rw [hMQ_coord, hmul])
    intro k hk
    rw [heq]
    exact Finsupp.notMem_support_iff.mp (fun h => hk (hl h))
  -- 对任何系数界 ≤ 4 Rc 的整数向量 w，Cramer 分子 N = cramer MZ w 的界与值展开
  have hcramer_eq : ∀ w : ZV T.σ, ∀ k,
      (Matrix.cramer MZ w k : ℚ) = (MZ.det : ℚ) * coordH (toQ w) k := by
    intro w
    have h1 : MQ *ᵥ (fun k => (Matrix.cramer MZ w k : ℚ)) = MQ *ᵥ ((MZ.det : ℚ) • coordH (toQ w)) := by
      rw [Matrix.mulVec_smul, hMQ_coord]
      have hNZ := Matrix.mulVec_cramer MZ w
      funext r
      have hr := congrFun hNZ r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, MZ, MQ, toQ] at hr ⊢
      have : ((∑ k, candZ (col k) r * Matrix.cramer MZ w k : ℤ) : ℚ) = ((MZ.det * w r : ℤ) : ℚ) := by
        rw [hr]
      simpa [Int.cast_sum, Int.cast_mul] using this
    intro k
    have := congrFun (hMQ_inj h1) k
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hcramer_bd : ∀ w : ZV T.σ, (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) →
      ∀ k, |Matrix.cramer MZ w k| ≤ hiDetBound T PD.Rr PD.Rc := by
    intro w hw k
    rw [Matrix.cramer_apply]
    apply abs_det_le
    intro i j
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact le_trans (hw i) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hiMatBound_ge PD))
    · exact hMZ_bd i j
  -- 每列在 b0 中的实际值为 0，在 b1 \ b0 中的实际值 ≤ R2 * A_{i0}
  have hb0_ev : ∀ k, col k ∈ b0 → evZ T.val (candZ (col k)) = 0 := by
    intro k hk
    obtain ⟨x, hx, heq⟩ := hb0t hk
    rw [← heq]; exact hx.2
  have hb1_ev : ∀ k, col k ∈ b1 → |evZ T.val (candZ (col k))| ≤ (PD.R2 : ℤ) * T.val (T.A i0) := by
    intro k hk
    have hAi0 := PD.hAi0_pos
    have hR2 := PD.hR2_pos
    rcases hb1t hk with h0 | h1
    · rw [hb0_ev k h0, abs_zero]; nlinarith
    · rcases h1 with ⟨o, -, heq⟩ | ⟨o, ho, heq⟩
      · rw [← heq]; exact PD.dl_val o
      · rw [← heq]
        simp only [candZ, Sum.elim_inr]
        have hev : evZ T.val (Pi.single o 1) = valO T.val o := by
          unfold evZ
          rw [Finset.sum_eq_single o]
          · simp
          · intro o' _ hne; simp [Pi.single_apply, hne]
          · simp
        rw [hev]
        rcases Finset.mem_insert.mp ho with rfl | ho'
        · simp only [valO, Option.elim_none, abs_one]; nlinarith
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho'
          obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
          simp only [valO, Option.elim_some]
          have hle := PD.hBs_le_Ai0 s hs1 (by have := H.hi0; omega)
          have hpos : 0 < T.val (T.B s) := by
            have hA := T.A_pos s hs1 (by have := H.hi0r; omega)
            have hBL := T.hBL s hs1 (by have := H.hi0r; omega)
            have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ T.L s := one_le_pow₀ (by norm_num)
            nlinarith
          rw [abs_of_pos hpos]; nlinarith
  have hb2_sub_b3 : b2 ⊆ b3 := hb23
  have hb1_sub_b3 : b1 ⊆ b3 := hb12.trans hb23
  have hb0_sub_b3 : b0 ⊆ b3 := hb01.trans hb1_sub_b3
  -- 关键整数展开：若 toQ w ∈ span b2 且 |w| ≤ 4 Rc，则 det * evZ w = ∑_{b1} N_k * evZ(col k) + ∑_{b2 \ b1} N_k * evZ(col k)
  have hev_expand : ∀ w : ZV T.σ, toQ w ∈ Submodule.span ℚ (candQ '' b2) →
      MZ.det * evZ T.val w =
        ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1), Matrix.cramer MZ w k * evZ T.val (candZ (col k)) +
        ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b2 ∧ col k ∉ b1),
          Matrix.cramer MZ w k * evZ T.val (candZ (col k)) := by
    intro w hw
    have hN0 : ∀ k, col k ∉ b2 → Matrix.cramer MZ w k = 0 := by
      intro k hk
      have hc := hrep b2 hb2_sub_b3 (toQ w) hw k hk
      have hce := hcramer_eq w k
      rw [hc, mul_zero] at hce
      exact_mod_cast hce
    have hmul : MZ.det • w = ∑ k, Matrix.cramer MZ w k • candZ (col k) := by
      have hNZ := Matrix.mulVec_cramer MZ w
      funext r
      have hr := congrFun hNZ r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, MZ, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hr ⊢
      rw [← hr]; apply Finset.sum_congr rfl; intro k _; ring
    have hev : MZ.det * evZ T.val w = ∑ k, Matrix.cramer MZ w k * evZ T.val (candZ (col k)) := by
      have h1 := congrArg (evZ T.val) hmul
      rw [evZ_smul] at h1
      rw [h1]
      have hsum_ev : ∀ (s : Finset (Option T.σ)) (f : Option T.σ → ZV T.σ),
          evZ T.val (∑ k ∈ s, f k) = ∑ k ∈ s, evZ T.val (f k) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [evZ]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evZ_add, ih]
      rw [hsum_ev]
      apply Finset.sum_congr rfl; intro k _; rw [evZ_smul]
    rw [hev]
    have hsub : ∑ k, Matrix.cramer MZ w k * evZ T.val (candZ (col k)) =
        ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b2),
          Matrix.cramer MZ w k * evZ T.val (candZ (col k)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hN0 k hk, zero_mul]
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun k => col k ∈ b2))
      (fun k => col k ∈ b1)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hb12 h, h⟩⟩
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- 小部分的上界：|∑_{b1} N_k * evZ(col k)| < R6 * A_{i0}
  have hV_part_lt : ∀ w : ZV T.σ, (∀ o, |w o| ≤ 4 * (PD.Rc : ℤ)) →
      |∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1), Matrix.cramer MZ w k * evZ T.val (candZ (col k))| <
        (PD.R6 : ℤ) * T.val (T.A i0) := by
    intro w hw
    have hAi0 := PD.hAi0_pos
    have hle : |∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1),
          Matrix.cramer MZ w k * evZ T.val (candZ (col k))| ≤
        (Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc * ((PD.R2 : ℤ) * T.val (T.A i0)) := by
      calc |∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1),
              Matrix.cramer MZ w k * evZ T.val (candZ (col k))|
          ≤ ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1),
              |Matrix.cramer MZ w k * evZ T.val (candZ (col k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.filter (fun k => col k ∈ b1),
              hiDetBound T PD.Rr PD.Rc * ((PD.R2 : ℤ) * T.val (T.A i0)) := by
            apply Finset.sum_le_sum; intro k hk
            have hk1 := (Finset.mem_filter.mp hk).2
            rw [abs_mul]
            exact mul_le_mul (hcramer_bd w hw k) (hb1_ev k hk1) (abs_nonneg _) (by linarith [one_le_hiDetBound PD])
        _ = ((Finset.univ.filter (fun k => col k ∈ b1)).card : ℤ) *
              (hiDetBound T PD.Rr PD.Rc * ((PD.R2 : ℤ) * T.val (T.A i0))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Option T.σ) : ℤ) *
              (hiDetBound T PD.Rr PD.Rc * ((PD.R2 : ℤ) * T.val (T.A i0))) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_univ)
            · have hH1 := one_le_hiDetBound PD
              have hR2Z : (1 : ℤ) ≤ PD.R2 := by exact_mod_cast PD.hR2_pos
              exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        _ = _ := by ring
    have hHiR6 := PD.hHi_R6
    have h1 : (Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc * (PD.R2 : ℤ) < (PD.R6 : ℤ) := by
      have hH1 := one_le_hiDetBound PD
      have hR2Z : (1 : ℤ) ≤ PD.R2 := by exact_mod_cast PD.hR2_pos
      nlinarith
    have h2 : (Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc * ((PD.R2 : ℤ) * T.val (T.A i0)) <
        (PD.R6 : ℤ) * T.val (T.A i0) := by nlinarith
    linarith
  -- 高端列都来自 HiOpts
  have hb2_hi : ∀ k, col k ∈ b2 ∧ col k ∉ b1 → ∃ j ∈ Icc i0 T.r, col k = Sum.inr (some (T.B j)) := by
    intro k ⟨hk2, hk1⟩
    rcases hb2t hk2 with h | h
    · exact absurd h hk1
    · obtain ⟨o, ho, heq⟩ := h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
      exact ⟨j, hj, heq.symm⟩
  -- 关键引理：对于由系数 ≤ hiDetBound 的整数线性组合 ∑_{j ∈ [i0, r]} a_j B_j + rem（|rem| < R6 * A_{i0}），
  -- 若某个 a_j ≠ 0 且 j_max 为最大者，则 |∑_{j < j_max} a_j B_j + rem| < B_{j_max} / 2（精确写成 2 * |...| < B_{j_max}）
  have htail_lt : ∀ (a : ℕ → ℤ) (rem : ℤ) (j_max : ℕ),
      i0 ≤ j_max → j_max ≤ T.r →
      (∀ j ∈ Ico i0 j_max, |a j| ≤ hiDetBound T PD.Rr PD.Rc) →
      |rem| < (PD.R6 : ℤ) * T.val (T.A i0) →
      2 * |∑ j ∈ Ico i0 j_max, a j * T.val (T.B j) + rem| < T.val (T.B j_max) := by
    intro a rem j_max hj0 hjr ha hrem
    have hsum_le : |∑ j ∈ Ico i0 j_max, a j * T.val (T.B j)| ≤
        ((Ico i0 j_max).card : ℤ) * hiDetBound T PD.Rr PD.Rc *
          (if i0 < j_max then T.val (T.B (j_max - 1)) else 0) := by
      split_ifs with hlt
      · calc |∑ j ∈ Ico i0 j_max, a j * T.val (T.B j)|
            ≤ ∑ j ∈ Ico i0 j_max, |a j * T.val (T.B j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Ico i0 j_max, hiDetBound T PD.Rr PD.Rc * T.val (T.B (j_max - 1)) := by
              apply Finset.sum_le_sum; intro j hj
              obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
              rw [abs_mul, abs_of_pos (B_pos_high PD hj1 (by omega))]
              exact mul_le_mul (ha j hj) (B_mono_high PD hj1 (by omega) (by omega))
                (B_pos_high PD hj1 (by omega)).le (by linarith [one_le_hiDetBound PD])
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      · have hem : Ico i0 j_max = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hem]
    have hcard_le : ((Ico i0 j_max).card : ℤ) ≤ (Fintype.card (Option T.σ) : ℤ) := by
      have hinj : (Ico i0 j_max).card ≤ Fintype.card (Option T.σ) := by
        calc (Ico i0 j_max).card
            = ((Ico i0 j_max).image (fun j => some (T.B j))).card := by
              symm; apply Finset.card_image_of_injOn
              intro x hx y hy he
              have hx' := Finset.mem_Ico.mp (Finset.mem_coe.mp hx)
              have hy' := Finset.mem_Ico.mp (Finset.mem_coe.mp hy)
              exact H.hBinj x y (by have := H.hi0; omega) (by omega) (by have := H.hi0; omega) (by omega)
                (Option.some_injective _ he)
          _ ≤ Fintype.card (Option T.σ) := Finset.card_le_univ _
      exact_mod_cast hinj
    have hHiG := PD.hHi_G
    have hH1 := one_le_hiDetBound PD
    have hR6Z : (1 : ℤ) ≤ (PD.R6 : ℤ) := by exact_mod_cast PD.hR6_pos
    have hAi0 := PD.hAi0_pos
    have hBi0_le : T.val (T.B i0) ≤ T.val (T.B j_max) := B_mono_high PD le_rfl hj0 hjr
    have hrem2 : 2 * |rem| < (2 : ℤ) * (PD.R6 : ℤ) * T.val (T.A i0) := by linarith
    have hrem_part : 2 * (PD.R6 : ℤ) * T.val (T.A i0) * 2 ≤ T.val (T.B j_max) := by
      have h1 : 4 * (PD.R6 : ℤ) < (2 : ℤ) ^ PD.Gstar := by
        have hd0 : (0 : ℤ) ≤ Fintype.card (Option T.σ) := Int.natCast_nonneg _
        have h1a : (1 : ℤ) ≤ ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T PD.Rr PD.Rc := by nlinarith
        nlinarith
      have h2 := PD.hBi0_ge
      nlinarith
    rcases eq_or_lt_of_le hj0 with rfl | hlt
    · have hem : Ico i0 i0 = ∅ := Finset.Ico_self i0
      rw [hem, Finset.sum_empty, zero_add]
      have hRA0 : (0 : ℤ) ≤ (PD.R6 : ℤ) * T.val (T.A i0) := by nlinarith
      linarith
    · rw [if_pos hlt] at hsum_le
      have hstep := PD.hB_step (j_max - 1) (by omega) (by omega)
      rw [show j_max - 1 + 1 = j_max by omega] at hstep
      have hBp := B_pos_high PD (j := j_max - 1) (by omega) (by omega)
      have hsum2 : 2 * ((Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc) *
          T.val (T.B (j_max - 1)) * 2 ≤ T.val (T.B j_max) := by
        have h1 : 4 * (Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc < (2 : ℤ) ^ PD.Gstar := by
          have hd0 : (0 : ℤ) ≤ Fintype.card (Option T.σ) := Int.natCast_nonneg _
          have hHR : (1 : ℤ) ≤ hiDetBound T PD.Rr PD.Rc + (PD.R6 : ℤ) := by linarith
          have hA : 4 * (Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc ≤
              4 * ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T PD.Rr PD.Rc := by nlinarith
          have hA0 : 0 ≤ 4 * ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T PD.Rr PD.Rc := by nlinarith
          have hB := le_mul_of_one_le_right hA0 hHR
          linarith
        nlinarith
      have hcard_mul : |∑ j ∈ Ico i0 j_max, a j * T.val (T.B j)| ≤
          (Fintype.card (Option T.σ) : ℤ) * hiDetBound T PD.Rr PD.Rc * T.val (T.B (j_max - 1)) := by
        have hnn : 0 ≤ hiDetBound T PD.Rr PD.Rc * T.val (T.B (j_max - 1)) := by nlinarith
        nlinarith
      have htri := abs_add_le (∑ j ∈ Ico i0 j_max, a j * T.val (T.B j)) rem
      linarith
  -- 步骤 A：证明所有高端 B_j（i0 ≤ j ≤ r）都进了 b2！
  have hall_hi : ∀ j, i0 ≤ j → j ≤ T.r → (Sum.inr (some (T.B j)) : ι) ∈ b2 := by
    intro j0 hj0 hjr
    by_contra hnot
    have hmem_span : toQ (T.e (T.B j0)) ∈ Submodule.span ℚ (candQ '' b2) := by
      have hm : candQ (Sum.inr (some (T.B j0))) ∈ candQ '' (b1 ∪ S2) :=
        ⟨Sum.inr (some (T.B j0)), Or.inr ⟨some (T.B j0), Finset.mem_image.mpr ⟨j0, Finset.mem_Icc.mpr ⟨hj0, hjr⟩, rfl⟩, rfl⟩, rfl⟩
      have hsp := hb2span hm
      have heq : candQ (Sum.inr (some (T.B j0))) = toQ (T.e (T.B j0)) := by
        rw [hcand_unit]; funext r; simp [TruncData.e, toQ, Pi.single_apply]
      rwa [heq] at hsp
    have hw_bd : ∀ o, |(T.e (T.B j0)) o| ≤ 4 * (PD.Rc : ℤ) := by
      intro o; simp only [TruncData.e, Pi.single_apply]
      have := PD.hRc_pos; split_ifs <;> simp <;> omega
    have hexp := hev_expand (T.e (T.B j0)) hmem_span
    rw [T.evZ_e] at hexp
    -- 整理成 ∑_{j ∈ [i0, r]} a_j B_j + rem = 0，其中 a_{j0} = -MZ.det ≠ 0
    let a : ℕ → ℤ := fun j =>
      if j = j0 then -MZ.det
      else if h : ∃ k, col k = Sum.inr (some (T.B j)) ∧ col k ∈ b2 ∧ col k ∉ b1 then
        Matrix.cramer MZ (T.e (T.B j0)) h.choose
      else 0
    have hsum_hi : ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b2 ∧ col k ∉ b1),
        Matrix.cramer MZ (T.e (T.B j0)) k * evZ T.val (candZ (col k)) - MZ.det * T.val (T.B j0) =
        ∑ j ∈ Icc i0 T.r, a j * T.val (T.B j) := by
      -- 用 sum_nbij' 或把每个 k 映到对应的 j
      have h1 : ∑ j ∈ Icc i0 T.r, a j * T.val (T.B j) =
          a j0 * T.val (T.B j0) + ∑ j ∈ (Icc i0 T.r).erase j0, a j * T.val (T.B j) :=
        (Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hj0, hjr⟩)).symm
      rw [h1]
      have haj0 : a j0 = -MZ.det := by simp [a]
      rw [haj0]
      have h2 : ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b2 ∧ col k ∉ b1),
          Matrix.cramer MZ (T.e (T.B j0)) k * evZ T.val (candZ (col k)) =
          ∑ j ∈ (Icc i0 T.r).erase j0, a j * T.val (T.B j) := by
        let f : Option T.σ → ℕ := fun k =>
          if h : col k ∈ b2 ∧ col k ∉ b1 then (hb2_hi k h).choose else 0
        have hf_spec : ∀ k, ∀ h : col k ∈ b2 ∧ col k ∉ b1,
            f k ∈ Icc i0 T.r ∧ col k = Sum.inr (some (T.B (f k))) := by
          intro k h; simp only [f, dif_pos h]; exact (hb2_hi k h).choose_spec
        have hmaps : ∀ k ∈ Finset.univ.filter (fun k => col k ∈ b2 ∧ col k ∉ b1),
            f k ∈ (Icc i0 T.r).erase j0 := by
          intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          obtain ⟨hmem, hcol⟩ := hf_spec k hk'
          refine Finset.mem_erase.mpr ⟨?_, hmem⟩
          intro heq; rw [heq] at hcol; exact hnot (hcol ▸ hk'.1)
        have hinj : Set.InjOn f (Finset.univ.filter (fun k => col k ∈ b2 ∧ col k ∉ b1) : Set (Option T.σ)) := by
          intro k1 hk1 k2 hk2 heq
          have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hk1)).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hk2)).2
          have hc1 := (hf_spec k1 h1').2
          have hc2 := (hf_spec k2 h2').2
          rw [heq] at hc1
          exact e.injective (Subtype.ext (hc1.trans hc2.symm))
        rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hmaps)]
        · rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl; intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          obtain ⟨hmem, hcol⟩ := hf_spec k hk'
          have hne : f k ≠ j0 := (Finset.mem_erase.mp (hmaps k hk)).1
          have hex : ∃ k', col k' = Sum.inr (some (T.B (f k))) ∧ col k' ∈ b2 ∧ col k' ∉ b1 :=
            ⟨k, hcol, hk'.1, hk'.2⟩
          have hch : hex.choose = k := e.injective (Subtype.ext (hex.choose_spec.1.trans hcol.symm))
          have ha_eq : a (f k) = Matrix.cramer MZ (T.e (T.B j0)) k := by
            simp only [a, if_neg hne, dif_pos hex, hch]
          rw [ha_eq, hcol]
          congr 1
          simp only [candZ, Sum.elim_inr]
          exact T.evZ_e (T.B (f k))
        · intro j hj hj_nimg
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hnex : ¬ ∃ k', col k' = Sum.inr (some (T.B j)) ∧ col k' ∈ b2 ∧ col k' ∉ b1 := by
            rintro ⟨k', hck, hk2, hk1⟩
            apply hj_nimg
            rw [Finset.mem_image]
            refine ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2, hk1⟩, ?_⟩
            obtain ⟨hmem', hcol'⟩ := hf_spec k' ⟨hk2, hk1⟩
            have hBeq : T.B (f k') = T.B j := Option.some_injective _ (Sum.inr_injective (hcol'.symm.trans hck))
            have hjI := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
            have hfI := Finset.mem_Icc.mp hmem'
            exact H.hBinj (f k') j (by have := H.hi0; omega) hfI.2 (by have := H.hi0; omega) hjI.2 hBeq
          simp [a, hne, hnex]
      rw [h2]; ring
    let rem := ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1),
      Matrix.cramer MZ (T.e (T.B j0)) k * evZ T.val (candZ (col k))
    have hzero : ∑ j ∈ Icc i0 T.r, a j * T.val (T.B j) + rem = 0 := by linarith
    let S_nz := (Icc i0 T.r).filter (fun j => a j ≠ 0)
    have hSne : S_nz.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0, hjr⟩, by
      simp [a, hdetZ_ne]⟩⟩
    let j_max := S_nz.max' hSne
    have hj_mem := Finset.mem_filter.mp (S_nz.max'_mem hSne)
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_mem.1
    have ha_nz : a j_max ≠ 0 := hj_mem.2
    have habove : ∀ j ∈ Icc i0 T.r, j_max < j → a j = 0 := by
      intro j hj hgt; by_contra hne
      have := S_nz.le_max' j (Finset.mem_filter.mpr ⟨hj, hne⟩); omega
    have hsplit : ∑ j ∈ Icc i0 T.r, a j * T.val (T.B j) =
        ∑ j ∈ Ico i0 j_max, a j * T.val (T.B j) + a j_max * T.val (T.B j_max) := by
      have hsub : ∑ j ∈ Icc i0 T.r, a j * T.val (T.B j) =
          ∑ j ∈ Icc i0 j_max, a j * T.val (T.B j) := by
        symm; apply Finset.sum_subset (Finset.Icc_subset_Icc_right hj_hi)
        intro j hj hj'; simp only [Finset.mem_Icc] at hj hj'
        rw [habove j (Finset.mem_Icc.mpr hj) (by omega), zero_mul]
      rw [hsub]
      have hIcc : Icc i0 j_max = insert j_max (Ico i0 j_max) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    have ha_bd : ∀ j ∈ Ico i0 j_max, |a j| ≤ hiDetBound T PD.Rr PD.Rc := by
      intro j _
      simp only [a]
      split_ifs with h1 h2
      · rw [abs_neg]; exact hdet_bd
      · exact hcramer_bd (T.e (T.B j0)) hw_bd _
      · rw [abs_zero]; linarith [one_le_hiDetBound PD]
    have htl := htail_lt a rem j_max hj_lo hj_hi ha_bd (hV_part_lt _ hw_bd)
    have hbig : T.val (T.B j_max) ≤ |a j_max * T.val (T.B j_max)| := by
      rw [abs_mul, abs_of_pos (B_pos_high PD hj_lo hj_hi)]
      have h1 : (1 : ℤ) ≤ |a j_max| := Int.one_le_abs ha_nz
      exact le_mul_of_one_le_left (B_pos_high PD hj_lo hj_hi).le h1
    have heq : a j_max * T.val (T.B j_max) = -(∑ j ∈ Ico i0 j_max, a j * T.val (T.B j) + rem) := by
      linarith
    rw [heq, abs_neg] at hbig
    have hBpos := B_pos_high PD hj_lo hj_hi
    linarith
  -- 高端列索引 kHi j（i0 ≤ j ≤ r）
  let kHi : ℕ → Option T.σ := fun j =>
    if h : i0 ≤ j ∧ j ≤ T.r then e.symm ⟨Sum.inr (some (T.B j)), hb23 (hall_hi j h.1 h.2)⟩ else none
  have hcol_kHi : ∀ j, i0 ≤ j → j ≤ T.r → col (kHi j) = Sum.inr (some (T.B j)) := by
    intro j hj0 hjr
    have hj : i0 ≤ j ∧ j ≤ T.r := ⟨hj0, hjr⟩
    simp only [kHi, dif_pos hj, col, Equiv.apply_symm_apply]
  have hkHi_not_b1 : ∀ j, i0 ≤ j → j ≤ T.r → col (kHi j) ∉ b1 := by
    intro j hj0 hjr hk1
    rw [hcol_kHi j hj0 hjr] at hk1
    -- 若 Sum.inr (some (T.B j)) ∈ b1，则来自 b0 ∪ S1；但 b0 只有 inl (inl _)，S1 的 inr 只有 LowOpts
    rcases hb1t hk1 with h0 | h1
    · obtain ⟨x, -, hx⟩ := hb0t h0; cases hx
    · rcases h1 with ⟨o, -, ho⟩ | ⟨o, ho, heq⟩
      · cases ho
      · have hB : o = some (T.B j) := Sum.inr_injective heq
        subst hB
        rcases Finset.mem_insert.mp ho with hnone | ho'
        · cases hnone
        · obtain ⟨s, hs, hBs⟩ := Finset.mem_image.mp ho'
          obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
          have := H.hBinj s j hs1 (by have := H.hi0r; omega) (by have := H.hi0; omega) hjr
            (Option.some_injective _ hBs)
          omega
  -- 定义线性映射 pr、子空间 Vsub 与 Vhi
  let pr : QV T.σ →ₗ[ℚ] (ℕ → ℚ) :=
    { toFun := fun w j => if i0 ≤ j ∧ j ≤ T.r then coordH w (kHi j) else 0
      map_add' := fun x y => by
        funext j; simp only [Pi.add_apply]
        split_ifs
        · exact congrFun (map_add coordH x y) (kHi j)
        · simp
      map_smul' := fun c x => by
        funext j; simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs
        · exact congrFun (map_smul coordH c x) (kHi j)
        · simp }
  let Vsub : Submodule ℚ (QV T.σ) := Submodule.span ℚ (candQ '' b1)
  let Vhi : Submodule ℚ (QV T.σ) := Submodule.span ℚ (candQ '' b2)
  have hpr_zero_Vsub : ∀ w ∈ Vsub, pr w = 0 := by
    intro w hw; funext j; simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h
    · exact hrep b1 hb1_sub_b3 w hw (kHi j) (hkHi_not_b1 j h.1 h.2)
    · rfl
  have hpr_hiB : ∀ j, i0 ≤ j → j ≤ T.r → pr (toQ (T.e (T.B j))) = Pi.single j 1 := by
    intro j hj0 hjr
    have heq : toQ (T.e (T.B j)) = candQ (col (kHi j)) := by
      rw [hcol_kHi j hj0 hjr, hcand_unit]; funext r; simp [TruncData.e, toQ, Pi.single_apply]
    funext j'
    simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, heq, hcoord_col, Pi.single_apply]
    by_cases h1 : i0 ≤ j' ∧ j' ≤ T.r
    · rw [if_pos h1]
      by_cases h2 : j' = j
      · subst h2; simp
      · rw [if_neg h2, if_neg]
        intro hk
        apply h2
        have hcol := congrArg col hk
        rw [hcol_kHi j' h1.1 h1.2, hcol_kHi j hj0 hjr] at hcol
        exact H.hBinj j' j (by have := H.hi0; omega) h1.2 (by have := H.hi0; omega) hjr
          (Option.some_injective _ (Sum.inr_injective hcol))
    · rw [if_neg h1, if_neg]
      intro h2; subst h2; exact h1 ⟨hj0, hjr⟩
  -- 把 hev_expand 的第二项改写成对 j ∈ [i0, r] 的和
  have hev_expand_j : ∀ w : ZV T.σ, toQ w ∈ Vhi →
      MZ.det * evZ T.val w =
        ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1), Matrix.cramer MZ w k * evZ T.val (candZ (col k)) +
        ∑ j ∈ Icc i0 T.r, Matrix.cramer MZ w (kHi j) * T.val (T.B j) := by
    intro w hw
    rw [hev_expand w hw]
    congr 1
    symm
    apply Finset.sum_nbij' kHi (fun k => if h : col k ∈ b2 ∧ col k ∉ b1 then (hb2_hi k h).choose else 0)
    · intro j hj
      obtain ⟨hj0, hjr⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcol_kHi j hj0 hjr).symm ▸ hall_hi j hj0 hjr, hkHi_not_b1 j hj0 hjr⟩
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      rw [dif_pos hk']
      exact (hb2_hi k hk').choose_spec.1
    · intro j hj
      obtain ⟨hj0, hjr⟩ := Finset.mem_Icc.mp hj
      have hcond : col (kHi j) ∈ b2 ∧ col (kHi j) ∉ b1 :=
        ⟨(hcol_kHi j hj0 hjr).symm ▸ hall_hi j hj0 hjr, hkHi_not_b1 j hj0 hjr⟩
      rw [dif_pos hcond]
      obtain ⟨hmem, hcol⟩ := (hb2_hi (kHi j) hcond).choose_spec
      have hcol' : Sum.inr (some (T.B j)) = Sum.inr (some (T.B (hb2_hi (kHi j) hcond).choose)) :=
        (hcol_kHi j hj0 hjr).symm.trans hcol
      have hBeq := Option.some_injective _ (Sum.inr_injective hcol')
      have hmI := Finset.mem_Icc.mp hmem
      exact (H.hBinj j _ (by have := H.hi0; omega) hjr (by have := H.hi0; omega) hmI.2 hBeq).symm
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      rw [dif_pos hk']
      obtain ⟨hmem, hcol⟩ := (hb2_hi k hk').choose_spec
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
      apply e.injective; apply Subtype.ext
      exact (hcol_kHi _ h1 h2).trans hcol.symm
    · intro j hj
      obtain ⟨hj0, hjr⟩ := Finset.mem_Icc.mp hj
      rw [hcol_kHi j hj0 hjr]; congr 1
      simp only [candZ, Sum.elim_inr]; exact (T.evZ_e (T.B j)).symm
  -- 组装 HiCore
  refine ⟨⟨pr, Vsub, Vhi, Submodule.span_mono (Set.image_mono hb12), ?_, ?_, ?_, ?_, ?_,
    hpr_zero_Vsub, hpr_hiB, ?_, MZ.det, hdetZ_ne, hdet_bd, hdet_ge1,
    fun w j => Matrix.cramer MZ w (kHi j),
    fun w => ∑ k ∈ Finset.univ.filter (fun k => col k ∈ b1),
      Matrix.cramer MZ w k * evZ T.val (candZ (col k)),
    ?_, fun w hw j _ _ => hcramer_bd w hw (kHi j), hV_part_lt, hev_expand_j, htail_lt⟩⟩
  · -- rel_le_Vsub
    have h1 : relSpace T.val PD.Rr ≤ Submodule.span ℚ (candQ '' b0) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact hb0span ⟨Sum.inl (Sum.inl x), ⟨x, hx, rfl⟩, rfl⟩
    exact h1.trans (Submodule.span_mono (Set.image_mono hb01))
  · -- oneZ_mem_Vsub
    have hm : candQ (Sum.inr none) ∈ candQ '' (b0 ∪ S1) :=
      ⟨Sum.inr none, Or.inr (Or.inr ⟨none, Finset.mem_insert_self _ _, rfl⟩), rfl⟩
    have hsp := hb1span hm
    have heq : candQ (Sum.inr none) = toQ (oneZ (σ := T.σ)) := by
      rw [hcand_unit]; funext r; simp [oneZ, toQ, Pi.single_apply]
    rwa [heq] at hsp
  · -- lowB_mem_Vsub
    intro s hs1 hsi0
    have hm : candQ (Sum.inr (some (T.B s))) ∈ candQ '' (b0 ∪ S1) :=
      ⟨Sum.inr (some (T.B s)), Or.inr (Or.inr ⟨some (T.B s),
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, rfl⟩), rfl⟩), rfl⟩
    have hsp := hb1span hm
    have heq : candQ (Sum.inr (some (T.B s))) = toQ (T.e (T.B s)) := by
      rw [hcand_unit]; funext r; simp [TruncData.e, toQ, Pi.single_apply]
    rwa [heq] at hsp
  · -- dl_mem_Vsub
    intro o
    exact hb1span ⟨Sum.inl (Sum.inr o), Or.inr (Or.inl ⟨o, trivial, rfl⟩), rfl⟩
  · -- hiB_mem_Vhi
    intro j hj0 hjr
    have heq : toQ (T.e (T.B j)) = candQ (Sum.inr (some (T.B j))) := by
      rw [hcand_unit]; funext r; simp [TruncData.e, toQ, Pi.single_apply]
    rw [heq]
    exact Submodule.subset_span ⟨Sum.inr (some (T.B j)), hall_hi j hj0 hjr, rfl⟩
  · -- pr_supp
    intro w j hj
    simp only [pr, LinearMap.coe_mk, AddHom.coe_mk]
    rw [if_neg (by omega)]
  · -- hcram_eq
    intro w j hj0 hjr
    have hjcond : i0 ≤ j ∧ j ≤ T.r := ⟨hj0, hjr⟩
    simp only [pr, LinearMap.coe_mk, AddHom.coe_mk, if_pos hjcond]
    exact hcramer_eq w (kHi j)

/-- 用四步基扩充构造高投影 `HiProj`。 -/
theorem exists_HiProj (H : Low T C i0) : Nonempty (HiProj PD C) := by
  classical
  obtain ⟨HC⟩ := exists_HiCore PD H
  refine ⟨⟨HC.pr, HC.Vsub, HC.Vhi, HC.Vsub_le_Vhi, HC.rel_le_Vsub, HC.oneZ_mem_Vsub,
    HC.lowB_mem_Vsub, HC.dl_mem_Vsub, HC.hiB_mem_Vhi, HC.pr_zero_of_Vsub, HC.pr_hiB,
    HC.pr_supp, ?_, ?_, ?_, ?_⟩⟩
  · -- pr_eq_cz_of_supp
    intro x hx j hj0 hjr
    have hrel_V : toQ x - ∑ o ∈ C.Bs, C.cz x o • (Pi.single o 1 : QV T.σ) ∈ HC.Vsub :=
      HC.rel_le_Vsub (C.sub_coord_mem (toQ x))
    have hpr_sub := congrFun (HC.pr_zero_of_Vsub _ hrel_V) j
    rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, sub_eq_zero] at hpr_sub
    rw [hpr_sub]
    have hBj_mem : some (T.B j) ∈ C.Bs := H.hB j (by have := H.hi0; omega) hjr
    rw [Finset.sum_eq_single (some (T.B j))]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul]
      have heq : (Pi.single (some (T.B j)) 1 : QV T.σ) = toQ (T.e (T.B j)) := by
        funext r; simp [TruncData.e, toQ, Pi.single_apply]
      rw [heq, HC.pr_hiB j hj0 hjr, Pi.single_eq_same, mul_one]
    · intro o ho hne
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hon : o = none
      · subst hon
        have heq : (Pi.single none 1 : QV T.σ) = toQ (oneZ (σ := T.σ)) := by
          funext r; simp [oneZ, toQ, Pi.single_apply]
        rw [heq, HC.pr_zero_of_Vsub _ HC.oneZ_mem_Vsub, Pi.zero_apply, mul_zero]
      · by_cases hex : ∃ j', 1 ≤ j' ∧ j' ≤ T.r ∧ o = some (T.B j')
        · obtain ⟨j', hj1', hjr', rfl⟩ := hex
          have hjj : j' ≠ j := fun h => hne (by rw [h])
          have heq : (Pi.single (some (T.B j')) 1 : QV T.σ) = toQ (T.e (T.B j')) := by
            funext r; simp [TruncData.e, toQ, Pi.single_apply]
          by_cases hlt : j' < i0
          · rw [heq, HC.pr_zero_of_Vsub _ (HC.lowB_mem_Vsub j' hj1' hlt), Pi.zero_apply, mul_zero]
          · rw [heq, HC.pr_hiB j' (by omega) hjr', Pi.single_eq_of_ne (Ne.symm hjj), mul_zero]
        · push Not at hex
          rw [hx o ho hon hex, zero_mul]
    · intro h; exact absurd hBj_mem h
  · -- eq28
    intro w hw hbd hzero
    have hexp := HC.hexpand w hw
    have hhi0 : ∑ j ∈ Icc i0 T.r, HC.cram w j * T.val (T.B j) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      obtain ⟨hj0, hjr⟩ := Finset.mem_Icc.mp hj
      have hce := HC.hcram_eq w j hj0 hjr
      rw [hzero j hj0 hjr, mul_zero] at hce
      have hN0 : HC.cram w j = 0 := by exact_mod_cast hce
      rw [hN0, zero_mul]
    rw [hhi0, add_zero] at hexp
    have hVlt := HC.hrem_lt w hbd
    have h1 : |evZ T.val w| ≤ |HC.detZ * evZ T.val w| := by
      rw [abs_mul]; nlinarith [HC.hdet_ge1, abs_nonneg (evZ T.val w)]
    have h2 : |evZ T.val w| < (PD.R6 : ℤ) * T.val (T.A i0) := by linarith [hexp ▸ h1]
    exact_mod_cast h2
  · -- scale_nonzero
    intro w hw hbd j_max hj0 hjr hnz habove
    have hexp := HC.hexpand w hw
    have hN_above : ∀ j ∈ Icc i0 T.r, j_max < j → HC.cram w j = 0 := by
      intro j hj hgt
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hce := HC.hcram_eq w j h1 h2
      rw [habove j hgt h2, mul_zero] at hce
      exact_mod_cast hce
    have hsplit : ∑ j ∈ Icc i0 T.r, HC.cram w j * T.val (T.B j) =
        ∑ j ∈ Ico i0 j_max, HC.cram w j * T.val (T.B j) +
          HC.cram w j_max * T.val (T.B j_max) := by
      have hsub : ∑ j ∈ Icc i0 T.r, HC.cram w j * T.val (T.B j) =
          ∑ j ∈ Icc i0 j_max, HC.cram w j * T.val (T.B j) := by
        symm; apply Finset.sum_subset (Finset.Icc_subset_Icc_right hjr)
        intro j hj hj'; simp only [Finset.mem_Icc] at hj hj'
        rw [hN_above j (Finset.mem_Icc.mpr hj) (by omega), zero_mul]
      rw [hsub]
      have hIcc : Icc i0 j_max = insert j_max (Ico i0 j_max) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    let err := ∑ j ∈ Ico i0 j_max, HC.cram w j * T.val (T.B j) + HC.remZ w
    have herr_lt : 2 * |err| < T.val (T.B j_max) :=
      HC.htail_lt (HC.cram w) (HC.remZ w) j_max hj0 hjr
        (fun j hj => HC.hcram_bd w hbd j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega))
        (HC.hrem_lt w hbd)
    have hmain_eq : HC.detZ * evZ T.val w = HC.cram w j_max * T.val (T.B j_max) + err := by
      simp only [err]; linarith
    have hN_eq := HC.hcram_eq w j_max hj0 hjr
    have hN_nz : HC.cram w j_max ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero] at hN_eq
      have : (HC.detZ : ℚ) ≠ 0 := by exact_mod_cast HC.hdetZ_ne
      exact hnz ((mul_eq_zero.mp hN_eq.symm).resolve_left this)
    have hN_ge1 : (1 : ℤ) ≤ |HC.cram w j_max| := Int.one_le_abs hN_nz
    have hN_le : |HC.cram w j_max| ≤ hiDetBound T PD.Rr PD.Rc := HC.hcram_bd w hbd j_max hj0 hjr
    have hBpos : (0 : ℝ) < (T.val (T.B j_max) : ℝ) := by exact_mod_cast B_pos_high PD hj0 hjr
    have hdet_ge1R : (1 : ℝ) ≤ |(HC.detZ : ℝ)| := by exact_mod_cast HC.hdet_ge1
    have hdet_leR : |(HC.detZ : ℝ)| ≤ (hiDetBound T PD.Rr PD.Rc : ℝ) := by exact_mod_cast HC.hdet_bd
    have hN_ge1R : (1 : ℝ) ≤ |(HC.cram w j_max : ℝ)| := by exact_mod_cast hN_ge1
    have hN_leR : |(HC.cram w j_max : ℝ)| ≤ (hiDetBound T PD.Rr PD.Rc : ℝ) := by exact_mod_cast hN_le
    have hHiR7 : 10 * (hiDetBound T PD.Rr PD.Rc : ℝ) < (PD.R7 : ℝ) := by exact_mod_cast PD.hHi_R7
    have hH1R : (1 : ℝ) ≤ (hiDetBound T PD.Rr PD.Rc : ℝ) := by exact_mod_cast one_le_hiDetBound PD
    have herrR : 2 * |(err : ℝ)| < (T.val (T.B j_max) : ℝ) := by exact_mod_cast herr_lt
    have hmainR : (HC.detZ : ℝ) * (evZ T.val w : ℝ) =
        (HC.cram w j_max : ℝ) * (T.val (T.B j_max) : ℝ) + (err : ℝ) := by exact_mod_cast hmain_eq
    have hsign_eq : (HC.cram w j_max : ℝ) / (HC.detZ : ℝ) = (HC.pr (toQ w) j_max : ℝ) := by
      have hq : (HC.cram w j_max : ℚ) / (HC.detZ : ℚ) = HC.pr (toQ w) j_max := by
        rw [hN_eq, mul_div_cancel_left₀ _ (by exact_mod_cast HC.hdetZ_ne)]
      exact_mod_cast hq
    exact ⟨fun hpos => scale_nonzero_pos_arith rfl rfl HC.hdetZ_ne hmainR
        (hsign_eq.symm ▸ (by exact_mod_cast hpos)) hBpos hH1R hdet_ge1R hdet_leR hN_ge1R hN_leR
        herrR hHiR7,
      fun hneg => scale_nonzero_neg_arith rfl rfl HC.hdetZ_ne hmainR
        (hsign_eq.symm ▸ (by exact_mod_cast hneg)) hBpos hH1R hdet_leR hN_ge1R herrR hHiR7⟩
  · -- evZ_ge_half_of_ge_one
    intro w hw hbd hnn j₀ hj0 hjr hge1
    have hexp := HC.hexpand w hw
    have hexpR : (evZ T.val w : ℝ) = (HC.remZ w : ℝ) / (HC.detZ : ℝ) +
        ∑ j ∈ Icc i0 T.r, (HC.pr (toQ w) j : ℝ) * (T.val (T.B j) : ℝ) := by
      have hd_ne : (HC.detZ : ℝ) ≠ 0 := by exact_mod_cast HC.hdetZ_ne
      have h1 : (HC.detZ : ℝ) * (evZ T.val w : ℝ) = (HC.remZ w : ℝ) +
          ∑ j ∈ Icc i0 T.r, (HC.cram w j : ℝ) * (T.val (T.B j) : ℝ) := by exact_mod_cast hexp
      have h2 : ∑ j ∈ Icc i0 T.r, (HC.cram w j : ℝ) * (T.val (T.B j) : ℝ) =
          (HC.detZ : ℝ) * ∑ j ∈ Icc i0 T.r, (HC.pr (toQ w) j : ℝ) * (T.val (T.B j) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hj
        have hceR : (HC.cram w j : ℝ) = (HC.detZ : ℝ) * (HC.pr (toQ w) j : ℝ) := by
          exact_mod_cast HC.hcram_eq w j h1' h2'
        rw [hceR]; ring
      rw [h2] at h1
      field_simp [hd_ne]
      linarith
    have hsum_ge : (T.val (T.B j₀) : ℝ) ≤ ∑ j ∈ Icc i0 T.r, (HC.pr (toQ w) j : ℝ) * (T.val (T.B j) : ℝ) := by
      have hsingle := Finset.single_le_sum (f := fun j => (HC.pr (toQ w) j : ℝ) * (T.val (T.B j) : ℝ))
        (fun j hj => mul_nonneg (by exact_mod_cast hnn j)
          (by exact_mod_cast (B_pos_high PD (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).le))
        (Finset.mem_Icc.mpr ⟨hj0, hjr⟩)
      have hp1 : (1 : ℝ) ≤ (HC.pr (toQ w) j₀ : ℝ) := by exact_mod_cast hge1
      have hBp : (0 : ℝ) < (T.val (T.B j₀) : ℝ) := by exact_mod_cast B_pos_high PD hj0 hjr
      nlinarith
    have hVlt : |(HC.remZ w : ℝ) / (HC.detZ : ℝ)| < (PD.R6 : ℝ) * (T.val (T.A i0) : ℝ) := by
      rw [abs_div]
      have h1 : |(HC.remZ w : ℝ)| < (PD.R6 : ℝ) * (T.val (T.A i0) : ℝ) := by exact_mod_cast HC.hrem_lt w hbd
      have hdet1 : (1 : ℝ) ≤ |(HC.detZ : ℝ)| := by exact_mod_cast HC.hdet_ge1
      calc |(HC.remZ w : ℝ)| / |(HC.detZ : ℝ)|
          ≤ |(HC.remZ w : ℝ)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hdet1
        _ < (PD.R6 : ℝ) * (T.val (T.A i0) : ℝ) := by rw [div_one]; exact h1
    have hR6_small : (PD.R6 : ℝ) * (T.val (T.A i0) : ℝ) < (T.val (T.B j₀) : ℝ) / 2 := by
      have h1 : (PD.R6 : ℝ) * (PD.R12 : ℝ) < (2 : ℝ) ^ PD.Gstar := by exact_mod_cast PD.hR6_G
      have h2 : (2 : ℝ) ^ PD.Gstar * (T.val (T.A i0) : ℝ) ≤ (T.val (T.B i0) : ℝ) := by exact_mod_cast PD.hBi0_ge
      have h3 : (T.val (T.B i0) : ℝ) ≤ (T.val (T.B j₀) : ℝ) := by exact_mod_cast B_mono_high PD le_rfl hj0 hjr
      have h12 : (16 : ℝ) ≤ (PD.R12 : ℝ) := by exact_mod_cast PD.hR12_pos
      have hA : (1 : ℝ) ≤ (T.val (T.A i0) : ℝ) := by exact_mod_cast PD.hAi0_pos
      have hR6_0 : (0 : ℝ) ≤ (PD.R6 : ℝ) := Nat.cast_nonneg _
      have hR6_16 : 16 * (PD.R6 : ℝ) < (2 : ℝ) ^ PD.Gstar := by nlinarith
      nlinarith
    have hneg_le := neg_abs_le ((HC.remZ w : ℝ) / (HC.detZ : ℝ))
    linarith

/-! ## 三、`HiProj` 在外出段、末槽与 `(25)` 项上的应用 -/

namespace HiProj

variable {PD : PathData T i0} {C : Coords T.val PD.Rr} (HP : HiProj PD C)

lemma pr_zero_of_rel {w : QV T.σ} (hw : w ∈ relSpace T.val PD.Rr) : HP.pr w = 0 :=
  HP.pr_zero_of_Vsub w (HP.rel_le_Vsub hw)

lemma eq28_B12 {w : ZV T.σ} (hw : toQ w ∈ HP.Vhi) (hbd : ∀ o, |w o| ≤ 4 * (PD.Rc : ℤ))
    (h0 : ∀ j, i0 ≤ j → j ≤ T.r → HP.pr (toQ w) j = 0) :
    (|evZ T.val w| : ℝ) < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) := by
  have h1 := HP.eq28 w hw hbd h0
  have h2 : (PD.R6 : ℝ) * (PD.R12 : ℝ) < (2 : ℝ) ^ PD.Gstar := by exact_mod_cast PD.hR6_G
  have h3 : (2 : ℝ) ^ PD.Gstar * (T.val (T.A i0) : ℝ) ≤ (T.val (T.B i0) : ℝ) := by
    exact_mod_cast PD.hBi0_ge
  have hA : (1 : ℝ) ≤ (T.val (T.A i0) : ℝ) := by exact_mod_cast PD.hAi0_pos
  have h12 : (0 : ℝ) < (PD.R12 : ℝ) := by exact_mod_cast (show 0 < PD.R12 by have := PD.hR12_pos; omega)
  rw [lt_div_iff₀ h12]
  nlinarith

/-- 若 `x` 仅支于 `𝟏, B_1..B_k`（`k ≤ r`），则 `toQ x ∈ Vhi`（若 `k < i0` 则 `∈ Vsub`）。 -/
lemma mem_Vhi_of_supp (H : Low T C i0) {x : ZV T.σ}
    (hx : ∀ o ∈ C.Bs, o ≠ none → (∀ j, 1 ≤ j → j ≤ T.r → o ≠ some (T.B j)) → C.cz x o = 0) :
    toQ x ∈ HP.Vhi := by
  have hrel := HP.Vsub_le_Vhi (HP.rel_le_Vsub (C.sub_coord_mem (toQ x)))
  have hsum : ∑ o ∈ C.Bs, C.cz x o • (Pi.single o 1 : QV T.σ) ∈ HP.Vhi := by
    apply Submodule.sum_mem
    intro o ho
    by_cases hon : o = none
    · subst hon
      have : (Pi.single none 1 : QV T.σ) = toQ oneZ := by funext r; simp [oneZ, toQ, Pi.single_apply]
      rw [this]; exact Submodule.smul_mem _ _ (HP.Vsub_le_Vhi HP.oneZ_mem_Vsub)
    · by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ T.r ∧ o = some (T.B j)
      · obtain ⟨j, hj1, hjr, rfl⟩ := hex
        have : (Pi.single (some (T.B j)) 1 : QV T.σ) = toQ (T.e (T.B j)) := by
          funext r; simp [TruncData.e, toQ, Pi.single_apply]
        rw [this]
        by_cases hlt : j < i0
        · exact Submodule.smul_mem _ _ (HP.Vsub_le_Vhi (HP.lowB_mem_Vsub j hj1 hlt))
        · exact Submodule.smul_mem _ _ (HP.hiB_mem_Vhi j (by omega) hjr)
      · push Not at hex
        rw [hx o ho hon hex, zero_smul]; exact Submodule.zero_mem _
  have hrel' : toQ x - ∑ o ∈ C.Bs, C.cz x o • (Pi.single o 1 : QV T.σ) ∈ HP.Vhi := hrel
  have := Submodule.add_mem HP.Vhi hrel' hsum
  simpa using this

lemma mem_Vsub_of_low_supp {x : ZV T.σ}
    (hx : ∀ o ∈ C.Bs, o ≠ none → (∀ s, 1 ≤ s → s < i0 → o ≠ some (T.B s)) → C.cz x o = 0) :
    toQ x ∈ HP.Vsub := by
  have hrel := HP.rel_le_Vsub (C.sub_coord_mem (toQ x))
  have hsum : ∑ o ∈ C.Bs, C.cz x o • (Pi.single o 1 : QV T.σ) ∈ HP.Vsub := by
    apply Submodule.sum_mem
    intro o ho
    by_cases hon : o = none
    · subst hon
      have : (Pi.single none 1 : QV T.σ) = toQ oneZ := by funext r; simp [oneZ, toQ, Pi.single_apply]
      rw [this]; exact Submodule.smul_mem _ _ HP.oneZ_mem_Vsub
    · by_cases hex : ∃ s, 1 ≤ s ∧ s < i0 ∧ o = some (T.B s)
      · obtain ⟨s, hs1, hsi0, rfl⟩ := hex
        have : (Pi.single (some (T.B s)) 1 : QV T.σ) = toQ (T.e (T.B s)) := by
          funext r; simp [TruncData.e, toQ, Pi.single_apply]
        rw [this]; exact Submodule.smul_mem _ _ (HP.lowB_mem_Vsub s hs1 hsi0)
      · push Not at hex
        rw [hx o ho hon hex, zero_smul]; exact Submodule.zero_mem _
  have hrel' : toQ x - ∑ o ∈ C.Bs, C.cz x o • (Pi.single o 1 : QV T.σ) ∈ HP.Vsub := hrel
  have := Submodule.add_mem HP.Vsub hrel' hsum
  simpa using this

/-- `dc ∈ Vsub`，故 `pr (toQ dc) = 0`。 -/
lemma dc_mem_Vsub (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) :
    toQ PD.dc ∈ HP.Vsub := by
  obtain ⟨o, hos, hot⟩ := PD.Lsrc PD.snk PD.Lconn_snk
  obtain ⟨π, hπ, hrel⟩ := PD.Lfull o hos hot
  have hbox := (box20 H Bd hA1R hA1).2
  have hπ0 : π ∈ T.pres (T.t0 i0) := hπ
  have hdV : toQ (T.d π) ∈ HP.Vsub :=
    HP.mem_Vsub_of_low_supp (fun o' ho' hon hlow => hbox o' ho' hon hlow π hπ0)
  have hrelV := HP.rel_le_Vsub hrel
  have hdlV := HP.dl_mem_Vsub o
  have hcomb : toQ (T.d π) - toQ (T.d π - (PD.dc + PD.dl o)) - toQ (PD.dl o) ∈ HP.Vsub :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hdV hrelV) hdlV
  have heq : toQ (T.d π) - toQ (T.d π - (PD.dc + PD.dl o)) - toQ (PD.dl o) = toQ PD.dc := by
    simp [toQ_sub, toQ_add]
  rwa [heq] at hcomb

/-- 任何 `π ∈ T.newTerms t`（`t` 在转移 `j ≥ i0`）的高投影性质。 -/
lemma newTerm_pr_props (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    {t : T.Tr} (hj0 : i0 ≤ T.col t) {π : T.Term} (hπ : π ∈ T.newTerms t) :
    toQ (T.d π) ∈ HP.Vhi ∧
    (∀ k, 0 ≤ HP.pr (toQ (T.d π)) k) ∧
    (∀ k, T.col t < k → HP.pr (toQ (T.d π)) k = 0) ∧
    1 ≤ HP.pr (toQ (T.d π)) (T.col t) := by
  have hj1 : 1 ≤ T.col t := by have := H.hi0; omega
  have hjr : T.col t ≤ T.r := T.col_le t
  have hts := (trunc_shape H.hnone H.hB Bd t hj1 (fun s hs1 hsc => H.hgood s hs1 (by omega))).2 π hπ
  have hsupp : ∀ o ∈ C.Bs, o ≠ none → (∀ k, 1 ≤ k → k ≤ T.r → o ≠ some (T.B k)) →
      C.cz (T.d π) o = 0 := by
    intro o ho hon hnotB
    have hnotP : o ∉ T.PosSet (T.col t + 1) := by
      intro hp
      obtain ⟨k, hk1, hk2, rfl⟩ := T.mem_PosSet.mp hp
      exact hnotB k hk1 (by omega) rfl
    have h1 := hts.1 o ho hnotP hon
    have h2 : C.cz (T.e (T.B (T.col t))) o = 0 := by
      rw [show T.e (T.B (T.col t)) = Pi.single (some (T.B (T.col t))) 1 from rfl,
        C.cz_unit (H.hB (T.col t) hj1 hjr) ho, if_neg (Ne.symm (hnotB (T.col t) hj1 hjr))]
    rw [C.cz_sub] at h1; linarith
  have hpr_eq : ∀ k, i0 ≤ k → k ≤ T.r → HP.pr (toQ (T.d π)) k = C.cz (T.d π) (some (T.B k)) :=
    HP.pr_eq_cz_of_supp (T.d π) hsupp
  refine ⟨HP.mem_Vhi_of_supp H hsupp, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : i0 ≤ k ∧ k ≤ T.r
    · rw [hpr_eq k hk.1 hk.2]
      have hBk : some (T.B k) ∈ C.Bs := H.hB k (by have := H.hi0; omega) hk.2
      by_cases hle : k ≤ T.col t
      · have hpos := hts.2 (some (T.B k)) (T.mem_PosSet.mpr ⟨k, by have := H.hi0; omega, by omega, rfl⟩) hBk
        rw [C.cz_sub] at hpos
        have heB : 0 ≤ C.cz (T.e (T.B (T.col t))) (some (T.B k)) := by
          rw [show T.e (T.B (T.col t)) = Pi.single (some (T.B (T.col t))) 1 from rfl,
            C.cz_unit (H.hB (T.col t) hj1 hjr) hBk]
          split_ifs <;> norm_num
        linarith
      · have hnotP : some (T.B k) ∉ T.PosSet (T.col t + 1) := by
          intro hp; obtain ⟨k', hk1', hk2', he⟩ := T.mem_PosSet.mp hp
          have := H.hBinj k k' (by have := H.hi0; omega) hk.2 hk1' (by omega) (Option.some_injective _ he)
          omega
        have h0 := hts.1 (some (T.B k)) hBk hnotP (by simp)
        have heB : C.cz (T.e (T.B (T.col t))) (some (T.B k)) = 0 := by
          rw [show T.e (T.B (T.col t)) = Pi.single (some (T.B (T.col t))) 1 from rfl,
            C.cz_unit (H.hB (T.col t) hj1 hjr) hBk, if_neg (fun h => by
              have := H.hBinj (T.col t) k hj1 hjr (by have := H.hi0; omega) hk.2 (Option.some_injective _ h)
              omega)]
        rw [C.cz_sub] at h0; linarith
    · rw [HP.pr_supp _ k (by omega)]
  · intro k hk
    by_cases hkr : k ≤ T.r
    · rw [hpr_eq k (by omega) hkr]
      have hBk : some (T.B k) ∈ C.Bs := H.hB k (by have := H.hi0; omega) hkr
      have hnotP : some (T.B k) ∉ T.PosSet (T.col t + 1) := by
        intro hp; obtain ⟨k', hk1', hk2', he⟩ := T.mem_PosSet.mp hp
        have := H.hBinj k k' (by have := H.hi0; omega) hkr hk1' (by omega) (Option.some_injective _ he)
        omega
      have h0 := hts.1 (some (T.B k)) hBk hnotP (by simp)
      have heB : C.cz (T.e (T.B (T.col t))) (some (T.B k)) = 0 := by
        rw [show T.e (T.B (T.col t)) = Pi.single (some (T.B (T.col t))) 1 from rfl,
          C.cz_unit (H.hB (T.col t) hj1 hjr) hBk, if_neg (fun h => by
            have := H.hBinj (T.col t) k hj1 hjr (by have := H.hi0; omega) hkr (Option.some_injective _ h)
            omega)]
      rw [C.cz_sub] at h0; linarith
    · rw [HP.pr_supp _ k (Or.inr (by omega))]
  · rw [hpr_eq (T.col t) hj0 hjr]
    have hBj : some (T.B (T.col t)) ∈ C.Bs := H.hB (T.col t) hj1 hjr
    have hpos := hts.2 (some (T.B (T.col t)))
      (T.mem_PosSet.mpr ⟨T.col t, hj1, by omega, rfl⟩) hBj
    rw [C.cz_sub] at hpos
    have heB : C.cz (T.e (T.B (T.col t))) (some (T.B (T.col t))) = 1 := by
      rw [show T.e (T.B (T.col t)) = Pi.single (some (T.B (T.col t))) 1 from rfl,
        C.cz_unit hBj hBj, if_pos rfl]
    linarith

/-- 外出段 `ξ` 的归一化指数与层距的高投影性质（8.1 节）。 -/
lemma dx_props (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (ξ : PD.Ξ) :
    toQ (PD.dx ξ) ∈ HP.Vhi ∧
    toQ (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ)) ∈ HP.Vhi ∧
    HP.pr (toQ (PD.dx ξ)) = HP.pr (toQ (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ))) ∧
    (∀ k, 0 ≤ HP.pr (toQ (PD.dx ξ)) k) ∧
    (∀ k, PD.excCol ξ < k → HP.pr (toQ (PD.dx ξ)) k = 0) ∧
    1 ≤ HP.pr (toQ (PD.dx ξ)) (PD.excCol ξ) := by
  obtain ⟨o₁, ho₁s, ho₁t⟩ := PD.Lsrc (PD.xs ξ) (PD.xs_L ξ)
  obtain ⟨o₂, ho₂s, ho₂t⟩ := PD.Lsnk (PD.xt ξ) (PD.xt_L ξ)
  obtain ⟨π', hπ', hlp0, hseg, hsh⟩ := PD.reattach_excCol ξ o₁ o₂ ho₁s ho₁t ho₂s ho₂t
  have hcol : T.col (T.en (PD.excCol ξ)) = PD.excCol ξ := T.col_en _ (PD.excCol_le_r ξ)
  have hnp := HP.newTerm_pr_props H Bd (by rw [hcol]; exact PD.excCol_ge ξ) hπ'
  rw [hcol] at hnp
  have hdeq := PD.d_eq π'
  rw [hlp0, hseg, hsh] at hdeq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Multiset.map_zero, Multiset.sum_zero] at hdeq
  have hrelV := HP.Vsub_le_Vhi (HP.rel_le_Vsub hdeq)
  have hdcV := HP.Vsub_le_Vhi (HP.dc_mem_Vsub H Bd hA1R hA1)
  have ho1V := HP.Vsub_le_Vhi (HP.dl_mem_Vsub o₁)
  have ho2V := HP.Vsub_le_Vhi (HP.dl_mem_Vsub o₂)
  have hdx_Vhi : toQ (PD.dx ξ) ∈ HP.Vhi := by
    have h1 := Submodule.sub_mem HP.Vhi hnp.1 hrelV
    have h2 := Submodule.sub_mem HP.Vhi (Submodule.sub_mem HP.Vhi (Submodule.sub_mem HP.Vhi h1 hdcV) ho1V) ho2V
    have heq : toQ (T.d π') - toQ (T.d π' - (PD.dc + PD.dl o₁ + (PD.dx ξ + PD.dl o₂))) -
        toQ PD.dc - toQ (PD.dl o₁) - toQ (PD.dl o₂) = toQ (PD.dx ξ) := by
      simp [toQ_sub, toQ_add]; abel
    rwa [heq] at h2
  have hpr_dx_eq : HP.pr (toQ (PD.dx ξ)) = HP.pr (toQ (T.d π')) := by
    have h0 := HP.pr_zero_of_rel hdeq
    rw [toQ_sub, toQ_add, toQ_add, toQ_add, map_sub, map_add, map_add, map_add,
      HP.pr_zero_of_Vsub _ (HP.dc_mem_Vsub H Bd hA1R hA1),
      HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub o₁),
      HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub o₂)] at h0
    have : HP.pr (toQ (T.d π')) - HP.pr (toQ (PD.dx ξ)) = 0 := by simpa using h0
    exact (sub_eq_zero.mp this).symm
  obtain ⟨κ, hκ⟩ := PD.dx_Δ ξ
  have hΔ_Vhi : toQ (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ)) ∈ HP.Vhi := by
    have h1 := Submodule.sub_mem HP.Vhi hdx_Vhi (HP.Vsub_le_Vhi (HP.rel_le_Vsub hκ))
    have hκV := Submodule.smul_mem HP.Vhi (κ : ℚ) (HP.Vsub_le_Vhi HP.oneZ_mem_Vsub)
    have h2 := Submodule.sub_mem HP.Vhi h1 hκV
    have heq : toQ (PD.dx ξ) - toQ (PD.dx ξ - (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ)) - κ • oneZ) -
        (κ : ℚ) • toQ oneZ = toQ (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ)) := by
      funext r; simp [toQ]; ring
    rwa [heq] at h2
  have hpr_dx_Δ : HP.pr (toQ (PD.dx ξ)) = HP.pr (toQ (PD.hZ (PD.xt ξ) - PD.hZ (PD.xs ξ))) := by
    have h0 := HP.pr_zero_of_rel hκ
    rw [toQ_sub, toQ_sub, toQ_smul, map_sub, map_sub, map_smul,
      HP.pr_zero_of_Vsub _ HP.oneZ_mem_Vsub, smul_zero, sub_zero] at h0
    exact sub_eq_zero.mp h0
  exact ⟨hdx_Vhi, hΔ_Vhi, hpr_dx_Δ, hpr_dx_eq ▸ hnp.2.1, hpr_dx_eq ▸ hnp.2.2.1, hpr_dx_eq ▸ hnp.2.2.2⟩

/-- 末槽 `span (last ξ)` 的高投影性质与跨度下界 `> B_{i0} / 2`（8.1 节）。 -/
lemma span_last_props (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (ξ : PD.Ξ) :
    toQ (PD.span (PD.last ξ)) ∈ HP.Vhi ∧
    (∀ k, 0 ≤ HP.pr (toQ (PD.span (PD.last ξ))) k) ∧
    (∀ k, PD.gateCol (PD.last ξ) < k → HP.pr (toQ (PD.span (PD.last ξ))) k = 0) ∧
    1 ≤ HP.pr (toQ (PD.span (PD.last ξ))) (PD.gateCol (PD.last ξ)) ∧
    (T.val (T.B i0) : ℝ) / 2 < (PD.ht (PD.head (PD.last ξ)) - PD.ht (PD.sparent (PD.last ξ)) : ℝ) := by
  obtain ⟨o, hos, hot⟩ := PD.Lsnk (PD.xt ξ) (PD.xt_L ξ)
  obtain ⟨π'', hπ'', κ, hκ⟩ := PD.endObs ξ o hos hot
  have hτ0 := PD.gateCol_last_ge ξ
  have hτr : PD.gateCol (PD.last ξ) ≤ T.r := PD.gateCol_le (PD.last ξ)
  have hcol : T.col (T.en (PD.gateCol (PD.last ξ))) = PD.gateCol (PD.last ξ) := T.col_en _ hτr
  have hnp := HP.newTerm_pr_props H Bd (by rw [hcol]; exact hτ0) hπ''
  rw [hcol] at hnp
  have hsp_Vhi : toQ (PD.span (PD.last ξ)) ∈ HP.Vhi := by
    have hrelV := HP.Vsub_le_Vhi (HP.rel_le_Vsub hκ)
    have hdcV := HP.Vsub_le_Vhi (HP.dc_mem_Vsub H Bd hA1R hA1)
    have hoV := HP.Vsub_le_Vhi (HP.dl_mem_Vsub o)
    have hκV := Submodule.smul_mem HP.Vhi (κ : ℚ) (HP.Vsub_le_Vhi HP.oneZ_mem_Vsub)
    have h1 := Submodule.sub_mem HP.Vhi (Submodule.sub_mem HP.Vhi (Submodule.sub_mem HP.Vhi
      (Submodule.sub_mem HP.Vhi hnp.1 hrelV) hdcV) hoV) hκV
    have heq : toQ (T.d π'') - toQ (T.d π'' - (PD.dc + PD.span (PD.last ξ) + PD.dl o) - κ • oneZ) -
        toQ PD.dc - toQ (PD.dl o) - (κ : ℚ) • toQ oneZ = toQ (PD.span (PD.last ξ)) := by
      funext r; simp [toQ]; ring
    rwa [heq] at h1
  have hpr_eq : HP.pr (toQ (PD.span (PD.last ξ))) = HP.pr (toQ (T.d π'')) := by
    have h0 := HP.pr_zero_of_rel hκ
    rw [toQ_sub, toQ_sub, toQ_add, toQ_add, toQ_smul, map_sub, map_sub, map_add, map_add, map_smul,
      HP.pr_zero_of_Vsub _ (HP.dc_mem_Vsub H Bd hA1R hA1),
      HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub o),
      HP.pr_zero_of_Vsub _ HP.oneZ_mem_Vsub, smul_zero, sub_zero, zero_add, add_zero] at h0
    exact (sub_eq_zero.mp h0).symm
  have hbd : ∀ o', |PD.span (PD.last ξ) o'| ≤ 4 * (PD.Rc : ℤ) := fun o' =>
    le_trans (PD.span_coef (PD.last ξ) o') (by have := PD.hRc_pos; omega)
  have hval := HP.evZ_ge_half_of_ge_one (PD.span (PD.last ξ)) hsp_Vhi hbd
    (hpr_eq ▸ hnp.2.1) (PD.gateCol (PD.last ξ)) hτ0 hτr (hpr_eq ▸ hnp.2.2.2)
  rw [PD.span_val] at hval
  have hBmono : (T.val (T.B i0) : ℝ) ≤ (T.val (T.B (PD.gateCol (PD.last ξ))) : ℝ) := by
    exact_mod_cast B_mono_high PD le_rfl hτ0 hτr
  refine ⟨hsp_Vhi, hpr_eq ▸ hnp.2.1, hpr_eq ▸ hnp.2.2.1, hpr_eq ▸ hnp.2.2.2, ?_⟩
  have hval' : (T.val (T.B (PD.gateCol (PD.last ξ))) : ℝ) / 2 <
      (PD.ht (PD.head (PD.last ξ)) - PD.ht (PD.sparent (PD.last ξ)) : ℝ) := by exact_mod_cast hval
  linarith

/-- 高端截断宽度 `U(t')`（`i0 ≤ col t'`）的高投影非负且在第 `col t'` 坐标至少为 1。 -/
lemma U_pr_props (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    {t' : T.Tr} (hj0 : i0 ≤ T.col t') :
    (∀ k, 0 ≤ HP.pr (toQ (T.e (T.U t'))) k) ∧
    1 ≤ HP.pr (toQ (T.e (T.U t'))) (T.col t') := by
  have hj1 : 1 ≤ T.col t' := by have := H.hi0; omega
  have hjr : T.col t' ≤ T.r := T.col_le t'
  have hts := (trunc_shape H.hnone H.hB Bd t' hj1 (fun s hs1 hsc => H.hgood s hs1 (by omega))).1
  have hsupp : ∀ o ∈ C.Bs, o ≠ none → (∀ k, 1 ≤ k → k ≤ T.r → o ≠ some (T.B k)) →
      C.cz (T.e (T.U t')) o = 0 := by
    intro o ho hon hnotB
    have hnotP : o ∉ T.PosSet (T.col t' + 1) := by
      intro hp; obtain ⟨k, hk1, hk2, rfl⟩ := T.mem_PosSet.mp hp
      exact hnotB k hk1 (by omega) rfl
    have h1 := hts.1 o ho hnotP hon
    have h2 : C.cz (T.e (T.B (T.col t'))) o = 0 := by
      rw [show T.e (T.B (T.col t')) = Pi.single (some (T.B (T.col t'))) 1 from rfl,
        C.cz_unit (H.hB (T.col t') hj1 hjr) ho, if_neg (Ne.symm (hnotB (T.col t') hj1 hjr))]
    rw [C.cz_sub] at h1; linarith
  have hpr_eq := HP.pr_eq_cz_of_supp (T.e (T.U t')) hsupp
  constructor
  · intro k
    by_cases hk : i0 ≤ k ∧ k ≤ T.r
    · rw [hpr_eq k hk.1 hk.2]
      have hBk : some (T.B k) ∈ C.Bs := H.hB k (by have := H.hi0; omega) hk.2
      by_cases hle : k ≤ T.col t'
      · have hpos := hts.2.1 (some (T.B k)) (T.mem_PosSet.mpr ⟨k, by have := H.hi0; omega, by omega, rfl⟩) hBk
        rw [C.cz_sub] at hpos
        have heB : 0 ≤ C.cz (T.e (T.B (T.col t'))) (some (T.B k)) := by
          rw [show T.e (T.B (T.col t')) = Pi.single (some (T.B (T.col t'))) 1 from rfl,
            C.cz_unit (H.hB (T.col t') hj1 hjr) hBk]
          split_ifs <;> norm_num
        linarith
      · have hnotP : some (T.B k) ∉ T.PosSet (T.col t' + 1) := by
          intro hp; obtain ⟨k', hk1', hk2', he⟩ := T.mem_PosSet.mp hp
          have := H.hBinj k k' (by have := H.hi0; omega) hk.2 hk1' (by omega) (Option.some_injective _ he)
          omega
        have h0 := hts.1 (some (T.B k)) hBk hnotP (by simp)
        have heB : C.cz (T.e (T.B (T.col t'))) (some (T.B k)) = 0 := by
          rw [show T.e (T.B (T.col t')) = Pi.single (some (T.B (T.col t'))) 1 from rfl,
            C.cz_unit (H.hB (T.col t') hj1 hjr) hBk, if_neg (fun h => by
              have := H.hBinj (T.col t') k hj1 hjr (by have := H.hi0; omega) hk.2 (Option.some_injective _ h)
              omega)]
        rw [C.cz_sub] at h0; linarith
    · rw [HP.pr_supp _ k (by omega)]
  · rw [hpr_eq (T.col t') hj0 hjr]
    have hBj : some (T.B (T.col t')) ∈ C.Bs := H.hB (T.col t') hj1 hjr
    have hpos := hts.2.1 (some (T.B (T.col t'))) (T.mem_PosSet.mpr ⟨T.col t', hj1, by omega, rfl⟩) hBj
    rw [C.cz_sub] at hpos
    have heB : C.cz (T.e (T.B (T.col t'))) (some (T.B (T.col t'))) = 1 := by
      rw [show T.e (T.B (T.col t')) = Pi.single (some (T.B (T.col t'))) 1 from rfl,
        C.cz_unit hBj hBj, if_pos rfl]
    linarith

/-- 外出段是否为中央段（跳过标记 `i0`）。 -/
def IsCentral (PD : PathData T i0) (ξ : PD.Ξ) : Prop :=
  ∃ g ∈ PD.slots ξ, i0 ∈ PD.μ g

lemma isCentral_iff (PD : PathData T i0) (H : Low T C i0) (ξ : PD.Ξ) :
    IsCentral PD ξ ↔ PD.pos (PD.xs ξ) ≤ PD.mkL i0 ∧ PD.mkR i0 ≤ PD.pos (PD.xt ξ) :=
  (PD.skip_iff ξ i0 H.hi0 H.hi0r).symm

/-- 项 `π` 的外出段按链序严格递进。 -/
lemma seg_pos_mono (PD : PathData T i0) (π : T.Term) :
    ∀ k₁ k₂ (h₁ : k₁ < (PD.seg π).length) (h₂ : k₂ < (PD.seg π).length),
      k₁ < k₂ → PD.pos (PD.xt ((PD.seg π)[k₁]'h₁).1) ≤ PD.pos (PD.xs ((PD.seg π)[k₂]'h₂).1) := by
  intro k₁ k₂ h₁ h₂ hlt
  induction k₂ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (show k₁ ≤ m by omega) with rfl | hlt'
    · have h1 := PD.seg_in π ((PD.seg π)[k₁]'h₁) (List.getElem_mem h₁)
      have h2 := PD.os_le_ot ((PD.seg π)[k₁]'h₁).2
      have h3 := PD.seg_next π k₁ h₂
      rw [h1, ← h3]; exact h2
    · have hm : m < (PD.seg π).length := by omega
      have hprev := ih hm hlt'
      have hmid := PD.xs_lt ((PD.seg π)[m]'hm).1
      have h1 := PD.seg_in π ((PD.seg π)[m]'hm) (List.getElem_mem hm)
      have h2 := PD.os_le_ot ((PD.seg π)[m]'hm).2
      have h3 := PD.seg_next π m h₂
      rw [← h1, h3] at h2
      omega

/-- 项中至多有一个中央段。 -/
lemma seg_central_unique (PD : PathData T i0) (H : Low T C i0) (π : T.Term)
    {k₁ k₂ : ℕ} (h₁ : k₁ < (PD.seg π).length) (h₂ : k₂ < (PD.seg π).length)
    (hc₁ : IsCentral PD ((PD.seg π)[k₁]'h₁).1) (hc₂ : IsCentral PD ((PD.seg π)[k₂]'h₂).1) :
    k₁ = k₂ := by
  obtain ⟨h1a, h1b⟩ := (isCentral_iff PD H _).mp hc₁
  obtain ⟨h2a, h2b⟩ := (isCentral_iff PD H _).mp hc₂
  have hmk := PD.mk_lt i0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := seg_pos_mono PD π k₁ k₂ h₁ h₂ hlt; omega
  · have := seg_pos_mono PD π k₂ k₁ h₂ h₁ hlt; omega

/-- 8.1 节核心定理：`(25)` 中任一项的外出段与高端短串性质，(29)，以及中央段的存在唯一与等价刻画。 -/
theorem term_exc_props (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1))
    {i : ℕ} (K : ColHyp C i0 i) (hi02 : 2 ≤ i0)
    {t : T.Tr} (ht : T.col t = i)
    {π : T.Term} (hπ : π ∈ (colFlow C i0 i hi02 t).T) :
    -- (1) 高端短串小项只来自列 i
    (∀ x ∈ PD.shT π, T.col x.1 = i) ∧
    -- (2) 每个外出段都在列 i 激活、高投影只支于 i 且满足 (29)
    (∀ b ∈ PD.seg π, PD.excCol b.1 = i ∧
      (∀ k, k ≠ i → HP.pr (toQ (PD.dx b.1)) k = 0) ∧
      1 ≤ HP.pr (toQ (PD.dx b.1)) i ∧
      (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) < (PD.ht (PD.xt b.1) - PD.ht (PD.xs b.1) : ℝ) ∧
      (PD.ht (PD.xt b.1) - PD.ht (PD.xs b.1) : ℝ) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ)) ∧
    -- (3) 存在中央段
    (∃ b ∈ PD.seg π, IsCentral PD b.1) ∧
    -- (4) 中央段 ⇔ 跳过标记 i；非中央段不跳过任何低端标记、i0 或 i
    (∀ b ∈ PD.seg π,
      (IsCentral PD b.1 ↔ ∃ g ∈ PD.slots b.1, i ∈ PD.μ g) ∧
      (¬ IsCentral PD b.1 → ∀ j, 1 ≤ j → j ≤ i0 → ∀ g ∈ PD.slots b.1, j ∉ PD.μ g)) := by
  classical
  obtain ⟨hπnew, hb0, hiI⟩ := Finset.mem_filter.mp hπ
  have hπpres : π ∈ T.pres t := by
    unfold newTerms at hπnew; rw [ht] at hπnew
    have hi1 : 1 ≤ i := by have := H.hi0; have := K.hi0i; omega
    rw [if_neg (by omega)] at hπnew
    exact (Finset.mem_sdiff.mp hπnew).1
  have hnp := HP.newTerm_pr_props H Bd (ht ▸ K.hi0i) hπnew
  rw [ht] at hnp
  -- bC = 0 ⇒ 对所有 k ∈ [i0, i)，pr (toQ (T.d π)) k = 0
  have hpr_lt_zero : ∀ k, i0 ≤ k → k < i → HP.pr (toQ (T.d π)) k = 0 := by
    intro k hk0 hki
    have hts := (trunc_shape H.hnone H.hB Bd t (by have := H.hi0; have := K.hi0i; omega)
      (fun s hs1 hsc => H.hgood s hs1 (by rw [ht] at hsc; have := K.hir; omega))).2 π hπnew
    rw [ht] at hts
    have hnn : ∀ o' ∈ C.Bs.filter (fun o => o ∈ T.Hi i0 i),
        0 ≤ (C.cz (T.d π - T.e (T.B i)) o' : ℝ) := by
      intro o' ho'
      obtain ⟨hoB, hoH⟩ := Finset.mem_filter.mp ho'
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hoH
      obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp'
      exact_mod_cast hts.2 _ (T.mem_PosSet.mpr ⟨p', by have := H.hi0; omega, by omega, rfl⟩) hoB
    have hBk : some (T.B k) ∈ C.Bs := H.hB k (by have := H.hi0; omega) (by have := K.hir; omega)
    have hHi : some (T.B k) ∈ T.Hi i0 i :=
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk0, by omega⟩, rfl⟩
    have hcz0 : C.cz (T.d π - T.e (T.B i)) (some (T.B k)) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hb0 (some (T.B k)) (Finset.mem_filter.mpr ⟨hBk, hHi⟩)
      exact_mod_cast this
    have hBi_ne : some (T.B i) ≠ some (T.B k) := fun h => by
      have := H.hBinj i k (by have := H.hi0; have := K.hi0i; omega) K.hir
        (by have := H.hi0; omega) (by have := K.hir; omega) (Option.some_injective _ h)
      omega
    have hcz_pi : C.cz (T.d π) (some (T.B k)) = 0 := by
      rw [C.cz_sub, show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
        C.cz_unit (H.hB i (by have := H.hi0; have := K.hi0i; omega) K.hir) hBk,
        if_neg hBi_ne, sub_zero] at hcz0
      exact hcz0
    have hsupp : ∀ o ∈ C.Bs, o ≠ none → (∀ j, 1 ≤ j → j ≤ T.r → o ≠ some (T.B j)) → C.cz (T.d π) o = 0 := by
      intro o ho hon hnotB
      have hnotP : o ∉ T.PosSet (i + 1) := by
        intro hp; obtain ⟨j, hj1, hj2, rfl⟩ := T.mem_PosSet.mp hp
        exact hnotB j hj1 (by have := K.hir; omega) rfl
      have h1 := hts.1 o ho hnotP hon
      have h2 : C.cz (T.e (T.B i)) o = 0 := by
        rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
          C.cz_unit (H.hB i (by have := H.hi0; have := K.hi0i; omega) K.hir) ho,
          if_neg (Ne.symm (hnotB i (by have := H.hi0; have := K.hi0i; omega) K.hir))]
      rw [C.cz_sub] at h1; linarith
    rw [HP.pr_eq_cz_of_supp (T.d π) hsupp k hk0 (by have := K.hir; omega), hcz_pi]
  have hpr_ne_zero : ∀ k, k ≠ i → HP.pr (toQ (T.d π)) k = 0 := by
    intro k hki
    by_cases h1 : k < i0
    · exact HP.pr_supp _ k (Or.inl h1)
    · by_cases h2 : k < i
      · exact hpr_lt_zero k (by omega) h2
      · exact hnp.2.2.1 k (by omega)
  -- 分解高投影：pr (d π) = ∑_{b ∈ seg π} pr (dx b.1) + ∑_{x ∈ shT π} 2^{x.2} pr (U x.1)
  have hpr_decomp : ∀ k, HP.pr (toQ (T.d π)) k =
      ((PD.seg π).map (fun b => HP.pr (toQ (PD.dx b.1)) k)).sum +
      ((PD.shT π).map (fun x => (2 ^ x.2 : ℚ) * HP.pr (toQ (T.e (T.U x.1))) k)).sum := by
    intro k
    have h0 := congrFun (HP.pr_zero_of_rel (PD.d_eq π)) k
    have htoQ0 : toQ (0 : ZV T.σ) = 0 := by funext r; simp [toQ]
    have hpr_list : ∀ (l : List (PD.Ξ × PD.Ω)),
        HP.pr (toQ (l.map (fun b => PD.dx b.1 + PD.dl b.2)).sum) k =
          (l.map (fun b => HP.pr (toQ (PD.dx b.1)) k)).sum := by
      intro l; induction l with
      | nil => simp [htoQ0]
      | cons b t ih =>
        simp only [List.map_cons, List.sum_cons, toQ_add, map_add, Pi.add_apply, ih,
          HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub b.2), Pi.zero_apply, add_zero]
    have hpr_mset : ∀ (s : Multiset (T.Tr × ℕ)),
        HP.pr (toQ (s.map (fun x => (2 ^ x.2 : ℤ) • T.e (T.U x.1))).sum) k =
          (s.map (fun x => (2 ^ x.2 : ℚ) * HP.pr (toQ (T.e (T.U x.1))) k)).sum := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp [htoQ0]
      | cons x s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, toQ_add, toQ_smul, map_add, map_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_pow, Int.cast_ofNat, ih]
    simp only [toQ_sub, toQ_add, map_sub, map_add, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
      HP.pr_zero_of_Vsub _ (HP.dc_mem_Vsub H Bd hA1R hA1),
      HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub (PD.lp0 π)), zero_add, hpr_list, hpr_mset] at h0
    linarith
  have hseg_nn : ∀ b ∈ PD.seg π, ∀ k, 0 ≤ HP.pr (toQ (PD.dx b.1)) k := fun b _ =>
    (HP.dx_props H Bd hA1R hA1 b.1).2.2.2.1
  have hsh_nn : ∀ x ∈ PD.shT π, ∀ k, 0 ≤ (2 ^ x.2 : ℚ) * HP.pr (toQ (T.e (T.U x.1))) k :=
    fun x hx k => mul_nonneg (by positivity) ((HP.U_pr_props H Bd (PD.sh_high π x hx)).1 k)
  have hlist_nn : ∀ (l : List ℚ), (∀ y ∈ l, 0 ≤ y) → 0 ≤ l.sum := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons]
      exact add_nonneg (hl a List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  have hlist_le : ∀ (l : List ℚ), (∀ y ∈ l, 0 ≤ y) → ∀ y ∈ l, y ≤ l.sum := by
    intro l hl y hy; induction l with
    | nil => simp at hy
    | cons a t ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hy with rfl | hy'
      · have := hlist_nn t (fun z hz => hl z (List.mem_cons_of_mem _ hz)); linarith
      · have := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hy'
        have := hl a List.mem_cons_self; linarith
  have hmset_nn : ∀ (s : Multiset ℚ), (∀ y ∈ s, 0 ≤ y) → 0 ≤ s.sum := by
    intro s hs; induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.sum_cons]
      exact add_nonneg (hs a (Multiset.mem_cons_self _ _))
        (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy)))
  have hmset_le : ∀ (s : Multiset ℚ), (∀ y ∈ s, 0 ≤ y) → ∀ y ∈ s, y ≤ s.sum := by
    intro s hs y hy; induction s using Multiset.induction_on with
    | empty => simp at hy
    | cons a t ih =>
      simp only [Multiset.sum_cons]
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · have := hmset_nn t (fun z hz => hs z (Multiset.mem_cons_of_mem hz)); linarith
      · have := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) hy'
        have := hs a (Multiset.mem_cons_self _ _); linarith
  -- (1) 高端短串只来自列 i
  have h1 : ∀ x ∈ PD.shT π, T.col x.1 = i := by
    intro x hx
    have hle : T.col x.1 ≤ i := ht ▸ PD.sh_before t π hπpres x hx
    by_contra hne
    have h0 := hpr_ne_zero (T.col x.1) hne
    rw [hpr_decomp] at h0
    have hsum1 := hlist_nn _ (fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy; exact hseg_nn b hb (T.col x.1))
    have hsum2 := hmset_le _ (fun y hy => by
      obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.mp hy; exact hsh_nn x' hx' (T.col x.1))
      _ (Multiset.mem_map_of_mem _ hx)
    have hUge : 1 ≤ HP.pr (toQ (T.e (T.U x.1))) (T.col x.1) :=
      (HP.U_pr_props H Bd (PD.sh_high π x hx)).2
    have h2p : (1 : ℚ) ≤ 2 ^ x.2 := one_le_pow₀ (by norm_num)
    nlinarith
  -- (2) 外出段都在列 i 激活且满足 (29)
  have h2 : ∀ b ∈ PD.seg π, PD.excCol b.1 = i ∧
      (∀ k, k ≠ i → HP.pr (toQ (PD.dx b.1)) k = 0) ∧
      1 ≤ HP.pr (toQ (PD.dx b.1)) i ∧
      (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) < (PD.ht (PD.xt b.1) - PD.ht (PD.xs b.1) : ℝ) ∧
      (PD.ht (PD.xt b.1) - PD.ht (PD.xs b.1) : ℝ) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) := by
    intro b hb
    have hdx := HP.dx_props H Bd hA1R hA1 b.1
    have hpr_ne : ∀ k, k ≠ i → HP.pr (toQ (PD.dx b.1)) k = 0 := by
      intro k hki
      have h0 := hpr_ne_zero k hki
      rw [hpr_decomp] at h0
      have hle := hlist_le _ (fun y hy => by
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hy; exact hseg_nn b' hb' k)
        _ (List.mem_map_of_mem hb)
      have hnn2 := hmset_nn _ (fun y hy => by
        obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.mp hy; exact hsh_nn x' hx' k)
      have hnn1 := hseg_nn b hb k
      linarith
    have hexc_eq : PD.excCol b.1 = i := by
      by_contra hne
      have := hpr_ne (PD.excCol b.1) hne
      linarith [hdx.2.2.2.2.2]
    have hge1 : 1 ≤ HP.pr (toQ (PD.dx b.1)) i := hexc_eq ▸ hdx.2.2.2.2.2
    -- 由 scale_nonzero 得 (29)
    have hΔ_bd : ∀ o, |(PD.hZ (PD.xt b.1) - PD.hZ (PD.xs b.1)) o| ≤ 4 * (PD.Rc : ℤ) := by
      intro o
      have h1' := PD.hZ_coef (PD.xt b.1) o
      have h2' := PD.hZ_coef (PD.xs b.1) o
      have htri := abs_sub (PD.hZ (PD.xt b.1) o) (PD.hZ (PD.xs b.1) o)
      have hRc0 : (0 : ℤ) ≤ PD.Rc := Int.natCast_nonneg _
      simp only [Pi.sub_apply]
      linarith
    have hsc := (HP.scale_nonzero (PD.hZ (PD.xt b.1) - PD.hZ (PD.xs b.1)) hdx.2.1 hΔ_bd
      i K.hi0i K.hir (by rw [← hdx.2.2.1]; linarith)
      (fun j hji _ => by rw [← hdx.2.2.1]; exact hpr_ne j (by omega))).1 (by rw [← hdx.2.2.1]; linarith)
    rw [evZ_sub, PD.hZ_val, PD.hZ_val] at hsc
    exact ⟨hexc_eq, hpr_ne, hge1, by exact_mod_cast hsc.1, by exact_mod_cast hsc.2⟩
  -- (3) 中央段存在（survivors 给出 i0 ∉ T.I π）
  have hsurv := survivors H K Bd hA1R hA1 ht hπnew hb0 hiI
  have h3 : ∃ b ∈ PD.seg π, IsCentral PD b.1 := by
    have hI := (PD.I_eq π i0 H.hi0 H.hi0r).not.mp hsurv.2.2
    push Not at hI
    exact hI
  -- (4) 中央段 ⇔ 跳过标记 i；非中央段不跳任何 j ∈ [1, i0]
  have hskip_imp_central : ∀ b ∈ PD.seg π, (∃ g ∈ PD.slots b.1, i ∈ PD.μ g) → IsCentral PD b.1 := by
    intro b hb hskip_i
    obtain ⟨o₁, ho₁s, ho₁t⟩ := PD.Lsrc (PD.xs b.1) (PD.xs_L b.1)
    obtain ⟨o₂, ho₂s, ho₂t⟩ := PD.Lsnk (PD.xt b.1) (PD.xt_L b.1)
    obtain ⟨π', hπ'new, hlp0', hseg', hsh'⟩ :=
      PD.reattach_new t (ht ▸ K.hi0i) π hπpres b hb (ht.symm ▸ (h2 b hb).1) o₁ o₂ ho₁s ho₁t ho₂s ho₂t
    have hi_not : i ∉ T.I π' := by
      rw [PD.I_eq π' i (by have := H.hi0; have := K.hi0i; omega) K.hir]
      push Not; exact ⟨(b.1, o₂), by rw [hseg']; exact List.mem_cons_self, hskip_i⟩
    -- 证 bC C i0 i (T.d π' - T.e (T.B i)) = 0
    have hbC' : bC C i0 i (T.d π' - T.e (T.B i)) = 0 := by
      have hts' := (trunc_shape H.hnone H.hB Bd t (by have := H.hi0; have := K.hi0i; omega)
        (fun s hs1 hsc => H.hgood s hs1 (by rw [ht] at hsc; have := K.hir; omega))).2 π' hπ'new
      rw [ht] at hts'
      have hsupp' : ∀ o ∈ C.Bs, o ≠ none → (∀ j, 1 ≤ j → j ≤ T.r → o ≠ some (T.B j)) → C.cz (T.d π') o = 0 := by
        intro o ho hon hnotB
        have hnotP : o ∉ T.PosSet (i + 1) := by
          intro hp; obtain ⟨j, hj1, hj2, rfl⟩ := T.mem_PosSet.mp hp
          exact hnotB j hj1 (by have := K.hir; omega) rfl
        have h1' := hts'.1 o ho hnotP hon
        have h2' : C.cz (T.e (T.B i)) o = 0 := by
          rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
            C.cz_unit (H.hB i (by have := H.hi0; have := K.hi0i; omega) K.hir) ho,
            if_neg (Ne.symm (hnotB i (by have := H.hi0; have := K.hi0i; omega) K.hir))]
        rw [C.cz_sub] at h1'; linarith
      have hpr' : HP.pr (toQ (T.d π')) = HP.pr (toQ (PD.dx b.1)) := by
        have h0 := HP.pr_zero_of_rel (PD.d_eq π')
        rw [hlp0', hseg', hsh'] at h0
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Multiset.map_zero, Multiset.sum_zero, toQ_sub, toQ_add, map_sub, map_add,
          HP.pr_zero_of_Vsub _ (HP.dc_mem_Vsub H Bd hA1R hA1),
          HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub o₁),
          HP.pr_zero_of_Vsub _ (HP.dl_mem_Vsub o₂), zero_add] at h0
        exact sub_eq_zero.mp h0
      unfold bC
      apply Finset.sum_eq_zero; intro o ho
      obtain ⟨hoB, hoH⟩ := Finset.mem_filter.mp ho
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hoH
      obtain ⟨hp0, hpi⟩ := Finset.mem_Icc.mp hp
      have hp_lt_i : p < i := by omega
      have hcz_p : C.cz (T.d π') (some (T.B p)) = 0 := by
        rw [← HP.pr_eq_cz_of_supp (T.d π') hsupp' p hp0 (by have := K.hir; omega), hpr']
        exact (h2 b hb).2.1 p (by omega)
      have hBi_ne : some (T.B i) ≠ some (T.B p) := fun h => by
        have := H.hBinj i p (by have := H.hi0; have := K.hi0i; omega) K.hir
          (by have := H.hi0; omega) (by have := K.hir; omega) (Option.some_injective _ h)
        omega
      rw [C.cz_sub, hcz_p, show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl,
        C.cz_unit (H.hB i (by have := H.hi0; have := K.hi0i; omega) K.hir) hoB,
        if_neg hBi_ne, sub_zero, Rat.cast_zero]
    have hsurv' := survivors H K Bd hA1R hA1 ht hπ'new hbC' hi_not
    have hI' := (PD.I_eq π' i0 H.hi0 H.hi0r).not.mp hsurv'.2.2
    push Not at hI'
    obtain ⟨b', hb', hsk⟩ := hI'
    rw [hseg', List.mem_singleton] at hb'
    rw [hb'] at hsk
    exact hsk
  have hlow_imp_central : ∀ b ∈ PD.seg π, ∀ j, 1 ≤ j → j ≤ i0 →
      (∃ g ∈ PD.slots b.1, j ∈ PD.μ g) → IsCentral PD b.1 := by
    intro b hb j hj1 hji0 hskip_j
    rcases eq_or_lt_of_le hji0 with rfl | hjlt
    · exact hskip_j
    · obtain ⟨o₁, ho₁s, ho₁t⟩ := PD.Lsrc (PD.xs b.1) (PD.xs_L b.1)
      obtain ⟨o₂, ho₂s, ho₂t⟩ := PD.Lsnk (PD.xt b.1) (PD.xt_L b.1)
      obtain ⟨π', hπ'pres, hlp0', hseg', -⟩ :=
        PD.reattach t (ht ▸ K.hi0i) π hπpres b hb o₁ o₂ ho₁s ho₁t ho₂s ho₂t
      have hπ'fin : π' ∈ T.pres (T.en T.r) := T.pres_final t hπ'pres
      have hj_not : j ∉ T.I π' := by
        rw [PD.I_eq π' j hj1 (by have := H.hi0r; omega)]
        push Not; exact ⟨(b.1, o₂), by rw [hseg']; exact List.mem_cons_self, hskip_j⟩
      -- 前缀性质：若 i0 ∈ T.I π'，向下递推得 j ∈ T.I π'，矛盾
      have hi0_not : i0 ∉ T.I π' := by
        intro hi0I
        have hdown : ∀ d, d ≤ i0 - j → i0 - d ∈ T.I π' := by
          intro d; induction d with
          | zero => intro _; simpa using hi0I
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hstep := prefix_step H.hnone H.hB H.hBinj Bd H.hgood
              (j := i0 - (d + 1)) (by omega) (by have := H.hi0r; omega)
              (H.hlow (i0 - (d + 1)) (by omega) (by omega)) hπ'fin
              (by rwa [show i0 - (d + 1) + 1 = i0 - d by omega])
            exact hstep
        have := hdown (i0 - j) le_rfl
        rw [show i0 - (i0 - j) = j by omega] at this
        exact hj_not this
      have hI' := (PD.I_eq π' i0 H.hi0 H.hi0r).not.mp hi0_not
      push Not at hI'
      obtain ⟨b', hb', hsk⟩ := hI'
      rw [hseg', List.mem_singleton] at hb'
      rw [hb'] at hsk
      exact hsk
  have h4 : ∀ b ∈ PD.seg π,
      (IsCentral PD b.1 ↔ ∃ g ∈ PD.slots b.1, i ∈ PD.μ g) ∧
      (¬ IsCentral PD b.1 → ∀ j, 1 ≤ j → j ≤ i0 → ∀ g ∈ PD.slots b.1, j ∉ PD.μ g) := by
    intro b hb
    constructor
    · constructor
      · intro hcb
        have hIi := (PD.I_eq π i (by have := H.hi0; have := K.hi0i; omega) K.hir).not.mp hiI
        push Not at hIi
        obtain ⟨b', hb', hskip'⟩ := hIi
        have hcb' := hskip_imp_central b' hb' hskip'
        obtain ⟨k1, hk1, he1⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨k2, hk2, he2⟩ := List.mem_iff_getElem.mp hb'
        have hkeq := seg_central_unique PD H π hk1 hk2 (he1.symm ▸ hcb) (he2.symm ▸ hcb')
        subst hkeq
        have hbeq : b = b' := he1.symm.trans he2
        rwa [hbeq]
      · exact hskip_imp_central b hb
    · intro hnc j hj1 hji0 g hg hμ
      exact hnc (hlow_imp_central b hb j hj1 hji0 ⟨g, hg, hμ⟩)
  exact ⟨h1, h2, h3, h4⟩

end HiProj

end Sec8a

end TruncData

end Scholz.S58
