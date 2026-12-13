module

public import Mathlib
public import Scholz.S5_8.Sec8a
public import Scholz.S5_8.Sec6c
public import Scholz.S9_12.Input
public import Scholz.S9_12.H30

@[expose] public section

/-!
# 第 8.2 节与第 9 节输入构造：两端区分、远端集合 `Bnd`、`ExPairs`、`Ψ`/`Img` 与 `Sec9Data`

本文件在 `Sec8a` 的高投影 `HiProj` 之上实现正文第 8.2 节及第 9 节入口：
* 固定标记 `i0` 内的中点 `midPos`（层高 `midHt`），定义由 `(a, side)` 决定的行号 `pFromEnd`、
  两侧标记 `sideOf` 与两端 `aOf`/`bOf`；
* 证明 `Rows.card ≤ 1 + 2 * PD.Ends.card`，配合列数界导出第 9 节计数界 `hcount`；
* 定义远端 `IsFar` 与 `far_col_unique`（同一物理端点至多在一列作远端）；
* 证明同一远端 `b`（同侧、两端均非远端）的任意两个中央段具有相同的高投影、层高差小于 `B_{i0}/R12`，
  从而跳过完全相同的高端标记；
* 构造 `ExPairs = ExPairs1 ∪ ExPairs2`（`|ExPairs| ≤ 3 |Ends| < 2^{344} K`）与 `ExRows = ∅`，
  组装 `Sec9Data (Option (Sym2 T.r))`；
* 构造线性映射 `Ψ : (PD.D → ℚ) →ₗ[ℚ] (ℕ → ℚ) × (ℕ → ℚ)` 及其像 `Img`（维数 `≤ 2m + 2^{30} q^3`），
  以及 `Bnd`、`fe`、`colOfB`、`Qv`，验证 `Input912` 中第 8 节与第 9 节的全部性质。
-/

open Finset

namespace Scholz.S58

namespace TruncData

namespace Sec8b

open Scholz.S9_12 HiProj

section Core

variable {T : TruncData} {i0 : ℕ} (PD : PathData T i0) {C : Coords T.val PD.Rr}

/-! ## 一、`pFromEnd`、`sideOf`、`aOf`、`bOf` 与低端标记跳过引理 -/

open Classical in
/-- 位于端点 `u` 与标记 `i0` 之间的全部低端标记 `1..i0-1`。 -/
noncomputable def lowMksBetween (u : PD.Node) (leftSide : Bool) : Finset ℕ :=
  (Icc 1 (i0 - 1)).filter (fun j =>
    if leftSide then PD.pos u ≤ PD.mkL j ∧ PD.mkR j ≤ PD.mkL i0
    else PD.mkR i0 ≤ PD.mkL j ∧ PD.mkR j ≤ PD.pos u)

open Classical in
/-- 由端点 `u` 及其在中点的哪一侧唯一决定的行号 `p`（8.2 节第一段）。 -/
noncomputable def pFromEnd (u : PD.Node) (leftSide : Bool) : ℕ :=
  if h : (lowMksBetween PD u leftSide).Nonempty then
    (lowMksBetween PD u leftSide).min' h - 1
  else i0 - 1

/-- 行 `p` 对应的 `a` 端在中点的哪一侧（`true` 为左，`false` 为右；`p + 1 = i0` 时约定为左）。 -/
def sideOf (p : ℕ) : Bool :=
  if p + 1 < i0 then decide (PD.mkR (p + 1) ≤ PD.mkL i0) else true

/-- 中央段 `ξ` 靠近中点的一端 `a`。 -/
def aOf (p : ℕ) (ξ : PD.Ξ) : PD.Node :=
  if sideOf PD p then PD.xs ξ else PD.xt ξ

/-- 中央段 `ξ` 的另一端 `b`。 -/
def bOf (p : ℕ) (ξ : PD.Ξ) : PD.Node :=
  if sideOf PD p then PD.xt ξ else PD.xs ξ

lemma aOf_mem_Ends (p : ℕ) (ξ : PD.Ξ) : aOf PD p ξ ∈ PD.Ends := by
  unfold aOf; split_ifs
  · exact PD.xs_mem ξ
  · exact PD.xt_mem ξ

lemma bOf_mem_Ends (p : ℕ) (ξ : PD.Ξ) : bOf PD p ξ ∈ PD.Ends := by
  unfold bOf; split_ifs
  · exact PD.xt_mem ξ
  · exact PD.xs_mem ξ

/-- 若中央段 `ξ` 不跳过 `1..p` 且当 `p + 1 < i0` 时跳过 `p + 1`，则 `pFromEnd (aOf p ξ) (sideOf p) = p`。 -/
lemma pFromEnd_eq_of_central (H : Low T C i0) {p : ℕ} (hp : p < i0) {ξ : PD.Ξ}
    (hc : IsCentral PD ξ)
    (hpass : ∀ j, 1 ≤ j → j ≤ p → ¬ ∃ g ∈ PD.slots ξ, j ∈ PD.μ g)
    (hskip : p + 1 < i0 → ∃ g ∈ PD.slots ξ, p + 1 ∈ PD.μ g) :
    pFromEnd PD (aOf PD p ξ) (sideOf PD p) = p := by
  classical
  obtain ⟨hxs_le, hxt_ge⟩ := (isCentral_iff PD H ξ).mp hc
  have hmk_i0 := PD.mk_lt i0
  by_cases hlt : p + 1 < i0
  · have hskip' := (PD.skip_iff ξ (p + 1) (by omega) (by have := H.hi0r; omega)).mpr (hskip hlt)
    by_cases hleft : PD.mkR (p + 1) ≤ PD.mkL i0
    · have hside : sideOf PD p = true := by simp [sideOf, hlt, hleft]
      have ha : aOf PD p ξ = PD.xs ξ := by simp [aOf, hside]
      rw [hside, ha]
      have hmem : p + 1 ∈ lowMksBetween PD (PD.xs ξ) true := by
        simp only [lowMksBetween, Finset.mem_filter, Finset.mem_Icc, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, hskip'.1, hleft⟩
      have hne : (lowMksBetween PD (PD.xs ξ) true).Nonempty := ⟨p + 1, hmem⟩
      unfold pFromEnd; rw [dif_pos hne]
      have hmin_le : (lowMksBetween PD (PD.xs ξ) true).min' hne ≤ p + 1 := Finset.min'_le _ _ hmem
      have hmin_ge : p + 1 ≤ (lowMksBetween PD (PD.xs ξ) true).min' hne := by
        have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        simp only [Finset.mem_Icc, ↓reduceIte] at hm
        by_contra hlt'; push Not at hlt'
        have hsk : ∃ g ∈ PD.slots ξ, (lowMksBetween PD (PD.xs ξ) true).min' hne ∈ PD.μ g :=
          (PD.skip_iff ξ _ hm.1.1 (by have := H.hi0r; omega)).mp ⟨hm.2.1, by omega⟩
        exact hpass _ hm.1.1 (by omega) hsk
      omega
    · have hright : PD.mkR i0 ≤ PD.mkL (p + 1) := by
        rcases PD.mk_disj (p + 1) i0 (by omega) (by have := H.hi0r; omega) H.hi0 H.hi0r (by omega) with h | h
        · exact absurd h hleft
        · exact h
      have hside : sideOf PD p = false := by simp [sideOf, hlt, hleft]
      have ha : aOf PD p ξ = PD.xt ξ := by simp [aOf, hside]
      rw [hside, ha]
      have hmem : p + 1 ∈ lowMksBetween PD (PD.xt ξ) false := by
        simp only [lowMksBetween, Finset.mem_filter, Finset.mem_Icc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, hright, hskip'.2⟩
      have hne : (lowMksBetween PD (PD.xt ξ) false).Nonempty := ⟨p + 1, hmem⟩
      unfold pFromEnd; rw [dif_pos hne]
      have hmin_le : (lowMksBetween PD (PD.xt ξ) false).min' hne ≤ p + 1 := Finset.min'_le _ _ hmem
      have hmin_ge : p + 1 ≤ (lowMksBetween PD (PD.xt ξ) false).min' hne := by
        have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        simp only [Finset.mem_Icc, Bool.false_eq_true, ↓reduceIte] at hm
        by_contra hlt'; push Not at hlt'
        have hsk : ∃ g ∈ PD.slots ξ, (lowMksBetween PD (PD.xt ξ) false).min' hne ∈ PD.μ g :=
          (PD.skip_iff ξ _ hm.1.1 (by have := H.hi0r; omega)).mp ⟨by omega, hm.2.2⟩
        exact hpass _ hm.1.1 (by omega) hsk
      omega
  · have hp_eq : p = i0 - 1 := by omega
    have hside : sideOf PD p = true := by simp [sideOf, hlt]
    have ha : aOf PD p ξ = PD.xs ξ := by simp [aOf, hside]
    rw [hside, ha]
    have hemp : ¬ (lowMksBetween PD (PD.xs ξ) true).Nonempty := by
      rintro ⟨j, hj⟩
      have hm := Finset.mem_filter.mp hj
      simp only [Finset.mem_Icc, ↓reduceIte] at hm
      have hsk : ∃ g ∈ PD.slots ξ, j ∈ PD.μ g :=
        (PD.skip_iff ξ j hm.1.1 (by have := H.hi0r; omega)).mp ⟨hm.2.1, by omega⟩
      exact hpass j hm.1.1 (by omega) hsk
    unfold pFromEnd; rw [dif_neg hemp]; omega

/-- 不依赖 `(25)` 的前缀引理：任何高端截断 `t` 中项 `π` 的任一外出段若跳过低端标记 `j ∈ [1, i0]`，必为中央段。 -/
lemma low_skip_imp_central (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    {t : T.Tr} (ht0 : i0 ≤ T.col t) {π : T.Term} (hπ : π ∈ T.pres t)
    {b : PD.Ξ × PD.Ω} (hb : b ∈ PD.seg π)
    {j : ℕ} (hj1 : 1 ≤ j) (hji0 : j ≤ i0) (hskip : ∃ g ∈ PD.slots b.1, j ∈ PD.μ g) :
    IsCentral PD b.1 := by
  rcases eq_or_lt_of_le hji0 with rfl | hjlt
  · exact hskip
  · obtain ⟨o₁, ho₁s, ho₁t⟩ := PD.Lsrc (PD.xs b.1) (PD.xs_L b.1)
    obtain ⟨o₂, ho₂s, ho₂t⟩ := PD.Lsnk (PD.xt b.1) (PD.xt_L b.1)
    obtain ⟨π', hπ'pres, -, hseg', -⟩ :=
      PD.reattach t ht0 π hπ b hb o₁ o₂ ho₁s ho₁t ho₂s ho₂t
    have hπ'fin : π' ∈ T.pres (T.en T.r) := T.pres_final t hπ'pres
    have hj_not : j ∉ T.I π' := by
      rw [PD.I_eq π' j hj1 (by have := H.hi0r; omega)]
      push Not; exact ⟨(b.1, o₂), by rw [hseg']; exact List.mem_cons_self, hskip⟩
    have hi0_not : i0 ∉ T.I π' := by
      intro hi0I
      have hdown : ∀ d, d ≤ i0 - j → i0 - d ∈ T.I π' := by
        intro d; induction d with
        | zero => intro _; simpa using hi0I
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          exact prefix_step H.hnone H.hB H.hBinj Bd H.hgood
            (j := i0 - (d + 1)) (by omega) (by have := H.hi0r; omega)
            (H.hlow (i0 - (d + 1)) (by omega) (by omega)) hπ'fin
            (by rwa [show i0 - (d + 1) + 1 = i0 - d by omega])
      have := hdown (i0 - j) le_rfl
      rw [show i0 - (i0 - j) = j by omega] at this
      exact hj_not this
    have hI' := (PD.I_eq π' i0 H.hi0 H.hi0r).not.mp hi0_not
    push Not at hI'
    obtain ⟨b', hb', hsk⟩ := hI'
    rw [hseg', List.mem_singleton] at hb'
    rw [hb'] at hsk
    exact hsk

/-- 第 9 节的行数界：所有非零行都由 `(a, side) ∈ PD.Ends × Bool` 经 `pFromEnd` 决定。 -/
theorem rows_card_le (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1))
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2) :
    ((Hset (T.expData C) T.r).image Prod.fst).card ≤ 1 + 2 * PD.Ends.card := by
  classical
  let HsetE := Hset (T.expData C) T.r
  let S_img := insert 0 ((PD.Ends ×ˢ (Finset.univ : Finset Bool)).image (fun x => pFromEnd PD x.1 x.2))
  have hsub : HsetE.image Prod.fst ⊆ S_img := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    rcases Nat.eq_zero_or_pos e.1 with h0 | hp1
    · rw [h0]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      obtain ⟨hpi, hir, hpos⟩ := mem_Hset.mp he
      obtain ⟨hpi0, hi0i⟩ := hrc e he
      have hh : (e.1 = 0 ∧ 0 < C.cz (T.e (T.A (e.2 + 1))) none) ∨
          (1 ≤ e.1 ∧ 0 < C.cz (T.e (T.A (e.2 + 1))) (some (T.B e.1))) := by
        right; refine ⟨hp1, ?_⟩
        rw [← T.expData_h (C := C) hp1 hpi hir]
        exact_mod_cast hpos
      obtain ⟨π, hπnew, hQ⟩ := eq21 H Bd hA1R hA1 hi0i hir hpi0 hh
      have hcol_en : T.col (T.en e.2) = e.2 := T.col_en e.2 hir
      have hπpres : π ∈ T.pres (T.en e.2) := by
        unfold newTerms at hπnew; rw [hcol_en] at hπnew
        rw [if_neg (by omega)] at hπnew
        exact (Finset.mem_sdiff.mp hπnew).1
      have hi0_not : i0 ∉ T.I π := by
        intro hi0I
        have hmem : i0 ∈ T.Qf e.2 π := Finset.mem_filter.mpr ⟨hi0I, H.hi0, hi0i⟩
        rw [hQ, Finset.mem_Icc] at hmem; omega
      have hI0 := (PD.I_eq π i0 H.hi0 H.hi0r).not.mp hi0_not
      push Not at hI0
      obtain ⟨b, hb, hcb⟩ := hI0
      have hpass : ∀ j, 1 ≤ j → j ≤ e.1 → ¬ ∃ g ∈ PD.slots b.1, j ∈ PD.μ g := by
        intro j hj1 hjp
        have hjI : j ∈ T.I π := by
          have : j ∈ T.Qf e.2 π := by rw [hQ]; exact Finset.mem_Icc.mpr ⟨hj1, hjp⟩
          exact (Finset.mem_filter.mp this).1
        exact (PD.I_eq π j hj1 (by omega)).mp hjI b hb
      have hskip : e.1 + 1 < i0 → ∃ g ∈ PD.slots b.1, e.1 + 1 ∈ PD.μ g := by
        intro hlt
        have hnI : e.1 + 1 ∉ T.I π := by
          intro hI
          have : e.1 + 1 ∈ T.Qf e.2 π := Finset.mem_filter.mpr ⟨hI, by omega, by omega⟩
          rw [hQ, Finset.mem_Icc] at this; omega
        have hI' := (PD.I_eq π (e.1 + 1) (by omega) (by omega)).not.mp hnI
        push Not at hI'
        obtain ⟨b', hb', hsk'⟩ := hI'
        have hcb' := low_skip_imp_central PD H Bd (by rw [hcol_en]; exact hi0i) hπpres hb'
          (by omega) (by omega) hsk'
        obtain ⟨k1, hk1, he1⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨k2, hk2, he2⟩ := List.mem_iff_getElem.mp hb'
        have hkeq := seg_central_unique PD H π hk1 hk2 (he1.symm ▸ hcb) (he2.symm ▸ hcb')
        subst hkeq
        have hbeq : b = b' := he1.symm.trans he2
        rwa [hbeq]
      have hp_eq := pFromEnd_eq_of_central PD H hpi0 hcb hpass hskip
      exact Finset.mem_image.mpr ⟨(aOf PD e.1 b.1, sideOf PD e.1),
        Finset.mem_product.mpr ⟨aOf_mem_Ends PD e.1 b.1, Finset.mem_univ _⟩, hp_eq⟩
  calc (HsetE.image Prod.fst).card
      ≤ S_img.card := Finset.card_le_card hsub
    _ ≤ ((PD.Ends ×ˢ (Finset.univ : Finset Bool)).image (fun x => pFromEnd PD x.1 x.2)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (PD.Ends ×ˢ (Finset.univ : Finset Bool)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + 2 * PD.Ends.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring

/-! ## 二、离中点距离、远端唯一性与 `(25)` 中央段刻画 -/

/-- 节点 `u` 离中点的层高距离。 -/
def distMid (u : PD.Node) : ℝ := |(PD.ht u : ℝ) - (PD.midHt : ℝ)|

/-- 节点 `u` 在第 `i` 列是远端（离中点至少 `B_i / R9`）。 -/
def IsFar (i : ℕ) (u : PD.Node) : Prop :=
  (T.val (T.B i) : ℝ) / (PD.R9 : ℝ) ≤ distMid PD u

/-- 同一物理端点至多在一列作远端（不同列的区间 `[B_i / R9, R7 * B_i]` 互不相交）。 -/
lemma far_col_unique {i₁ i₂ : ℕ} (hi₁ : i0 ≤ i₁) (hr₁ : i₁ ≤ T.r)
    (hi₂ : i0 ≤ i₂) (hr₂ : i₂ ≤ T.r) {u : PD.Node}
    (h1a : (T.val (T.B i₁) : ℝ) / (PD.R9 : ℝ) ≤ distMid PD u)
    (h1b : distMid PD u < (PD.R7 : ℝ) * (T.val (T.B i₁) : ℝ))
    (h2a : (T.val (T.B i₂) : ℝ) / (PD.R9 : ℝ) ≤ distMid PD u)
    (h2b : distMid PD u < (PD.R7 : ℝ) * (T.val (T.B i₂) : ℝ)) :
    i₁ = i₂ := by
  by_contra hne
  have hR9pos : (0 : ℝ) < (PD.R9 : ℝ) := by exact_mod_cast (show 0 < PD.R9 by have := PD.hR9_pos; omega)
  have hR7R9 : 10 * (PD.R7 : ℝ) * (PD.R9 : ℝ) < (2 : ℝ) ^ PD.Gstar := by exact_mod_cast PD.hR7_G
  have hR7pos : (0 : ℝ) < (PD.R7 : ℝ) := by exact_mod_cast (show 0 < PD.R7 by have := PD.hR7_pos; omega)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hstep : (2 : ℝ) ^ PD.Gstar * (T.val (T.B i₁) : ℝ) ≤ (T.val (T.B i₂) : ℝ) := by
      exact_mod_cast B_step_of_lt PD hi₁ hlt hr₂
    have hB1 : (0 : ℝ) < (T.val (T.B i₁) : ℝ) := by exact_mod_cast B_pos_high PD hi₁ hr₁
    have hlt' : (T.val (T.B i₂) : ℝ) / (PD.R9 : ℝ) < (PD.R7 : ℝ) * (T.val (T.B i₁) : ℝ) :=
      lt_of_le_of_lt h2a h1b
    rw [div_lt_iff₀ hR9pos] at hlt'
    have h1 : (PD.R7 : ℝ) * (PD.R9 : ℝ) < (2 : ℝ) ^ PD.Gstar := by nlinarith
    have h2 : (PD.R7 : ℝ) * (PD.R9 : ℝ) * (T.val (T.B i₁) : ℝ) <
        (2 : ℝ) ^ PD.Gstar * (T.val (T.B i₁) : ℝ) := mul_lt_mul_of_pos_right h1 hB1
    linarith
  · have hstep : (2 : ℝ) ^ PD.Gstar * (T.val (T.B i₂) : ℝ) ≤ (T.val (T.B i₁) : ℝ) := by
      exact_mod_cast B_step_of_lt PD hi₂ hlt hr₁
    have hB2 : (0 : ℝ) < (T.val (T.B i₂) : ℝ) := by exact_mod_cast B_pos_high PD hi₂ hr₂
    have hlt' : (T.val (T.B i₁) : ℝ) / (PD.R9 : ℝ) < (PD.R7 : ℝ) * (T.val (T.B i₂) : ℝ) :=
      lt_of_le_of_lt h1a h2b
    rw [div_lt_iff₀ hR9pos] at hlt'
    have h1 : (PD.R7 : ℝ) * (PD.R9 : ℝ) < (2 : ℝ) ^ PD.Gstar := by nlinarith
    have h2 : (PD.R7 : ℝ) * (PD.R9 : ℝ) * (T.val (T.B i₂) : ℝ) <
        (2 : ℝ) ^ PD.Gstar * (T.val (T.B i₂) : ℝ) := mul_lt_mul_of_pos_right h1 hB2
    linarith

/-- 中央段两端的层距分解：`distMid (xs ξ) + distMid (xt ξ) = ht (xt ξ) - ht (xs ξ)`。 -/
lemma central_distMid_add (H : Low T C i0) {ξ : PD.Ξ} (hc : IsCentral PD ξ) :
    distMid PD (PD.xs ξ) + distMid PD (PD.xt ξ) = (PD.ht (PD.xt ξ) - PD.ht (PD.xs ξ) : ℝ) := by
  obtain ⟨h1, h2⟩ := (isCentral_iff PD H ξ).mp hc
  have hmid := PD.mid_in
  have hbet := PD.midHt_between (PD.xs ξ) (PD.xt ξ) (by omega) (by omega)
  have hle1 : (PD.ht (PD.xs ξ) : ℝ) ≤ (PD.midHt : ℝ) := by exact_mod_cast hbet.1
  have hle2 : (PD.midHt : ℝ) ≤ (PD.ht (PD.xt ξ) : ℝ) := by exact_mod_cast hbet.2
  unfold distMid
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- `ξ` 是第 `i` 列某个截断的 `(25)` 中实现行 `p` 的中央段。 -/
def IsCentralFor (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) (p i : ℕ) (ξ : PD.Ξ) : Prop :=
  ∃ t : T.Tr, T.col t = i ∧ ∃ π ∈ (colFlow C i0 i hi02 t).T,
    T.qL i0 π = p ∧ (∃ b ∈ PD.seg π, b.1 = ξ) ∧ IsCentral PD ξ

/-- 若 `(p, i) ∈ Hset` 且 `1 ≤ p < i0`、`(0, i) ∉ Hset`，则存在实现 `(p, i)` 的中央段。 -/
lemma exists_centralFor (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {p i : ℕ} (hp1 : 1 ≤ p) (hpi0 : p < i0) (K : ColHyp C i0 i)
    (hpos : 0 < C.cz (T.e (T.A (i + 1))) (some (T.B p))) :
    ∃ ξ : PD.Ξ, IsCentralFor PD C hi02 p i ξ := by
  classical
  have hcol_en : T.col (T.en i) = i := T.col_en i K.hir
  have hFpos := colFlow_pos (C := C) (i := i) H Bd hA1R hA1 hi02 (T.en i)
  have hFbal := colFlow_balanced (C := C) H K Bd hA1R hA1 hi02 hcol_en
  let s : Fin (i0 - 1) := ⟨p - 1, by omega⟩
  have hs_pos : 0 < (colFlow C i0 i hi02 (T.en i)).h s := by
    show (0 : ℝ) < (C.cz (T.e (T.U (T.en i)) - T.e (T.B i)) (some (T.B (s.1 + 1))) : ℝ)
    rw [T.U_en i K.hir, C.cz_sub, show s.1 + 1 = p by dsimp only [s]; omega]
    have hBp : some (T.B p) ∈ C.Bs := H.hB p hp1 (by have := H.hi0r; omega)
    have hBi : some (T.B i) ∈ C.Bs := H.hB i (by have := H.hi0; have := K.hi0i; omega) K.hir
    have hne : some (T.B i) ≠ some (T.B p) := fun h => by
      have := H.hBinj i p (by have := H.hi0; have := K.hi0i; omega) K.hir
        hp1 (by have := H.hi0r; omega) (Option.some_injective _ h)
      have := K.hi0i; omega
    rw [show T.e (T.B i) = Pi.single (some (T.B i)) 1 from rfl, C.cz_unit hBi hBp, if_neg hne, sub_zero]
    exact_mod_cast hpos
  obtain ⟨π, hπ, hp_eq⟩ := FlowData.exists_term_of_h_pos hFpos hFbal hs_pos
  have hprops := HP.term_exc_props H Bd hA1R hA1 K hi02 hcol_en hπ
  obtain ⟨b, hb, hcb⟩ := hprops.2.2.1
  -- 证 T.qL i0 π = p
  have hqL : T.qL i0 π = p := by
    obtain ⟨hπnew, hb0, hiI⟩ := Finset.mem_filter.mp hπ
    have hπfin := newTerms_final hπnew
    have hsurv := survivors H K Bd hA1R hA1 hcol_en hπnew hb0 hiI
    have hq1 : 1 ≤ T.qL i0 π := (mem_I_iff_le_qL H Bd hπfin le_rfl hsurv.1).mp hsurv.2.1
    have hqi0 : T.qL i0 π < i0 := by
      have : T.qL i0 π ≤ (Icc 1 (i0 - 1)).card := by
        apply Finset.card_le_card; intro j hj
        have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_Icc]; omega
      simp at this; omega
    have hval := congrArg Fin.val hp_eq
    change min (T.qL i0 π - 1) (i0 - 2) = p - 1 at hval
    omega
  exact ⟨b.1, T.en i, hcol_en, π, hπ, hqL, ⟨b, hb, rfl⟩, hcb⟩

/-- `IsCentralFor` 中央段的全部核心性质。 -/
lemma centralFor_props (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {p i : ℕ} (hpi0 : p < i0) (K : ColHyp C i0 i) {ξ : PD.Ξ}
    (hcf : IsCentralFor PD C hi02 p i ξ) :
    PD.excCol ξ = i ∧
    (∀ k, k ≠ i → HP.pr (toQ (PD.dx ξ)) k = 0) ∧
    1 ≤ HP.pr (toQ (PD.dx ξ)) i ∧
    (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) < (PD.ht (PD.xt ξ) - PD.ht (PD.xs ξ) : ℝ) ∧
    (PD.ht (PD.xt ξ) - PD.ht (PD.xs ξ) : ℝ) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) ∧
    distMid PD (PD.xs ξ) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) ∧
    distMid PD (PD.xt ξ) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) ∧
    (IsFar PD i (aOf PD p ξ) ∨ IsFar PD i (bOf PD p ξ)) ∧
    pFromEnd PD (aOf PD p ξ) (sideOf PD p) = p ∧
    (∀ j, 1 ≤ j → j < i0 → ((∃ g ∈ PD.slots ξ, j ∈ PD.μ g) ↔ p < j)) ∧
    (∃ g ∈ PD.slots ξ, i ∈ PD.μ g) ∧
    (∀ j, i < j → j ≤ T.r → ¬ ∃ g ∈ PD.slots ξ, j ∈ PD.μ g) := by
  obtain ⟨t, ht, π, hπ, hqL, ⟨b, hb, rfl⟩, hcb⟩ := hcf
  have hprops := HP.term_exc_props H Bd hA1R hA1 K hi02 ht hπ
  obtain ⟨hexc, hpr_ne, hpr_ge1, hΔ_lo, hΔ_hi⟩ := hprops.2.1 b hb
  obtain ⟨hπnew, _, _⟩ := Finset.mem_filter.mp hπ
  have hπpres : π ∈ T.pres t := by
    unfold newTerms at hπnew; rw [ht] at hπnew
    have hi1 : 1 ≤ i := by have := H.hi0; have := K.hi0i; omega
    rw [if_neg (by omega)] at hπnew
    exact (Finset.mem_sdiff.mp hπnew).1
  have hπfin : π ∈ T.pres (T.en T.r) := T.pres_final t hπpres
  have hadd := central_distMid_add PD H hcb
  have hnn1 : 0 ≤ distMid PD (PD.xs b.1) := abs_nonneg _
  have hnn2 : 0 ≤ distMid PD (PD.xt b.1) := abs_nonneg _
  have hd_xs : distMid PD (PD.xs b.1) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) := by linarith
  have hd_xt : distMid PD (PD.xt b.1) < (PD.R7 : ℝ) * (T.val (T.B i) : ℝ) := by linarith
  have hfar : IsFar PD i (aOf PD p b.1) ∨ IsFar PD i (bOf PD p b.1) := by
    have hR7R9 : 10 * (PD.R7 : ℝ) < (PD.R9 : ℝ) := by exact_mod_cast PD.hR7_R9
    have hR7pos : (0 : ℝ) < (PD.R7 : ℝ) := by exact_mod_cast (show 0 < PD.R7 by have := PD.hR7_pos; omega)
    have hR9pos : (0 : ℝ) < (PD.R9 : ℝ) := by exact_mod_cast (show 0 < PD.R9 by have := PD.hR9_pos; omega)
    have hBi : (0 : ℝ) < (T.val (T.B i) : ℝ) := by exact_mod_cast B_pos_high PD K.hi0i K.hir
    have h2 : 2 * ((T.val (T.B i) : ℝ) / (PD.R9 : ℝ)) < (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) := by
      rw [mul_div_assoc', div_lt_div_iff₀ hR9pos hR7pos]; nlinarith
    have hor : IsFar PD i (PD.xs b.1) ∨ IsFar PD i (PD.xt b.1) := by
      unfold IsFar; by_contra h; push Not at h; linarith
    unfold aOf bOf; split_ifs
    · exact hor
    · exact hor.symm
  have hlow_skip : ∀ j, 1 ≤ j → j < i0 → ((∃ g ∈ PD.slots b.1, j ∈ PD.μ g) ↔ p < j) := by
    intro j hj1 hji0
    have hmemI := mem_I_iff_le_qL H Bd hπfin hj1 hji0
    rw [hqL] at hmemI
    constructor
    · intro hsk
      by_contra hle; push Not at hle
      exact (PD.I_eq π j hj1 (by have := H.hi0r; omega)).mp (hmemI.mpr hle) b hb hsk
    · intro hgt
      have hnotI : j ∉ T.I π := fun h => by have := hmemI.mp h; omega
      have hI' := (PD.I_eq π j hj1 (by have := H.hi0r; omega)).not.mp hnotI
      push Not at hI'
      obtain ⟨b', hb', hsk'⟩ := hI'
      have hcb' : IsCentral PD b'.1 := by
        by_contra hnc
        obtain ⟨g, hg, hμ⟩ := hsk'
        exact (hprops.2.2.2 b' hb').2 hnc j hj1 (by omega) g hg hμ
      obtain ⟨k1, hk1, he1⟩ := List.mem_iff_getElem.mp hb
      obtain ⟨k2, hk2, he2⟩ := List.mem_iff_getElem.mp hb'
      have hkeq := seg_central_unique PD H π hk1 hk2 (he1.symm ▸ hcb) (he2.symm ▸ hcb')
      subst hkeq
      have hbeq : b = b' := he1.symm.trans he2
      rwa [hbeq]
  have hp_eq : pFromEnd PD (aOf PD p b.1) (sideOf PD p) = p :=
    pFromEnd_eq_of_central PD H hpi0 hcb
      (fun j hj1 hjp => by rw [hlow_skip j hj1 (by omega)]; omega)
      (fun hlt => (hlow_skip (p + 1) (by omega) hlt).mpr (by omega))
  have hskip_i : ∃ g ∈ PD.slots b.1, i ∈ PD.μ g := (hprops.2.2.2 b hb).1.mp hcb
  have hno_later : ∀ j, i < j → j ≤ T.r → ¬ ∃ g ∈ PD.slots b.1, j ∈ PD.μ g := by
    intro j hji hjr
    have hjI : j ∈ T.I π := T.pass_later t π hπpres j (by rw [ht]; exact hji) hjr
    exact (PD.I_eq π j (by have := H.hi0; have := K.hi0i; omega) hjr).mp hjI b hb
  exact ⟨hexc, hpr_ne, hpr_ge1, hΔ_lo, hΔ_hi, hd_xs, hd_xt, hfar, hp_eq, hlow_skip, hskip_i, hno_later⟩

/-! ## 三、固定远端 `b` 时的比较引理（8.2 节第三段） -/

/-- 同一列 `i`、同侧、同一远端 `b` 且两端 `a₁, a₂` 均非远端时，两中央段高投影相同、
    `a₁, a₂` 层高差小于 `B_{i0} / R12`，且跳过完全相同的高端标记。 -/
lemma same_b_same_hi (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {p₁ p₂ i : ℕ} (hp₁ : p₁ < i0) (hp₂ : p₂ < i0) (K : ColHyp C i0 i)
    {ξ₁ ξ₂ : PD.Ξ} (h1 : IsCentralFor PD C hi02 p₁ i ξ₁) (h2 : IsCentralFor PD C hi02 p₂ i ξ₂)
    (hside : sideOf PD p₁ = sideOf PD p₂)
    (hb : bOf PD p₁ ξ₁ = bOf PD p₂ ξ₂)
    (ha₁ : ¬ IsFar PD i (aOf PD p₁ ξ₁)) (ha₂ : ¬ IsFar PD i (aOf PD p₂ ξ₂)) :
    HP.pr (toQ (PD.dx ξ₁)) = HP.pr (toQ (PD.dx ξ₂)) ∧
    |(PD.ht (aOf PD p₁ ξ₁) : ℝ) - (PD.ht (aOf PD p₂ ξ₂) : ℝ)| < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) ∧
    (∀ j, i0 ≤ j → j ≤ T.r →
      ((∃ g ∈ PD.slots ξ₁, j ∈ PD.μ g) ↔ (∃ g ∈ PD.slots ξ₂, j ∈ PD.μ g))) := by
  have hp1 := centralFor_props PD HP H Bd hA1R hA1 hi02 hp₁ K h1
  have hp2 := centralFor_props PD HP H Bd hA1R hA1 hi02 hp₂ K h2
  have hdx1 := HP.dx_props H Bd hA1R hA1 ξ₁
  have hdx2 := HP.dx_props H Bd hA1R hA1 ξ₂
  -- 设 w = hZ (aOf p₁ ξ₁) - hZ (aOf p₂ ξ₂)
  set a₁ := aOf PD p₁ ξ₁
  set a₂ := aOf PD p₂ ξ₂
  let w : ZV T.σ := PD.hZ a₁ - PD.hZ a₂
  have hw_rel : (w = (PD.hZ (PD.xt ξ₂) - PD.hZ (PD.xs ξ₂)) - (PD.hZ (PD.xt ξ₁) - PD.hZ (PD.xs ξ₁))) ∨
      (w = (PD.hZ (PD.xt ξ₁) - PD.hZ (PD.xs ξ₁)) - (PD.hZ (PD.xt ξ₂) - PD.hZ (PD.xs ξ₂))) := by
    cases hs1 : sideOf PD p₁
    · have hs2 : sideOf PD p₂ = false := hside.symm.trans hs1
      have ha1e : a₁ = PD.xt ξ₁ := by simp [a₁, aOf, hs1]
      have ha2e : a₂ = PD.xt ξ₂ := by simp [a₂, aOf, hs2]
      have hbe : PD.xs ξ₁ = PD.xs ξ₂ := by simpa [bOf, hs1, hs2] using hb
      right; simp only [w, ha1e, ha2e, hbe]; abel
    · have hs2 : sideOf PD p₂ = true := hside.symm.trans hs1
      have ha1e : a₁ = PD.xs ξ₁ := by simp [a₁, aOf, hs1]
      have ha2e : a₂ = PD.xs ξ₂ := by simp [a₂, aOf, hs2]
      have hbe : PD.xt ξ₁ = PD.xt ξ₂ := by simpa [bOf, hs1, hs2] using hb
      left; simp only [w, ha1e, ha2e, hbe]; abel
  have hw_Vhi : toQ w ∈ HP.Vhi := by
    rcases hw_rel with heq | heq <;> rw [heq, toQ_sub]
    · exact Submodule.sub_mem _ hdx2.2.1 hdx1.2.1
    · exact Submodule.sub_mem _ hdx1.2.1 hdx2.2.1
  have hw_bd : ∀ o, |w o| ≤ 4 * (PD.Rc : ℤ) := by
    intro o; simp only [w, Pi.sub_apply]
    have c1 := PD.hZ_coef a₁ o
    have c2 := PD.hZ_coef a₂ o
    have htri := abs_sub (PD.hZ a₁ o) (PD.hZ a₂ o)
    have hRc0 : (0 : ℤ) ≤ PD.Rc := Int.natCast_nonneg _
    linarith
  have hw_pr_ne : ∀ k, k ≠ i → HP.pr (toQ w) k = 0 := by
    intro k hki
    rcases hw_rel with heq | heq <;> rw [heq, toQ_sub, map_sub, Pi.sub_apply,
      ← hdx1.2.2.1, ← hdx2.2.2.1, hp1.2.1 k hki, hp2.2.1 k hki, sub_self]
  have hw_ev : evZ T.val w = PD.ht a₁ - PD.ht a₂ := by
    simp only [w, evZ_sub, PD.hZ_val]
  have hw_abs : |(evZ T.val w : ℝ)| < (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) := by
    rw [hw_ev]
    unfold IsFar distMid at ha₁ ha₂
    push Not at ha₁ ha₂
    have hR7R9 : 10 * (PD.R7 : ℝ) < (PD.R9 : ℝ) := by exact_mod_cast PD.hR7_R9
    have hR7pos : (0 : ℝ) < (PD.R7 : ℝ) := by exact_mod_cast (show 0 < PD.R7 by have := PD.hR7_pos; omega)
    have hR9pos : (0 : ℝ) < (PD.R9 : ℝ) := by exact_mod_cast (show 0 < PD.R9 by have := PD.hR9_pos; omega)
    have hBi : (0 : ℝ) < (T.val (T.B i) : ℝ) := by exact_mod_cast B_pos_high PD K.hi0i K.hir
    have htri : |(PD.ht a₁ : ℝ) - (PD.ht a₂ : ℝ)| ≤
        |(PD.ht a₁ : ℝ) - (PD.midHt : ℝ)| + |(PD.ht a₂ : ℝ) - (PD.midHt : ℝ)| := by
      have : (PD.ht a₁ : ℝ) - (PD.ht a₂ : ℝ) =
          ((PD.ht a₁ : ℝ) - (PD.midHt : ℝ)) - ((PD.ht a₂ : ℝ) - (PD.midHt : ℝ)) := by ring
      rw [this]; exact abs_sub _ _
    have h2 : 2 * ((T.val (T.B i) : ℝ) / (PD.R9 : ℝ)) < (T.val (T.B i) : ℝ) / (PD.R7 : ℝ) := by
      rw [mul_div_assoc', div_lt_div_iff₀ hR9pos hR7pos]; nlinarith
    push_cast; linarith
  have hw_pr_i : HP.pr (toQ w) i = 0 := by
    by_contra hnz
    have hsc := HP.scale_nonzero w hw_Vhi hw_bd i K.hi0i K.hir hnz (fun j hji _ => hw_pr_ne j (by omega))
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · have hlt := hsc.2 hneg
      rw [neg_div] at hlt
      have habs : -(evZ T.val w : ℝ) ≤ |(evZ T.val w : ℝ)| := neg_le_abs _
      linarith
    · have hgt := (hsc.1 hpos).1
      have habs : (evZ T.val w : ℝ) ≤ |(evZ T.val w : ℝ)| := le_abs_self _
      linarith
  have hw_pr_all : ∀ j, i0 ≤ j → j ≤ T.r → HP.pr (toQ w) j = 0 := by
    intro j _ _
    by_cases hji : j = i
    · rw [hji]; exact hw_pr_i
    · exact hw_pr_ne j hji
  -- 结论 1：高投影相同
  have hpr_eq : HP.pr (toQ (PD.dx ξ₁)) = HP.pr (toQ (PD.dx ξ₂)) := by
    funext k
    by_cases hk : k = i
    · subst hk
      rcases hw_rel with heq | heq
      · have h0 := hw_pr_i; rw [heq, toQ_sub, map_sub, Pi.sub_apply, ← hdx1.2.2.1, ← hdx2.2.2.1] at h0
        linarith
      · have h0 := hw_pr_i; rw [heq, toQ_sub, map_sub, Pi.sub_apply, ← hdx1.2.2.1, ← hdx2.2.2.1] at h0
        linarith
    · rw [hp1.2.1 k hk, hp2.2.1 k hk]
  -- 结论 2：|ht a₁ - ht a₂| < B_{i0} / R12
  have hht_lt : |(PD.ht a₁ : ℝ) - (PD.ht a₂ : ℝ)| < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) := by
    have h0 := HP.eq28_B12 hw_Vhi hw_bd hw_pr_all
    rw [hw_ev] at h0
    push_cast at h0
    exact h0
  -- 结论 3：跳过完全相同的高端标记
  have hhi_same : ∀ j, i0 ≤ j → j ≤ T.r →
      ((∃ g ∈ PD.slots ξ₁, j ∈ PD.μ g) ↔ (∃ g ∈ PD.slots ξ₂, j ∈ PD.μ g)) := by
    intro j hj0 hjr
    rcases eq_or_lt_of_le hj0 with rfl | hjgt
    · obtain ⟨_, _, _, _, _, _, hcb1⟩ := h1
      obtain ⟨_, _, _, _, _, _, hcb2⟩ := h2
      exact ⟨fun _ => hcb2, fun _ => hcb1⟩
    · rw [← PD.skip_iff ξ₁ j (by have := H.hi0; omega) hjr,
          ← PD.skip_iff ξ₂ j (by have := H.hi0; omega) hjr]
      -- 若一边跳过 j 而另一边不跳，则 a₁ 与 a₂ 跨过整段 [mkL j, mkR j]，矛盾
      have hno_cross : ∀ u v : PD.Node, PD.pos u ≤ PD.mkL j → PD.mkR j ≤ PD.pos v →
          ¬ |(PD.ht u : ℝ) - (PD.ht v : ℝ)| < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) := by
        intro u v hu hv hlt
        have hsp : (T.val (T.B i0) : ℝ) ≤ 2 * ((PD.ht v : ℝ) - (PD.ht u : ℝ)) + 2 := by
          exact_mod_cast PD.hiMk_span j hjgt hjr u v hu hv
        have hBi0_ge : (16 : ℝ) < (T.val (T.B i0) : ℝ) := by
          have hG : 16 < (2 : ℤ) ^ PD.Gstar := by
            have h1' : (1 : ℤ) ≤ PD.R6 := by exact_mod_cast PD.hR6_pos
            have h2' : (16 : ℤ) ≤ PD.R12 := by exact_mod_cast PD.hR12_pos
            have h3' : (PD.R6 : ℤ) * (PD.R12 : ℤ) < (2 : ℤ) ^ PD.Gstar := by exact_mod_cast PD.hR6_G
            nlinarith
          have hA := PD.hAi0_pos
          have hB := PD.hBi0_ge
          have : (16 : ℤ) < T.val (T.B i0) := by nlinarith
          exact_mod_cast this
        have hR12 : (16 : ℝ) ≤ (PD.R12 : ℝ) := by exact_mod_cast PD.hR12_pos
        have hle_abs : (PD.ht v : ℝ) - (PD.ht u : ℝ) ≤ |(PD.ht u : ℝ) - (PD.ht v : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hdiv : (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) ≤ (T.val (T.B i0) : ℝ) / 16 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hR12
        linarith
      have hht_lt' : |(PD.ht a₂ : ℝ) - (PD.ht a₁ : ℝ)| < (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) := by
        rwa [abs_sub_comm]
      cases hs1 : sideOf PD p₁
      · have hs2 : sideOf PD p₂ = false := hside.symm.trans hs1
        have ha1e : a₁ = PD.xt ξ₁ := by simp [a₁, aOf, hs1]
        have ha2e : a₂ = PD.xt ξ₂ := by simp [a₂, aOf, hs2]
        have hbe : PD.xs ξ₁ = PD.xs ξ₂ := by simpa [bOf, hs1, hs2] using hb
        rw [hbe]
        constructor
        · rintro ⟨hx, ht1⟩; refine ⟨hx, ?_⟩
          by_contra hnot; push Not at hnot
          have hle : PD.pos (PD.xt ξ₂) ≤ PD.mkL j := by
            by_contra hgt; push Not at hgt
            exact PD.xt_out ξ₂ j ⟨hgt, hnot⟩
          exact hno_cross (PD.xt ξ₂) (PD.xt ξ₁) hle ht1 (by rw [← ha1e, ← ha2e]; exact hht_lt')
        · rintro ⟨hx, ht2⟩; refine ⟨hx, ?_⟩
          by_contra hnot; push Not at hnot
          have hle : PD.pos (PD.xt ξ₁) ≤ PD.mkL j := by
            by_contra hgt; push Not at hgt
            exact PD.xt_out ξ₁ j ⟨hgt, hnot⟩
          exact hno_cross (PD.xt ξ₁) (PD.xt ξ₂) hle ht2 (by rw [← ha1e, ← ha2e]; exact hht_lt)
      · have hs2 : sideOf PD p₂ = true := hside.symm.trans hs1
        have ha1e : a₁ = PD.xs ξ₁ := by simp [a₁, aOf, hs1]
        have ha2e : a₂ = PD.xs ξ₂ := by simp [a₂, aOf, hs2]
        have hbe : PD.xt ξ₁ = PD.xt ξ₂ := by simpa [bOf, hs1, hs2] using hb
        rw [hbe]
        constructor
        · rintro ⟨hs1', ht⟩; refine ⟨?_, ht⟩
          by_contra hnot; push Not at hnot
          have hge : PD.mkR j ≤ PD.pos (PD.xs ξ₂) := by
            by_contra hlt'; push Not at hlt'
            exact PD.xs_out ξ₂ j ⟨hnot, hlt'⟩
          exact hno_cross (PD.xs ξ₁) (PD.xs ξ₂) hs1' hge (by rw [← ha1e, ← ha2e]; exact hht_lt)
        · rintro ⟨hs2', ht⟩; refine ⟨?_, ht⟩
          by_contra hnot; push Not at hnot
          have hge : PD.mkR j ≤ PD.pos (PD.xs ξ₁) := by
            by_contra hlt'; push Not at hlt'
            exact PD.xs_out ξ₁ j ⟨hnot, hlt'⟩
          exact hno_cross (PD.xs ξ₂) (PD.xs ξ₁) hs2' hge (by rw [← ha1e, ← ha2e]; exact hht_lt')
  exact ⟨hpr_eq, hht_lt, hhi_same⟩

/-! ## 四、8.2 节例外对 `ExPairs` 与第 9 节输入 `Sec9Data` -/

open Classical in
/-- 第一类例外对：存在 `a` 为远端的中央段。 -/
noncomputable def ExPairs1 (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) : Finset (ℕ × ℕ) :=
  (Hset (T.expData C) T.r).filter (fun e =>
    1 ≤ e.1 ∧ e.1 < i0 ∧ (0, e.2) ∉ Hset (T.expData C) T.r ∧
    ∃ ξ : PD.Ξ, IsCentralFor PD C hi02 e.1 e.2 ξ ∧ IsFar PD e.2 (aOf PD e.1 ξ))

open Classical in
/-- 第二类例外对：不在 `ExPairs1` 中、`a` 在出口侧（`sideOf = false`）且存在末槽不在 `𝒟` 的中央段。 -/
noncomputable def ExPairs2 (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) : Finset (ℕ × ℕ) :=
  (Hset (T.expData C) T.r).filter (fun e =>
    1 ≤ e.1 ∧ e.1 < i0 ∧ (0, e.2) ∉ Hset (T.expData C) T.r ∧
    e ∉ ExPairs1 PD C hi02 ∧ sideOf PD e.1 = false ∧
    ∃ ξ : PD.Ξ, IsCentralFor PD C hi02 e.1 e.2 ξ ∧ PD.last ξ ∉ PD.D)

open Classical in
/-- 8.2 节略去的全部二元对。 -/
noncomputable def ExPairs (C : Coords T.val PD.Rr) (hi02 : 2 ≤ i0) : Finset (ℕ × ℕ) :=
  ExPairs1 PD C hi02 ∪ ExPairs2 PD C hi02

lemma card_ExPairs1_le (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    (ExPairs1 PD C hi02).card ≤ 2 * PD.Ends.card := by
  classical
  let pick : ℕ × ℕ → PD.Node × Bool := fun e =>
    if h : ∃ ξ : PD.Ξ, IsCentralFor PD C hi02 e.1 e.2 ξ ∧ IsFar PD e.2 (aOf PD e.1 ξ) then
      (aOf PD e.1 h.choose, sideOf PD e.1)
    else (PD.src, true)
  have hmaps : ∀ e ∈ ExPairs1 PD C hi02, pick e ∈ PD.Ends ×ˢ (Finset.univ : Finset Bool) := by
    intro e he
    have hex := (Finset.mem_filter.mp he).2.2.2.2
    simp only [pick, dif_pos hex, Finset.mem_product, Finset.mem_univ, and_true]
    exact aOf_mem_Ends PD e.1 hex.choose
  have hinj : Set.InjOn pick (ExPairs1 PD C hi02 : Set (ℕ × ℕ)) := by
    intro e₁ he₁ e₂ he₂ heq
    have hf₁ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
    have hf₂ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
    have hex₁ := hf₁.2.2.2.2
    have hex₂ := hf₂.2.2.2.2
    set ξ₁ := hex₁.choose
    set ξ₂ := hex₂.choose
    simp only [pick, dif_pos hex₁, dif_pos hex₂, Prod.mk.injEq] at heq
    obtain ⟨h1a, h1b⟩ := hrc e₁ hf₁.1
    obtain ⟨h2a, h2b⟩ := hrc e₂ hf₂.1
    have hr₁ := (mem_Hset.mp hf₁.1).2.1
    have hr₂ := (mem_Hset.mp hf₂.1).2.1
    have K₁ := hColHyp e₁.2 h1b hr₁ hf₁.2.2.2.1
    have K₂ := hColHyp e₂.2 h2b hr₂ hf₂.2.2.2.1
    have hp₁ := centralFor_props PD HP H Bd hA1R hA1 hi02 h1a K₁ hex₁.choose_spec.1
    have hp₂ := centralFor_props PD HP H Bd hA1R hA1 hi02 h2a K₂ hex₂.choose_spec.1
    have hp_eq : e₁.1 = e₂.1 := by
      rw [← hp₁.2.2.2.2.2.2.2.2.1, ← hp₂.2.2.2.2.2.2.2.2.1, heq.1, heq.2]
    have ha1_lt : distMid PD (aOf PD e₁.1 ξ₁) < (PD.R7 : ℝ) * (T.val (T.B e₁.2) : ℝ) := by
      unfold aOf; split_ifs
      · exact hp₁.2.2.2.2.2.1
      · exact hp₁.2.2.2.2.2.2.1
    have ha2_lt : distMid PD (aOf PD e₂.1 ξ₂) < (PD.R7 : ℝ) * (T.val (T.B e₂.2) : ℝ) := by
      unfold aOf; split_ifs
      · exact hp₂.2.2.2.2.2.1
      · exact hp₂.2.2.2.2.2.2.1
    have hi_eq : e₁.2 = e₂.2 :=
      far_col_unique PD h1b hr₁ h2b hr₂ hex₁.choose_spec.2 ha1_lt
        (heq.1 ▸ hex₂.choose_spec.2) (heq.1 ▸ ha2_lt)
    exact Prod.ext hp_eq hi_eq
  calc (ExPairs1 PD C hi02).card
      ≤ (PD.Ends ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card_of_injOn pick (fun e he => Finset.mem_coe.mpr (hmaps e (Finset.mem_coe.mp he))) hinj
    _ = 2 * PD.Ends.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring

lemma card_ExPairs2_le (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    (ExPairs2 PD C hi02).card ≤ PD.Ends.card := by
  classical
  let pick : ℕ × ℕ → PD.Node := fun e =>
    if h : ∃ ξ : PD.Ξ, IsCentralFor PD C hi02 e.1 e.2 ξ ∧ PD.last ξ ∉ PD.D then
      bOf PD e.1 h.choose
    else PD.src
  have hmaps : ∀ e ∈ ExPairs2 PD C hi02, pick e ∈ PD.Ends := by
    intro e he
    have hex := (Finset.mem_filter.mp he).2.2.2.2.2.2
    simp only [pick, dif_pos hex]
    exact bOf_mem_Ends PD e.1 hex.choose
  have hinj : Set.InjOn pick (ExPairs2 PD C hi02 : Set (ℕ × ℕ)) := by
    intro e₁ he₁ e₂ he₂ heq
    have hf₁ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
    have hf₂ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
    have hnot1₁ := hf₁.2.2.2.2.1
    have hnot1₂ := hf₂.2.2.2.2.1
    have hs₁ := hf₁.2.2.2.2.2.1
    have hs₂ := hf₂.2.2.2.2.2.1
    have hex₁ := hf₁.2.2.2.2.2.2
    have hex₂ := hf₂.2.2.2.2.2.2
    simp only [pick, dif_pos hex₁, dif_pos hex₂] at heq
    obtain ⟨h1a, h1b⟩ := hrc e₁ hf₁.1
    obtain ⟨h2a, h2b⟩ := hrc e₂ hf₂.1
    have hr₁ := (mem_Hset.mp hf₁.1).2.1
    have hr₂ := (mem_Hset.mp hf₂.1).2.1
    have K₁ := hColHyp e₁.2 h1b hr₁ hf₁.2.2.2.1
    have K₂ := hColHyp e₂.2 h2b hr₂ hf₂.2.2.2.1
    have hp₁ := centralFor_props PD HP H Bd hA1R hA1 hi02 h1a K₁ hex₁.choose_spec.1
    have hp₂ := centralFor_props PD HP H Bd hA1R hA1 hi02 h2a K₂ hex₂.choose_spec.1
    have hna₁ : ¬ IsFar PD e₁.2 (aOf PD e₁.1 hex₁.choose) := fun hfar =>
      hnot1₁ (Finset.mem_filter.mpr ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1, hf₁.2.2.2.1,
        ⟨hex₁.choose, hex₁.choose_spec.1, hfar⟩⟩)
    have hna₂ : ¬ IsFar PD e₂.2 (aOf PD e₂.1 hex₂.choose) := fun hfar =>
      hnot1₂ (Finset.mem_filter.mpr ⟨hf₂.1, hf₂.2.1, hf₂.2.2.1, hf₂.2.2.2.1,
        ⟨hex₂.choose, hex₂.choose_spec.1, hfar⟩⟩)
    have hfb₁ : IsFar PD e₁.2 (bOf PD e₁.1 hex₁.choose) := hp₁.2.2.2.2.2.2.2.1.resolve_left hna₁
    have hfb₂ : IsFar PD e₂.2 (bOf PD e₂.1 hex₂.choose) := hp₂.2.2.2.2.2.2.2.1.resolve_left hna₂
    have hb1_lt : distMid PD (bOf PD e₁.1 hex₁.choose) < (PD.R7 : ℝ) * (T.val (T.B e₁.2) : ℝ) := by
      unfold bOf; rw [hs₁]; exact hp₁.2.2.2.2.2.1
    have hb2_lt : distMid PD (bOf PD e₂.1 hex₂.choose) < (PD.R7 : ℝ) * (T.val (T.B e₂.2) : ℝ) := by
      unfold bOf; rw [hs₂]; exact hp₂.2.2.2.2.2.1
    have hi_eq : e₁.2 = e₂.2 :=
      far_col_unique PD h1b hr₁ h2b hr₂ hfb₁ hb1_lt (heq ▸ hfb₂) (heq ▸ hb2_lt)
    -- 同列、同侧（false）、同远端 b，两端 a₁ = xt ξ₁, a₂ = xt ξ₂ 层高差 < B_{i0}/R12，而末槽不在 D ⇒ 末槽相同
    have hcf2' : IsCentralFor PD C hi02 e₂.1 e₁.2 hex₂.choose := by rw [hi_eq]; exact hex₂.choose_spec.1
    have hna2' : ¬ IsFar PD e₁.2 (aOf PD e₂.1 hex₂.choose) := by rw [hi_eq]; exact hna₂
    have hsame := same_b_same_hi PD HP H Bd hA1R hA1 hi02 h1a h2a K₁ hex₁.choose_spec.1 hcf2'
      (hs₁.trans hs₂.symm) heq hna₁ hna2'
    have hht_lt := hsame.2.1
    have ha1e : aOf PD e₁.1 hex₁.choose = PD.xt hex₁.choose := by simp [aOf, hs₁]
    have ha2e : aOf PD e₂.1 hex₂.choose = PD.xt hex₂.choose := by simp [aOf, hs₂]
    rw [ha1e, ha2e] at hht_lt
    have hsp1 := (HP.span_last_props H Bd hA1R hA1 hex₁.choose).2.2.2.2
    have hsp2 := (HP.span_last_props H Bd hA1R hA1 hex₂.choose).2.2.2.2
    have hlast_eq : PD.last hex₁.choose = PD.last hex₂.choose := by
      by_contra hne
      have hR12 : (16 : ℝ) ≤ (PD.R12 : ℝ) := by exact_mod_cast PD.hR12_pos
      have hBi0 : (0 : ℝ) < (T.val (T.B i0) : ℝ) := by exact_mod_cast B_pos_high PD le_rfl H.hi0r
      have hdiv : (T.val (T.B i0) : ℝ) / (PD.R12 : ℝ) ≤ (T.val (T.B i0) : ℝ) / 16 :=
        div_le_div_of_nonneg_left hBi0.le (by norm_num) hR12
      rcases PD.head_inj_notD (PD.last hex₁.choose) (PD.last hex₂.choose)
          hex₁.choose_spec.2 hex₂.choose_spec.2 hne with hle | hle
      · have hm : (PD.ht (PD.head (PD.last hex₁.choose)) : ℝ) ≤
            (PD.ht (PD.sparent (PD.last hex₂.choose)) : ℝ) := by exact_mod_cast PD.ht_mono _ _ hle
        rw [PD.head_last] at hm hsp1 hsp2
        have habs : (PD.ht (PD.xt hex₂.choose) : ℝ) - (PD.ht (PD.xt hex₁.choose) : ℝ) ≤
            |(PD.ht (PD.xt hex₁.choose) : ℝ) - (PD.ht (PD.xt hex₂.choose) : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · have hm : (PD.ht (PD.head (PD.last hex₂.choose)) : ℝ) ≤
            (PD.ht (PD.sparent (PD.last hex₁.choose)) : ℝ) := by exact_mod_cast PD.ht_mono _ _ hle
        rw [PD.head_last] at hm hsp1 hsp2
        have habs : (PD.ht (PD.xt hex₁.choose) : ℝ) - (PD.ht (PD.xt hex₂.choose) : ℝ) ≤
            |(PD.ht (PD.xt hex₁.choose) : ℝ) - (PD.ht (PD.xt hex₂.choose) : ℝ)| := le_abs_self _
        linarith
    have hxt_eq : PD.xt hex₁.choose = PD.xt hex₂.choose := by
      rw [← PD.head_last, ← PD.head_last, hlast_eq]
    have hp_eq : e₁.1 = e₂.1 := by
      rw [← hp₁.2.2.2.2.2.2.2.2.1, ← hp₂.2.2.2.2.2.2.2.2.1, ha1e, ha2e, hs₁, hs₂, hxt_eq]
    exact Prod.ext hp_eq hi_eq
  exact Finset.card_le_card_of_injOn pick (fun e he => Finset.mem_coe.mpr (hmaps e (Finset.mem_coe.mp he))) hinj

lemma card_ExPairs_le (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    ((ExPairs PD C hi02).card : ℝ) ≤ 2 ^ 344 * (K : ℝ) := by
  have h1 := card_ExPairs1_le PD HP H Bd hA1R hA1 hi02 hrc hColHyp
  have h2 := card_ExPairs2_le PD HP H Bd hA1R hA1 hi02 hrc hColHyp
  have hu : (ExPairs PD C hi02).card ≤ 3 * PD.Ends.card := by
    have := Finset.card_union_le (ExPairs1 PD C hi02) (ExPairs2 PD C hi02)
    unfold ExPairs; omega
  have huR : ((ExPairs PD C hi02).card : ℝ) ≤ 3 * (PD.Ends.card : ℝ) := by exact_mod_cast hu
  have he := PD.ends_card
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have h3_16 : (3 : ℝ) * (2 : ℝ) ^ 340 ≤ (2 : ℝ) ^ 344 := by
    calc (3 : ℝ) * (2 : ℝ) ^ 340
        ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ 340 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ 344 := by rw [← pow_add]
  calc ((ExPairs PD C hi02).card : ℝ)
      ≤ 3 * (PD.Ends.card : ℝ) := huR
    _ ≤ 3 * ((2 : ℝ) ^ 340 * (K : ℝ)) := mul_le_mul_of_nonneg_left he.le (by norm_num)
    _ = ((3 : ℝ) * (2 : ℝ) ^ 340) * (K : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ 344 * (K : ℝ) := mul_le_mul_of_nonneg_right h3_16 hK0

/-- 组装第 9 节输入 `Sec9Data (Option (Sym2 T.r))`。 -/
noncomputable def toSec9Data (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    Sec9Data (Option (Sym2 T.r)) where
  ia := symA T.r
  ib := symB T.r
  ia_inj := symA_injective T.r
  ib_inj := symB_injective T.r
  iab := symA_ne_symB T.r
  ub := V.ub
  vb := V.vb
  H := Hset (T.expData C) T.r
  h18a := V.h18a
  h18b := V.h18b
  hu0 := V.hu0
  hu_inj := V.hu_inj
  hv_inj := V.hv_inj
  hcount := by
    have hR := rows_card_le PD H Bd hA1R hA1 hrc
    have hR_real : (((Hset (T.expData C) T.r).image Prod.fst).card : ℝ) ≤ 1 + 2 * (PD.Ends.card : ℝ) := by
      exact_mod_cast hR
    have hC_real : (((Hset (T.expData C) T.r).image Prod.snd).card : ℝ) ≤ 2 ^ 300 * (K : ℝ) := by
      exact_mod_cast hcol_card
    have hE := PD.ends_card
    have hKlt : (K : ℝ) < 3 * (q : ℝ) ^ 4 := by exact_mod_cast K_lt
    have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := by
      have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by have := four_le_q; omega)
      exact_mod_cast this
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have hp1 : (2 : ℝ) ^ 300 ≤ (2 : ℝ) ^ 340 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hp2 : (2 : ℝ) ^ 340 ≤ (2 : ℝ) ^ 990 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hp3 : (1 : ℝ) ≤ (2 : ℝ) ^ 990 := one_le_pow₀ (by norm_num)
    have hp12 : (2 : ℝ) ^ 300 ≤ (2 : ℝ) ^ 990 := le_trans hp1 hp2
    have hcoef : (3 : ℝ) * (2 * (2 : ℝ) ^ 340 + (2 : ℝ) ^ 300) + 1 < (2 : ℝ) ^ 1000 := by
      calc (3 : ℝ) * (2 * (2 : ℝ) ^ 340 + (2 : ℝ) ^ 300) + 1
          ≤ (3 : ℝ) * (2 * (2 : ℝ) ^ 990 + (2 : ℝ) ^ 990) + (2 : ℝ) ^ 990 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hp12) (by norm_num)) hp3
        _ = 10 * (2 : ℝ) ^ 990 := by ring
        _ < (2 : ℝ) ^ 10 * (2 : ℝ) ^ 990 :=
            mul_lt_mul_of_pos_right (show (10 : ℝ) < (2 : ℝ) ^ 10 by norm_num) (by positivity)
        _ = (2 : ℝ) ^ 1000 := by rw [← pow_add]
    have hsum_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ 340 + (2 : ℝ) ^ 300 := by positivity
    calc (((Hset (T.expData C) T.r).image Prod.fst).card : ℝ) +
          (((Hset (T.expData C) T.r).image Prod.snd).card : ℝ)
        ≤ (1 + 2 * (PD.Ends.card : ℝ)) + (2 : ℝ) ^ 300 * (K : ℝ) := add_le_add hR_real hC_real
      _ < (1 + 2 * ((2 : ℝ) ^ 340 * (K : ℝ))) + (2 : ℝ) ^ 300 * (K : ℝ) := by
          gcongr
      _ = 1 + (2 * (2 : ℝ) ^ 340 + (2 : ℝ) ^ 300) * (K : ℝ) := by ring
      _ ≤ (q : ℝ) ^ 4 + (2 * (2 : ℝ) ^ 340 + (2 : ℝ) ^ 300) * (3 * (q : ℝ) ^ 4) := by
          exact add_le_add hq4 (mul_le_mul_of_nonneg_left hKlt.le hsum_pos.le)
      _ = ((3 : ℝ) * (2 * (2 : ℝ) ^ 340 + (2 : ℝ) ^ 300) + 1) * (q : ℝ) ^ 4 := by ring
      _ < (2 : ℝ) ^ 1000 * (q : ℝ) ^ 4 := mul_lt_mul_of_pos_right hcoef (by positivity)
  i0 := i0
  ExRows := ∅
  hExRows := by simp
  ExPairs := ExPairs PD C hi02
  hExPairs := card_ExPairs_le PD HP H Bd hA1R hA1 hi02 hrc hColHyp
  h30 := H30_q

/-! ## 五、线性映射 `Ψ`、像空间 `Img` 与外出段向量 `vecOfExc` -/

open Classical in
/-- 8.2 节的线性映射 `Ψ : ℚ^{𝒟} → (ℕ → ℚ) × (ℕ → ℚ)`。 -/
noncomputable def Ψ (HP : HiProj PD C) :
    ({g : PD.Gate // g ∈ PD.D} → ℚ) →ₗ[ℚ] ((ℕ → ℚ) × (ℕ → ℚ)) where
  toFun f :=
    (fun j => ∑ g : {g : PD.Gate // g ∈ PD.D}, f g * (if j ∈ PD.μ g.1 then 1 else 0),
     fun j => ∑ g : {g : PD.Gate // g ∈ PD.D}, f g * HP.pr (toQ (PD.span g.1)) j)
  map_add' f₁ f₂ := by
    apply Prod.ext <;> funext j
    · simp only [Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    · simp only [Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
  map_smul' c f := by
    apply Prod.ext <;> funext j
    · simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    · simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring

/-- `Ψ` 的像子空间 `Img`。 -/
noncomputable def Img (HP : HiProj PD C) : Submodule ℚ ((ℕ → ℚ) × (ℕ → ℚ)) :=
  LinearMap.range (Ψ PD HP)

lemma finiteDimensional_Img (HP : HiProj PD C) : FiniteDimensional ℚ (Img PD HP) :=
  LinearMap.finiteDimensional_range (Ψ PD HP)

lemma finrank_Img_le (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1))
    (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2) :
    Module.finrank ℚ (Img PD HP) ≤ 2 * m + 2 ^ 30 * q ^ 3 := by
  have h1 : Module.finrank ℚ (Img PD HP) ≤ Module.finrank ℚ ({g : PD.Gate // g ∈ PD.D} → ℚ) :=
    LinearMap.finrank_range_le (Ψ PD HP)
  have h2 : Module.finrank ℚ ({g : PD.Gate // g ∈ PD.D} → ℚ) = PD.D.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hP22 := eq22 H Bd hA1R hA1 PD V hrc
  have hD : (PD.D.card : ℝ) ≤ 2 * (m : ℝ) + 2 ^ 30 * (q : ℝ) ^ 3 := PD.hD hP22
  have hDnat : PD.D.card ≤ 2 * m + 2 ^ 30 * q ^ 3 := by exact_mod_cast hD
  omega

open Classical in
/-- 外出段 `ξ` 在 `Ψ` 下的向量：只把段内落在 `𝒟` 中的小槽置为 1。 -/
noncomputable def vecOfExc (HP : HiProj PD C) (ξ : PD.Ξ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  Ψ PD HP (fun g => if g.1 ∈ PD.slots ξ then 1 else 0)

lemma vecOfExc_mem_Img (HP : HiProj PD C) (ξ : PD.Ξ) : vecOfExc PD HP ξ ∈ Img PD HP :=
  LinearMap.mem_range_self (Ψ PD HP) _

/-- `vecOfExc ξ` 的第一分量恰是段 `ξ` 跳过的标记的 0-1 示性向量。 -/
lemma vecOfExc_fst (HP : HiProj PD C) (ξ : PD.Ξ) (j : ℕ) :
    (vecOfExc PD HP ξ).1 j = if ∃ g ∈ PD.slots ξ, j ∈ PD.μ g then 1 else 0 := by
  classical
  simp only [vecOfExc, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : ∑ g : {g : PD.Gate // g ∈ PD.D}, (if g.1 ∈ PD.slots ξ then (1 : ℚ) else 0) *
        (if j ∈ PD.μ g.1 then 1 else 0) =
      ∑ g ∈ (PD.slots ξ).filter (fun g => j ∈ PD.μ g), (1 : ℚ) := by
    rw [Finset.sum_coe_sort PD.D (fun g => (if g ∈ PD.slots ξ then (1 : ℚ) else 0) *
      (if j ∈ PD.μ g then 1 else 0))]
    have hsub : (PD.slots ξ).filter (fun g => j ∈ PD.μ g) ⊆ PD.D := by
      intro g hg
      have hμ := (Finset.mem_filter.mp hg).2
      exact PD.P_sub_D (PD.μ_P g ⟨j, hμ⟩)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro g hg
      have hg' := Finset.mem_filter.mp hg
      simp [hg'.1, hg'.2]
    · intro g _ hnot
      by_cases hs : g ∈ PD.slots ξ <;> by_cases hμ : j ∈ PD.μ g
      · exact absurd (Finset.mem_filter.mpr ⟨hs, hμ⟩) hnot
      · simp [hs, hμ]
      · simp [hs, hμ]
      · simp [hs, hμ]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hex : ∃ g ∈ PD.slots ξ, j ∈ PD.μ g
  · rw [if_pos hex]
    obtain ⟨g₀, hg₀, hμ₀⟩ := hex
    have hcard : ((PD.slots ξ).filter (fun g => j ∈ PD.μ g)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨g₀, ?_⟩
      ext g; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hg, hμ⟩
        by_contra hne
        have h1 := (PD.μ_iff g j).mp hμ
        have h2 := (PD.μ_iff g₀ j).mp hμ₀
        have hmk := PD.mk_lt j
        rcases PD.slots_disj ξ g hg g₀ hg₀ hne with hd | hd <;> omega
      · rintro rfl; exact ⟨hg₀, hμ₀⟩
    rw [hcard]; norm_num
  · rw [if_neg hex]
    have hemp : (PD.slots ξ).filter (fun g => j ∈ PD.μ g) = ∅ := by
      ext g; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hg, hμ⟩; exact hex ⟨g, hg, hμ⟩
    rw [hemp]; simp

/-- `vecOfExc ξ` 的第二分量：当 `last ξ ∈ D` 时等于 `pr (toQ (dx ξ))`；
    当 `last ξ ∉ D` 时等于 `pr (toQ (dx ξ)) - pr (toQ (span (last ξ)))`。 -/
lemma vecOfExc_snd (HP : HiProj PD C) (ξ : PD.Ξ) :
    (vecOfExc PD HP ξ).2 =
      if PD.last ξ ∈ PD.D then HP.pr (toQ (PD.dx ξ))
      else HP.pr (toQ (PD.dx ξ)) - HP.pr (toQ (PD.span (PD.last ξ))) := by
  classical
  -- 由 dx_Δ 与 Δ_slots 得 pr (dx ξ) = ∑ g ∈ slots ξ, pr (span g)
  have hpr_dx_sum : ∀ j, HP.pr (toQ (PD.dx ξ)) j =
      ∑ g ∈ PD.slots ξ, HP.pr (toQ (PD.span g)) j := by
    intro j
    obtain ⟨κ₁, hκ₁⟩ := PD.dx_Δ ξ
    obtain ⟨κ₂, hκ₂⟩ := PD.Δ_slots ξ
    have h01 := congrFun (HP.pr_zero_of_rel hκ₁) j
    have h02 := congrFun (HP.pr_zero_of_rel hκ₂) j
    rw [toQ_sub, toQ_sub, toQ_smul, map_sub, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply,
      Pi.smul_apply, HP.pr_zero_of_Vsub _ HP.oneZ_mem_Vsub, Pi.zero_apply, smul_zero, sub_zero] at h01
    have hsum_toQ : ∀ (s : Finset PD.Gate) (f : PD.Gate → ZV T.σ),
        HP.pr (toQ (∑ g ∈ s, f g)) j = ∑ g ∈ s, HP.pr (toQ (f g)) j := by
      intro s f; induction s using Finset.induction_on with
      | empty =>
        have h0 : toQ (0 : ZV T.σ) = 0 := by funext r; simp [toQ]
        simp [h0]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, toQ_add, map_add, Pi.add_apply, ih]
    rw [toQ_sub, toQ_sub, toQ_smul, map_sub, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply,
      Pi.smul_apply, HP.pr_zero_of_Vsub _ HP.oneZ_mem_Vsub, Pi.zero_apply, smul_zero, sub_zero,
      hsum_toQ] at h02
    linarith
  funext j
  simp only [vecOfExc, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum_D : ∑ g : {g : PD.Gate // g ∈ PD.D}, (if g.1 ∈ PD.slots ξ then (1 : ℚ) else 0) *
        HP.pr (toQ (PD.span g.1)) j =
      ∑ g ∈ (PD.slots ξ).filter (fun g => g ∈ PD.D), HP.pr (toQ (PD.span g)) j := by
    rw [Finset.sum_coe_sort PD.D (fun g => (if g ∈ PD.slots ξ then (1 : ℚ) else 0) *
      HP.pr (toQ (PD.span g)) j)]
    have hsub : (PD.slots ξ).filter (fun g => g ∈ PD.D) ⊆ PD.D := fun g hg =>
      (Finset.mem_filter.mp hg).2
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro g hg
      simp [(Finset.mem_filter.mp hg).1]
    · intro g hgD hnot
      have hns : g ∉ PD.slots ξ := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hgD⟩)
      simp [hns]
  rw [hsum_D]
  by_cases hlD : PD.last ξ ∈ PD.D
  · rw [if_pos hlD, hpr_dx_sum j]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext g; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hg
    by_cases he : g = PD.last ξ
    · rwa [he]
    · exact PD.slots_D ξ g hg he
  · rw [if_neg hlD, Pi.sub_apply, hpr_dx_sum j]
    have hfilt : (PD.slots ξ).filter (fun g => g ∈ PD.D) = (PD.slots ξ).erase (PD.last ξ) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hg, hgD⟩; exact ⟨fun h => hlD (h ▸ hgD), hg⟩
      · rintro ⟨hne, hg⟩; exact ⟨hg, PD.slots_D ξ g hg hne⟩
    rw [hfilt, ← Finset.add_sum_erase (PD.slots ξ) (fun g => HP.pr (toQ (PD.span g)) j) (PD.last_mem ξ)]
    ring

/-- 对任何外出段 `ξ`，其附加坐标 `(vecOfExc ξ).2` 在 `excCol ξ` 之上全为零。 -/
lemma vecOfExc_snd_zero_above (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1))
    (ξ : PD.Ξ) {j : ℕ} (hj : PD.excCol ξ < j) :
    (vecOfExc PD HP ξ).2 j = 0 := by
  have hdx := (HP.dx_props H Bd hA1R hA1 ξ).2.2.2.2.1 j hj
  have hsp := (HP.span_last_props H Bd hA1R hA1 ξ).2.2.1 j
    (lt_of_le_of_lt (PD.gateCol_last_le ξ) hj)
  rw [vecOfExc_snd PD HP ξ]
  split_ifs <;> simp [hdx, hsp]

/-! ## 六、第 8 节到 `Input912` 的中央段接口：`Bnd`、`fe`、`colOfB`、`Qv` -/

/-- 远端类型：`Option (物理端点 × 所在侧)`（`none` 仅作无效占位）。 -/
abbrev Bnd (PD : PathData T i0) := Option ({x : PD.Node // x ∈ PD.Ends} × Bool)

lemma card_Bnd_le : (Fintype.card (Bnd PD) : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4 := by
  have hc : Fintype.card (Bnd PD) = 1 + 2 * PD.Ends.card := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]; ring
  rw [hc]; push_cast
  have hE := PD.ends_card
  have hKlt : (K : ℝ) < 3 * (q : ℝ) ^ 4 := by exact_mod_cast K_lt
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := by
    have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by have := four_le_q; omega)
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hp1 : (2 : ℝ) ^ 340 ≤ (2 : ℝ) ^ 990 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ 990 := one_le_pow₀ (by norm_num)
  have hpow : (6 : ℝ) * (2 : ℝ) ^ 340 + 1 ≤ (2 : ℝ) ^ 1000 := by
    calc (6 : ℝ) * (2 : ℝ) ^ 340 + 1
        ≤ 6 * (2 : ℝ) ^ 990 + (2 : ℝ) ^ 990 := by gcongr
      _ = 7 * (2 : ℝ) ^ 990 := by ring
      _ ≤ (2 : ℝ) ^ 10 * (2 : ℝ) ^ 990 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ 1000 := by rw [← pow_add]
  calc (1 : ℝ) + 2 * (PD.Ends.card : ℝ)
      ≤ 1 + 2 * ((2 : ℝ) ^ 340 * (K : ℝ)) := by gcongr
    _ ≤ (q : ℝ) ^ 4 + 2 * ((2 : ℝ) ^ 340 * (3 * (q : ℝ) ^ 4)) := by gcongr
    _ = ((6 : ℝ) * (2 : ℝ) ^ 340 + 1) * (q : ℝ) ^ 4 := by ring
    _ ≤ (2 : ℝ) ^ 1000 * (q : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hpow (by positivity)

/-- 对 `Good9` 对 `e = (p, i)`，其任意中央段都满足 `a` 非远端、`b` 远端，且 `side = false` 时末槽在 `𝒟`。 -/
lemma good9_centralFor_props (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i)
    {e : ℕ × ℕ} (he : Good9 (toSec9Data PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp) e)
    {ξ : PD.Ξ} (hcf : IsCentralFor PD C hi02 e.1 e.2 ξ) :
    ¬ IsFar PD e.2 (aOf PD e.1 ξ) ∧
    IsFar PD e.2 (bOf PD e.1 ξ) ∧
    (sideOf PD e.1 = false → PD.last ξ ∈ PD.D) := by
  classical
  obtain ⟨heH, hp0, -, -, hnotEx, h0i⟩ := he
  obtain ⟨hpi0, hi0i⟩ := hrc e heH
  have hr := (mem_Hset.mp heH).2.1
  have K := hColHyp e.2 hi0i hr h0i
  have hp := centralFor_props PD HP H Bd hA1R hA1 hi02 hpi0 K hcf
  have hnot1 : e ∉ ExPairs1 PD C hi02 := fun h => hnotEx (Finset.mem_union_left _ h)
  have hnot2 : e ∉ ExPairs2 PD C hi02 := fun h => hnotEx (Finset.mem_union_right _ h)
  have hna : ¬ IsFar PD e.2 (aOf PD e.1 ξ) := fun hf =>
    hnot1 (Finset.mem_filter.mpr ⟨heH, by omega, hpi0, h0i, ⟨ξ, hcf, hf⟩⟩)
  have hfb : IsFar PD e.2 (bOf PD e.1 ξ) := hp.2.2.2.2.2.2.2.1.resolve_left hna
  have hlD : sideOf PD e.1 = false → PD.last ξ ∈ PD.D := by
    intro hs; by_contra hnd
    exact hnot2 (Finset.mem_filter.mpr ⟨heH, by omega, hpi0, h0i, hnot1, hs, ⟨ξ, hcf, hnd⟩⟩)
  exact ⟨hna, hfb, hlD⟩

/-- 第 8 节到 `Input912` 的打包输出。 -/
structure Sec8Out (HP : HiProj PD C) (H : Low T C i0)
    (Bd : T.TransferBounds PD.Rr) (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1))
    (hi02 : 2 ≤ i0) (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) where
  fe : ℕ × ℕ → Bnd PD
  colOfB : Bnd PD → ℕ
  Qv : Bnd PD → (ℕ → ℚ) × (ℕ → ℚ)
  hQ1 : ∀ b, (Qv b).1 (colOfB b) = 1
  hQz : ∀ b j, colOfB b < j → (Qv b).1 j = 0 ∧ (Qv b).2 j = 0
  hcentral : ∀ e, Good9 (toSec9Data PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp) e →
    colOfB (fe e) = e.2 ∧ Pvec i0 e.1 + Qv (fe e) ∈ Img PD HP

/-- 中央段 `ξ` 截掉低端标记部分后的高端向量 `Q(ξ)`。 -/
noncomputable def hiPartOfExc (HP : HiProj PD C) (ξ : PD.Ξ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (fun j => if i0 ≤ j then (vecOfExc PD HP ξ).1 j else 0, (vecOfExc PD HP ξ).2)

/-- 对任意 `Good9` 对 `e = (p, i)` 与其任意中央段 `ξ`，`Pvec i0 p + hiPartOfExc ξ = vecOfExc ξ`。 -/
lemma Pvec_add_hiPartOfExc (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    {p i : ℕ} (hpi0 : p < i0) (K : ColHyp C i0 i) {ξ : PD.Ξ}
    (hcf : IsCentralFor PD C hi02 p i ξ) :
    Pvec i0 p + hiPartOfExc PD HP ξ = vecOfExc PD HP ξ := by
  have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 hpi0 K hcf
  ext j
  · simp only [Prod.fst_add, Pi.add_apply, Pvec, hiPartOfExc, vecOfExc_fst]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have hno : ¬ ∃ g ∈ PD.slots ξ, 0 ∈ PD.μ g := by
        rintro ⟨g, _, hμ⟩; have := (PD.μ_iff g 0).mp hμ; omega
      simp [hno]
    · by_cases hji0 : j < i0
      · have hge : ¬ i0 ≤ j := by omega
        rw [if_neg hge, add_zero]
        have hiff := hcp.2.2.2.2.2.2.2.2.2.1 j hj1 hji0
        by_cases hpj : p < j
        · rw [if_pos ⟨hpj, hji0⟩, if_pos (hiff.mpr hpj)]
        · rw [if_neg (fun h => hpj h.1), if_neg (fun h => hpj (hiff.mp h))]
      · have hge : i0 ≤ j := by omega
        rw [if_neg (fun h => hji0 h.2), if_pos hge, zero_add]
  · simp [Pvec, hiPartOfExc]

/-- 构造第 8 节的 `fe`、`colOfB`、`Qv` 并证明其全部性质。 -/
theorem exists_Sec8Out (HP : HiProj PD C) (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    Nonempty (Sec8Out PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp) := by
  classical
  let D9 := toSec9Data PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
  -- 为每个 Good9 对选一个中央段
  have hex_good : ∀ e, Good9 D9 e → ∃ ξ : PD.Ξ, IsCentralFor PD C hi02 e.1 e.2 ξ := by
    intro e he
    obtain ⟨heH, hp0, -, -, -, h0i⟩ := he
    obtain ⟨hpi, hir, hpos⟩ := mem_Hset.mp heH
    obtain ⟨hpi0, hi0i⟩ := hrc e heH
    have hp1 : 1 ≤ e.1 := by omega
    have hcz : 0 < C.cz (T.e (T.A (e.2 + 1))) (some (T.B e.1)) := by
      rw [← T.expData_h (C := C) hp1 hpi hir]; exact_mod_cast hpos
    exact exists_centralFor PD HP H Bd hA1R hA1 hi02 hp1 hpi0 (hColHyp e.2 hi0i hir h0i) hcz
  let fe : ℕ × ℕ → Bnd PD := fun e =>
    if h : Good9 D9 e then
      let ξ := (hex_good e h).choose
      some (⟨bOf PD e.1 ξ, bOf_mem_Ends PD e.1 ξ⟩, sideOf PD e.1)
    else none
  -- 对每个远端 b : Bnd PD，若存在某个 Good9 对 e 与中央段 ξ 落在 b 上，记作 UsedBnd b
  let Realizes : Bnd PD → (ℕ × ℕ) × PD.Ξ → Prop := fun b pair =>
    Good9 D9 pair.1 ∧ IsCentralFor PD C hi02 pair.1.1 pair.1.2 pair.2 ∧
      b = some (⟨bOf PD pair.1.1 pair.2, bOf_mem_Ends PD pair.1.1 pair.2⟩, sideOf PD pair.1.1)
  -- 关键唯一性：同一个远端 b 上，任意两个实现 (e₁, ξ₁) 与 (e₂, ξ₂) 有相同的列号与相同的 hiPartOfExc！
  have hreal_unique : ∀ b p₁ p₂, Realizes b p₁ → Realizes b p₂ →
      p₁.1.2 = p₂.1.2 ∧ hiPartOfExc PD HP p₁.2 = hiPartOfExc PD HP p₂.2 := by
    intro b ⟨e₁, ξ₁⟩ ⟨e₂, ξ₂⟩ ⟨hg₁, hcf₁, hb₁⟩ ⟨hg₂, hcf₂, hb₂⟩
    have hbeq : bOf PD e₁.1 ξ₁ = bOf PD e₂.1 ξ₂ ∧ sideOf PD e₁.1 = sideOf PD e₂.1 := by
      have h1 := hb₁.symm.trans hb₂
      simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h1
      exact h1
    obtain ⟨h1a, h1b⟩ := hrc e₁ hg₁.1
    obtain ⟨h2a, h2b⟩ := hrc e₂ hg₂.1
    have hr₁ := (mem_Hset.mp hg₁.1).2.1
    have hr₂ := (mem_Hset.mp hg₂.1).2.1
    have K₁ := hColHyp e₁.2 h1b hr₁ hg₁.2.2.2.2.2
    have K₂ := hColHyp e₂.2 h2b hr₂ hg₂.2.2.2.2.2
    have hp₁ := centralFor_props PD HP H Bd hA1R hA1 hi02 h1a K₁ hcf₁
    have hp₂ := centralFor_props PD HP H Bd hA1R hA1 hi02 h2a K₂ hcf₂
    obtain ⟨hna₁, hfb₁, hlD₁⟩ := good9_centralFor_props PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hg₁ hcf₁
    obtain ⟨hna₂, hfb₂, hlD₂⟩ := good9_centralFor_props PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hg₂ hcf₂
    have hb1_lt : distMid PD (bOf PD e₁.1 ξ₁) < (PD.R7 : ℝ) * (T.val (T.B e₁.2) : ℝ) := by
      unfold bOf; split_ifs
      · exact hp₁.2.2.2.2.2.2.1
      · exact hp₁.2.2.2.2.2.1
    have hb2_lt : distMid PD (bOf PD e₂.1 ξ₂) < (PD.R7 : ℝ) * (T.val (T.B e₂.2) : ℝ) := by
      unfold bOf; split_ifs
      · exact hp₂.2.2.2.2.2.2.1
      · exact hp₂.2.2.2.2.2.1
    have hi_eq : e₁.2 = e₂.2 :=
      far_col_unique PD h1b hr₁ h2b hr₂ hfb₁ hb1_lt (hbeq.1 ▸ hfb₂) (hbeq.1 ▸ hb2_lt)
    refine ⟨hi_eq, ?_⟩
    have hcf₂' : IsCentralFor PD C hi02 e₂.1 e₁.2 ξ₂ := hi_eq ▸ hcf₂
    have hna₂' : ¬ IsFar PD e₁.2 (aOf PD e₂.1 ξ₂) := hi_eq ▸ hna₂
    have hsame := same_b_same_hi PD HP H Bd hA1R hA1 hi02 h1a h2a K₁ hcf₁ hcf₂'
      hbeq.2 hbeq.1 hna₁ hna₂'
    ext j
    · simp only [hiPartOfExc, vecOfExc_fst]
      by_cases hj0 : i0 ≤ j
      · rw [if_pos hj0, if_pos hj0]
        by_cases hjr : j ≤ T.r
        · have hiff := hsame.2.2 j hj0 hjr
          by_cases h : ∃ g ∈ PD.slots ξ₁, j ∈ PD.μ g
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        · have hno1 : ¬ ∃ g ∈ PD.slots ξ₁, j ∈ PD.μ g := by
            rintro ⟨g, _, hμ⟩; have := (PD.μ_iff g j).mp hμ; omega
          have hno2 : ¬ ∃ g ∈ PD.slots ξ₂, j ∈ PD.μ g := by
            rintro ⟨g, _, hμ⟩; have := (PD.μ_iff g j).mp hμ; omega
          rw [if_neg hno1, if_neg hno2]
      · rw [if_neg hj0, if_neg hj0]
    · simp only [hiPartOfExc, vecOfExc_snd]
      cases hs1 : sideOf PD e₁.1
      · have hs2 : sideOf PD e₂.1 = false := hbeq.2.symm.trans hs1
        rw [if_pos (hlD₁ hs1), if_pos (hlD₂ hs2), hsame.1]
      · have hs2 : sideOf PD e₂.1 = true := hbeq.2.symm.trans hs1
        have hxt_eq : PD.xt ξ₁ = PD.xt ξ₂ := by simpa [bOf, hs1, hs2] using hbeq.1
        have hlast_eq : PD.last ξ₁ = PD.last ξ₂ :=
          PD.head_inj (by rw [PD.head_last, PD.head_last, hxt_eq])
        rw [hlast_eq, hsame.1]
  let colOfB : Bnd PD → ℕ := fun b =>
    if h : ∃ p, Realizes b p then h.choose.1.2 else 0
  let Qv : Bnd PD → (ℕ → ℚ) × (ℕ → ℚ) := fun b =>
    if h : ∃ p, Realizes b p then hiPartOfExc PD HP h.choose.2 else (Pi.single 0 1, 0)
  refine ⟨⟨fe, colOfB, Qv, ?_, ?_, ?_⟩⟩
  · -- hQ1
    intro b
    by_cases h : ∃ p, Realizes b p
    · simp only [colOfB, Qv, dif_pos h]
      obtain ⟨hg, hcf, -⟩ := h.choose_spec
      obtain ⟨h1a, h1b⟩ := hrc _ hg.1
      have hr := (mem_Hset.mp hg.1).2.1
      have K := hColHyp _ h1b hr hg.2.2.2.2.2
      have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 h1a K hcf
      simp only [hiPartOfExc, vecOfExc_fst, if_pos h1b, if_pos hcp.2.2.2.2.2.2.2.2.2.2.1]
    · simp only [colOfB, Qv, dif_neg h, Pi.single_eq_same]
  · -- hQz
    intro b j hj
    by_cases h : ∃ p, Realizes b p
    · simp only [colOfB, Qv, dif_pos h] at hj ⊢
      obtain ⟨hg, hcf, -⟩ := h.choose_spec
      obtain ⟨h1a, h1b⟩ := hrc _ hg.1
      have hr := (mem_Hset.mp hg.1).2.1
      have K := hColHyp _ h1b hr hg.2.2.2.2.2
      have hcp := centralFor_props PD HP H Bd hA1R hA1 hi02 h1a K hcf
      constructor
      · simp only [hiPartOfExc, vecOfExc_fst]
        by_cases h1 : i0 ≤ j
        · rw [if_pos h1, if_neg]
          rintro ⟨g, hg', hμ⟩
          have hjr : j ≤ T.r := ((PD.μ_iff g j).mp hμ).2.1
          exact hcp.2.2.2.2.2.2.2.2.2.2.2 j hj hjr ⟨g, hg', hμ⟩
        · rw [if_neg h1]
      · simp only [hiPartOfExc]
        exact vecOfExc_snd_zero_above PD HP H Bd hA1R hA1 _ (by rw [hcp.1]; exact hj)
    · simp only [colOfB, Qv, dif_neg h] at hj ⊢
      exact ⟨by simp [Pi.single_apply, show j ≠ 0 by omega], rfl⟩
  · -- hcentral
    intro e he
    have hcf : IsCentralFor PD C hi02 e.1 e.2 (hex_good e he).choose := (hex_good e he).choose_spec
    have hfe_eq : fe e = some (⟨bOf PD e.1 (hex_good e he).choose,
        bOf_mem_Ends PD e.1 (hex_good e he).choose⟩, sideOf PD e.1) := by
      dsimp only [fe]; rw [dif_pos he]
    have hreal : Realizes (fe e) (e, (hex_good e he).choose) := ⟨he, hcf, hfe_eq⟩
    have hex : ∃ p, Realizes (fe e) p := ⟨(e, (hex_good e he).choose), hreal⟩
    obtain ⟨hcol_eq, hQ_eq⟩ := hreal_unique (fe e) hex.choose (e, (hex_good e he).choose) hex.choose_spec hreal
    constructor
    · simp only [colOfB, dif_pos hex]; exact hcol_eq
    · simp only [Qv, dif_pos hex, hQ_eq]
      obtain ⟨h1a, h1b⟩ := hrc e he.1
      have hr := (mem_Hset.mp he.1).2.1
      have K := hColHyp e.2 h1b hr he.2.2.2.2.2
      rw [Pvec_add_hiPartOfExc PD HP H Bd hA1R hA1 hi02 h1a K hcf]
      exact vecOfExc_mem_Img PD HP _

end Core

end Sec8b

end TruncData

end Scholz.S58
