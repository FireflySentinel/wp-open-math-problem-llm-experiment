module

public import Mathlib
public import Scholz.S1.Facts
public import Scholz.S9_12.Sec9Base

@[expose] public section

/-!
# 第 9 节：从宽度标号回到射影平面

输入 `Sec9Data`（第 5.2 节与第 8.2 节的结论）：

* 第二份形式空间的坐标形式：`ᾱ_a = e (ia a)`、`β̄_b = e (ib b)`，行 `p` 的 `ū_p`、列 `i` 的 `v̄_i`；
* `H`：`h_{pi} > 0` 的对；(18) 的两个方向；`ū_0 = 0`；`ū` 在行上、`v̄` 在列上单射；
* 行数加列数小于 `Z q^4`；8.2 节略去的行、对（及行 `i_0 - 1`）。
-/

open Finset

namespace Scholz.S9_12

/-- 两个单位坐标之和相等，则两组下标相同（不计次序）。 -/
lemma eU_add_eq {κ : Type*} [DecidableEq κ] {j₁ j₂ j₃ j₄ : κ}
    (h : eU j₁ + eU j₂ = eU j₃ + eU j₄) : (j₁ = j₃ ∧ j₂ = j₄) ∨ (j₁ = j₄ ∧ j₂ = j₃) := by
  have h1 := congrFun h j₁
  simp only [Pi.add_apply, eU_self] at h1
  by_cases a3 : j₁ = j₃
  · subst a3
    left; exact ⟨rfl, eU_inj (add_left_cancel h)⟩
  · by_cases a4 : j₁ = j₄
    · subst a4
      right; refine ⟨rfl, ?_⟩
      have : eU j₂ = eU j₃ := by
        have h' := h
        rw [add_comm (eU j₁) (eU j₂)] at h'
        exact add_right_cancel h'
      exact eU_inj this
    · exfalso
      rw [eU_ne a3, eU_ne a4] at h1
      have : (0 : ℚ) ≤ eU j₂ j₁ := by rw [eU_apply]; split_ifs <;> norm_num
      linarith

/-- 大组的门槛 `q^{11/4} = T^{275000}`。 -/
noncomputable def Xg : ℝ := (Tq q) ^ 275000

lemma Xg_nonneg : 0 ≤ Xg := by unfold Xg Tq; positivity

/-- 第 9 节的输入。 -/
structure Sec9Data (κ : Type*) [DecidableEq κ] where
  ia : PLab → κ
  ib : LLab → κ
  ia_inj : Function.Injective ia
  ib_inj : Function.Injective ib
  iab : ∀ a b, ia a ≠ ib b
  ub : ℕ → κ → ℚ
  vb : ℕ → κ → ℚ
  /-- `h_{pi} > 0` 的对。 -/
  H : Finset (ℕ × ℕ)
  h18a : ∀ e ∈ H, ∃ x ∈ IncPairs, ub e.1 + vb e.2 = eU (ia x.1) + eU (ib x.2)
  h18b : ∀ x ∈ IncPairs, ∃ e ∈ H, ub e.1 + vb e.2 = eU (ia x.1) + eU (ib x.2)
  hu0 : ub 0 = 0
  hu_inj : Set.InjOn ub (H.image Prod.fst)
  hv_inj : Set.InjOn vb (H.image Prod.snd)
  hcount : ((H.image Prod.fst).card + (H.image Prod.snd).card : ℝ) < 2 ^ 1000 * (q : ℝ) ^ 4
  /-- 低端最后一行 `i_0 - 1`。 -/
  i0 : ℕ
  /-- 8.2 节略去的行。 -/
  ExRows : Finset ℕ
  hExRows : (ExRows.card : ℝ) ≤ 2 ^ 22 * (q : ℝ) ^ 3
  /-- 8.2 节略去的对。 -/
  ExPairs : Finset (ℕ × ℕ)
  hExPairs : (ExPairs.card : ℝ) ≤ 2 ^ 344 * (K : ℝ)
  /-- 正文 (30)（由第 1 节的 `q` 得到）。 -/
  h30 : H30 q

namespace Sec9Data

noncomputable section

open Classical

variable {κ : Type*} [DecidableEq κ] (D : Sec9Data κ)

/-- 字母对应的单位坐标。 -/
def eL : PLab ⊕ LLab → κ → ℚ
  | Sum.inl a => eU (D.ia a)
  | Sum.inr b => eU (D.ib b)

lemma eL_inj {x y : PLab ⊕ LLab} (h : D.eL x = D.eL y) : x = y := by
  rcases x with a | b <;> rcases y with a' | b' <;> simp only [eL] at h <;>
    have := eU_inj h
  · rw [D.ia_inj this]
  · exact absurd this (D.iab a b')
  · exact absurd this.symm (D.iab a' b)
  · rw [D.ib_inj this]

/-- 两个关联的单位坐标和相等则关联相同。 -/
lemma inc_eq {x y : PLab × LLab}
    (h : eU (D.ia x.1) + eU (D.ib x.2) = eU (D.ia y.1) + eU (D.ib y.2)) : x = y := by
  rcases eU_add_eq h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (D.ia_inj h1) (D.ib_inj h2)
  · exact absurd h1 (D.iab _ _)

/-- 行、列。 -/
def Rows : Finset ℕ := D.H.image Prod.fst
def Cols : Finset ℕ := D.H.image Prod.snd

/-- 端点集合 `S = {ū_p} ∪ {-v̄_i}`。 -/
def S0 : Finset (κ → ℚ) := D.Rows.image D.ub ∪ D.Cols.image (fun i => -D.vb i)

lemma card_S0 : (D.S0.card : ℝ) < 2 ^ 1000 * (q : ℝ) ^ 4 := by
  have h1 := Finset.card_union_le (D.Rows.image D.ub) (D.Cols.image (fun i => -D.vb i))
  have h2 := Finset.card_image_le (s := D.Rows) (f := D.ub)
  have h3 := Finset.card_image_le (s := D.Cols) (f := fun i => -D.vb i)
  have : D.S0.card ≤ D.Rows.card + D.Cols.card := by unfold S0; omega
  have h4 : (D.S0.card : ℝ) ≤ D.Rows.card + D.Cols.card := by exact_mod_cast this
  exact lt_of_le_of_lt h4 D.hcount

/-- 每个关联选一对（(18) 的反向）。 -/
noncomputable def pick (x : PLab × LLab) : ℕ × ℕ :=
  if h : x ∈ IncPairs then Classical.choose (D.h18b x h) else (0, 0)

lemma pick_spec {x : PLab × LLab} (hx : x ∈ IncPairs) :
    D.pick x ∈ D.H ∧ D.ub (D.pick x).1 + D.vb (D.pick x).2 = eU (D.ia x.1) + eU (D.ib x.2) := by
  unfold pick; rw [dif_pos hx]; exact Classical.choose_spec (D.h18b x hx)

/-- 选出的对 `C`：每个原始关联一对。 -/
noncomputable def C : Finset (ℕ × ℕ) := IncPairs.image D.pick

lemma card_C : D.C.card = IncPairs.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have h1 := (D.pick_spec hx).2
  have h2 := (D.pick_spec hy).2
  rw [hxy] at h1
  exact D.inc_eq (h1.symm.trans h2)

lemma C_sub : D.C ⊆ D.H := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  exact (D.pick_spec hx).1

/-- `H` 中一对所代表的关联。 -/
noncomputable def inc (e : ℕ × ℕ) : PLab × LLab :=
  if h : e ∈ D.H then Classical.choose (D.h18a e h) else IncPairs_nonempty.choose

lemma inc_spec {e : ℕ × ℕ} (he : e ∈ D.H) :
    D.inc e ∈ IncPairs ∧ D.ub e.1 + D.vb e.2 = eU (D.ia (D.inc e).1) + eU (D.ib (D.inc e).2) := by
  unfold inc; rw [dif_pos he]; exact Classical.choose_spec (D.h18a e he)

lemma inc_pick {x : PLab × LLab} (hx : x ∈ IncPairs) : D.inc (D.pick x) = x := by
  have h1 := (D.inc_spec (D.pick_spec hx).1).2
  have h2 := (D.pick_spec hx).2
  exact D.inc_eq (h1.symm.trans h2)

/-- `C` 上 `e ↦ inc e` 单射。 -/
lemma inc_injOn : Set.InjOn D.inc D.C := by
  intro e he e' he' h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
  rw [D.inc_pick hx, D.inc_pick hy] at h
  rw [h]

/-- 两个中间点。 -/
def z1 (e : ℕ × ℕ) : κ → ℚ := D.ub e.1 - eU (D.ia (D.inc e).1)
def z2 (e : ℕ × ℕ) : κ → ℚ := D.ub e.1 - eU (D.ib (D.inc e).2)

/-- 两种走法的中间点度数都小于 `q`。 -/
def Low (e : ℕ × ℕ) : Prop := deg D.S0 (D.z1 e) < q ∧ deg D.S0 (D.z2 e) < q

lemma sum_eq {e : ℕ × ℕ} (he : e ∈ D.C) :
    D.ub e.1 + D.vb e.2 = eU (D.ia (D.inc e).1) + eU (D.ib (D.inc e).2) :=
  (D.inc_spec (D.C_sub he)).2

lemma mem_rows {e : ℕ × ℕ} (he : e ∈ D.H) : e.1 ∈ D.Rows := Finset.mem_image_of_mem _ he
lemma mem_cols {e : ℕ × ℕ} (he : e ∈ D.H) : e.2 ∈ D.Cols := Finset.mem_image_of_mem _ he

lemma ub_mem {e : ℕ × ℕ} (he : e ∈ D.H) : D.ub e.1 ∈ D.S0 :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (D.mem_rows he))
lemma vb_mem {e : ℕ × ℕ} (he : e ∈ D.H) : -D.vb e.2 ∈ D.S0 :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => -D.vb i) (D.mem_cols he))

/-- 一对两端在坐标 `j` 上不同，则 `j` 是两个字母之一。 -/
lemma coord_cases {e : ℕ × ℕ} (he : e ∈ D.C) {j : κ} (hj : D.ub e.1 j ≠ -D.vb e.2 j) :
    j = D.ia (D.inc e).1 ∨ j = D.ib (D.inc e).2 := by
  by_contra hne
  push Not at hne
  have := congrFun (D.sum_eq he) j
  simp only [Pi.add_apply, eU_ne hne.1, eU_ne hne.2, add_zero] at this
  apply hj
  linarith

/-- 两端点组成的点对。 -/
def endPair (e : ℕ × ℕ) : (κ → ℚ) × (κ → ℚ) := (D.ub e.1, -D.vb e.2)

lemma endPair_injOn : Set.InjOn D.endPair D.H := by
  intro e he e' he' h
  simp only [endPair, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext (D.hu_inj (D.mem_rows he) (D.mem_rows he') h.1)
    (D.hv_inj (D.mem_cols he) (D.mem_cols he') h.2)

/-- 两种走法的中间点度数都小于 `q` 的对，至多 `2q N_0 log₂ N_0` 个。 -/
theorem card_low : ((D.C.filter D.Low).card : ℝ) ≤
    2 * q * D.S0.card * Real.logb 2 D.S0.card := by
  set R := (D.C.filter D.Low).image D.endPair with hR
  have hRcard : R.card = (D.C.filter D.Low).card :=
    Finset.card_image_of_injOn (fun e he e' he' h =>
      D.endPair_injOn (D.C_sub (Finset.mem_filter.mp he).1) (D.C_sub (Finset.mem_filter.mp he').1) h)
  rw [← hRcard]
  have hq : (0 : ℝ) ≤ 2 * q := by positivity
  apply cut_bound (fun j (x : κ → ℚ) => x j) (2 * q) hq D.S0.card D.S0 R le_rfl
  · intro pr hpr
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpr
    have heC := (Finset.mem_filter.mp he).1
    exact Finset.mem_product.mpr ⟨D.ub_mem (D.C_sub heC), D.vb_mem (D.C_sub heC)⟩
  · intro pr hpr
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpr
    have heC := (Finset.mem_filter.mp he).1
    refine ⟨D.ia (D.inc e).1, ?_⟩
    show D.ub e.1 (D.ia (D.inc e).1) ≠ -D.vb e.2 (D.ia (D.inc e).1)
    have := congrFun (D.sum_eq heC) (D.ia (D.inc e).1)
    simp only [Pi.add_apply, eU_self, eU_ne (D.iab _ _), add_zero] at this
    intro h; linarith
  · intro x _ j
    -- 以 x 为第一端的对
    set A := R.filter fun pr => pr.1 = x ∧ pr.1 j ≠ pr.2 j with hA
    set B := R.filter fun pr => pr.2 = x ∧ pr.1 j ≠ pr.2 j with hB
    have hsub : (R.filter fun pr => (pr.1 = x ∨ pr.2 = x) ∧ pr.1 j ≠ pr.2 j) ⊆ A ∪ B := by
      intro pr hpr
      have h := Finset.mem_filter.mp hpr
      rcases h.2.1 with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, h1, h.2.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1, h1, h.2.2⟩)
    have hAle : A.card ≤ q := by
      rcases A.eq_empty_or_nonempty with hAe | ⟨pr0, hpr0⟩
      · rw [hAe]; simp
      -- 所有伙伴都在 x - e j 的邻点中，且该点度数小于 q
      have key : ∀ pr ∈ A, pr.2 ∈ nbr D.S0 (x - eU j) ∧ deg D.S0 (x - eU j) < q := by
        intro pr hpr
        obtain ⟨hprR, hx, hj⟩ := Finset.mem_filter.mp hpr
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hprR
        obtain ⟨heC, hlow⟩ := Finset.mem_filter.mp he
        simp only [endPair] at hx hj ⊢
        subst hx
        have hv' : D.vb e.2 = eU (D.ia (D.inc e).1) + eU (D.ib (D.inc e).2) - D.ub e.1 :=
          eq_sub_of_add_eq' (D.sum_eq heC)
        have hv := D.vb_mem (D.C_sub heC)
        rcases D.coord_cases heC hj with hj' | hj'
        · subst hj'
          refine ⟨?_, hlow.1⟩
          simp only [nbr, Finset.mem_filter]
          refine ⟨hv, D.ib (D.inc e).2, Or.inr ?_⟩
          rw [hv']; ring
        · subst hj'
          refine ⟨?_, hlow.2⟩
          simp only [nbr, Finset.mem_filter]
          refine ⟨hv, D.ia (D.inc e).1, Or.inr ?_⟩
          rw [hv']; ring
      have hdeg := (key pr0 hpr0).2
      have hinj : A.card ≤ (nbr D.S0 (x - eU j)).card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro pr hpr; exact (key pr (Finset.mem_coe.mp hpr)).1
        · intro pr hpr pr' hpr' h
          have a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpr)).2.1
          have a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpr')).2.1
          exact Prod.ext (a1.trans a2.symm) h
      unfold deg at hdeg
      omega
    have hBle : B.card ≤ q := by
      rcases B.eq_empty_or_nonempty with hBe | ⟨pr0, hpr0⟩
      · rw [hBe]; simp
      have key : ∀ pr ∈ B, pr.1 ∈ nbr D.S0 (x + eU j) ∧ deg D.S0 (x + eU j) < q := by
        intro pr hpr
        obtain ⟨hprR, hx, hj⟩ := Finset.mem_filter.mp hpr
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hprR
        obtain ⟨heC, hlow⟩ := Finset.mem_filter.mp he
        simp only [endPair] at hx hj ⊢
        subst hx
        have hv' : D.vb e.2 = eU (D.ia (D.inc e).1) + eU (D.ib (D.inc e).2) - D.ub e.1 :=
          eq_sub_of_add_eq' (D.sum_eq heC)
        have hu := D.ub_mem (D.C_sub heC)
        rcases D.coord_cases heC hj with hj' | hj'
        · subst hj'
          have hz : -D.vb e.2 + eU (D.ia (D.inc e).1) = D.z2 e := by unfold z2; rw [hv']; ring
          refine ⟨?_, ?_⟩
          · simp only [nbr, Finset.mem_filter]
            refine ⟨hu, D.ib (D.inc e).2, Or.inl ?_⟩
            rw [hz]; unfold z2; ring
          · rw [hz]; exact hlow.2
        · subst hj'
          have hz : -D.vb e.2 + eU (D.ib (D.inc e).2) = D.z1 e := by unfold z1; rw [hv']; ring
          refine ⟨?_, ?_⟩
          · simp only [nbr, Finset.mem_filter]
            refine ⟨hu, D.ia (D.inc e).1, Or.inl ?_⟩
            rw [hz]; unfold z1; ring
          · rw [hz]; exact hlow.1
      have hdeg := (key pr0 hpr0).2
      have hinj : B.card ≤ (nbr D.S0 (x + eU j)).card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro pr hpr; exact (key pr (Finset.mem_coe.mp hpr)).1
        · intro pr hpr pr' hpr' h
          have a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpr)).2.1
          have a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpr')).2.1
          exact Prod.ext h (a1.trans a2.symm)
      unfold deg at hdeg
      omega
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    have : (R.filter fun pr => (pr.1 = x ∨ pr.2 = x) ∧ pr.1 j ≠ pr.2 j).card ≤ 2 * q := by omega
    exact_mod_cast this

/-! ### 度数至少 `q` 的中间点 `W` -/

/-- 非低的对。 -/
def CH : Finset (ℕ × ℕ) := D.C.filter fun e => ¬ D.Low e

/-- 所选中间点的方向：`true` 表示先减点侧字母（`z = ū_p - ᾱ_a`）。 -/
def oo (e : ℕ × ℕ) : Bool := decide (q ≤ deg D.S0 (D.z1 e))

/-- 所选的中间点。 -/
def zz (e : ℕ × ℕ) : κ → ℚ := if q ≤ deg D.S0 (D.z1 e) then D.z1 e else D.z2 e

lemma zz_deg {e : ℕ × ℕ} (he : e ∈ D.CH) : q ≤ deg D.S0 (D.zz e) := by
  have hl := (Finset.mem_filter.mp he).2
  unfold zz
  split_ifs with h
  · exact h
  · unfold Low at hl; push Not at hl; push Not at h; exact hl h

/-- `W`：所选的中间点（度数都至少 `q`）。 -/
def W : Finset (κ → ℚ) := D.CH.image D.zz

lemma W_deg : ∀ w ∈ D.W, q ≤ deg D.S0 w := by
  intro w hw
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
  exact D.zz_deg he

lemma card_W_le : D.W.card ≤ IncPairs.card := by
  calc D.W.card ≤ D.CH.card := Finset.card_image_le
    _ ≤ D.C.card := Finset.card_filter_le _ _
    _ = _ := D.card_C

/-- `W × S0` 中的相邻对。 -/
def Radj : Finset ((κ → ℚ) × (κ → ℚ)) := (D.W ×ˢ D.S0).filter fun p => Adj p.2 p.1

lemma sum_deg_eq : ∑ w ∈ D.W, deg D.S0 w = D.Radj.card := by
  unfold Radj deg nbr
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.card_filter]

lemma Radj_bound : (D.Radj.card : ℝ) ≤
    4 * (D.W ∪ D.S0).card * Real.logb 2 (D.W ∪ D.S0).card := by
  apply adj_pairs_bound
  · intro p hp
    have := (Finset.mem_filter.mp hp).1
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp this
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
  · intro p hp
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨j, hj.symm⟩

lemma S0_nonempty : D.S0.Nonempty := by
  obtain ⟨x, hx⟩ := IncPairs_nonempty
  exact ⟨_, D.ub_mem (D.pick_spec hx).1⟩

end

end Sec9Data

/-- 第 9.1 节的数值部分：`|W| ≤ N_0` 且度数和小于 `100 N_0 λ`。 -/
lemma W_numeric (q L N Wc S Z : ℝ) (hL : 10 ^ 8 ≤ L) (hZ : 56 ≤ Z) (hq : Z * (1 + L) < q)
    (hN1 : 1 ≤ N) (hW0 : 0 ≤ Wc) (hlogN : Real.logb 2 N ≤ 1000 + 4 * L)
    (hlogW : 0 < Wc → Real.logb 2 (2 * Wc) ≤ 4 + 7 * L)
    (hsum : q * Wc ≤ S) (hS : S ≤ 4 * (Wc + N) * Real.logb 2 (Wc + N)) :
    Wc ≤ N ∧ S ≤ 100 * N * L := by
  have hmono : ∀ x y : ℝ, 0 < x → x ≤ y → Real.logb 2 x ≤ Real.logb 2 y :=
    fun x y hx hxy => Real.logb_le_logb_of_le (by norm_num) hx hxy
  have hq56 : 56 * (1 + L) < q :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hZ (by linarith)) hq
  have hlog_nonneg : 0 ≤ Real.logb 2 (Wc + N) := Real.logb_nonneg (by norm_num) (by linarith)
  have hWN : Wc ≤ N := by
    by_contra hcon
    push Not at hcon
    have hWpos : 0 < Wc := by linarith
    have h1 : Real.logb 2 (Wc + N) ≤ Real.logb 2 (2 * Wc) := hmono _ _ (by linarith) (by linarith)
    have h2 := hlogW hWpos
    have h3 : S ≤ 4 * (2 * Wc) * (4 + 7 * L) := by
      calc S ≤ 4 * (Wc + N) * Real.logb 2 (Wc + N) := hS
        _ ≤ 4 * (2 * Wc) * (4 + 7 * L) := by
          apply mul_le_mul (by linarith) (h1.trans h2) hlog_nonneg (by linarith)
    have h4 : q * Wc ≤ (32 + 56 * L) * Wc := by nlinarith
    have h5 : q ≤ 32 + 56 * L := le_of_mul_le_mul_right h4 hWpos
    linarith
  refine ⟨hWN, ?_⟩
  have h1 : Real.logb 2 (Wc + N) ≤ 1001 + 4 * L := by
    have := hmono (Wc + N) (2 * N) (by linarith) (by linarith)
    have e : Real.logb 2 (2 * N) = 1 + Real.logb 2 N := by
      rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
    linarith
  calc S ≤ 4 * (Wc + N) * Real.logb 2 (Wc + N) := hS
    _ ≤ 4 * (2 * N) * (1001 + 4 * L) := by
        apply mul_le_mul (by linarith) h1 hlog_nonneg (by linarith)
    _ ≤ 100 * N * L := by nlinarith

namespace Sec9Data

noncomputable section

open Classical

variable {κ : Type*} [DecidableEq κ] (D : Sec9Data κ)

lemma logb_S0 : Real.logb 2 (D.S0.card : ℝ) ≤ 1000 + 4 * lam q := by
  have h1 := D.card_S0
  have hN1 : (1 : ℝ) ≤ D.S0.card := by exact_mod_cast D.S0_nonempty.card_pos
  have hqpos : (0 : ℝ) < q := by have := q_prime.pos; exact_mod_cast this
  have h2 : Real.logb 2 (D.S0.card : ℝ) ≤ Real.logb 2 (2 ^ 1000 * (q : ℝ) ^ 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) h1.le
  have e : Real.logb 2 (2 ^ 1000 * (q : ℝ) ^ 4) = 1000 + 4 * lam q := by
    rw [Real.logb_mul (by positivity) (by positivity), logb_q_pow D.h30, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  linarith

/-- 第 9.1 节：`|W| ≤ N_0`，`W ` 的度数和小于 `100 N_0 λ`。 -/
theorem W_bounds : D.W.card ≤ D.S0.card ∧
    ((∑ w ∈ D.W, deg D.S0 w : ℕ) : ℝ) ≤ 100 * D.S0.card * lam q := by
  have hL := lam_big D.h30
  obtain ⟨Zc, hZc, hq⟩ : ∃ Zc : ℝ, 56 ≤ Zc ∧ Zc * (1 + lam q) < q :=
    ⟨2 ^ 1000, le_trans (by norm_num : (56 : ℝ) ≤ 2 ^ 6) (pow_le_pow_right₀ (by norm_num)
      (by norm_num)), q_gt_lam D.h30⟩
  have hN1 : (1 : ℝ) ≤ D.S0.card := by exact_mod_cast D.S0_nonempty.card_pos
  have hqpos : (0 : ℝ) < q := by have := q_prime.pos; exact_mod_cast this
  have hlogN : Real.logb 2 (D.S0.card : ℝ) ≤ 1000 + 4 * lam q := D.logb_S0
  have hlogW : 0 < (D.W.card : ℝ) → Real.logb 2 (2 * D.W.card) ≤ 4 + 7 * lam q := by
    intro hpos
    have hW : (D.W.card : ℝ) ≤ 6 * (q : ℝ) ^ 7 := by
      have h1 : (D.W.card : ℝ) ≤ IncPairs.card := by exact_mod_cast D.card_W_le
      rw [card_IncPairs] at h1
      have hm : (m : ℝ) ≤ 3 * (q : ℝ) ^ 4 := by
        have := m_le_K; have := K_lt
        have : m < 3 * q ^ 4 := by omega
        exact_mod_cast this.le
      have hq1 : (1 : ℝ) ≤ q := by have := q_prime.one_lt; exact_mod_cast this.le
      push_cast at h1
      calc (D.W.card : ℝ) ≤ m * ((q + 1) * q ^ 2) := h1
        _ ≤ (3 * (q : ℝ) ^ 4) * ((q + q) * q ^ 2) := by
            apply mul_le_mul hm _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 6 * (q : ℝ) ^ 7 := by ring
    have h2 : Real.logb 2 (2 * D.W.card) ≤ Real.logb 2 (12 * (q : ℝ) ^ 7) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have e : Real.logb 2 (12 * (q : ℝ) ^ 7) = Real.logb 2 12 + 7 * lam q := by
      rw [Real.logb_mul (by norm_num) (by positivity), logb_q_pow D.h30]; push_cast; ring
    have : Real.logb 2 (12 : ℝ) ≤ 4 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    linarith
  have hsum : (q : ℝ) * D.W.card ≤ ((∑ w ∈ D.W, deg D.S0 w : ℕ) : ℝ) := by
    have : q * D.W.card ≤ ∑ w ∈ D.W, deg D.S0 w := by
      calc q * D.W.card = ∑ w ∈ D.W, q := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum D.W_deg
    exact_mod_cast this
  have hS : ((∑ w ∈ D.W, deg D.S0 w : ℕ) : ℝ) ≤
      4 * (D.W.card + D.S0.card) * Real.logb 2 (D.W.card + D.S0.card) := by
    rw [D.sum_deg_eq]
    refine D.Radj_bound.trans ?_
    have hT : ((D.W ∪ D.S0).card : ℝ) ≤ D.W.card + D.S0.card := by
      exact_mod_cast Finset.card_union_le _ _
    have hT1 : (1 : ℝ) ≤ (D.W ∪ D.S0).card := by
      have : D.S0.card ≤ (D.W ∪ D.S0).card := Finset.card_le_card Finset.subset_union_right
      have : (D.S0.card : ℝ) ≤ (D.W ∪ D.S0).card := by exact_mod_cast this
      linarith
    apply mul_le_mul (by linarith)
      (Real.logb_le_logb_of_le (by norm_num) (by linarith) hT)
      (Real.logb_nonneg (by norm_num) hT1) (by positivity)
  have := W_numeric (q : ℝ) (lam q) D.S0.card D.W.card _ Zc hL hZc hq hN1 (by positivity) hlogN
    hlogW hsum hS
  exact ⟨by exact_mod_cast this.1, this.2⟩

/-! ### 平移组 -/

/-- 组的键：中间点与方向。 -/
def key (e : ℕ × ℕ) : (κ → ℚ) × Bool := (D.zz e, D.oo e)

/-- 组内行字母的坐标。 -/
def rowJ (e : ℕ × ℕ) : κ := if D.oo e then D.ia (D.inc e).1 else D.ib (D.inc e).2

/-- 组内列字母的坐标。 -/
def colJ (e : ℕ × ℕ) : κ := if D.oo e then D.ib (D.inc e).2 else D.ia (D.inc e).1

/-- 式 (31)。 -/
lemma eq31 {e : ℕ × ℕ} (he : e ∈ D.C) :
    D.ub e.1 = eU (D.rowJ e) + D.zz e ∧ D.vb e.2 = eU (D.colJ e) - D.zz e := by
  have hv' : D.vb e.2 = eU (D.ia (D.inc e).1) + eU (D.ib (D.inc e).2) - D.ub e.1 :=
    eq_sub_of_add_eq' (D.sum_eq he)
  unfold rowJ colJ zz oo
  by_cases h : q ≤ deg D.S0 (D.z1 e)
  · simp only [h, decide_true, if_true]
    unfold z1
    constructor
    · ring
    · rw [hv']; ring
  · simp only [h, decide_false, if_false, Bool.false_eq_true]
    unfold z2
    constructor
    · ring
    · rw [hv']; ring

lemma rowJ_ia {e : ℕ × ℕ} (h : D.oo e = true) : D.rowJ e = D.ia (D.inc e).1 := by
  unfold rowJ; rw [if_pos h]
lemma rowJ_ib {e : ℕ × ℕ} (h : D.oo e = false) : D.rowJ e = D.ib (D.inc e).2 := by
  unfold rowJ; rw [if_neg (by simp [h])]
lemma colJ_ib {e : ℕ × ℕ} (h : D.oo e = true) : D.colJ e = D.ib (D.inc e).2 := by
  unfold colJ; rw [if_pos h]
lemma colJ_ia {e : ℕ × ℕ} (h : D.oo e = false) : D.colJ e = D.ia (D.inc e).1 := by
  unfold colJ; rw [if_neg (by simp [h])]

/-- 由行字母坐标可以读出方向。 -/
lemma oo_eq_of_rowJ {e e' : ℕ × ℕ} (h : D.rowJ e = D.rowJ e') : D.oo e = D.oo e' := by
  cases h1 : D.oo e <;> cases h2 : D.oo e'
  · rfl
  · rw [D.rowJ_ib h1, D.rowJ_ia h2] at h; exact absurd h.symm (D.iab _ _)
  · rw [D.rowJ_ia h1, D.rowJ_ib h2] at h; exact absurd h (D.iab _ _)
  · rfl

lemma oo_eq_of_colJ {e e' : ℕ × ℕ} (h : D.colJ e = D.colJ e') : D.oo e = D.oo e' := by
  cases h1 : D.oo e <;> cases h2 : D.oo e'
  · rfl
  · rw [D.colJ_ia h1, D.colJ_ib h2] at h; exact absurd h (D.iab _ _)
  · rw [D.colJ_ib h1, D.colJ_ia h2] at h; exact absurd h.symm (D.iab _ _)
  · rfl

/-- 所有组的键。 -/
def Keys : Finset ((κ → ℚ) × Bool) := D.CH.image D.key

/-- 一组的对、行、列。 -/
def pairsOf (g : (κ → ℚ) × Bool) : Finset (ℕ × ℕ) := D.CH.filter fun e => D.key e = g
def rowsOf (g : (κ → ℚ) × Bool) : Finset ℕ := (D.pairsOf g).image Prod.fst
def colsOf (g : (κ → ℚ) × Bool) : Finset ℕ := (D.pairsOf g).image Prod.snd

lemma CH_sub_C : D.CH ⊆ D.C := Finset.filter_subset _ _

lemma mem_rowsOf {g : (κ → ℚ) × Bool} {p : ℕ} (hp : p ∈ D.rowsOf g) :
    ∃ e ∈ D.CH, D.key e = g ∧ e.1 = p := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2, rfl⟩

lemma mem_colsOf {g : (κ → ℚ) × Bool} {i : ℕ} (hi : i ∈ D.colsOf g) :
    ∃ e ∈ D.CH, D.key e = g ∧ e.2 = i := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2, rfl⟩

/-- 各组行数加列数之和不超过 `W` 的度数和。 -/
theorem group_sum :
    ∑ g ∈ D.Keys, ((D.rowsOf g).card + (D.colsOf g).card) ≤ ∑ w ∈ D.W, deg D.S0 w := by
  rw [D.sum_deg_eq, Finset.sum_add_distrib, ← Finset.card_sigma, ← Finset.card_sigma,
    ← Finset.card_disjSum]
  apply Finset.card_le_card_of_injOn
    (fun x => Sum.elim (fun y : (Σ _ : (κ → ℚ) × Bool, ℕ) => (y.1.1, D.ub y.2))
      (fun y : (Σ _ : (κ → ℚ) × Bool, ℕ) => (y.1.1, -D.vb y.2)) x)
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    rcases x with ⟨g, p⟩ | ⟨g, i⟩
    · rw [Finset.inl_mem_disjSum, Finset.mem_sigma] at hx
      obtain ⟨e, he, hk, rfl⟩ := D.mem_rowsOf hx.2
      dsimp only at hk
      have h31 := D.eq31 (D.CH_sub_C he)
      simp only [Sum.elim_inl, Radj, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, D.ub_mem (D.C_sub (D.CH_sub_C he))⟩, D.rowJ e, Or.inl ?_⟩
      · rw [← hk]; exact Finset.mem_image_of_mem _ he
      · rw [← hk]; simp only [key]; rw [h31.1]; ring
    · rw [Finset.inr_mem_disjSum, Finset.mem_sigma] at hx
      obtain ⟨e, he, hk, rfl⟩ := D.mem_colsOf hx.2
      dsimp only at hk
      have h31 := D.eq31 (D.CH_sub_C he)
      simp only [Sum.elim_inr, Radj, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, D.vb_mem (D.C_sub (D.CH_sub_C he))⟩, D.colJ e, Or.inr ?_⟩
      · rw [← hk]; exact Finset.mem_image_of_mem _ he
      · rw [← hk]; simp only [key]; rw [h31.2]; ring
  · intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rcases x with ⟨g, p⟩ | ⟨g, i⟩ <;> rcases y with ⟨g', p'⟩ | ⟨g', i'⟩
    · rw [Finset.inl_mem_disjSum, Finset.mem_sigma] at hx hy
      simp only [Sum.elim_inl, Prod.mk.injEq] at hxy
      obtain ⟨e, he, hk, rfl⟩ := D.mem_rowsOf hx.2
      dsimp only at hk
      obtain ⟨e', he', hk', rfl⟩ := D.mem_rowsOf hy.2
      dsimp only at hk'
      have hp : e.1 = e'.1 := D.hu_inj (D.mem_rows (D.C_sub (D.CH_sub_C he)))
        (D.mem_rows (D.C_sub (D.CH_sub_C he'))) hxy.2
      have h31 := (D.eq31 (D.CH_sub_C he)).1
      have h31' := (D.eq31 (D.CH_sub_C he')).1
      have hz : D.zz e = D.zz e' := by
        have := congrArg Prod.fst hk; have := congrArg Prod.fst hk'
        simp only [key] at *; rw [← hk, ← hk'] at hxy; exact hxy.1
      have hj : D.rowJ e = D.rowJ e' := by
        rw [hp, hz] at h31; rw [h31] at h31'; exact eU_inj (add_right_cancel h31')
      have ho := D.oo_eq_of_rowJ hj
      have hg : g = g' := by rw [← hk, ← hk']; simp only [key]; rw [hz, ho]
      subst hg
      rw [hp]
    · rw [Finset.inl_mem_disjSum, Finset.mem_sigma] at hx
      rw [Finset.inr_mem_disjSum, Finset.mem_sigma] at hy
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
      exfalso
      obtain ⟨e, he, hk, rfl⟩ := D.mem_rowsOf hx.2
      dsimp only at hk
      obtain ⟨e', he', hk', rfl⟩ := D.mem_colsOf hy.2
      dsimp only at hk'
      have h31 := (D.eq31 (D.CH_sub_C he)).1
      have h31' := (D.eq31 (D.CH_sub_C he')).2
      have hz : D.zz e = D.zz e' := by
        simp only [key] at hk hk'; rw [← hk, ← hk'] at hxy; exact hxy.1
      rw [hxy.2, h31', hz] at h31
      have := congrFun h31 (D.rowJ e)
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, eU_self] at this
      have h0 : (0 : ℚ) ≤ eU (D.colJ e') (D.rowJ e) := by rw [eU_apply]; split_ifs <;> norm_num
      linarith
    · rw [Finset.inr_mem_disjSum, Finset.mem_sigma] at hx
      rw [Finset.inl_mem_disjSum, Finset.mem_sigma] at hy
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hxy
      exfalso
      obtain ⟨e, he, hk, rfl⟩ := D.mem_colsOf hx.2
      dsimp only at hk
      obtain ⟨e', he', hk', rfl⟩ := D.mem_rowsOf hy.2
      dsimp only at hk'
      have h31 := (D.eq31 (D.CH_sub_C he)).2
      have h31' := (D.eq31 (D.CH_sub_C he')).1
      have hz : D.zz e = D.zz e' := by
        simp only [key] at hk hk'; rw [← hk, ← hk'] at hxy; exact hxy.1
      rw [← hxy.2, h31, hz] at h31'
      have := congrFun h31' (D.rowJ e')
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, eU_self] at this
      have h0 : (0 : ℚ) ≤ eU (D.colJ e) (D.rowJ e') := by rw [eU_apply]; split_ifs <;> norm_num
      linarith
    · rw [Finset.inr_mem_disjSum, Finset.mem_sigma] at hx hy
      simp only [Sum.elim_inr, Prod.mk.injEq, neg_inj] at hxy
      obtain ⟨e, he, hk, rfl⟩ := D.mem_colsOf hx.2
      dsimp only at hk
      obtain ⟨e', he', hk', rfl⟩ := D.mem_colsOf hy.2
      dsimp only at hk'
      have hi : e.2 = e'.2 := D.hv_inj (D.mem_cols (D.C_sub (D.CH_sub_C he)))
        (D.mem_cols (D.C_sub (D.CH_sub_C he'))) hxy.2
      have h31 := (D.eq31 (D.CH_sub_C he)).2
      have h31' := (D.eq31 (D.CH_sub_C he')).2
      have hz : D.zz e = D.zz e' := by
        simp only [key] at hk hk'; rw [← hk, ← hk'] at hxy; exact hxy.1
      have hj : D.colJ e = D.colJ e' := by
        rw [hi, hz] at h31; rw [h31] at h31'; exact eU_inj (sub_left_injective h31')
      have ho := D.oo_eq_of_colJ hj
      have hg : g = g' := by rw [← hk, ← hk']; simp only [key]; rw [hz, ho]
      subst hg
      rw [hi]

lemma key_fst {e : ℕ × ℕ} {g : (κ → ℚ) × Bool} (h : D.key e = g) : D.zz e = g.1 := by
  rw [← h]; rfl
lemma key_snd {e : ℕ × ℕ} {g : (κ → ℚ) × Bool} (h : D.key e = g) : D.oo e = g.2 := by
  rw [← h]; rfl

/-- 不同的两组至多共一行。 -/
lemma rows_inter {g g' : (κ → ℚ) × Bool} (hne : g ≠ g') {p₁ p₂ : ℕ}
    (h₁ : p₁ ∈ D.rowsOf g) (h₁' : p₁ ∈ D.rowsOf g') (h₂ : p₂ ∈ D.rowsOf g)
    (h₂' : p₂ ∈ D.rowsOf g') : p₁ = p₂ := by
  obtain ⟨e1, he1, hk1, rfl⟩ := D.mem_rowsOf h₁
  obtain ⟨e1', he1', hk1', hp1⟩ := D.mem_rowsOf h₁'
  obtain ⟨e2, he2, hk2, rfl⟩ := D.mem_rowsOf h₂
  obtain ⟨e2', he2', hk2', hp2⟩ := D.mem_rowsOf h₂'
  have a1 := (D.eq31 (D.CH_sub_C he1)).1
  have a1' := (D.eq31 (D.CH_sub_C he1')).1
  have a2 := (D.eq31 (D.CH_sub_C he2)).1
  have a2' := (D.eq31 (D.CH_sub_C he2')).1
  rw [hp1] at a1'
  rw [hp2] at a2'
  rw [D.key_fst hk1] at a1
  rw [D.key_fst hk1'] at a1'
  rw [D.key_fst hk2] at a2
  rw [D.key_fst hk2'] at a2'
  have hsum : eU (D.rowJ e1) + eU (D.rowJ e2') = eU (D.rowJ e2) + eU (D.rowJ e1') := by
    have : eU (D.rowJ e1) - eU (D.rowJ e1') = eU (D.rowJ e2) - eU (D.rowJ e2') := by
      have x1 : eU (D.rowJ e1) - eU (D.rowJ e1') = g'.1 - g.1 := by
        have := a1.symm.trans a1'; rw [← sub_eq_zero] at this ⊢; rw [← this]; ring
      have x2 : eU (D.rowJ e2) - eU (D.rowJ e2') = g'.1 - g.1 := by
        have := a2.symm.trans a2'; rw [← sub_eq_zero] at this ⊢; rw [← this]; ring
      rw [x1, x2]
    rw [← sub_eq_zero] at this ⊢; rw [← this]; ring
  rcases eU_add_eq hsum with ⟨c1, _⟩ | ⟨c1, _⟩
  · exact D.hu_inj (D.mem_rows (D.C_sub (D.CH_sub_C he1))) (D.mem_rows (D.C_sub (D.CH_sub_C he2)))
      (by rw [a1, a2, c1])
  · exfalso; apply hne
    have hz : g.1 = g'.1 := by rw [c1] at a1; rw [a1] at a1'; exact add_left_cancel a1'
    have ho : g.2 = g'.2 := by
      rw [← D.key_snd hk1, ← D.key_snd hk1']; exact D.oo_eq_of_rowJ c1
    exact Prod.ext hz ho

/-- 不同的两组至多共一列。 -/
lemma cols_inter {g g' : (κ → ℚ) × Bool} (hne : g ≠ g') {i₁ i₂ : ℕ}
    (h₁ : i₁ ∈ D.colsOf g) (h₁' : i₁ ∈ D.colsOf g') (h₂ : i₂ ∈ D.colsOf g)
    (h₂' : i₂ ∈ D.colsOf g') : i₁ = i₂ := by
  obtain ⟨e1, he1, hk1, rfl⟩ := D.mem_colsOf h₁
  obtain ⟨e1', he1', hk1', hp1⟩ := D.mem_colsOf h₁'
  obtain ⟨e2, he2, hk2, rfl⟩ := D.mem_colsOf h₂
  obtain ⟨e2', he2', hk2', hp2⟩ := D.mem_colsOf h₂'
  have a1 := (D.eq31 (D.CH_sub_C he1)).2
  have a1' := (D.eq31 (D.CH_sub_C he1')).2
  have a2 := (D.eq31 (D.CH_sub_C he2)).2
  have a2' := (D.eq31 (D.CH_sub_C he2')).2
  rw [hp1] at a1'
  rw [hp2] at a2'
  rw [D.key_fst hk1] at a1
  rw [D.key_fst hk1'] at a1'
  rw [D.key_fst hk2] at a2
  rw [D.key_fst hk2'] at a2'
  have hsum : eU (D.colJ e1) + eU (D.colJ e2') = eU (D.colJ e2) + eU (D.colJ e1') := by
    have x1 : eU (D.colJ e1) - eU (D.colJ e1') = g.1 - g'.1 := by
      have := a1.symm.trans a1'; rw [← sub_eq_zero] at this ⊢; rw [← this]; ring
    have x2 : eU (D.colJ e2) - eU (D.colJ e2') = g.1 - g'.1 := by
      have := a2.symm.trans a2'; rw [← sub_eq_zero] at this ⊢; rw [← this]; ring
    have : eU (D.colJ e1) - eU (D.colJ e1') = eU (D.colJ e2) - eU (D.colJ e2') := by rw [x1, x2]
    rw [← sub_eq_zero] at this ⊢; rw [← this]; ring
  rcases eU_add_eq hsum with ⟨c1, _⟩ | ⟨c1, _⟩
  · exact D.hv_inj (D.mem_cols (D.C_sub (D.CH_sub_C he1))) (D.mem_cols (D.C_sub (D.CH_sub_C he2)))
      (by rw [a1, a2, c1])
  · exfalso; apply hne
    have hz : g.1 = g'.1 := by
      rw [c1] at a1; rw [a1] at a1'
      have := sub_right_injective a1'
      exact this
    have ho : g.2 = g'.2 := by
      rw [← D.key_snd hk1, ← D.key_snd hk1']; exact D.oo_eq_of_colJ c1
    exact Prod.ext hz ho

/-- 一组中同一行的对至多 `(q+1)q²` 个（行字母固定，各对代表不同关联）。 -/
lemma card_row_in_group (g : (κ → ℚ) × Bool) (p : ℕ) :
    ((D.pairsOf g).filter fun e => e.1 = p).card ≤ (q + 1) * q ^ 2 := by
  rcases ((D.pairsOf g).filter fun e => e.1 = p).eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · rw [h]; simp
  have he0' := Finset.mem_filter.mp he0
  have he0P := Finset.mem_filter.mp he0'.1
  -- 同一组同一行的对有相同的行字母坐标
  have hrow : ∀ e ∈ (D.pairsOf g).filter (fun e => e.1 = p), D.rowJ e = D.rowJ e0 ∧ D.oo e = D.oo e0 := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have heP := Finset.mem_filter.mp he'.1
    have a := (D.eq31 (D.CH_sub_C heP.1)).1
    have a0 := (D.eq31 (D.CH_sub_C he0P.1)).1
    rw [he'.2, D.key_fst heP.2] at a
    rw [he0'.2, D.key_fst he0P.2] at a0
    have : D.rowJ e = D.rowJ e0 := eU_inj (add_right_cancel (a.symm.trans a0))
    exact ⟨this, D.oo_eq_of_rowJ this⟩
  have hinj : Set.InjOn D.inc ((D.pairsOf g).filter fun e => e.1 = p) := by
    intro e he e' he' h
    exact D.inc_injOn (D.CH_sub_C (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
      (D.CH_sub_C (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1) h
  cases ho : D.oo e0
  · -- 列字母为点侧，行字母为线侧：固定 (inc e).2
    calc _ ≤ (univ.filter fun a : PLab => Inc a.1 (D.inc e0).2.1).card := by
          apply Finset.card_le_card_of_injOn (fun e => (D.inc e).1)
          · intro e he
            obtain ⟨hr, hoe⟩ := hrow e (Finset.mem_coe.mp he)
            rw [D.rowJ_ib (hoe.trans ho), D.rowJ_ib ho] at hr
            have hb := D.ib_inj hr
            have hinc := (D.inc_spec (D.C_sub (D.CH_sub_C (Finset.mem_filter.mp
              (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1))).1
            simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hb]; exact hinc
          · intro e he e' he' h
            apply hinj he he'
            obtain ⟨hr, hoe⟩ := hrow e (Finset.mem_coe.mp he)
            obtain ⟨hr', hoe'⟩ := hrow e' (Finset.mem_coe.mp he')
            rw [D.rowJ_ib (hoe.trans ho), D.rowJ_ib ho] at hr
            rw [D.rowJ_ib (hoe'.trans ho), D.rowJ_ib ho] at hr'
            exact Prod.ext h ((D.ib_inj hr).trans (D.ib_inj hr').symm)
      _ = _ := deg_llab _
  · calc _ ≤ (univ.filter fun b : LLab => Inc (D.inc e0).1.1 b.1).card := by
          apply Finset.card_le_card_of_injOn (fun e => (D.inc e).2)
          · intro e he
            obtain ⟨hr, hoe⟩ := hrow e (Finset.mem_coe.mp he)
            rw [D.rowJ_ia (hoe.trans ho), D.rowJ_ia ho] at hr
            have ha := D.ia_inj hr
            have hinc := (D.inc_spec (D.C_sub (D.CH_sub_C (Finset.mem_filter.mp
              (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1))).1
            simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← ha]; exact hinc
          · intro e he e' he' h
            apply hinj he he'
            obtain ⟨hr, hoe⟩ := hrow e (Finset.mem_coe.mp he)
            obtain ⟨hr', hoe'⟩ := hrow e' (Finset.mem_coe.mp he')
            rw [D.rowJ_ia (hoe.trans ho), D.rowJ_ia ho] at hr
            rw [D.rowJ_ia (hoe'.trans ho), D.rowJ_ia ho] at hr'
            exact Prod.ext ((D.ia_inj hr).trans (D.ia_inj hr').symm) h
      _ = _ := deg_plab _

/-- 一组中同一列的对至多 `(q+1)q²` 个。 -/
lemma card_col_in_group (g : (κ → ℚ) × Bool) (i : ℕ) :
    ((D.pairsOf g).filter fun e => e.2 = i).card ≤ (q + 1) * q ^ 2 := by
  rcases ((D.pairsOf g).filter fun e => e.2 = i).eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · rw [h]; simp
  have he0' := Finset.mem_filter.mp he0
  have he0P := Finset.mem_filter.mp he0'.1
  have hcol : ∀ e ∈ (D.pairsOf g).filter (fun e => e.2 = i), D.colJ e = D.colJ e0 ∧ D.oo e = D.oo e0 := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have heP := Finset.mem_filter.mp he'.1
    have a := (D.eq31 (D.CH_sub_C heP.1)).2
    have a0 := (D.eq31 (D.CH_sub_C he0P.1)).2
    rw [he'.2, D.key_fst heP.2] at a
    rw [he0'.2, D.key_fst he0P.2] at a0
    have : D.colJ e = D.colJ e0 := eU_inj (sub_left_injective (a.symm.trans a0))
    exact ⟨this, D.oo_eq_of_colJ this⟩
  have hinj : Set.InjOn D.inc ((D.pairsOf g).filter fun e => e.2 = i) := by
    intro e he e' he' h
    exact D.inc_injOn (D.CH_sub_C (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
      (D.CH_sub_C (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1) h
  cases ho : D.oo e0
  · calc _ ≤ (univ.filter fun b : LLab => Inc (D.inc e0).1.1 b.1).card := by
          apply Finset.card_le_card_of_injOn (fun e => (D.inc e).2)
          · intro e he
            obtain ⟨hr, hoe⟩ := hcol e (Finset.mem_coe.mp he)
            rw [D.colJ_ia (hoe.trans ho), D.colJ_ia ho] at hr
            have ha := D.ia_inj hr
            have hinc := (D.inc_spec (D.C_sub (D.CH_sub_C (Finset.mem_filter.mp
              (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1))).1
            simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← ha]; exact hinc
          · intro e he e' he' h
            apply hinj he he'
            obtain ⟨hr, hoe⟩ := hcol e (Finset.mem_coe.mp he)
            obtain ⟨hr', hoe'⟩ := hcol e' (Finset.mem_coe.mp he')
            rw [D.colJ_ia (hoe.trans ho), D.colJ_ia ho] at hr
            rw [D.colJ_ia (hoe'.trans ho), D.colJ_ia ho] at hr'
            exact Prod.ext ((D.ia_inj hr).trans (D.ia_inj hr').symm) h
      _ = _ := deg_plab _
  · calc _ ≤ (univ.filter fun a : PLab => Inc a.1 (D.inc e0).2.1).card := by
          apply Finset.card_le_card_of_injOn (fun e => (D.inc e).1)
          · intro e he
            obtain ⟨hr, hoe⟩ := hcol e (Finset.mem_coe.mp he)
            rw [D.colJ_ib (hoe.trans ho), D.colJ_ib ho] at hr
            have hb := D.ib_inj hr
            have hinc := (D.inc_spec (D.C_sub (D.CH_sub_C (Finset.mem_filter.mp
              (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1))).1
            simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hinc
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hb]; exact hinc
          · intro e he e' he' h
            apply hinj he he'
            obtain ⟨hr, hoe⟩ := hcol e (Finset.mem_coe.mp he)
            obtain ⟨hr', hoe'⟩ := hcol e' (Finset.mem_coe.mp he')
            rw [D.colJ_ib (hoe.trans ho), D.colJ_ib ho] at hr
            rw [D.colJ_ib (hoe'.trans ho), D.colJ_ib ho] at hr'
            exact Prod.ext h ((D.ib_inj hr).trans (D.ib_inj hr').symm)
      _ = _ := deg_llab _

/-! ### 删去小组与属于多组的端点 -/


/-- 两侧各至少 `q^{11/4}` 个端点的组。 -/
def Big : Finset ((κ → ℚ) × Bool) :=
  D.Keys.filter fun g => Xg ≤ (D.rowsOf g).card ∧ Xg ≤ (D.colsOf g).card

lemma pairsOf_sub (g : (κ → ℚ) × Bool) : D.pairsOf g ⊆ D.rowsOf g ×ˢ D.colsOf g := by
  intro e he
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩


/-- 小组中的对至多 `q^{11/4} Σ (行数 + 列数)`。 -/
theorem card_small :
    ((D.CH.filter fun e => D.key e ∉ D.Big).card : ℝ) ≤
      Xg * ∑ g ∈ D.Keys, (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) := by
  have hsub : (D.CH.filter fun e => D.key e ∉ D.Big) ⊆
      (D.Keys.filter fun g => g ∉ D.Big).biUnion D.pairsOf := by
    intro e he
    have he' := Finset.mem_filter.mp he
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨D.key e, ⟨Finset.mem_image_of_mem _ he'.1, he'.2⟩, Finset.mem_filter.mpr ⟨he'.1, rfl⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ g ∈ D.Keys.filter (fun g => g ∉ D.Big), ((D.pairsOf g).card : ℝ) ≤
      Xg * (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hp : ((D.pairsOf g).card : ℝ) ≤ (D.rowsOf g).card * (D.colsOf g).card := by
      have := Finset.card_le_card (D.pairsOf_sub g)
      rw [Finset.card_product] at this
      exact_mod_cast this
    have hsmall : ((D.rowsOf g).card : ℝ) < Xg ∨ ((D.colsOf g).card : ℝ) < Xg := by
      by_contra hcon
      push Not at hcon
      exact hg'.2 (Finset.mem_filter.mpr ⟨hg'.1, hcon.1, hcon.2⟩)
    push_cast
    have h0r : (0 : ℝ) ≤ (D.rowsOf g).card := by positivity
    have h0c : (0 : ℝ) ≤ (D.colsOf g).card := by positivity
    rcases hsmall with h | h
    · nlinarith
    · nlinarith
  calc ((D.CH.filter fun e => D.key e ∉ D.Big).card : ℝ)
      ≤ ∑ g ∈ D.Keys.filter (fun g => g ∉ D.Big), ((D.pairsOf g).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ g ∈ D.Keys.filter (fun g => g ∉ D.Big),
          Xg * (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) := Finset.sum_le_sum h2
    _ ≤ ∑ g ∈ D.Keys, Xg * (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun g _ _ => mul_nonneg Xg_nonneg (by positivity))
    _ = _ := by rw [Finset.mul_sum]

/-- 大组个数乘 `q^{11/4}` 不超过行数和。 -/
theorem card_Big :
    (D.Big.card : ℝ) * Xg ≤ ∑ g ∈ D.Keys, (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) := by
  calc (D.Big.card : ℝ) * Xg = ∑ g ∈ D.Big, Xg := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ g ∈ D.Big, (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) := by
        apply Finset.sum_le_sum; intro g hg
        have := (Finset.mem_filter.mp hg).2.1
        push_cast; have : (0 : ℝ) ≤ (D.colsOf g).card := by positivity
        linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun g _ _ => by positivity)

/-- 属于至少两个大组的行、列。 -/
def MultiR : Finset ℕ := D.Big.offDiag.biUnion fun gg => D.rowsOf gg.1 ∩ D.rowsOf gg.2
def MultiC : Finset ℕ := D.Big.offDiag.biUnion fun gg => D.colsOf gg.1 ∩ D.colsOf gg.2

/-- 一个大组中属于多组的行至多 `|Big|` 个。 -/
lemma card_rows_multi {g : (κ → ℚ) × Bool} (hg : g ∈ D.Big) :
    (D.rowsOf g ∩ D.MultiR).card ≤ D.Big.card := by
  have hsub : D.rowsOf g ∩ D.MultiR ⊆ (D.Big.erase g).biUnion fun g' => D.rowsOf g ∩ D.rowsOf g' := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
    simp only [MultiR, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_inter] at hp2
    obtain ⟨⟨g1, g2⟩, ⟨h1, h2, hne⟩, hr1, hr2⟩ := hp2
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    by_cases hg1 : g1 = g
    · exact ⟨g2, ⟨fun h => hne (hg1.trans h.symm), h2⟩, hp1, hr2⟩
    · exact ⟨g1, ⟨hg1, h1⟩, hp1, hr1⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ g' ∈ D.Big.erase g, (D.rowsOf g ∩ D.rowsOf g').card := Finset.card_biUnion_le
    _ ≤ ∑ g' ∈ D.Big.erase g, 1 := by
        apply Finset.sum_le_sum; intro g' hg'
        apply Finset.card_le_one.mpr
        intro p hp p' hp'
        have hne : g ≠ g' := fun h => (Finset.mem_erase.mp hg').1 h.symm
        exact D.rows_inter hne (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
          (Finset.mem_inter.mp hp').1 (Finset.mem_inter.mp hp').2
    _ ≤ D.Big.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact Finset.card_erase_le

lemma card_cols_multi {g : (κ → ℚ) × Bool} (hg : g ∈ D.Big) :
    (D.colsOf g ∩ D.MultiC).card ≤ D.Big.card := by
  have hsub : D.colsOf g ∩ D.MultiC ⊆ (D.Big.erase g).biUnion fun g' => D.colsOf g ∩ D.colsOf g' := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
    simp only [MultiC, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_inter] at hp2
    obtain ⟨⟨g1, g2⟩, ⟨h1, h2, hne⟩, hr1, hr2⟩ := hp2
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    by_cases hg1 : g1 = g
    · exact ⟨g2, ⟨fun h => hne (hg1.trans h.symm), h2⟩, hp1, hr2⟩
    · exact ⟨g1, ⟨hg1, h1⟩, hp1, hr1⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ g' ∈ D.Big.erase g, (D.colsOf g ∩ D.colsOf g').card := Finset.card_biUnion_le
    _ ≤ ∑ g' ∈ D.Big.erase g, 1 := by
        apply Finset.sum_le_sum; intro g' hg'
        apply Finset.card_le_one.mpr
        intro p hp p' hp'
        have hne : g ≠ g' := fun h => (Finset.mem_erase.mp hg').1 h.symm
        exact D.cols_inter hne (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
          (Finset.mem_inter.mp hp').1 (Finset.mem_inter.mp hp').2
    _ ≤ D.Big.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact Finset.card_erase_le

/-- 大组中端点属于多组的对，至多 `2 |Big|² (q+1)q²` 个。 -/
theorem card_multi :
    (D.CH.filter fun e => D.key e ∈ D.Big ∧ (e.1 ∈ D.MultiR ∨ e.2 ∈ D.MultiC)).card ≤
      2 * D.Big.card ^ 2 * ((q + 1) * q ^ 2) := by
  have hsub : (D.CH.filter fun e => D.key e ∈ D.Big ∧ (e.1 ∈ D.MultiR ∨ e.2 ∈ D.MultiC)) ⊆
      (D.Big.biUnion fun g => (D.rowsOf g ∩ D.MultiR).biUnion fun p =>
        (D.pairsOf g).filter fun e => e.1 = p) ∪
      (D.Big.biUnion fun g => (D.colsOf g ∩ D.MultiC).biUnion fun i =>
        (D.pairsOf g).filter fun e => e.2 = i) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have hpe : e ∈ D.pairsOf (D.key e) := Finset.mem_filter.mpr ⟨he'.1, rfl⟩
    rcases he'.2.2 with h | h
    · refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter]
      exact ⟨D.key e, he'.2.1, e.1, ⟨Finset.mem_image_of_mem _ hpe, h⟩, hpe, rfl⟩
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter]
      exact ⟨D.key e, he'.2.1, e.2, ⟨Finset.mem_image_of_mem _ hpe, h⟩, hpe, rfl⟩
  have hA : (D.Big.biUnion fun g => (D.rowsOf g ∩ D.MultiR).biUnion fun p =>
      (D.pairsOf g).filter fun e => e.1 = p).card ≤ D.Big.card ^ 2 * ((q + 1) * q ^ 2) := by
    calc _ ≤ ∑ g ∈ D.Big, ((D.rowsOf g ∩ D.MultiR).biUnion fun p =>
          (D.pairsOf g).filter fun e => e.1 = p).card := Finset.card_biUnion_le
      _ ≤ ∑ g ∈ D.Big, D.Big.card * ((q + 1) * q ^ 2) := by
          apply Finset.sum_le_sum; intro g hg
          calc _ ≤ ∑ p ∈ D.rowsOf g ∩ D.MultiR, ((D.pairsOf g).filter fun e => e.1 = p).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ p ∈ D.rowsOf g ∩ D.MultiR, ((q + 1) * q ^ 2) :=
                Finset.sum_le_sum (fun p _ => D.card_row_in_group g p)
            _ = (D.rowsOf g ∩ D.MultiR).card * ((q + 1) * q ^ 2) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ _ := Nat.mul_le_mul_right _ (D.card_rows_multi hg)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hB : (D.Big.biUnion fun g => (D.colsOf g ∩ D.MultiC).biUnion fun i =>
      (D.pairsOf g).filter fun e => e.2 = i).card ≤ D.Big.card ^ 2 * ((q + 1) * q ^ 2) := by
    calc _ ≤ ∑ g ∈ D.Big, ((D.colsOf g ∩ D.MultiC).biUnion fun i =>
          (D.pairsOf g).filter fun e => e.2 = i).card := Finset.card_biUnion_le
      _ ≤ ∑ g ∈ D.Big, D.Big.card * ((q + 1) * q ^ 2) := by
          apply Finset.sum_le_sum; intro g hg
          calc _ ≤ ∑ i ∈ D.colsOf g ∩ D.MultiC, ((D.pairsOf g).filter fun e => e.2 = i).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ i ∈ D.colsOf g ∩ D.MultiC, ((q + 1) * q ^ 2) :=
                Finset.sum_le_sum (fun i _ => D.card_col_in_group g i)
            _ = (D.colsOf g ∩ D.MultiC).card * ((q + 1) * q ^ 2) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ _ := Nat.mul_le_mul_right _ (D.card_cols_multi hg)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := add_le_add hA hB
    _ = _ := by ring

/-! ### 第 9.2 节：带常数项的列 -/

lemma inc_mem {e : ℕ × ℕ} (he : e ∈ D.H) : Inc (D.inc e).1.1 (D.inc e).2.1 := by
  have := (D.inc_spec he).1
  simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

/-- 带常数项的列：`v̄_i = ᾱ_{a'} + β̄_{b'}`。 -/
lemma vb_const {i : ℕ} (h : (0, i) ∈ D.H) :
    D.vb i = eU (D.ia (D.inc (0, i)).1) + eU (D.ib (D.inc (0, i)).2) := by
  have := (D.inc_spec h).2
  simp only [D.hu0, zero_add] at this
  exact this

lemma pairsOf_mem {g : (κ → ℚ) × Bool} {e : ℕ × ℕ} (he : e ∈ D.pairsOf g) :
    e ∈ D.C ∧ D.zz e = g.1 ∧ D.oo e = g.2 := by
  have h := Finset.mem_filter.mp he
  exact ⟨D.CH_sub_C h.1, D.key_fst h.2, D.key_snd h.2⟩

/-- 同组中行相同则行的关联字母相同。 -/
lemma rowJ_eq_of_row {g : (κ → ℚ) × Bool} {e e' : ℕ × ℕ} (he : e ∈ D.pairsOf g)
    (he' : e' ∈ D.pairsOf g) (h : e.1 = e'.1) : D.rowJ e = D.rowJ e' := by
  have a := (D.eq31 (D.pairsOf_mem he).1).1
  have a' := (D.eq31 (D.pairsOf_mem he').1).1
  rw [(D.pairsOf_mem he).2.1] at a
  rw [(D.pairsOf_mem he').2.1, ← h] at a'
  exact eU_inj (add_right_cancel (a.symm.trans a'))

/-- 同组中列字母相同则列相同。 -/
lemma col_eq_of_colJ {g : (κ → ℚ) × Bool} {e e' : ℕ × ℕ} (he : e ∈ D.pairsOf g)
    (he' : e' ∈ D.pairsOf g) (h : D.colJ e = D.colJ e') : e.2 = e'.2 := by
  have a := (D.eq31 (D.pairsOf_mem he).1).2
  have a' := (D.eq31 (D.pairsOf_mem he').1).2
  rw [(D.pairsOf_mem he).2.1] at a
  rw [(D.pairsOf_mem he').2.1, ← h] at a'
  exact D.hv_inj (D.mem_cols (D.C_sub (D.pairsOf_mem he).1))
    (D.mem_cols (D.C_sub (D.pairsOf_mem he').1)) (a.trans a'.symm)

/-- 同组中行字母相同则行相同。 -/
lemma row_eq_of_rowJ {g : (κ → ℚ) × Bool} {e e' : ℕ × ℕ} (he : e ∈ D.pairsOf g)
    (he' : e' ∈ D.pairsOf g) (h : D.rowJ e = D.rowJ e') : e.1 = e'.1 := by
  have a := (D.eq31 (D.pairsOf_mem he).1).1
  have a' := (D.eq31 (D.pairsOf_mem he').1).1
  rw [(D.pairsOf_mem he).2.1] at a
  rw [(D.pairsOf_mem he').2.1, ← h] at a'
  exact D.hu_inj (D.mem_rows (D.C_sub (D.pairsOf_mem he).1))
    (D.mem_rows (D.C_sub (D.pairsOf_mem he').1)) (a.trans a'.symm)

lemma eU_coord_le (j j' : κ) : eU j j' ≤ 1 := by rw [eU_apply]; split_ifs <;> norm_num
lemma eU_coord_nonneg (j j' : κ) : 0 ≤ eU j j' := by rw [eU_apply]; split_ifs <;> norm_num

/-- 第 9.2 节：一组中列带常数项的对至多 `(q+1)q² + q²(行数 + 列数)` 个。 -/
theorem card_const (g : (κ → ℚ) × Bool) :
    ((D.pairsOf g).filter fun e => (0, e.2) ∈ D.H).card ≤
      (q + 1) * q ^ 2 + q ^ 2 * ((D.rowsOf g).card + (D.colsOf g).card) := by
  set Pc := (D.pairsOf g).filter fun e => (0, e.2) ∈ D.H with hPc
  have hPc_mem : ∀ e ∈ Pc, e ∈ D.pairsOf g ∧ (0, e.2) ∈ D.H := fun e he => Finset.mem_filter.mp he
  -- 列字母、常数项字母
  set bL : ℕ × ℕ → κ := fun e => D.colJ e with hbL
  set Ty1 := Pc.filter fun e => D.colJ e ≠
    (if g.2 then D.ib (D.inc (0, e.2)).2 else D.ia (D.inc (0, e.2)).1) with hTy1
  set Ty2 := Pc.filter fun e => D.colJ e =
    (if g.2 then D.ib (D.inc (0, e.2)).2 else D.ia (D.inc (0, e.2)).1) with hTy2
  have hsplit : Pc ⊆ Ty1 ∪ Ty2 := by
    intro e he
    by_cases h : D.colJ e = (if g.2 then D.ib (D.inc (0, e.2)).2 else D.ia (D.inc (0, e.2)).1)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
  -- z 与常数项的关系：z = e(colJ) - e(a') - e(b')
  have hz : ∀ e ∈ Pc, g.1 = eU (D.colJ e) - (eU (D.ia (D.inc (0, e.2)).1) +
      eU (D.ib (D.inc (0, e.2)).2)) := by
    intro e he
    obtain ⟨hp, h0⟩ := hPc_mem e he
    have a := (D.eq31 (D.pairsOf_mem hp).1).2
    rw [(D.pairsOf_mem hp).2.1, D.vb_const h0] at a
    rw [a]; ring
  -- 第一类至多一列
  have hTy1 : Ty1.card ≤ (q + 1) * q ^ 2 := by
    rcases Ty1.eq_empty_or_nonempty with h | ⟨e0, he0⟩
    · rw [h]; simp
    have hsub : Ty1 ⊆ (D.pairsOf g).filter fun e => e.2 = e0.2 := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have he0' := Finset.mem_filter.mp he0
      refine Finset.mem_filter.mpr ⟨(hPc_mem e he'.1).1, ?_⟩
      apply D.col_eq_of_colJ (hPc_mem e he'.1).1 (hPc_mem e0 he0'.1).1
      -- 在 colJ e0 处比较 z 的两个表达式
      have z1 := hz e he'.1
      have z2 := hz e0 he0'.1
      have hoe := (D.pairsOf_mem (hPc_mem e he'.1).1).2.2
      have hoe0 := (D.pairsOf_mem (hPc_mem e0 he0'.1).1).2.2
      have c := congrFun (z1.symm.trans z2) (D.colJ e0)
      simp only [Pi.sub_apply, Pi.add_apply, eU_self] at c
      by_contra hne
      rw [eU_ne (Ne.symm hne)] at c
      have hne0 := he0'.2
      cases hg2 : g.2
      · -- 列字母为点侧
        rw [hg2] at hne0
        simp only [Bool.false_eq_true, if_false] at hne0
        rw [D.colJ_ia (hoe0.trans hg2)] at hne0 c
        have t1 : eU (D.ib (D.inc (0, e0.2)).2) (D.ia (D.inc e0).1) = 0 := eU_ne (D.iab _ _)
        have t2 : eU (D.ia (D.inc (0, e0.2)).1) (D.ia (D.inc e0).1) = 0 := eU_ne hne0
        rw [t1, t2] at c
        have := eU_coord_nonneg (D.ia (D.inc (0, e.2)).1) (D.ia (D.inc e0).1)
        have := eU_coord_nonneg (D.ib (D.inc (0, e.2)).2) (D.ia (D.inc e0).1)
        linarith
      · rw [hg2] at hne0
        simp only [if_true] at hne0
        rw [D.colJ_ib (hoe0.trans hg2)] at hne0 c
        have t1 : eU (D.ia (D.inc (0, e0.2)).1) (D.ib (D.inc e0).2) = 0 := eU_ne (D.iab _ _).symm
        have t2 : eU (D.ib (D.inc (0, e0.2)).2) (D.ib (D.inc e0).2) = 0 := eU_ne hne0
        rw [t1, t2] at c
        have := eU_coord_nonneg (D.ia (D.inc (0, e.2)).1) (D.ib (D.inc e0).2)
        have := eU_coord_nonneg (D.ib (D.inc (0, e.2)).2) (D.ib (D.inc e0).2)
        linarith
    exact (Finset.card_le_card hsub).trans (D.card_col_in_group g e0.2)
  -- 第二类
  have hTy2 : Ty2.card ≤ q ^ 2 * ((D.rowsOf g).card + (D.colsOf g).card) := by
    rcases Ty2.eq_empty_or_nonempty with h | ⟨e0, he0⟩
    · rw [h]; simp
    have hmem2 : ∀ e ∈ Ty2, e ∈ D.pairsOf g ∧ (0, e.2) ∈ D.H ∧ D.colJ e =
        (if g.2 then D.ib (D.inc (0, e.2)).2 else D.ia (D.inc (0, e.2)).1) := by
      intro e he
      have he' := Finset.mem_filter.mp he
      exact ⟨(hPc_mem e he'.1).1, (hPc_mem e he'.1).2, he'.2⟩
    have hoe : ∀ e ∈ Ty2, D.oo e = g.2 := fun e he => (D.pairsOf_mem (hmem2 e he).1).2.2
    have hcard_prod1 : ((univ : Finset (Fin (q ^ 2))) ×ˢ D.colsOf g).card = q ^ 2 * (D.colsOf g).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hcard_prod2 : (D.rowsOf g ×ˢ (univ : Finset (Fin (q ^ 2)))).card = (D.rowsOf g).card * q ^ 2 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    cases hg2 : g.2
    · -- 方向为 false：行字母为线侧，列字母为点侧；常数项的线 b0 固定
      have hzc : ∀ e ∈ Ty2, g.1 = -eU (D.ib (D.inc (0, e.2)).2) := by
        intro e he
        have z := hz e (Finset.mem_filter.mp he).1
        have c := (hmem2 e he).2.2
        rw [hg2] at c; simp only [Bool.false_eq_true, if_false] at c
        rw [z, c]; ring
      set b0 := (D.inc (0, e0.2)).2 with hb0
      have hb : ∀ e ∈ Ty2, (D.inc (0, e.2)).2 = b0 := by
        intro e he
        have := (hzc e he).symm.trans (hzc e0 he0)
        exact D.ib_inj (eU_inj (neg_injective this))
      have hcol : ∀ e ∈ Ty2, (D.inc e).1 = (D.inc (0, e.2)).1 := by
        intro e he
        have c := (hmem2 e he).2.2
        rw [hg2] at c; simp only [Bool.false_eq_true, if_false] at c
        rw [D.colJ_ia ((hoe e he).trans hg2)] at c
        exact D.ia_inj c
      have hinc0 : ∀ e ∈ Ty2, Inc (D.inc e).1.1 b0.1 := by
        intro e he
        have := D.inc_mem (hmem2 e he).2.1
        rw [hb e he, ← hcol e he] at this; exact this
      set S1 := Ty2.filter fun e => (D.inc e).2.1 = b0.1 with hS1
      set S2 := Ty2.filter fun e => (D.inc e).2.1 ≠ b0.1 with hS2
      have hS : Ty2 ⊆ S1 ∪ S2 := by
        intro e he
        by_cases h : (D.inc e).2.1 = b0.1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
      have h1 : S1.card ≤ q ^ 2 * (D.colsOf g).card := by
        rw [← hcard_prod1]
        apply Finset.card_le_card_of_injOn (fun e => ((D.inc e).2.2, e.2))
        · intro e he
          have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_image_of_mem _ (hmem2 e he'.1).1⟩)
        · intro e he e' he' h
          have he1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          have he1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
          simp only [Prod.mk.injEq] at h
          have hb' : (D.inc e).2 = (D.inc e').2 := Prod.ext (he1.2.trans he1'.2.symm) h.1
          have hr : D.rowJ e = D.rowJ e' := by
            rw [D.rowJ_ib ((hoe e he1.1).trans hg2), D.rowJ_ib ((hoe e' he1'.1).trans hg2), hb']
          exact Prod.ext (D.row_eq_of_rowJ (hmem2 e he1.1).1 (hmem2 e' he1'.1).1 hr) h.2
      have h2 : S2.card ≤ q ^ 2 * (D.rowsOf g).card := by
        rw [mul_comm, ← hcard_prod2]
        apply Finset.card_le_card_of_injOn (fun e => (e.1, (D.inc e).1.2))
        · intro e he
          have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ (hmem2 e he'.1).1, Finset.mem_univ _⟩)
        · intro e he e' he' h
          have he1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          have he1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
          simp only [Prod.mk.injEq] at h
          -- 同行 ⇒ 同一条行线
          have hr := D.rowJ_eq_of_row (hmem2 e he1.1).1 (hmem2 e' he1'.1).1 h.1
          rw [D.rowJ_ib ((hoe e he1.1).trans hg2), D.rowJ_ib ((hoe e' he1'.1).trans hg2)] at hr
          have hb' := D.ib_inj hr
          -- 列的点是行线与 b0 线的唯一交点
          have hL : (D.inc e).2.1 ≠ b0.1 := he1.2
          obtain ⟨P, _, hPu⟩ := existsUnique_point hL
          have hp1 := hPu (D.inc e).1.1 ⟨D.inc_mem (D.C_sub (D.pairsOf_mem (hmem2 e he1.1).1).1),
            hinc0 e he1.1⟩
          have hp2 := hPu (D.inc e').1.1 ⟨by rw [hb']; exact D.inc_mem (D.C_sub
            (D.pairsOf_mem (hmem2 e' he1'.1).1).1), hinc0 e' he1'.1⟩
          have ha : (D.inc e).1 = (D.inc e').1 := Prod.ext (hp1.trans hp2.symm) h.2
          have hc : D.colJ e = D.colJ e' := by
            rw [D.colJ_ia ((hoe e he1.1).trans hg2), D.colJ_ia ((hoe e' he1'.1).trans hg2), ha]
          exact Prod.ext h.1 (D.col_eq_of_colJ (hmem2 e he1.1).1 (hmem2 e' he1'.1).1 hc)
      calc Ty2.card ≤ (S1 ∪ S2).card := Finset.card_le_card hS
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
        _ ≤ _ := by nlinarith
    · -- 方向为 true：行字母为点侧，列字母为线侧；常数项的点 a0 固定
      have hzc : ∀ e ∈ Ty2, g.1 = -eU (D.ia (D.inc (0, e.2)).1) := by
        intro e he
        have z := hz e (Finset.mem_filter.mp he).1
        have c := (hmem2 e he).2.2
        rw [hg2] at c; simp only [if_true] at c
        rw [z, c]; ring
      set a0 := (D.inc (0, e0.2)).1 with ha0
      have ha : ∀ e ∈ Ty2, (D.inc (0, e.2)).1 = a0 := by
        intro e he
        have := (hzc e he).symm.trans (hzc e0 he0)
        exact D.ia_inj (eU_inj (neg_injective this))
      have hcol : ∀ e ∈ Ty2, (D.inc e).2 = (D.inc (0, e.2)).2 := by
        intro e he
        have c := (hmem2 e he).2.2
        rw [hg2] at c; simp only [if_true] at c
        rw [D.colJ_ib ((hoe e he).trans hg2)] at c
        exact D.ib_inj c
      have hinc0 : ∀ e ∈ Ty2, Inc a0.1 (D.inc e).2.1 := by
        intro e he
        have := D.inc_mem (hmem2 e he).2.1
        rw [ha e he, ← hcol e he] at this; exact this
      set S1 := Ty2.filter fun e => (D.inc e).1.1 = a0.1 with hS1
      set S2 := Ty2.filter fun e => (D.inc e).1.1 ≠ a0.1 with hS2
      have hS : Ty2 ⊆ S1 ∪ S2 := by
        intro e he
        by_cases h : (D.inc e).1.1 = a0.1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
      have h1 : S1.card ≤ q ^ 2 * (D.colsOf g).card := by
        rw [← hcard_prod1]
        apply Finset.card_le_card_of_injOn (fun e => ((D.inc e).1.2, e.2))
        · intro e he
          have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_image_of_mem _ (hmem2 e he'.1).1⟩)
        · intro e he e' he' h
          have he1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          have he1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
          simp only [Prod.mk.injEq] at h
          have ha' : (D.inc e).1 = (D.inc e').1 := Prod.ext (he1.2.trans he1'.2.symm) h.1
          have hr : D.rowJ e = D.rowJ e' := by
            rw [D.rowJ_ia ((hoe e he1.1).trans hg2), D.rowJ_ia ((hoe e' he1'.1).trans hg2), ha']
          exact Prod.ext (D.row_eq_of_rowJ (hmem2 e he1.1).1 (hmem2 e' he1'.1).1 hr) h.2
      have h2 : S2.card ≤ q ^ 2 * (D.rowsOf g).card := by
        rw [mul_comm, ← hcard_prod2]
        apply Finset.card_le_card_of_injOn (fun e => (e.1, (D.inc e).2.2))
        · intro e he
          have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ (hmem2 e he'.1).1, Finset.mem_univ _⟩)
        · intro e he e' he' h
          have he1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
          have he1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
          simp only [Prod.mk.injEq] at h
          have hr := D.rowJ_eq_of_row (hmem2 e he1.1).1 (hmem2 e' he1'.1).1 h.1
          rw [D.rowJ_ia ((hoe e he1.1).trans hg2), D.rowJ_ia ((hoe e' he1'.1).trans hg2)] at hr
          have ha' := D.ia_inj hr
          have hP : (D.inc e).1.1 ≠ a0.1 := he1.2
          obtain ⟨L, _, hLu⟩ := existsUnique_line hP
          have hl1 := hLu (D.inc e).2.1 ⟨D.inc_mem (D.C_sub (D.pairsOf_mem (hmem2 e he1.1).1).1),
            hinc0 e he1.1⟩
          have hl2 := hLu (D.inc e').2.1 ⟨by rw [ha']; exact D.inc_mem (D.C_sub
            (D.pairsOf_mem (hmem2 e' he1'.1).1).1), hinc0 e' he1'.1⟩
          have hb' : (D.inc e).2 = (D.inc e').2 := Prod.ext (hl1.trans hl2.symm) h.2
          have hc : D.colJ e = D.colJ e' := by
            rw [D.colJ_ib ((hoe e he1.1).trans hg2), D.colJ_ib ((hoe e' he1'.1).trans hg2), hb']
          exact Prod.ext h.1 (D.col_eq_of_colJ (hmem2 e he1.1).1 (hmem2 e' he1'.1).1 hc)
      calc Ty2.card ≤ (S1 ∪ S2).card := Finset.card_le_card hS
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
        _ ≤ _ := by nlinarith
  calc Pc.card ≤ (Ty1 ∪ Ty2).card := Finset.card_le_card hsplit
    _ ≤ Ty1.card + Ty2.card := Finset.card_union_le _ _
    _ ≤ _ := add_le_add hTy1 hTy2

/-! ### 第 9 节最后保留的对 -/

/-- 第 9 节结束时保留的对。 -/
def Pfin : Finset (ℕ × ℕ) := D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 ∉ D.MultiR ∧
  e.2 ∉ D.MultiC ∧ (0, e.2) ∉ D.H ∧ e.1 ≠ 0 ∧ e.1 + 1 ≠ D.i0 ∧ e.1 ∉ D.ExRows ∧ e ∉ D.ExPairs

lemma Pfin_mem {e : ℕ × ℕ} (he : e ∈ D.Pfin) : e ∈ D.CH ∧ D.key e ∈ D.Big ∧ e.1 ∉ D.MultiR ∧
    e.2 ∉ D.MultiC ∧ (0, e.2) ∉ D.H ∧ e.1 ≠ 0 ∧ e.1 + 1 ≠ D.i0 ∧ e.1 ∉ D.ExRows ∧ e ∉ D.ExPairs :=
  Finset.mem_filter.mp he

/-- 不属于多组的行只在一个大组中。 -/
lemma key_eq_of_row {e e' : ℕ × ℕ} (he : e ∈ D.CH) (he' : e' ∈ D.CH) (hb : D.key e ∈ D.Big)
    (hb' : D.key e' ∈ D.Big) (h : e.1 = e'.1) (hm : e.1 ∉ D.MultiR) : D.key e = D.key e' := by
  by_contra hne
  apply hm
  simp only [MultiR, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_inter]
  refine ⟨(D.key e, D.key e'), ⟨hb, hb', hne⟩, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨he, rfl⟩), ?_⟩
  rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he', rfl⟩)

lemma key_eq_of_col {e e' : ℕ × ℕ} (he : e ∈ D.CH) (he' : e' ∈ D.CH) (hb : D.key e ∈ D.Big)
    (hb' : D.key e' ∈ D.Big) (h : e.2 = e'.2) (hm : e.2 ∉ D.MultiC) : D.key e = D.key e' := by
  by_contra hne
  apply hm
  simp only [MultiC, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_inter]
  refine ⟨(D.key e, D.key e'), ⟨hb, hb', hne⟩, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨he, rfl⟩), ?_⟩
  rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he', rfl⟩)

/-- 组内行、列之间只要 `h_{pi} > 0`，其字母就必关联（正文 (31) 之后）。 -/
lemma inc_of_H {e e' : ℕ × ℕ} (he : e ∈ D.C) (he' : e' ∈ D.C) (hk : D.key e = D.key e')
    (hH : (e.1, e'.2) ∈ D.H) :
    (D.oo e = true → Inc (D.inc e).1.1 (D.inc e').2.1) ∧
    (D.oo e = false → Inc (D.inc e').1.1 (D.inc e).2.1) := by
  have h31 := (D.eq31 he).1
  have h31' := (D.eq31 he').2
  have hz : D.zz e = D.zz e' := by
    have := congrArg Prod.fst hk; simp only [key] at this; exact this
  have ho : D.oo e = D.oo e' := by
    have := congrArg Prod.snd hk; simp only [key] at this; exact this
  obtain ⟨hinc, hsum⟩ := D.inc_spec hH
  simp only at hsum
  rw [h31, h31', hz] at hsum
  have hsum' : eU (D.rowJ e) + eU (D.colJ e') = eU (D.ia (D.inc (e.1, e'.2)).1) +
      eU (D.ib (D.inc (e.1, e'.2)).2) := by rw [← hsum]; ring
  have hmem : Inc (D.inc (e.1, e'.2)).1.1 (D.inc (e.1, e'.2)).2.1 := by
    simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hinc; exact hinc
  constructor
  · intro h
    rw [D.rowJ_ia h, D.colJ_ib (ho ▸ h)] at hsum'
    rcases eU_add_eq hsum' with ⟨c1, c2⟩ | ⟨c1, _⟩
    · rw [D.ia_inj c1, D.ib_inj c2]; exact hmem
    · exact absurd c1 (D.iab _ _)
  · intro h
    rw [D.rowJ_ib h, D.colJ_ia (ho ▸ h)] at hsum'
    rcases eU_add_eq hsum' with ⟨c1, _⟩ | ⟨c1, c2⟩
    · exact absurd c1.symm (D.iab _ _)
    · rw [D.ia_inj c2, D.ib_inj c1]; exact hmem

/-- 不属于多组的行，在大组中的对至多 `(q+1)q²` 个。 -/
lemma card_row_nonmulti (p : ℕ) (hp : p ∉ D.MultiR) :
    (D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p).card ≤ (q + 1) * q ^ 2 := by
  rcases (D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p).eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · rw [h]; simp
  have he0' := Finset.mem_filter.mp he0
  have hsub : (D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p) ⊆
      (D.pairsOf (D.key e0)).filter fun e => e.1 = p := by
    intro e he
    have he' := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he'.1, ?_⟩, he'.2.2⟩
    apply D.key_eq_of_row he'.1 he0'.1 he'.2.1 he0'.2.1 (he'.2.2.trans he0'.2.2.symm)
    rw [he'.2.2]; exact hp
  exact (Finset.card_le_card hsub).trans (D.card_row_in_group _ p)

/-- 覆盖：`C` 中每一对或者保留，或者属于某一类删去的对。 -/
lemma C_cover : D.C ⊆ D.Pfin ∪ (D.C.filter D.Low) ∪ (D.CH.filter fun e => D.key e ∉ D.Big) ∪
    (D.CH.filter fun e => D.key e ∈ D.Big ∧ (e.1 ∈ D.MultiR ∨ e.2 ∈ D.MultiC)) ∪
    (D.Big.biUnion fun g => (D.pairsOf g).filter fun e => (0, e.2) ∈ D.H) ∪
    ((insert 0 (insert (D.i0 - 1) D.ExRows)).biUnion fun p =>
      if p ∈ D.MultiR then ∅ else D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p) ∪
    D.ExPairs := by
  intro e he
  simp only [Finset.mem_union]
  by_cases hl : D.Low e
  · left; left; left; left; left; right; exact Finset.mem_filter.mpr ⟨he, hl⟩
  have hCH : e ∈ D.CH := Finset.mem_filter.mpr ⟨he, hl⟩
  by_cases hb : D.key e ∈ D.Big
  swap
  · left; left; left; left; right; exact Finset.mem_filter.mpr ⟨hCH, hb⟩
  by_cases hm : e.1 ∈ D.MultiR ∨ e.2 ∈ D.MultiC
  · left; left; left; right; exact Finset.mem_filter.mpr ⟨hCH, hb, hm⟩
  push Not at hm
  by_cases hc : (0, e.2) ∈ D.H
  · left; left; right
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨D.key e, hb, Finset.mem_filter.mpr ⟨hCH, rfl⟩, hc⟩
  by_cases hr : e.1 = 0 ∨ e.1 + 1 = D.i0 ∨ e.1 ∈ D.ExRows
  · left; right
    simp only [Finset.mem_biUnion, Finset.mem_insert]
    refine ⟨e.1, ?_, ?_⟩
    · rcases hr with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr h)
    · rw [if_neg hm.1]; exact Finset.mem_filter.mpr ⟨hCH, hb, rfl⟩
  push Not at hr
  by_cases hx : e ∈ D.ExPairs
  · right; exact hx
  left; left; left; left; left; left
  exact Finset.mem_filter.mpr ⟨hCH, hb, hm.1, hm.2, hc, hr.1, hr.2.1, hr.2.2, hx⟩

end

end Sec9Data

/-- 第 9 节计数的数值部分。 -/
lemma sec9_numeric (T L Z q N0 lg Sg Bg low small multi cst exr expair Kc ER M0 : ℝ)
    (hT1 : 1 ≤ T) (hT25 : 2 ^ 25 ≤ T) (hM0 : 3 * M0 ≤ T) (hM00 : 0 ≤ M0) (hL : 1 ≤ L) (hZ0 : 0 ≤ Z) (hZL : Z * L ≤ T)
    (hq : q = T ^ 100000) (hN0 : N0 ≤ Z * T ^ 400000) (hN00 : 0 ≤ N0)
    (hlg : lg ≤ 1000 + 4 * L) (hlg0 : 0 ≤ lg)
    (hSg : Sg ≤ 100 * N0 * L) (hSg0 : 0 ≤ Sg) (hBg0 : 0 ≤ Bg) (hBg : Bg * T ^ 275000 ≤ Sg)
    (hlow : low ≤ 2 * q * N0 * lg) (hsmall : small ≤ T ^ 275000 * Sg)
    (hmulti : multi ≤ 2 * Bg ^ 2 * (2 * q ^ 3))
    (hcst : cst ≤ Bg * (2 * q ^ 3) + q ^ 2 * Sg)
    (hexr : exr ≤ (2 + ER) * (2 * q ^ 3)) (hER : ER ≤ 2 ^ 22 * q ^ 3)
    (hexp : expair ≤ M0 * Kc) (hKc : Kc ≤ 3 * q ^ 4) :
    low + small + multi + cst + exr + expair ≤ T ^ 680000 := by
  subst hq
  have hpow : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ hT1 h
  have hT0 : 0 ≤ T := le_trans zero_le_one hT1
  -- Z λ 与 N0 的界
  have hZL' : Z * (1000 + 4 * L) ≤ 1004 * T := by nlinarith
  have hN0L : N0 * L ≤ T ^ 400001 := by
    calc N0 * L ≤ Z * T ^ 400000 * L := mul_le_mul_of_nonneg_right hN0 (by linarith)
      _ = (Z * L) * T ^ 400000 := by ring
      _ ≤ T * T ^ 400000 := mul_le_mul_of_nonneg_right hZL (by positivity)
      _ = T ^ 400001 := by ring
  have hSg' : Sg ≤ 100 * T ^ 400001 := by nlinarith
  have hBg' : Bg ≤ 100 * T ^ 125001 := by
    have : Bg * T ^ 275000 ≤ 100 * T ^ 125001 * T ^ 275000 := by
      calc Bg * T ^ 275000 ≤ Sg := hBg
        _ ≤ 100 * T ^ 400001 := hSg'
        _ = 100 * T ^ 125001 * T ^ 275000 := by ring
    exact le_of_mul_le_mul_right this (by positivity)
  -- 各项
  have b1 : low ≤ 2008 * T ^ 500001 := by
    calc low ≤ 2 * (T ^ 100000) * N0 * lg := hlow
      _ ≤ 2 * (T ^ 100000) * (Z * T ^ 400000) * (1000 + 4 * L) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hN0 (by positivity)) hlg hlg0 (by positivity)
      _ = 2 * T ^ 500000 * (Z * (1000 + 4 * L)) := by ring
      _ ≤ 2 * T ^ 500000 * (1004 * T) := mul_le_mul_of_nonneg_left hZL' (by positivity)
      _ = 2008 * T ^ 500001 := by ring
  have b2 : small ≤ 100 * T ^ 675001 := by
    calc small ≤ T ^ 275000 * Sg := hsmall
      _ ≤ T ^ 275000 * (100 * T ^ 400001) := mul_le_mul_of_nonneg_left hSg' (by positivity)
      _ = 100 * T ^ 675001 := by ring
  have b3 : multi ≤ 40000 * T ^ 550002 := by
    calc multi ≤ 2 * Bg ^ 2 * (2 * (T ^ 100000) ^ 3) := hmulti
      _ ≤ 2 * (100 * T ^ 125001) ^ 2 * (2 * (T ^ 100000) ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_left₀ hBg0 hBg' 2
      _ = 40000 * T ^ 550002 := by ring
  have b4 : cst ≤ 300 * T ^ 600001 := by
    have e1 : Bg * (2 * (T ^ 100000) ^ 3) ≤ 200 * T ^ 600001 := by
      calc Bg * (2 * (T ^ 100000) ^ 3) ≤ (100 * T ^ 125001) * (2 * (T ^ 100000) ^ 3) :=
            mul_le_mul_of_nonneg_right hBg' (by positivity)
        _ = 200 * T ^ 425001 := by ring
        _ ≤ 200 * T ^ 600001 := mul_le_mul_of_nonneg_left (hpow _ _ (by norm_num)) (by norm_num)
    have e2 : (T ^ 100000) ^ 2 * Sg ≤ 100 * T ^ 600001 := by
      calc (T ^ 100000) ^ 2 * Sg ≤ (T ^ 100000) ^ 2 * (100 * T ^ 400001) :=
            mul_le_mul_of_nonneg_left hSg' (by positivity)
        _ = 100 * T ^ 600001 := by ring
    linarith
  have b5 : exr ≤ 2 ^ 24 * T ^ 600000 := by
    have : 2 + ER ≤ 2 ^ 23 * (T ^ 100000) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (T ^ 100000) ^ 3 := one_le_pow₀ (one_le_pow₀ hT1)
      nlinarith
    calc exr ≤ (2 + ER) * (2 * (T ^ 100000) ^ 3) := hexr
      _ ≤ (2 ^ 23 * (T ^ 100000) ^ 3) * (2 * (T ^ 100000) ^ 3) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 ^ 24 * T ^ 600000 := by ring
  have b6 : expair ≤ T ^ 400001 := by
    calc expair ≤ M0 * Kc := hexp
      _ ≤ M0 * (3 * (T ^ 100000) ^ 4) := mul_le_mul_of_nonneg_left hKc hM00
      _ = (3 * M0) * T ^ 400000 := by ring
      _ ≤ T * T ^ 400000 := mul_le_mul_of_nonneg_right hM0 (by positivity)
      _ = T ^ 400001 := by ring
  -- 合计
  have hT675 : ∀ k : ℕ, k ≤ 675001 → T ^ k ≤ T ^ 675001 := fun k hk => hpow _ _ hk
  have hsum : low + small + multi + cst + exr + expair ≤ 2 ^ 25 * T ^ 675001 := by
    have c1 := hT675 500001 (by norm_num)
    have c3 := hT675 550002 (by norm_num)
    have c4 := hT675 600001 (by norm_num)
    have c5 := hT675 600000 (by norm_num)
    have c6 := hT675 400001 (by norm_num)
    have h0 : (0 : ℝ) ≤ T ^ 675001 := by positivity
    nlinarith
  calc _ ≤ 2 ^ 25 * T ^ 675001 := hsum
    _ ≤ T * T ^ 675001 := mul_le_mul_of_nonneg_right hT25 (by positivity)
    _ = T ^ 675002 := by ring
    _ ≤ T ^ 680000 := hpow _ _ (by norm_num)

namespace Sec9Data

noncomputable section

open Classical

variable {κ : Type*} [DecidableEq κ] (D : Sec9Data κ)

set_option maxHeartbeats 4000000 in
/-- 第 9 节的计数：最后保留的对至少 `q^7 - q^{6.8}` 个。 -/
theorem card_Pfin : (q : ℝ) ^ 7 - (Tq q) ^ 680000 ≤ D.Pfin.card := by
  have h30 := D.h30
  have hq1 : (1 : ℝ) ≤ q := by have := q_prime.one_lt; exact_mod_cast this.le
  have hq3 : (((q + 1) * q ^ 2 : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ 3 := by push_cast; nlinarith
  -- 覆盖
  have hcov := Finset.card_le_card D.C_cover
  set A1 := D.C.filter D.Low
  set A2 := D.CH.filter fun e => D.key e ∉ D.Big
  set A3 := D.CH.filter fun e => D.key e ∈ D.Big ∧ (e.1 ∈ D.MultiR ∨ e.2 ∈ D.MultiC)
  set A4 := D.Big.biUnion fun g => (D.pairsOf g).filter fun e => (0, e.2) ∈ D.H
  set A5 := (insert 0 (insert (D.i0 - 1) D.ExRows)).biUnion fun p =>
      if p ∈ D.MultiR then ∅ else D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p
  have hcov' : D.C.card ≤ D.Pfin.card + A1.card + A2.card + A3.card + A4.card + A5.card +
      D.ExPairs.card := by
    have u1 := Finset.card_union_le (D.Pfin ∪ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) D.ExPairs
    have u2 := Finset.card_union_le (D.Pfin ∪ A1 ∪ A2 ∪ A3 ∪ A4) A5
    have u3 := Finset.card_union_le (D.Pfin ∪ A1 ∪ A2 ∪ A3) A4
    have u4 := Finset.card_union_le (D.Pfin ∪ A1 ∪ A2) A3
    have u5 := Finset.card_union_le (D.Pfin ∪ A1) A2
    have u6 := Finset.card_union_le D.Pfin A1
    omega
  -- |C| ≥ q^7
  have hC : (q : ℝ) ^ 7 ≤ D.C.card := by
    rw [D.card_C, card_IncPairs]
    have hm : (q : ℝ) ^ 4 ≤ m := by
      unfold m v; push_cast; nlinarith
    push_cast
    calc (q : ℝ) ^ 7 = (q : ℝ) ^ 4 * ((q : ℝ) * (q : ℝ) ^ 2) := by ring
      _ ≤ (m : ℝ) * (((q : ℝ) + 1) * (q : ℝ) ^ 2) := by
          apply mul_le_mul hm _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- 各项的界
  have hSg_le := D.group_sum
  have hW := D.W_bounds
  set Sg : ℝ := ∑ g ∈ D.Keys, (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) with hSgdef
  have hSg : Sg ≤ 100 * D.S0.card * lam q := by
    have : Sg ≤ ((∑ w ∈ D.W, deg D.S0 w : ℕ) : ℝ) := by
      rw [hSgdef]; exact_mod_cast hSg_le
    exact this.trans hW.2
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h4 : (A4.card : ℝ) ≤ D.Big.card * (2 * (q : ℝ) ^ 3) + (q : ℝ) ^ 2 * Sg := by
    have := Finset.card_biUnion_le (s := D.Big)
      (t := fun g => (D.pairsOf g).filter fun e => (0, e.2) ∈ D.H)
    have h2 : ∑ g ∈ D.Big, ((D.pairsOf g).filter fun e => (0, e.2) ∈ D.H).card ≤
        ∑ g ∈ D.Big, ((q + 1) * q ^ 2 + q ^ 2 * ((D.rowsOf g).card + (D.colsOf g).card)) :=
      Finset.sum_le_sum (fun g _ => D.card_const g)
    have h3 : (A4.card : ℝ) ≤ ∑ g ∈ D.Big, ((((q + 1) * q ^ 2 : ℕ) : ℝ) +
        (q : ℝ) ^ 2 * (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ)) := by
      have := this.trans h2
      exact_mod_cast this
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h3
    have h5 : ∑ g ∈ D.Big, (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) ≤ Sg :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun g _ _ => by positivity)
    have h6 : (q : ℝ) ^ 2 * ∑ g ∈ D.Big, (((D.rowsOf g).card + (D.colsOf g).card : ℕ) : ℝ) ≤
        (q : ℝ) ^ 2 * Sg := mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (D.Big.card : ℝ) * (((q + 1) * q ^ 2 : ℕ) : ℝ) ≤ D.Big.card * (2 * (q : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hq3 (by positivity)
    linarith
  have h5 : (A5.card : ℝ) ≤ (2 + D.ExRows.card) * (2 * (q : ℝ) ^ 3) := by
    have h1 := Finset.card_biUnion_le (s := insert 0 (insert (D.i0 - 1) D.ExRows))
      (t := fun p => if p ∈ D.MultiR then ∅ else D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p)
    have h2 : ∑ p ∈ insert 0 (insert (D.i0 - 1) D.ExRows),
        (if p ∈ D.MultiR then ∅ else D.CH.filter fun e => D.key e ∈ D.Big ∧ e.1 = p).card ≤
        ∑ p ∈ insert 0 (insert (D.i0 - 1) D.ExRows), (q + 1) * q ^ 2 := by
      apply Finset.sum_le_sum; intro p _
      split_ifs with h
      · simp
      · exact D.card_row_nonmulti p h
    have h3 : (insert 0 (insert (D.i0 - 1) D.ExRows)).card ≤ 2 + D.ExRows.card := by
      have a := Finset.card_insert_le 0 (insert (D.i0 - 1) D.ExRows)
      have b := Finset.card_insert_le (D.i0 - 1) D.ExRows
      omega
    have h4 : A5.card ≤ (2 + D.ExRows.card) * ((q + 1) * q ^ 2) := by
      rw [Finset.sum_const, smul_eq_mul] at h2
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
    have h4' : (A5.card : ℝ) ≤ (2 + D.ExRows.card) * (((q + 1) * q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h4
    exact h4'.trans (mul_le_mul_of_nonneg_left hq3 (by positivity))
  have h3 : (A3.card : ℝ) ≤ 2 * (D.Big.card : ℝ) ^ 2 * (2 * (q : ℝ) ^ 3) := by
    have := D.card_multi
    have h : (A3.card : ℝ) ≤ 2 * (D.Big.card : ℝ) ^ 2 * (((q + 1) * q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast this
    exact h.trans (mul_le_mul_of_nonneg_left hq3 (by positivity))
  have h1 := D.card_low
  have h2 := D.card_small
  have hBg := D.card_Big
  -- 数值
  have hT1 := one_le_Tq h30
  have hTZ := Tq_big h30
  have hT25 : (2 : ℝ) ^ 25 ≤ Tq q := le_trans (two_pow_ge 25 (by norm_num)) hTZ
  have hM0 : 3 * (2 : ℝ) ^ 344 ≤ Tq q := by
    have : 3 * (2 : ℝ) ^ 344 ≤ 2 ^ 346 := by
      have h0 : (0 : ℝ) ≤ 2 ^ 344 := by positivity
      have e : (2 : ℝ) ^ 346 = 4 * 2 ^ 344 := by
        rw [show (346 : ℕ) = 2 + 344 from rfl, pow_add]; norm_num
      rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) h0
    exact this.trans ((two_pow_ge 346 (by norm_num)).trans hTZ)
  have hZL := (lam_le_Tq h30).le
  have hq := (Tq_pow h30).symm
  have hN0 : (D.S0.card : ℝ) ≤ 2 ^ 1000 * (Tq q) ^ 400000 := by
    have := D.card_S0.le
    rwa [← Tq_pow h30, ← pow_mul] at this
  have hN1 : (1 : ℝ) ≤ D.S0.card := by exact_mod_cast D.S0_nonempty.card_pos
  have hlg0 : 0 ≤ Real.logb 2 (D.S0.card : ℝ) := Real.logb_nonneg (by norm_num) hN1
  have hER := D.hExRows
  have hexp := D.hExPairs
  have hKc : (K : ℝ) ≤ 3 * (q : ℝ) ^ 4 := by
    have := K_lt; exact_mod_cast this.le
  have hXg : Xg = (Tq q) ^ 275000 := rfl
  rw [hXg] at h2 hBg
  have hnum := sec9_numeric (Tq q) (lam q) (2 ^ 1000) (q : ℝ) D.S0.card
    (Real.logb 2 D.S0.card) Sg D.Big.card A1.card A2.card A3.card A4.card A5.card
    D.ExPairs.card (K : ℝ) D.ExRows.card (2 ^ 344) hT1 hT25 hM0 (by positivity) (one_le_lam h30)
    (by positivity) hZL hq hN0 (by positivity) D.logb_S0 hlg0 hSg hSg0 (by positivity) hBg
    h1 h2 h3 h4 h5 hER hexp hKc
  have hcov'' : (D.C.card : ℝ) ≤ D.Pfin.card + A1.card + A2.card + A3.card + A4.card + A5.card +
      D.ExPairs.card := by exact_mod_cast hcov'
  linarith

end

end Sec9Data

end Scholz.S9_12
