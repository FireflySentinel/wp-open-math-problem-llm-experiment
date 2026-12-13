module

public import Mathlib
public import Scholz.S9_12.Moore
public import Scholz.S9_12.Selection
public import Scholz.S9_12.Num

@[expose] public section

/-!
# 第 12 节：最后的关联计数

输入 `Sec12Data` 是第 11 节结束时的全部数据（正文第 11 节末与第 12 节开头）：

* 对集合 `E0`（行号 `p`、列号 `i` 的对），各行、各列所在的平移组和字母
  （行侧对象 `ro p` 连同附标 `ri p`，列侧对象 `co i` 连同附标 `ci i`）。
  对调方向的组已把点、线的称呼对调，所以统一写成行侧对象与列侧对象的关联 `I`。
  只用到射影平面的一条性质 `geom`：两个不同的列侧对象至多有一个公共的行侧对象。
* 每对的一步所带的两个标签 `rl e`（行标签）、`cl e`（列标签）；行标签决定行，列标签决定列。
* 第 11 节固定的截断：各列的活跃行集合 `Act i`；(35) 与 (36)；
  供需路径上该步的起点 `z e`（各坐标）、步的先后 `stepIdx e`。

结论是 `False`。
-/

namespace Scholz.S9_12

open Finset

/-- 第 12 节的输入。 -/
structure Sec12Data (Rw RO CO G RL CL : Type*) [LinearOrder Rw] [Fintype Rw] [Fintype RL]
    [Fintype CL] where
  q : ℕ
  h30 : H30 q
  I : RO → CO → Prop
  geom : ∀ c₁ c₂ : CO, c₁ ≠ c₂ → ∀ r₁ r₂ : RO,
    I r₁ c₁ → I r₁ c₂ → I r₂ c₁ → I r₂ c₂ → r₁ = r₂
  grpR : Rw → G
  grpC : ℕ → G
  ro : Rw → RO
  ri : Rw → Fin (q ^ 2)
  co : ℕ → CO
  ci : ℕ → Fin (q ^ 2)
  E0 : Finset (Rw × ℕ)
  hE0 : (q : ℝ) ^ 7 / (2 * lam q) ≤ E0.card
  hgrp : ∀ e ∈ E0, grpR e.1 = grpC e.2
  hinc : ∀ e ∈ E0, I (ro e.1) (co e.2)
  hrowLetter : ∀ e ∈ E0, ∀ e' ∈ E0, grpR e.1 = grpR e'.1 → ro e.1 = ro e'.1 →
    ri e.1 = ri e'.1 → e.1 = e'.1
  hcolLetter : ∀ e ∈ E0, ∀ e' ∈ E0, grpC e.2 = grpC e'.2 → co e.2 = co e'.2 →
    ci e.2 = ci e'.2 → e.2 = e'.2
  degR : ∀ p, (E0.filter fun e => e.1 = p).card ≤ 2 * q ^ 3
  degC : ∀ i, (E0.filter fun e => e.2 = i).card ≤ 2 * q ^ 3
  rl : Rw × ℕ → RL
  cl : Rw × ℕ → CL
  rowOf : RL → Rw
  colOf : CL → ℕ
  hrl : ∀ e ∈ E0, rowOf (rl e) = e.1
  hcl : ∀ e ∈ E0, colOf (cl e) = e.2
  hRL : (Fintype.card RL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  hCL : (Fintype.card CL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000)
  k : Rw → ℕ
  hk : ∀ s, 1 ≤ k s
  Act : ℕ → Finset Rw
  hTabAct : ∀ e ∈ E0, e.1 ∈ Act e.2
  hactInc : ∀ e ∈ E0, ∀ e' ∈ E0, e.1 ∈ Act e'.2 → grpR e.1 = grpC e'.2 →
    I (ro e.1) (co e'.2)
  mm : Rw × ℕ → Rw → ℝ
  MM : Rw × ℕ → Rw → ℝ
  Am : RL → Rw → ℝ
  Ap : RL → Rw → ℝ
  Dm : CL → Rw → ℝ
  Dp : CL → Rw → ℝ
  h35 : ∀ e ∈ E0, ∀ s, ((∃ x ∈ E0, x.2 = e.2 ∧ x.1 = s) ∨ s ∉ Act e.2) →
    mm e s = Am (rl e) s + Dm (cl e) s ∧ MM e s = Ap (rl e) s + Dp (cl e) s ∧
      MM e s ≤ mm e s + ((k s : ℝ) - 1)
  h36 : ∀ e ∈ E0, (((univ : Finset Rw).filter fun s => s ∉ Act e.2 ∧
      ¬ (mm e s = 0 ∧ MM e s = if s < e.1 then (k s : ℝ) - 1 else 0)).card : ℝ) < 100 * lam q
  stepIdx : Rw × ℕ → ℕ
  hstepInj : ∀ e ∈ E0, ∀ e' ∈ E0, e.2 = e'.2 → stepIdx e = stepIdx e' → e = e'
  z : Rw × ℕ → Rw → ℝ
  hstrict : ∀ e ∈ E0, ∀ e' ∈ E0, ∀ x ∈ E0, e.2 = e'.2 → x.2 = e.2 →
    stepIdx e ≤ stepIdx x → stepIdx x < stepIdx e' → z e x.1 < z e' x.1
  hres : ∀ e ∈ E0, ∀ s ∈ Act e.2, ∃ n : ℤ, z e s = (k s : ℝ) * n
  hzLow : ∀ e ∈ E0, ∀ s, s < e.1 → mm e s ≤ z e s ∧ z e s ≤ MM e s
  hzHigh : ∀ e ∈ E0, ∀ s, e.1 < s → mm e s ≤ z e s ∧ z e s ≤ MM e s + ((k s : ℝ) - 1)

namespace Sec12Data

variable {Rw RO CO G RL CL : Type*} [LinearOrder Rw] [Fintype Rw] [Fintype RL] [DecidableEq RL]
  [Fintype CL] [DecidableEq CL]
variable (D : Sec12Data Rw RO CO G RL CL)

/-- 一行的行标签数。 -/
def nRL (p : Rw) : ℕ := (univ.filter fun a : RL => D.rowOf a = p).card

/-- 一列的列标签数。 -/
def nCL (i : ℕ) : ℕ := (univ.filter fun b : CL => D.colOf b = i).card

/-- 去掉标签过多的行、列后剩下的对（12.1 节开头）。 -/
noncomputable def E1 : Finset (Rw × ℕ) :=
  D.E0.filter fun e => (D.nRL e.1 : ℝ) ≤ (Tq D.q) ^ 2000 ∧ (D.nCL e.2 : ℝ) ≤ (Tq D.q) ^ 2000

lemma E1_subset : D.E1 ⊆ D.E0 := Finset.filter_subset _ _

/-- 标签过多的行（列）所含的对的个数。 -/
lemma card_bad_rows {β : Type*} [DecidableEq β] (f : Rw × ℕ → β) (n : β → ℕ)
    (hdeg : ∀ p, (D.E0.filter fun e => f e = p).card ≤ 2 * D.q ^ 3)
    (Xb : ℝ) (hX : 0 < Xb) (Bd : ℝ) (hsum : ∀ S : Finset β, ((∑ p ∈ S, n p : ℕ) : ℝ) ≤ Bd) :
    ((D.E0.filter fun e => Xb < n (f e)).card : ℝ) ≤ 2 * (D.q : ℝ) ^ 3 * (Bd / Xb) := by
  classical
  set BR := (D.E0.image f).filter fun p => Xb < n p with hBR
  have hsub : (D.E0.filter fun e => Xb < n (f e)) ⊆ BR.biUnion (fun p => D.E0.filter fun e => f e = p) := by
    intro e he
    simp only [Finset.mem_filter] at he
    simp only [Finset.mem_biUnion, Finset.mem_filter, hBR, Finset.mem_image]
    exact ⟨f e, ⟨⟨e, he.1, rfl⟩, he.2⟩, he.1, rfl⟩
  have h1 : ((D.E0.filter fun e => Xb < n (f e)).card : ℝ) ≤ BR.card * (2 * (D.q : ℝ) ^ 3) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h2 : ∑ p ∈ BR, (D.E0.filter fun e => f e = p).card ≤ BR.card * (2 * D.q ^ 3) := by
      calc _ ≤ ∑ p ∈ BR, 2 * D.q ^ 3 := Finset.sum_le_sum (fun p _ => hdeg p)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h3 := this.trans h2
    exact_mod_cast h3
  have h2 : (BR.card : ℝ) * Xb ≤ Bd := by
    have h3 : (BR.card : ℝ) * Xb ≤ ((∑ p ∈ BR, n p : ℕ) : ℝ) := by
      push_cast
      calc (BR.card : ℝ) * Xb = ∑ p ∈ BR, Xb := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ BR, (n p : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          simp only [hBR, Finset.mem_filter] at hp
          exact hp.2.le
    exact h3.trans (hsum BR)
  have h4 : (BR.card : ℝ) ≤ Bd / Xb := by rw [le_div_iff₀ hX]; exact h2
  calc _ ≤ BR.card * (2 * (D.q : ℝ) ^ 3) := h1
    _ ≤ Bd / Xb * (2 * (D.q : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_right h4; positivity
    _ = _ := by ring

lemma sum_nRL (S : Finset Rw) : ((∑ p ∈ S, D.nRL p : ℕ) : ℝ) ≤ Fintype.card RL := by
  have hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Disjoint (univ.filter fun a : RL => D.rowOf a = p)
      (univ.filter fun a : RL => D.rowOf a = p') := by
    intro p _ p' _ hne
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    exact hne (h1.symm.trans h2)
  have : ∑ p ∈ S, D.nRL p = (S.biUnion fun p => univ.filter fun a : RL => D.rowOf a = p).card := by
    rw [Finset.card_biUnion hdisj]; rfl
  rw [this]
  exact_mod_cast Finset.card_le_univ _

lemma sum_nCL (S : Finset ℕ) : ((∑ i ∈ S, D.nCL i : ℕ) : ℝ) ≤ Fintype.card CL := by
  have hdisj : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Disjoint (univ.filter fun b : CL => D.colOf b = p)
      (univ.filter fun b : CL => D.colOf b = p') := by
    intro p _ p' _ hne
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    exact hne (h1.symm.trans h2)
  have : ∑ i ∈ S, D.nCL i = (S.biUnion fun p => univ.filter fun b : CL => D.colOf b = p).card := by
    rw [Finset.card_biUnion hdisj]; rfl
  rw [this]
  exact_mod_cast Finset.card_le_univ _

/-- ˋq^3 = T^300000ˋ 之类。 -/
lemma q_pow_T (n : ℕ) : (D.q : ℝ) ^ n = (Tq D.q) ^ (100000 * n) := by
  rw [← Tq_pow D.h30, ← pow_mul]

/-- 12.1 节开头：去掉标签过多的行、列后至少还有 ˋq^7/(3λ)ˋ 条边。 -/
lemma card_E1 : (Tq D.q) ^ 700000 / (3 * lam D.q) ≤ D.E1.card := by
  classical
  set T := Tq D.q with hT
  set L := lam D.q with hL
  have hL1 : 1 ≤ L := one_le_lam D.h30
  have hT1 : 1 ≤ T := one_le_Tq D.h30
  have hTpos : 0 < T := by linarith
  have hX : (0:ℝ) < T ^ 2000 := by positivity
  have hsub : D.E0 ⊆ D.E1 ∪ (D.E0.filter fun e => T ^ 2000 < (D.nRL e.1 : ℝ)) ∪
      (D.E0.filter fun e => T ^ 2000 < (D.nCL e.2 : ℝ)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_filter, E1]
    by_cases h1 : (D.nRL e.1 : ℝ) ≤ T ^ 2000
    · by_cases h2 : (D.nCL e.2 : ℝ) ≤ T ^ 2000
      · exact Or.inl (Or.inl ⟨he, h1, h2⟩)
      · exact Or.inr ⟨he, lt_of_not_ge h2⟩
    · exact Or.inl (Or.inr ⟨he, lt_of_not_ge h1⟩)
  have hcard : (D.E0.card : ℝ) ≤ D.E1.card + (D.E0.filter fun e => T ^ 2000 < (D.nRL e.1 : ℝ)).card +
      (D.E0.filter fun e => T ^ 2000 < (D.nCL e.2 : ℝ)).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (D.E1 ∪ (D.E0.filter fun e => T ^ 2000 < (D.nRL e.1 : ℝ)))
      (D.E0.filter fun e => T ^ 2000 < (D.nCL e.2 : ℝ))
    have h3 := Finset.card_union_le D.E1 (D.E0.filter fun e => T ^ 2000 < (D.nRL e.1 : ℝ))
    exact_mod_cast h1.trans (h2.trans (by omega))
  have hR := D.card_bad_rows Prod.fst D.nRL D.degR (T ^ 2000) hX _ D.sum_nRL
  have hC := D.card_bad_rows Prod.snd D.nCL D.degC (T ^ 2000) hX _ D.sum_nCL
  have hq3 : (D.q : ℝ) ^ 3 = T ^ 300000 := by rw [D.q_pow_T]
  have hq4 : (D.q : ℝ) ^ 4 = T ^ 400000 := by rw [D.q_pow_T]
  have hq7 : (D.q : ℝ) ^ 7 = T ^ 700000 := by rw [D.q_pow_T]
  have hRL : (Fintype.card RL : ℝ) ≤ 2 ^ 1000 * T ^ 400000 := by
    have := D.hRL; rw [hq4] at this; exact this
  have hCL : (Fintype.card CL : ℝ) ≤ 2 ^ 1000 * T ^ 400100 := by
    have := D.hCL
    have h := q_rpow_eq D.h30 400100
    push_cast at h
    rw [h] at this; exact this
  have hE0 : T ^ 700000 / (2 * L) ≤ D.E0.card := by
    have := D.hE0; rw [hq7] at this; exact this
  rw [hq3] at hR hC
  have hZL : (2:ℝ) ^ 1000 * L < T := lam_le_Tq D.h30
  have hZpos : (0:ℝ) < 2 ^ 1000 := by positivity
  generalize (2:ℝ) ^ 1000 = Zv at hRL hCL hZL hZpos
  have hZv : 0 < Zv := hZpos
  -- 两部分的损失
  have hlossR : ((D.E0.filter fun e => T ^ 2000 < (D.nRL e.1 : ℝ)).card : ℝ) ≤
      2 * Zv * T ^ 698100 := by
    refine hR.trans ?_
    have e1 : 2 * T ^ 300000 * (Zv * T ^ 400000 / T ^ 2000) = 2 * Zv * T ^ 698000 := by
      field_simp <;> ring
    have e2 : T ^ 698000 ≤ T ^ 698100 := pow_le_pow_right₀ hT1 (by norm_num)
    calc 2 * T ^ 300000 * (↑(Fintype.card RL) / T ^ 2000)
        ≤ 2 * T ^ 300000 * (Zv * T ^ 400000 / T ^ 2000) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hRL hX.le
      _ = 2 * Zv * T ^ 698000 := e1
      _ ≤ 2 * Zv * T ^ 698100 := by
          apply mul_le_mul_of_nonneg_left e2 (by positivity)
  have hlossC : ((D.E0.filter fun e => T ^ 2000 < (D.nCL e.2 : ℝ)).card : ℝ) ≤
      2 * Zv * T ^ 698100 := by
    refine hC.trans ?_
    have e1 : 2 * T ^ 300000 * (Zv * T ^ 400100 / T ^ 2000) = 2 * Zv * T ^ 698100 := by
      field_simp <;> ring
    calc 2 * T ^ 300000 * (↑(Fintype.card CL) / T ^ 2000)
        ≤ 2 * T ^ 300000 * (Zv * T ^ 400100 / T ^ 2000) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hCL hX.le
      _ = 2 * Zv * T ^ 698100 := e1
  -- 数值：24 Z λ T^698100 ≤ T^700000
  have hnum : 24 * (Zv * L) * T ^ 698100 ≤ T ^ 700000 := by
    have h24 : (24 : ℝ) ≤ T ^ 1899 := by
      have hT2 : (2:ℝ) ^ 1000 ≤ T := Tq_big D.h30
      have : (24:ℝ) ≤ 2 ^ 1000 := by
        calc (24:ℝ) ≤ 2 ^ 5 := by norm_num
          _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc (24:ℝ) ≤ T := this.trans hT2
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 1899 := pow_le_pow_right₀ hT1 (by norm_num)
    have : 24 * (Zv * L) ≤ T ^ 1900 := by
      calc 24 * (Zv * L) ≤ T ^ 1899 * T := by
            apply mul_le_mul h24 hZL.le (by positivity) (by positivity)
        _ = T ^ 1900 := by ring
    calc 24 * (Zv * L) * T ^ 698100 ≤ T ^ 1900 * T ^ 698100 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = T ^ 700000 := by ring
  have hLpos : 0 < L := by linarith
  have key : T ^ 700000 / (3 * L) ≤ T ^ 700000 / (2 * L) - 4 * Zv * T ^ 698100 := by
    rw [div_le_iff₀ (by positivity)]
    have : (T ^ 700000 / (2 * L) - 4 * Zv * T ^ 698100) * (3 * L) =
        3 / 2 * T ^ 700000 - 12 * (Zv * L) * T ^ 698100 := by field_simp; ring
    rw [this]
    nlinarith
  linarith

/-! ### 相近对（12.1 节） -/

/-- 两步之间、行号小于 ˋe.1ˋ 的原表项。 -/
def betwSet (e e' : Rw × ℕ) : Finset (Rw × ℕ) :=
  D.E0.filter fun x => x.2 = e.2 ∧ x.1 < e.1 ∧ min (D.stepIdx e) (D.stepIdx e') < D.stepIdx x ∧
    D.stepIdx x < max (D.stepIdx e) (D.stepIdx e')

/-- 相近：同列，ˋe'ˋ 的行号较小，二者之间行号小于 ˋe.1ˋ 的原表项不足 ˋ3q²ˋ 个。 -/
def closeRel (e e' : Rw × ℕ) : Prop :=
  e'.2 = e.2 ∧ e'.1 < e.1 ∧ (D.betwSet e e').card < 3 * D.q ^ 2

instance : DecidableRel D.closeRel := fun e e' => by unfold closeRel; infer_instance

lemma betw_right_lt (e e₁ e₂ : Rw × ℕ) (h₁ : e₁ ∈ D.E0) (hc₁ : e₁.2 = e.2) (hr₁ : e₁.1 < e.1)
    (hs : D.stepIdx e < D.stepIdx e₁) (hs' : D.stepIdx e₁ < D.stepIdx e₂) :
    (D.betwSet e e₁).card < (D.betwSet e e₂).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨e₁, ?_, ?_⟩
    · simp only [betwSet, Finset.mem_filter]; refine ⟨h₁, hc₁, hr₁, ?_, ?_⟩ <;> omega
    · simp only [betwSet, Finset.mem_filter]; omega
  · intro x hx
    simp only [betwSet, Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_, ?_⟩ <;> omega

lemma betw_left_lt (e e₁ e₂ : Rw × ℕ) (h₁ : e₁ ∈ D.E0) (hc₁ : e₁.2 = e.2) (hr₁ : e₁.1 < e.1)
    (hs : D.stepIdx e₁ < D.stepIdx e) (hs' : D.stepIdx e₂ < D.stepIdx e₁) :
    (D.betwSet e e₁).card < (D.betwSet e e₂).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨e₁, ?_, ?_⟩
    · simp only [betwSet, Finset.mem_filter]; refine ⟨h₁, hc₁, hr₁, ?_, ?_⟩ <;> omega
    · simp only [betwSet, Finset.mem_filter]; omega
  · intro x hx
    simp only [betwSet, Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_, ?_⟩ <;> omega

/-- 每个较大者至多有 ˋ6q²ˋ 个相近的较小者（两个方向各至多 ˋ3q²ˋ）。 -/
lemma card_close (e : Rw × ℕ) (he : e ∈ D.E0) :
    (D.E0.filter (D.closeRel e)).card ≤ 6 * D.q ^ 2 := by
  classical
  have hR : (D.E0.filter fun e' => D.closeRel e e' ∧ D.stepIdx e < D.stepIdx e').card ≤
      3 * D.q ^ 2 := by
    have := Finset.card_le_card_of_injOn (fun e' => (D.betwSet e e').card)
      (s := D.E0.filter fun e' => D.closeRel e e' ∧ D.stepIdx e < D.stepIdx e')
      (t := range (3 * D.q ^ 2)) ?_ ?_
    · simpa using this
    · intro e' he'
      have he'' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2.1
      simp only [Finset.mem_coe, Finset.mem_range]
      exact he''.2.2
    · intro e₁ he₁ e₂ he₂ heq
      have he₁ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      have he₂ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      unfold closeRel at he₁ he₂
      by_contra hne
      have hcol : e₁.2 = e₂.2 := he₁.2.1.1.trans he₂.2.1.1.symm
      have hidx : D.stepIdx e₁ ≠ D.stepIdx e₂ := fun h => hne (D.hstepInj e₁ he₁.1 e₂ he₂.1 hcol h)
      simp only at heq
      rcases lt_or_gt_of_ne hidx with h | h
      · have := D.betw_right_lt e e₁ e₂ he₁.1 he₁.2.1.1 he₁.2.1.2.1 he₁.2.2 h; omega
      · have := D.betw_right_lt e e₂ e₁ he₂.1 he₂.2.1.1 he₂.2.1.2.1 he₂.2.2 h; omega
  have hL : (D.E0.filter fun e' => D.closeRel e e' ∧ D.stepIdx e' < D.stepIdx e).card ≤
      3 * D.q ^ 2 := by
    have := Finset.card_le_card_of_injOn (fun e' => (D.betwSet e e').card)
      (s := D.E0.filter fun e' => D.closeRel e e' ∧ D.stepIdx e' < D.stepIdx e)
      (t := range (3 * D.q ^ 2)) ?_ ?_
    · simpa using this
    · intro e' he'
      have he'' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2.1
      simp only [Finset.mem_coe, Finset.mem_range]
      exact he''.2.2
    · intro e₁ he₁ e₂ he₂ heq
      have he₁ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
      have he₂ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
      unfold closeRel at he₁ he₂
      by_contra hne
      have hcol : e₁.2 = e₂.2 := he₁.2.1.1.trans he₂.2.1.1.symm
      have hidx : D.stepIdx e₁ ≠ D.stepIdx e₂ := fun h => hne (D.hstepInj e₁ he₁.1 e₂ he₂.1 hcol h)
      simp only at heq
      rcases lt_or_gt_of_ne hidx with h | h
      · have := D.betw_left_lt e e₂ e₁ he₂.1 he₂.2.1.1 he₂.2.1.2.1 he₂.2.2 h; omega
      · have := D.betw_left_lt e e₁ e₂ he₁.1 he₁.2.1.1 he₁.2.1.2.1 he₁.2.2 h; omega
  have hsub : D.E0.filter (D.closeRel e) ⊆
      (D.E0.filter fun e' => D.closeRel e e' ∧ D.stepIdx e < D.stepIdx e') ∪
      (D.E0.filter fun e' => D.closeRel e e' ∧ D.stepIdx e' < D.stepIdx e) := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_union] at he' ⊢
    have hne : D.stepIdx e' ≠ D.stepIdx e := by
      intro h
      have := D.hstepInj e' he'.1 e he he'.2.1 h
      rw [this] at he'
      exact lt_irrefl _ he'.2.2.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨he'.1, he'.2, h⟩
    · exact Or.inl ⟨he'.1, he'.2, h⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 3 * D.q ^ 2 + 3 * D.q ^ 2 := add_le_add hR hL
    _ = 6 * D.q ^ 2 := by ring

/-! ### 四环与六环（12.2 节） -/

/-- 图的边来自 ˋFˋ 中的对。 -/
lemma mem_edge {F : Finset (Rw × ℕ)} (hF : F ⊆ D.E0) {a : RL} {b : CL}
    (h : (a, b) ∈ F.image fun e => (D.rl e, D.cl e)) :
    ∃ e ∈ F, D.rl e = a ∧ D.cl e = b ∧ e.1 = D.rowOf a ∧ e.2 = D.colOf b := by
  obtain ⟨e, he, hab⟩ := Finset.mem_image.mp h
  simp only [Prod.mk.injEq] at hab
  refine ⟨e, he, hab.1, hab.2, ?_, ?_⟩
  · rw [← hab.1, D.hrl e (hF he)]
  · rw [← hab.2, D.hcl e (hF he)]

/-- 正文 12.2 节：没有四环。 -/
lemma noC4 (F : Finset (Rw × ℕ)) (hF : F ⊆ D.E0)
    (hR1 : ∀ e ∈ F, ∀ e' ∈ F, D.grpR e.1 = D.grpR e'.1 → D.ro e.1 = D.ro e'.1 → D.ri e.1 = D.ri e'.1)
    (hC1 : ∀ e ∈ F, ∀ e' ∈ F, D.grpC e.2 = D.grpC e'.2 → D.co e.2 = D.co e'.2 →
      D.ci e.2 = D.ci e'.2) :
    NoC4 (F.image fun e => (D.rl e, D.cl e)) := by
  intro a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22
  obtain ⟨e11, f11, r11, c11, p11, i11⟩ := D.mem_edge hF h11
  obtain ⟨e12, f12, r12, c12, p12, i12⟩ := D.mem_edge hF h12
  obtain ⟨e21, f21, r21, c21, p21, i21⟩ := D.mem_edge hF h21
  obtain ⟨e22, f22, r22, c22, p22, i22⟩ := D.mem_edge hF h22
  have hi : e11.2 ≠ e12.2 := by
    intro h
    have : e11 = e12 := Prod.ext (p11.trans p12.symm) h
    rw [this] at c11; exact hb (c11.symm.trans c12)
  have hp : e11.1 ≠ e21.1 := by
    intro h
    have : e11 = e21 := Prod.ext h (i11.trans i21.symm)
    rw [this] at r11; exact ha (r11.symm.trans r21)
  have g1 := D.hgrp e11 (hF f11)
  have g2 := D.hgrp e12 (hF f12)
  have g3 := D.hgrp e21 (hF f21)
  have hco : D.co e11.2 ≠ D.co e12.2 := by
    intro h
    have hg : D.grpC e11.2 = D.grpC e12.2 := by rw [← g1, ← g2, p11, p12]
    exact hi (D.hcolLetter e11 (hF f11) e12 (hF f12) hg h (hC1 e11 f11 e12 f12 hg h))
  have i1 := D.hinc e11 (hF f11)
  have i2 := D.hinc e12 (hF f12)
  have i3 := D.hinc e21 (hF f21)
  have i4 := D.hinc e22 (hF f22)
  rw [p12.trans p11.symm] at i2
  rw [i21.trans i11.symm] at i3
  rw [p22.trans p21.symm, i22.trans i12.symm] at i4
  have hro := D.geom _ _ hco _ _ i1 i2 i3 i4
  have hg : D.grpR e11.1 = D.grpR e21.1 := by rw [g1, g3, i11, i21]
  exact hp (D.hrowLetter e11 (hF f11) e21 (hF f21) hg hro (hR1 e11 f11 e21 f21 hg hro))

/-- 两个在同一长度 ˋkˋ 区间内的 ˋkˋ 的倍数相等（12.2 节最后一段）。 -/
lemma pos_eq (k m M₁ M₂ z₁ z₂ : ℝ) (hk : 1 ≤ k) (b₁ b₂ : Prop) [Decidable b₁] [Decidable b₂]
    (h₁ : b₁ → m ≤ z₁ ∧ z₁ ≤ M₁) (h₁' : ¬ b₁ → m ≤ z₁ ∧ z₁ ≤ M₁ + (k - 1))
    (h₂ : b₂ → m ≤ z₂ ∧ z₂ ≤ M₂) (h₂' : ¬ b₂ → m ≤ z₂ ∧ z₂ ≤ M₂ + (k - 1))
    (hw₁ : M₁ ≤ m + (k - 1)) (hw₂ : M₂ ≤ m + (k - 1))
    (hM : M₁ - (if b₁ then k - 1 else 0) = M₂ - (if b₂ then k - 1 else 0))
    (hb : b₁ ∨ b₂) (hd₁ : ∃ n : ℤ, z₁ = k * n) (hd₂ : ∃ n : ℤ, z₂ = k * n) : z₁ = z₂ := by
  have r₁ : m ≤ z₁ ∧ z₁ ≤ m + (k - 1) := by
    by_cases c₁ : b₁
    · exact ⟨(h₁ c₁).1, (h₁ c₁).2.trans hw₁⟩
    · have c₂ : b₂ := hb.resolve_left c₁
      rw [if_neg c₁, if_pos c₂] at hM
      exact ⟨(h₁' c₁).1, by linarith [(h₁' c₁).2]⟩
  have r₂ : m ≤ z₂ ∧ z₂ ≤ m + (k - 1) := by
    by_cases c₂ : b₂
    · exact ⟨(h₂ c₂).1, (h₂ c₂).2.trans hw₂⟩
    · have c₁ : b₁ := hb.resolve_right c₂
      rw [if_neg c₂, if_pos c₁] at hM
      exact ⟨(h₂' c₂).1, by linarith [(h₂' c₂).2]⟩
  obtain ⟨a, rfl⟩ := hd₁
  obtain ⟨b, rfl⟩ := hd₂
  have hk0 : (0 : ℝ) ≤ k := by linarith
  rcases lt_trichotomy a b with h | h | h
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    have := mul_le_mul_of_nonneg_left h' hk0
    linarith [r₁.1, r₂.2]
  · rw [h]
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    have := mul_le_mul_of_nonneg_left h' hk0
    linarith [r₂.1, r₁.2]

/-- (36) 的违例行。 -/
noncomputable def viol (e : Rw × ℕ) : Finset Rw :=
  (univ : Finset Rw).filter fun s => s ∉ D.Act e.2 ∧
    ¬ (D.mm e s = 0 ∧ D.MM e s = if s < e.1 then (D.k s : ℝ) - 1 else 0)

/-- 在另一列中活跃的、两步之间的原表项至多 ˋq²ˋ 个（它们的点必须是两线的交点）。 -/
lemma card_active_other (eP eQ j : Rw × ℕ) (hP : eP ∈ D.E0) (hj : j ∈ D.E0)
    (hco : D.co j.2 ≠ D.co eP.2) (hg : D.grpC j.2 = D.grpC eP.2) :
    ((D.betwSet eP eQ).filter fun x => x.1 ∈ D.Act j.2).card ≤ D.q ^ 2 := by
  have := Finset.card_le_card_of_injOn (fun x : Rw × ℕ => D.ri x.1)
    (s := (D.betwSet eP eQ).filter fun x => x.1 ∈ D.Act j.2)
    (t := (univ : Finset (Fin (D.q ^ 2))))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  · simpa using this
  intro x hx y hy hxy
  have hx := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  have hy := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hx1 := Finset.mem_filter.mp hx.1
  have hy1 := Finset.mem_filter.mp hy.1
  simp only at hxy
  have gx : D.grpR x.1 = D.grpC j.2 := by rw [D.hgrp x hx1.1, hx1.2.1, hg]
  have gy : D.grpR y.1 = D.grpC j.2 := by rw [D.hgrp y hy1.1, hy1.2.1, hg]
  have ix1 := D.hinc x hx1.1
  have iy1 := D.hinc y hy1.1
  rw [hx1.2.1] at ix1
  rw [hy1.2.1] at iy1
  have ix2 := D.hactInc x hx1.1 j hj hx.2 gx
  have iy2 := D.hactInc y hy1.1 j hj hy.2 gy
  have hro := D.geom _ _ hco.symm _ _ ix1 ix2 iy1 iy2
  have h1 := D.hrowLetter x hx1.1 y hy1.1 (gx.trans gy.symm) hro hxy
  exact Prod.ext h1 (hx1.2.1.trans hy1.2.1.symm)

/-- 在两步之间选一个行 ˋsˋ：在另两列都不活跃，且另两列的四对标签在 ˋsˋ 上满足 (36)。 -/
lemma exists_witness (eP eQ : Rw × ℕ) (hP : eP ∈ D.E0)
    (hbig : 3 * D.q ^ 2 ≤ (D.betwSet eP eQ).card)
    (j₂ j₃ : Rw × ℕ) (hj₂ : j₂ ∈ D.E0) (hj₃ : j₃ ∈ D.E0)
    (hco₂ : D.co j₂.2 ≠ D.co eP.2) (hco₃ : D.co j₃.2 ≠ D.co eP.2)
    (hg₂ : D.grpC j₂.2 = D.grpC eP.2) (hg₃ : D.grpC j₃.2 = D.grpC eP.2)
    (f₁ f₂ f₃ f₄ : Rw × ℕ) (hf₁ : f₁ ∈ D.E0) (hf₂ : f₂ ∈ D.E0) (hf₃ : f₃ ∈ D.E0)
    (hf₄ : f₄ ∈ D.E0) (hc₁ : f₁.2 = j₂.2) (hc₂ : f₂.2 = j₂.2) (hc₃ : f₃.2 = j₃.2)
    (hc₄ : f₄.2 = j₃.2) :
    ∃ x ∈ D.betwSet eP eQ, x.1 ∉ D.Act j₂.2 ∧ x.1 ∉ D.Act j₃.2 ∧
      (∀ f, (f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄) →
        D.mm f x.1 = 0 ∧ D.MM f x.1 = if x.1 < f.1 then (D.k x.1 : ℝ) - 1 else 0) := by
  classical
  set B := D.betwSet eP eQ with hB
  set U := D.viol f₁ ∪ D.viol f₂ ∪ D.viol f₃ ∪ D.viol f₄ with hU
  have hA₂ := D.card_active_other eP eQ j₂ hP hj₂ hco₂ hg₂
  have hA₃ := D.card_active_other eP eQ j₃ hP hj₃ hco₃ hg₃
  rw [← hB] at hA₂ hA₃
  have hV : (B.filter fun x => x.1 ∈ U).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x : Rw × ℕ => x.1)
    · intro x hx; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · intro x hx y hy hxy
      have hx := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hy := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      exact Prod.ext hxy (hx.2.1.trans hy.2.1.symm)
  have hUcard : (U.card : ℝ) < 400 * lam D.q := by
    have h1 := D.h36 f₁ hf₁
    have h2 := D.h36 f₂ hf₂
    have h3 := D.h36 f₃ hf₃
    have h4 := D.h36 f₄ hf₄
    have hu : U.card ≤ (D.viol f₁).card + (D.viol f₂).card + (D.viol f₃).card + (D.viol f₄).card := by
      have a1 := Finset.card_union_le (D.viol f₁ ∪ D.viol f₂ ∪ D.viol f₃) (D.viol f₄)
      have a2 := Finset.card_union_le (D.viol f₁ ∪ D.viol f₂) (D.viol f₃)
      have a3 := Finset.card_union_le (D.viol f₁) (D.viol f₂)
      rw [hU]; omega
    have : (U.card : ℝ) ≤ (D.viol f₁).card + (D.viol f₂).card + (D.viol f₃).card +
        (D.viol f₄).card := by exact_mod_cast hu
    unfold viol at this
    linarith
  have hq2 := q_sq_big D.h30
  have hex : ∃ x ∈ B, x.1 ∉ D.Act j₂.2 ∧ x.1 ∉ D.Act j₃.2 ∧ x.1 ∉ U := by
    by_contra hcon
    push Not at hcon
    have hsub : B ⊆ (B.filter fun x => x.1 ∈ D.Act j₂.2) ∪ (B.filter fun x => x.1 ∈ D.Act j₃.2) ∪
        (B.filter fun x => x.1 ∈ U) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases a : x.1 ∈ D.Act j₂.2
      · exact Or.inl (Or.inl ⟨hx, a⟩)
      · by_cases b : x.1 ∈ D.Act j₃.2
        · exact Or.inl (Or.inr ⟨hx, b⟩)
        · exact Or.inr ⟨hx, hcon x hx a b⟩
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le ((B.filter fun x => x.1 ∈ D.Act j₂.2) ∪
      (B.filter fun x => x.1 ∈ D.Act j₃.2)) (B.filter fun x => x.1 ∈ U)
    have c3 := Finset.card_union_le (B.filter fun x => x.1 ∈ D.Act j₂.2)
      (B.filter fun x => x.1 ∈ D.Act j₃.2)
    have c4 : B.card ≤ D.q ^ 2 + D.q ^ 2 + U.card := by omega
    have c5 : (B.card : ℝ) ≤ (D.q : ℝ) ^ 2 + (D.q : ℝ) ^ 2 + U.card := by exact_mod_cast c4
    have c6 : (3 : ℝ) * (D.q : ℝ) ^ 2 ≤ B.card := by exact_mod_cast hbig
    linarith
  obtain ⟨x, hxB, hx2, hx3, hxU⟩ := hex
  refine ⟨x, hxB, hx2, hx3, ?_⟩
  have hxE := (Finset.mem_filter.mp hxB).1
  have hxR : x.1 ∈ (univ : Finset Rw) := Finset.mem_univ _
  have key : ∀ f, f.2 = j₂.2 ∨ f.2 = j₃.2 → x.1 ∉ D.viol f →
      D.mm f x.1 = 0 ∧ D.MM f x.1 = if x.1 < f.1 then (D.k x.1 : ℝ) - 1 else 0 := by
    intro f hf hnv
    by_contra hc
    apply hnv
    simp only [viol, Finset.mem_filter]
    refine ⟨hxR, ?_, hc⟩
    rcases hf with h | h <;> rw [h] <;> assumption
  intro f hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact key _ (Or.inl hc₁) (fun h => hxU (by simp [hU, h]))
  · exact key _ (Or.inl hc₂) (fun h => hxU (by simp [hU, h]))
  · exact key _ (Or.inr hc₃) (fun h => hxU (by simp [hU, h]))
  · exact key _ (Or.inr hc₄) (fun h => hxU (by simp [hU, h]))

/-- 正文 12.2 节：没有六环。 -/
lemma noC6 (F : Finset (Rw × ℕ)) (hF : F ⊆ D.E0)
    (hC1 : ∀ e ∈ F, ∀ e' ∈ F, D.grpC e.2 = D.grpC e'.2 → D.co e.2 = D.co e'.2 →
      D.ci e.2 = D.ci e'.2)
    (hNC : ∀ e ∈ F, ∀ e' ∈ F, ¬ D.closeRel e e') :
    NoC6 (F.image fun e => (D.rl e, D.cl e)) := by
  intro a₁ a₂ a₃ b₁ b₂ b₃ ha12 _ _ hb12 hb13 _ h11 h21 h22 h32 h33 h13
  obtain ⟨e1, f1, r1, c1, p1, i1⟩ := D.mem_edge hF h11
  obtain ⟨e2, f2, r2, c2, p2, i2⟩ := D.mem_edge hF h21
  obtain ⟨e3, f3, r3, c3, p3, i3⟩ := D.mem_edge hF h22
  obtain ⟨e4, f4, r4, c4, p4, i4⟩ := D.mem_edge hF h32
  obtain ⟨e5, f5, r5, c5, p5, i5⟩ := D.mem_edge hF h33
  obtain ⟨e6, f6, r6, c6, p6, i6⟩ := D.mem_edge hF h13
  have E1 := hF f1
  have E2 := hF f2
  have E3 := hF f3
  have E4 := hF f4
  have E5 := hF f5
  have E6 := hF f6
  have hcol12 : e1.2 = e2.2 := i1.trans i2.symm
  have hcol34 : e3.2 = e4.2 := i3.trans i4.symm
  have hcol56 : e5.2 = e6.2 := i5.trans i6.symm
  have hrow16 : e1.1 = e6.1 := p1.trans p6.symm
  have hrow23 : e2.1 = e3.1 := p2.trans p3.symm
  have hrow45 : e4.1 = e5.1 := p4.trans p5.symm
  have hc13 : e1.2 ≠ e3.2 := by
    intro h
    have : e2 = e3 := Prod.ext hrow23 (hcol12.symm.trans h)
    rw [this] at c2; exact hb12 (c2.symm.trans c3)
  have hc15 : e1.2 ≠ e5.2 := by
    intro h
    have : e1 = e6 := Prod.ext hrow16 (h.trans hcol56)
    rw [this] at c1; exact hb13 (c1.symm.trans c6)
  have gC3 : D.grpC e3.2 = D.grpC e1.2 := by
    rw [← D.hgrp e3 E3, ← hrow23, D.hgrp e2 E2, ← hcol12]
  have gC5 : D.grpC e5.2 = D.grpC e1.2 := by
    rw [hcol56, ← D.hgrp e6 E6, ← hrow16, D.hgrp e1 E1]
  have hco3 : D.co e3.2 ≠ D.co e1.2 := by
    intro h
    exact hc13 (D.hcolLetter e1 E1 e3 E3 gC3.symm h.symm (hC1 e1 f1 e3 f3 gC3.symm h.symm))
  have hco5 : D.co e5.2 ≠ D.co e1.2 := by
    intro h
    exact hc15 (D.hcolLetter e1 E1 e5 E5 gC5.symm h.symm (hC1 e1 f1 e5 f5 gC5.symm h.symm))
  have he12 : e1 ≠ e2 := by
    intro h; rw [h] at r1; exact ha12 (r1.symm.trans r2)
  have hrow12 : e1.1 ≠ e2.1 := fun h => he12 (Prod.ext h hcol12)
  -- 在第一列的两步之间选见证行
  obtain ⟨x, hxE, hx2, hxlt, hxlo, hxhi, hxA3, hxA5, hxf⟩ : ∃ x, x ∈ D.E0 ∧ x.2 = e1.2 ∧
      x.1 < max e1.1 e2.1 ∧ min (D.stepIdx e1) (D.stepIdx e2) < D.stepIdx x ∧
      D.stepIdx x < max (D.stepIdx e1) (D.stepIdx e2) ∧ x.1 ∉ D.Act e3.2 ∧ x.1 ∉ D.Act e5.2 ∧
      (∀ f, (f = e3 ∨ f = e4 ∨ f = e5 ∨ f = e6) →
        D.mm f x.1 = 0 ∧ D.MM f x.1 = if x.1 < f.1 then (D.k x.1 : ℝ) - 1 else 0) := by
    rcases lt_or_gt_of_ne hrow12 with h | h
    · have hbig : 3 * D.q ^ 2 ≤ (D.betwSet e2 e1).card := by
        by_contra hlt; push Not at hlt
        exact hNC e2 f2 e1 f1 ⟨hcol12, h, hlt⟩
      obtain ⟨x, hxB, hx3, hx5, hxf⟩ := D.exists_witness e2 e1 E2 hbig e3 e5 E3 E5
        (by rw [← hcol12]; exact hco3) (by rw [← hcol12]; exact hco5)
        (by rw [← hcol12]; exact gC3) (by rw [← hcol12]; exact gC5)
        e3 e4 e5 e6 E3 E4 E5 E6 rfl hcol34.symm rfl hcol56.symm
      simp only [betwSet, Finset.mem_filter] at hxB
      refine ⟨x, hxB.1, hxB.2.1.trans hcol12.symm, lt_max_of_lt_right hxB.2.2.1, by omega, by omega,
        hx3, hx5, hxf⟩
    · have hbig : 3 * D.q ^ 2 ≤ (D.betwSet e1 e2).card := by
        by_contra hlt; push Not at hlt
        exact hNC e1 f1 e2 f2 ⟨hcol12.symm, h, hlt⟩
      obtain ⟨x, hxB, hx3, hx5, hxf⟩ := D.exists_witness e1 e2 E1 hbig e3 e5 E3 E5
        hco3 hco5 gC3 gC5 e3 e4 e5 e6 E3 E4 E5 E6 rfl hcol34.symm rfl hcol56.symm
      simp only [betwSet, Finset.mem_filter] at hxB
      refine ⟨x, hxB.1, hxB.2.1, lt_max_of_lt_left hxB.2.2.1, by omega, by omega, hx3, hx5, hxf⟩
  set s := x.1 with hs
  -- (35) 在 s 上对六条边成立
  obtain ⟨m1, M1, w1⟩ := D.h35 e1 E1 s (Or.inl ⟨x, hxE, hx2, rfl⟩)
  obtain ⟨m2, M2, w2⟩ := D.h35 e2 E2 s (Or.inl ⟨x, hxE, hx2.trans hcol12, rfl⟩)
  obtain ⟨m3, M3, -⟩ := D.h35 e3 E3 s (Or.inr hxA3)
  obtain ⟨m4, M4, -⟩ := D.h35 e4 E4 s (Or.inr (by rw [← hcol34]; exact hxA3))
  obtain ⟨m5, M5, -⟩ := D.h35 e5 E5 s (Or.inr hxA5)
  obtain ⟨m6, M6, -⟩ := D.h35 e6 E6 s (Or.inr (by rw [← hcol56]; exact hxA5))
  obtain ⟨z3, Z3⟩ := hxf e3 (Or.inl rfl)
  obtain ⟨z4, Z4⟩ := hxf e4 (Or.inr (Or.inl rfl))
  obtain ⟨z5, Z5⟩ := hxf e5 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨z6, Z6⟩ := hxf e6 (Or.inr (Or.inr (Or.inr rfl)))
  rw [r1, c1] at m1 M1
  rw [r2, c2] at m2 M2
  rw [r3, c3] at m3 M3
  rw [r4, c4] at m4 M4
  rw [r5, c5] at m5 M5
  rw [r6, c6] at m6 M6
  rw [← hrow23] at Z3
  rw [hrow45] at Z4
  rw [← hrow16] at Z6
  -- 绕六环交替相加
  have hm : D.mm e2 s = D.mm e1 s := by linarith
  have hM : D.MM e1 s - (if s < e1.1 then (D.k s : ℝ) - 1 else 0) =
      D.MM e2 s - (if s < e2.1 then (D.k s : ℝ) - 1 else 0) := by linarith
  -- 两步在 s 坐标上的位置相同
  have hk1 : (1 : ℝ) ≤ D.k s := by exact_mod_cast D.hk s
  have hs1 : s ≠ e1.1 := by
    intro h
    have : x = e1 := Prod.ext h hx2
    rw [this] at hxlo hxhi; omega
  have hs2 : s ≠ e2.1 := by
    intro h
    have : x = e2 := Prod.ext h (hx2.trans hcol12)
    rw [this] at hxlo hxhi; omega
  have hact1 : s ∈ D.Act e1.2 := by rw [← hx2]; exact D.hTabAct x hxE
  have hact2 : s ∈ D.Act e2.2 := by rw [← hcol12, ← hx2]; exact D.hTabAct x hxE
  have hz : D.z e1 s = D.z e2 s := by
    apply pos_eq (D.k s) (D.mm e1 s) (D.MM e1 s) (D.MM e2 s) (D.z e1 s) (D.z e2 s) hk1
      (s < e1.1) (s < e2.1)
    · exact fun h => D.hzLow e1 E1 s h
    · exact fun h => D.hzHigh e1 E1 s (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hs1))
    · intro h; rw [← hm]; exact D.hzLow e2 E2 s h
    · intro h; rw [← hm]; exact D.hzHigh e2 E2 s (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hs2))
    · exact w1
    · rw [← hm]; exact w2
    · exact hM
    · exact lt_max_iff.mp hxlt
    · exact D.hres e1 E1 s hact1
    · exact D.hres e2 E2 s hact2
  -- 但两步之间有一个第 s 行的步，坐标严格增加
  have hne : D.stepIdx e1 ≠ D.stepIdx e2 := fun h => he12 (D.hstepInj e1 E1 e2 E2 hcol12 h)
  rcases lt_or_gt_of_ne hne with h | h
  · have := D.hstrict e1 E1 e2 E2 x hxE hcol12 hx2 (by omega) (by omega)
    rw [← hs, hz] at this; exact lt_irrefl _ this
  · have := D.hstrict e2 E2 e1 E1 x hxE hcol12.symm (hx2.trans hcol12) (by omega) (by omega)
    rw [← hs, hz] at this; exact lt_irrefl _ this

/-! ### 数值部分 -/

/-- 12.1 节的数值：选取的正份额至少 1/2，且保留边数的平均下界大于 ˋq^{2.85}ˋ。 -/
lemma sec12_numeric (T L Z Ncl E1c VrC VcC : ℝ) (hZ : 24 ≤ Z) (hTZ : Z ≤ T) (hZL : Z * L < T)
    (hL : 1 ≤ L) (hN1 : T ^ 10000 ≤ Ncl) (hN2 : Ncl ≤ 2 * T ^ 10000)
    (hE1 : T ^ 700000 / (3 * L) ≤ E1c) (hVr : VrC ≤ Z * T ^ 400000) (hVc : VcC ≤ Z * T ^ 400100)
    (hVr0 : 0 ≤ VrC) (hVc0 : 0 ≤ VcC) :
    (1 / 2 : ℝ) ≤ 1 - ((VrC / (Ncl * T ^ 200000) + VcC / T ^ 200000 + 2 * T ^ 2000) / T ^ 203000 +
        6 * T ^ 200000 / (Ncl * T ^ 200000)) ∧
    T ^ 285000 < E1c / (Ncl * T ^ 200000 * T ^ 200000) * (1 / 2) := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hZ0 : 0 < Z := by linarith
  have hNcl : 0 < Ncl := lt_of_lt_of_le (by positivity) hN1
  have hpow : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ hT1 h
  constructor
  · -- 各项的界
    have hA : VrC / (Ncl * T ^ 200000) ≤ Z * T ^ 200100 := by
      rw [div_le_iff₀ (by positivity)]
      calc VrC ≤ Z * T ^ 400000 := hVr
        _ = Z * (T ^ 200100 * T ^ 199900) := by ring
        _ ≤ Z * (T ^ 200100 * (T ^ 10000 * T ^ 200000)) := by
            apply mul_le_mul_of_nonneg_left _ hZ0.le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← pow_add]; exact hpow _ _ (by norm_num)
        _ ≤ Z * (T ^ 200100 * (Ncl * T ^ 200000)) := by
            apply mul_le_mul_of_nonneg_left _ hZ0.le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hN1 (by positivity)
        _ = Z * T ^ 200100 * (Ncl * T ^ 200000) := by ring
    have hB : VcC / T ^ 200000 ≤ Z * T ^ 200100 := by
      rw [div_le_iff₀ (by positivity)]
      calc VcC ≤ Z * T ^ 400100 := hVc
        _ = Z * T ^ 200100 * T ^ 200000 := by ring
    have hC : 2 * T ^ 2000 ≤ 2 * (Z * T ^ 200100) := by
      have : T ^ 2000 ≤ T ^ 200100 := hpow _ _ (by norm_num)
      have : T ^ 200100 ≤ Z * T ^ 200100 := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hsum : (VrC / (Ncl * T ^ 200000) + VcC / T ^ 200000 + 2 * T ^ 2000) / T ^ 203000 ≤
        1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 16 * Z * T ^ 200100 ≤ T ^ 203000 := by
        have : 16 * Z ≤ T ^ 2900 := by
          calc 16 * Z ≤ Z * Z := by nlinarith
            _ ≤ T * T := mul_le_mul hTZ hTZ hZ0.le hT0.le
            _ = T ^ 2 := by ring
            _ ≤ T ^ 2900 := hpow _ _ (by norm_num)
        calc 16 * Z * T ^ 200100 ≤ T ^ 2900 * T ^ 200100 :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = T ^ 203000 := by ring
      linarith
    have hD : 6 * T ^ 200000 / (Ncl * T ^ 200000) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (24 : ℝ) ≤ Ncl := by
        calc (24 : ℝ) ≤ Z := hZ
          _ ≤ T := hTZ
          _ = T ^ 1 := (pow_one T).symm
          _ ≤ T ^ 10000 := hpow _ _ (by norm_num)
          _ ≤ Ncl := hN1
      have h0 : (0 : ℝ) ≤ T ^ 200000 := by positivity
      nlinarith
    linarith
  · have hLpos : 0 < L := by linarith
    have hden : Ncl * T ^ 200000 * T ^ 200000 ≤ 2 * T ^ 410000 := by
      calc Ncl * T ^ 200000 * T ^ 200000 ≤ 2 * T ^ 10000 * T ^ 200000 * T ^ 200000 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hN2 (by positivity)
        _ = 2 * T ^ 410000 := by ring
    have hmu : T ^ 290000 / (6 * L) ≤ E1c / (Ncl * T ^ 200000 * T ^ 200000) := by
      rw [le_div_iff₀ (by positivity)]
      calc T ^ 290000 / (6 * L) * (Ncl * T ^ 200000 * T ^ 200000)
          ≤ T ^ 290000 / (6 * L) * (2 * T ^ 410000) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = T ^ 700000 / (3 * L) := by field_simp; ring
        _ ≤ E1c := hE1
    have h12 : 12 * L * T ^ 285000 < T ^ 290000 := by
      have : 12 * L < T ^ 5000 := by
        calc 12 * L ≤ Z * L := mul_le_mul_of_nonneg_right (by linarith) hLpos.le
          _ < T := hZL
          _ = T ^ 1 := (pow_one T).symm
          _ ≤ T ^ 5000 := hpow _ _ (by norm_num)
      calc 12 * L * T ^ 285000 < T ^ 5000 * T ^ 285000 :=
            mul_lt_mul_of_pos_right this (by positivity)
        _ = T ^ 290000 := by ring
    have : T ^ 285000 < T ^ 290000 / (6 * L) * (1 / 2) := by
      rw [show T ^ 290000 / (6 * L) * (1 / 2) = T ^ 290000 / (12 * L) by field_simp; ring]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    calc T ^ 285000 < T ^ 290000 / (6 * L) * (1 / 2) := this
      _ ≤ E1c / (Ncl * T ^ 200000 * T ^ 200000) * (1 / 2) :=
          mul_le_mul_of_nonneg_right hmu (by norm_num)

/-! ### 第 12 节的结论 -/

include D in
set_option maxHeartbeats 4000000 in
/-- 正文第 12 节：第 11 节结束时的数据导出矛盾。 -/
theorem false_of_sec12 [Fintype RO] [DecidableEq RO] [Fintype CO] [DecidableEq CO]
    [Fintype G] [DecidableEq G] : False := by
  classical
  set T := Tq D.q with hT
  set L := lam D.q with hL
  have hL1 : 1 ≤ L := one_le_lam D.h30
  have hT1 : 1 ≤ T := one_le_Tq D.h30
  have hT0 : 0 < T := by linarith
  have hTZ : (2:ℝ) ^ 1000 ≤ T := Tq_big D.h30
  have hZL : (2:ℝ) ^ 1000 * L < T := lam_le_Tq D.h30
  have hZ24 : (24:ℝ) ≤ 2 ^ 1000 :=
    le_trans (by norm_num : (24:ℝ) ≤ 2 ^ 5) (two_pow_ge 5 (by norm_num))
  have hq2 : ((D.q ^ 2 : ℕ) : ℝ) = T ^ 200000 := by rw [q_cast_pow D.h30]
  set Ncl : ℕ := ⌈T ^ 10000⌉₊ with hNcl
  have hN1 : T ^ 10000 ≤ (Ncl : ℝ) := Nat.le_ceil _
  have hN2 : (Ncl : ℝ) ≤ 2 * T ^ 10000 := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ T ^ 10000 by positivity)
    have h2 : (1:ℝ) ≤ T ^ 10000 := one_le_pow₀ hT1
    rw [← hNcl] at h1
    linarith
  have hNclpos : 0 < Ncl := by
    have : (0:ℝ) < Ncl := lt_of_lt_of_le (by positivity) hN1
    exact_mod_cast this
  have hqpos : 0 < D.q ^ 2 := by have := two_le_q D.h30; positivity
  have hle : D.q ^ 2 ≤ Ncl * D.q ^ 2 := Nat.le_mul_of_pos_left _ hNclpos
  have hNRpos : 0 < Ncl * D.q ^ 2 := Nat.mul_pos hNclpos hqpos
  let S : SelData (G × RO) (G × CO) (Rw × ℕ) RL CL (Ncl * D.q ^ 2) (D.q ^ 2) :=
    { Ed := D.E1
      rk := fun e => (D.grpR e.1, D.ro e.1)
      rv := fun e => Fin.castLE hle (D.ri e.1)
      ck := fun e => (D.grpC e.2, D.co e.2)
      cv := fun e => D.ci e.2
      Vr := univ.filter fun a : RL => D.rowOf a ∈ D.E1.image Prod.fst
      vrk := fun a => (D.grpR (D.rowOf a), D.ro (D.rowOf a))
      vrv := fun a => Fin.castLE hle (D.ri (D.rowOf a))
      Vc := univ.filter fun b : CL => D.colOf b ∈ D.E1.image Prod.snd
      vck := fun b => (D.grpC (D.colOf b), D.co (D.colOf b))
      vcv := fun b => D.ci (D.colOf b) }
  have hcastinj := Fin.castLE_injective hle
  -- 选取所需的各条件
  have hE1 := D.card_E1
  rw [← hT, ← hL] at hE1
  have hEd : S.Ed.Nonempty := by
    rw [← Finset.card_pos]
    have : (0:ℝ) < T ^ 700000 / (3 * L) := by positivity
    have : (0:ℝ) < D.E1.card := lt_of_lt_of_le this hE1
    exact_mod_cast this
  have hclose : ∀ e ∈ S.Ed, ∀ e' ∈ S.Ed, D.closeRel e e' →
      S.ck e' = S.ck e ∧ S.cv e' = S.cv e ∧ (S.rk e' = S.rk e → S.rv e' ≠ S.rv e) := by
    intro e he e' he' hcl
    obtain ⟨hc, hr, -⟩ := hcl
    refine ⟨by simp [S, hc], by simp [S, hc], ?_⟩
    intro hrk hrv
    have hrk' : D.grpR e'.1 = D.grpR e.1 ∧ D.ro e'.1 = D.ro e.1 := by
      simpa [S, Prod.mk.injEq] using hrk
    have hrv' : Fin.castLE hle (D.ri e'.1) = Fin.castLE hle (D.ri e.1) := hrv
    have := D.hrowLetter e' (D.E1_subset he') e (D.E1_subset he) hrk'.1 hrk'.2 (hcastinj hrv')
    rw [this] at hr
    exact lt_irrefl _ hr
  have hCl : ∀ e ∈ S.Ed, ((S.Ed.filter (D.closeRel e)).card : ℝ) ≤ ((6 * D.q ^ 2 : ℕ) : ℝ) := by
    intro e he
    have h1 : (S.Ed.filter (D.closeRel e)).card ≤ (D.E0.filter (D.closeRel e)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ D.E1_subset)
    have h2 := D.card_close e (D.E1_subset he)
    exact_mod_cast h1.trans h2
  have hsR : ∀ e ∈ S.Ed,
      ((S.Vr.filter fun v => S.vrk v = S.rk e ∧ S.vrv v = S.rv e).card : ℝ) ≤ T ^ 2000 := by
    intro e he
    have hsub : (S.Vr.filter fun v => S.vrk v = S.rk e ∧ S.vrv v = S.rv e) ⊆
        univ.filter fun a : RL => D.rowOf a = e.1 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha' := Finset.mem_filter.mp ha
      have h1 := (Finset.mem_filter.mp ha'.1).2
      obtain ⟨e'', he'', he''1⟩ := Finset.mem_image.mp h1
      have hk : D.grpR (D.rowOf a) = D.grpR e.1 ∧ D.ro (D.rowOf a) = D.ro e.1 := by
        simpa [S, Prod.mk.injEq] using ha'.2.1
      have hv : Fin.castLE hle (D.ri (D.rowOf a)) = Fin.castLE hle (D.ri e.1) := ha'.2.2
      rw [← he''1] at hk hv ⊢
      exact D.hrowLetter e'' (D.E1_subset he'') e (D.E1_subset he) hk.1 hk.2 (hcastinj hv)
    have h2 := Finset.card_le_card hsub
    have h3 := (Finset.mem_filter.mp he).2.1
    calc ((S.Vr.filter fun v => S.vrk v = S.rk e ∧ S.vrv v = S.rv e).card : ℝ)
        ≤ D.nRL e.1 := by unfold nRL; exact_mod_cast h2
      _ ≤ T ^ 2000 := h3
  have hsC : ∀ e ∈ S.Ed,
      ((S.Vc.filter fun w => S.vck w = S.ck e ∧ S.vcv w = S.cv e).card : ℝ) ≤ T ^ 2000 := by
    intro e he
    have hsub : (S.Vc.filter fun w => S.vck w = S.ck e ∧ S.vcv w = S.cv e) ⊆
        univ.filter fun b : CL => D.colOf b = e.2 := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb' := Finset.mem_filter.mp hb
      have h1 := (Finset.mem_filter.mp hb'.1).2
      obtain ⟨e'', he'', he''1⟩ := Finset.mem_image.mp h1
      have hk : D.grpC (D.colOf b) = D.grpC e.2 ∧ D.co (D.colOf b) = D.co e.2 := by
        simpa [S, Prod.mk.injEq] using hb'.2.1
      have hv : D.ci (D.colOf b) = D.ci e.2 := hb'.2.2
      rw [← he''1] at hk hv ⊢
      exact D.hcolLetter e'' (D.E1_subset he'') e (D.E1_subset he) hk.1 hk.2 hv
    have h2 := Finset.card_le_card hsub
    have h3 := (Finset.mem_filter.mp he).2.2
    calc ((S.Vc.filter fun w => S.vck w = S.ck e ∧ S.vcv w = S.cv e).card : ℝ)
        ≤ D.nCL e.2 := by unfold nCL; exact_mod_cast h2
      _ ≤ T ^ 2000 := h3
  -- 数值
  have hNRr : ((Ncl * D.q ^ 2 : ℕ) : ℝ) = Ncl * T ^ 200000 := by push_cast; rw [← hq2]; push_cast; ring
  have hVr : (S.Vr.card : ℝ) ≤ 2 ^ 1000 * T ^ 400000 := by
    have h1 : (S.Vr.card : ℝ) ≤ Fintype.card RL := by exact_mod_cast Finset.card_le_univ _
    have h2 := D.hRL
    rw [D.q_pow_T] at h2
    exact h1.trans h2
  have hVc : (S.Vc.card : ℝ) ≤ 2 ^ 1000 * T ^ 400100 := by
    have h1 : (S.Vc.card : ℝ) ≤ Fintype.card CL := by exact_mod_cast Finset.card_le_univ _
    have h2 := D.hCL
    have h := q_rpow_eq D.h30 400100
    push_cast at h
    rw [h] at h2
    exact h1.trans h2
  obtain ⟨hnum1, hnum2⟩ := sec12_numeric T L (2 ^ 1000) Ncl D.E1.card S.Vr.card S.Vc.card hZ24 hTZ hZL
    hL1 hN1 hN2 hE1 hVr hVc (by positivity) (by positivity)
  have hpos : 0 < 1 - ((S.Vr.card / ((Ncl * D.q ^ 2 : ℕ) : ℝ) + S.Vc.card / ((D.q ^ 2 : ℕ) : ℝ) +
      2 * T ^ 2000) / T ^ 203000 + ((6 * D.q ^ 2 : ℕ) : ℝ) / ((Ncl * D.q ^ 2 : ℕ) : ℝ)) := by
    rw [hNRr, hq2]
    have : ((6 * D.q ^ 2 : ℕ) : ℝ) = 6 * T ^ 200000 := by push_cast; rw [← hq2]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨ω, hV, hK⟩ := S.selection hNRpos hqpos hEd D.closeRel hclose
    ((6 * D.q ^ 2 : ℕ) : ℝ) (T ^ 2000) (T ^ 203000) (by positivity) hCl hsR hsC hpos
  -- 保留的边与相近对
  set KE := S.Ed.filter (S.kept ω) with hKE
  set CP := (S.Ed ×ˢ S.Ed).filter fun x => D.closeRel x.1 x.2 ∧ S.kept ω x.1 ∧ S.kept ω x.2
    with hCP
  set F := KE.filter fun e => ∀ e' ∈ KE, ¬ D.closeRel e e' with hFdef
  have hFsub : F ⊆ D.E0 := fun e he =>
    D.E1_subset (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  have hFkept : ∀ e ∈ F, S.kept ω e := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hKEle : KE.card ≤ F.card + CP.card := by
    have hsub : KE ⊆ F ∪ CP.image Prod.fst := by
      intro e he
      rw [Finset.mem_union]
      by_cases h : ∀ e' ∈ KE, ¬ D.closeRel e e'
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, h⟩)
      · push Not at h
        obtain ⟨e', he', hcl⟩ := h
        right
        refine Finset.mem_image.mpr ⟨(e, e'), ?_, rfl⟩
        have he1 := Finset.mem_filter.mp he
        have he1' := Finset.mem_filter.mp he'
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1.1, he1'.1⟩, hcl, he1.2, he1'.2⟩
    calc KE.card ≤ (F ∪ CP.image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ F.card + (CP.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ F.card + CP.card := by have := Finset.card_image_le (s := CP) (f := Prod.fst); omega
  -- 图
  set Egr := F.image fun e => (D.rl e, D.cl e) with hEgr
  have hEgrcard : Egr.card = F.card := by
    apply Finset.card_image_of_injOn
    intro e he e' he' h
    simp only [Prod.mk.injEq] at h
    have he0 := hFsub (Finset.mem_coe.mp he)
    have he0' := hFsub (Finset.mem_coe.mp he')
    refine Prod.ext ?_ ?_
    · rw [← D.hrl e he0, ← D.hrl e' he0', h.1]
    · rw [← D.hcl e he0, ← D.hcl e' he0', h.2]
  set VA := S.Vr.filter (S.rS ω) with hVA
  set VB := S.Vc.filter (S.cS ω) with hVB
  have hEin : ∀ x ∈ Egr, x.1 ∈ VA ∧ x.2 ∈ VB := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have he0 := hFsub he
    have he1 : e ∈ D.E1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hk := hFkept e he
    constructor
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [D.hrl e he0]; exact Finset.mem_image_of_mem _ he1
      · show ω.1 (D.grpR (D.rowOf (D.rl e)), D.ro (D.rowOf (D.rl e))) =
          Fin.castLE hle (D.ri (D.rowOf (D.rl e)))
        rw [D.hrl e he0]; exact hk.1
    · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [D.hcl e he0]; exact Finset.mem_image_of_mem _ he1
      · show ω.2 (D.grpC (D.colOf (D.cl e)), D.co (D.colOf (D.cl e))) = D.ci (D.colOf (D.cl e))
        rw [D.hcl e he0]; exact hk.2
  have hR1 : ∀ e ∈ F, ∀ e' ∈ F, D.grpR e.1 = D.grpR e'.1 → D.ro e.1 = D.ro e'.1 →
      D.ri e.1 = D.ri e'.1 := by
    intro e he e' he' hg hr
    have h1 : ω.1 (D.grpR e.1, D.ro e.1) = Fin.castLE hle (D.ri e.1) := (hFkept e he).1
    have h2 : ω.1 (D.grpR e'.1, D.ro e'.1) = Fin.castLE hle (D.ri e'.1) := (hFkept e' he').1
    rw [hg, hr] at h1
    exact hcastinj (h1.symm.trans h2)
  have hC1 : ∀ e ∈ F, ∀ e' ∈ F, D.grpC e.2 = D.grpC e'.2 → D.co e.2 = D.co e'.2 →
      D.ci e.2 = D.ci e'.2 := by
    intro e he e' he' hg hc
    have h1 : ω.2 (D.grpC e.2, D.co e.2) = D.ci e.2 := (hFkept e he).2
    have h2 : ω.2 (D.grpC e'.2, D.co e'.2) = D.ci e'.2 := (hFkept e' he').2
    rw [hg, hc] at h1
    exact h1.symm.trans h2
  have hNC : ∀ e ∈ F, ∀ e' ∈ F, ¬ D.closeRel e e' := by
    intro e he e' he'
    exact (Finset.mem_filter.mp he).2 e' (Finset.mem_filter.mp he').1
  have h4 := D.noC4 F hFsub hR1 hC1
  have h6 := D.noC6 F hFsub hC1 hNC
  have hmoore := moore_bound Egr h4 h6 VA VB
  rw [eCnt_eq_card Egr VA VB hEin, hEgrcard] at hmoore
  -- 数值矛盾
  have hVf : ((VA.card + VB.card : ℕ) : ℝ) ≤ T ^ 203000 := by
    push_cast; exact hV
  have hFbig : T ^ 285000 < F.card := by
    have h1 : S.Kf ω - S.Cf D.closeRel ω ≤ F.card := by
      have : (KE.card : ℝ) ≤ F.card + CP.card := by exact_mod_cast hKEle
      show (KE.card : ℝ) - CP.card ≤ F.card
      linarith
    have h2 := hK
    rw [hNRr, hq2] at h2
    have : ((6 * D.q ^ 2 : ℕ) : ℝ) = 6 * T ^ 200000 := by push_cast; rw [← hq2]; push_cast; ring
    rw [this] at h2
    have h3 : D.E1.card / (Ncl * T ^ 200000 * T ^ 200000) * (1 / 2 : ℝ) ≤
        (S.Ed.card : ℝ) / (Ncl * T ^ 200000 * T ^ 200000) *
          (1 - ((S.Vr.card / (Ncl * T ^ 200000) + S.Vc.card / T ^ 200000 + 2 * T ^ 2000) /
            T ^ 203000 + 6 * T ^ 200000 / (Ncl * T ^ 200000))) := by
      apply mul_le_mul_of_nonneg_left hnum1 (by positivity)
    linarith
  have hF0 : (0 : ℝ) ≤ T ^ 285000 := by positivity
  have hcube : (T ^ 285000) ^ 3 < (F.card : ℝ) ^ 3 := pow_lt_pow_left₀ hFbig hF0 (by norm_num)
  have hV4 : ((VA.card + VB.card : ℕ) : ℝ) ^ 4 ≤ (T ^ 203000) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hVf 4
  have h8 : (8 : ℝ) * T ^ 812000 < T ^ 855000 := by
    have : (8 : ℝ) < T ^ 43000 := by
      calc (8 : ℝ) < 24 := by norm_num
        _ ≤ 2 ^ 1000 := hZ24
        _ ≤ T := hTZ
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 43000 := pow_le_pow_right₀ hT1 (by norm_num)
    calc (8 : ℝ) * T ^ 812000 < T ^ 43000 * T ^ 812000 :=
          mul_lt_mul_of_pos_right this (by positivity)
      _ = T ^ 855000 := by ring
  have e1 : (T ^ 285000) ^ 3 = T ^ 855000 := by ring
  have e2 : (T ^ 203000) ^ 4 = T ^ 812000 := by ring
  rw [e1] at hcube
  rw [e2] at hV4
  linarith

end Sec12Data

end Scholz.S9_12
