module

public import Mathlib
public import Scholz.S9_12.Glue1

@[expose] public section

/-!
# 第 9–12 节的衔接（二）：由 `Input912` 得到第 11 节的数据并推出矛盾

* 行、列的对象取 `Pt ⊕ Ln`，关联为点线关联（两个方向）；两个不同对象至多有一个公共关联对象。
* 字母 `(对象, 附标)` 拆成对象与附标。
* 组取第 9 节的大组（`Option` 只为给不在保留对中的行一个值）。
* 行 `s : Fin (i0-1)` 对应低端行 `s+1`；对集为第 11 节开头删除后剩下的对。
-/

open Finset

namespace Scholz.S9_12

open Scholz.S58

/-- 点线关联（两个方向）。 -/
def IncU : Pt ⊕ Ln → Pt ⊕ Ln → Prop
  | Sum.inl P, Sum.inr L => Inc P L
  | Sum.inr L, Sum.inl P => Inc P L
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- 两个不同对象至多有一个公共关联对象。 -/
lemma geomU (c₁ c₂ : Pt ⊕ Ln) (hc : c₁ ≠ c₂) (r₁ r₂ : Pt ⊕ Ln)
    (h11 : IncU r₁ c₁) (h12 : IncU r₁ c₂) (h21 : IncU r₂ c₁) (h22 : IncU r₂ c₂) : r₁ = r₂ := by
  rcases c₁ with P | L <;> rcases c₂ with P' | L' <;> rcases r₁ with Q | M <;>
    rcases r₂ with Q' | M' <;> simp only [IncU] at h11 h12 h21 h22
  · exact congrArg Sum.inr
      ((existsUnique_line (fun h => hc (congrArg Sum.inl h))).unique ⟨h11, h12⟩ ⟨h21, h22⟩)
  · exact congrArg Sum.inl
      ((existsUnique_point (fun h => hc (congrArg Sum.inr h))).unique ⟨h11, h12⟩ ⟨h21, h22⟩)

/-- 字母的对象。 -/
def lobj : PLab ⊕ LLab → Pt ⊕ Ln := Sum.map Prod.fst Prod.fst

/-- 字母的附标。 -/
def lidx : PLab ⊕ LLab → Fin (q ^ 2) := Sum.elim Prod.snd Prod.snd

lemma letter_ext {x y : PLab ⊕ LLab} (h1 : lobj x = lobj y) (h2 : lidx x = lidx y) : x = y := by
  rcases x with ⟨P, i⟩ | ⟨L, i⟩ <;> rcases y with ⟨P', i'⟩ | ⟨L', i'⟩ <;>
    simp_all [lobj, lidx]

lemma q3_bound : (q + 1) * q ^ 2 ≤ 2 * q ^ 3 := by
  have h1 : 1 ≤ q := q_prime.one_lt.le
  have h2 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
  have h3 : (q + 1) * q ^ 2 = q ^ 3 + q ^ 2 := by ring
  omega

namespace Input912

noncomputable section

open Classical

variable {κ Bnd ι Node Ω RL CL Slot Head : Type*} [DecidableEq κ] [Fintype Bnd] [DecidableEq ι]
  [Fintype RL] [Fintype CL] (I : Input912 κ Bnd ι Node Ω RL CL Slot Head)

/-- 第 11 节的对集（行从 0 起编号，对应低端行加一）。 -/
def P11 : Finset (Fin (I.D9.i0 - 1) × ℕ) :=
  (Finset.univ ×ˢ (I.Pr.image Prod.snd)).filter fun e => ((e.1 : ℕ) + 1, e.2) ∈ I.Pr

lemma mem_P11 {e : Fin (I.D9.i0 - 1) × ℕ} : e ∈ I.P11 ↔ ((e.1 : ℕ) + 1, e.2) ∈ I.Pr := by
  unfold P11
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro h; exact Finset.mem_image_of_mem Prod.snd h

lemma card_P11 : I.P11.card = I.Pr.card := by
  have hinj : Function.Injective (fun e : Fin (I.D9.i0 - 1) × ℕ => ((e.1 : ℕ) + 1, e.2)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩; exact I.mem_P11.mp he
  · intro hx
    have hg := I.pfin_good (I.Pr_sub hx)
    have h1 : x.1 ≠ 0 := hg.2.1
    have h2 : x.1 < I.D9.i0 := I.hrowLow x hg.1
    refine ⟨(⟨x.1 - 1, by omega⟩, x.2), I.mem_P11.mpr ?_, ?_⟩
    · have e1 : x.1 - 1 + 1 = x.1 := by omega
      show (x.1 - 1 + 1, x.2) ∈ I.Pr
      rw [e1]; exact hx
    · exact Prod.ext (show x.1 - 1 + 1 = x.1 by omega) rfl

/-- 组：第 9 节的大组。 -/
def gK (x : (κ → ℚ) × Bool) : Option {x // x ∈ I.D9.Big} :=
  if h : x ∈ I.D9.Big then some ⟨x, h⟩ else none

lemma gK_inj {x y : (κ → ℚ) × Bool} (hx : x ∈ I.D9.Big) (hy : y ∈ I.D9.Big)
    (h : I.gK x = I.gK y) : x = y := by
  unfold gK at h; rw [dif_pos hx, dif_pos hy] at h
  simpa using h

lemma rowE_mem {e : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) :
    I.D9.rowE ((e.1 : ℕ) + 1) ∈ I.D9.Pfin ∧ (I.D9.rowE ((e.1 : ℕ) + 1)).1 = (e.1 : ℕ) + 1 :=
  I.D9.rowE_spec (I.Pr_sub (I.mem_P11.mp he))

lemma colE_mem {e : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) :
    I.D9.colE e.2 ∈ I.D9.Pfin ∧ (I.D9.colE e.2).2 = e.2 :=
  I.D9.colE_spec (I.Pr_sub (I.mem_P11.mp he))

lemma grp11 {e : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) :
    I.gK (I.D9.key (I.D9.rowE ((e.1 : ℕ) + 1))) = I.gK (I.D9.key (I.D9.colE e.2)) := by
  have hx := I.Pr_sub (I.mem_P11.mp he)
  obtain ⟨hr, hr1⟩ := I.rowE_mem he
  obtain ⟨hc, hc1⟩ := I.colE_mem he
  have k1 : I.D9.key (I.D9.rowE ((e.1 : ℕ) + 1)) = I.D9.key ((e.1 : ℕ) + 1, e.2) :=
    I.D9.key_row hr hx hr1
  have k2 : I.D9.key (I.D9.colE e.2) = I.D9.key ((e.1 : ℕ) + 1, e.2) :=
    I.D9.key_col hc hx hc1
  rw [k1, k2]

lemma inc11 {e : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) :
    IncU (lobj (I.D9.rowL ((e.1 : ℕ) + 1))) (lobj (I.D9.colL e.2)) := by
  have hx := I.Pr_sub (I.mem_P11.mp he)
  have hI : Inc (I.D9.inc ((e.1 : ℕ) + 1, e.2)).1.1 (I.D9.inc ((e.1 : ℕ) + 1, e.2)).2.1 := by
    have := (I.D9.inc_spec (I.D9.Pfin_H hx)).1
    simp only [IncPairs, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  rcases I.D9.orient hx with ⟨r1, c1⟩ | ⟨r1, c1⟩
  · have r1' : I.D9.rowL ((e.1 : ℕ) + 1) = Sum.inl (I.D9.inc ((e.1 : ℕ) + 1, e.2)).1 := r1
    have c1' : I.D9.colL e.2 = Sum.inr (I.D9.inc ((e.1 : ℕ) + 1, e.2)).2 := c1
    rw [r1', c1']; exact hI
  · have r1' : I.D9.rowL ((e.1 : ℕ) + 1) = Sum.inr (I.D9.inc ((e.1 : ℕ) + 1, e.2)).2 := r1
    have c1' : I.D9.colL e.2 = Sum.inl (I.D9.inc ((e.1 : ℕ) + 1, e.2)).1 := c1
    rw [r1', c1']; exact hI

lemma rowLetter11 {e e' : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) (he' : e' ∈ I.P11)
    (hg : I.gK (I.D9.key (I.D9.rowE ((e.1 : ℕ) + 1))) =
      I.gK (I.D9.key (I.D9.rowE ((e'.1 : ℕ) + 1))))
    (ho : lobj (I.D9.rowL ((e.1 : ℕ) + 1)) = lobj (I.D9.rowL ((e'.1 : ℕ) + 1)))
    (hi : lidx (I.D9.rowL ((e.1 : ℕ) + 1)) = lidx (I.D9.rowL ((e'.1 : ℕ) + 1))) : e.1 = e'.1 := by
  obtain ⟨hr, hr1⟩ := I.rowE_mem he
  obtain ⟨hr', hr1'⟩ := I.rowE_mem he'
  have hk := I.gK_inj (I.D9.Pfin_mem hr).2.1 (I.D9.Pfin_mem hr').2.1 hg
  have hL := letter_ext ho hi
  have := I.D9.row_eq_of_rowL hr hr' hk (by rw [hr1, hr1']; exact hL)
  rw [hr1, hr1'] at this
  exact Fin.ext (by omega)

lemma colLetter11 {e e' : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) (he' : e' ∈ I.P11)
    (hg : I.gK (I.D9.key (I.D9.colE e.2)) = I.gK (I.D9.key (I.D9.colE e'.2)))
    (ho : lobj (I.D9.colL e.2) = lobj (I.D9.colL e'.2))
    (hi : lidx (I.D9.colL e.2) = lidx (I.D9.colL e'.2)) : e.2 = e'.2 := by
  obtain ⟨hc, hc1⟩ := I.colE_mem he
  obtain ⟨hc', hc1'⟩ := I.colE_mem he'
  have hk := I.gK_inj (I.D9.Pfin_mem hc).2.1 (I.D9.Pfin_mem hc').2.1 hg
  have hL := letter_ext ho hi
  have := I.D9.col_eq_of_colL hc hc' hk (by rw [hc1, hc1']; exact hL)
  rw [hc1, hc1'] at this
  exact this

lemma degR11 (s : Fin (I.D9.i0 - 1)) : (I.P11.filter fun e => e.1 = s).card ≤ 2 * q ^ 3 := by
  have h1 : (I.P11.filter fun e => e.1 = s).card ≤
      (I.D9.Pfin.filter fun e => e.1 = (s : ℕ) + 1).card := by
    apply Finset.card_le_card_of_injOn (fun e => ((e.1 : ℕ) + 1, e.2))
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨I.Pr_sub (I.mem_P11.mp he'.1), ?_⟩)
      show (e.1 : ℕ) + 1 = (s : ℕ) + 1
      rw [he'.2]
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) h.2
  have h2 := I.D9.rowDeg ((s : ℕ) + 1)
  have h3 := q3_bound
  omega

lemma degC11 (i : ℕ) : (I.P11.filter fun e => e.2 = i).card ≤ 2 * q ^ 3 := by
  have h1 : (I.P11.filter fun e => e.2 = i).card ≤ (I.D9.Pfin.filter fun e => e.2 = i).card := by
    apply Finset.card_le_card_of_injOn (fun e => ((e.1 : ℕ) + 1, e.2))
    · intro e he
      have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨I.Pr_sub (I.mem_P11.mp he'.1), he'.2⟩)
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) h.2
  have h2 := I.D9.colDeg i
  have h3 := q3_bound
  omega

lemma actInc11 {e e' : Fin (I.D9.i0 - 1) × ℕ} (he : e ∈ I.P11) (he' : e' ∈ I.P11) (j : ℕ)
    (hh : 0 < (I.F e'.2 j).h e.1)
    (hg : I.gK (I.D9.key (I.D9.rowE ((e.1 : ℕ) + 1))) = I.gK (I.D9.key (I.D9.colE e'.2))) :
    IncU (lobj (I.D9.rowL ((e.1 : ℕ) + 1))) (lobj (I.D9.colL e'.2)) := by
  obtain ⟨hr, hr1⟩ := I.rowE_mem he
  obtain ⟨hc, hc1⟩ := I.colE_mem he'
  have hk := I.gK_inj (I.D9.Pfin_mem hr).2.1 (I.D9.Pfin_mem hc).2.1 hg
  have hH : ((I.D9.rowE ((e.1 : ℕ) + 1)).1, (I.D9.colE e'.2).2) ∈ I.D9.H := by
    rw [hr1, hc1]; exact I.hHpos e'.2 j e.1 hh
  have hio := I.D9.inc_of_H (I.D9.Pfin_C hr) (I.D9.Pfin_C hc) hk hH
  have ho := I.D9.oo_of_key hk
  have hrl : I.D9.rowL ((e.1 : ℕ) + 1) = I.D9.rowLetter (I.D9.rowE ((e.1 : ℕ) + 1)) := by
    have := I.D9.rowL_eq hr; rw [hr1] at this; exact this
  have hcl : I.D9.colL e'.2 = I.D9.colLetter (I.D9.colE e'.2) := by
    have := I.D9.colL_eq hc; rw [hc1] at this; exact this
  rw [hrl, hcl]
  unfold Sec9Data.rowLetter Sec9Data.colLetter
  cases h1 : I.D9.oo (I.D9.rowE ((e.1 : ℕ) + 1))
  · have h2 : I.D9.oo (I.D9.colE e'.2) = false := by rw [← ho]; exact h1
    rw [h2]; simp only [Bool.false_eq_true, if_false]
    exact hio.2 h1
  · have h2 : I.D9.oo (I.D9.colE e'.2) = true := by rw [← ho]; exact h1
    rw [h2]; simp only [if_true]
    exact hio.1 h1

/-- 缩小到保留对后，对应项集合不变（行标签决定行）。 -/
lemma Q_eq (i j : ℕ) (a : RL) (γ : CL)
    (hne : (labTerms (I.F i j) I.P11 (fun e => I.fo ((e.1 : ℕ) + 1, e.2)) (I.rlab i j)
      (I.clab i j) i j a γ).Nonempty) :
    (I.CM i j).Q a γ = labTerms (I.F i j) I.P11 (fun e => I.fo ((e.1 : ℕ) + 1, e.2))
      (I.rlab i j) (I.clab i j) i j a γ := by
  obtain ⟨π0, hπ0⟩ := hne
  simp only [labTerms, Finset.mem_filter] at hπ0
  obtain ⟨hT0, hP0, hfo0, ha0, hc0⟩ := hπ0
  have hdom0 := I.Pr_dom (I.mem_P11.mp hP0)
  have hrow0 := I.hrlab i j π0 hT0 hdom0 hfo0
  rw [I.hCMQ]
  ext π
  simp only [labTerms, Finset.mem_filter]
  constructor
  · rintro ⟨hT, hdom, hfo, ha, hc⟩
    have hrow := I.hrlab i j π hT hdom hfo
    have hp : (I.F i j).p π = (I.F i j).p π0 := by rw [← hrow, ← hrow0, ha, ha0]
    refine ⟨hT, ?_, hfo, ha, hc⟩
    rw [hp]; exact hP0
  · rintro ⟨hT, hP, hfo, ha, hc⟩
    exact ⟨hT, I.Pr_dom (I.mem_P11.mp hP), hfo, ha, hc⟩

/-- 第 11 节的数据。 -/
def toSec11 : Sec11Data (Pt ⊕ Ln) (Pt ⊕ Ln) (Option {x // x ∈ I.D9.Big}) RL CL ι where
  q := q
  h30 := H30_q
  I := IncU
  geom := geomU
  d := I.D9.i0 - 1
  grpR s := I.gK (I.D9.key (I.D9.rowE ((s : ℕ) + 1)))
  grpC i := I.gK (I.D9.key (I.D9.colE i))
  ro s := lobj (I.D9.rowL ((s : ℕ) + 1))
  ri s := lidx (I.D9.rowL ((s : ℕ) + 1))
  co i := lobj (I.D9.colL i)
  ci i := lidx (I.D9.colL i)
  P := I.P11
  hP := by rw [I.card_P11]; exact I.card_Pr
  hgrp := fun e he => I.grp11 he
  hinc := fun e he => I.inc11 he
  hrowLetter := fun e he e' he' hg ho hi => I.rowLetter11 he he' hg ho hi
  hcolLetter := fun e he e' he' hg ho hi => I.colLetter11 he he' hg ho hi
  degR := I.degR11
  degC := I.degC11
  k := I.k
  nseg := I.dp
  hnseg := fun e he => (Finset.mem_filter.mp (I.mem_P11.mp he)).2.2.2.2
  fo e := I.fo ((e.1 : ℕ) + 1, e.2)
  hfo := fun e he => I.hfo _ (I.Pr_dom (I.mem_P11.mp he))
  F := I.F
  hFk := I.hFk
  hFpos := I.hFpos
  hFbal := I.hFbal
  hfoAct := fun e he => I.hfoAct e.1 e.2 (I.Pr_dom (I.mem_P11.mp he))
  hactInc := fun e he e' he' j hh hg => I.actInc11 he he' j hh hg
  rlab := I.rlab
  clab := I.clab
  rowOf := I.rowOf
  colOf := I.colOf
  hrlab := fun i j π hπ hP hfo => I.hrlab i j π hπ (I.Pr_dom (I.mem_P11.mp hP)) hfo
  hclab := fun i j π hπ hP hfo => I.hclab i j π hπ (I.Pr_dom (I.mem_P11.mp hP)) hfo
  hRL := I.hRL
  hCL := I.hCL
  Am := I.RM.Am
  Ap := I.RM.Ap
  Dm i j := (I.CM i j).Dm
  Dp i j := (I.CM i j).Dp
  h35 := by
    intro i j a γ hne s hs
    have hQ := I.Q_eq i j a γ hne
    have hne' : ((I.CM i j).Q a γ).Nonempty := by rw [hQ]; exact hne
    have hc : (I.CM i j).Cmp s := I.hCMCmp i j s (by
      rcases hs with ⟨e, he, h2, h3, h4⟩ | h
      · left; exact ⟨((e.1 : ℕ) + 1, e.2), I.Pr_dom (I.mem_P11.mp he), h2, h3, by rw [h4]⟩
      · right; exact h)
    have h := (I.CM i j).eq35 a γ hne' s hc
    rw [hQ, I.hCMf, I.hCMk] at h
    exact h

include I in
/-- 第 9–12 节：由第 5–8 节交来的数据推出矛盾。 -/
theorem false_of_input : False := Sec11Data.false_of_sec11 I.toSec11

end

end Input912

end Scholz.S9_12
