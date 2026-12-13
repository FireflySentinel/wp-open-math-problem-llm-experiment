module

public import Mathlib
public import Scholz.S9_12.Residue
public import Scholz.S9_12.Sec12

@[expose] public section

/-!
# 第 11 节：选段、余数类与每对的一步

输入 `Sec11Data` 是第 11 节开头两次删除之后（去掉 `d'_i > λ/1000` 的列，去掉 `a` 可能与本列
非中央段端点同在一个空档的对）的数据，连同 11.1 节的标签与 (35)：

* 对集合 `P`（`|P| ≥ q^7/2`），各行、各列的组与字母（第 9 节）；
* 每列各段（`j < d'_i`）结束时的截断及其流 (26)（第 7 节的 `FlowData`），
  每对在其首次出现的段 `fo e` 活跃；
* 每列每段的项所带的标签（行标签决定行、列标签决定列），及 (35)：
  同一对标签的对应项在要比较的坐标上的最小值、最大值可分别写成行标签部分加列标签部分，
  且最大值减最小值不超过 `k_s - 1`。

本文件按正文 11 节：每列保留所余对最多的一段（得 (34)），用 11.2 节的余数选取取一条供需路径，
对每对取一个该行的步，得到第 12 节的输入 `Sec12Data`，从而导出矛盾。
-/

open Finset

namespace Scholz.S9_12

open Scholz.S58

/-- 一列一段截断下，带指定标签的对应项。 -/
def labTerms {d : ℕ} {ι RL CL : Type*} [DecidableEq ι] [DecidableEq RL] [DecidableEq CL]
    (Fd : FlowData d ι) (P : Finset (Fin d × ℕ)) (fo : Fin d × ℕ → ℕ) (rl : ι → RL) (cl : ι → CL)
    (i j : ℕ) (a : RL) (γ : CL) : Finset ι :=
  Fd.T.filter fun π => (Fd.p π, i) ∈ P ∧ fo (Fd.p π, i) = j ∧ rl π = a ∧ cl π = γ

/-- 第 11 节的输入。 -/
structure Sec11Data (RO CO G RL CL ι : Type*) [Fintype RL] [Fintype CL] [DecidableEq ι]
    [DecidableEq RL] [DecidableEq CL] where
  q : ℕ
  h30 : H30 q
  I : RO → CO → Prop
  geom : ∀ c₁ c₂ : CO, c₁ ≠ c₂ → ∀ r₁ r₂ : RO,
    I r₁ c₁ → I r₁ c₂ → I r₂ c₁ → I r₂ c₂ → r₁ = r₂
  d : ℕ
  grpR : Fin d → G
  grpC : ℕ → G
  ro : Fin d → RO
  ri : Fin d → Fin (q ^ 2)
  co : ℕ → CO
  ci : ℕ → Fin (q ^ 2)
  P : Finset (Fin d × ℕ)
  hP : (q : ℝ) ^ 7 / 2 ≤ P.card
  hgrp : ∀ e ∈ P, grpR e.1 = grpC e.2
  hinc : ∀ e ∈ P, I (ro e.1) (co e.2)
  hrowLetter : ∀ e ∈ P, ∀ e' ∈ P, grpR e.1 = grpR e'.1 → ro e.1 = ro e'.1 →
    ri e.1 = ri e'.1 → e.1 = e'.1
  hcolLetter : ∀ e ∈ P, ∀ e' ∈ P, grpC e.2 = grpC e'.2 → co e.2 = co e'.2 →
    ci e.2 = ci e'.2 → e.2 = e'.2
  degR : ∀ p, (P.filter fun e => e.1 = p).card ≤ 2 * q ^ 3
  degC : ∀ i, (P.filter fun e => e.2 = i).card ≤ 2 * q ^ 3
  k : Fin d → ℕ
  nseg : ℕ → ℕ
  hnseg : ∀ e ∈ P, (nseg e.2 : ℝ) ≤ lam q / 1000
  fo : Fin d × ℕ → ℕ
  hfo : ∀ e ∈ P, fo e < nseg e.2
  F : ℕ → ℕ → FlowData d ι
  hFk : ∀ i j, (F i j).k = k
  hFpos : ∀ i j, (F i j).Pos
  hFbal : ∀ i j, (F i j).Balanced
  hfoAct : ∀ e ∈ P, 0 < (F e.2 (fo e)).h e.1
  hactInc : ∀ e ∈ P, ∀ e' ∈ P, ∀ j, 0 < (F e'.2 j).h e.1 → grpR e.1 = grpC e'.2 →
    I (ro e.1) (co e'.2)
  rlab : ℕ → ℕ → ι → RL
  clab : ℕ → ℕ → ι → CL
  rowOf : RL → Fin d
  colOf : CL → ℕ
  hrlab : ∀ i j, ∀ π ∈ (F i j).T, ((F i j).p π, i) ∈ P → fo ((F i j).p π, i) = j →
    rowOf (rlab i j π) = (F i j).p π
  hclab : ∀ i j, ∀ π ∈ (F i j).T, ((F i j).p π, i) ∈ P → fo ((F i j).p π, i) = j →
    colOf (clab i j π) = i
  hRL : (Fintype.card RL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  hCL : (Fintype.card CL : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ ((400100 : ℝ) / 100000)
  Am : RL → Fin d → ℝ
  Ap : RL → Fin d → ℝ
  Dm : ℕ → ℕ → CL → Fin d → ℝ
  Dp : ℕ → ℕ → CL → Fin d → ℝ
  h35 : ∀ i j a γ, (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ).Nonempty → ∀ s,
    ((∃ e ∈ P, e.2 = i ∧ fo e = j ∧ e.1 = s) ∨ (F i j).h s = 0) →
    lmin (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s = Am a s + Dm i j γ s ∧
    lmax (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s = Ap a s + Dp i j γ s ∧
    lmax (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s ≤
      lmin (F i j) (labTerms (F i j) P fo (rlab i j) (clab i j) i j a γ) s + ((k s : ℝ) - 1)

namespace Sec11Data

variable {RO CO G RL CL ι : Type*} [Fintype RL] [DecidableEq RL] [Fintype CL] [DecidableEq CL]
  [DecidableEq ι]
variable (D : Sec11Data RO CO G RL CL ι)

/-- 一列一段中的对数。 -/
def cnt (i j : ℕ) : ℕ := (D.P.filter fun e => e.2 = i ∧ D.fo e = j).card

lemma exists_jsel (i : ℕ) : ∃ j, ∀ j' < D.nseg i, D.cnt i j' ≤ D.cnt i j := by
  rcases Nat.eq_zero_or_pos (D.nseg i) with h | h
  · exact ⟨0, fun j' hj' => absurd hj' (by omega)⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image (range (D.nseg i)) (D.cnt i)
      ⟨0, Finset.mem_range.mpr h⟩
    exact ⟨j, fun j' hj' => hj j' (Finset.mem_range.mpr hj')⟩

/-- 每列保留的段：所余对最多的一段。 -/
noncomputable def jsel (i : ℕ) : ℕ := Classical.choose (D.exists_jsel i)

lemma jsel_spec (i : ℕ) : ∀ j' < D.nseg i, D.cnt i j' ≤ D.cnt i (D.jsel i) :=
  Classical.choose_spec (D.exists_jsel i)

/-- 保留下来的对 `E_0`。 -/
noncomputable def E0 : Finset (Fin D.d × ℕ) := D.P.filter fun e => D.fo e = D.jsel e.2

lemma E0_subset : D.E0 ⊆ D.P := Finset.filter_subset _ _

/-- (34)：`|E_0| ≥ q^7/(2λ)`。 -/
lemma card_E0 : (D.q : ℝ) ^ 7 / (2 * lam D.q) ≤ D.E0.card := by
  classical
  have hL1 : 1 ≤ lam D.q := one_le_lam D.h30
  set cols := D.P.image Prod.snd with hcols
  -- 每列：|P_i| ≤ nseg i * cnt i (jsel i)
  have hcol : ∀ i ∈ cols, ((D.P.filter fun e => e.2 = i).card : ℝ) ≤
      lam D.q / 1000 * (D.E0.filter fun e => e.2 = i).card := by
    intro i hi
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hi
    have hsub : (D.P.filter fun e => e.2 = e0.2) ⊆
        (range (D.nseg e0.2)).biUnion fun j => D.P.filter fun e => e.2 = e0.2 ∧ D.fo e = j := by
      intro e he
      have he' := Finset.mem_filter.mp he
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      have := D.hfo e he'.1
      rw [he'.2] at this
      exact ⟨D.fo e, this, he'.1, he'.2, rfl⟩
    have h1 : (D.P.filter fun e => e.2 = e0.2).card ≤ D.nseg e0.2 * D.cnt e0.2 (D.jsel e0.2) := by
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ j ∈ range (D.nseg e0.2), D.cnt e0.2 j := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ range (D.nseg e0.2), D.cnt e0.2 (D.jsel e0.2) :=
            Finset.sum_le_sum (fun j hj => D.jsel_spec e0.2 j (Finset.mem_range.mp hj))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h2 : D.cnt e0.2 (D.jsel e0.2) = (D.E0.filter fun e => e.2 = e0.2).card := by
      unfold cnt E0; congr 1; ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by rw [h2]; exact h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, by rw [← h2]; exact h3⟩
    have h3 : (D.nseg e0.2 : ℝ) ≤ lam D.q / 1000 := D.hnseg e0 he0
    have h1' : ((D.P.filter fun e => e.2 = e0.2).card : ℝ) ≤
        D.nseg e0.2 * D.cnt e0.2 (D.jsel e0.2) := by exact_mod_cast h1
    rw [h2] at h1'
    calc _ ≤ _ := h1'
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hP : (D.P.card : ℝ) = ∑ i ∈ cols, ((D.P.filter fun e => e.2 = i).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := cols)
      (fun e he => Finset.mem_image_of_mem _ he)]
    push_cast; rfl
  have hE0 : (D.E0.card : ℝ) = ∑ i ∈ cols, ((D.E0.filter fun e => e.2 = i).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := cols)
      (fun e he => Finset.mem_image_of_mem _ (D.E0_subset he))]
    push_cast; rfl
  have hsum : (D.P.card : ℝ) ≤ lam D.q / 1000 * D.E0.card := by
    rw [hP, hE0, Finset.mul_sum]
    exact Finset.sum_le_sum hcol
  have hq := D.hP
  have hLpos : 0 < lam D.q := by linarith
  rw [div_le_iff₀ (by positivity)]
  have : (D.q : ℝ) ^ 7 ≤ 2 * (lam D.q / 1000 * D.E0.card) := by linarith
  have h0 : (0 : ℝ) ≤ D.E0.card := by positivity
  nlinarith

/-- 第 `i` 列所选截断。 -/
noncomputable abbrev Fs (i : ℕ) : FlowData D.d ι := D.F i (D.jsel i)

/-- 第 `i` 列所选截断下带标签 `x` 的对应项。 -/
noncomputable def Qi (i : ℕ) (x : RL × CL) : Finset ι :=
  labTerms (D.Fs i) D.P D.fo (D.rlab i (D.jsel i)) (D.clab i (D.jsel i)) i (D.jsel i) x.1 x.2

lemma Qi_sub (i : ℕ) (x : RL × CL) : D.Qi i x ⊆ (D.Fs i).T := Finset.filter_subset _ _

lemma mem_Qi {i : ℕ} {x : RL × CL} {π : ι} (h : π ∈ D.Qi i x) :
    π ∈ (D.Fs i).T ∧ ((D.Fs i).p π, i) ∈ D.P ∧ D.fo ((D.Fs i).p π, i) = D.jsel i ∧
      D.rlab i (D.jsel i) π = x.1 ∧ D.clab i (D.jsel i) π = x.2 := by
  unfold Qi labTerms at h
  exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩

lemma Qi_p (i : ℕ) (x : RL × CL) : ∀ π ∈ D.Qi i x, (D.Fs i).p π = D.rowOf x.1 := by
  intro π hπ
  obtain ⟨hT, hP, hfo, hr, -⟩ := D.mem_Qi hπ
  rw [← hr, D.hrlab i (D.jsel i) π hT hP hfo]

/-- 每列：一个好的余数类及其中从供给点到需求点的路径。 -/
lemma colWalk (i : ℕ) : ∃ (ρ : Fin D.d → Fin 2) (l : List (ι × (Fin D.d → ℕ)))
    (b g : Fin D.d → ℕ), (D.Fs i).h = ncast g ∧ b ∈ box (D.Fs i).k ∧
    Walk (D.Fs i).edges (D.Fs i).tail (D.Fs i).head (ncast (rres (D.Fs i) ρ)) (ncast (b + g)) l ∧
    (∀ x : RL × CL, Usable (D.Fs i) (D.Qi i x) ρ →
      ((Viol (D.Fs i) (D.Qi i x) (D.rowOf x.1)).card : ℝ) < 100 * lam D.q) ∧
    (∀ s, 0 < g s → rres (D.Fs i) ρ s = 0) := by
  have hP := D.hFpos i (D.jsel i)
  have hB := D.hFbal i (D.jsel i)
  have hθ : ∀ n : ℕ, 100 * lam D.q ≤ n → (Fintype.card (RL × CL) : ℝ) < 2 ^ n := by
    intro n hn
    rw [Fintype.card_prod]; push_cast
    exact card_lt_two_pow D.h30 _ _ (by positivity) (by positivity) D.hRL D.hCL n hn
  obtain ⟨ρ, hρ⟩ := exists_good_residue hP hB (D.Qi i) (D.Qi_sub i) (fun x => D.rowOf x.1)
    (D.Qi_p i) (100 * lam D.q) hθ
  obtain ⟨g, hg⟩ := FlowData.h_nat hP hB
  obtain ⟨b, hb, -, l, hw⟩ := FlowData.walk_in_class hP hB hg (rres_mem_box (D.Fs i) hP ρ)
  refine ⟨ρ, l, b, g, hg, hb, hw, hρ, ?_⟩
  intro s hs
  unfold rres
  rw [if_neg]
  rintro ⟨h0, -⟩
  have := congrFun hg s
  rw [h0] at this
  simp only [ncast] at this
  have : (g s : ℝ) = 0 := this.symm
  have : g s = 0 := by exact_mod_cast this
  omega

lemma h_nonneg (i : ℕ) (s : Fin D.d) : 0 ≤ (D.Fs i).h s := by
  obtain ⟨g, hg⟩ := FlowData.h_nat (D.hFpos i (D.jsel i)) (D.hFbal i (D.jsel i))
  rw [hg]; simp [ncast]

include D in
set_option maxHeartbeats 4000000 in
/-- 正文第 11 节：从第 11 节的输入得到第 12 节的输入，于是导出矛盾。 -/
theorem false_of_sec11 [Fintype RO] [DecidableEq RO] [Fintype CO] [DecidableEq CO]
    [Fintype G] [DecidableEq G] : False := by
  classical
  choose ρ l b g hg hb hw hgood hr0 using D.colWalk
  -- E_0 非空
  have hE0card := D.card_E0
  have hL1 : 1 ≤ lam D.q := one_le_lam D.h30
  have hq2 := two_le_q D.h30
  have hE0ne : D.E0.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (D.q : ℝ) ^ 7 / (2 * lam D.q) := by
      have : (0 : ℝ) < D.q := by exact_mod_cast (by omega : 0 < D.q)
      positivity
    exact_mod_cast lt_of_lt_of_le this hE0card
  -- 每对取一个该行的步
  have hstep0 : ∀ e ∈ D.E0, ∃ x ∈ l e.2, (D.Fs e.2).p x.1 = e.1 := by
    intro e he
    have heP := D.E0_subset he
    have hfo : D.fo e = D.jsel e.2 := (Finset.mem_filter.mp he).2
    have hact : 0 < (D.Fs e.2).h e.1 := by
      have := D.hfoAct e heP; rw [hfo] at this; exact this
    have hgpos : 0 < g e.2 e.1 := by
      have := congrFun (hg e.2) e.1
      rw [this] at hact; simp only [ncast] at hact; exact_mod_cast hact
    exact FlowData.walk_uses_active_rows (D.hFpos _ _) (D.hFbal _ _) (hg e.2)
      (rres_mem_box _ (D.hFpos _ _) (ρ e.2)) (hr0 e.2) (hb e.2) (hw e.2) e.1 hgpos
  obtain ⟨e0, he0⟩ := hE0ne
  obtain ⟨x0, -, -⟩ := hstep0 e0 he0
  haveI : Nonempty (ι × (Fin D.d → ℕ)) := ⟨x0⟩
  have hstep1 : ∀ e : Fin D.d × ℕ, ∃ x : ι × (Fin D.d → ℕ),
      e ∈ D.E0 → x ∈ l e.2 ∧ (D.Fs e.2).p x.1 = e.1 := by
    intro e
    by_cases he : e ∈ D.E0
    · obtain ⟨x, hx, hp⟩ := hstep0 e he
      exact ⟨x, fun _ => ⟨hx, hp⟩⟩
    · exact ⟨x0, fun h => absurd h he⟩
  choose xe hxe using hstep1
  have hidx : ∀ e : Fin D.d × ℕ, ∃ n : ℕ, e ∈ D.E0 → ∃ h : n < (l e.2).length, (l e.2)[n] = xe e := by
    intro e
    by_cases he : e ∈ D.E0
    · obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.mp (hxe e he).1
      exact ⟨n, fun _ => ⟨hn, heq⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose nidx hnidx using hidx
  -- 记号
  set rl : Fin D.d × ℕ → RL := fun e => D.rlab e.2 (D.jsel e.2) (xe e).1 with hrldef
  set cl : Fin D.d × ℕ → CL := fun e => D.clab e.2 (D.jsel e.2) (xe e).1 with hcldef
  have hmem : ∀ e ∈ D.E0, xe e ∈ (D.Fs e.2).edges := fun e he => (hw e.2).mem _ (hxe e he).1
  have hT : ∀ e ∈ D.E0, (xe e).1 ∈ (D.Fs e.2).T := fun e he =>
    (Finset.mem_product.mp (Finset.mem_filter.mp (hmem e he)).1).1
  have hbA : ∀ e ∈ D.E0, (xe e).2 ∈ boxAbove (D.Fs e.2).k ((D.Fs e.2).p (xe e).1) := fun e he =>
    (Finset.mem_filter.mp (hmem e he)).2
  have hpe : ∀ e ∈ D.E0, (D.Fs e.2).p (xe e).1 = e.1 := fun e he => (hxe e he).2
  have hePfo : ∀ e ∈ D.E0, e ∈ D.P ∧ D.fo e = D.jsel e.2 := fun e he => Finset.mem_filter.mp he
  have hpP : ∀ e ∈ D.E0, ((D.Fs e.2).p (xe e).1, e.2) ∈ D.P ∧
      D.fo ((D.Fs e.2).p (xe e).1, e.2) = D.jsel e.2 := by
    intro e he
    rw [hpe e he]
    exact hePfo e he
  have hQ : ∀ e ∈ D.E0, (xe e).1 ∈ D.Qi e.2 (rl e, cl e) := by
    intro e he
    unfold Qi labTerms
    rw [Finset.mem_filter]
    exact ⟨hT e he, (hpP e he).1, (hpP e he).2, rfl, rfl⟩
  have hrl : ∀ e ∈ D.E0, D.rowOf (rl e) = e.1 := by
    intro e he
    rw [← hpe e he]
    exact D.hrlab e.2 (D.jsel e.2) (xe e).1 (hT e he) (hpP e he).1 (hpP e he).2
  have hcl : ∀ e ∈ D.E0, D.colOf (cl e) = e.2 := fun e he =>
    D.hclab e.2 (D.jsel e.2) (xe e).1 (hT e he) (hpP e he).1 (hpP e he).2
  have hk : ∀ s, 1 ≤ D.k s := by
    intro s; have := (D.hFpos 0 0).k_pos s; rwa [D.hFk] at this
  have hFsk : ∀ i, (D.Fs i).k = D.k := fun i => D.hFk i (D.jsel i)
  -- 起点各坐标
  have htail : ∀ e ∈ D.E0, ∀ s, (D.Fs e.2).tail (xe e) s =
      (D.Fs e.2).f (xe e).1 s + ((xe e).2 s : ℝ) := by
    intro e _ s; rfl
  have hb_low : ∀ e ∈ D.E0, ∀ s, s < e.1 → (xe e).2 s = 0 := by
    intro e he s hs
    have := (Fintype.mem_piFinset.mp (hbA e he)) s
    rw [hpe e he, if_neg (not_lt.mpr hs.le)] at this
    simpa using this
  have hb_high : ∀ e ∈ D.E0, ∀ s, e.1 < s → (xe e).2 s < D.k s := by
    intro e he s hs
    have := (Fintype.mem_piFinset.mp (hbA e he)) s
    rw [hpe e he, if_pos hs, hFsk] at this
    simpa using this
  have hidxv : ∀ e ∈ D.E0, ∃ h : nidx e < (l e.2).length, (l e.2)[nidx e] = xe e :=
    fun e he => hnidx e he
  -- 不活跃坐标在步的起点等于余数
  have hinact : ∀ e ∈ D.E0, ∀ s, (D.Fs e.2).h s = 0 →
      (D.Fs e.2).tail (xe e) s = (rres (D.Fs e.2) (ρ e.2) s : ℝ) := by
    intro e he s hs
    obtain ⟨hn, heq⟩ := hidxv e he
    have hwt := walk_take (hw e.2) (nidx e) hn
    rw [heq] at hwt
    have := FlowData.coord_const_of_inactive (D.hFpos _ _) (D.hFbal _ _) hs hwt
    rw [this]; rfl
  -- (36) 与可用
  have hAct : ∀ i s, s ∉ (univ.filter fun s => 0 < (D.Fs i).h s) ↔ (D.Fs i).h s = 0 := by
    intro i s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => le_antisymm h (D.h_nonneg i s), fun h => h.le⟩
  have h36 : ∀ e ∈ D.E0, (((univ : Finset (Fin D.d)).filter fun s =>
      s ∉ (univ.filter fun s => 0 < (D.Fs e.2).h s) ∧
      ¬ (lmin (D.Fs e.2) (D.Qi e.2 (rl e, cl e)) s = 0 ∧
        lmax (D.Fs e.2) (D.Qi e.2 (rl e, cl e)) s =
          if s < e.1 then (D.k s : ℝ) - 1 else 0)).card : ℝ) < 100 * lam D.q := by
    intro e he
    have hus : Usable (D.Fs e.2) (D.Qi e.2 (rl e, cl e)) (ρ e.2) := by
      refine ⟨(xe e).1, hQ e he, fun s hs0 hsp => ?_⟩
      have h1 := hinact e he s hs0
      rw [htail e he s, hb_low e he s (by rw [← hpe e he]; exact hsp)] at h1
      simpa using h1
    have := hgood e.2 (rl e, cl e) hus
    convert this using 3
    apply Finset.filter_congr
    intro s _
    rw [hAct, hrl e he, hFsk]
  -- 第 12 节的输入
  let D12 : Sec12Data (Fin D.d) RO CO G RL CL :=
    { q := D.q
      h30 := D.h30
      I := D.I
      geom := D.geom
      grpR := D.grpR
      grpC := D.grpC
      ro := D.ro
      ri := D.ri
      co := D.co
      ci := D.ci
      E0 := D.E0
      hE0 := D.card_E0
      hgrp := fun e he => D.hgrp e (D.E0_subset he)
      hinc := fun e he => D.hinc e (D.E0_subset he)
      hrowLetter := fun e he e' he' => D.hrowLetter e (D.E0_subset he) e' (D.E0_subset he')
      hcolLetter := fun e he e' he' => D.hcolLetter e (D.E0_subset he) e' (D.E0_subset he')
      degR := fun p => (Finset.card_le_card (Finset.filter_subset_filter _ D.E0_subset)).trans
        (D.degR p)
      degC := fun i => (Finset.card_le_card (Finset.filter_subset_filter _ D.E0_subset)).trans
        (D.degC i)
      rl := rl
      cl := cl
      rowOf := D.rowOf
      colOf := D.colOf
      hrl := hrl
      hcl := hcl
      hRL := D.hRL
      hCL := D.hCL
      k := D.k
      hk := hk
      Act := fun i => univ.filter fun s => 0 < (D.Fs i).h s
      hTabAct := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := D.hfoAct e (hePfo e he).1
        rw [(hePfo e he).2] at this
        exact this
      hactInc := by
        intro e he e' he' hact hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hact
        exact D.hactInc e (D.E0_subset he) e' (D.E0_subset he') (D.jsel e'.2) hact hg'
      mm := fun e s => lmin (D.Fs e.2) (D.Qi e.2 (rl e, cl e)) s
      MM := fun e s => lmax (D.Fs e.2) (D.Qi e.2 (rl e, cl e)) s
      Am := D.Am
      Ap := D.Ap
      Dm := fun γ s => D.Dm (D.colOf γ) (D.jsel (D.colOf γ)) γ s
      Dp := fun γ s => D.Dp (D.colOf γ) (D.jsel (D.colOf γ)) γ s
      h35 := by
        intro e he s hs
        have hne : (labTerms (D.F e.2 (D.jsel e.2)) D.P D.fo (D.rlab e.2 (D.jsel e.2))
            (D.clab e.2 (D.jsel e.2)) e.2 (D.jsel e.2) (rl e) (cl e)).Nonempty :=
          ⟨(xe e).1, hQ e he⟩
        show _ = _ + D.Dm (D.colOf (cl e)) (D.jsel (D.colOf (cl e))) (cl e) s ∧
          _ = _ + D.Dp (D.colOf (cl e)) (D.jsel (D.colOf (cl e))) (cl e) s ∧ _
        rw [hcl e he]
        apply D.h35 e.2 (D.jsel e.2) (rl e) (cl e) hne s
        rcases hs with ⟨x, hx, hx2, hx1⟩ | hs
        · exact Or.inl ⟨x, (hePfo x hx).1, hx2, by rw [(hePfo x hx).2, hx2], hx1⟩
        · exact Or.inr ((hAct e.2 s).mp hs)
      h36 := h36
      stepIdx := nidx
      hstepInj := by
        rintro ⟨p, i⟩ he ⟨p', i'⟩ he' h2 hidx
        simp only at h2
        subst h2
        obtain ⟨hn, heq⟩ := hidxv _ he
        obtain ⟨hn', heq'⟩ := hidxv _ he'
        simp only at hn hn' heq heq'
        have hx : xe (p, i) = xe (p', i) := by
          rw [← heq, ← heq']; simp only [hidx]
        have a := hpe _ he
        have b := hpe _ he'
        simp only at a b
        rw [← a, ← b, hx]
      z := fun e s => (D.Fs e.2).tail (xe e) s
      hstrict := by
        rintro ⟨p, i⟩ he ⟨p', i'⟩ he' ⟨s, i''⟩ hx h2 hx2 hle hlt
        simp only at h2 hx2
        subst h2
        subst hx2
        obtain ⟨hn, heq⟩ := hidxv _ he
        obtain ⟨hn', heq'⟩ := hidxv _ he'
        obtain ⟨hnx, heqx⟩ := hidxv _ hx
        simp only at hn hn' hnx heq heq' heqx
        have hs : (D.Fs i'').p ((l i'')[nidx (s, i'')]).1 = s := by
          rw [heqx]; exact hpe _ hx
        have key := tail_lt_of_step (D.Fs i'') (D.hFpos _ _) (hw i'') hle hlt hn' s hs
        rw [heq, heq'] at key
        have hk1 : (1 : ℝ) ≤ (D.Fs i'').k s := by rw [hFsk]; exact_mod_cast hk s
        show (D.Fs i'').tail (xe (p, i'')) s < (D.Fs i'').tail (xe (p', i'')) s
        linarith
      hres := by
        intro e he s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨hn, heq⟩ := hidxv e he
        have hu : (ncast (rres (D.Fs e.2) (ρ e.2))) s = 0 := by
          simp only [ncast, rres]
          rw [if_neg (fun h => by rw [h.1] at hs; exact lt_irrefl 0 hs)]
          simp
        obtain ⟨m, hm⟩ := tail_dvd (D.Fs e.2) (hw e.2) (nidx e) hn s hu
        rw [heq, hFsk] at hm
        exact ⟨m, hm⟩
      hzLow := by
        intro e he s hs
        show lmin _ _ s ≤ (D.Fs e.2).tail (xe e) s ∧ (D.Fs e.2).tail (xe e) s ≤ lmax _ _ s
        rw [htail e he s, hb_low e he s hs]
        simp only [Nat.cast_zero, add_zero]
        exact ⟨lmin_le _ (hQ e he) s, le_lmax _ (hQ e he) s⟩
      hzHigh := by
        intro e he s hs
        show lmin _ _ s ≤ (D.Fs e.2).tail (xe e) s ∧
          (D.Fs e.2).tail (xe e) s ≤ lmax _ _ s + ((D.k s : ℝ) - 1)
        rw [htail e he s]
        have h1 := lmin_le (D.Fs e.2) (hQ e he) s
        have h2 := le_lmax (D.Fs e.2) (hQ e he) s
        have h3 := hb_high e he s hs
        have h4 : ((xe e).2 s : ℝ) + 1 ≤ D.k s := by exact_mod_cast h3
        have h5 : (0 : ℝ) ≤ (xe e).2 s := by positivity
        constructor <;> linarith }
  exact D12.false_of_sec12

end Sec11Data

end Scholz.S9_12
