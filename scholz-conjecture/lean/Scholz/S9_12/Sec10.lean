module

public import Mathlib
public import Scholz.S1.Facts
public import Scholz.S9_12.GraphRank
public import Scholz.S9_12.RankCore
public import Scholz.S9_12.FarSel
public import Scholz.S9_12.Sec10Num
public import Scholz.S9_12.H30

@[expose] public section

/-!
# 第 10.1 节：中央段已经需要的维数

输入 `Sec10Data`：第 9 节保留的对 `P`（各代表不同的原始关联，行、列各有唯一字母），
第 8 节给出的每对中央段的远端 `fe e`（每个远端只属于一列），`Ψ` 的像 `Img`（维数至多
`|𝒟| ≤ 2m + 2^30 q^3`），中央段向量 `P_p + Q_b`，以及有非中央段向量 `N_i` 的坏列。

结论：坏列少于 `q^{3.91}` 个。
-/

open Finset

namespace Scholz.S9_12

/-- 第 10.1 节的输入。 -/
structure Sec10Data (Bnd : Type*) [Fintype Bnd] where
  P : Finset (ℕ × ℕ)
  incP : ℕ × ℕ → PLab × LLab
  hinc_mem : ∀ e ∈ P, incP e ∈ IncPairs
  hinc_inj : Set.InjOn incP P
  rowL : ℕ → PLab ⊕ LLab
  colL : ℕ → PLab ⊕ LLab
  horient : ∀ e ∈ P, (rowL e.1 = Sum.inl (incP e).1 ∧ colL e.2 = Sum.inr (incP e).2) ∨
    (rowL e.1 = Sum.inr (incP e).2 ∧ colL e.2 = Sum.inl (incP e).1)
  hP : (q : ℝ) ^ 7 - (Tq q) ^ 680000 ≤ P.card
  hcolDeg : ∀ i, (P.filter fun e => e.2 = i).card ≤ (q + 1) * q ^ 2
  fe : ℕ × ℕ → Bnd
  colOfB : Bnd → ℕ
  hfe : ∀ e ∈ P, colOfB (fe e) = e.2
  hBnd : (Fintype.card Bnd : ℝ) ≤ 2 ^ 1000 * (q : ℝ) ^ 4
  i0 : ℕ
  hrow : ∀ e ∈ P, e.1 + 1 < i0
  hcolHigh : ∀ e ∈ P, i0 ≤ e.2
  Img : Submodule ℚ ((ℕ → ℚ) × (ℕ → ℚ))
  hImgFin : FiniteDimensional ℚ Img
  hImg : Module.finrank ℚ Img ≤ 2 * m + 2 ^ 30 * q ^ 3
  Qv : Bnd → (ℕ → ℚ) × (ℕ → ℚ)
  hQ1 : ∀ b, (Qv b).1 (colOfB b) = 1
  hQz : ∀ b j, colOfB b < j → (Qv b).1 j = 0 ∧ (Qv b).2 j = 0
  hcentral : ∀ e ∈ P, Pvec i0 e.1 + Qv (fe e) ∈ Img
  Bad : Finset ℕ
  Nv : ℕ → (ℕ → ℚ) × (ℕ → ℚ)
  hBadHigh : ∀ i ∈ Bad, i0 ≤ i
  hN1 : ∀ i ∈ Bad, (Nv i).1 i = 0
  hN2 : ∀ i ∈ Bad, (Nv i).2 i ≠ 0
  hNz : ∀ i ∈ Bad, ∀ j, i < j → (Nv i).1 j = 0 ∧ (Nv i).2 j = 0
  hNimg : ∀ i ∈ Bad, Nv i ∈ Img

namespace Sec10Data

noncomputable section

open Classical

variable {Bnd : Type*} [Fintype Bnd] (D : Sec10Data Bnd)

/-- 常用远端的门槛 `q^{11/4}`。 -/
def Xu : ℝ := (Tq q) ^ 275000

/-- 被至少 `q^{11/4}` 对用作远端。 -/
def Used (b : Bnd) : Prop := Xu ≤ ((D.P.filter fun e => D.fe e = b).card : ℝ)

/-- 远端常用的对。 -/
def P' : Finset (ℕ × ℕ) := D.P.filter fun e => D.Used (D.fe e)

lemma P'_sub : D.P' ⊆ D.P := Finset.filter_subset _ _

/-- 远端不常用的对至多 `|Bnd| q^{11/4}` 个。 -/
lemma card_unused : ((D.P.filter fun e => ¬ D.Used (D.fe e)).card : ℝ) ≤
    Fintype.card Bnd * Xu := by
  have hsub : (D.P.filter fun e => ¬ D.Used (D.fe e)) ⊆
      (univ.filter fun b => ¬ D.Used b).biUnion fun b => D.P.filter fun e => D.fe e = b := by
    intro e he
    have he' := Finset.mem_filter.mp he
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨D.fe e, he'.2, he'.1, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ b ∈ univ.filter (fun b => ¬ D.Used b), ((D.P.filter fun e => D.fe e = b).card : ℝ) ≤ Xu := by
    intro b hb
    have := (Finset.mem_filter.mp hb).2
    unfold Used at this; push Not at this; exact this.le
  calc ((D.P.filter fun e => ¬ D.Used (D.fe e)).card : ℝ)
      ≤ ∑ b ∈ univ.filter (fun b => ¬ D.Used b), ((D.P.filter fun e => D.fe e = b).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ b ∈ univ.filter (fun b => ¬ D.Used b), Xu := Finset.sum_le_sum h2
    _ ≤ ∑ b : Bnd, Xu := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by unfold Xu; have := Tq_pos H30_q; positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- 选列：出现于 `P'` 的列。 -/
def Cs : Finset ℕ := D.P'.image Prod.snd

/-- 第 `i` 列的常用远端。 -/
def O (i : ℕ) : Finset Bnd := univ.filter fun b => D.colOfB b = i ∧ D.Used b

/-- 每列常用远端至多 `2q^{1/4}` 个。 -/
lemma card_O (i : ℕ) : ((D.O i).card : ℝ) ≤ 2 * (Tq q) ^ 25000 := by
  have hT := Tq_pos H30_q
  have hX : 0 < Xu := by unfold Xu; positivity
  -- 各远端的对互不相交，都在第 i 列
  have hsub : (D.O i).biUnion (fun b => D.P.filter fun e => D.fe e = b) ⊆
      D.P.filter fun e => e.2 = i := by
    intro e he
    simp only [Finset.mem_biUnion, Finset.mem_filter, O, Finset.mem_univ, true_and] at he
    obtain ⟨b, ⟨hb, _⟩, heP, rfl⟩ := he
    exact Finset.mem_filter.mpr ⟨heP, by rw [← D.hfe e heP, hb]⟩
  have hdisj : ∀ b ∈ D.O i, ∀ b' ∈ D.O i, b ≠ b' →
      Disjoint (D.P.filter fun e => D.fe e = b) (D.P.filter fun e => D.fe e = b') := by
    intro b _ b' _ hne
    rw [Finset.disjoint_filter]; intro e _ h1 h2; exact hne (h1.symm.trans h2)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at h1
  have h2 := D.hcolDeg i
  have h3 : ((D.O i).card : ℝ) * Xu ≤ 2 * (q : ℝ) ^ 3 := by
    calc ((D.O i).card : ℝ) * Xu = ∑ b ∈ D.O i, Xu := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ D.O i, ((D.P.filter fun e => D.fe e = b).card : ℝ) := by
          apply Finset.sum_le_sum; intro b hb
          exact (Finset.mem_filter.mp hb).2.2
      _ ≤ ((q + 1) * q ^ 2 : ℕ) := by exact_mod_cast h1.trans h2
      _ ≤ 2 * (q : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ q := by have := q_prime.one_lt; exact_mod_cast this.le
          push_cast; nlinarith
  have hq3 : (q : ℝ) ^ 3 = (Tq q) ^ 300000 := by rw [← Tq_pow H30_q, ← pow_mul]
  rw [hq3] at h3
  have : (2 : ℝ) * (Tq q) ^ 300000 = 2 * (Tq q) ^ 25000 * Xu := by unfold Xu; ring
  rw [this] at h3
  exact le_of_mul_le_mul_right h3 hX

/-- 同行字母、同列字母的两对相同（各对代表不同关联）。 -/
lemma eq_of_letters {e e' : ℕ × ℕ} (he : e ∈ D.P) (he' : e' ∈ D.P) (hr : D.rowL e.1 = D.rowL e'.1)
    (hc : D.colL e.2 = D.colL e'.2) : e = e' := by
  apply D.hinc_inj he he'
  rcases D.horient e he with ⟨r1, c1⟩ | ⟨r1, c1⟩ <;> rcases D.horient e' he' with ⟨r2, c2⟩ | ⟨r2, c2⟩
  · rw [r1, r2] at hr; rw [c1, c2] at hc
    exact Prod.ext (Sum.inl_injective hr) (Sum.inr_injective hc)
  · rw [r1, r2] at hr; exact absurd hr Sum.inl_ne_inr
  · rw [r1, r2] at hr; exact absurd hr Sum.inr_ne_inl
  · rw [r1, r2] at hr; rw [c1, c2] at hc
    exact Prod.ext (Sum.inl_injective hc) (Sum.inr_injective hr)

/-- 字母 `x` 在第 `i` 列作为行字母的那对的远端。 -/
def bx (x : PLab ⊕ LLab) (i : ℕ) : Option Bnd :=
  if h : ∃ e ∈ D.P', e.2 = i ∧ D.rowL e.1 = x then some (D.fe (Classical.choose h)) else none

lemma bx_some {x : PLab ⊕ LLab} {i : ℕ} {b : Bnd} (h : D.bx x i = some b) :
    ∃ e ∈ D.P', e.2 = i ∧ D.rowL e.1 = x ∧ D.fe e = b := by
  unfold bx at h
  split_ifs at h with hh
  · obtain ⟨he, h2, h3⟩ := Classical.choose_spec hh
    exact ⟨_, he, h2, h3, Option.some_injective _ h⟩

lemma bx_isSome {x : PLab ⊕ LLab} {i : ℕ} : (D.bx x i).isSome ↔ ∃ e ∈ D.P', e.2 = i ∧ D.rowL e.1 = x := by
  unfold bx
  split_ifs with hh
  · simp [hh]
  · simp [hh]

lemma bx_mem_O {x : PLab ⊕ LLab} {i : ℕ} {b : Bnd} (h : D.bx x i = some b) : b ∈ D.O i := by
  obtain ⟨e, he, h2, _, rfl⟩ := D.bx_some h
  have he' := Finset.mem_filter.mp he
  simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rw [D.hfe e he'.1, h2], he'.2⟩

lemma O_nonempty {i : ℕ} (hi : i ∈ D.Cs) : (D.O i).Nonempty := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
  have he' := Finset.mem_filter.mp he
  refine ⟨D.fe e, ?_⟩
  simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨D.hfe e he'.1, he'.2⟩

/-- 列字母。 -/
def ColL : Finset (PLab ⊕ LLab) := D.Cs.image D.colL

/-- `D_0 = q^3/2`，`D_1 = q^2`。 -/
def kD0 : ℕ := q ^ 3 / 2
def kD1 : ℕ := q ^ 2

/-- 行侧边数至少 `D_0` 而不作列字母的字母。 -/
def Bg : Finset (PLab ⊕ LLab) :=
  univ.filter fun x => x ∉ D.ColL ∧ kD0 ≤ (univ.filter fun i : {i // i ∈ D.Cs} => (D.bx x i.1).isSome).card

/-- 低度数字母。 -/
def Lw : Finset (PLab ⊕ LLab) :=
  univ.filter fun x => x ∉ D.ColL ∧ (univ.filter fun i : {i // i ∈ D.Cs} => (D.bx x i.1).isSome).card < kD0

lemma card_Lambda : (Fintype.card (PLab ⊕ LLab) : ℝ) ≤ 6 * (Tq q) ^ 400000 := by
  rw [Fintype.card_sum, card_PLab, card_LLab]
  have hm : m < 3 * q ^ 4 := by have := m_le_K; have := K_lt; omega
  have hm' : ((m + m : ℕ) : ℝ) ≤ 6 * (q : ℝ) ^ 4 := by
    have : m + m ≤ 6 * q ^ 4 := by omega
    exact_mod_cast this
  rw [← Tq_pow H30_q, ← pow_mul] at hm'
  exact hm'

/-- 第 10.1 节的选取：存在每列一个常用远端的选法，使所有 `Bg` 中的字母保留至少 `q²` 条边。 -/
lemma exists_sel : ∃ s : {i // i ∈ D.Cs} → Bnd, (∀ i, s i ∈ D.O i.1) ∧
    ∀ x ∈ D.Bg, kD1 ≤ (univ.filter fun i : {i // i ∈ D.Cs} => D.bx x i.1 = some (s i)).card := by
  have hT := Tq_big H30_q
  have hT7 : (10 : ℝ) ^ 7 ≤ Tq q :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ^ 7 ≤ 2 ^ 24) (two_pow_ge 24 (by norm_num))) hT
  apply exists_good_sel (fun i : {i // i ∈ D.Cs} => D.O i.1) (fun i => D.O_nonempty i.2)
    (2 * (Tq q) ^ 25000) (by have := one_le_pow₀ (n := 25000) (one_le_Tq H30_q); linarith)
    (fun i => D.card_O i.1) (fun x i => D.bx x i.1) (fun x i b h => D.bx_mem_O h) D.Bg kD0 kD1
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  apply sel_numeric (Tq q) _ _ kD0 kD1 hT7 (by positivity) card_Lambda
  · unfold kD1; push_cast; rw [← Tq_pow H30_q, ← pow_mul]
  · unfold kD0
    have h1 : ((q ^ 3 / 2 : ℕ) : ℝ) ≥ (q : ℝ) ^ 3 / 2 - 1 := by
      have := Nat.div_add_mod (q ^ 3) 2
      have h2 := Nat.mod_lt (q ^ 3) (by norm_num : 0 < 2)
      have : (q ^ 3 : ℕ) ≤ 2 * (q ^ 3 / 2) + 1 := by omega
      have : ((q ^ 3 : ℕ) : ℝ) ≤ 2 * ((q ^ 3 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      push_cast at this; linarith
    rw [← Tq_pow H30_q, ← pow_mul] at h1
    linarith
  · rfl

/-- 所选的远端。 -/
def sel (i : ℕ) : Bnd := if h : i ∈ D.Cs then Classical.choose D.exists_sel ⟨i, h⟩ else D.fe (0, 0)

lemma sel_mem {i : ℕ} (hi : i ∈ D.Cs) : D.sel i ∈ D.O i := by
  unfold sel; rw [dif_pos hi]; exact (Classical.choose_spec D.exists_sel).1 ⟨i, hi⟩

lemma sel_good : ∀ x ∈ D.Bg, kD1 ≤
    (univ.filter fun i : {i // i ∈ D.Cs} => D.bx x i.1 = some (D.sel i.1)).card := by
  intro x hx
  have := (Classical.choose_spec D.exists_sel).2 x hx
  convert this using 3 with i
  unfold sel; rw [dif_pos i.2]

/-- 保留的边：远端恰为本列所选的对。 -/
def Esel : Finset (ℕ × ℕ) := D.P'.filter fun e => D.fe e = D.sel e.2

/-- 保留的边所代表的关联。 -/
def Einc : Finset (PLab × LLab) := D.Esel.image D.incP

lemma Esel_sub : D.Esel ⊆ D.P := fun e he => D.P'_sub (Finset.mem_filter.mp he).1

lemma adj_of_Esel {e : ℕ × ℕ} (he : e ∈ D.Esel) :
    (bipGraph D.Einc).Adj (D.rowL e.1) (D.colL e.2) := by
  have heP := D.Esel_sub he
  have hinc : D.incP e ∈ D.Einc := Finset.mem_image_of_mem _ he
  unfold bipGraph
  rw [SimpleGraph.fromRel_adj]
  rcases D.horient e heP with ⟨r1, c1⟩ | ⟨r1, c1⟩
  · rw [r1, c1]
    exact ⟨Sum.inl_ne_inr, Or.inl ⟨_, _, rfl, rfl, hinc⟩⟩
  · rw [r1, c1]
    exact ⟨Sum.inr_ne_inl, Or.inr ⟨_, _, rfl, rfl, hinc⟩⟩

/-- 不在 `Lw` 中的字母在所选图中度数至少 `q²`。 -/
lemma degree_ge (x : PLab ⊕ LLab) (hx : x ∉ D.Lw) : kD1 ≤ (bipGraph D.Einc).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hc : x ∈ D.ColL
  · -- 列字母：所选远端的对都给出边
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    set A := D.P.filter fun e => D.fe e = D.sel i with hA
    have hselO := D.sel_mem hi
    have hused : D.Used (D.sel i) := (Finset.mem_filter.mp hselO).2.2
    have hcolsel : D.colOfB (D.sel i) = i := (Finset.mem_filter.mp hselO).2.1
    have hAmem : ∀ e ∈ A, e ∈ D.Esel ∧ e.2 = i := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have h2 : e.2 = i := by rw [← D.hfe e he'.1, he'.2, hcolsel]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he'.1, by rw [he'.2]; exact hused⟩, ?_⟩, h2⟩
      rw [he'.2, h2]
    have hAcard : kD1 ≤ A.card := by
      have h1 : Xu ≤ (A.card : ℝ) := hused
      have h2 : ((kD1 : ℕ) : ℝ) ≤ Xu := by
        unfold kD1 Xu; push_cast; rw [← Tq_pow H30_q, ← pow_mul]
        exact pow_le_pow_right₀ (one_le_Tq H30_q) (by norm_num)
      exact_mod_cast h2.trans h1
    refine hAcard.trans ?_
    apply Finset.card_le_card_of_injOn (fun e => D.rowL e.1)
    · intro e he
      obtain ⟨hE, h2⟩ := hAmem e (Finset.mem_coe.mp he)
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      have := D.adj_of_Esel hE
      rw [h2] at this
      exact this.symm
    · intro e he e' he' h
      obtain ⟨hE, h2⟩ := hAmem e (Finset.mem_coe.mp he)
      obtain ⟨hE', h2'⟩ := hAmem e' (Finset.mem_coe.mp he')
      exact D.eq_of_letters (D.Esel_sub hE) (D.Esel_sub hE') h (by rw [h2, h2'])
  · -- 行侧字母：选法保证
    have hBg : x ∈ D.Bg := by
      simp only [Lw, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hx hc⟩
    refine (D.sel_good x hBg).trans ?_
    apply Finset.card_le_card_of_injOn (fun i => D.colL i.1)
    · intro i hi
      have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      obtain ⟨e, he, h2, h3, h4⟩ := D.bx_some hi'
      have hE : e ∈ D.Esel := Finset.mem_filter.mpr ⟨he, by rw [h4, h2]⟩
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      have := D.adj_of_Esel hE
      rw [h3, h2] at this
      exact this
    · intro i hi i' hi' h
      have hi1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hi2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).2
      obtain ⟨e, he, h2, h3, -⟩ := D.bx_some hi1
      obtain ⟨e', he', h2', h3', -⟩ := D.bx_some hi2
      have := D.eq_of_letters (D.P'_sub he) (D.P'_sub he') (h3.trans h3'.symm)
        (by simp only at h; rw [h2, h2']; exact h)
      apply Subtype.ext
      rw [← h2, ← h2', this]

/-- 字母 `x` 是关联 `y` 的一个字母。 -/
def Lt (x : PLab ⊕ LLab) (y : PLab × LLab) : Prop := x = Sum.inl y.1 ∨ x = Sum.inr y.2

/-- 每个字母的原始度数至少 `(q+1)q²`。 -/
lemma deg_letter (x : PLab ⊕ LLab) : (q + 1) * q ^ 2 ≤ (IncPairs.filter fun y => Lt x y).card := by
  rcases x with a | b
  · rw [← deg_plab a]
    apply Finset.card_le_card_of_injOn (fun b => (a, b))
    · intro b hb
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨by simp [IncPairs, this], Or.inl rfl⟩
    · intro b _ b' _ h; exact (Prod.mk.inj h).2
  · rw [← deg_llab b]
    apply Finset.card_le_card_of_injOn (fun a => (a, b))
    · intro a ha
      have := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨by simp [IncPairs, this], Or.inr rfl⟩
    · intro a _ a' _ h; exact (Prod.mk.inj h).1

lemma card_sub (Pd : ℕ → Prop) [DecidablePred Pd] :
    (univ.filter fun i : {i // i ∈ D.Cs} => Pd i.1).card = (D.Cs.filter Pd).card := by
  apply Finset.card_bij (fun i _ => i.1)
  · intro i hi; exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
  · intro i _ i' _ h; exact Subtype.ext h
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact ⟨⟨j, hj'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.2⟩, rfl⟩

/-- 低度数字母不超过 `20 T^{380000}` 个。 -/
lemma card_Lw : (D.Lw.card : ℝ) ≤ 20 * (Tq q) ^ 380000 := by
  set S := IncPairs \ D.P'.image D.incP with hS
  -- 每个低度数字母缺至少 q³/2 个关联
  have hmiss : ∀ x ∈ D.Lw, (q : ℝ) ^ 3 / 2 ≤ ((S.filter fun y => Lt x y).card : ℝ) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hnc := hx'.2.1
    have hlt := hx'.2.2
    -- 已在 P' 中的关联至多是行侧边数
    have hin : ((D.P'.image D.incP).filter fun y => Lt x y).card ≤
        (univ.filter fun i : {i // i ∈ D.Cs} => (D.bx x i.1).isSome).card := by
      rw [D.card_sub (fun i => (D.bx x i).isSome)]
      have h1 : ((D.P'.image D.incP).filter fun y => Lt x y) ⊆
          (D.P'.filter fun e => Lt x (D.incP e)).image D.incP := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he, hy2⟩)
      refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
      apply Finset.card_le_card_of_injOn (fun e => e.2)
      · intro e he
        have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_image_of_mem _ he'.1, D.bx_isSome.mpr ⟨e, he'.1, rfl, ?_⟩⟩
        -- x 不是列字母，故为行字母
        have hcol : D.colL e.2 ∈ D.ColL := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ he'.1)
        rcases D.horient e (D.P'_sub he'.1) with ⟨r1, c1⟩ | ⟨r1, c1⟩ <;> rcases he'.2 with h | h
        · rw [r1, h]
        · exfalso; apply hnc; rw [h, ← c1]; exact hcol
        · exfalso; apply hnc; rw [h, ← c1]; exact hcol
        · rw [r1, h]
      · intro e he e' he' h
        have he1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have he1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
        simp only at h
        -- 两对的行字母都是 x
        have hr : ∀ f ∈ D.P', Lt x (D.incP f) → D.rowL f.1 = x := by
          intro f hf hL
          have hcol : D.colL f.2 ∈ D.ColL := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hf)
          rcases D.horient f (D.P'_sub hf) with ⟨r1, c1⟩ | ⟨r1, c1⟩ <;> rcases hL with hh | hh
          · rw [r1, hh]
          · exfalso; apply hnc; rw [hh, ← c1]; exact hcol
          · exfalso; apply hnc; rw [hh, ← c1]; exact hcol
          · rw [r1, hh]
        exact D.eq_of_letters (D.P'_sub he1.1) (D.P'_sub he1'.1)
          ((hr e he1.1 he1.2).trans (hr e' he1'.1 he1'.2).symm) (by rw [h])
    have hsplit : (IncPairs.filter fun y => Lt x y) ⊆
        (S.filter fun y => Lt x y) ∪ ((D.P'.image D.incP).filter fun y => Lt x y) := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      by_cases h : y ∈ D.P'.image D.incP
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hy2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy1, h⟩, hy2⟩)
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h2 := deg_letter x
    have h3 : kD0 ≤ q ^ 3 / 2 := le_refl _
    have h4 : (((q + 1) * q ^ 2 : ℕ) : ℝ) ≤ (S.filter fun y => Lt x y).card + kD0 := by
      have : (q + 1) * q ^ 2 ≤ (S.filter fun y => Lt x y).card + kD0 := by omega
      exact_mod_cast this
    have h5 : (kD0 : ℝ) ≤ (q : ℝ) ^ 3 / 2 := by
      unfold kD0
      have := Nat.div_mul_le_self (q ^ 3) 2
      have : ((q ^ 3 / 2 : ℕ) : ℝ) * 2 ≤ (q : ℝ) ^ 3 := by exact_mod_cast this
      linarith
    have h6 : (q : ℝ) ^ 3 ≤ (((q + 1) * q ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    linarith
  -- 双重计数
  have hdouble : ∑ x ∈ D.Lw, ((S.filter fun y => Lt x y).card : ℝ) ≤ 2 * S.card := by
    have h1 : ∑ x ∈ D.Lw, (S.filter fun y => Lt x y).card ≤
        ∑ x : PLab ⊕ LLab, (S.filter fun y => Lt x y).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have h2 : ∑ x : PLab ⊕ LLab, (S.filter fun y => Lt x y).card ≤ 2 * S.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ y ∈ S, ∑ x : PLab ⊕ LLab, (if Lt x y then 1 else 0)
          ≤ ∑ y ∈ S, 2 := by
            apply Finset.sum_le_sum; intro y _
            rw [← Finset.card_filter]
            calc _ ≤ ({Sum.inl y.1, Sum.inr y.2} : Finset (PLab ⊕ LLab)).card := by
                  apply Finset.card_le_card; intro x hx
                  rcases (Finset.mem_filter.mp hx).2 with h | h <;> simp [h]
              _ ≤ 2 := Finset.card_le_two
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have := h1.trans h2
    have : ((∑ x ∈ D.Lw, (S.filter fun y => Lt x y).card : ℕ) : ℝ) ≤ 2 * S.card := by
      exact_mod_cast this
    push_cast at this; exact this
  -- |S| 的上界
  have hS1 : (S.card : ℝ) ≤ 5 * (Tq q) ^ 680000 := by
    have hsub : D.P'.image D.incP ⊆ IncPairs := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact D.hinc_mem e (D.P'_sub he)
    have hcardS : S.card = IncPairs.card - (D.P'.image D.incP).card := Finset.card_sdiff_of_subset hsub
    have himg : (D.P'.image D.incP).card = D.P'.card :=
      Finset.card_image_of_injOn (fun e he e' he' h => D.hinc_inj (D.P'_sub he) (D.P'_sub he') h)
    have hP' : (D.P.card : ℝ) ≤ D.P'.card + Fintype.card Bnd * Xu := by
      have hsplit : D.P ⊆ D.P' ∪ D.P.filter (fun e => ¬ D.Used (D.fe e)) := by
        intro e he
        by_cases h : D.Used (D.fe e)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
      have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have h' : (D.P.card : ℝ) ≤ D.P'.card + (D.P.filter (fun e => ¬ D.Used (D.fe e))).card := by
        exact_mod_cast this
      linarith [D.card_unused]
    have hInc : (IncPairs.card : ℝ) ≤ (q : ℝ) ^ 7 + 3 * (q : ℝ) ^ 6 := by
      rw [card_IncPairs]; unfold m v; push_cast
      have h4 : (4 : ℝ) ≤ q := by exact_mod_cast four_le_q
      have hq0 : (0 : ℝ) ≤ q := by linarith
      have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 - 2 * q - 1 := by nlinarith
      have := mul_nonneg (pow_nonneg hq0 4) hq2
      nlinarith
    have hle : (D.P'.image D.incP).card ≤ IncPairs.card := Finset.card_le_card hsub
    have hS' : (S.card : ℝ) = IncPairs.card - D.P'.card := by
      rw [hcardS, Nat.cast_sub hle, himg]
    have hT1 := one_le_Tq H30_q
    have hq6 : (q : ℝ) ^ 6 = (Tq q) ^ 600000 := by rw [← Tq_pow H30_q, ← pow_mul]
    have hq7 : (q : ℝ) ^ 7 = (Tq q) ^ 700000 := by rw [← Tq_pow H30_q, ← pow_mul]
    have hBnd := D.hBnd
    have hq4 : (q : ℝ) ^ 4 = (Tq q) ^ 400000 := by rw [← Tq_pow H30_q, ← pow_mul]
    rw [hq4] at hBnd
    have hP := D.hP
    rw [hq7] at hP hInc
    rw [hq6] at hInc
    -- 2^1000 T^675000 ≤ T^676000
    have hZ : (2 : ℝ) ^ 1000 * (Tq q) ^ 400000 * (Tq q) ^ 275000 ≤ (Tq q) ^ 680000 := by
      have := Tq_big H30_q
      calc (2 : ℝ) ^ 1000 * (Tq q) ^ 400000 * (Tq q) ^ 275000
          ≤ Tq q * (Tq q) ^ 400000 * (Tq q) ^ 275000 := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity))
              (by positivity)
        _ = (Tq q) ^ 675001 := by ring
        _ ≤ (Tq q) ^ 680000 := pow_le_pow_right₀ hT1 (by norm_num)
    have hBX : (Fintype.card Bnd : ℝ) * Xu ≤ (Tq q) ^ 680000 := by
      unfold Xu
      calc (Fintype.card Bnd : ℝ) * (Tq q) ^ 275000 ≤ 2 ^ 1000 * (Tq q) ^ 400000 * (Tq q) ^ 275000 :=
            mul_le_mul_of_nonneg_right hBnd (by positivity)
        _ ≤ _ := hZ
    have h6 : (Tq q) ^ 600000 ≤ (Tq q) ^ 680000 := pow_le_pow_right₀ hT1 (by norm_num)
    rw [hS']
    linarith
  have hsum : (D.Lw.card : ℝ) * ((q : ℝ) ^ 3 / 2) ≤ 2 * S.card := by
    calc (D.Lw.card : ℝ) * ((q : ℝ) ^ 3 / 2) = ∑ x ∈ D.Lw, (q : ℝ) ^ 3 / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ D.Lw, ((S.filter fun y => Lt x y).card : ℝ) := Finset.sum_le_sum hmiss
      _ ≤ 2 * S.card := hdouble
  have hq3 : (q : ℝ) ^ 3 = (Tq q) ^ 300000 := by rw [← Tq_pow H30_q, ← pow_mul]
  rw [hq3] at hsum
  have hTp : (0 : ℝ) < (Tq q) ^ 300000 := by have := Tq_pos H30_q; positivity
  have : (D.Lw.card : ℝ) * (Tq q) ^ 300000 ≤ 20 * (Tq q) ^ 380000 * (Tq q) ^ 300000 := by
    have e : 20 * (Tq q) ^ 380000 * (Tq q) ^ 300000 = 20 * (Tq q) ^ 680000 := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right this hTp

set_option maxHeartbeats 4000000 in
/-- 第 10.1 节：坏列（有非中央段向量的列）少于 `q^{3.91}` 个。 -/
theorem card_bad : (D.Bad.card : ℝ) < (Tq q) ^ 391000 := by
  haveI := D.hImgFin
  set T := Tq q with hT
  have hT1 : 1 ≤ T := one_le_Tq H30_q
  have hT0 : 0 < T := by linarith
  -- 连通分支数
  have hcc := card_cc_le (bipGraph D.Einc) D.Lw kD1 (fun v hv => D.degree_ge v hv)
  have hLw := D.card_Lw
  have hΛ := card_Lambda
  have hk1 : ((kD1 : ℕ) : ℝ) = T ^ 200000 := by
    unfold kD1; push_cast; rw [← Tq_pow H30_q, ← pow_mul]
  rw [hk1] at hcc
  have hcc' : (Fintype.card (bipGraph D.Einc).ConnectedComponent : ℝ) ≤ 26 * T ^ 380000 := by
    have h1 : (Fintype.card (PLab ⊕ LLab) : ℝ) / (T ^ 200000 + 1) ≤ 6 * T ^ 200000 := by
      rw [div_le_iff₀ (by positivity)]
      calc (Fintype.card (PLab ⊕ LLab) : ℝ) ≤ 6 * T ^ 400000 := hΛ
        _ ≤ 6 * T ^ 200000 * (T ^ 200000 + 1) := by
            have : T ^ 400000 = T ^ 200000 * T ^ 200000 := by ring
            rw [this]; nlinarith [pow_nonneg hT0.le 200000]
    have h2 : (6 : ℝ) * T ^ 200000 ≤ 6 * T ^ 380000 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by norm_num)) (by norm_num)
    linarith
  -- 边向量张成空间的维数
  have hrank := finrank_edgeVec_ge D.Einc
  -- 维数比较
  have hcore := rank_core (D.Esel.image Prod.fst) (D.Esel.image Prod.snd) D.Bad D.i0
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      exact D.hrow e (D.Esel_sub he))
    (fun i hi => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      exact D.hcolHigh e (D.Esel_sub he))
    D.hBadHigh (fun i => D.Qv (D.sel i)) D.Nv
    (fun i hi => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      have hCs : e.2 ∈ D.Cs := Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1
      have := (Finset.mem_filter.mp (D.sel_mem hCs)).2.1
      have h1 := D.hQ1 (D.sel e.2)
      rw [this] at h1; exact h1)
    (fun i hi j hj => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      have hCs : e.2 ∈ D.Cs := Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1
      have := (Finset.mem_filter.mp (D.sel_mem hCs)).2.1
      exact D.hQz (D.sel e.2) j (by rw [this]; exact hj))
    D.hN1 D.hN2 D.hNz D.Img (2 * m + 2 ^ 30 * q ^ 3) D.hImg D.Esel
    (fun e he => ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem _ he⟩)
    (fun e he => by
      have h1 := (Finset.mem_filter.mp he).2
      have := D.hcentral e (D.Esel_sub he)
      rw [h1] at this; exact this)
    D.hNimg D.rowL D.colL
  -- 两个张成空间相同
  have hspan : ((fun e : ℕ × ℕ => ((Pi.single (D.rowL e.1) (1 : ℚ) : PLab ⊕ LLab → ℚ) +
      (Pi.single (D.colL e.2) (1 : ℚ) : PLab ⊕ LLab → ℚ))) '' (D.Esel : Set (ℕ × ℕ))) =
      edgeVec '' (D.Einc : Set (PLab × LLab)) := by
    unfold Einc
    rw [Finset.coe_image, Set.image_image]
    apply Set.image_congr
    intro e he
    simp only [edgeVec]
    rcases D.horient e (D.Esel_sub (Finset.mem_coe.mp he)) with ⟨r1, c1⟩ | ⟨r1, c1⟩
    · rw [r1, c1]
    · rw [r1, c1, add_comm]
  rw [hspan] at hcore
  -- 合并
  have hΛeq : Fintype.card (PLab ⊕ LLab) = 2 * m := by
    rw [Fintype.card_sum, card_PLab, card_LLab]; ring
  have h1 : (Fintype.card (PLab ⊕ LLab) : ℝ) - Fintype.card (bipGraph D.Einc).ConnectedComponent ≤
      Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (D.Einc : Set (PLab × LLab)))) := by
    have := hrank
    have h' : ((Fintype.card (PLab ⊕ LLab) - Fintype.card (bipGraph D.Einc).ConnectedComponent : ℕ) : ℝ) ≤
        Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (D.Einc : Set (PLab × LLab)))) := by
      exact_mod_cast this
    have h'' : (Fintype.card (PLab ⊕ LLab) : ℝ) - Fintype.card (bipGraph D.Einc).ConnectedComponent ≤
        ((Fintype.card (PLab ⊕ LLab) - Fintype.card (bipGraph D.Einc).ConnectedComponent : ℕ) : ℝ) := by
      rcases le_total (Fintype.card (bipGraph D.Einc).ConnectedComponent) (Fintype.card (PLab ⊕ LLab))
        with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        have : (Fintype.card (PLab ⊕ LLab) : ℝ) ≤ Fintype.card (bipGraph D.Einc).ConnectedComponent := by
          exact_mod_cast h
        linarith
    linarith
  have h2 : (Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (D.Einc : Set (PLab × LLab)))) : ℝ) +
      D.Bad.card ≤ 2 * m + 2 ^ 30 * (q : ℝ) ^ 3 := by
    exact_mod_cast hcore
  rw [hΛeq] at h1
  push_cast at h1
  have hq3 : (q : ℝ) ^ 3 = T ^ 300000 := by rw [hT, ← Tq_pow H30_q, ← pow_mul]
  rw [hq3] at h2
  have hfin : (D.Bad.card : ℝ) ≤ 2 ^ 30 * T ^ 300000 + 26 * T ^ 380000 := by linarith
  have hT30 : (2 : ℝ) ^ 30 ≤ T := le_trans (two_pow_ge 30 (by norm_num)) (Tq_big H30_q)
  have : 2 ^ 30 * T ^ 300000 + 26 * T ^ 380000 < T ^ 391000 := by
    have a1 : (2 : ℝ) ^ 30 * T ^ 300000 ≤ T ^ 380000 := by
      calc (2 : ℝ) ^ 30 * T ^ 300000 ≤ T * T ^ 300000 := mul_le_mul_of_nonneg_right hT30 (by positivity)
        _ = T ^ 300001 := by ring
        _ ≤ T ^ 380000 := pow_le_pow_right₀ hT1 (by norm_num)
    have a2 : (27 : ℝ) * T ^ 380000 < T ^ 391000 := by
      have : (27 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT30
      calc (27 : ℝ) * T ^ 380000 < T * T ^ 380000 := mul_lt_mul_of_pos_right this (by positivity)
        _ = T ^ 380001 := by ring
        _ ≤ T ^ 391000 := pow_le_pow_right₀ hT1 (by norm_num)
    linarith
  linarith

end

end Sec10Data

end Scholz.S9_12
