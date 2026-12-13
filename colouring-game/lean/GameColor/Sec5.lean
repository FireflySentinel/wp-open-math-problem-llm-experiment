module

public import GameColor.BlockGame

@[expose] public section

/-!
# 第 5 节：|P| ≤ s − 2 时 Bob 在第一类块取胜

第一类块的位置记为 `x : P`，每个位置有左点 `(x, false)` 与右点 `(x, true)`，
块内的边恰为不同位置之间的左右交叉。位置 `x` 的块外禁色为 `F x`（所接各组颜色之并），
两点的可用色为 `Q \ F x`。

先在抽象的 `Setup` 上证 Bob 必胜（`bob_wins`），再由匹配条件构造 `Setup`（`exists_setup`），
最后得到第一类块的结论 `typeI_bob_wins`。
-/

namespace GameColor.Sec5

open Finset

section Core

variable {C ι P : Type*} [DecidableEq C] [DecidableEq ι] [Fintype P] [DecidableEq P]

/-- 左侧出现的颜色。 -/
def colL (f : P × Bool → Option C) : Finset C :=
  (univ : Finset P).biUnion fun x => (f (x, false)).toFinset

/-- 右侧出现的颜色。 -/
def colR (f : P × Bool → Option C) : Finset C :=
  (univ : Finset P).biUnion fun x => (f (x, true)).toFinset

/-- 块内出现过的颜色。 -/
def used (f : P × Bool → Option C) : Finset C := colL f ∪ colR f

/-- 只在右侧出现的颜色。 -/
def RO (f : P × Bool → Option C) : Finset C := colR f \ colL f

/-- 已染点数。 -/
def ncol (f : P × Bool → Option C) : ℕ :=
  (univ.filter fun v : P × Bool => f v ≠ none).card

/-- 碰过的位置。 -/
def touched (f : P × Bool → Option C) : Finset P :=
  univ.filter fun x => f (x, false) ≠ none ∨ f (x, true) ≠ none

lemma mem_colL {f : P × Bool → Option C} {c : C} : c ∈ colL f ↔ ∃ x, f (x, false) = some c := by
  simp [colL]

lemma mem_colR {f : P × Bool → Option C} {c : C} : c ∈ colR f ↔ ∃ x, f (x, true) = some c := by
  simp [colR]

lemma mem_used_of {f : P × Bool → Option C} {v : P × Bool} {c : C} (h : f v = some c) :
    c ∈ used f := by
  obtain ⟨x, b⟩ := v
  cases b
  · exact mem_union_left _ (mem_colL.2 ⟨x, h⟩)
  · exact mem_union_right _ (mem_colR.2 ⟨x, h⟩)

lemma colL_updL {f : P × Bool → Option C} {y : P} {c : C} (h : f (y, false) = none) :
    colL (Function.update f (y, false) (some c)) = insert c (colL f) := by
  ext d
  simp only [mem_colL, mem_insert]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hxy : x = y
    · subst hxy
      simp at hx
      exact Or.inl hx.symm
    · right
      refine ⟨x, ?_⟩
      rwa [Function.update_of_ne (by simp [hxy])] at hx
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨y, by simp⟩
    · refine ⟨x, ?_⟩
      have hxy : x ≠ y := by
        rintro rfl
        rw [h] at hx
        cases hx
      rwa [Function.update_of_ne (by simp [hxy])]

lemma colR_updL {f : P × Bool → Option C} {y : P} {c : C} :
    colR (Function.update f (y, false) (some c)) = colR f := by
  have : ∀ x, Function.update f (y, false) (some c) (x, true) = f (x, true) := fun x =>
    Function.update_of_ne (by simp) _ _
  ext d
  simp [mem_colR, this]

lemma colL_updR {f : P × Bool → Option C} {y : P} {c : C} :
    colL (Function.update f (y, true) (some c)) = colL f := by
  have : ∀ x, Function.update f (y, true) (some c) (x, false) = f (x, false) := fun x =>
    Function.update_of_ne (by simp) _ _
  ext d
  simp [mem_colL, this]

lemma colR_updR {f : P × Bool → Option C} {y : P} {c : C} (h : f (y, true) = none) :
    colR (Function.update f (y, true) (some c)) = insert c (colR f) := by
  ext d
  simp only [mem_colR, mem_insert]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hxy : x = y
    · subst hxy
      simp at hx
      exact Or.inl hx.symm
    · right
      refine ⟨x, ?_⟩
      rwa [Function.update_of_ne (by simp [hxy])] at hx
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨y, by simp⟩
    · refine ⟨x, ?_⟩
      have hxy : x ≠ y := by
        rintro rfl
        rw [h] at hx
        cases hx
      rwa [Function.update_of_ne (by simp [hxy])]

lemma used_updL {f : P × Bool → Option C} {y : P} {c : C} (h : f (y, false) = none) :
    used (Function.update f (y, false) (some c)) = insert c (used f) := by
  simp only [used, colL_updL h, colR_updL, insert_union]

lemma RO_updL {f : P × Bool → Option C} {y : P} {c : C} (h : f (y, false) = none) :
    RO (Function.update f (y, false) (some c)) = (RO f).erase c := by
  simp only [RO, colL_updL h, colR_updL, sdiff_insert]

lemma used_updR {f : P × Bool → Option C} {y : P} {c : C} (h : f (y, true) = none) :
    used (Function.update f (y, true) (some c)) = insert c (used f) := by
  simp only [used, colL_updR, colR_updR h, union_insert]

lemma RO_updR {f : P × Bool → Option C} {y : P} {c : C} (h : f (y, true) = none) :
    RO (Function.update f (y, true) (some c)) = insert c (colR f) \ colL f := by
  simp only [RO, colL_updR, colR_updR h]

lemma ncol_upd {f : P × Bool → Option C} {v : P × Bool} {c : C} (h : f v = none) :
    ncol (Function.update f v (some c)) = ncol f + 1 := by
  unfold ncol
  have : (univ.filter fun w : P × Bool => Function.update f v (some c) w ≠ none) =
      insert v (univ.filter fun w : P × Bool => f w ≠ none) := by
    ext w
    by_cases hw : w = v
    · subst hw
      simp
    · simp [Function.update_of_ne hw, hw]
  rw [this, card_insert_of_notMem]
  simp [h]

lemma card_touched (f : P × Bool → Option C) : (touched f).card ≤ ncol f := by
  unfold ncol
  calc (touched f).card
      ≤ ((univ.filter fun v : P × Bool => f v ≠ none).image Prod.fst).card := by
        apply card_le_card
        intro x hx
        simp only [touched, mem_filter, mem_univ, true_and] at hx
        simp only [mem_image, mem_filter, mem_univ, true_and]
        rcases hx with hx | hx
        · exact ⟨(x, false), hx, rfl⟩
        · exact ⟨(x, true), hx, rfl⟩
    _ ≤ _ := card_image_le

lemma card_le_of_wit {f : P × Bool → Option C} {Sp : Finset P} {A : Finset C}
    (h : ∀ z ∈ A, ∃ x ∈ Sp, f (x, true) = some z) : A.card ≤ Sp.card := by
  calc A.card = (A.image some).card := (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (Sp.image fun x => f (x, true)).card := by
        apply card_le_card
        intro o ho
        obtain ⟨z, hz, rfl⟩ := mem_image.1 ho
        obtain ⟨x, hx, hfx⟩ := h z hz
        exact mem_image.2 ⟨x, hx, hfx⟩
    _ ≤ Sp.card := card_image_le

lemma colL_none : colL (fun _ : P × Bool => (none : Option C)) = ∅ := by
  ext d; simp [mem_colL]

lemma colR_none : colR (fun _ : P × Bool => (none : Option C)) = ∅ := by
  ext d; simp [mem_colR]

/-- 证明 Bob 必胜所需的全部数据。`T`、`Cs` 对应正文的 `T`、`C`，`Q \ T` 对应 `O`。 -/
structure Setup (C ι P : Type*) [DecidableEq C] [DecidableEq ι] where
  s : ℕ
  Q : Finset C
  T : Finset C
  Cs : Finset C
  E : ι → Finset C
  F : P → Finset C
  ST : Finset ι
  jT : C → ι
  jc : C → ι
  hQ : Q.card = 2 * s + 1
  hO : (Q \ T).card + 2 * Cs.card + 4 ≤ 2 * s
  hTC : (T \ Cs).card ≤ s
  hST : ST.card ≤ s - 1
  hSTE : ST.biUnion E = T
  hjT : ∀ z ∈ T \ Cs, z ∈ E (jT z) ∧ E (jT z) ⊆ insert z Cs
  hjc : ∀ c ∈ Q, c ∈ E (jc c)
  hsupply : ∀ S : Finset ι, S.card ≤ s - 1 → ∀ B : Finset P, B.card ≤ 2 * (2 * s + 1) →
    ∃ x ∉ B, F x = S.biUnion E

/-- 块内邻接：不同位置的左右交叉。 -/
abbrev Adj : P × Bool → P × Bool → Prop := fun v w => v.1 ≠ w.1 ∧ v.2 ≠ w.2

variable (D : Setup C ι P)

/-- 块内点的可用色。 -/
def Lam : P × Bool → Finset C := fun v => D.Q \ D.F v.1

/-- 新色：尚未在块内出现的色。 -/
def NN (f : P × Bool → Option C) : Finset C := D.Q \ used f

/-- 轮到 Bob、没有待作的同色应答时的不变量。 -/
structure InvB (f : P × Bool → Option C) (W r : ℕ) (Sp : Finset P) : Prop where
  inQ : ∀ v c, f v = some c → c ∈ D.Q
  b1 : 2 * (RO f).card + W ≤ (used f).card
  b2 : 2 * (RO f \ D.T).card ≤ (used f \ D.T).card + r
  b3 : r ≤ W
  b4 : Sp.card ≤ (used f ∩ D.Cs).card + W
  b5 : ∀ z ∈ RO f ∩ D.T, ∃ x ∈ Sp, f (x, true) = some z
  b6 : ∀ x, x ∉ Sp → f (x, false) ≠ none → f (x, true) = none → NN D f ∩ D.T ⊆ D.F x
  b7 : ncol f ≤ 2 * (used f).card

/-- Bob 刚走完、轮到 Alice 时的不变量。`cred` 记 Bob 刚才是否按第 1 步走或作了同色应答。 -/
structure InvA (f : P × Bool → Option C) (W r : ℕ) (Sp : Finset P) (cred : Bool) : Prop where
  inQ : ∀ v c, f v = some c → c ∈ D.Q
  a1 : 2 * (RO f).card + W + 1 ≤ (used f).card
  a2 : 2 * (RO f \ D.T).card ≤ (used f \ D.T).card + r
  a2c : cred = true → 2 * (RO f \ D.T).card + 1 ≤ (used f \ D.T).card + r
  a3 : r ≤ W
  a4 : Sp.card ≤ (used f ∩ D.Cs).card + W
  a5 : ∀ z ∈ RO f ∩ D.T, ∃ x ∈ Sp, f (x, true) = some z
  a6 : ∀ x, x ∉ Sp → f (x, false) ≠ none → f (x, true) = none → NN D f ∩ D.T ⊆ D.F x
  a7 : ncol f + 1 ≤ 2 * (used f).card
  a8 : cred = false → ∀ z ∈ NN D f, z ∈ D.T

lemma used_sub {f : P × Bool → Option C} (h : ∀ v c, f v = some c → c ∈ D.Q) :
    used f ⊆ D.Q := by
  intro c hc
  rcases mem_union.1 hc with hc | hc
  · obtain ⟨x, hx⟩ := mem_colL.1 hc
    exact h _ _ hx
  · obtain ⟨x, hx⟩ := mem_colR.1 hc
    exact h _ _ hx

/-- 新色用完时，已有一个右点无色可用。 -/
lemma kill {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} (hB : InvB D f W r Sp)
    (hN : NN D f = ∅) : ∃ v, f v = none ∧ ∀ c ∈ Lam D v, ∃ w, Adj v w ∧ f w = some c := by
  have hsub := used_sub D hB.inQ
  have hU : used f = D.Q := Subset.antisymm hsub (sdiff_eq_empty_iff_subset.1 hN)
  have hRO : (RO f).card ≤ D.s - 1 := by
    have h1 := hB.b1
    have hQ := D.hQ
    rw [hU] at h1
    by_cases hW : 2 ≤ W
    · omega
    · have h2 := hB.b2
      rw [hU] at h2
      have h3 := hB.b3
      have h4 := hB.b4
      rw [hU] at h4
      have h5 : (RO f ∩ D.T).card ≤ Sp.card := card_le_of_wit hB.b5
      have h6 : (D.Q ∩ D.Cs).card ≤ D.Cs.card := card_le_card inter_subset_right
      have h7 := card_sdiff_add_card_inter (RO f) D.T
      have h8 := D.hO
      omega
  have hScard : ((RO f).image D.jc).card ≤ D.s - 1 := card_image_le.trans hRO
  have hT : (touched f).card ≤ 2 * (2 * D.s + 1) := by
    have h1 := card_touched f
    have h2 := hB.b7
    rw [hU, D.hQ] at h2
    omega
  obtain ⟨x, hx, hFx⟩ := D.hsupply _ hScard (touched f) hT
  have hx' : f (x, false) = none ∧ f (x, true) = none := by
    simpa [touched, not_or] using hx
  refine ⟨(x, true), hx'.2, ?_⟩
  intro c hc
  simp only [Lam, mem_sdiff] at hc
  obtain ⟨hcQ, hcF⟩ := hc
  have hcU : c ∈ used f := by rw [hU]; exact hcQ
  have hcRO : c ∉ RO f := by
    intro h
    apply hcF
    rw [hFx, mem_biUnion]
    exact ⟨D.jc c, mem_image_of_mem _ h, D.hjc c hcQ⟩
  have hcL : c ∈ colL f := by
    rcases mem_union.1 hcU with h | h
    · exact h
    · by_contra h'
      exact hcRO (mem_sdiff.2 ⟨h, h'⟩)
  obtain ⟨y, hy⟩ := mem_colL.1 hcL
  refine ⟨(y, false), ⟨?_, by simp⟩, hy⟩
  intro hxy
  simp only at hxy
  subst hxy
  rw [hx'.1] at hy
  cases hy

/-- Bob 在一个左右都空的位置 `x` 的左点用新色 `d` 后的不变量。 -/
lemma stepL_inv {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} (hB : InvB D f W r Sp)
    {x : P} {d : C} (hx0 : f (x, false) = none) (hdQ : d ∈ D.Q) (hdu : d ∉ used f)
    {Sp' : Finset P} {cred : Bool} (hSp : Sp ⊆ Sp')
    (h2c : cred = true → 2 * (RO f \ D.T).card + 1 ≤ (insert d (used f) \ D.T).card + r)
    (h4 : Sp'.card ≤ (insert d (used f) ∩ D.Cs).card + W)
    (h6 : x ∉ Sp' → (NN D f).erase d ∩ D.T ⊆ D.F x)
    (h8 : cred = false → ∀ z ∈ (NN D f).erase d, z ∈ D.T) :
    InvA D (Function.update f (x, false) (some d)) W r Sp' cred := by
  have hRO : RO (Function.update f (x, false) (some d)) = RO f := by
    rw [RO_updL hx0]
    apply erase_eq_of_notMem
    intro h
    exact hdu (mem_union_right _ (mem_sdiff.1 h).1)
  have hU := used_updL (c := d) hx0
  have hN : NN D (Function.update f (x, false) (some d)) = (NN D f).erase d := by
    simp only [NN, hU, sdiff_insert]
  have hcard : (insert d (used f)).card = (used f).card + 1 := card_insert_of_notMem hdu
  have hO2 : (used f \ D.T).card ≤ (insert d (used f) \ D.T).card :=
    card_le_card (sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v c hv
    by_cases hvx : v = (x, false)
    · subst hvx
      simp at hv
      exact hv ▸ hdQ
    · rw [Function.update_of_ne hvx] at hv
      exact hB.inQ v c hv
  · rw [hRO, hU, hcard]
    have := hB.b1
    omega
  · rw [hRO, hU]
    have := hB.b2
    omega
  · rw [hRO, hU]
    exact h2c
  · exact hB.b3
  · rw [hU]
    exact h4
  · intro z hz
    rw [hRO] at hz
    obtain ⟨x', hx', hfx'⟩ := hB.b5 z hz
    exact ⟨x', hSp hx', by rw [Function.update_of_ne (by simp)]; exact hfx'⟩
  · intro x' hx' hl hr
    rw [hN]
    by_cases hxx : x' = x
    · subst hxx
      exact h6 hx'
    · rw [Function.update_of_ne (by simp [hxx])] at hl hr
      exact (inter_subset_inter (erase_subset _ _) (Subset.refl _)).trans
        (hB.b6 x' (fun h => hx' (hSp h)) hl hr)
  · rw [ncol_upd hx0, hU, hcard]
    have := hB.b7
    omega
  · intro hc
    rw [hN]
    exact h8 hc

/-- 轮到 Bob 且还有新色时，按第 1、2、3 步走一手。 -/
lemma step {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} (hB : InvB D f W r Sp)
    (hN : NN D f ≠ ∅) : ∃ v c, f v = none ∧ c ∈ Lam D v ∧ (∀ w, Adj v w → f w ≠ some c) ∧
      ∃ Sp' cred, InvA D (Function.update f v (some c)) W r Sp' cred := by
  have hsub := used_sub D hB.inQ
  have hT : (touched f).card ≤ 2 * (2 * D.s + 1) := by
    have h1 := card_touched f
    have h2 := hB.b7
    have h3 := card_le_card hsub
    rw [D.hQ] at h3
    omega
  have untouched : ∀ x, x ∉ touched f → f (x, false) = none ∧ f (x, true) = none := by
    intro x hx
    simpa [touched, not_or] using hx
  have hnew : ∀ d ∈ NN D f, d ∈ D.Q ∧ d ∉ used f := fun d hd => mem_sdiff.1 hd
  have hadj : ∀ x d, d ∉ used f → ∀ w, Adj (x, false) w → f w ≠ some d :=
    fun x d hd w _ hw => hd (mem_used_of hw)
  have hb2 := hB.b2
  have hb4 := hB.b4
  by_cases h1 : ∃ o ∈ NN D f, o ∉ D.T
  · -- 第 1 步
    obtain ⟨o, ho, hoT⟩ := h1
    obtain ⟨hoQ, hou⟩ := hnew o ho
    obtain ⟨x, hx, hFx⟩ := D.hsupply D.ST D.hST (touched f) hT
    rw [D.hSTE] at hFx
    obtain ⟨hx0, hx1⟩ := untouched x hx
    refine ⟨(x, false), o, hx0, ?_, hadj x o hou, Sp, true, ?_⟩
    · simp only [Lam, mem_sdiff, hFx]
      exact ⟨hoQ, hoT⟩
    · apply stepL_inv D hB hx0 hoQ hou (Subset.refl _)
      · intro _
        have : (insert o (used f) \ D.T).card = (used f \ D.T).card + 1 := by
          rw [insert_sdiff_of_notMem _ hoT, card_insert_of_notMem (fun h => hou (mem_sdiff.1 h).1)]
        omega
      · have := card_le_card (inter_subset_inter (subset_insert o (used f)) (Subset.refl D.Cs))
        omega
      · intro _
        rw [hFx]
        exact inter_subset_right
      · intro h
        cases h
  · push Not at h1
    by_cases h2 : ∃ c ∈ NN D f, c ∈ D.Cs
    · -- 第 2 步
      obtain ⟨c, hc, hcC⟩ := h2
      obtain ⟨hcQ, hcu⟩ := hnew c hc
      obtain ⟨x, hx, hFx⟩ := D.hsupply ∅ (by simp) (touched f) hT
      simp only [biUnion_empty] at hFx
      obtain ⟨hx0, hx1⟩ := untouched x hx
      refine ⟨(x, false), c, hx0, ?_, hadj x c hcu, insert x Sp, false, ?_⟩
      · simp [Lam, hFx, hcQ]
      · apply stepL_inv D hB hx0 hcQ hcu (subset_insert _ _)
        · intro h
          cases h
        · have : (insert c (used f) ∩ D.Cs).card = (used f ∩ D.Cs).card + 1 := by
            rw [insert_inter_of_mem hcC,
              card_insert_of_notMem (fun h => hcu (mem_inter.1 h).1)]
          have := card_insert_le x Sp
          omega
        · intro h
          exact absurd (mem_insert_self x Sp) h
        · intro _ z hz
          exact h1 z (mem_of_mem_erase hz)
    · -- 第 3 步
      push Not at h2
      obtain ⟨d, hd⟩ := nonempty_iff_ne_empty.2 hN
      obtain ⟨hdQ, hdu⟩ := hnew d hd
      have hNTC : ∀ z ∈ NN D f, z ∈ D.T \ D.Cs := fun z hz => mem_sdiff.2 ⟨h1 z hz, h2 z hz⟩
      have hScard : (((NN D f).erase d).image D.jT).card ≤ D.s - 1 := by
        have h3 : (NN D f).card ≤ (D.T \ D.Cs).card := card_le_card (fun z hz => hNTC z hz)
        have h4 := card_erase_of_mem hd
        have h5 := card_image_le (s := (NN D f).erase d) (f := D.jT)
        have h6 := D.hTC
        have h7 : 1 ≤ (NN D f).card := card_pos.2 ⟨d, hd⟩
        omega
      obtain ⟨x, hx, hFx⟩ := D.hsupply _ hScard (touched f) hT
      obtain ⟨hx0, hx1⟩ := untouched x hx
      have hdF : d ∉ D.F x := by
        rw [hFx, mem_biUnion]
        rintro ⟨i, hi, hdi⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hi
        have hzTC := hNTC z (mem_of_mem_erase hz)
        have := (D.hjT z hzTC).2 hdi
        rcases mem_insert.1 this with h | h
        · exact (ne_of_mem_erase hz) h.symm
        · exact (mem_sdiff.1 (hNTC d hd)).2 h
      refine ⟨(x, false), d, hx0, ?_, hadj x d hdu, Sp, false, ?_⟩
      · simp only [Lam, mem_sdiff]
        exact ⟨hdQ, hdF⟩
      · apply stepL_inv D hB hx0 hdQ hdu (Subset.refl _)
        · intro h
          cases h
        · have := card_le_card (inter_subset_inter (subset_insert d (used f)) (Subset.refl D.Cs))
          omega
        · intro _ z hz
          rw [hFx, mem_biUnion]
          have hz' := (mem_inter.1 hz).1
          exact ⟨D.jT z, mem_image_of_mem _ hz', (D.hjT z (hNTC z (mem_of_mem_erase hz'))).1⟩
        · intro _ z hz
          exact h1 z (mem_of_mem_erase hz)

/-- Alice 停一手（走到块外）。 -/
lemma pass {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} {cred : Bool}
    (hA : InvA D f W r Sp cred) : InvB D f (W + 1) r Sp where
  inQ := hA.inQ
  b1 := by have := hA.a1; omega
  b2 := hA.a2
  b3 := by have := hA.a3; omega
  b4 := by have := hA.a4; omega
  b5 := hA.a5
  b6 := hA.a6
  b7 := by have := hA.a7; omega

/-- Alice 走左点。 -/
lemma aliceL {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} {cred : Bool}
    (hA : InvA D f W r Sp cred) {y : P} {c : C}
    (hy : f (y, false) = none) (hc : c ∈ Lam D (y, false)) :
    ∃ W', InvB D (Function.update f (y, false) (some c)) W' r (insert y Sp) := by
  have hcQ : c ∈ D.Q := (mem_sdiff.1 hc).1
  have hU := used_updL (c := c) hy
  have hRO := RO_updL (c := c) hy
  have hROle : ((RO f).erase c).card ≤ (RO f).card := card_le_card (erase_subset _ _)
  have hROle' : ((RO f).erase c \ D.T).card ≤ (RO f \ D.T).card :=
    card_le_card (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))
  have hO2 : (used f \ D.T).card ≤ (insert c (used f) \ D.T).card :=
    card_le_card (sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _))
  have hC2 : (used f ∩ D.Cs).card ≤ (insert c (used f) ∩ D.Cs).card :=
    card_le_card (inter_subset_inter (subset_insert _ _) (Subset.refl _))
  have hcard2 : (used f).card ≤ (insert c (used f)).card := card_le_card (subset_insert _ _)
  have hSp : (insert y Sp).card ≤ Sp.card + 1 := card_insert_le _ _
  have key : ∀ W', 2 * ((RO f).erase c).card + W' ≤ (insert c (used f)).card → W + 1 ≤ W' →
      InvB D (Function.update f (y, false) (some c)) W' r (insert y Sp) := by
    intro W' h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v d hv
      by_cases hvy : v = (y, false)
      · subst hvy
        simp at hv
        exact hv ▸ hcQ
      · rw [Function.update_of_ne hvy] at hv
        exact hA.inQ v d hv
    · rw [hRO, hU]
      exact h1
    · rw [hRO, hU]
      have := hA.a2
      omega
    · have := hA.a3
      omega
    · rw [hU]
      have := hA.a4
      omega
    · intro z hz
      rw [hRO] at hz
      obtain ⟨x', hx', hfx'⟩ :=
        hA.a5 z (inter_subset_inter (erase_subset _ _) (Subset.refl _) hz)
      exact ⟨x', mem_insert_of_mem hx', by rw [Function.update_of_ne (by simp)]; exact hfx'⟩
    · intro x' hx' hl hr
      have hxy : x' ≠ y := fun h => hx' (h ▸ mem_insert_self _ _)
      rw [Function.update_of_ne (by simp [hxy])] at hl
      rw [Function.update_of_ne (by simp)] at hr
      have hN : NN D (Function.update f (y, false) (some c)) ⊆ NN D f := by
        simp only [NN, hU]
        exact sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
      exact (inter_subset_inter hN (Subset.refl _)).trans
        (hA.a6 x' (fun h => hx' (mem_insert_of_mem h)) hl hr)
    · rw [ncol_upd hy, hU]
      have := hA.a7
      omega
  by_cases hcu : c ∈ used f
  · refine ⟨W + 1, key (W + 1) ?_ le_rfl⟩
    rw [insert_eq_of_mem hcu]
    have := hA.a1
    omega
  · refine ⟨W + 2, key (W + 2) ?_ (by omega)⟩
    rw [card_insert_of_notMem hcu]
    have := hA.a1
    omega

/-- Alice 在右点用旧色。 -/
lemma aliceRold {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} {cred : Bool}
    (hA : InvA D f W r Sp cred) {y : P} {c : C}
    (hy : f (y, true) = none) (hc : c ∈ Lam D (y, true)) (hcu : c ∈ used f) :
    InvB D (Function.update f (y, true) (some c)) (W + 1) r Sp := by
  have hcQ : c ∈ D.Q := (mem_sdiff.1 hc).1
  have hU : used (Function.update f (y, true) (some c)) = used f := by
    rw [used_updR hy, insert_eq_of_mem hcu]
  have hRO : RO (Function.update f (y, true) (some c)) = RO f := by
    rw [RO_updR hy]
    ext z
    simp only [RO, mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · subst h
        refine ⟨?_, h'⟩
        rcases mem_union.1 hcu with h | h
        · exact absurd h h'
        · exact h
      · exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨Or.inr h, h'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v d hv
    by_cases hvy : v = (y, true)
    · subst hvy
      simp at hv
      exact hv ▸ hcQ
    · rw [Function.update_of_ne hvy] at hv
      exact hA.inQ v d hv
  · rw [hRO, hU]
    have := hA.a1
    omega
  · rw [hRO, hU]
    exact hA.a2
  · have := hA.a3
    omega
  · rw [hU]
    have := hA.a4
    omega
  · intro z hz
    rw [hRO] at hz
    obtain ⟨x', hx', hfx'⟩ := hA.a5 z hz
    have hxy : x' ≠ y := by
      rintro rfl
      rw [hy] at hfx'
      cases hfx'
    exact ⟨x', hx', by rw [Function.update_of_ne (by simp [hxy])]; exact hfx'⟩
  · intro x' hx' hl hr
    have hxy : x' ≠ y := by
      rintro rfl
      simp at hr
    rw [Function.update_of_ne (by simp)] at hl
    rw [Function.update_of_ne (by simp [hxy])] at hr
    have hN : NN D (Function.update f (y, true) (some c)) = NN D f := by
      simp only [NN, hU]
    rw [hN]
    exact hA.a6 x' hx' hl hr
  · rw [ncol_upd hy, hU]
    have := hA.a7
    omega

/-- Alice 在左点已染的位置的右点用新色：取得一种颜色。 -/
lemma aliceRacq {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} {cred : Bool}
    (hA : InvA D f W r Sp cred) {y : P} {c : C}
    (hy : f (y, true) = none) (hc : c ∈ Lam D (y, true)) (hcu : c ∉ used f)
    (hyl : f (y, false) ≠ none) :
    InvB D (Function.update f (y, true) (some c)) W r Sp := by
  have hcQ : c ∈ D.Q := (mem_sdiff.1 hc).1
  have hcF : c ∉ D.F y := (mem_sdiff.1 hc).2
  have hcN : c ∈ NN D f := mem_sdiff.2 ⟨hcQ, hcu⟩
  have hU := used_updR (c := c) hy
  have hcL : c ∉ colL f := fun h => hcu (mem_union_left _ h)
  have hcRO : c ∉ RO f := fun h => hcu (mem_union_right _ (mem_sdiff.1 h).1)
  have hRO : RO (Function.update f (y, true) (some c)) = insert c (RO f) := by
    rw [RO_updR hy, RO, insert_sdiff_of_notMem _ hcL]
  have hcard : (insert c (used f)).card = (used f).card + 1 := card_insert_of_notMem hcu
  have hROc : (insert c (RO f)).card = (RO f).card + 1 := card_insert_of_notMem hcRO
  have hN : NN D (Function.update f (y, true) (some c)) ⊆ NN D f := by
    simp only [NN, hU]
    exact sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v d hv
    by_cases hvy : v = (y, true)
    · subst hvy
      simp at hv
      exact hv ▸ hcQ
    · rw [Function.update_of_ne hvy] at hv
      exact hA.inQ v d hv
  · rw [hRO, hU, hcard, hROc]
    have := hA.a1
    omega
  · rw [hRO, hU]
    by_cases hcT : c ∈ D.T
    · rw [insert_sdiff_of_mem _ hcT, insert_sdiff_of_mem _ hcT]
      exact hA.a2
    · rw [insert_sdiff_of_notMem _ hcT, insert_sdiff_of_notMem _ hcT,
        card_insert_of_notMem (fun h => hcRO (mem_sdiff.1 h).1),
        card_insert_of_notMem (fun h => hcu (mem_sdiff.1 h).1)]
      cases cred with
      | false => exact absurd (hA.a8 rfl c hcN) hcT
      | true =>
        have := hA.a2c rfl
        omega
  · exact hA.a3
  · rw [hU]
    have := hA.a4
    have := card_le_card (inter_subset_inter (subset_insert c (used f)) (Subset.refl D.Cs))
    omega
  · intro z hz
    rw [hRO] at hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    rcases mem_insert.1 hz1 with h | h
    · subst h
      refine ⟨y, ?_, by simp⟩
      by_contra hyS
      exact hcF (hA.a6 y hyS hyl hy (mem_inter.2 ⟨hcN, hz2⟩))
    · obtain ⟨x', hx', hfx'⟩ := hA.a5 z (mem_inter.2 ⟨h, hz2⟩)
      have hxy : x' ≠ y := by
        rintro rfl
        rw [hy] at hfx'
        cases hfx'
      exact ⟨x', hx', by rw [Function.update_of_ne (by simp [hxy])]; exact hfx'⟩
  · intro x' hx' hl hr
    have hxy : x' ≠ y := by
      rintro rfl
      simp at hr
    rw [Function.update_of_ne (by simp)] at hl
    rw [Function.update_of_ne (by simp [hxy])] at hr
    exact (inter_subset_inter hN (Subset.refl _)).trans (hA.a6 x' hx' hl hr)
  · rw [ncol_upd hy, hU, hcard]
    have := hA.a7
    omega

/-- Alice 在左点为空的位置的右点用新色，Bob 在同一位置左点同色应答。 -/
lemma aliceRpend {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} {cred : Bool}
    (hA : InvA D f W r Sp cred) {y : P} {c : C}
    (hy : f (y, true) = none) (hc : c ∈ Lam D (y, true)) (hcu : c ∉ used f)
    (hyl : f (y, false) = none) :
    InvA D (Function.update (Function.update f (y, true) (some c)) (y, false) (some c))
      (W + 1) (r + 1) Sp true := by
  have hcQ : c ∈ D.Q := (mem_sdiff.1 hc).1
  set f1 := Function.update f (y, true) (some c) with hf1
  have hyl1 : f1 (y, false) = none := by
    rw [hf1, Function.update_of_ne (by simp)]
    exact hyl
  have hU : used (Function.update f1 (y, false) (some c)) = insert c (used f) := by
    rw [used_updL hyl1, hf1, used_updR hy, insert_idem]
  have hcL : c ∉ colL f := fun h => hcu (mem_union_left _ h)
  have hcR : c ∉ colR f := fun h => hcu (mem_union_right _ h)
  have hRO : RO (Function.update f1 (y, false) (some c)) = RO f := by
    rw [RO_updL hyl1, hf1, RO_updR hy, insert_sdiff_of_notMem _ hcL, erase_insert]
    · rfl
    · intro h
      exact hcR (mem_sdiff.1 h).1
  have hcard : (insert c (used f)).card = (used f).card + 1 := card_insert_of_notMem hcu
  have hN : NN D (Function.update f1 (y, false) (some c)) ⊆ NN D f := by
    simp only [NN, hU]
    exact sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
  have hO2 : (used f \ D.T).card ≤ (insert c (used f) \ D.T).card :=
    card_le_card (sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _))
  have hval : ∀ x', x' ≠ y → ∀ b,
      Function.update f1 (y, false) (some c) (x', b) = f (x', b) := by
    intro x' hxy b
    rw [Function.update_of_ne (by simp [hxy]), hf1, Function.update_of_ne (by simp [hxy])]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x', b⟩ d hv
    by_cases hxy : x' = y
    · subst hxy
      cases b
      · simp at hv
        exact hv ▸ hcQ
      · rw [Function.update_of_ne (by simp), hf1] at hv
        simp at hv
        exact hv ▸ hcQ
    · rw [hval x' hxy] at hv
      exact hA.inQ _ d hv
  · rw [hRO, hU, hcard]
    have := hA.a1
    omega
  · rw [hRO, hU]
    have := hA.a2
    omega
  · intro _
    rw [hRO, hU]
    have := hA.a2
    omega
  · have := hA.a3
    omega
  · rw [hU]
    have := hA.a4
    have := card_le_card (inter_subset_inter (subset_insert c (used f)) (Subset.refl D.Cs))
    omega
  · intro z hz
    rw [hRO] at hz
    obtain ⟨x', hx', hfx'⟩ := hA.a5 z hz
    have hxy : x' ≠ y := by
      rintro rfl
      rw [hy] at hfx'
      cases hfx'
    exact ⟨x', hx', by rw [hval x' hxy]; exact hfx'⟩
  · intro x' hx' hl hr
    have hxy : x' ≠ y := by
      rintro rfl
      rw [Function.update_of_ne (by simp), hf1] at hr
      simp at hr
    rw [hval x' hxy] at hl hr
    exact (inter_subset_inter hN (Subset.refl _)).trans (hA.a6 x' hx' hl hr)
  · rw [ncol_upd hyl1, hf1, ncol_upd hy, hU, hcard]
    have := hA.a7
    omega
  · intro h
    cases h

/-- 轮到 Bob（无待作应答）：新色用完则已有死点，否则按策略走一手。 -/
lemma bobB {f : P × Bool → Option C} {W r : ℕ} {Sp : Finset P} (hB : InvB D f W r Sp)
    (IH : ∀ f', (∃ W r Sp cred, InvA D f' W r Sp cred) → ncol f' = ncol f + 1 →
      BWin Adj (Lam D) f' false) :
    BWin Adj (Lam D) f true := by
  by_cases hN : NN D f = ∅
  · obtain ⟨v, hv, hd⟩ := kill D hB hN
    exact BWin.dead v hv hd
  · obtain ⟨v, c, hv, hc, hadj, Sp', cred, hA⟩ := step D hB hN
    exact BWin.bob v c hv hc hadj (IH _ ⟨W, r, Sp', cred, hA⟩ (ncol_upd hv))

theorem mainA : ∀ k (f : P × Bool → Option C), 2 * (2 * D.s + 1) ≤ ncol f + k →
    (∃ W r Sp cred, InvA D f W r Sp cred) → BWin Adj (Lam D) f false := by
  intro k
  induction k with
  | zero =>
    rintro f hk ⟨W, r, Sp, cred, hA⟩
    exfalso
    have h1 := hA.a7
    have h2 := card_le_card (used_sub D hA.inQ)
    rw [D.hQ] at h2
    omega
  | succ k ih =>
    rintro f hk ⟨W, r, Sp, cred, hA⟩
    apply BWin.alice
    · exact bobB D (pass D hA) (fun f' hA' hn => ih f' (by omega) hA')
    · rintro ⟨y, b⟩ c hv hc hadj
      cases b with
      | false =>
        obtain ⟨W', hB⟩ := aliceL D hA hv hc
        exact bobB D hB (fun f' hA' hn => ih f' (by rw [hn, ncol_upd hv]; omega) hA')
      | true =>
        by_cases hcu : c ∈ used f
        · exact bobB D (aliceRold D hA hv hc hcu)
            (fun f' hA' hn => ih f' (by rw [hn, ncol_upd hv]; omega) hA')
        · by_cases hyl : f (y, false) = none
          · have hyl1 : Function.update f (y, true) (some c) (y, false) = none := by
              rw [Function.update_of_ne (by simp)]
              exact hyl
            apply BWin.bob (y, false) c hyl1 hc
            · rintro ⟨x', b'⟩ ⟨hxy, -⟩ hw
              have hne : (x', b') ≠ (y, true) := fun h => hxy (congrArg Prod.fst h).symm
              rw [Function.update_of_ne hne] at hw
              exact hcu (mem_used_of hw)
            · exact ih _ (by rw [ncol_upd hyl1, ncol_upd hv]; omega)
                ⟨_, _, _, _, aliceRpend D hA hv hc hcu hyl⟩
          · exact bobB D (aliceRacq D hA hv hc hcu hyl)
              (fun f' hA' hn => ih f' (by rw [hn, ncol_upd hv]; omega) hA')

/-- 在抽象数据上：Bob 先走，Bob 必胜。 -/
theorem bob_wins : BWin Adj (Lam D) (fun _ => none) true := by
  have h0 : InvB D (fun _ => none) 0 0 ∅ := by
    refine ⟨by simp, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [RO, used, colL_none, colR_none, ncol]
  exact bobB D h0 (fun f' hA' _ => mainA D (2 * (2 * D.s + 1)) f' (by omega) hA')

end Core

section Combinatorics

variable {C ι : Type*} [DecidableEq C] [Fintype ι] [DecidableEq ι]

lemma two_elems {A : Finset C} (hA : A.card ≤ 2) {a b x : C} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hx : x ∈ A) : x = a ∨ x = b := by
  by_contra h
  push Not at h
  have hsub : ({a, b, x} : Finset C) ⊆ A := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, x} : Finset C).card = 3 :=
    card_eq_three.2 ⟨a, b, x, hab, h.1.symm, h.2.symm, rfl⟩
  have := card_le_card hsub
  omega

/-- 由匹配条件构造 `Setup` 所需的颜色数据（第 5 节开头的选取）。 -/
theorem exists_setup (s : ℕ) (hs : 11 ≤ s) (Q : Finset C) (hQ : Q.card = 2 * s + 1)
    (E : ι → Finset C) (hEQ : ∀ i, E i ⊆ Q) (hE2 : ∀ i, (E i).card ≤ 2)
    (hcov : ∀ c ∈ Q, ∃ i, c ∈ E i)
    (hmatch : ∀ K : Finset ι, (∀ i ∈ K, (E i).card = 2) →
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (E i) (E j)) → K.card ≤ s - 2) :
    ∃ (T Cs : Finset C) (ST : Finset ι) (jT jc : C → ι),
      (Q \ T).card + 2 * Cs.card + 4 ≤ 2 * s ∧ (T \ Cs).card ≤ s ∧ ST.card ≤ s - 1 ∧
      ST.biUnion E = T ∧ (∀ z ∈ T \ Cs, z ∈ E (jT z) ∧ E (jT z) ⊆ insert z Cs) ∧
      (∀ c ∈ Q, c ∈ E (jc c)) := by
  classical
  let IsM : Finset ι → Prop := fun K => (∀ i ∈ K, (E i).card = 2) ∧
    (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (E i) (E j))
  obtain ⟨K, hKmem, hKmax⟩ := exists_max_image ((univ : Finset (Finset ι)).filter IsM) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsM]⟩⟩
  have hK : IsM K := (mem_filter.1 hKmem).2
  have hKmax' : ∀ K', IsM K' → K'.card ≤ K.card :=
    fun K' h => hKmax K' (mem_filter.2 ⟨mem_univ _, h⟩)
  have hKs : K.card ≤ s - 2 := hmatch K hK.1 hK.2
  set M := K.biUnion E with hM
  have hMcard : M.card = 2 * K.card := by
    rw [hM, card_biUnion]
    · rw [sum_congr rfl (fun i hi => hK.1 i hi), sum_const, smul_eq_mul, mul_comm]
    · intro i hi j hj hij
      exact hK.2 i hi j hj hij
  have hMQ : M ⊆ Q := biUnion_subset.2 (fun i _ => hEQ i)
  have hQM : 5 ≤ (Q \ M).card := by
    rw [card_sdiff_of_subset hMQ]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hQM
  obtain ⟨c0, hc0⟩ : Q.Nonempty := card_pos.1 (by omega)
  obtain ⟨i0, -⟩ := hcov c0 hc0
  let jc : C → ι := fun c => if h : ∃ i, c ∈ E i then h.choose else i0
  have hjc : ∀ c ∈ Q, c ∈ E (jc c) := by
    intro c hc
    have h := hcov c hc
    simp only [jc, dite_eq_left h]
    exact h.choose_spec
  have hUM : ∀ u ∈ U, u ∉ M := fun u hu => (mem_sdiff.1 (hUsub hu)).2
  have hUQ : ∀ u ∈ U, u ∈ Q := fun u hu => (mem_sdiff.1 (hUsub hu)).1
  have hu_in : ∀ u ∈ U, u ∈ E (jc u) := fun u hu => hjc u (hUQ u hu)
  have notK : ∀ i x, x ∈ E i → x ∉ M → i ∉ K := by
    intro i x hx hxM hi
    exact hxM (mem_biUnion.2 ⟨i, hi, hx⟩)
  have card2 : ∀ u ∈ U, ∀ c ∈ E (jc u), c ≠ u → (E (jc u)).card = 2 := by
    intro u hu c hc hcu
    apply le_antisymm (hE2 _)
    have hsub : ({u, c} : Finset C) ⊆ E (jc u) := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact hu_in u hu
      · rw [h]; exact hc
    calc 2 = ({u, c} : Finset C).card := (card_pair (Ne.symm hcu)).symm
      _ ≤ _ := card_le_card hsub
  set Cs := U.biUnion (fun u => (E (jc u)).erase u) with hCs
  have hCsM : Cs ⊆ M := by
    intro c hc
    obtain ⟨u, hu, hcu⟩ := mem_biUnion.1 hc
    have hcu' := ne_of_mem_erase hcu
    have hcE := mem_of_mem_erase hcu
    by_contra hcM
    have hnotK := notK (jc u) u (hu_in u hu) (hUM u hu)
    have hdisj : ∀ k ∈ K, Disjoint (E (jc u)) (E k) := by
      intro k hk
      rw [disjoint_left]
      intro z hz hzk
      rcases two_elems (hE2 _) (hu_in u hu) hcE (Ne.symm hcu') hz with h | h
      · rw [h] at hzk
        exact hUM u hu (mem_biUnion.2 ⟨k, hk, hzk⟩)
      · rw [h] at hzk
        exact hcM (mem_biUnion.2 ⟨k, hk, hzk⟩)
    have hM' : IsM (insert (jc u) K) := by
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact card2 u hu c hcE hcu'
        · exact hK.1 i hi
      · intro i hi j hj hij
        rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
        · exact absurd rfl hij
        · exact hdisj j hj
        · exact (hdisj i hi).symm
        · exact hK.2 i hi j hj hij
    have := hKmax' _ hM'
    rw [card_insert_of_notMem hnotK] at this
    omega
  have hCscard : Cs.card ≤ 5 := by
    calc Cs.card ≤ ∑ u ∈ U, ((E (jc u)).erase u).card := card_biUnion_le
      _ ≤ ∑ u ∈ U, 1 := sum_le_sum (fun u hu => by
          rw [card_erase_of_mem (hu_in u hu)]
          have := hE2 (jc u)
          omega)
      _ = 5 := by simp [hUcard]
  have hEju : ∀ u ∈ U, E (jc u) ⊆ insert u Cs := by
    intro u hu z hz
    by_cases hzu : z = u
    · rw [hzu]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.2 ⟨u, hu, mem_erase.2 ⟨hzu, hz⟩⟩)
  -- 同一条匹配边不会两端都在 Cs
  have hF5 : ∀ k ∈ K, ∀ c1 ∈ E k, ∀ c2 ∈ E k, c1 ∈ Cs → c2 ∈ Cs → c1 = c2 := by
    intro k hk c1 hc1 c2 hc2 hC1 hC2
    by_contra hne
    obtain ⟨u1, hu1, h1⟩ := mem_biUnion.1 hC1
    obtain ⟨u2, hu2, h2⟩ := mem_biUnion.1 hC2
    have hc1u1 := ne_of_mem_erase h1
    have hc1E := mem_of_mem_erase h1
    have hc2u2 := ne_of_mem_erase h2
    have hc2E := mem_of_mem_erase h2
    have hc1M : c1 ∈ M := hCsM hC1
    have hc2M : c2 ∈ M := hCsM hC2
    have hu1M := hUM u1 hu1
    have hu2M := hUM u2 hu2
    have e1 : ∀ z ∈ E (jc u1), z = u1 ∨ z = c1 :=
      fun z hz => two_elems (hE2 _) (hu_in u1 hu1) hc1E (Ne.symm hc1u1) hz
    have e2 : ∀ z ∈ E (jc u2), z = u2 ∨ z = c2 :=
      fun z hz => two_elems (hE2 _) (hu_in u2 hu2) hc2E (Ne.symm hc2u2) hz
    have hu12 : u1 ≠ u2 := by
      intro h
      rw [← h] at e2 hc2E hc2u2
      rcases e1 c2 hc2E with h' | h'
      · exact hc2u2 h'
      · exact hne h'.symm
    have hk_el : ∀ k' ∈ K, k' ≠ k → c1 ∉ E k' ∧ c2 ∉ E k' := by
      intro k' hk' hne'
      have hd := hK.2 k hk k' hk' (Ne.symm hne')
      exact ⟨fun h => disjoint_left.1 hd hc1 h, fun h => disjoint_left.1 hd hc2 h⟩
    have d1 : ∀ k' ∈ K.erase k, Disjoint (E (jc u1)) (E k') := by
      intro k' hk'
      obtain ⟨hne', hk'K⟩ := mem_erase.1 hk'
      rw [disjoint_left]
      intro z hz hz'
      rcases e1 z hz with h | h
      · rw [h] at hz'
        exact hu1M (mem_biUnion.2 ⟨k', hk'K, hz'⟩)
      · rw [h] at hz'
        exact (hk_el k' hk'K hne').1 hz'
    have d2 : ∀ k' ∈ K.erase k, Disjoint (E (jc u2)) (E k') := by
      intro k' hk'
      obtain ⟨hne', hk'K⟩ := mem_erase.1 hk'
      rw [disjoint_left]
      intro z hz hz'
      rcases e2 z hz with h | h
      · rw [h] at hz'
        exact hu2M (mem_biUnion.2 ⟨k', hk'K, hz'⟩)
      · rw [h] at hz'
        exact (hk_el k' hk'K hne').2 hz'
    have d12 : Disjoint (E (jc u1)) (E (jc u2)) := by
      rw [disjoint_left]
      intro z hz hz'
      rcases e1 z hz with h | h <;> rcases e2 z hz' with h' | h'
      · exact hu12 (h.symm.trans h')
      · exact hu1M (by rw [← h, h']; exact hc2M)
      · exact hu2M (by rw [← h', h]; exact hc1M)
      · exact hne (h.symm.trans h')
    have n1 : jc u1 ∉ insert (jc u2) (K.erase k) := by
      rw [mem_insert, not_or]
      constructor
      · intro h
        have := hu_in u1 hu1
        rw [h] at this
        rcases e2 u1 this with h' | h'
        · exact hu12 h'
        · exact hu1M (h' ▸ hc2M)
      · intro h
        exact notK _ u1 (hu_in u1 hu1) hu1M (mem_of_mem_erase h)
    have n2 : jc u2 ∉ K.erase k := fun h => notK _ u2 (hu_in u2 hu2) hu2M (mem_of_mem_erase h)
    have hKc : (insert (jc u1) (insert (jc u2) (K.erase k))).card = K.card + 1 := by
      rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_erase_of_mem hk]
      have : 1 ≤ K.card := card_pos.2 ⟨k, hk⟩
      omega
    have hM' : IsM (insert (jc u1) (insert (jc u2) (K.erase k))) := by
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · exact card2 u1 hu1 c1 hc1E hc1u1
        · exact card2 u2 hu2 c2 hc2E hc2u2
        · exact hK.1 i (mem_of_mem_erase hi)
      · intro i hi j hj hij
        simp only [mem_insert] at hi hj
        rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj
        · exact absurd rfl hij
        · exact d12
        · exact d1 j hj
        · exact d12.symm
        · exact absurd rfl hij
        · exact d2 j hj
        · exact (d1 i hi).symm
        · exact (d2 i hi).symm
        · exact hK.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij
    have := hKmax' _ hM'
    omega
  have hCsK : ∀ c ∈ Cs, ∃ k ∈ K, c ∈ E k := fun c hc => mem_biUnion.1 (hCsM hc)
  let kOf : C → ι := fun c => if h : ∃ k ∈ K, c ∈ E k then h.choose else i0
  have hkOf : ∀ c ∈ Cs, kOf c ∈ K ∧ c ∈ E (kOf c) := by
    intro c hc
    have h := hCsK c hc
    simp only [kOf, dite_eq_left h]
    exact h.choose_spec
  set K2 := Cs.image kOf with hK2
  have hK2K : K2 ⊆ K := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hk
    exact (hkOf c hc).1
  have hK2card : K2.card = Cs.card := by
    apply card_image_of_injOn
    intro c1 hc1 c2 hc2 h
    have h1 := hkOf c1 (mem_coe.1 hc1)
    have h2 := hkOf c2 (mem_coe.1 hc2)
    have h2' : c2 ∈ E (kOf c1) := by
      rw [show kOf c1 = kOf c2 from h]
      exact h2.2
    exact hF5 (kOf c1) h1.1 c1 h1.2 c2 h2' (mem_coe.1 hc1) (mem_coe.1 hc2)
  set ST := U.image jc ∪ K2 with hST
  set T := ST.biUnion E with hT
  have hTeq : T = U ∪ K2.biUnion E := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hz
      rcases mem_union.1 hi with hi | hi
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
        rcases mem_insert.1 (hEju u hu hzi) with h | h
        · rw [h]
          exact mem_union_left _ hu
        · exact mem_union_right _ (mem_biUnion.2 ⟨kOf z, mem_image_of_mem _ h, (hkOf z h).2⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, hzi⟩)
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · exact mem_biUnion.2 ⟨jc z, mem_union_left _ (mem_image_of_mem _ hz), hu_in z hz⟩
      · obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hz
        exact mem_biUnion.2 ⟨i, mem_union_right _ hi, hzi⟩
  have hK2BU : (K2.biUnion E).card = 2 * Cs.card := by
    rw [card_biUnion, sum_congr rfl (fun i hi => hK.1 i (hK2K hi)), sum_const, smul_eq_mul,
      hK2card, mul_comm]
    intro i hi j hj hij
    exact hK.2 i (hK2K hi) j (hK2K hj) hij
  have hdisjUK2 : Disjoint U (K2.biUnion E) := by
    rw [disjoint_left]
    intro z hzU hz
    obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hz
    exact hUM z hzU (mem_biUnion.2 ⟨i, hK2K hi, hzi⟩)
  have hTcard : T.card = 5 + 2 * Cs.card := by
    rw [hTeq, card_union_of_disjoint hdisjUK2, hUcard, hK2BU]
  have hTQ : T ⊆ Q := biUnion_subset.2 (fun i _ => hEQ i)
  have hCsT : Cs ⊆ T := by
    intro c hc
    rw [hTeq]
    exact mem_union_right _ (mem_biUnion.2 ⟨kOf c, mem_image_of_mem _ hc, (hkOf c hc).2⟩)
  let jT : C → ι := fun z =>
    if z ∈ U then jc z else (if h : ∃ k ∈ K2, z ∈ E k then h.choose else i0)
  have hjT : ∀ z ∈ T \ Cs, z ∈ E (jT z) ∧ E (jT z) ⊆ insert z Cs := by
    intro z hz
    obtain ⟨hzT, hzC⟩ := mem_sdiff.1 hz
    by_cases hzU : z ∈ U
    · simp only [jT, ite_eq_left hzU]
      exact ⟨hu_in z hzU, hEju z hzU⟩
    · have hz2 : ∃ k ∈ K2, z ∈ E k := by
        rw [hTeq] at hzT
        rcases mem_union.1 hzT with h | h
        · exact absurd h hzU
        · exact mem_biUnion.1 h
      simp only [jT, ite_eq_right hzU, dite_eq_left hz2]
      obtain ⟨hk, hzk⟩ := hz2.choose_spec
      refine ⟨hzk, ?_⟩
      obtain ⟨c, hc, hck⟩ := mem_image.1 hk
      have hcE : c ∈ E hz2.choose := by
        rw [← hck]
        exact (hkOf c hc).2
      have hcz : c ≠ z := fun h => hzC (h ▸ hc)
      intro w hw
      rcases two_elems (hE2 _) hcE hzk hcz hw with h | h
      · rw [h]
        exact mem_insert_of_mem hc
      · rw [h]
        exact mem_insert_self _ _
  refine ⟨T, Cs, ST, jT, jc, ?_, ?_, ?_, rfl, hjT, hjc⟩
  · rw [card_sdiff_of_subset hTQ, hTcard, hQ]
    omega
  · rw [card_sdiff_of_subset hCsT, hTcard]
    omega
  · calc ST.card ≤ (U.image jc).card + K2.card := card_union_le _ _
      _ ≤ U.card + K2.card := by
          have := card_image_le (s := U) (f := jc)
          omega
      _ ≤ s - 1 := by
          rw [hUcard, hK2card]
          omega

end Combinatorics

section Main

variable {C ι : Type*} [DecidableEq C] [Fintype ι] [DecidableEq ι]

/-- 第 5 节：`ι` 为第 3 节染好的组，`E i` 为组 `i` 上出现的非零色，`Q` 为非零色。
若 `J` 的每个匹配至多 `s - 2` 条边，则 Bob 在第一类块（位置为 `(S, j)`，`|S| ≤ s - 1`，
`j < h`）中先走必胜。 -/
theorem typeI_bob_wins (s h : ℕ) (hs : 11 ≤ s) (hh : 2 * (2 * s + 1) < h) (Q : Finset C)
    (hQ : Q.card = 2 * s + 1) (E : ι → Finset C) (hEQ : ∀ i, E i ⊆ Q)
    (hE2 : ∀ i, (E i).card ≤ 2) (hcov : ∀ c ∈ Q, ∃ i, c ∈ E i)
    (hmatch : ∀ K : Finset ι, (∀ i ∈ K, (E i).card = 2) →
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (E i) (E j)) → K.card ≤ s - 2) :
    BWin (V := ({S : Finset ι // S.card ≤ s - 1} × Fin h) × Bool)
      (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) (fun a => Q \ a.1.1.1.biUnion E)
      (fun _ => none) true := by
  obtain ⟨T, Cs, ST, jT, jc, hO, hTC, hST, hSTE, hjT, hjc⟩ :=
    exists_setup s hs Q hQ E hEQ hE2 hcov hmatch
  have hsup : ∀ S : Finset ι, S.card ≤ s - 1 →
      ∀ B : Finset ({S : Finset ι // S.card ≤ s - 1} × Fin h), B.card ≤ 2 * (2 * s + 1) →
      ∃ x ∉ B, (fun x : {S : Finset ι // S.card ≤ s - 1} × Fin h => x.1.1.biUnion E) x =
        S.biUnion E := by
    intro S hS B hB
    have hlt : B.card < ((univ : Finset (Fin h)).image
        fun k => ((⟨S, hS⟩ : {S : Finset ι // S.card ≤ s - 1}), k)).card := by
      rw [card_image_of_injective _ (fun a b hab => by simpa using hab), card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨x, hx, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    exact ⟨_, hxB, rfl⟩
  let D : Setup C ι ({S : Finset ι // S.card ≤ s - 1} × Fin h) :=
    { s := s, Q := Q, T := T, Cs := Cs, E := E, F := fun x => x.1.1.biUnion E, ST := ST,
      jT := jT, jc := jc, hQ := hQ, hO := hO, hTC := hTC, hST := hST, hSTE := hSTE,
      hjT := hjT, hjc := hjc, hsupply := hsup }
  exact bob_wins D

end Main

end GameColor.Sec5
