module

public import GNW.DiscBridgeBase

@[expose] public section

/-!
# 边集接线 → 路族接线

`K.IsLinkage P F` 中，每个端点 `t i` 所在的分支是一条简单路（各点度至多二、端点度一）。
取 `t i` 所在分支的半边集 `compDarts K F i`，在其中选一条从 `t i` 到 `t (π i)` 的无重复顶点表
（`i ≤ π i` 时正向选，否则取配对一端所选的反向），得到 PGraph 盘上的路族接线 `linkageOf hc hF`。
所选的路只依赖于该分支的半边集与配对（`Bridge.lpath_congr`），推论 3 用它保证段外的路不变。

不交：路 `i` 的点集对 `F` 的半边封闭（路上每点在 `F` 中的度不超过它在路上的邻点数），
另一条路若碰到它就整条落在其中，于是端点 `t j` 是路 `i` 的首或末，`j = i` 或 `j = π i`。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace Bridge

variable (M) in
/-- 半边集 `C` 给出的相邻关系。 -/
def RelOf (C : Finset D) (v w : M.Vertex) : Prop := ∃ d ∈ C, M.vert d = v ∧ M.head d = w

omit [Fintype D] [DecidableEq D] in
theorem relOf_mono {C C' : Finset D} (h : C ⊆ C') {v w : M.Vertex} (hr : RelOf M C v w) :
    RelOf M C' v w := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  exact ⟨d, h hd, h1, h2⟩

omit [Fintype D] [DecidableEq D] in
theorem relOf_symm {C : Finset D} (hC : ∀ d ∈ C, M.α d ∈ C) {v w : M.Vertex}
    (hr : RelOf M C v w) : RelOf M C w v := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  exact ⟨M.α d, hC d hd, by rw [vert_α, h2], by rw [head_α, h1]⟩

variable (M) in
/-- `l` 是只用 `C` 中半边、从 `x` 到 `y` 的无重复顶点表。 -/
def PathIn (C : Finset D) (l : List M.Vertex) (x y : M.Vertex) : Prop :=
  l.IsChain (RelOf M C) ∧ l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y

omit [Fintype D] [DecidableEq D] in
theorem PathIn.reverse {C : Finset D} (hC : ∀ d ∈ C, M.α d ∈ C) {l : List M.Vertex}
    {x y : M.Vertex} (h : PathIn M C l x y) : PathIn M C l.reverse y x :=
  ⟨List.isChain_reverse.2 (h.1.imp fun _ _ hab => relOf_symm hC hab), List.nodup_reverse.2 h.2.1,
    by rw [List.head?_reverse, h.2.2.2], by rw [List.getLast?_reverse, h.2.2.1]⟩

omit [Fintype D] [DecidableEq D] in
/-- 由可达得到无重复的顶点表。 -/
theorem exists_pathIn {C : Finset D} {x y : M.Vertex}
    (h : Relation.ReflTransGen (RelOf M C) x y) : ∃ l, PathIn M C l x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[y], List.isChain_singleton _, List.nodup_singleton _, rfl, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hc, hnd, hh, hl⟩ := ih
    by_cases hal : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
      refine ⟨a :: l₂, hc.infix (List.suffix_append _ _).isInfix,
        hnd.sublist (List.suffix_append _ _).sublist, rfl, ?_⟩
      rw [← hl, List.getLast?_append]
      cases h' : (a :: l₂).getLast? with
      | none => simp at h'
      | some z => rfl
    · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
      refine ⟨a :: c :: t, List.isChain_cons_cons.2 ⟨hac, hc⟩, List.nodup_cons.2 ⟨hal, hnd⟩, rfl, ?_⟩
      rw [List.getLast?_cons_cons]
      exact hl

/-- 链上的点或是首项，或是某一步的终点。 -/
theorem mem_cases {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R → ∀ {x : α},
    x ∈ l → l.head? = some x ∨ ∃ a, R a x
  | [], _, _, hx => by simp at hx
  | [a], _, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact Or.inl rfl
  | a :: b :: l, hl, x, hx => by
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    · rcases mem_cases hl.2 hx with h | h
      · simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨a, hl.1⟩
      · exact Or.inr h

/-- 端点 `t i` 所在分支的半边。 -/
noncomputable def compDarts (K : Disc M) (F : Finset D) (i : Fin K.n) : Finset D :=
  F.filter fun d => M.FReach F (K.t i) (M.vert d)

variable {K : Disc M} {F : Finset D}

theorem compDarts_sub {i : Fin K.n} : compDarts K F i ⊆ F := Finset.filter_subset _ _

theorem compDarts_α (hF : ∀ d ∈ F, M.α d ∈ F) {i : Fin K.n} :
    ∀ d ∈ compDarts K F i, M.α d ∈ compDarts K F i := by
  intro d hd
  rw [compDarts, Finset.mem_filter] at hd ⊢
  exact ⟨hF d hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩

theorem reach_compDarts {i : Fin K.n} {y : M.Vertex} (h : M.FReach F (K.t i) y) :
    Relation.ReflTransGen (RelOf M (compDarts K F i)) (K.t i) y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨d, hd, h1, h2⟩ := hbc
    refine ih.tail ⟨d, Finset.mem_filter.2 ⟨hd, ?_⟩, h1, h2⟩
    rw [h1]
    exact hb

theorem compDarts_π {P : Pairing K.n} (hF : K.IsLinkage P F) (i : Fin K.n) :
    compDarts K F (P.π i) = compDarts K F i := by
  ext d
  simp only [compDarts, Finset.mem_filter]
  have h1 := hF.conn i
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨hd, h1.trans h⟩
  · rintro ⟨hd, h⟩
    exact ⟨hd, (freach_symm hF.α_mem h1).trans h⟩

variable (M) in
/-- 在 `C` 中选一条从 `x` 到 `y` 的无重复顶点表（没有时取 `[x]`）。 -/
noncomputable def pathOf (C : Finset D) (x y : M.Vertex) : List M.Vertex :=
  if h : ∃ l, PathIn M C l x y then h.choose else [x]

omit [Fintype D] [DecidableEq D] in
theorem pathOf_spec {C : Finset D} {x y : M.Vertex} (h : ∃ l, PathIn M C l x y) :
    PathIn M C (pathOf M C x y) x y := by
  unfold pathOf
  rw [dif_pos h]
  exact h.choose_spec

variable (K) in
/-- 第 `i` 条路。 -/
noncomputable def lpath (P : Pairing K.n) (F : Finset D) (i : Fin K.n) : List M.Vertex :=
  if i ≤ P.π i then pathOf M (compDarts K F i) (K.t i) (K.t (P.π i))
  else (pathOf M (compDarts K F i) (K.t (P.π i)) (K.t i)).reverse

variable {P : Pairing K.n}

theorem lpath_spec (hF : K.IsLinkage P F) (i : Fin K.n) :
    PathIn M (compDarts K F i) (lpath K P F i) (K.t i) (K.t (P.π i)) := by
  have hα := compDarts_α (K := K) (i := i) hF.α_mem
  have hex : ∃ l, PathIn M (compDarts K F i) l (K.t i) (K.t (P.π i)) :=
    exists_pathIn (reach_compDarts (hF.conn i))
  unfold lpath
  split_ifs with h
  · exact pathOf_spec hex
  · obtain ⟨l, hl⟩ := hex
    exact (pathOf_spec ⟨l.reverse, hl.reverse hα⟩).reverse hα

theorem lpath_chainF (hF : K.IsLinkage P F) (i : Fin K.n) :
    (lpath K P F i).IsChain (RelOf M F) :=
  (lpath_spec hF i).1.imp fun _ _ h => relOf_mono compDarts_sub h

theorem lpath_symm (hF : K.IsLinkage P F) (i : Fin K.n) :
    lpath K P F (P.π i) = (lpath K P F i).reverse := by
  have hπ := compDarts_π hF i
  have hinv := P.invol i
  rcases lt_trichotomy i (P.π i) with h | h | h
  · have h1 : ¬ P.π i ≤ P.π (P.π i) := by rw [hinv]; exact not_le.2 h
    have h2 : i ≤ P.π i := h.le
    unfold lpath
    rw [if_neg h1, if_pos h2, hπ, hinv]
  · have hs := lpath_spec hF i
    rw [← h] at hs ⊢
    rw [PathList.eq_singleton hs.2.1 hs.2.2.1 hs.2.2.2]
    rfl
  · have h1 : P.π i ≤ P.π (P.π i) := by rw [hinv]; exact h.le
    have h2 : ¬ i ≤ P.π i := not_le.2 h
    unfold lpath
    rw [if_pos h1, if_neg h2, hπ, hinv, List.reverse_reverse]

theorem lpath_avoid (hF : K.IsLinkage P F) (i : Fin K.n) : K.ω ∉ lpath K P F i := by
  intro hω
  obtain ⟨hc, -, hh, -⟩ := lpath_spec hF i
  rcases mem_cases hc hω with h | ⟨a, d, hd, -, h2⟩
  · rw [hh] at h
    exact t_ne_ω K i (Option.some.inj h)
  · exact hF.avoid (M.α d) (hF.α_mem d (compDarts_sub hd)) h2

omit [Fintype D] [DecidableEq D] in
theorem relF_of_nbr (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex} (hl : l.IsChain (RelOf M F))
    {x w : M.Vertex} (hw : w ∈ PathList.nbr l x) : RelOf M F x w := by
  rcases PathList.usesEdge_rel hl (PathList.mem_nbr.1 hw) with h | h
  · exact h
  · exact relOf_symm hFα h

theorem darts_nbr_sub (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) (x : M.Vertex) :
    (Finset.univ.filter fun d => M.vert d = x ∧ M.head d ∈ PathList.nbr l x) ⊆
      F.filter (fun d => M.vert d = x) := by
  intro d hd
  rw [Finset.mem_filter] at hd
  obtain ⟨d', hd', h1, h2⟩ := relF_of_nbr hFα hl hd.2.2
  have : d = d' := K.noMulti d d' (hd.2.1.trans h1.symm) h2.symm
  subst this
  exact Finset.mem_filter.2 ⟨hd', hd.2.1⟩

theorem card_nbr_le_deg (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) (x : M.Vertex) :
    (PathList.nbr l x).card ≤ M.degIn F x := by
  rw [← card_darts_to K (PathList.nbr l x) (fun w hw => by
    obtain ⟨d, -, h1, h2⟩ := relF_of_nbr hFα hl hw
    exact ⟨d, h1, h2⟩)]
  exact Finset.card_le_card (darts_nbr_sub K hFα hl x)

theorem head_mem_nbr (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) {x : M.Vertex} (hle : M.degIn F x ≤ (PathList.nbr l x).card)
    {d : D} (hd : d ∈ F) (hdx : M.vert d = x) : M.head d ∈ PathList.nbr l x := by
  have hsub := darts_nbr_sub K hFα hl x
  have hcard := card_darts_to K (PathList.nbr l x) (fun w hw => by
    obtain ⟨d, -, h1, h2⟩ := relF_of_nbr hFα hl hw
    exact ⟨d, h1, h2⟩)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
  have hmem : d ∈ F.filter (fun d => M.vert d = x) := Finset.mem_filter.2 ⟨hd, hdx⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.1 hmem).2.2

theorem deg_le_card_nbr (hF : K.IsLinkage P F) (i : Fin K.n) {x : M.Vertex}
    (hx : x ∈ lpath K P F i) : M.degIn F x ≤ (PathList.nbr (lpath K P F i) x).card := by
  obtain ⟨-, hnd, hh, hl⟩ := lpath_spec hF i
  rw [PathList.card_nbr hnd hx, hh, hl]
  by_cases h1 : K.t i = x
  · subst h1
    rw [hF.deg_t i]
    by_cases hπ : P.π i = i
    · simp [hπ]
    · have : K.t (P.π i) ≠ K.t i := fun h => hπ (t_inj K h)
      simp [hπ, this]
  · by_cases h2 : K.t (P.π i) = x
    · subst h2
      rw [hF.deg_t (P.π i), P.invol i]
      have : ¬ i = P.π i := fun h => h1 (by rw [← h])
      simp [this, h1]
    · simp only [Option.some.injEq, h1, h2, if_false]
      exact hF.deg_le x

theorem lpath_closed (hF : K.IsLinkage P F) (i : Fin K.n) {x : M.Vertex}
    (hx : x ∈ lpath K P F i) {d : D} (hd : d ∈ F) (hdx : M.vert d = x) :
    M.head d ∈ lpath K P F i :=
  (PathList.mem_nbr.1 (head_mem_nbr K hF.α_mem (lpath_chainF hF i) (deg_le_card_nbr hF i hx) hd
    hdx)).mem_right

theorem lpath_disj (hF : K.IsLinkage P F) (i j : Fin K.n) (hji : j ≠ i) (hjπ : j ≠ P.π i) :
    List.Disjoint (lpath K P F i) (lpath K P F j) := by
  intro x hxi hxj
  have hA : ∀ {a b : M.Vertex}, a ∈ {z | z ∈ lpath K P F i} → RelOf M F a b →
      b ∈ {z | z ∈ lpath K P F i} := by
    intro a b ha hab
    obtain ⟨d, hd, h1, h2⟩ := hab
    rw [← h2]
    exact lpath_closed hF i ha hd h1
  have hall := PathList.mem_of_closed (relOf_symm hF.α_mem) hA (lpath_chainF hF j) hxj hxi
  have hsj := lpath_spec hF j
  have htj : K.t j ∈ lpath K P F i :=
    hall _ (List.mem_of_mem_head? (by rw [hsj.2.2.1]; rfl))
  have hsi := lpath_spec hF i
  have hle := card_nbr_le_deg K hF.α_mem (lpath_chainF hF i) (K.t j)
  rw [hF.deg_t j, PathList.card_nbr hsi.2.1 htj, hsi.2.2.1, hsi.2.2.2] at hle
  have h1 : K.t i ≠ K.t j := fun h => hji (t_inj K h).symm
  have h2 : K.t (P.π i) ≠ K.t j := fun h => hjπ (t_inj K h).symm
  simp only [Option.some.injEq, h1, h2, if_false] at hle
  split_ifs at hle <;> omega

/-- 所选的路只依赖于配对与所在分支的半边集。 -/
theorem lpath_congr {P P' : Pairing K.n} {F F' : Finset D} {i : Fin K.n}
    (hπ : P.π i = P'.π i)
    (hC : ∀ d, (d ∈ F ∧ M.FReach F (K.t i) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t i) (M.vert d))) :
    lpath K P F i = lpath K P' F' i := by
  have : compDarts K F i = compDarts K F' i := by
    ext d
    simp only [compDarts, Finset.mem_filter]
    exact hC d
  unfold lpath
  rw [hπ, this]

end Bridge

variable {K : Disc M} {PD : PDisc M.Vertex K.n}

/-- 边集接线给出的路族接线。 -/
noncomputable def linkageOf (hc : K.Compat PD) {P : Pairing K.n} {F : Finset D}
    (hF : K.IsLinkage P F) : PD.Linkage P where
  path := Bridge.lpath K P F
  isPath i := by
    obtain ⟨hch, hnd, hh, hl⟩ := Bridge.lpath_spec hF i
    simp only [hc.t_eq]
    refine ⟨⟨?_, hch.imp fun a b h => ?_, hnd, fun x _ => hc.mem x⟩, hh, hl⟩
    · intro h
      rw [h] at hh
      simp at hh
    · obtain ⟨d, -, h1, h2⟩ := h
      exact (hc.adj a b).2 ⟨d, h1, h2⟩
  symm i := Bridge.lpath_symm hF i
  avoid i := by
    rw [hc.ω_eq]
    exact Bridge.lpath_avoid hF i
  disj i j h1 h2 := Bridge.lpath_disj hF i j h1 h2

theorem linkageOf_path (hc : K.Compat PD) {P : Pairing K.n} {F : Finset D}
    (hF : K.IsLinkage P F) (i : Fin K.n) : (linkageOf hc hF).path i = Bridge.lpath K P F i := rfl

end Disc

end GNW
