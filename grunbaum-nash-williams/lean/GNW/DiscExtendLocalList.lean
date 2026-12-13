module

public import GNW.DiscExtendBasic

@[expose] public section

/-!
# 2.2 局部问题的通用工具（与 `ExtData` 无关）

* 无重复表中相邻两项的唯一性、表的拼接处的相邻两项、首末项不在中间；
* 只有两个邻点处的旋转 `rot_deg2`；沿一张表走面 `dartOnFace_walk`；
* 内点度二的链迫使从链首出发的路走完整条链 `prefix_of_deg2`；
* 面与 `Merged` 的小工具；
* 局部图 `lsd`：`U'` 上的诱导边，加上链 `c` 上相邻两项的边。
-/

open Classical

namespace GNW

namespace ELoc

variable {V : Type*}

/-- 长 2 的连续子表落在 `x :: y :: l` 中：是开头两项，或落在 `y :: l` 中。 -/
lemma lst_pair_cons_cons {a b x y : V} {l : List V} :
    [a, b] <:+: x :: y :: l ↔ (a = x ∧ b = y) ∨ [a, b] <:+: y :: l := by
  rw [List.infix_cons_iff]
  simp [List.cons_prefix_cons]

lemma lst_not_pair_singleton {a b x : V} : ¬ [a, b] <:+: [x] := by
  intro h; simpa using h.length_le

/-- `[a, b]` 落在 `x :: l` 中时，`b` 在 `l` 中。 -/
lemma lst_mem_tail_of_pair {a b x : V} {l : List V} (h : [a, b] <:+: x :: l) : b ∈ l := by
  rcases List.infix_cons_iff.1 h with h | h
  · rw [List.cons_prefix_cons] at h
    exact h.2.subset (by simp)
  · exact h.subset (by simp)

lemma lst_pair_reverse {l : List V} {x y : V} (h : [x, y] <:+: l) : [y, x] <:+: l.reverse := by
  rw [show [y, x] = [x, y].reverse by simp, List.reverse_infix]; exact h

/-- 无重复表中 `a` 的后一项唯一。 -/
lemma pair_unique_right {l : List V} (hl : l.Nodup) {a b c : V} (h1 : [a, b] <:+: l)
    (h2 : [a, c] <:+: l) : b = c := by
  induction l with
  | nil => simp at h1
  | cons x t ih =>
    cases t with
    | nil => exact absurd h1 lst_not_pair_singleton
    | cons y t =>
      have hx : x ∉ y :: t := (List.nodup_cons.1 hl).1
      have ht : (y :: t).Nodup := (List.nodup_cons.1 hl).2
      rcases lst_pair_cons_cons.1 h1 with ⟨e1, e2⟩ | h1
      · rcases lst_pair_cons_cons.1 h2 with ⟨-, e3⟩ | h2
        · rw [e2, e3]
        · exact absurd (e1 ▸ h2.subset (by simp)) hx
      · rcases lst_pair_cons_cons.1 h2 with ⟨e1, -⟩ | h2
        · exact absurd (e1 ▸ h1.subset (by simp)) hx
        · exact ih ht h1 h2

/-- 无重复表中 `a` 的前一项唯一。 -/
lemma pair_unique_left {l : List V} (hl : l.Nodup) {a b c : V} (h1 : [b, a] <:+: l)
    (h2 : [c, a] <:+: l) : b = c :=
  pair_unique_right (List.nodup_reverse.2 hl) (lst_pair_reverse h1) (lst_pair_reverse h2)

/-- 拼接处的相邻两项。 -/
lemma pair_infix_append {l₁ l₂ : List V} {a b : V} (ha : l₁.getLast? = some a)
    (hb : l₂.head? = some b) : [a, b] <:+: l₁ ++ l₂ := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 ha
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hb
  exact ⟨s, t, by simp⟩

/-- 表中第 `i`、`i+1` 项相邻。 -/
lemma pair_infix_getElem (l : List V) (i : ℕ) (hi : i + 1 < l.length) :
    [l[i], l[i + 1]] <:+: l := by
  induction i generalizing l with
  | zero =>
    match l, hi with
    | [], hi => simp at hi
    | [_], hi => simp at hi
    | x :: y :: t, _ => exact ⟨[], t, by simp⟩
  | succ i ih =>
    match l, hi with
    | [], hi => simp at hi
    | x :: t, hi =>
      have h := ih t (by simp only [List.length_cons] at hi; omega)
      simpa using h.trans (List.suffix_cons x t).isInfix

/-- 无重复表的首项没有前一项。 -/
lemma infix_ne_head {l : List V} (hl : l.Nodup) {x y r : V} (h : [x, y] <:+: l)
    (hr : l.head? = some r) : y ≠ r := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hr
  intro e
  exact (List.nodup_cons.1 hl).1 (e ▸ lst_mem_tail_of_pair h)

/-- 无重复表的末项没有后一项。 -/
lemma infix_ne_last {l : List V} (hl : l.Nodup) {y z e : V} (h : [y, z] <:+: l)
    (he : l.getLast? = some e) : y ≠ e :=
  infix_ne_head (List.nodup_reverse.2 hl) (lst_pair_reverse h) (by rw [List.head?_reverse]; exact he)

/-- 三项 `[x, y, z]` 在无重复表中时，表中与 `y` 相邻的只有 `x`、`z`。 -/
lemma usesEdge_mid {l : List V} (hl : l.Nodup) {x y z w : V} (h : [x, y, z] <:+: l)
    (hw : UsesEdge l y w) : w = x ∨ w = z := by
  have hxy : [x, y] <:+: l := (show [x, y] <:+: [x, y, z] from ⟨[], [z], rfl⟩).trans h
  have hyz : [y, z] <:+: l := (show [y, z] <:+: [x, y, z] from ⟨[x], [], rfl⟩).trans h
  rcases hw with hw | hw
  · exact Or.inr (pair_unique_right hl hw hyz)
  · exact Or.inl (pair_unique_left hl hw hxy)

/-- 无重复表以 `r` 开头且经过边 `rb`（`r ≠ b`）时，第二项是 `b`。 -/
lemma head_two_of_usesEdge {l : List V} (hl : l.Nodup) {r b : V} (hr : l.head? = some r)
    (hrb : r ≠ b) (h : UsesEdge l r b) : ∃ l', l = r :: b :: l' := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hr
  have hrt : r ∉ t := (List.nodup_cons.1 hl).1
  rcases h with h | h
  · rcases List.infix_cons_iff.1 h with h | h
    · rw [List.cons_prefix_cons] at h
      obtain ⟨l', hl'⟩ := h.2
      exact ⟨l', by subst hl'; rfl⟩
    · exact absurd (h.subset (by simp)) hrt
  · exact absurd (lst_mem_tail_of_pair h) hrt

variable (G : PGraph V)

/-- `y` 恰有两个邻点 `x ≠ z` 时，`rot y x = z`。 -/
lemma rot_deg2 {x y z : V} (hx : G.adj y x) (hz : G.adj y z) (hxz : x ≠ z)
    (h : ∀ w, G.adj y w → w = x ∨ w = z) : G.rot y x = z := by
  rcases h _ (G.rot_adj hx) with h1 | h1
  · obtain ⟨n, hn⟩ := G.rot_orbit hx hz
    rw [Function.iterate_fixed h1] at hn
    exact absurd hn hxz
  · exact h1

/-- 沿一张表走面：表中每个内点处 `rot y x = z`，则从前两项的半边出发，表中每对相邻项都在这个面上。 -/
lemma dartOnFace_walk : ∀ (d : List V) (a b : V),
    (∀ x y z, [x, y, z] <:+: a :: b :: d → G.rot y x = z) →
    ∀ p q, [p, q] <:+: a :: b :: d → G.DartOnFace a b p q := by
  intro d
  induction d with
  | nil =>
    intro a b _ p q hpq
    rcases lst_pair_cons_cons.1 hpq with ⟨rfl, rfl⟩ | h
    · exact G.dartOnFace_refl _ _
    · exact absurd h lst_not_pair_singleton
  | cons c d ih =>
    intro a b hrot p q hpq
    rcases lst_pair_cons_cons.1 hpq with ⟨rfl, rfl⟩ | h
    · exact G.dartOnFace_refl _ _
    · have hc : G.rot b a = c := hrot a b c ⟨[], d, by simp⟩
      have h1 : G.DartOnFace a b b c := by rw [← hc]; exact G.dartOnFace_one a b
      have h2 := ih b c
        (fun x y z hxyz => hrot x y z (hxyz.trans (List.suffix_cons a _).isInfix)) p q h
      exact G.dartOnFace_trans h1 h2

/-- 链 `a :: b :: c'` 的内点在 `G` 中只与链上前后两点相邻，路 `a :: b :: l'` 的末点不在链上，
则这条路以整条链开头。 -/
lemma prefix_of_deg2 : ∀ (c' l' : List V) (a b : V), (a :: b :: l').Nodup →
    (a :: b :: l').IsChain G.adj →
    (∀ x y z, [x, y, z] <:+: a :: b :: c' → ∀ w, G.adj y w → w = x ∨ w = z) →
    (∀ y, (a :: b :: l').getLast? = some y → y ∉ a :: b :: c') →
    (a :: b :: c') <+: (a :: b :: l') := by
  intro c'
  induction c' with
  | nil =>
    intro l' a b _ _ _ _
    exact ⟨l', rfl⟩
  | cons c c'' ih =>
    intro l' a b hnd hch hdeg hlast
    cases l' with
    | nil =>
      exact absurd (show b ∈ a :: b :: c :: c'' by simp) (hlast b (by simp))
    | cons w l'' =>
      have hbw : G.adj b w := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hch).2).1
      have haw : w ≠ a := by
        intro e
        exact (List.nodup_cons.1 hnd).1 (by rw [← e]; simp)
      have hwc : w = c := by
        rcases hdeg a b c ⟨[], c'', by simp⟩ w hbw with e | e
        · exact absurd e haw
        · exact e
      subst hwc
      have := ih l'' b w (List.nodup_cons.1 hnd).2 (List.isChain_cons_cons.1 hch).2
        (fun x y z hxyz => hdeg x y z (hxyz.trans (List.suffix_cons a _).isInfix))
        (fun y hy hmem => hlast y (by rw [List.getLast?_cons_cons]; exact hy)
          (List.mem_cons_of_mem a hmem))
      exact (List.prefix_cons_inj a).2 this

/-- 后面的半边所在的面上的点也在前面的面上。 -/
lemma onFace_of_dartOnFace {a b c d x : V} (h : G.DartOnFace a b c d) (hx : G.OnFace c d x) :
    G.OnFace a b x := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hx
  refine ⟨n + m, ?_⟩
  show (G.dartSeq a b (n + m)).1 = x
  rw [PGraph.dartSeq_shift, hn]
  exact hm

/-- `Merged` 半边沿面往后走仍是 `Merged`。 -/
lemma merged_of_dartOnFace (SD : G.SubData) {u0 v0 a b c d : V} (h : G.Merged SD u0 v0 a b)
    (h' : G.DartOnFace a b c d) : G.Merged SD u0 v0 c d := by
  obtain ⟨n, hn⟩ := h'
  have key : ∀ k, G.Merged SD u0 v0 (G.dartSeq a b k).1 (G.dartSeq a b k).2 := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact PGraph.Merged.step ih
  have hk := key n
  rw [hn] at hk
  exact hk

/-- `Merged` 半边所在面上的点都是某个 `Merged` 半边之头。 -/
lemma merged_head_of_onFace (SD : G.SubData) {u0 v0 a b x : V} (hab : G.adj a b)
    (h : G.Merged SD u0 v0 a b) (hx : G.OnFace a b x) : ∃ u, G.Merged SD u0 v0 u x := by
  obtain ⟨u, hu⟩ := G.onFace_merged SD hab hx
  exact ⟨u, ExtRot.merged_trans SD h hu⟩

/-- 局部图：`U'` 上的诱导边，加上链 `c` 上相邻两项的边。 -/
noncomputable def lsd (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts)
    (hcv : ∀ x ∈ c, x ∈ G.verts) (hcc : c.IsChain G.adj) : G.SubData where
  W := U' ∪ c.toFinset
  K u v := (G.adj u v ∧ u ∈ U' ∧ v ∈ U') ∨ UsesEdge c u v
  K_symm := by
    rintro u v (⟨h, hu, hv⟩ | h)
    · exact Or.inl ⟨G.adj_symm h, hv, hu⟩
    · exact Or.inr h.symm
  K_adj := by
    rintro u v (⟨h, -, -⟩ | h)
    · exact h
    · rcases h with h | h
      · exact List.isChain_pair.1 (hcc.infix h)
      · exact G.adj_symm (List.isChain_pair.1 (hcc.infix h))
  K_mem := by
    rintro u v (⟨-, hu, -⟩ | h)
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 h.mem_left)
  W_sub := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hU hx
    · exact hcv x (List.mem_toFinset.1 hx)

lemma lsd_W (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts) (hcv : ∀ x ∈ c, x ∈ G.verts)
    (hcc : c.IsChain G.adj) : (lsd G U' c hU hcv hcc).W = U' ∪ c.toFinset := rfl

lemma lsd_K (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts) (hcv : ∀ x ∈ c, x ∈ G.verts)
    (hcc : c.IsChain G.adj) {u v : V} :
    (lsd G U' c hU hcv hcc).K u v ↔ (G.adj u v ∧ u ∈ U' ∧ v ∈ U') ∨ UsesEdge c u v := Iff.rfl

lemma mem_lsd_W (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts) (hcv : ∀ x ∈ c, x ∈ G.verts)
    (hcc : c.IsChain G.adj) {x : V} : x ∈ (lsd G U' c hU hcv hcc).W ↔ x ∈ U' ∨ x ∈ c := by
  simp [lsd_W]

end ELoc

end GNW
