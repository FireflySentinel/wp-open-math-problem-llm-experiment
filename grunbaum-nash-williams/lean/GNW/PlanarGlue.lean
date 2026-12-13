module

public import GNW.PlanarBasic

@[expose] public section

/-!
# Tutte 集的组合引理（与嵌入无关）

分支、附着点在子图中的计算；Thomas–Yu (2.3) 型拼接；路的拼接；
四连通图中至少 4 点的 Tutte 集是全部顶点。所有者：b 组 G。

另有 Ozeki、Thomas–Yu、Tutte 定理证明里反复用到的组合引理：
* `UsesEdge`：交换端点、反转、拼接、子表；
* 路：反转、子路（infix / take / drop / 在某点切开）、拼接、加首点，点都在 `verts` 中，首尾不同时长度至少 2；
* `ReachIn`：对称、传递、集合单调、端点在集合中、由路得到、由 `ReachIn` 得到简单路；
* `comp`、`att`：成员刻画、分支等价、对 `S` 的单调性、`S` 在分支外增大时不变、绕开附着点走不出分支；
* `Controls`：逐点刻画、对 `X` 单调、并、`X ⊆ S` 时平凡、推出 `IsTutte`；
* `restrict`、`deleteVerts`、`deleteEdge` 中的路与可达。
-/

open Classical

namespace GNW

/-! ## `UsesEdge` -/

section UsesEdge

variable {V : Type*}

lemma usesEdge_comm {l : List V} {a b : V} : UsesEdge l a b ↔ UsesEdge l b a := by
  unfold UsesEdge; exact Or.comm

lemma UsesEdge.symm {l : List V} {a b : V} (h : UsesEdge l a b) : UsesEdge l b a :=
  usesEdge_comm.1 h

lemma UsesEdge.mono {l m : List V} {a b : V} (h : UsesEdge l a b) (hlm : l <:+: m) :
    UsesEdge m a b :=
  h.imp (fun h' => h'.trans hlm) (fun h' => h'.trans hlm)

lemma UsesEdge.append_right {l : List V} {a b : V} (h : UsesEdge l a b) (m : List V) :
    UsesEdge (l ++ m) a b :=
  h.mono (List.prefix_append l m).isInfix

lemma UsesEdge.append_left {l : List V} {a b : V} (h : UsesEdge l a b) (m : List V) :
    UsesEdge (m ++ l) a b :=
  h.mono (List.suffix_append m l).isInfix

lemma usesEdge_reverse {l : List V} {a b : V} : UsesEdge l.reverse a b ↔ UsesEdge l a b := by
  unfold UsesEdge
  have h1 : [a, b] <:+: l.reverse ↔ [b, a] <:+: l := by
    rw [show [a, b] = [b, a].reverse by simp, List.reverse_infix]
  have h2 : [b, a] <:+: l.reverse ↔ [a, b] <:+: l := by
    rw [show [b, a] = [a, b].reverse by simp, List.reverse_infix]
  rw [h1, h2, or_comm]

lemma UsesEdge.reverse {l : List V} {a b : V} (h : UsesEdge l a b) : UsesEdge l.reverse a b :=
  usesEdge_reverse.2 h

/-- 接口处的边：`l₁` 以 `a` 结尾、`l₂` 以 `b` 开头时，`l₁ ++ l₂` 经过边 `ab`。 -/
lemma usesEdge_append_of_getLast_head {l₁ l₂ : List V} {a b : V} (ha : l₁.getLast? = some a)
    (hb : l₂.head? = some b) : UsesEdge (l₁ ++ l₂) a b := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 ha
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hb
  left
  exact ⟨s, t, by simp⟩

lemma UsesEdge.mem_left {l : List V} {a b : V} (h : UsesEdge l a b) : a ∈ l := by
  rcases h with h | h
  · exact h.subset (by simp)
  · exact h.subset (by simp)

lemma UsesEdge.mem_right {l : List V} {a b : V} (h : UsesEdge l a b) : b ∈ l :=
  h.symm.mem_left

end UsesEdge

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 可达 -/

lemma adjIn_symm {A : Set V} {a b : V} (h : P.adjIn A a b) : P.adjIn A b a :=
  ⟨P.adj_symm h.1, h.2.2, h.2.1⟩

lemma reachIn_refl (A : Set V) (u : V) : P.ReachIn A u u := Relation.ReflTransGen.refl

lemma reachIn_of_adjIn {A : Set V} {u v : V} (h : P.adjIn A u v) : P.ReachIn A u v :=
  Relation.ReflTransGen.single h

lemma reachIn_of_adj {A : Set V} {u v : V} (h : P.adj u v) (hu : u ∈ A) (hv : v ∈ A) :
    P.ReachIn A u v :=
  P.reachIn_of_adjIn ⟨h, hu, hv⟩

lemma reachIn_symm {A : Set V} {u v : V} (h : P.ReachIn A u v) : P.ReachIn A v u := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (P.adjIn_symm hbc) ih

lemma reachIn_comm {A : Set V} {u v : V} : P.ReachIn A u v ↔ P.ReachIn A v u :=
  ⟨P.reachIn_symm, P.reachIn_symm⟩

lemma reachIn_trans {A : Set V} {u v w : V} (h₁ : P.ReachIn A u v) (h₂ : P.ReachIn A v w) :
    P.ReachIn A u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- 在更大的集合中仍可达。 -/
lemma reachIn_mono {A B : Set V} (hAB : A ⊆ B) {u v : V} (h : P.ReachIn A u v) :
    P.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hAB hbc.2.1, hAB hbc.2.2⟩

lemma reachIn_mem_left {A : Set V} {u v : V} (h : P.ReachIn A u v) (hne : u ≠ v) :
    u ∈ A ∧ u ∈ P.verts := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact absurd h hne
  · exact ⟨hc.2.1, P.adj_mem hc.1⟩

lemma reachIn_mem_right {A : Set V} {u v : V} (h : P.ReachIn A u v) (hne : u ≠ v) :
    v ∈ A ∧ v ∈ P.verts :=
  P.reachIn_mem_left (P.reachIn_symm h) (Ne.symm hne)

/-- 起点在 `A` 中时，可达的终点也在 `A` 中。 -/
lemma reachIn_mem_of_mem {A : Set V} {u v : V} (h : P.ReachIn A u v) (hu : u ∈ A) : v ∈ A := by
  by_cases huv : u = v
  · exact huv ▸ hu
  · exact (P.reachIn_mem_right h huv).1

/-- 链上的点都在 `A` 中时，链的首尾在 `A` 内可达。 -/
lemma reachIn_of_isChain {A : Set V} :
    ∀ (l : List V) (x : V), (x :: l).IsChain P.adj → (∀ z ∈ x :: l, z ∈ A) →
      ∀ y, (x :: l).getLast? = some y → P.ReachIn A x y
  | [], x, _, _, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy; exact Relation.ReflTransGen.refl
  | b :: t, x, hc, hA, y, hy => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have ih := reachIn_of_isChain t b hc.2 (fun z hz => hA z (List.mem_cons_of_mem _ hz)) y hy
    exact Relation.ReflTransGen.head ⟨hc.1, hA x (by simp), hA b (by simp)⟩ ih

/-! ## 路 -/

section Paths

variable {P}

lemma IsPath.ne_nil {l : List V} (h : P.IsPath l) : l ≠ [] := h.1

lemma IsPath.isChain {l : List V} (h : P.IsPath l) : l.IsChain P.adj := h.2.1

lemma IsPath.nodup {l : List V} (h : P.IsPath l) : l.Nodup := h.2.2.1

lemma IsPath.mem_verts {l : List V} (h : P.IsPath l) {z : V} (hz : z ∈ l) : z ∈ P.verts :=
  h.2.2.2 z hz

lemma IsPath.toFinset_subset {l : List V} (h : P.IsPath l) : l.toFinset ⊆ P.verts :=
  fun _ hz => h.mem_verts (List.mem_toFinset.1 hz)

lemma IsPath.card_toFinset {l : List V} (h : P.IsPath l) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup h.nodup

/-- 路经过的边是图的边。 -/
lemma IsPath.adj_of_usesEdge {l : List V} (h : P.IsPath l) {a b : V} (hab : UsesEdge l a b) :
    P.adj a b := by
  rcases hab with hab | hab
  · exact List.isChain_pair.1 (h.isChain.infix hab)
  · exact P.adj_symm (List.isChain_pair.1 (h.isChain.infix hab))

/-- 子路：路的非空连续子表仍是路。 -/
lemma IsPath.infix {l l' : List V} (h : P.IsPath l) (h' : l' <:+: l) (hne : l' ≠ []) :
    P.IsPath l' :=
  ⟨hne, h.isChain.infix h', h.nodup.sublist h'.sublist, fun _ hx => h.mem_verts (h'.subset hx)⟩

lemma IsPath.take {l : List V} (h : P.IsPath l) {n : ℕ} (hn : 0 < n) : P.IsPath (l.take n) :=
  h.infix (List.take_prefix n l).isInfix (by
    rw [Ne, List.take_eq_nil_iff]; rintro (h0 | h0); · omega
    · exact h.ne_nil h0)

lemma IsPath.drop {l : List V} (h : P.IsPath l) {n : ℕ} (hn : n < l.length) :
    P.IsPath (l.drop n) :=
  h.infix (List.drop_suffix n l).isInfix (by
    rw [Ne, List.drop_eq_nil_iff]; omega)

lemma IsPath.reverse {l : List V} (h : P.IsPath l) : P.IsPath l.reverse :=
  ⟨by simpa using h.ne_nil, List.isChain_reverse.2 (h.isChain.imp fun _ _ hab => P.adj_symm hab),
    List.nodup_reverse.2 h.nodup, fun _ hx => h.mem_verts (List.mem_reverse.1 hx)⟩

lemma IsPathFT.isPath {l : List V} {x y : V} (h : P.IsPathFT l x y) : P.IsPath l := h.1

lemma IsPathFT.head? {l : List V} {x y : V} (h : P.IsPathFT l x y) : l.head? = some x := h.2.1

lemma IsPathFT.getLast? {l : List V} {x y : V} (h : P.IsPathFT l x y) : l.getLast? = some y :=
  h.2.2

lemma IsPathFT.mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) {z : V} (hz : z ∈ l) :
    z ∈ P.verts :=
  h.1.mem_verts hz

lemma IsPathFT.first_mem {l : List V} {x y : V} (h : P.IsPathFT l x y) : x ∈ l :=
  List.mem_of_mem_head? (by rw [h.2.1]; rfl)

lemma IsPathFT.last_mem {l : List V} {x y : V} (h : P.IsPathFT l x y) : y ∈ l :=
  List.mem_of_getLast? h.2.2

lemma IsPathFT.first_mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) : x ∈ P.verts :=
  h.mem_verts h.first_mem

lemma IsPathFT.last_mem_verts {l : List V} {x y : V} (h : P.IsPathFT l x y) : y ∈ P.verts :=
  h.mem_verts h.last_mem

lemma IsPathFT.reverse {l : List V} {x y : V} (h : P.IsPathFT l x y) : P.IsPathFT l.reverse y x :=
  ⟨h.1.reverse, by rw [List.head?_reverse, h.2.2], by rw [List.getLast?_reverse, h.2.1]⟩

lemma isPathFT_singleton {x : V} (hx : x ∈ P.verts) : P.IsPathFT [x] x x :=
  ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton _, List.nodup_singleton _,
    fun z hz => by rw [List.mem_singleton.1 hz]; exact hx⟩, rfl, rfl⟩

/-- 首尾相同的路只有一点。 -/
lemma IsPathFT.eq_singleton {l : List V} {x : V} (h : P.IsPathFT l x x) : l = [x] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases t with
  | nil => rfl
  | cons b t =>
    exfalso
    have hl := h.2.2
    rw [List.getLast?_cons_cons] at hl
    have hx : x ∈ b :: t := List.mem_of_getLast? hl
    exact (List.nodup_cons.1 h.1.nodup).1 hx

/-- 首尾不同的路至少两点。 -/
lemma IsPathFT.two_le_length {l : List V} {x y : V} (h : P.IsPathFT l x y) (hxy : x ≠ y) :
    2 ≤ l.length := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases t with
  | nil =>
    exfalso; have := h.2.2
    simp only [List.getLast?_singleton, Option.some.injEq] at this
    exact hxy this
  | cons b t => simp

lemma IsPathFT.ne_of_two_le_length {l : List V} {x y : V} (h : P.IsPathFT l x y)
    (hl : 2 ≤ l.length) : x ≠ y := by
  rintro rfl; rw [h.eq_singleton] at hl; simp at hl

/-- 在路前面加一个新点。 -/
lemma IsPathFT.cons {l : List V} {x y a : V} (h : P.IsPathFT l x y) (hax : P.adj a x)
    (ha : a ∉ l) : P.IsPathFT (a :: l) a y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  refine ⟨⟨List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨hax, h.1.isChain⟩,
    List.nodup_cons.2 ⟨ha, h.1.nodup⟩, ?_⟩, rfl, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact P.adj_mem hax
    · exact h.mem_verts hz
  · rw [List.getLast?_cons_cons]; exact h.2.2

/-- 在路后面加一个新点。 -/
lemma IsPathFT.concat {l : List V} {x y a : V} (h : P.IsPathFT l x y) (hya : P.adj y a)
    (ha : a ∉ l) : P.IsPathFT (l ++ [a]) x a := by
  have := (h.reverse.cons (P.adj_symm hya) (by simpa using ha)).reverse
  simpa using this

/-- 在路的某点 `a` 处切开：前一段 `x … a`，后一段 `a … y`。 -/
lemma IsPathFT.split {l₁ l₂ : List V} {a x y : V} (h : P.IsPathFT (l₁ ++ a :: l₂) x y) :
    P.IsPathFT (l₁ ++ [a]) x a ∧ P.IsPathFT (a :: l₂) a y := by
  have hpre : l₁ ++ [a] <:+: l₁ ++ a :: l₂ := by
    have : l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ := by simp
    rw [this]; exact (List.prefix_append _ _).isInfix
  have hsuf : a :: l₂ <:+: l₁ ++ a :: l₂ := (List.suffix_append _ _).isInfix
  refine ⟨⟨h.1.infix hpre (by simp), ?_, by simp⟩, ⟨h.1.infix hsuf (by simp), rfl, ?_⟩⟩
  · rw [← h.2.1]; cases l₁ <;> simp
  · rw [← h.2.2, List.getLast?_append]
    cases hl : (a :: l₂).getLast? with
    | none => simp at hl
    | some c => rfl

/-- 路经过点 `a` 时，可在 `a` 处切成 `x … a` 与 `a … y` 两段。 -/
lemma IsPathFT.exists_split {l : List V} {x y a : V} (h : P.IsPathFT l x y) (ha : a ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ P.IsPathFT (l₁ ++ [a]) x a ∧ P.IsPathFT (a :: l₂) a y := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  exact ⟨l₁, l₂, rfl, h.split.1, h.split.2⟩

/-- 路上可达：点都在 `A` 中的路，首尾在 `A` 内可达。 -/
lemma IsPathFT.reachIn {l : List V} {x y : V} {A : Set V} (h : P.IsPathFT l x y)
    (hA : ∀ z ∈ l, z ∈ A) : P.ReachIn A x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  exact P.reachIn_of_isChain t x h.1.isChain hA y h.2.2

end Paths

/-- 路的拼接：`x` 到 `v` 的路与 `v` 到 `y` 的路只在 `v` 相交时，接起来是 `x` 到 `y` 的路。 -/
lemma isPathFT_append {l₁ l₂ : List V} {x v y : V} (h₁ : P.IsPathFT l₁ x v) (h₂ : P.IsPathFT l₂ v y)
    (hdisj : ∀ z, z ∈ l₁ → z ∈ l₂ → z = v) : P.IsPathFT (l₁ ++ l₂.tail) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h₁.2.2
  simp only [List.tail_cons]
  have hvt : v ∉ t := (List.nodup_cons.1 h₂.1.nodup).1
  refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact h₁.1.isChain.append_overlap h₂.1.isChain (List.cons_ne_nil _ _)
  · refine List.Nodup.append h₁.1.nodup (List.nodup_cons.1 h₂.1.nodup).2 ?_
    intro z hz1 hz2
    have := hdisj z hz1 (List.mem_cons_of_mem _ hz2)
    subst this; exact hvt hz2
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h₁.mem_verts hz
    · exact h₂.mem_verts (List.mem_cons_of_mem _ hz)
  · rw [List.head?_append, h₁.2.1]; rfl
  · cases t with
    | nil =>
      have := h₂.2.2
      simp only [List.getLast?_singleton, Option.some.injEq] at this
      subst this; simp
    | cons b t =>
      have hy := h₂.2.2
      rw [List.getLast?_cons_cons] at hy
      rw [List.getLast?_append, hy]; rfl

/-- 由可达得到简单路（去掉重复点），路上的点都在 `A` 中。 -/
theorem exists_isPathFT_of_reachIn {A : Set V} {u v : V} (h : P.ReachIn A u v)
    (hu : u ∈ P.verts) (huA : u ∈ A) : ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A := by
  have hv : v ∈ P.verts ∧ v ∈ A := by
    by_cases huv : u = v
    · exact huv ▸ ⟨hu, huA⟩
    · obtain ⟨h1, h2⟩ := P.reachIn_mem_right h huv; exact ⟨h2, h1⟩
  clear hu huA
  unfold ReachIn at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], isPathFT_singleton hv.1, by simpa using hv.2⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hl, hlA⟩ := ih
    by_cases hal : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
      exact ⟨a :: l₂, hl.split.2, fun z hz => hlA z (List.mem_append_right _ hz)⟩
    · refine ⟨a :: l, hl.cons hac.1 hal, ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hac.2.1
      · exact hlA z hz

/-- 连通图中两点间有简单路。 -/
theorem Connected.exists_isPathFT {P : PGraph V} (hc : P.Connected) {u v : V} (hu : u ∈ P.verts)
    (hv : v ∈ P.verts) : ∃ l, P.IsPathFT l u v := by
  obtain ⟨l, hl, -⟩ := P.exists_isPathFT_of_reachIn (hc u hu v hv) hu hu
  exact ⟨l, hl⟩

lemma reachIn_iff_exists_isPathFT {A : Set V} {u v : V} (hu : u ∈ P.verts) (huA : u ∈ A) :
    P.ReachIn A u v ↔ ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A :=
  ⟨fun h => P.exists_isPathFT_of_reachIn h hu huA, fun ⟨_, hl, hA⟩ => hl.reachIn hA⟩

/-! ## 分支与附着点 -/

lemma mem_comp {S : Finset V} {u w : V} :
    w ∈ P.comp S u ↔ w ∈ P.verts \ S ∧ P.ReachIn ↑(P.verts \ S) u w := by
  unfold comp; rw [Finset.mem_filter]

lemma mem_att {S : Finset V} {u p : V} :
    p ∈ P.att S u ↔ p ∈ S ∧ ∃ w ∈ P.comp S u, P.adj w p := by
  unfold att; rw [Finset.mem_filter]

lemma comp_subset (S : Finset V) (u : V) : P.comp S u ⊆ P.verts \ S := Finset.filter_subset _ _

lemma att_subset (S : Finset V) (u : V) : P.att S u ⊆ S := Finset.filter_subset _ _

lemma not_mem_comp_of_mem {S : Finset V} {u w : V} (hw : w ∈ S) : w ∉ P.comp S u :=
  fun h => (Finset.mem_sdiff.1 (P.comp_subset S u h)).2 hw

lemma mem_verts_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : w ∈ P.verts :=
  (Finset.mem_sdiff.1 (P.comp_subset S u hw)).1

lemma not_mem_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : w ∉ S :=
  (Finset.mem_sdiff.1 (P.comp_subset S u hw)).2

lemma mem_comp_self {S : Finset V} {u : V} (hu : u ∈ P.verts \ S) : u ∈ P.comp S u :=
  P.mem_comp.2 ⟨hu, Relation.ReflTransGen.refl⟩

/-- `u` 不在 `G - S` 中时分支为空。 -/
lemma comp_eq_empty {S : Finset V} {u : V} (hu : u ∉ P.verts \ S) : P.comp S u = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hw
  rw [mem_comp] at hw
  have hne : u ≠ w := fun h => hu (h ▸ hw.1)
  exact hu (P.reachIn_mem_left hw.2 hne).1

lemma att_eq_empty {S : Finset V} {u : V} (hu : u ∉ P.verts \ S) : P.att S u = ∅ := by
  ext p; simp [mem_att, P.comp_eq_empty hu]

lemma comp_nonempty_iff {S : Finset V} {u : V} : (P.comp S u).Nonempty ↔ u ∈ P.verts \ S :=
  ⟨fun ⟨_, hw⟩ => by_contra fun hu => by simp [P.comp_eq_empty hu] at hw,
    fun hu => ⟨u, P.mem_comp_self hu⟩⟩

lemma mem_of_mem_comp {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : u ∈ P.verts \ S :=
  P.comp_nonempty_iff.1 ⟨w, hw⟩

lemma comp_eq_of_mem {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) :
    P.comp S w = P.comp S u := by
  rw [mem_comp] at hw
  ext z; simp only [mem_comp]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, P.reachIn_trans hw.2 h⟩
  · rintro ⟨hz, h⟩; exact ⟨hz, P.reachIn_trans (P.reachIn_symm hw.2) h⟩

lemma att_eq_of_mem {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : P.att S w = P.att S u := by
  unfold att; rw [P.comp_eq_of_mem hw]

lemma mem_comp_symm {S : Finset V} {u w : V} (hw : w ∈ P.comp S u) : u ∈ P.comp S w := by
  rw [P.comp_eq_of_mem hw]; exact P.mem_comp_self (P.mem_of_mem_comp hw)

/-- 两个分支或相同或不交。 -/
lemma comp_eq_or_disjoint (S : Finset V) (u w : V) :
    P.comp S u = P.comp S w ∨ Disjoint (P.comp S u) (P.comp S w) := by
  by_cases h : ∃ z, z ∈ P.comp S u ∧ z ∈ P.comp S w
  · obtain ⟨z, hzu, hzw⟩ := h
    left; rw [← P.comp_eq_of_mem hzu, P.comp_eq_of_mem hzw]
  · right; rw [Finset.disjoint_left]; intro z hzu hzw; exact h ⟨z, hzu, hzw⟩

/-- 分支中的点的邻点不在 `S` 中时也在分支中。 -/
lemma mem_comp_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u) (hadj : P.adj w z)
    (hz : z ∉ S) : z ∈ P.comp S u := by
  rw [mem_comp] at hw ⊢
  have hz' : z ∈ P.verts \ S := Finset.mem_sdiff.2 ⟨P.adj_mem' hadj, hz⟩
  exact ⟨hz', hw.2.tail ⟨hadj, hw.1, hz'⟩⟩

/-- 分支中的点在 `S` 中的邻点是附着点。 -/
lemma mem_att_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u) (hadj : P.adj w z)
    (hz : z ∈ S) : z ∈ P.att S u :=
  P.mem_att.2 ⟨hz, w, hw, hadj⟩

lemma mem_comp_or_att_of_adj {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (hadj : P.adj w z) : z ∈ P.comp S u ∨ z ∈ P.att S u := by
  by_cases hz : z ∈ S
  · exact Or.inr (P.mem_att_of_adj hw hadj hz)
  · exact Or.inl (P.mem_comp_of_adj hw hadj hz)

/-- `G - S` 中的可达可以限制在分支内。 -/
lemma reachIn_comp {S : Finset V} {u w : V} (h : P.ReachIn ↑(P.verts \ S) u w) :
    P.ReachIn ↑(P.comp S u) u w := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hb : b ∈ P.comp S u := P.mem_comp.2 ⟨hbc.2.1, hab⟩
    have hc : c ∈ P.comp S u := P.mem_comp.2 ⟨hbc.2.2, hab.tail hbc⟩
    exact ih.tail ⟨hbc.1, hb, hc⟩

/-- 分支是连通的：分支中两点在分支内可达。 -/
lemma reachIn_of_mem_comp {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (hz : z ∈ P.comp S u) : P.ReachIn ↑(P.comp S u) w z := by
  rw [← P.comp_eq_of_mem hw] at hz ⊢
  exact P.reachIn_comp (P.mem_comp.1 hz).2

/-- 从分支出发、绕开附着点走到的点都在分支中（附着点把分支与其余部分分开）。 -/
lemma mem_comp_of_reachIn_compl_att {S : Finset V} {u z : V} (hu : u ∈ P.verts \ S)
    (h : P.ReachIn ↑(P.verts \ P.att S u) u z) : z ∈ P.comp S u := by
  unfold ReachIn at h
  induction h with
  | refl => exact P.mem_comp_self hu
  | @tail b c _ hbc ih =>
    have hc : c ∉ P.att S u := (Finset.mem_sdiff.1 hbc.2.2).2
    rcases P.mem_comp_or_att_of_adj ih hbc.1 with h | h
    · exact h
    · exact absurd h hc

/-- 同上，起点可以是分支中任一点。 -/
lemma mem_comp_of_reachIn_compl_att' {S : Finset V} {u w z : V} (hw : w ∈ P.comp S u)
    (h : P.ReachIn ↑(P.verts \ P.att S u) w z) : z ∈ P.comp S u := by
  rw [← P.att_eq_of_mem hw] at h
  rw [← P.comp_eq_of_mem hw]
  exact P.mem_comp_of_reachIn_compl_att (P.comp_subset S u hw) h

/-! ### 对 `S` 的单调性 -/

/-- `S` 增大时分支变小。 -/
lemma comp_subset_comp {S T : Finset V} (hST : S ⊆ T) (u : V) : P.comp T u ⊆ P.comp S u := by
  intro w hw
  rw [mem_comp] at hw ⊢
  have hsub : P.verts \ T ⊆ P.verts \ S := Finset.sdiff_subset_sdiff (subset_refl _) hST
  exact ⟨hsub hw.1, P.reachIn_mono (Finset.coe_subset.2 hsub) hw.2⟩

/-- `S` 增大到 `T` 时，新分支的附着点或是旧附着点，或是 `T` 中落在旧分支里的点。 -/
lemma att_subset_of_subset {S T : Finset V} (hST : S ⊆ T) (u : V) :
    P.att T u ⊆ P.att S u ∪ (T ∩ P.comp S u) := by
  intro p hp
  obtain ⟨hpT, w, hw, hwp⟩ := P.mem_att.1 hp
  have hwS := P.comp_subset_comp hST u hw
  by_cases hpS : p ∈ S
  · exact Finset.mem_union_left _ (P.mem_att_of_adj hwS hwp hpS)
  · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hpT, P.mem_comp_of_adj hwS hwp hpS⟩)

/-- `S` 在分支外增大时，分支与附着点不变。 -/
lemma comp_att_eq_of_disjoint {S T : Finset V} (hST : S ⊆ T) {u : V}
    (hdisj : ∀ z ∈ T, z ∉ P.comp S u) :
    P.comp T u = P.comp S u ∧ P.att T u = P.att S u := by
  have hcomp : P.comp T u = P.comp S u := by
    refine Finset.Subset.antisymm (P.comp_subset_comp hST u) ?_
    intro w hw
    have hsub : (↑(P.comp S u) : Set V) ⊆ ↑(P.verts \ T) := by
      intro z hz
      exact Finset.mem_sdiff.2 ⟨P.mem_verts_of_mem_comp hz, fun h => hdisj z h hz⟩
    exact P.mem_comp.2 ⟨hsub hw, P.reachIn_mono hsub (P.reachIn_comp (P.mem_comp.1 hw).2)⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, hcomp]
  constructor
  · rintro ⟨hpT, w, hw, hwp⟩
    refine ⟨?_, w, hw, hwp⟩
    by_contra hpS
    exact hdisj p hpT (P.mem_comp_of_adj hw hwp hpS)
  · rintro ⟨hpS, h⟩; exact ⟨hST hpS, h⟩

/-! ### Tutte 集与控制 -/

lemma controls_iff {S : Finset V} {X : Set V} :
    P.Controls S X ↔ ∀ x ∈ X, x ∈ P.verts \ S → (P.att S x).card ≤ 2 := by
  constructor
  · intro h x hx hxS
    exact h x hxS ⟨x, P.mem_comp_self hxS, hx⟩
  · rintro h u - ⟨w, hw, hwX⟩
    rw [← P.att_eq_of_mem hw]
    exact h w hwX (P.comp_subset S u hw)

/-- 控制对 `X` 单调。 -/
lemma Controls.mono {P : PGraph V} {S : Finset V} {X Y : Set V} (h : P.Controls S X)
    (hYX : Y ⊆ X) : P.Controls S Y :=
  fun u hu ⟨w, hw, hwY⟩ => h u hu ⟨w, hw, hYX hwY⟩

lemma controls_union {S : Finset V} {X Y : Set V} :
    P.Controls S (X ∪ Y) ↔ P.Controls S X ∧ P.Controls S Y := by
  refine ⟨fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩, ?_⟩
  rintro ⟨hX, hY⟩ u hu ⟨w, hw, hwXY⟩
  rcases hwXY with hwX | hwY
  · exact hX u hu ⟨w, hw, hwX⟩
  · exact hY u hu ⟨w, hw, hwY⟩

lemma controls_empty (S : Finset V) : P.Controls S ∅ := fun _ _ ⟨_, _, h⟩ => by simp at h

/-- `X` 中不在 `G - S` 的点不需要控制。 -/
lemma controls_of_disjoint {S : Finset V} {X : Set V} (hX : ∀ x ∈ X, x ∉ P.verts \ S) :
    P.Controls S X :=
  fun u _ ⟨w, hw, hwX⟩ => absurd (P.comp_subset S u hw) (hX w hwX)

lemma controls_of_subset {S : Finset V} {X : Set V} (hX : X ⊆ ↑S) : P.Controls S X :=
  P.controls_of_disjoint fun x hx hxS => (Finset.mem_sdiff.1 hxS).2 (hX hx)

lemma controls_inter_iff {S : Finset V} {X : Set V} :
    P.Controls S X ↔ P.Controls S (X ∩ ↑(P.verts \ S)) := by
  constructor
  · intro h; exact h.mono Set.inter_subset_left
  · intro h u hu ⟨w, hw, hwX⟩
    exact h u hu ⟨w, hw, hwX, P.comp_subset S u hw⟩

/-- 控制全部顶点即是 Tutte 集。 -/
lemma isTutte_of_controls {S : Finset V} {X : Set V} (h : P.Controls S X)
    (hX : ↑(P.verts \ S) ⊆ X) : P.IsTutte S :=
  fun u hu => le_trans (h u hu ⟨u, P.mem_comp_self hu, hX hu⟩) (by norm_num)

/-- `IsTutte` 对每个分支只看一个代表点。 -/
lemma isTutte_iff_forall_comp {S : Finset V} :
    P.IsTutte S ↔ ∀ u ∈ P.verts \ S, ∀ w ∈ P.comp S u, (P.att S w).card ≤ 3 := by
  constructor
  · intro h u hu w hw; rw [P.att_eq_of_mem hw]; exact h u hu
  · intro h u hu; exact h u hu u (P.mem_comp_self hu)

/-! ## 子图中的路与可达 -/

lemma reachIn_of_restrict (D : P.SubData) {A : Set V} {u v : V}
    (h : (P.restrict D).ReachIn A u v) : P.ReachIn A u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨D.K_adj hbc.1, hbc.2.1, hbc.2.2⟩

/-- 子图中的路：点在 `W` 中、经过的边都在 `K` 中的原图路。 -/
lemma restrict_isPath_iff (D : P.SubData) {l : List V} :
    (P.restrict D).IsPath l ↔ P.IsPath l ∧ (∀ x ∈ l, x ∈ D.W) ∧ ∀ a b, [a, b] <:+: l → D.K a b := by
  constructor
  · rintro ⟨hne, hc, hnd, hW⟩
    exact ⟨⟨hne, hc.imp fun _ _ h => D.K_adj h, hnd, fun x hx => D.W_sub (hW x hx)⟩, hW,
      fun a b hab => List.isChain_pair.1 (hc.infix hab)⟩
  · rintro ⟨⟨hne, -, hnd, -⟩, hW, hK⟩
    exact ⟨hne, (List.isChain_isInfix l).imp fun a b h => hK a b h, hnd, hW⟩

lemma IsPath.of_restrict {P : PGraph V} {D : P.SubData} {l : List V}
    (h : (P.restrict D).IsPath l) : P.IsPath l :=
  ((P.restrict_isPath_iff D).1 h).1

lemma IsPathFT.of_restrict {P : PGraph V} {D : P.SubData} {l : List V} {x y : V}
    (h : (P.restrict D).IsPathFT l x y) : P.IsPathFT l x y :=
  ⟨IsPath.of_restrict h.1, h.2.1, h.2.2⟩

@[simp] lemma deleteVerts_verts (Z : Finset V) : (P.deleteVerts Z).verts = P.verts \ Z := rfl

lemma deleteVerts_adj (Z : Finset V) {a b : V} :
    (P.deleteVerts Z).adj a b ↔ P.adj a b ∧ a ∉ Z ∧ b ∉ Z := Iff.rfl

lemma deleteVerts_adjIn (Z : Finset V) (A : Set V) {a b : V} :
    (P.deleteVerts Z).adjIn A a b ↔ P.adjIn (A \ ↑Z) a b := by
  unfold adjIn
  rw [deleteVerts_adj]
  simp only [Set.mem_sdiff, Finset.mem_coe]
  tauto

lemma deleteVerts_reachIn (Z : Finset V) (A : Set V) :
    (P.deleteVerts Z).ReachIn A = P.ReachIn (A \ ↑Z) := by
  unfold ReachIn
  congr 1
  ext a b
  exact P.deleteVerts_adjIn Z A

/-- 删点后连通 ⟺ 原图在剩下的点内两两可达。 -/
lemma deleteVerts_connected_iff (Z : Finset V) :
    (P.deleteVerts Z).Connected ↔
      ∀ u ∈ P.verts \ Z, ∀ v ∈ P.verts \ Z, P.ReachIn ↑(P.verts \ Z) u v := by
  unfold Connected
  rw [deleteVerts_verts, deleteVerts_reachIn]
  have : (↑(P.verts \ Z) : Set V) \ ↑Z = ↑(P.verts \ Z) := by
    ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]; tauto
  rw [this]

/-- 删点后的路就是原图中避开删去点的路。 -/
lemma deleteVerts_isPath_iff (Z : Finset V) {l : List V} :
    (P.deleteVerts Z).IsPath l ↔ P.IsPath l ∧ ∀ x ∈ l, x ∉ Z := by
  unfold deleteVerts
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨hp, hW, -⟩
    exact ⟨hp, fun x hx => (Finset.mem_sdiff.1 (hW x hx)).2⟩
  · rintro ⟨hp, hZ⟩
    refine ⟨hp, fun x hx => Finset.mem_sdiff.2 ⟨hp.mem_verts hx, hZ x hx⟩, ?_⟩
    intro a b hab
    exact ⟨List.isChain_pair.1 (hp.isChain.infix hab), hZ a (hab.subset (by simp)),
      hZ b (hab.subset (by simp))⟩

lemma deleteVerts_isPathFT_iff (Z : Finset V) {l : List V} {x y : V} :
    (P.deleteVerts Z).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ∀ z ∈ l, z ∉ Z := by
  unfold IsPathFT
  rw [deleteVerts_isPath_iff]
  tauto

/-- 删边后的路就是原图中不经过该边的路。 -/
lemma deleteEdge_isPath_iff (a b : V) {l : List V} :
    (P.deleteEdge a b).IsPath l ↔ P.IsPath l ∧ ¬ UsesEdge l a b := by
  unfold deleteEdge
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨hp, -, hK⟩
    refine ⟨hp, ?_⟩
    rintro (h | h)
    · exact (hK a b h).2 (Or.inl ⟨rfl, rfl⟩)
    · exact (hK b a h).2 (Or.inr ⟨rfl, rfl⟩)
  · rintro ⟨hp, hU⟩
    refine ⟨hp, fun x hx => hp.mem_verts hx, ?_⟩
    intro x y hxy
    refine ⟨List.isChain_pair.1 (hp.isChain.infix hxy), ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hU (Or.inl hxy)
    · exact hU (Or.inr hxy)

lemma deleteEdge_isPathFT_iff (a b : V) {l : List V} {x y : V} :
    (P.deleteEdge a b).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ¬ UsesEdge l a b := by
  unfold IsPathFT
  rw [deleteEdge_isPath_iff]
  tauto

/-! ## 拼接 -/

/-- 拼接（Thomas–Yu (2.3) 的实质）：子图 `D` 只经边界 `X` 与其余部分相接（`W` 中不在 `X` 的点的边都保留），
`X ⊆ S` 时，`W \ S` 中点的分支与附着点在原图与子图中相同。 -/
theorem comp_att_restrict (D : P.SubData) (X : Finset V) (hX : X ⊆ D.W)
    (hbd : ∀ {a b}, P.adj a b → a ∈ D.W → a ∉ X → D.K a b)
    {S : Finset V} (hXS : X ⊆ S) {u : V} (hu : u ∈ D.W \ S) :
    P.comp S u = (P.restrict D).comp (S ∩ D.W) u ∧ P.att S u = (P.restrict D).att (S ∩ D.W) u := by
  have hQv : (P.restrict D).verts \ (S ∩ D.W) = D.W \ S := by
    ext x; simp only [restrict_verts, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have fwd : ∀ w, P.ReachIn ↑(P.verts \ S) u w →
      w ∈ D.W ∧ (P.restrict D).ReachIn ↑(D.W \ S) u w := by
    intro w h
    unfold ReachIn at h
    induction h with
    | refl => exact ⟨(Finset.mem_sdiff.1 hu).1, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
      have hK : D.K b c := hbd hbc.1 hb (fun h => hbS (hXS h))
      have hc : c ∈ D.W := D.K_mem (D.K_symm hK)
      exact ⟨hc, Relation.ReflTransGen.tail ih
        ⟨hK, Finset.mem_sdiff.2 ⟨hb, hbS⟩, Finset.mem_sdiff.2 ⟨hc, hcS⟩⟩⟩
  have bwd : ∀ w, (P.restrict D).ReachIn ↑(D.W \ S) u w → P.ReachIn ↑(P.verts \ S) u w := by
    intro w h
    have hsub : (↑(D.W \ S) : Set V) ⊆ ↑(P.verts \ S) :=
      Finset.coe_subset.2 (Finset.sdiff_subset_sdiff D.W_sub (subset_refl _))
    exact P.reachIn_mono hsub (P.reachIn_of_restrict D h)
  have hcomp : P.comp S u = (P.restrict D).comp (S ∩ D.W) u := by
    ext w
    rw [mem_comp, mem_comp, hQv]
    constructor
    · rintro ⟨hw, h⟩
      obtain ⟨hwW, h'⟩ := fwd w h
      exact ⟨Finset.mem_sdiff.2 ⟨hwW, (Finset.mem_sdiff.1 hw).2⟩, h'⟩
    · rintro ⟨hw, h⟩
      exact ⟨Finset.mem_sdiff.2 ⟨D.W_sub (Finset.mem_sdiff.1 hw).1, (Finset.mem_sdiff.1 hw).2⟩,
        bwd w h⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, ← hcomp]
  simp only [restrict_adj, Finset.mem_inter]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    have hwW : w ∈ D.W := (fwd w (P.mem_comp.1 hw).2).1
    have hwS : w ∉ S := P.not_mem_of_mem_comp hw
    have hK := hbd hwp hwW (fun h => hwS (hXS h))
    exact ⟨⟨hpS, D.K_mem (D.K_symm hK)⟩, w, hw, hK⟩
  · rintro ⟨⟨hpS, -⟩, w, hw, hK⟩
    exact ⟨hpS, w, hw, D.K_adj hK⟩

/-! ## 四连通 -/

/-- 有限 `k` 连通（PGraph 版本）：多于 `k` 个顶点，删去任意少于 `k` 个顶点后仍连通。 -/
def KConnected (k : ℕ) : Prop :=
  k < P.verts.card ∧ ∀ Z : Finset V, Z.card < k → (P.deleteVerts Z).Connected

/-- 四连通图中至少 4 点的 Tutte 集包含全部顶点。 -/
theorem tutte_four_connected_all (h4 : P.KConnected 4) {S : Finset V} (hS : S ⊆ P.verts)
    (hcard : 4 ≤ S.card) (hT : P.IsTutte S) : S = P.verts := by
  refine Finset.Subset.antisymm hS ?_
  intro u hu
  by_contra huS
  have hu' : u ∈ P.verts \ S := Finset.mem_sdiff.2 ⟨hu, huS⟩
  have hA : (P.att S u).card ≤ 3 := hT u hu'
  obtain ⟨s, hsS, hsA⟩ : ∃ s ∈ S, s ∉ P.att S u := by
    have : ¬ S ⊆ P.att S u := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    exact Finset.not_subset.1 this
  have hconn := (P.deleteVerts_connected_iff _).1 (h4.2 (P.att S u) (by omega))
  have huA : u ∈ P.verts \ P.att S u :=
    Finset.mem_sdiff.2 ⟨hu, fun h => huS (P.att_subset S u h)⟩
  have hsA' : s ∈ P.verts \ P.att S u := Finset.mem_sdiff.2 ⟨hS hsS, hsA⟩
  have hs : s ∈ P.comp S u := P.mem_comp_of_reachIn_compl_att hu' (hconn u huA s hsA')
  exact P.not_mem_of_mem_comp hs hsS

end PGraph

end GNW
