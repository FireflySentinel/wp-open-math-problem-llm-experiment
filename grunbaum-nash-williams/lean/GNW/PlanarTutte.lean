module

public import GNW.PlanarFromMap
public import GNW.PlanarOzeki
public import GNW.PlanarJordanFacts
public import GNW.PlanarGlue

@[expose] public section

/-!
# Tutte 定理：四连通平面图有 Hamilton 圈

对外陈述（GNW/Statement.lean 引用）：`GNW.tutte_hamiltonian`。
所有者：b 组 M。

证明：Ozeki 定理 (I) 只用终点在外面上的形式。
* 有长 `n ≥ 4` 的面圈 `c 0 … c (n-1)` 时，以它为外面：沿面圈倒走 `c 0, c (n-1), …, c 2, c 1` 是经过外边
  `c 2 c 3` 的 `c 0`–`c 1` 路（`faceCycle_backPath`），Ozeki (I) 给出 Tutte 路 `T`（`tuttePath_of_faceCycle4`），
  它含 `c 0 .. c 3` 四点，四连通时 `T` 含全部顶点（`tutte_four_connected_all`），加上边 `c 1 c 0` 即 Hamilton 圈。
* 面都是三角形时，取边 `uv`，两侧三角形 `u v w`、`v u z`（`w ≠ z`：否则 `u` 只有两个邻点）。
  在 `G - uv` 中半边 `(w, u)` 的面是长 4 的圈 `w u z v`，同样取 Tutte 路 `T`（`u`、`v` 都在 `T` 上），
  `T` 也是 `G` 中的路，`G - T` 的分支与附着点在 `G` 与 `G - uv` 中相同（`isTutte_of_deleteEdge`），
  于是 `T` 含全部顶点，加上边 `u w` 即 Hamilton 圈。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 可达与简单路 -/

/-- `A` 内的相邻关系作为简单图。 -/
def adjInGraph (A : Set V) : SimpleGraph V where
  Adj := P.adjIn A
  symm := ⟨fun _ _ h => ⟨P.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => P.adj_irrefl a h.1⟩

lemma adjInGraph_support_mem {A : Set V} {a b : V} (p : (P.adjInGraph A).Walk a b) (ha : a ∈ A) :
    ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil =>
    intro z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih h.2.2 z hz

/-- 在 `A` 内可达给出 `A` 内的简单路。 -/
theorem pathFT_of_reachIn {A : Set V} (hA : ∀ z ∈ A, z ∈ P.verts) {u v : V} (hu : u ∈ A)
    (h : P.ReachIn A u v) : ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A := by
  have hr : (P.adjInGraph A).Reachable u v := by
    rw [SimpleGraph.reachable_iff_reflTransGen]; exact h
  obtain ⟨p⟩ := hr
  have hmem := P.adjInGraph_support_mem p.bypass hu
  refine ⟨p.bypass.support, ⟨⟨p.bypass.support_ne_nil, ?_, ?_, fun z hz => hA z (hmem z hz)⟩, ?_, ?_⟩,
    hmem⟩
  · exact p.bypass.isChain_adj_support.imp (fun _ _ h => h.1)
  · exact (SimpleGraph.Walk.isPath_def _).1 p.bypass_isPath
  · rw [List.head?_eq_some_head p.bypass.support_ne_nil, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast p.bypass.support_ne_nil, SimpleGraph.Walk.getLast_support]

/-- 删去 `Z` 后连通时，`Z` 外的两点之间有避开 `Z` 的简单路。 -/
theorem pathFT_avoid {Z : Finset V} (hc : (P.deleteVerts Z).Connected) {u v : V}
    (hu : u ∈ P.verts) (hv : v ∈ P.verts) (huZ : u ∉ Z) (hvZ : v ∉ Z) :
    ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∉ Z := by
  have hu' : u ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hu, huZ⟩
  have hv' : v ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hv, hvZ⟩
  obtain ⟨l, ⟨⟨hne, hch, hnd, hvs⟩, hh, hl⟩, -⟩ :=
    (P.deleteVerts Z).pathFT_of_reachIn (A := ↑(P.deleteVerts Z).verts) (fun z hz => hz) hu'
      (hc u hu' v hv')
  have hvs' : ∀ z ∈ l, z ∈ P.verts \ Z := hvs
  refine ⟨l, ⟨⟨hne, hch.imp (fun _ _ h => h.1), hnd, fun z hz => (Finset.mem_sdiff.1 (hvs' z hz)).1⟩,
    hh, hl⟩, fun z hz => (Finset.mem_sdiff.1 (hvs' z hz)).2⟩

/-- 两点路。 -/
lemma isPathFT_pair {x y : V} (h : P.adj x y) : P.IsPathFT [x, y] x y := by
  refine ⟨⟨List.cons_ne_nil _ _, List.isChain_pair.2 h, ?_, ?_⟩, rfl, rfl⟩
  · simp [P.adj_ne h]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact P.adj_mem h
    · exact P.adj_mem' h

/-- 面游走上的半边都是边。 -/
lemma dartSeq_adj_of_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

/-! ## `k` 连通的推论 -/

/-- `k` 连通图中，`x ∉ Z`、`|Z| < k` 时 `x` 有不在 `Z` 中的邻点。 -/
theorem exists_adj_not_mem_of_kconn {k : ℕ} (hk : P.KConnected k) {Z : Finset V} (hZ : Z.card < k)
    {x : V} (hx : x ∈ P.verts) (hxZ : x ∉ Z) : ∃ w, P.adj x w ∧ w ∉ Z := by
  have hcard : (insert x Z).card < P.verts.card := by
    have := Finset.card_insert_le x Z
    have := hk.1
    omega
  obtain ⟨w0, hw0, hw0'⟩ : ∃ w0 ∈ P.verts, w0 ∉ insert x Z := by
    by_contra hcon
    have hsub : P.verts ⊆ insert x Z := fun w hw => by
      by_contra h; exact hcon ⟨w, hw, h⟩
    have := Finset.card_le_card hsub
    omega
  rw [Finset.mem_insert, not_or] at hw0'
  have hx' : x ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hx, hxZ⟩
  have hw' : w0 ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hw0, hw0'.2⟩
  rcases Relation.ReflTransGen.cases_head (hk.2 Z hZ x hx' w0 hw') with h | ⟨c, hc, -⟩
  · exact absurd h.symm hw0'.1
  · exact ⟨c, hc.1.1, hc.1.2.2⟩

/-- `k ≥ 2` 时 `k` 连通推出 2 连通。 -/
theorem twoConnected_of_kconn {k : ℕ} (hk : P.KConnected k) (hk2 : 2 ≤ k) : P.TwoConnected := by
  refine ⟨by have := hk.1; omega, ?_, fun z _ => hk.2 {z} (by rw [Finset.card_singleton]; omega)⟩
  intro u hu v hv
  have hu' : u ∈ (P.deleteVerts ∅).verts := Finset.mem_sdiff.2 ⟨hu, Finset.notMem_empty u⟩
  have hv' : v ∈ (P.deleteVerts ∅).verts := Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (hk.2 ∅ (by rw [Finset.card_empty]; omega) u hu' v hv')
  intro a b hab
  have ha : a ∈ P.verts \ ∅ := hab.2.1
  have hb : b ∈ P.verts \ ∅ := hab.2.2
  exact ⟨hab.1.1, (Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 hb).1⟩

lemma rot_iterate_of_rot_rot {x y : V} (h : P.rot x (P.rot x y) = y) (n : ℕ) :
    (P.rot x)^[n] y = y ∨ (P.rot x)^[n] y = P.rot x y := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h' | h'
    · right; rw [h']
    · left; rw [h', h]

/-- `k ≥ 3` 时 `k` 连通图中每点的度至少 3：`rot x y ≠ y` 且 `rot x (rot x y) ≠ y`。 -/
theorem rot_ne_of_kconn {k : ℕ} (hk : P.KConnected k) (hk3 : 3 ≤ k) {x y : V} (hx : x ∈ P.verts)
    (hxy : P.adj x y) : P.rot x y ≠ y ∧ P.rot x (P.rot x y) ≠ y := by
  have hxy' : x ≠ y := P.adj_ne hxy
  have hxr : x ≠ P.rot x y := P.adj_ne (P.rot_adj hxy)
  constructor
  · intro h
    obtain ⟨w, hw, hwZ⟩ := P.exists_adj_not_mem_of_kconn hk (Z := {y}) (by rw [Finset.card_singleton]; omega) hx
      (by simpa using hxy')
    have hit : ∀ m, (P.rot x)^[m] y = y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, h]
    obtain ⟨n, hn⟩ := P.rot_orbit hxy hw
    rw [hit] at hn
    exact hwZ (by simp [hn])
  · intro h
    have hZ : ({y, P.rot x y} : Finset V).card < k := by
      have := Finset.card_insert_le y {P.rot x y}
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨w, hw, hwZ⟩ := P.exists_adj_not_mem_of_kconn hk hZ hx (by simp [hxy', hxr])
    obtain ⟨n, hn⟩ := P.rot_orbit hxy hw
    rcases P.rot_iterate_of_rot_rot h n with h' | h'
    · exact hwZ (by simp [← hn, h'])
    · exact hwZ (by simp [← hn, h'])

/-! ## 面圈上倒走的路与 Tutte 路 -/

/-- 长 `n ≥ 4` 的面圈 `c 0 … c (n-1)` 上从 `c 0` 倒走到 `c 1` 的路 `c 0, c (n-1), …, c 2, c 1`，经过边 `c 2 c 3`。 -/
lemma faceCycle_backPath {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hn : 4 ≤ n) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 1) ∧
      UsesEdge l (P.faceSeq u0 v0 2) (P.faceSeq u0 v0 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨h0, -, hper, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ t, P.adj (c t) (c (t + 1)) := P.adj_faceSeq h0
  have hcn : c (k + 4) = c 0 := by
    show (P.dartSeq u0 v0 (k + 4)).1 = (P.dartSeq u0 v0 0).1
    rw [hper]; rfl
  have hchain : ∀ m s, (List.range' s m).IsChain (fun a b => P.adj (c a) (c b)) := by
    intro m
    induction m with
    | zero => intro s; exact List.IsChain.nil
    | succ m ih =>
      intro s
      cases m with
      | zero => exact List.isChain_singleton _
      | succ m => exact List.isChain_cons_cons.2 ⟨hcadj s, ih (s + 1)⟩
  set F := (List.range' 1 (k + 4)).map c with hF
  have hFpath : P.IsPathFT F (c 1) (c 0) := by
    refine ⟨⟨by simp [hF], ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hF, List.isChain_map]; exact hchain _ _
    · rw [hF, List.nodup_map_iff_inj_on List.nodup_range']
      intro x hx y hy e
      rw [List.mem_range'_1] at hx hy
      rcases Nat.lt_or_ge x (k + 4) with h1 | h1 <;> rcases Nat.lt_or_ge y (k + 4) with h2 | h2
      · exact hinj x y h1 h2 e
      · have hy' : y = k + 4 := by omega
        rw [hy', hcn] at e
        have := hinj x 0 h1 (by omega) e; omega
      · have hx' : x = k + 4 := by omega
        rw [hx', hcn] at e
        have := hinj 0 y (by omega) h2 e; omega
      · omega
    · intro z hz
      rw [hF, List.mem_map] at hz
      obtain ⟨t, -, rfl⟩ := hz
      exact P.adj_mem (hcadj t)
    · rw [hF]; rfl
    · rw [hF, List.getLast?_map, List.getLast?_range', if_neg (by omega)]
      show some (c (1 + (k + 4) - 1)) = some (c 0)
      rw [show 1 + (k + 4) - 1 = k + 4 by omega, hcn]
  refine ⟨F.reverse, hFpath.reverse, usesEdge_reverse.2 (Or.inl ⟨[c 1], ?_, ?_⟩)⟩
  · exact List.map c (List.range' 4 (k + 1))
  · rw [hF]; rfl

/-- 长 `n ≥ 4` 的面圈给出 `c 0` 到 `c 1`、经过边 `c 2 c 3` 的 Tutte 路（Ozeki 定理 (I)，终点 `c 1` 在外面上），
它含 `c 0 .. c 3`。 -/
lemma tuttePath_of_faceCycle4 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hn : 4 ≤ n) :
    ∃ T, P.IsPathFT T (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 1) ∧ P.IsTutte T.toFinset ∧
      ∀ t, t < 4 → P.faceSeq u0 v0 t ∈ T := by
  obtain ⟨l, hl, hle⟩ := P.faceCycle_backPath hC hn
  have h01 : P.faceSeq u0 v0 0 ≠ P.faceSeq u0 v0 1 := fun e => by
    have := hC.2.2.2 0 1 (by omega) (by omega) e; omega
  obtain ⟨T, hT, hTe, hTt, -⟩ := P.ozeki_I hC.1 ⟨0, rfl⟩ (P.adj_mem' (P.adj_faceSeq hC.1 0))
    ⟨1, rfl⟩ h01 ⟨2, rfl⟩ ⟨l, hl, hle⟩
  refine ⟨T, hT, hTt, fun t ht => ?_⟩
  interval_cases t
  · exact hT.first_mem
  · exact hT.last_mem
  · exact hTe.mem_left
  · exact hTe.mem_right

/-- 收尾：`x … y` 的 Tutte 路含四个不同的点、`y x` 相邻时，四连通推出它含全部顶点。 -/
lemma hamPath_finish (h4 : P.KConnected 4) {T : List V} {x y : V} (hT : P.IsPathFT T x y)
    (hyx : P.adj y x) (hTt : P.IsTutte T.toFinset) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) :
    ∃ T : List V, ∃ x y, P.IsPathFT T x y ∧ P.adj y x ∧ T.toFinset = P.verts ∧
      P.verts.card ≤ T.length := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ T.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    all_goals simp [hab, hac, had, hbc, hbd]
  have hTall := P.tutte_four_connected_all h4 (S := T.toFinset)
    (fun z hz => hT.mem_verts (List.mem_toFinset.1 hz))
    (by rw [← hcard4]; exact Finset.card_le_card hsub) hTt
  refine ⟨T, x, y, hT, hyx, hTall, ?_⟩
  rw [← hTall]; exact List.toFinset_card_le T

/-! ## 删一条边 -/

/-- 绕 `v` 的下一个邻点保留时，诱导旋转就是它。 -/
lemma subRot_first {K : V → V → Prop} {v u : V} (h : K v (P.rot v u)) :
    P.subRot K v u = P.rot v u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨1, Nat.one_pos, by simpa using h⟩
  unfold subRot
  rw [dif_pos hex]
  have : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex ⟨Nat.one_pos, by simpa using h⟩) (Nat.find_spec hex).1
  rw [this]; rfl

/-- 绕 `v` 的下一个邻点去掉、再下一个保留时，诱导旋转是再下一个。 -/
lemma subRot_second {K : V → V → Prop} {v u : V} (h1 : ¬ K v (P.rot v u))
    (h2 : K v (P.rot v (P.rot v u))) : P.subRot K v u = P.rot v (P.rot v u) := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨2, by norm_num, by simpa using h2⟩
  unfold subRot
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ 2 := Nat.find_min' hex ⟨by norm_num, by simpa using h2⟩
  have : Nat.find hex = 2 := by
    by_contra hne
    have h1' : Nat.find hex = 1 := by omega
    rw [h1'] at hs
    exact h1 (by simpa using hs.2)
  rw [this]; rfl

/-- 删去两端都在 `S` 中的边，`S` 外的相邻关系不变。 -/
lemma deleteEdge_adjIn_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) :
    (P.deleteEdge a b).adjIn ↑(P.verts \ S) = P.adjIn ↑(P.verts \ S) := by
  ext x y
  unfold adjIn
  constructor
  · rintro ⟨h, hx, hy⟩; exact ⟨h.1, hx, hy⟩
  · rintro ⟨h, hx, hy⟩
    refine ⟨⟨h, ?_⟩, hx, hy⟩
    have hxS : x ∉ S := (Finset.mem_sdiff.1 hx).2
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hxS ha
    · exact hxS hb

lemma deleteEdge_comp_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (u : V) :
    (P.deleteEdge a b).comp S u = P.comp S u := by
  ext w
  rw [mem_comp, mem_comp]
  have hv : (P.deleteEdge a b).verts = P.verts := rfl
  rw [hv]
  unfold ReachIn
  rw [P.deleteEdge_adjIn_eq ha hb]

lemma deleteEdge_att_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (u : V) :
    (P.deleteEdge a b).att S u = P.att S u := by
  ext p
  rw [mem_att, mem_att, P.deleteEdge_comp_eq ha hb]
  constructor
  · rintro ⟨hp, w, hw, h⟩; exact ⟨hp, w, hw, h.1⟩
  · rintro ⟨hp, w, hw, h⟩
    refine ⟨hp, w, hw, h, ?_⟩
    have hwS := P.not_mem_of_mem_comp hw
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hwS ha
    · exact hwS hb

/-- 两端都在 `S` 中的边删去后 `S` 是 Tutte 集，则原图中也是。 -/
lemma isTutte_of_deleteEdge {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S)
    (h : (P.deleteEdge a b).IsTutte S) : P.IsTutte S := by
  intro u hu
  have := h u hu
  rwa [P.deleteEdge_att_eq ha hb] at this

/-! ## Tutte 定理（PGraph 版） -/

/-- 四连通的 PGraph（平面：带 Jordan 性质）有经过全部顶点的路 `x … y`，且 `y`、`x` 相邻。 -/
theorem exists_hamPath_of_kconn4 (h4 : P.KConnected 4) :
    ∃ T : List V, ∃ x y, P.IsPathFT T x y ∧ P.adj y x ∧ T.toFinset = P.verts ∧
      P.verts.card ≤ T.length := by
  have h2 := P.twoConnected_of_kconn h4 (by norm_num)
  by_cases hbig : ∃ u v n, P.IsFaceCycle u v n ∧ 4 ≤ n
  · -- 有长 ≥ 4 的面
    obtain ⟨u, v, n, hC, hn⟩ := hbig
    obtain ⟨T, hT, hTt, hTm⟩ := P.tuttePath_of_faceCycle4 hC hn
    have hne : ∀ i j, i < 4 → j < 4 → i ≠ j → P.faceSeq u v i ≠ P.faceSeq u v j :=
      fun i j hi hj hij e => hij (hC.2.2.2 i j (by omega) (by omega) e)
    exact P.hamPath_finish h4 hT (P.adj_symm (P.adj_faceSeq hC.1 0)) hTt
      (hne 0 1 (by omega) (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
      (hne 0 3 (by omega) (by omega) (by omega)) (hne 1 2 (by omega) (by omega) (by omega))
      (hne 1 3 (by omega) (by omega) (by omega)) (hne 2 3 (by omega) (by omega) (by omega))
      (hTm 0 (by omega)) (hTm 1 (by omega)) (hTm 2 (by omega)) (hTm 3 (by omega))
  · -- 面都是三角形：删一条边
    push Not at hbig
    obtain ⟨u, hu⟩ : ∃ x, x ∈ P.verts := Finset.card_pos.1 (by have := h4.1; omega)
    obtain ⟨v, huv, -⟩ :=
      P.exists_adj_not_mem_of_kconn h4 (Z := ∅) (by simp) hu (Finset.notMem_empty u)
    obtain ⟨n1, hC1⟩ := P.twoConnected_faceCycle h2 huv
    obtain ⟨n2, hC2⟩ := P.twoConnected_faceCycle h2 (P.adj_symm huv)
    have hn1 : n1 = 3 := by have := hbig _ _ _ hC1; have := hC1.2.1; omega
    have hn2 : n2 = 3 := by have := hbig _ _ _ hC2; have := hC2.2.1; omega
    have hper1 := hC1.2.2.1
    have hper2 := hC2.2.2.1
    rw [hn1] at hper1
    rw [hn2] at hper2
    -- 三角形 `u v w`（`w = rot v u`）与 `v u z`（`z = rot u v`）
    generalize hw : P.rot v u = w at hper1
    generalize hz : P.rot u v = z at hper2
    have hd1 : P.dartSeq u v 3 = (P.rot w v, P.rot (P.rot w v) w) := by
      show (P.rot (P.rot v u) v, P.rot (P.rot (P.rot v u) v) (P.rot v u)) = _
      rw [hw]
    have hd2 : P.dartSeq v u 3 = (P.rot z u, P.rot (P.rot z u) z) := by
      show (P.rot (P.rot u v) u, P.rot (P.rot (P.rot u v) u) (P.rot u v)) = _
      rw [hz]
    rw [hd1, Prod.mk.injEq] at hper1
    rw [hd2, Prod.mk.injEq] at hper2
    obtain ⟨hwv, hwv2⟩ := hper1
    obtain ⟨hzu, hzu2⟩ := hper2
    rw [hwv] at hwv2
    rw [hzu] at hzu2
    -- `rot w v = u`，`rot u w = v`，`rot z u = v`，`rot v z = u`
    have hvw : P.adj v w := by rw [← hw]; exact P.rot_adj (P.adj_symm huv)
    have hwu : P.adj w u := by rw [← hwv]; exact P.rot_adj (P.adj_symm hvw)
    have huz : P.adj u z := by rw [← hz]; exact P.rot_adj huv
    have hzv : P.adj z v := by rw [← hzu]; exact P.rot_adj (P.adj_symm huz)
    have huv' : u ≠ v := P.adj_ne huv
    have hwu' : w ≠ u := P.adj_ne hwu
    have hvw' : v ≠ w := P.adj_ne hvw
    have huz' : u ≠ z := P.adj_ne huz
    have hzv' : z ≠ v := P.adj_ne hzv
    have hwz : w ≠ z := by
      intro e
      have hdeg := (P.rot_ne_of_kconn h4 (by norm_num) hu huv).2
      rw [hz, ← e, hwv2] at hdeg
      exact hdeg rfl
    -- `G - uv` 中半边 `(w, u)` 的面是 `w u z v`
    set K' : V → V → Prop := fun p q => P.adj p q ∧ ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u))
      with hK'
    have hrot : ∀ p q, (P.deleteEdge u v).rot p q = P.subRot K' p q := fun _ _ => rfl
    have nKuv : ¬ K' u v := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
    have nKvu : ¬ K' v u := fun h => h.2 (Or.inr ⟨rfl, rfl⟩)
    have Kwu : K' w u := ⟨hwu, by
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hwu' h
      · exact hvw' h.symm⟩
    have Kuz : K' u z := ⟨huz, by
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hzv' h
      · exact huv' h⟩
    have Kzv : K' z v := ⟨hzv, by
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact huz' h.symm
      · exact hzv' h⟩
    have Kvw : K' v w := ⟨hvw, by
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact huv' h.symm
      · exact hwu' h⟩
    have r1 : (P.deleteEdge u v).rot u w = z := by
      rw [hrot, P.subRot_second (by rw [hwv2]; exact nKuv) (by rw [hwv2, hz]; exact Kuz), hwv2, hz]
    have r2 : (P.deleteEdge u v).rot z u = v := by
      rw [hrot, P.subRot_first (by rw [hzu]; exact Kzv), hzu]
    have r3 : (P.deleteEdge u v).rot v z = w := by
      rw [hrot, P.subRot_second (by rw [hzu2]; exact nKvu) (by rw [hzu2, hw]; exact Kvw), hzu2, hw]
    have r4 : (P.deleteEdge u v).rot w v = u := by
      rw [hrot, P.subRot_first (by rw [hwv]; exact Kwu), hwv]
    have e1 : (P.deleteEdge u v).dartSeq w u 1 = (u, z) := by
      rw [dartSeq_succ]; dsimp only [dartSeq]; rw [r1]
    have e2 : (P.deleteEdge u v).dartSeq w u 2 = (z, v) := by
      rw [dartSeq_succ, e1]; dsimp only; rw [r2]
    have e3 : (P.deleteEdge u v).dartSeq w u 3 = (v, w) := by
      rw [dartSeq_succ, e2]; dsimp only; rw [r3]
    have e4 : (P.deleteEdge u v).dartSeq w u 4 = (w, u) := by
      rw [dartSeq_succ, e3]; dsimp only; rw [r4]
    have f0 : (P.deleteEdge u v).faceSeq w u 0 = w := rfl
    have f1 : (P.deleteEdge u v).faceSeq w u 1 = u := by
      show ((P.deleteEdge u v).dartSeq w u 1).1 = u; rw [e1]
    have f2 : (P.deleteEdge u v).faceSeq w u 2 = z := by
      show ((P.deleteEdge u v).dartSeq w u 2).1 = z; rw [e2]
    have f3 : (P.deleteEdge u v).faceSeq w u 3 = v := by
      show ((P.deleteEdge u v).dartSeq w u 3).1 = v; rw [e3]
    have hCQ : (P.deleteEdge u v).IsFaceCycle w u 4 := by
      refine ⟨Kwu, by norm_num, e4, ?_⟩
      intro i j hi hj e
      interval_cases i <;> interval_cases j <;> simp only [f0, f1, f2, f3] at e <;>
        first
        | rfl
        | exact (hwu' e).elim | exact (hwu' e.symm).elim
        | exact (hwz e).elim | exact (hwz e.symm).elim
        | exact (hvw' e).elim | exact (hvw' e.symm).elim
        | exact (huz' e).elim | exact (huz' e.symm).elim
        | exact (huv' e).elim | exact (huv' e.symm).elim
        | exact (hzv' e).elim | exact (hzv' e.symm).elim
    obtain ⟨T, hT, hTt, hTm⟩ := (P.deleteEdge u v).tuttePath_of_faceCycle4 hCQ le_rfl
    rw [f0, f1] at hT
    have hwT := hTm 0 (by omega)
    have huT := hTm 1 (by omega)
    have hzT := hTm 2 (by omega)
    have hvT := hTm 3 (by omega)
    rw [f0] at hwT
    rw [f1] at huT
    rw [f2] at hzT
    rw [f3] at hvT
    have hTP := ((P.deleteEdge_isPathFT_iff u v).1 hT).1
    have hTtP := P.isTutte_of_deleteEdge (List.mem_toFinset.2 huT) (List.mem_toFinset.2 hvT) hTt
    exact P.hamPath_finish h4 hTP (P.adj_symm hwu) hTtP hwu' hwz hvw'.symm huz' huv' hzv'
      hwT huT hzT hvT

/-- `SimpleGraph` 的有限 `k` 顶点连通给出 PGraph 的 `k` 连通。 -/
theorem kconn_of_isKVertexConnected [Fintype V] {G : SimpleGraph V} (hv : P.verts = Finset.univ)
    (ha : ∀ u v, P.adj u v ↔ G.Adj u v) {k : ℕ} (hk : G.IsKVertexConnected k) :
    P.KConnected k := by
  obtain ⟨hcard, hconn⟩ := hk
  refine ⟨?_, ?_⟩
  · rw [hv, Finset.card_univ]
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  · intro Z hZ u hu v hv'
    have hS : (↑Z : Set V).encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hZ
    have hc := hconn (↑Z) hS
    have hu2 : u ∈ P.verts \ Z := hu
    have hv2 : v ∈ P.verts \ Z := hv'
    have huZ : u ∈ (↑Z : Set V)ᶜ := (Finset.mem_sdiff.1 hu2).2
    have hvZ : v ∈ (↑Z : Set V)ᶜ := (Finset.mem_sdiff.1 hv2).2
    have hr := hc.preconnected ⟨u, huZ⟩ ⟨v, hvZ⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    refine Relation.ReflTransGen.lift Subtype.val ?_ _ _ hr
    intro a b hab
    have hmem : ∀ c : ((↑Z : Set V)ᶜ : Set V), (c : V) ∈ P.verts \ Z := fun c =>
      Finset.mem_sdiff.2 ⟨by rw [hv]; exact Finset.mem_univ _, c.2⟩
    exact ⟨⟨(ha _ _).2 hab, a.2, b.2⟩, hmem a, hmem b⟩

end PGraph

/-- 路 `p : a → b` 是简单路且长度至少 2 时，边 `ba` 不在 `p` 上。 -/
theorem walk_edge_not_mem_of_isPath {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b)
    (hp : p.IsPath) (hl : 2 ≤ p.length) : s(b, a) ∉ p.edges := by
  cases p with
  | nil => simp at hl
  | @cons _ c _ h p' =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (he | he)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact h.ne rfl
      · have h0 := SimpleGraph.Walk.nil_iff_length_eq.1 (SimpleGraph.Walk.isPath_iff_nil.1 hp.1)
        rw [SimpleGraph.Walk.length_cons, h0] at hl
        omega
    · exact hp.2 (p'.snd_mem_support_of_mem_edges he)

/-- Tutte 定理。 -/
theorem tutte_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h4 : G.IsKVertexConnected 4) (hp : G.IsPlanar) : G.IsHamiltonian := by
  obtain ⟨P, hv, ha⟩ := pgraph_of_planar G hp
  have hk := P.kconn_of_isKVertexConnected hv ha h4
  obtain ⟨T, x, y, ⟨⟨hne, hch, hnd, -⟩, hhd, hlt⟩, hyx, hall, hlen'⟩ := P.exists_hamPath_of_kconn4 hk
  intro _
  have hchG : T.IsChain G.Adj := hch.imp (fun a b h => (ha a b).1 h)
  have hhead : T.head hne = x := by
    rw [List.head?_eq_some_head hne] at hhd; exact Option.some.inj hhd
  have hlast : T.getLast hne = y := by
    rw [List.getLast?_eq_some_getLast hne] at hlt; exact Option.some.inj hlt
  let W := SimpleGraph.Walk.ofSupport T hne hchG
  have hGyx : G.Adj (T.getLast hne) (T.head hne) := by
    rw [hhead, hlast]; exact (ha y x).1 hyx
  have hmem : ∀ v, v ∈ T := fun v => by
    have h1 : v ∈ P.verts := by rw [hv]; simp
    rw [← hall] at h1
    simpa using h1
  have hlen : 4 < T.length := by
    have := hk.1
    omega
  refine ⟨T.getLast hne, SimpleGraph.Walk.cons hGyx W, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  have hWp : W.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]; exact hnd
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hWp, walk_edge_not_mem_of_isPath W hWp ?_⟩
    rw [SimpleGraph.Walk.length_ofSupport]; omega
  · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_ofSupport]
    exact List.mem_cons_of_mem _ (hmem v)

end GNW
