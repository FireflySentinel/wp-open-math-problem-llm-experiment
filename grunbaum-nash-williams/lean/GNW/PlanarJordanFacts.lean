module

public import GNW.PlanarBasic

@[expose] public section

/-!
# Jordan 性质的推论

由 `PGraph.jordan` 得到的分隔事实：两侧同面的边是桥；2 连通平面图的面是圈；
面圈上交错的四点不能用两条不交的路连接。所有者：b 组 J。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 面置换 -/

lemma adj_dartSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

lemma dartSeq_succ (u v : V) (n : ℕ) :
    P.dartSeq u v (n + 1) = ((P.dartSeq u v n).2, P.rot (P.dartSeq u v n).2 (P.dartSeq u v n).1) :=
  rfl

lemma dartSeq_add (u v : V) (m k : ℕ) :
    P.dartSeq u v (m + k) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, dartSeq_succ, ih, dartSeq_succ]

lemma faceSeq_succ (u v : V) (n : ℕ) : P.faceSeq u v (n + 1) = (P.dartSeq u v n).2 := rfl

lemma dartSeq_eq (u v : V) (n : ℕ) :
    P.dartSeq u v n = (P.faceSeq u v n, P.faceSeq u v (n + 1)) := rfl

lemma adj_faceSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.faceSeq u v n) (P.faceSeq u v (n + 1)) := P.adj_dartSeq h n

lemma rot_faceSeq (u v : V) (n : ℕ) :
    P.rot (P.faceSeq u v (n + 1)) (P.faceSeq u v n) = P.faceSeq u v (n + 2) := rfl

/-- 面置换在半边上是单射。 -/
lemma dartSeq_step_inj {a b a' b' : V} (h : P.adj a b) (h' : P.adj a' b')
    (e : (b, P.rot b a) = (b', P.rot b' a')) : (a, b) = (a', b') := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  have := P.rot_inj (P.adj_symm h) (P.adj_symm h') e2
  rw [this]

lemma dartSeq_cancel {u v : V} (h : P.adj u v) {a b : ℕ} (hab : a ≤ b)
    (e : P.dartSeq u v a = P.dartSeq u v b) : P.dartSeq u v (b - a) = (u, v) := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, ← e]; rfl
  | succ a ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [dartSeq_succ, dartSeq_succ] at e
    have e' := P.dartSeq_step_inj (P.adj_dartSeq h a) (P.adj_dartSeq h b) e
    have := ih (by omega) e'
    rwa [show b + 1 - (a + 1) = b - a by omega]

/-- 面置换的轨道是周期的。 -/
lemma exists_period {u v : V} (h : P.adj u v) : ∃ n, 0 < n ∧ P.dartSeq u v n = (u, v) := by
  have hmaps : ∀ a ∈ Finset.range ((P.verts ×ˢ P.verts).card + 1),
      P.dartSeq u v a ∈ P.verts ×ˢ P.verts := by
    intro a _
    have := P.adj_dartSeq h a
    exact Finset.mem_product.2 ⟨P.adj_mem this, P.adj_mem' this⟩
  obtain ⟨a, ha, b, hb, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) hmaps
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨b - a, by omega, P.dartSeq_cancel h hlt.le e⟩
  · exact ⟨a - b, by omega, P.dartSeq_cancel h hlt.le e.symm⟩

/-! ## 两侧函数 -/

section side

variable {P} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
  (hflip : ∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ E u v))

include hflip in
lemma side_symm_of_not {x y : V} (h : P.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))

include hface

/-- 两侧函数沿面置换不变。 -/
lemma side_dartSeq {u v : V} (h : P.adj u v) (n : ℕ) :
    s (P.dartSeq u v n).1 (P.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dartSeq_succ]; exact (hface (P.adj_dartSeq h n)).trans ih

include hflip

lemma side_flip {x y : V} (h : P.adj x y) (hE : E x y) : s x (P.rot x y) = !s x y := by
  rw [hface (P.adj_symm h)]
  have := (hflip h).2 hE
  cases hs : s x y <;> cases hs' : s y x <;> simp_all

/-- 绕 \`x\` 转，没经过 \`E\` 的边时两侧函数不变。 -/
lemma side_arc {x y : V} (hy : P.adj x y) (m : ℕ)
    (hm : ∀ m' < m, ¬ E x ((P.rot x)^[m'] y)) : s x ((P.rot x)^[m] y) = s x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hadj := P.rot_iterate_adj hy m
    rw [hface (P.adj_symm hadj),
      side_symm_of_not hflip hadj (hm m (by omega))]
    exact ih (fun m' hm' => hm m' (by omega))

/-- 在 \`x\` 处没有 \`E\` 的边，则 \`s x\` 在 \`x\` 的邻点上取常值。 -/
lemma side_const {x y z : V} (hy : P.adj x y) (hz : P.adj x z) (hx : ∀ w, P.adj x w → ¬ E x w) :
    s x z = s x y := by
  obtain ⟨m, rfl⟩ := P.rot_orbit hy hz
  exact side_arc hface hflip hy m (fun m' _ => hx _ (P.rot_iterate_adj hy m'))

/-- 在 \`x\` 处 \`E\` 的边恰为 \`x y1\`、\`x y2\`，且 \`rot x y1 = y2\`，则除 \`y2\` 外的邻点上
\`s x\` 都取 \`s x y2\` 的反面。 -/
lemma side_two {x y1 y2 z : V} (h1 : P.adj x y1) (hz : P.adj x z)
    (hE : ∀ w, P.adj x w → (E x w ↔ w = y1 ∨ w = y2)) (hrot : P.rot x y1 = y2) (hzy : z ≠ y2) :
    s x z = !s x y2 := by
  classical
  have hex : ∃ r, (P.rot x)^[r] z = y1 := P.rot_orbit hz h1
  have hr := Nat.find_spec hex
  have hmin : ∀ r' < Nat.find hex, ¬ E x ((P.rot x)^[r'] z) := by
    intro r' hr' hE'
    have hadj := P.rot_iterate_adj hz r'
    rcases (hE _ hadj).1 hE' with h | h
    · exact Nat.find_min hex hr' h
    · rcases r' with _ | r''
      · exact hzy (by simpa using h)
      · rw [Function.iterate_succ_apply', ← hrot] at h
        exact Nat.find_min hex (by omega : r'' < Nat.find hex)
          (P.rot_inj (P.rot_iterate_adj hz r'') h1 h)
  have := side_arc hface hflip hz _ hmin
  rw [hr] at this
  rw [← hrot, side_flip hface hflip h1 ((hE _ h1).2 (Or.inl rfl)), this]
  simp

end side

/-! ## 简单图、闭迹给出偶度边集 -/

/-- 底层简单图。 -/
def toSG : SimpleGraph V where
  Adj := P.adj
  symm := ⟨fun _ _ h => P.adj_symm h⟩
  loopless := ⟨fun v h => P.adj_irrefl v h⟩

lemma toSG_adj {x y : V} (h : P.adj x y) : P.toSG.Adj x y := h

/-- \`A\` 内的诱导简单图。 -/
def sgIn (A : Set V) : SimpleGraph V where
  Adj := P.adjIn A
  symm := ⟨fun _ _ h => ⟨P.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => P.adj_irrefl v h.1⟩

lemma reachIn_iff (A : Set V) (x y : V) : P.ReachIn A x y ↔ (P.sgIn A).Reachable x y :=
  ((P.sgIn A).reachable_iff_reflTransGen x y).symm

/-- 迹上含 \`v\` 的边数等于 \`v\` 在这条迹上的邻点数。 -/
lemma card_filter_edges {a b : V} (c : P.toSG.Walk a b) (hc : c.IsTrail) (v : V) :
    (P.verts.filter (fun u => s(v, u) ∈ c.edges)).card = c.edges.countP (fun e => v ∈ e) := by
  classical
  have hinj : Set.InjOn (fun u => s(v, u)) ↑(P.verts.filter (fun u => s(v, u) ∈ c.edges)) := by
    intro x _ y _ e
    exact Sym2.congr_right.1 e
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (P.verts.filter (fun u => s(v, u) ∈ c.edges)).image (fun u => s(v, u)) =
      c.edges.toFinset.filter (fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨u, ⟨-, hu⟩, rfl⟩
      exact ⟨hu, Sym2.mem_mk_left _ _⟩
    · rintro ⟨he, hv⟩
      refine ⟨Sym2.Mem.other hv, ⟨?_, ?_⟩, Sym2.other_spec hv⟩
      · have hadj : P.adj v (Sym2.Mem.other hv) := by
          have := c.edges_subset_edgeSet he
          rw [← Sym2.other_spec hv] at this
          exact this
        exact P.adj_mem' hadj
      · rw [Sym2.other_spec hv]; exact he
  rw [himg, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _)]
  congr 1
  ext e; simp

/-- 闭迹的边集各点度数为偶。 -/
lemma even_closedTrail {a : V} (c : P.toSG.Walk a a) (hc : c.IsTrail) (v : V) :
    Even (P.verts.filter (fun u => s(v, u) ∈ c.edges)).card := by
  classical
  rw [P.card_filter_edges c hc v]
  have := (hc.even_countP_edges_iff v).2 (fun h => absurd rfl h)
  convert this

/-- 闭迹的两侧函数。 -/
lemma side_of_closedTrail {a : V} (c : P.toSG.Walk a a) (hc : c.IsTrail) :
    ∃ s : V → V → Bool, (∀ {u v}, P.adj u v → s v (P.rot v u) = s u v) ∧
      (∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ s(u, v) ∈ c.edges)) :=
  P.jordan (fun u v => s(u, v) ∈ c.edges) (fun h => by rwa [Sym2.eq_swap])
    (fun h => c.adj_of_mem_edges h) (fun v => by convert P.even_closedTrail c hc v)

/-! ## 两侧同面的边是桥 -/

/-- 同一个面在边 \`ab\` 两侧，则删去这条边后 \`a\`、\`b\` 不连通。 -/
theorem sameFace_bridge {a b : V} (h : P.adj a b) (hf : P.DartOnFace a b b a) :
    ¬ (P.deleteEdge a b).ReachIn ↑P.verts a b := by
  intro hr
  rw [reachIn_iff] at hr
  obtain ⟨w⟩ := hr
  let R := w.toPath
  have hle : (P.deleteEdge a b).sgIn ↑P.verts ≤ P.toSG := fun x y hxy => hxy.1.1
  let R' := (R : ((P.deleteEdge a b).sgIn ↑P.verts).Walk a b).mapLe hle
  have hR' : R'.IsTrail := R.2.isTrail.mapLe hle
  have hnot : s(b, a) ∉ R'.edges := by
    intro hm
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hm
    have := (R : ((P.deleteEdge a b).sgIn ↑P.verts).Walk a b).adj_of_mem_edges hm
    exact this.1.2 (Or.inr ⟨rfl, rfl⟩)
  have hba : P.toSG.Adj b a := P.adj_symm h
  obtain ⟨s, hface, hflip⟩ := P.side_of_closedTrail (SimpleGraph.Walk.cons hba R')
    (hR'.cons hba hnot)
  have hab : s a b ≠ s b a := (hflip h).2 (by
    rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self)
  obtain ⟨n, hn⟩ := hf
  have := side_dartSeq hface h n
  rw [hn] at this
  exact hab this.symm


/-! ## 2 连通平面图的面是圈 -/

/-- 由 \`A\` 内可达得到 \`A\` 内的一条路，搬到底层简单图上。 -/
lemma sgIn_le (Q : PGraph V) (A : Set V) (hQ : ∀ {x y}, Q.adj x y → P.adj x y) :
    Q.sgIn A ≤ P.toSG := fun _ _ hab => hQ hab.1

lemma exists_path_of_reachIn (Q : PGraph V) (A : Set V) (hQ : ∀ {x y}, Q.adj x y → P.adj x y)
    {x y : V} (h : Q.ReachIn A x y) :
    ∃ R : (Q.sgIn A).Walk x y, R.IsPath ∧ (R.mapLe (P.sgIn_le Q A hQ)).IsPath := by
  classical
  rw [reachIn_iff] at h
  obtain ⟨w⟩ := h
  refine ⟨w.toPath, w.toPath.2, ?_⟩
  exact (SimpleGraph.Walk.isPath_mapLe _).2 w.toPath.2

/-- 2 连通平面图的每个面是圈。 -/
theorem twoConnected_faceCycle (h2 : P.TwoConnected) {u v : V} (h : P.adj u v) :
    ∃ n, P.IsFaceCycle u v n := by
  classical
  obtain ⟨hcard, -, hdel⟩ := h2
  have hex := P.exists_period h
  obtain ⟨n, ⟨hn0, hnp⟩, hmin⟩ : ∃ n, (0 < n ∧ P.dartSeq u v n = (u, v)) ∧
      ∀ m < n, ¬ (0 < m ∧ P.dartSeq u v m = (u, v)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hper : ∀ k, P.dartSeq u v (n + k) = P.dartSeq u v k := by
    intro k; rw [dartSeq_add, hnp]
  have hdist : ∀ a b, a < b → b < a + n → P.dartSeq u v a ≠ P.dartSeq u v b := by
    intro a b hab hb e
    exact hmin (b - a) (by omega) ⟨by omega, P.dartSeq_cancel h hab.le e⟩
  -- 删去任一点后的连通性给出避开该点的路
  have hdelpath : ∀ w ∈ P.verts, ∀ x y, P.adj x w → P.adj y w →
      ∃ R : P.toSG.Walk x y, R.IsTrail ∧ ∀ z, s(w, z) ∉ R.edges := by
    intro w hw x y hx hy
    have hxw : x ∈ (P.deleteVerts {w}).verts :=
      Finset.mem_sdiff.2 ⟨P.adj_mem hx, by simpa using P.adj_ne hx⟩
    have hyw : y ∈ (P.deleteVerts {w}).verts :=
      Finset.mem_sdiff.2 ⟨P.adj_mem hy, by simpa using P.adj_ne hy⟩
    have hr := hdel w hw x hxw y hyw
    have hQ : ∀ {a b}, (P.deleteVerts {w}).adj a b → P.adj a b := fun hab => hab.1
    obtain ⟨R, hR, hR'⟩ := P.exists_path_of_reachIn _ _ hQ hr
    refine ⟨_, hR'.isTrail, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hz
    have := R.adj_of_mem_edges hz
    exact this.1.2.1 (Finset.mem_singleton_self w)
  refine ⟨n, h, ?_, hnp, ?_⟩
  · -- 长度至少 3
    by_contra hlt
    push_neg at hlt
    interval_cases n
    · -- n = 1
      have e : P.dartSeq u v 1 = (u, v) := hnp
      rw [dartSeq_succ] at e
      simp only [Prod.mk.injEq] at e
      exact P.adj_ne h e.1.symm
    · -- n = 2：\`v\` 只有一个邻点 \`u\`
      have e : P.dartSeq u v 2 = (u, v) := hnp
      rw [dartSeq_succ, dartSeq_succ] at e
      simp only [Prod.mk.injEq] at e
      have hfix : P.rot v u = u := e.1
      obtain ⟨w, hw, hwu, hwv⟩ : ∃ w ∈ P.verts, w ≠ u ∧ w ≠ v := by
        by_contra hc
        push_neg at hc
        have hsub : P.verts ⊆ {u, v} := by
          intro w hw
          by_cases hwu : w = u
          · simp [hwu]
          · simp [hc w hw hwu]
        have := Finset.card_le_card hsub
        have := Finset.card_le_two (a := u) (b := v)
        omega
      have hvu : v ∈ (P.deleteVerts {u}).verts :=
        Finset.mem_sdiff.2 ⟨P.adj_mem' h, by simpa using (P.adj_ne h).symm⟩
      have hwu' : w ∈ (P.deleteVerts {u}).verts :=
        Finset.mem_sdiff.2 ⟨hw, by simpa using hwu⟩
      have hr := hdel u (P.adj_mem h) v hvu w hwu'
      rcases hr.cases_head with hvw | ⟨y, hy, -⟩
      · exact hwv hvw.symm
      · have hyadj : P.adj v y := hy.1.1
        have hyu : y ≠ u := by simpa using hy.1.2.2
        obtain ⟨m, hm⟩ := P.rot_orbit (P.adj_symm h) hyadj
        rw [Function.iterate_fixed hfix] at hm
        exact hyu hm.symm
  · -- 面游走不重复顶点
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have key : ∀ i j, i < j → j < n' + 1 → P.faceSeq u v i = P.faceSeq u v j → False := by
      intro i j hij hj e
      have hin : ∀ t, (P.dartSeq u v (t + n')).2 = P.faceSeq u v t := by
        intro t
        show (P.dartSeq u v (t + n' + 1)).1 = _
        rw [show t + n' + 1 = (n' + 1) + t by omega, hper]; rfl
      set w := P.faceSeq u v i with hwdef
      set p := (P.dartSeq u v (i + n')).1 with hpdef
      set q := (P.dartSeq u v (j + n')).1 with hqdef
      have hDi : P.dartSeq u v (i + n') = (p, w) := Prod.ext rfl (hin i)
      have hDj : P.dartSeq u v (j + n') = (q, w) := Prod.ext rfl ((hin j).trans e.symm)
      have hpq : p ≠ q := by
        intro hpq
        exact hdist (i + n') (j + n') (by omega) (by omega) (by rw [hDi, hDj, hpq])
      have hpw : P.adj p w := by simpa [hDi] using P.adj_dartSeq h (i + n')
      have hqw : P.adj q w := by simpa [hDj] using P.adj_dartSeq h (j + n')
      have hwp : P.toSG.Adj w p := P.adj_symm hpw
      have hqw' : P.toSG.Adj q w := hqw
      obtain ⟨R, hR, hRw⟩ := hdelpath w (P.adj_mem' hpw) p q hpw hqw
      -- 闭迹 q → w → p → R → q
      have hT1 : (SimpleGraph.Walk.cons hwp R).IsTrail := hR.cons hwp (hRw p)
      have hT2 : (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).IsTrail := by
        refine hT1.cons hqw' ?_
        rw [SimpleGraph.Walk.edges_cons]
        intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact P.adj_ne hqw h1
          · exact hpq h1.symm
        · exact hRw q (by rwa [Sym2.eq_swap])
      obtain ⟨s, hface, hflip⟩ := P.side_of_closedTrail _ hT2
      have hEw : ∀ y, P.adj w y →
          (s(w, y) ∈ (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).edges ↔
            y = p ∨ y = q) := by
        intro y _
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
        constructor
        · rintro (hm | hm | hm)
          · rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨-, h1⟩
            · exact absurd h1.symm (P.adj_ne hqw)
            · exact Or.inr h1
          · exact Or.inl (Sym2.congr_right.1 hm)
          · exact absurd hm (hRw y)
        · rintro (rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
      have hsp : s p w = s u v := by
        have := side_dartSeq hface h (i + n'); rwa [hDi] at this
      have hsq : s q w = s u v := by
        have := side_dartSeq hface h (j + n'); rwa [hDj] at this
      -- 绕 \`w\` 从 \`rot w p\` 走到 \`q\`，中间不经过 \`E\` 的边
      have hy0 : P.adj w (P.rot w p) := P.rot_adj (P.adj_symm hpw)
      have exm : ∃ m, (P.rot w)^[m] (P.rot w p) = q := P.rot_orbit hy0 (P.adj_symm hqw)
      obtain ⟨m, hm, hmmin⟩ : ∃ m, (P.rot w)^[m] (P.rot w p) = q ∧
          ∀ m' < m, (P.rot w)^[m'] (P.rot w p) ≠ q :=
        ⟨Nat.find exm, Nat.find_spec exm, fun m' h' => Nat.find_min exm h'⟩
      have harc : ∀ m' < m, ¬ s(w, (P.rot w)^[m'] (P.rot w p)) ∈
          (SimpleGraph.Walk.cons hqw' (SimpleGraph.Walk.cons hwp R)).edges := by
        intro m' hm' hE
        rcases (hEw _ (P.rot_iterate_adj hy0 m')).1 hE with h1 | h1
        · -- 回到 \`p\`：则更早到 \`q\`
          have hfix' : (P.rot w)^[m' + 1] (P.rot w p) = P.rot w p := by
            rw [Function.iterate_succ_apply', h1]
          have e1 := hm
          rw [show m = (m - m' - 1) + (m' + 1) by omega, Function.iterate_add_apply, hfix'] at e1
          exact hmmin (m - m' - 1) (by omega) e1
        · exact hmmin m' hm' h1
      have h1 := side_arc hface hflip hy0 m harc
      rw [hm] at h1
      have h2 : s w (P.rot w p) = s p w := hface hpw
      have h3 : s w q ≠ s q w :=
        (hflip (P.adj_symm hqw)).2 ((hEw q (P.adj_symm hqw)).2 (Or.inr rfl))
      exact h3 (by rw [h1, h2, hsp, hsq])
    intro i j hi hj e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (key i j hij hj e).elim
    · exact hij
    · exact (key j i hij hi e.symm).elim

/-! ## 面圈上不交叉 -/

/-- 顶点表给出的游走（首项到末项）。 -/
def listWalk : (x : V) → (t : List V) → (x :: t).IsChain P.adj →
    P.toSG.Walk x ((x :: t).getLast (List.cons_ne_nil x t))
  | _, [], _ => SimpleGraph.Walk.nil
  | x, y :: t, h => (SimpleGraph.Walk.cons (P.toSG_adj (List.isChain_cons_cons.1 h).1)
      (listWalk y t (List.isChain_cons_cons.1 h).2)).copy rfl List.getLast_cons_cons.symm

lemma support_listWalk (x : V) (t : List V) (h : (x :: t).IsChain P.adj) :
    (P.listWalk x t h).support = x :: t := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    rw [listWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, ih]

lemma exists_walk_of_isPathFT {l : List V} {x y : V} (hl : P.IsPathFT l x y) :
    ∃ W : P.toSG.Walk x y, W.IsPath ∧ W.support = l := by
  obtain ⟨⟨hne, hch, hnd, -⟩, hh, hlast⟩ := hl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hlast
  refine ⟨(P.listWalk a t hch).copy rfl hlast, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, support_listWalk]; exact hnd
  · rw [SimpleGraph.Walk.support_copy, support_listWalk]

/-- 沿一个顶点序列 \`f\` 走 \`d\` 步的游走。 -/
def seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) :
    (m d : ℕ) → P.toSG.Walk (f m) (f (m + d))
  | _, 0 => SimpleGraph.Walk.nil
  | m, d + 1 => SimpleGraph.Walk.cons (P.toSG_adj (hf m))
      ((seqWalk f hf (m + 1) d).copy rfl (congrArg f (by omega)))

lemma mem_support_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ) (x : V) :
    x ∈ (P.seqWalk f hf m d).support ↔ ∃ t ≤ d, x = f (m + t) := by
  induction d generalizing m with
  | zero => simp [seqWalk]
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, congrArg f (by omega)⟩
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, congrArg f (by omega)⟩

lemma mem_edges_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ)
    (e : Sym2 V) :
    e ∈ (P.seqWalk f hf m d).edges ↔ ∃ t < d, e = s(f (m + t), f (m + t + 1)) := by
  induction d generalizing m with
  | zero => simp [seqWalk]
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, by rw [show m + 1 + t = m + (t + 1) by omega]⟩
    · rintro ⟨t, ht, rfl⟩
      rcases t with _ | t
      · exact Or.inl rfl
      · exact Or.inr ⟨t, by omega, by rw [show m + 1 + t = m + (t + 1) by omega]⟩

lemma isPath_seqWalk (f : ℕ → V) (hf : ∀ m, P.adj (f m) (f (m + 1))) (m d : ℕ)
    (hinj : ∀ a b, a ≤ d → b ≤ d → f (m + a) = f (m + b) → a = b) :
    (P.seqWalk f hf m d).IsPath := by
  induction d generalizing m with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ d ih =>
    simp only [seqWalk, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_copy,
      SimpleGraph.Walk.support_copy]
    refine ⟨ih (m + 1) (fun a b ha hb e => ?_), fun hm => ?_⟩
    · have := hinj (a + 1) (b + 1) (by omega) (by omega)
        (by rw [show m + (a + 1) = m + 1 + a by omega, show m + (b + 1) = m + 1 + b by omega]
            exact e)
      omega
    · obtain ⟨t, ht, e⟩ := (P.mem_support_seqWalk f hf (m + 1) d (f m)).1 hm
      have := hinj 0 (t + 1) (by omega) (by omega)
        (by rw [show m + (t + 1) = m + 1 + t by omega]; simpa using e)
      omega

/-- 两条同端点的迹的边集之和（模 2）各点度数为偶。 -/
lemma even_xor {a b : V} (W1 W2 : P.toSG.Walk a b) (h1 : W1.IsTrail) (h2 : W2.IsTrail) (v : V) :
    Even (P.verts.filter (fun u => ¬ (s(v, u) ∈ W1.edges ↔ s(v, u) ∈ W2.edges))).card := by
  classical
  have e1 := P.card_filter_edges W1 h1 v
  have e2 := P.card_filter_edges W2 h2 v
  have p1 := h1.even_countP_edges_iff v
  have p2 := h2.even_countP_edges_iff v
  have hsum : (P.verts.filter (fun u => s(v, u) ∈ W1.edges)).card +
      (P.verts.filter (fun u => s(v, u) ∈ W2.edges)).card =
      (P.verts.filter (fun u => ¬ (s(v, u) ∈ W1.edges ↔ s(v, u) ∈ W2.edges))).card +
      2 * (P.verts.filter (fun u => s(v, u) ∈ W1.edges ∧ s(v, u) ∈ W2.edges)).card := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hA : s(v, u) ∈ W1.edges <;> by_cases hB : s(v, u) ∈ W2.edges <;> simp [hA, hB]
  have hE : Even ((P.verts.filter (fun u => s(v, u) ∈ W1.edges)).card +
      (P.verts.filter (fun u => s(v, u) ∈ W2.edges)).card) := by
    rw [Nat.even_add, e1, e2]
    constructor
    · intro h; convert p2.2 (p1.1 (by convert h))
    · intro h; convert p1.2 (p2.1 (by convert h))
  rw [hsum, Nat.even_add] at hE
  exact hE.2 (even_two_mul _)

/-- 面圈上交错的四点不能用两条不交的路分别连接。 -/
theorem faceCycle_noCross {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n) {p q : List V}
    (hp : P.IsPathFT p (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 l)) : ∃ z, z ∈ p ∧ z ∈ q := by
  classical
  by_contra hdisj
  push_neg at hdisj
  obtain ⟨hadj0, -, -, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq hadj0
  -- q 与面弧 c j … c l
  obtain ⟨Wq, hWq, hWqs⟩ := P.exists_walk_of_isPathFT hq
  obtain ⟨Wp, -, hWps⟩ := P.exists_walk_of_isPathFT hp
  have hjl : j + (l - j) = l := by omega
  let WA : P.toSG.Walk (c j) (c l) := (P.seqWalk c hcadj j (l - j)).copy rfl (congrArg c hjl)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj j (l - j) (fun a b ha hb e => by
      have := hinj (j + a) (j + b) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, j ≤ t ∧ t ≤ l ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - j, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, j ≤ t ∧ t < l ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - j, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  -- 偶度边集与两侧函数
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ Wq.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ Wq.edges
      · exact Wq.adj_of_mem_edges hA
      · have hB : s(x, y) ∈ WA.edges := by
          by_contra hB; exact h (iff_of_false hA hB)
        exact WA.adj_of_mem_edges hB)
    (fun v => by convert P.even_xor Wq WA hWq.isTrail hWA.isTrail v)
  set σ := s u0 v0 with hσdef
  have hσ : ∀ m, s (c m) (c (m + 1)) = σ := fun m => side_dartSeq hface hadj0 m
  -- 不在 q 上也不在弧上的点没有 \`E\` 的边
  have hfree : ∀ x, x ∉ q → x ∉ WA.support → ∀ y, ¬ E x y := by
    intro x hxq hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ Wq.edges
    · exact hxq (hWqs ▸ Wq.fst_mem_support_of_mem_edges hA)
    · have hB : s(x, y) ∈ WA.edges := by
        by_contra hB; exact hE (iff_of_false hA hB)
      exact hxA (WA.fst_mem_support_of_mem_edges hB)
  have hcjq : c j ∈ q := hWqs ▸ Wq.start_mem_support
  have hclq : c l ∈ q := hWqs ▸ Wq.end_mem_support
  -- 弧内部的点 \`c t\`：\`E\` 的边恰为 \`c (t-1)\`、\`c (t+1)\`
  have hmid : ∀ t, j < t → t < l → c t ∉ q → ∀ y,
      (E (c t) y ↔ y = c (t - 1) ∨ y = c (t + 1)) := by
    intro t h1 h2 hq' y
    have hnq : s(c t, y) ∉ Wq.edges := fun hm => hq' (hWqs ▸ Wq.fst_mem_support_of_mem_edges hm)
    simp only [E, hnq, false_iff, not_not, edgeA]
    constructor
    · rintro ⟨m, hm1, hm2, hm⟩
      rcases Sym2.eq_iff.1 hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := hinj t m (by omega) (by omega) e1; subst this; exact Or.inr e2
      · have := hinj t (m + 1) (by omega) (by omega) e1
        subst this; exact Or.inl (by rw [e2]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨t - 1, by omega, by omega, by
          rw [show t - 1 + 1 = t by omega, Sym2.eq_swap]⟩
      · exact ⟨t, by omega, by omega, rfl⟩
  -- 沿 p 走
  have claim : ∀ (L : List V) (x : V), (x :: L).IsChain P.adj → (∀ z ∈ x :: L, z ∉ q) →
      x ∉ WA.support → (∀ y, P.adj x y → s x y = σ) →
      (∃ z ∈ x :: L, ∃ t, j < t ∧ t < l ∧ z = c t) → False := by
    intro L
    induction L with
    | nil =>
      intro x _ _ hxA _ hz
      obtain ⟨z, hz, t, h1, h2, rfl⟩ := hz
      rw [List.mem_singleton] at hz
      subst hz
      exact hxA ((memA _).2 ⟨t, by omega, by omega, rfl⟩)
    | cons y L ih =>
      intro x hch hnq hxA hxs hz
      have hxy : P.adj x y := (List.isChain_cons_cons.1 hch).1
      have hyx : s y x = σ := by
        rw [side_symm_of_not hflip hxy (hfree x (hnq x (by simp)) hxA y)]; exact hxs y hxy
      have hyq : y ∉ q := hnq y (by simp)
      by_cases hyo : ∃ t, j < t ∧ t < l ∧ y = c t
      · obtain ⟨t, h1, h2, rfl⟩ := hyo
        have ht1 : P.adj (c t) (c (t - 1)) := by
          have := hcadj (t - 1); rw [show t - 1 + 1 = t by omega] at this; exact P.adj_symm this
        have hrot : P.rot (c t) (c (t - 1)) = c (t + 1) := by
          have := P.rot_faceSeq u0 v0 (t - 1)
          rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at this
          exact this
        have hxne : x ≠ c (t + 1) := by
          rintro rfl; exact hxA ((memA _).2 ⟨t + 1, by omega, by omega, rfl⟩)
        have := side_two hface hflip ht1 (P.adj_symm hxy)
          (fun w _ => hmid t h1 h2 hyq w) hrot hxne
        rw [hyx, hσ t] at this
        cases σ <;> simp at this
      · have hyA : y ∉ WA.support := by
          intro hyA
          obtain ⟨t, h1, h2, rfl⟩ := (memA _).1 hyA
          rcases Nat.lt_or_ge j t with h1' | h1'
          · rcases Nat.lt_or_ge t l with h2' | h2'
            · exact hyo ⟨t, h1', h2', rfl⟩
            · exact hyq (by rw [show t = l by omega]; exact hclq)
          · exact hyq (by rw [show t = j by omega]; exact hcjq)
        refine ih y (List.isChain_cons_cons.1 hch).2 (fun z hz => hnq z (by simp [hz])) hyA
          (fun z hz => by
            rw [side_const hface hflip (P.adj_symm hxy) hz (fun w _ => hfree y hyq hyA w)]
            exact hyx) ?_
        obtain ⟨z, hz, hzo⟩ := hz
        rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨t, h1, h2, rfl⟩ := hzo
          exact absurd ((memA _).2 ⟨t, by omega, by omega, rfl⟩) hxA
        · exact ⟨z, hz, hzo⟩
  -- 应用于 p
  obtain ⟨⟨hne, hch, -, -⟩, hh, -⟩ := hp
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hxq : ∀ z ∈ c i :: L, z ∉ q := fun z hz hzq => hdisj z hz hzq
  have hxA : c i ∉ WA.support := by
    intro hm
    obtain ⟨t, h1, h2, e⟩ := (memA _).1 hm
    have := hinj i t (by omega) (by omega) e
    omega
  have hxs : ∀ y, P.adj (c i) y → s (c i) y = σ := by
    intro y hy
    rw [side_const hface hflip (hcadj i) hy (fun w _ => hfree _ (hxq _ (by simp)) hxA w)]
    exact hσ i
  refine claim L (c i) hch hxq hxA hxs ⟨c k, ?_, k, hjk, hkl, rfl⟩
  rw [← hWps]; exact Wp.end_mem_support

end PGraph

end GNW
