module

public import GNW.Embedding
public import GNW.EmbeddingCount

@[expose] public section

/-!
# 旋转系统给出的组合地图：顶点数、边数、Euler 示性数与连通性

对简单图 `G` 上的旋转系统 `ρ`，`ρ.toCMap` 的半边集合是 `G.Dart`，`σ = ρ.σ`，`α = Dart.symm`。

* `σ` 的轨道与尾顶点 `Dart.fst` 一一对应（`ρ.vertexEquiv`），所以没有孤立点时
  `ρ.toCMap.numV = Nat.card V`（`numV_toCMap`）。
* `α` 的轨道与 `Dart.edge` 一一对应（`ρ.edgeEquiv`），所以 `ρ.toCMap.numE = Nat.card G.edgeSet`
  （`numE_toCMap`）。
* 于是没有孤立点时 `ρ.euler = ρ.toCMap.euler`（`euler_eq_toCMap_euler`）。
* `G` 连通推出 `ρ.toCMap` 连通（`toCMap_connected_of_connected`）；反过来，`ρ.toCMap` 连通且
  没有孤立点（且 `V` 非空）推出 `G` 连通（`connected_of_toCMap_connected`）。
* 连通且顶点数 `≥ 2` 的图没有孤立点（`SimpleGraph.Connected.exists_adj_of_two_le_card`）。
-/

open Equiv Function

namespace GNW

/-- 在置换 `f` 下不变的函数在同一轨道上取同一值。 -/
lemma sameCycle_invariant {α β : Type*} {f : Perm α} (P : α → β)
    (hP : ∀ x, P (f x) = P x) {x y : α} (h : f.SameCycle x y) : P x = P y := by
  have hn : ∀ n : ℕ, ∀ z, P ((f ^ n) z) = P z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ', Perm.mul_apply, hP, ih]
  obtain ⟨i, rfl⟩ := h
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast]
    have := hn n ((f ^ n)⁻¹ x)
    simpa using this

namespace CMap

variable {D : Type*} (M : CMap D)

/-- 沿 `σ` 前进 `n` 步可以到达。 -/
lemma reach_σ_pow (d : D) (n : ℕ) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d ((M.σ ^ n) d) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (Or.inl rfl)

/-- 有限半边集合上，同一个 `σ` 轨道里的半边可以用 `σ` 的前进步互相到达。 -/
lemma reach_of_sameCycle_σ [Finite D] {d e : D} (h : M.σ.SameCycle d e) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e := by
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
  exact M.reach_σ_pow d n

/-- 一步 `α`。 -/
lemma reach_α (d : D) :
    Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d (M.α d) :=
  Relation.ReflTransGen.single (Or.inr rfl)

end CMap

end GNW

namespace SimpleGraph

open GNW

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)

@[simp] lemma toCMap_σ : ρ.toCMap.σ = ρ.σ := rfl

@[simp] lemma toCMap_α_apply (d : G.Dart) : ρ.toCMap.α d = d.symm := rfl

/-! ## 顶点 -/

/-- 同一个 `σ` 轨道里的半边有同一个尾。 -/
lemma fst_eq_of_sameCycle {d e : G.Dart} (h : ρ.σ.SameCycle d e) : d.fst = e.fst :=
  GNW.sameCycle_invariant (fun d : G.Dart => d.fst) ρ.fst_σ h

lemma sameCycle_iff_fst_eq (d e : G.Dart) : ρ.σ.SameCycle d e ↔ d.fst = e.fst :=
  ⟨ρ.fst_eq_of_sameCycle, ρ.sameCycle d e⟩

/-- 地图的顶点（`σ` 轨道）到图的顶点：取尾。 -/
def vertexToV : ρ.toCMap.Vertex → V :=
  Quotient.lift (s := ρ.toCMap.vertexSetoid) (fun d : G.Dart => d.fst)
    (fun _ _ h => ρ.fst_eq_of_sameCycle h)

@[simp] lemma vertexToV_vert (d : G.Dart) : ρ.vertexToV (ρ.toCMap.vert d) = d.fst := rfl

lemma vertexToV_injective : Injective ρ.vertexToV := by
  intro a b h
  obtain ⟨d, rfl⟩ := ρ.toCMap.vert_surjective a
  obtain ⟨e, rfl⟩ := ρ.toCMap.vert_surjective b
  rw [CMap.vert_eq_iff]
  exact (ρ.sameCycle_iff_fst_eq d e).2 h

lemma vertexToV_surjective (hiso : ∀ v, ∃ w, G.Adj v w) : Surjective ρ.vertexToV := by
  intro v
  obtain ⟨w, hw⟩ := hiso v
  exact ⟨ρ.toCMap.vert ⟨(v, w), hw⟩, rfl⟩

/-- 地图里半边的头对应图里半边的终点。 -/
@[simp] lemma vertexToV_head (d : G.Dart) : ρ.vertexToV (ρ.toCMap.head d) = d.snd := rfl

lemma vert_eq_vert_iff (d e : G.Dart) : ρ.toCMap.vert d = ρ.toCMap.vert e ↔ d.fst = e.fst := by
  rw [CMap.vert_eq_iff]; exact ρ.sameCycle_iff_fst_eq d e

lemma head_eq_vert_iff (d e : G.Dart) : ρ.toCMap.head d = ρ.toCMap.vert e ↔ d.snd = e.fst :=
  ρ.vert_eq_vert_iff d.symm e

/-- 地图的底图邻接就是图的邻接（经由 `vertexToV`；不需要无孤立点）。 -/
lemma toCMap_adj_iff_vertexToV (a b : ρ.toCMap.Vertex) :
    ρ.toCMap.Adj a b ↔ G.Adj (ρ.vertexToV a) (ρ.vertexToV b) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact d.adj
  · intro h
    refine ⟨⟨(ρ.vertexToV a, ρ.vertexToV b), h⟩, ?_, ?_⟩
    · apply ρ.vertexToV_injective; rfl
    · apply ρ.vertexToV_injective; rfl

@[simp] lemma toCMap_adj_vert_iff (d e : G.Dart) :
    ρ.toCMap.Adj (ρ.toCMap.vert d) (ρ.toCMap.vert e) ↔ G.Adj d.fst e.fst :=
  ρ.toCMap_adj_iff_vertexToV _ _

/-- 没有孤立点时，地图的顶点与图的顶点一一对应（`vert d ↦ d.fst`）。 -/
noncomputable def vertexEquiv (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.toCMap.Vertex ≃ V :=
  Equiv.ofBijective ρ.vertexToV ⟨ρ.vertexToV_injective, ρ.vertexToV_surjective hiso⟩

section vertexEquiv

variable (hiso : ∀ v, ∃ w, G.Adj v w)

lemma vertexEquiv_apply (a : ρ.toCMap.Vertex) : ρ.vertexEquiv hiso a = ρ.vertexToV a := rfl

@[simp] lemma vertexEquiv_vert (d : G.Dart) : ρ.vertexEquiv hiso (ρ.toCMap.vert d) = d.fst := rfl

@[simp] lemma vertexEquiv_head (d : G.Dart) : ρ.vertexEquiv hiso (ρ.toCMap.head d) = d.snd := rfl

@[simp] lemma vertexEquiv_symm_fst (d : G.Dart) :
    (ρ.vertexEquiv hiso).symm d.fst = ρ.toCMap.vert d :=
  (Equiv.symm_apply_eq _).2 rfl

@[simp] lemma vertexEquiv_symm_snd (d : G.Dart) :
    (ρ.vertexEquiv hiso).symm d.snd = ρ.toCMap.head d :=
  (Equiv.symm_apply_eq _).2 rfl

/-- 地图的底图邻接对应图的邻接。 -/
lemma toCMap_adj_iff (a b : ρ.toCMap.Vertex) :
    ρ.toCMap.Adj a b ↔ G.Adj (ρ.vertexEquiv hiso a) (ρ.vertexEquiv hiso b) :=
  ρ.toCMap_adj_iff_vertexToV a b

@[simp] lemma toCMap_adj_symm_iff (u v : V) :
    ρ.toCMap.Adj ((ρ.vertexEquiv hiso).symm u) ((ρ.vertexEquiv hiso).symm v) ↔ G.Adj u v := by
  rw [ρ.toCMap_adj_iff hiso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end vertexEquiv

/-- 没有孤立点时，地图的顶点数等于图的顶点数。 -/
theorem numV_toCMap (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.toCMap.numV = Nat.card V :=
  Nat.card_congr (ρ.vertexEquiv hiso)

/-! ## 边 -/

lemma sameCycle_α_iff (d e : G.Dart) : ρ.toCMap.α.SameCycle d e ↔ d.edge = e.edge := by
  constructor
  · intro h
    exact GNW.sameCycle_invariant Dart.edge (fun x => by simp) h
  · intro h
    rcases (dart_edge_eq_iff d e).1 h with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · have := (Perm.SameCycle.refl ρ.toCMap.α e.symm).apply_right
      simpa using this

/-- 地图的边（`α` 轨道）到图的边。 -/
def edgeToSet : ρ.toCMap.Edge → G.edgeSet :=
  Quotient.lift (s := ρ.toCMap.edgeSetoid) (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩)
    (fun _ _ h => Subtype.ext ((ρ.sameCycle_α_iff _ _).1 h))

@[simp] lemma edgeToSet_edge (d : G.Dart) :
    ρ.edgeToSet (ρ.toCMap.edge d) = ⟨d.edge, d.edge_mem⟩ := rfl

lemma edgeToSet_injective : Injective ρ.edgeToSet := by
  intro a b h
  obtain ⟨d, rfl⟩ := ρ.toCMap.edge_surjective a
  obtain ⟨e, rfl⟩ := ρ.toCMap.edge_surjective b
  rw [CMap.edge_eq_iff]
  rw [edgeToSet_edge, edgeToSet_edge] at h
  exact (ρ.sameCycle_α_iff d e).2 (congrArg Subtype.val h)

lemma edgeToSet_surjective : Surjective ρ.edgeToSet := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    exact ⟨ρ.toCMap.edge ⟨(a, b), (mem_edgeSet G).1 he⟩, rfl⟩

lemma edge_eq_edge_iff (d e : G.Dart) : ρ.toCMap.edge d = ρ.toCMap.edge e ↔ d.edge = e.edge := by
  rw [CMap.edge_eq_iff]; exact ρ.sameCycle_α_iff d e

/-- 地图的边与图的边一一对应（`edge d ↦ d.edge`）。 -/
noncomputable def edgeEquiv : ρ.toCMap.Edge ≃ G.edgeSet :=
  Equiv.ofBijective ρ.edgeToSet ⟨ρ.edgeToSet_injective, ρ.edgeToSet_surjective⟩

lemma edgeEquiv_apply (a : ρ.toCMap.Edge) : ρ.edgeEquiv a = ρ.edgeToSet a := rfl

@[simp] lemma edgeEquiv_edge (d : G.Dart) :
    ρ.edgeEquiv (ρ.toCMap.edge d) = ⟨d.edge, d.edge_mem⟩ := rfl

@[simp] lemma coe_edgeEquiv_edge (d : G.Dart) :
    (ρ.edgeEquiv (ρ.toCMap.edge d) : Sym2 V) = d.edge := rfl

@[simp] lemma edgeEquiv_symm_edge (d : G.Dart) :
    ρ.edgeEquiv.symm ⟨d.edge, d.edge_mem⟩ = ρ.toCMap.edge d :=
  (Equiv.symm_apply_eq _).2 rfl

/-- 地图的边数等于图的边数。 -/
theorem numE_toCMap : ρ.toCMap.numE = Nat.card G.edgeSet :=
  Nat.card_congr ρ.edgeEquiv

/-! ## Euler 示性数 -/

/-- 没有孤立点时，旋转系统的 Euler 示性数与地图的 Euler 示性数相同。 -/
theorem euler_eq_toCMap_euler (hiso : ∀ v, ∃ w, G.Adj v w) : ρ.euler = ρ.toCMap.euler := by
  rw [RotationSystem.euler, CMap.euler, ρ.numV_toCMap hiso, ρ.numE_toCMap]
  rfl

/-! ## 连通性 -/

/-- 地图里的一步可达只沿图的边走：沿 `σ` 不动尾，沿 `α` 走到相邻顶点。 -/
lemma reachable_of_reach {d e : G.Dart}
    (h : Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e) :
    G.Reachable d.fst e.fst := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hst ih =>
    rename_i b c _
    rcases hst with rfl | rfl
    · rw [toCMap_σ, ρ.fst_σ]; exact ih
    · rw [toCMap_α_apply, Dart.symm_toProd, Prod.fst_swap]
      exact ih.trans b.adj.reachable

/-- 地图连通且图没有孤立点时，图是预连通的。 -/
theorem preconnected_of_toCMap_connected (h : ρ.toCMap.Connected)
    (hiso : ∀ v, ∃ w, G.Adj v w) : G.Preconnected := by
  intro u v
  obtain ⟨u', hu⟩ := hiso u
  obtain ⟨v', hv⟩ := hiso v
  exact ρ.reachable_of_reach (h ⟨(u, u'), hu⟩ ⟨(v, v'), hv⟩)

/-- 地图连通、图没有孤立点且顶点集非空时，图连通。 -/
theorem connected_of_toCMap_connected [Nonempty V] (h : ρ.toCMap.Connected)
    (hiso : ∀ v, ∃ w, G.Adj v w) : G.Connected :=
  (connected_iff G).2 ⟨ρ.preconnected_of_toCMap_connected h hiso, inferInstance⟩

section Finite

variable [Fintype V] [DecidableRel G.Adj]

/-- 尾相同的两个半边可以用 `σ` 的前进步互相到达。 -/
lemma reach_of_fst_eq {d e : G.Dart} (h : d.fst = e.fst) :
    Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e :=
  ρ.toCMap.reach_of_sameCycle_σ (ρ.sameCycle d e h)

/-- 图预连通时地图连通。 -/
theorem toCMap_connected_of_preconnected (hG : G.Preconnected) : ρ.toCMap.Connected := by
  intro d e
  obtain ⟨p⟩ := hG d.fst e.fst
  suffices H : ∀ (u w : V) (_ : G.Walk u w) (d e : G.Dart), d.fst = u → e.fst = w →
      Relation.ReflTransGen (fun x y => y = ρ.toCMap.σ x ∨ y = ρ.toCMap.α x) d e from
    H _ _ p d e rfl rfl
  intro u w p
  induction p with
  | nil =>
    intro d e hd he
    exact ρ.reach_of_fst_eq (hd.trans he.symm)
  | @cons u v w huv p ih =>
    intro d e hd he
    let d0 : G.Dart := ⟨(u, v), huv⟩
    exact ((ρ.reach_of_fst_eq (d := d) (e := d0) hd).trans (ρ.toCMap.reach_α d0)).trans
      (ih d0.symm e rfl he)

/-- 图连通时地图连通。 -/
theorem toCMap_connected_of_connected (hG : G.Connected) : ρ.toCMap.Connected :=
  ρ.toCMap_connected_of_preconnected hG.preconnected

/-- 没有孤立点且顶点集非空时：图连通当且仅当地图连通。 -/
theorem connected_iff_toCMap_connected [Nonempty V] (hiso : ∀ v, ∃ w, G.Adj v w) :
    G.Connected ↔ ρ.toCMap.Connected :=
  ⟨ρ.toCMap_connected_of_connected, fun h => ρ.connected_of_toCMap_connected h hiso⟩

end Finite

end RotationSystem

/-! ## 连通且至少两个顶点的图没有孤立点 -/

/-- 连通且顶点数 `≥ 2` 的图没有孤立点。 -/
theorem Connected.exists_adj_of_two_le_card {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (hV : 2 ≤ Nat.card V) (v : V) : ∃ w, G.Adj v w := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v u
  cases p with
  | nil => exact absurd rfl hu
  | cons h _ => exact ⟨_, h⟩

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)

/-- 连通且顶点数 `≥ 2` 时，地图的顶点数等于图的顶点数。 -/
theorem numV_toCMap_of_connected (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    ρ.toCMap.numV = Nat.card V :=
  ρ.numV_toCMap (hG.exists_adj_of_two_le_card hV)

/-- 连通且顶点数 `≥ 2` 时，旋转系统的 Euler 示性数与地图的 Euler 示性数相同。 -/
theorem euler_eq_toCMap_euler_of_connected (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    ρ.euler = ρ.toCMap.euler :=
  ρ.euler_eq_toCMap_euler (hG.exists_adj_of_two_le_card hV)

end RotationSystem

end SimpleGraph
