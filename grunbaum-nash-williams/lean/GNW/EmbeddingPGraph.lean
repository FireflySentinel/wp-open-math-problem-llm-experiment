module

public import GNW.Embedding
public import GNW.EmbeddingCount
public import GNW.PlanarBasic
public import GNW.DiscJordan
public import GNW.EmbeddingApex
public import GNW.DiscPG

@[expose] public section

/-!
# 简单球面地图转成 `PGraph`

* `CMap.IsSimple`：没有自环、没有重边的组合地图。
* `CMap.toPGraph`：简单球面地图给出顶点类型 `M.Vertex` 上的 `PGraph`：顶点集为全体，相邻为
  `M.Adj`，`rot v u = head (σ d)`（`d` 是从 `v` 到 `u` 的唯一半边）。Jordan 性质由
  `CMap.even_side` 得到。
* 面的对应：半边 `d` 对应顶点对 `(vert d, head d)`（`dartPair`），PGraph 的面置换
  `(u, v) ↦ (v, rot v u)` 对应 `φ`：`dartSeq (vert d) (head d) n = dartPair ((φ ^ n) d)`，
  `OnFace`、`DartOnFace` 就是 `M.face` 相同。
* 加中心点得到盘：`addApex_isSimple`（简单地图向两两不同的顶点加中心点仍简单）；
  `apexIncl` 把原来的顶点嵌进新地图，`apexVertex` 是中心点；`apexPDisc` 是简单球面地图加中心点
  得到的 `PDisc`，第 `i` 个端点 `apexEnd c i` 是 `c (-i)` 所在的顶点（反向编号，使
  `rot ω (t i) = t (i + 1)`）；`apexPDisc_seg` 写出第 `i` 段盘边露出的点。
-/

open Equiv Function

namespace GNW.CMap

variable {D : Type*} (M : CMap D)

/-! ## 简单地图 -/

/-- 简单地图：没有自环，没有重边（同尾同头的半边只有一个）。 -/
structure IsSimple : Prop where
  head_ne : ∀ d, M.head d ≠ M.vert d
  eq_of_vert_head : ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e

@[simp] lemma vert_α (d : D) : M.vert (M.α d) = M.head d := rfl

@[simp] lemma head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [head]

lemma vert_φ (d : D) : M.vert (M.φ d) = M.head d := by
  simp [φ_apply]

lemma vert_σ_pow (n : ℕ) (d : D) : M.vert ((M.σ ^ n) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 ((Perm.SameCycle.refl _ d).pow_right).symm

lemma face_φ_pow (n : ℕ) (d : D) : M.face ((M.φ ^ n) d) = M.face d :=
  (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ d).pow_right).symm

lemma adj_vert_head (d : D) : M.Adj (M.vert d) (M.head d) := ⟨d, rfl, rfl⟩

variable {M}

namespace IsSimple

variable (hS : M.IsSimple)
include hS

lemma eq_of_adj {d : D} (h : M.Adj (M.vert d) (M.head d)) : h.choose = d :=
  hS.eq_of_vert_head _ _ h.choose_spec.1 h.choose_spec.2

lemma adj_irrefl (v : M.Vertex) : ¬ M.Adj v v := by
  rintro ⟨d, rfl, h⟩
  exact hS.head_ne d h

end IsSimple

lemma adj_symm {v u : M.Vertex} (h : M.Adj v u) : M.Adj u v := by
  obtain ⟨d, rfl, rfl⟩ := h
  exact ⟨M.α d, rfl, M.head_α d⟩

/-! ## 旋转 -/

variable (M) in
open Classical in
/-- `PGraph` 的旋转：`v`、`u` 相邻时为 `head (σ d)`，`d` 是从 `v` 到 `u` 的半边；否则取 `u`。 -/
noncomputable def pRot (v u : M.Vertex) : M.Vertex :=
  if h : M.Adj v u then M.head (M.σ h.choose) else u

lemma pRot_of_not {v u : M.Vertex} (h : ¬ M.Adj v u) : M.pRot v u = u := by
  rw [pRot, dite_eq_right h]

lemma IsSimple.pRot_dart (hS : M.IsSimple) (d : D) :
    M.pRot (M.vert d) (M.head d) = M.head (M.σ d) := by
  rw [pRot, dite_eq_left (M.adj_vert_head d), hS.eq_of_adj]

lemma IsSimple.pRot_adj (hS : M.IsSimple) {v u : M.Vertex} (h : M.Adj v u) :
    M.Adj v (M.pRot v u) := by
  obtain ⟨d, rfl, rfl⟩ := h
  rw [hS.pRot_dart]
  exact ⟨M.σ d, M.vert_σ d, rfl⟩

lemma IsSimple.pRot_inj (hS : M.IsSimple) {v u w : M.Vertex} (hu : M.Adj v u) (hw : M.Adj v w)
    (h : M.pRot v u = M.pRot v w) : u = w := by
  obtain ⟨d, rfl, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := hw
  rw [hS.pRot_dart, ← he, hS.pRot_dart] at h
  have : M.σ d = M.σ e := hS.eq_of_vert_head _ _ (by rw [M.vert_σ, M.vert_σ, he]) h
  rw [M.σ.injective this]

lemma IsSimple.pRot_iterate (hS : M.IsSimple) (d : D) (n : ℕ) :
    (M.pRot (M.vert d))^[n] (M.head d) = M.head ((M.σ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, ← M.vert_σ_pow n d, hS.pRot_dart, pow_succ', Perm.mul_apply]

lemma IsSimple.pRot_orbit [Finite D] (hS : M.IsSimple) {v u w : M.Vertex} (hu : M.Adj v u)
    (hw : M.Adj v w) : ∃ n, (M.pRot v)^[n] u = w := by
  obtain ⟨d, rfl, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := hw
  obtain ⟨n, hn⟩ := ((M.vert_eq_iff d e).1 he.symm).exists_nat_pow_eq
  exact ⟨n, by rw [hS.pRot_iterate, hn]⟩

/-! ## Jordan 性质 -/

section Jordan

open Classical in
/-- 由半边上的侧函数得到顶点对上的侧函数。 -/
noncomputable def pairSide (s : D → Prop) (u v : M.Vertex) : Bool :=
  if h : M.Adj u v then @decide (s h.choose) (Classical.dec _) else false

lemma IsSimple.pairSide_dart (hS : M.IsSimple) (s : D → Prop) (d : D) :
    M.pairSide s (M.vert d) (M.head d) = @decide (s d) (Classical.dec _) := by
  rw [pairSide, dite_eq_left (M.adj_vert_head d)]
  congr 1
  exact congrArg s (hS.eq_of_adj _)

lemma IsSimple.pairSide_dart_rev (hS : M.IsSimple) (s : D → Prop) (d : D) :
    M.pairSide s (M.head d) (M.vert d) = @decide (s (M.α d)) (Classical.dec _) := by
  have := hS.pairSide_dart s (M.α d)
  rwa [M.head_α] at this

/-- 简单球面地图的 Jordan 性质（`PGraph.jordan` 的形式）。 -/
theorem IsSimple.jordan [Fintype D] [DecidableEq D] (hS : M.IsSimple) (hs : M.IsSphere)
    (E : M.Vertex → M.Vertex → Prop) (hEs : ∀ {u v}, E u v → E v u) (hEadj : ∀ {u v}, E u v → M.Adj u v)
    (hEv : ∀ v, ∃ F : Finset M.Vertex, (∀ u, u ∈ F ↔ E v u) ∧ Even F.card) :
    ∃ s : M.Vertex → M.Vertex → Bool, (∀ {u v}, M.Adj u v → s v (M.pRot v u) = s u v) ∧
      (∀ {u v}, M.Adj u v → (s u v ≠ s v u ↔ E u v)) := by
  classical
  let Ed : Finset D := Finset.univ.filter fun d => E (M.vert d) (M.head d)
  have hmem : ∀ d, d ∈ Ed ↔ E (M.vert d) (M.head d) := fun d => by simp [Ed]
  have hEα : ∀ d ∈ Ed, M.α d ∈ Ed := by
    intro d hd
    rw [hmem] at hd ⊢
    rw [vert_α, head_α]
    exact hEs hd
  have hev : ∀ v, Even (Ed.filter fun d => M.vert d = v).card := by
    intro v
    obtain ⟨F, hF, hFe⟩ := hEv v
    convert hFe using 1
    refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, hmem] at hd
      rw [hF, ← hd.2]
      exact hd.1
    · intro d₁ h₁ d₂ h₂ h
      rw [Finset.mem_filter] at h₁ h₂
      exact hS.eq_of_vert_head _ _ (h₁.2.trans h₂.2.symm) h
    · intro u hu
      rw [hF] at hu
      obtain ⟨d, hd, rfl⟩ := hEadj hu
      refine ⟨d, ?_, rfl⟩
      rw [Finset.mem_filter, hmem, hd]
      exact ⟨hu, rfl⟩
  obtain ⟨s, hsφ, hsE⟩ := M.even_side hs Ed hEα hev
  refine ⟨M.pairSide s, ?_, ?_⟩
  · rintro _ _ ⟨d, rfl, rfl⟩
    have h1 : M.pRot (M.head d) (M.vert d) = M.head (M.φ d) := by
      have := hS.pRot_dart (M.α d)
      rwa [M.head_α] at this
    rw [h1, hS.pairSide_dart s d, ← M.vert_φ d, hS.pairSide_dart s (M.φ d)]
    simp only [decide_eq_decide]
    exact hsφ d
  · rintro _ _ ⟨d, rfl, rfl⟩
    rw [hS.pairSide_dart s d, hS.pairSide_dart_rev s d, ← hmem, hsE d]
    by_cases h1 : s d <;> by_cases h2 : s (M.α d) <;> simp [h1, h2]

end Jordan

/-! ## 转成 `PGraph` -/

section ToPGraph

variable [Fintype D] [DecidableEq D]

variable (M) in
/-- 简单球面地图给出的 `PGraph`：顶点集为全体，相邻为 `M.Adj`，旋转为 `pRot`。 -/
noncomputable def toPGraph (hS : M.IsSimple) (hs : M.IsSphere) : PGraph M.Vertex where
  verts := Finset.univ
  adj := M.Adj
  adj_symm := adj_symm
  adj_irrefl := hS.adj_irrefl
  adj_mem := fun _ => Finset.mem_univ _
  rot := M.pRot
  rot_adj := hS.pRot_adj
  rot_inj := hS.pRot_inj
  rot_orbit := hS.pRot_orbit
  jordan := by
    intro E hEs hEadj hEv
    exact hS.jordan hs E hEs hEadj fun v =>
      ⟨_, fun u => by simp, hEv v⟩

variable (hS : M.IsSimple) (hs : M.IsSphere)

@[simp] lemma toPGraph_verts : (M.toPGraph hS hs).verts = Finset.univ := rfl
@[simp] lemma toPGraph_adj : (M.toPGraph hS hs).adj = M.Adj := rfl
@[simp] lemma toPGraph_rot : (M.toPGraph hS hs).rot = M.pRot := rfl

/-- 顶点数就是 `numV`。 -/
lemma toPGraph_card_verts : (M.toPGraph hS hs).verts.card = M.numV := by
  rw [toPGraph_verts, Finset.card_univ, numV, Nat.card_eq_fintype_card]

/-- 从 `vert d` 到 `head d` 的半边在 `rot` 下转到 `σ d`。 -/
lemma toPGraph_rot_dart (d : D) :
    (M.toPGraph hS hs).rot (M.vert d) (M.head d) = M.head (M.σ d) := hS.pRot_dart d

open Classical in
/-- `PGraph` 里 `v` 的度等于 `v` 处的半边数。 -/
lemma toPGraph_degree (v : M.Vertex) :
    ((M.toPGraph hS hs).verts.filter fun u => (M.toPGraph hS hs).adj v u).card =
      (Finset.univ.filter fun d => M.vert d = v).card := by
  symm
  refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [toPGraph_verts, toPGraph_adj, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, d, hd.2, rfl⟩
  · intro d₁ h₁ d₂ h₂ h
    rw [Finset.mem_filter] at h₁ h₂
    exact hS.eq_of_vert_head _ _ (h₁.2.trans h₂.2.symm) h
  · intro u hu
    rw [toPGraph_verts, toPGraph_adj, Finset.mem_filter] at hu
    obtain ⟨d, hd, rfl⟩ := hu.2
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩

/-- 地图连通则 `PGraph` 连通。 -/
theorem toPGraph_connected : (M.toPGraph hS hs).Connected := by
  rintro u - v -
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  induction hs.1 d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    rcases hxy with rfl | rfl
    · rwa [M.vert_σ]
    · refine ih.tail ⟨M.adj_vert_head _, ?_, ?_⟩ <;> simp

end ToPGraph

/-! ## 面的对应 -/

section Faces

variable (M) in
/-- 半边 `d` 在 `PGraph` 里对应的顶点对 `(vert d, head d)`。 -/
def dartPair (d : D) : M.Vertex × M.Vertex := (M.vert d, M.head d)

@[simp] lemma dartPair_fst (d : D) : (M.dartPair d).1 = M.vert d := rfl
@[simp] lemma dartPair_snd (d : D) : (M.dartPair d).2 = M.head d := rfl

lemma IsSimple.dartPair_injective (hS : M.IsSimple) : Injective M.dartPair := fun d e h =>
  hS.eq_of_vert_head d e (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma adj_iff_exists_dartPair {u v : M.Vertex} : M.Adj u v ↔ ∃ d, M.dartPair d = (u, v) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩; exact ⟨d, rfl⟩
  · rintro ⟨d, h⟩
    exact ⟨d, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- 反向半边对应反向的顶点对。 -/
lemma dartPair_α (d : D) : M.dartPair (M.α d) = (M.head d, M.vert d) := by
  simp [dartPair]

/-- 面置换对应 `φ`：`(u, v) ↦ (v, rot v u)`。 -/
lemma IsSimple.dartPair_φ (hS : M.IsSimple) (d : D) :
    M.dartPair (M.φ d) = ((M.dartPair d).2, M.pRot (M.dartPair d).2 (M.dartPair d).1) := by
  have := hS.pRot_dart (M.α d)
  rw [M.head_α] at this
  simp only [dartPair, M.vert_φ, Prod.mk.injEq, true_and]
  rw [← M.vert_α d, this, φ_apply]

variable [Fintype D] [DecidableEq D] (hS : M.IsSimple) (hs : M.IsSphere)

/-- `PGraph` 的面游走就是 `φ` 的幂。 -/
theorem toPGraph_dartSeq (d : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = M.dartPair ((M.φ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PGraph.dartSeq, ih, pow_succ', Perm.mul_apply, hS.dartPair_φ]
    rfl

theorem toPGraph_faceSeq (d : D) (n : ℕ) :
    (M.toPGraph hS hs).faceSeq (M.vert d) (M.head d) n = M.vert ((M.φ ^ n) d) := by
  rw [PGraph.faceSeq, toPGraph_dartSeq]
  rfl

/-- 面游走第 `n` 步落在半边 `e` 上当且仅当 `(φ ^ n) d = e`。 -/
theorem toPGraph_dartSeq_eq_iff (d e : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = M.dartPair e ↔ (M.φ ^ n) d = e := by
  rw [toPGraph_dartSeq]
  exact hS.dartPair_injective.eq_iff

/-- 面游走第 `n` 步回到出发的半边当且仅当 `(φ ^ n) d = d`。 -/
theorem toPGraph_dartSeq_eq_self_iff (d : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = (M.vert d, M.head d) ↔
      (M.φ ^ n) d = d :=
  toPGraph_dartSeq_eq_iff hS hs d d n

/-- 半边 `(a, b)` 在 `(vert d, head d)` 所在的面上，当且仅当有与 `d` 同面的半边 `e` 从 `a` 到 `b`。 -/
theorem toPGraph_dartOnFace_iff (d : D) (a b : M.Vertex) :
    (M.toPGraph hS hs).DartOnFace (M.vert d) (M.head d) a b ↔
      ∃ e, M.face e = M.face d ∧ M.vert e = a ∧ M.head e = b := by
  constructor
  · rintro ⟨n, hn⟩
    rw [toPGraph_dartSeq] at hn
    exact ⟨(M.φ ^ n) d, M.face_φ_pow n d, congrArg Prod.fst hn, congrArg Prod.snd hn⟩
  · rintro ⟨e, he, rfl, rfl⟩
    obtain ⟨n, hn⟩ := ((M.face_eq_iff d e).1 he.symm).exists_nat_pow_eq
    exact ⟨n, by rw [toPGraph_dartSeq, hn]; rfl⟩

/-- 顶点 `x` 在 `(vert d, head d)` 所在的面上，当且仅当有与 `d` 同面的半边以 `x` 为尾。 -/
theorem toPGraph_onFace_iff (d : D) (x : M.Vertex) :
    (M.toPGraph hS hs).OnFace (M.vert d) (M.head d) x ↔ ∃ e, M.face e = M.face d ∧ M.vert e = x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [toPGraph_faceSeq] at hn
    exact ⟨(M.φ ^ n) d, M.face_φ_pow n d, hn⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨n, hn⟩ := ((M.face_eq_iff d e).1 he.symm).exists_nat_pow_eq
    exact ⟨n, by rw [toPGraph_faceSeq, hn]⟩

/-- 两个半边在 `PGraph` 里在同一个面上当且仅当它们在 `M` 里同面。 -/
theorem toPGraph_dartOnFace_dart_iff (d e : D) :
    (M.toPGraph hS hs).DartOnFace (M.vert d) (M.head d) (M.vert e) (M.head e) ↔
      M.face e = M.face d := by
  rw [toPGraph_dartOnFace_iff]
  constructor
  · rintro ⟨e', he', h1, h2⟩
    rw [← hS.eq_of_vert_head _ _ h1 h2]; exact he'
  · intro h; exact ⟨e, h, rfl, rfl⟩

end Faces

/-! ## 加中心点得到盘 -/

section Apex

set_option linter.unusedSectionVars false

variable (M) [Fintype D] [DecidableEq D] {m : ℕ} {c : Fin (m + 1) → D}

omit [Fintype D] [DecidableEq D] in
lemma vert_out (v : M.Vertex) : M.vert v.out = v := Quotient.out_eq v

lemma injective_of_vert_comp (hcv : Injective fun i => M.vert (c i)) : Injective c :=
  fun i j h => hcv (by simp only [h])

/-- 顶点标签在新旋转下不变。 -/
lemma apexVLabel_σ (hc : Injective c) (x : D ⊕ (Fin (m + 1) × Bool)) :
    M.apexVLabel c ((M.addApex m c).σ x) = M.apexVLabel c x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = c i
    · obtain ⟨i, rfl⟩ := hd
      rw [addApex_σ_inl_c M hc]; rfl
    · push Not at hd
      rw [addApex_σ_inl_of M hd]
      simp [apexVLabel]
  · rw [addApex_σ_inr_false M hc]; simp [apexVLabel]
  · rw [addApex_σ_inr_true]; rfl

/-- 标签相同的半边在新旋转的同一个圈里。 -/
lemma addApex_sameCycle_of_apexVLabel (hc : Injective c) {x y : D ⊕ (Fin (m + 1) × Bool)}
    (h : M.apexVLabel c x = M.apexVLabel c y) : (M.addApex m c).σ.SameCycle x y := by
  have stepL : ∀ y : D, (M.addApex m c).σ.SameCycle (Sum.inl y) (Sum.inl (M.σ y)) := by
    intro y
    by_cases hy : ∃ i, y = c i
    · obtain ⟨i, rfl⟩ := hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right.apply_right
      rwa [addApex_σ_inl_c M hc, addApex_σ_inr_false M hc] at h
    · push Not at hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl y)).apply_right
      rwa [addApex_σ_inl_of M hy] at h
  let base : M.Vertex ⊕ Unit → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl v => Sum.inl v.out
    | Sum.inr _ => Sum.inr (0, true)
  have hl : ∀ d : D, (M.addApex m c).σ.SameCycle (Sum.inl d) (Sum.inl (M.vert d).out) :=
    fun d => sameCycle_of_step Sum.inl stepL ((M.vert_eq_iff _ _).1 (Quotient.out_eq _).symm)
  have hbase : ∀ x, (M.addApex m c).σ.SameCycle x (base (M.apexVLabel c x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right
      rw [addApex_σ_inl_c M hc] at h
      exact h.symm.trans (hl (c i))
    · exact M.addApex_σ_sameCycle_true i 0
  have hy := hbase y
  rw [← h] at hy
  exact (hbase x).trans hy.symm

/-- 新地图里两个半边同顶点当且仅当标签相同。 -/
theorem addApex_vert_eq_iff (hc : Injective c) (x y : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).vert x = (M.addApex m c).vert y ↔ M.apexVLabel c x = M.apexVLabel c y := by
  rw [vert_eq_iff]
  exact ⟨label_eq_of_sameCycle (M.apexVLabel_σ hc), M.addApex_sameCycle_of_apexVLabel hc⟩

/-- 简单地图在一个面里加中心点、连到两两不同的顶点上，仍是简单地图。 -/
theorem addApex_isSimple (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i)) :
    (M.addApex m c).IsSimple := by
  have hc := M.injective_of_vert_comp hcv
  refine ⟨fun x => ?_, fun x y h1 h2 => ?_⟩
  · rw [head, Ne, M.addApex_vert_eq_iff hc]
    rcases x with d | ⟨i, _ | _⟩
    · simpa [apexVLabel] using hS.head_ne d
    · simp [apexVLabel]
    · simp [apexVLabel]
  · rw [head, head, M.addApex_vert_eq_iff hc] at h2
    rw [M.addApex_vert_eq_iff hc] at h1
    rcases x with d | ⟨i, _ | _⟩ <;> rcases y with e | ⟨j, _ | _⟩ <;>
      simp [apexVLabel] at h1 h2 ⊢
    · exact hS.eq_of_vert_head d e h1 h2
    · exact hcv h1
    · exact hcv h2

variable (m c) in
/-- 中心点 `ω`。 -/
def apexVertex : (M.addApex m c).Vertex := (M.addApex m c).vert (Sum.inr (0, true))

variable (c) in
/-- 原来的顶点在新地图里的像。 -/
noncomputable def apexIncl (v : M.Vertex) : (M.addApex m c).Vertex :=
  (M.addApex m c).vert (Sum.inl v.out)

lemma addApex_vert_inr_true (j : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (j, true)) = M.apexVertex m c :=
  ((M.addApex m c).vert_eq_iff _ _).2 (M.addApex_σ_sameCycle_true j 0)

lemma addApex_vert_inr_false (hc : Injective c) (j : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (j, false)) = (M.addApex m c).vert (Sum.inl (c j)) := by
  rw [← addApex_σ_inl_c M hc j, vert_σ]

lemma addApex_vert_inl (hc : Injective c) (d : D) :
    (M.addApex m c).vert (Sum.inl d) = M.apexIncl c (M.vert d) := by
  rw [apexIncl, M.addApex_vert_eq_iff hc]
  simp only [apexVLabel, vert_out]

lemma addApex_head_inl (hc : Injective c) (d : D) :
    (M.addApex m c).head (Sum.inl d) = M.apexIncl c (M.head d) := by
  rw [head, addApex_α_inl, addApex_vert_inl M hc, vert_α]

lemma addApex_head_inr_true (hc : Injective c) (j : Fin (m + 1)) :
    (M.addApex m c).head (Sum.inr (j, true)) = M.apexIncl c (M.vert (c j)) := by
  rw [head, addApex_α_inr, Bool.not_true, addApex_vert_inr_false M hc, addApex_vert_inl M hc]

lemma addApex_head_inr_false (j : Fin (m + 1)) :
    (M.addApex m c).head (Sum.inr (j, false)) = M.apexVertex m c := by
  rw [head, addApex_α_inr, Bool.not_false, addApex_vert_inr_true]

lemma apexIncl_injective (hc : Injective c) : Injective (M.apexIncl c) := by
  intro u v h
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  rw [← addApex_vert_inl M hc, ← addApex_vert_inl M hc, M.addApex_vert_eq_iff hc] at h
  simpa [apexVLabel] using h

lemma apexIncl_ne_apexVertex (hc : Injective c) (v : M.Vertex) :
    M.apexIncl c v ≠ M.apexVertex m c := by
  rw [apexIncl, apexVertex, Ne, M.addApex_vert_eq_iff hc]
  simp [apexVLabel]

/-- 新地图的顶点或是中心点，或是原来顶点的像。 -/
lemma eq_apexVertex_or_apexIncl (hc : Injective c) (x : (M.addApex m c).Vertex) :
    x = M.apexVertex m c ∨ ∃ v, x = M.apexIncl c v := by
  obtain ⟨y, rfl⟩ := (M.addApex m c).vert_surjective x
  rcases y with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨_, addApex_vert_inl M hc d⟩
  · exact Or.inr ⟨_, (addApex_vert_inr_false M hc i).trans (addApex_vert_inl M hc _)⟩
  · exact Or.inl (addApex_vert_inr_true M i)

/-- 中心点处的半边恰是 `inr (j, true)`。 -/
lemma addApex_vert_eq_apexVertex_iff (hc : Injective c) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).vert x = M.apexVertex m c ↔ ∃ j, x = Sum.inr (j, true) := by
  rw [apexVertex, M.addApex_vert_eq_iff hc]
  rcases x with d | ⟨i, _ | _⟩ <;> simp [apexVLabel]

/-- 原来的两个顶点在新地图里相邻当且仅当原来相邻。 -/
theorem addApex_adj_apexIncl_iff (hc : Injective c) (u v : M.Vertex) :
    (M.addApex m c).Adj (M.apexIncl c u) (M.apexIncl c v) ↔ M.Adj u v := by
  constructor
  · rintro ⟨x, hx, hy⟩
    rcases x with d | ⟨i, _ | _⟩
    · rw [addApex_vert_inl M hc] at hx
      rw [addApex_head_inl M hc] at hy
      exact ⟨d, apexIncl_injective M hc hx, apexIncl_injective M hc hy⟩
    · rw [addApex_head_inr_false] at hy
      exact absurd hy.symm (apexIncl_ne_apexVertex M hc v)
    · rw [addApex_vert_inr_true] at hx
      exact absurd hx.symm (apexIncl_ne_apexVertex M hc u)
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨Sum.inl d, addApex_vert_inl M hc d, addApex_head_inl M hc d⟩

/-- 中心点的邻点恰是各个 `c j` 所在的顶点。 -/
theorem addApex_adj_apexVertex_iff (hc : Injective c) (x : (M.addApex m c).Vertex) :
    (M.addApex m c).Adj (M.apexVertex m c) x ↔ ∃ j, x = M.apexIncl c (M.vert (c j)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc y).1 hy
    exact ⟨j, addApex_head_inr_true M hc j⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inr (j, true), addApex_vert_inr_true M j, addApex_head_inr_true M hc j⟩

variable (c) in
/-- 盘的第 `i` 个端点：`c (-i)` 所在的顶点。`addApex` 在中心点处的旋转是 `j ↦ j - 1`，
反向编号后与 `PDisc` 的约定 `rot ω (t i) = t (i + 1)` 一致。 -/
noncomputable def apexEnd (i : Fin (m + 1)) : (M.addApex m c).Vertex :=
  M.apexIncl c (M.vert (c (-i)))

/-- 从 `ω` 到第 `i` 个端点的半边是 `inr (-i, true)`。 -/
lemma apexEnd_dart (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (-i, true)) = M.apexVertex m c ∧
      (M.addApex m c).head (Sum.inr (-i, true)) = M.apexEnd c i :=
  ⟨addApex_vert_inr_true M _, addApex_head_inr_true M hc _⟩

/-- 从第 `i` 个端点到 `ω` 的半边是 `inr (-i, false)`。 -/
lemma apexEnd_dart_rev (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (-i, false)) = M.apexEnd c i ∧
      (M.addApex m c).head (Sum.inr (-i, false)) = M.apexVertex m c :=
  ⟨(addApex_vert_inr_false M hc _).trans (addApex_vert_inl M hc _), addApex_head_inr_false M _⟩

/-- 简单球面地图在面 `B` 里加中心点（各角 `c i` 所在顶点两两不同）得到的盘（`PDisc`）：
`Γ` 是新地图的 `PGraph`，`ω` 是中心点，第 `i` 个端点是 `c (-i)` 所在的顶点。 -/
noncomputable def apexPDisc (hS : M.IsSimple) (hs : M.IsSphere)
    (hcv : Injective fun i => M.vert (c i)) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : PDisc (M.addApex m c).Vertex (m + 1) where
  Γ := (M.addApex m c).toPGraph (M.addApex_isSimple hS hcv)
    (addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs)
  ω := M.apexVertex m c
  t := M.apexEnd c
  ω_mem := Finset.mem_univ _
  t_adj i := by
    have h := apexEnd_dart M (M.injective_of_vert_comp hcv) i
    exact ⟨_, h.1, h.2⟩
  t_all v h := by
    have hc := M.injective_of_vert_comp hcv
    obtain ⟨j, rfl⟩ := (addApex_adj_apexVertex_iff M hc v).1 h
    exact ⟨-j, by rw [apexEnd, neg_neg]⟩
  t_inj i j h := by
    have hc := M.injective_of_vert_comp hcv
    exact neg_injective (hcv (apexIncl_injective M hc h))
  t_rot i := by
    have hc := M.injective_of_vert_comp hcv
    change (M.addApex m c).pRot _ _ = _
    obtain ⟨h1, h2⟩ := apexEnd_dart M hc i
    rw [← h1, ← h2, (M.addApex_isSimple hS hcv).pRot_dart, addApex_σ_inr_true,
      addApex_head_inr_true M hc, finRotate_apply, apexEnd]
    congr 3
    abel


section ApexRot

variable {M} (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i))
include hS hcv

/-- 不在 `c` 上的半边处，新地图的旋转与原来相同。 -/
theorem addApex_pRot_incl {d : D} (hd : ∀ j, d ≠ c j) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert d)) (M.apexIncl c (M.head d)) =
      M.apexIncl c (M.pRot (M.vert d) (M.head d)) := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inl_of M hd, addApex_head_inl M hc, hS.pRot_dart]

/-- 在角 `c j` 处，新地图的旋转转到中心点。 -/
theorem addApex_pRot_incl_c (j : Fin (m + 1)) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert (c j))) (M.apexIncl c (M.head (c j))) =
      M.apexVertex m c := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inl_c M hc, addApex_head_inr_false]

/-- 在 `c j` 所在顶点处，中心点之后是 `σ (c j)` 的头。 -/
theorem addApex_pRot_apexVertex (j : Fin (m + 1)) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert (c j))) (M.apexVertex m c) =
      M.apexIncl c (M.head (M.σ (c j))) := by
  have hc := M.injective_of_vert_comp hcv
  have h1 : (M.addApex m c).vert (Sum.inr (j, false)) = M.apexIncl c (M.vert (c j)) :=
    (addApex_vert_inr_false M hc j).trans (addApex_vert_inl M hc _)
  rw [← h1, ← addApex_head_inr_false M j, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inr_false M hc, addApex_head_inl M hc]

end ApexRot

/-- 不是 `B` 的面在新地图的 `PGraph` 里原样保留。 -/
theorem addApex_onFace_of_ne (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i))
    (hs : (M.addApex m c).IsSphere) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) {d : D}
    (hd : M.face d ≠ B) (x : (M.addApex m c).Vertex) :
    ((M.addApex m c).toPGraph (M.addApex_isSimple hS hcv) hs).OnFace
        (M.apexIncl c (M.vert d)) (M.apexIncl c (M.head d)) x ↔
      ∃ e, M.face e = M.face d ∧ M.apexIncl c (M.vert e) = x := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, toPGraph_onFace_iff]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [face_eq_iff] at he'
    obtain ⟨e, rfl, he⟩ := (addApex_face_inl_iff hB hd e').1 he'.symm
    exact ⟨e, ((M.face_eq_iff _ _).2 he).symm, (addApex_vert_inl M hc e).symm⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sum.inl e, ?_, addApex_vert_inl M hc e⟩
    rw [face_eq_iff]
    exact ((addApex_face_inl_iff hB hd _).2 ⟨e, rfl, (M.face_eq_iff _ _).1 he.symm⟩).symm

section ApexPDisc

variable (hS : M.IsSimple) (hs : M.IsSphere) (hcv : Injective fun i => M.vert (c i))
  {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))

@[simp] lemma apexPDisc_ω : (M.apexPDisc hS hs hcv hB hseg).ω = M.apexVertex m c := rfl
@[simp] lemma apexPDisc_t : (M.apexPDisc hS hs hcv hB hseg).t = M.apexEnd c := rfl
@[simp] lemma apexPDisc_Γ : (M.apexPDisc hS hs hcv hB hseg).Γ =
    (M.addApex m c).toPGraph (M.addApex_isSimple hS hcv)
      (addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs) := rfl

/-- 盘的第 `i` 段盘边上露出的点：端点 `t i`，以及面 `B` 上从 `σ (c (-i-1))` 走到
`α (c (-i))` 的那一段经过的顶点（`n` 是这一段的步数）。 -/
theorem apexPDisc_seg (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c (-i - 1))) (-i) n) (x : (M.addApex m c).Vertex) :
    x ∈ (M.apexPDisc hS hs hcv hB hseg).seg i ↔
      x = M.apexEnd c i ∨ ∃ k ≤ n, x = M.apexIncl c (M.vert ((M.φ ^ k) (M.σ (c (-i - 1))))) := by
  have hc := M.injective_of_vert_comp hcv
  have hj : -i - 1 + 1 = -i := sub_add_cancel _ _
  have hn' : M.FirstHitAt c (M.σ (c (-i - 1))) (-i - 1 + 1) n := by rw [hj]; exact hn
  have hface := addApex_face_apex_iff (M := M) hc hB hseg (-i - 1) hn'
  obtain ⟨h1, h2⟩ := apexEnd_dart_rev M hc i
  simp only [PDisc.seg, Set.mem_ofPred_eq, apexPDisc_ω, apexPDisc_t, apexPDisc_Γ]
  rw [← h1, ← h2, toPGraph_onFace_iff, h2]
  have hsame : ∀ e, (M.addApex m c).face e = (M.addApex m c).face (Sum.inr (-i, false)) ↔
      (M.addApex m c).φ.SameCycle (Sum.inr (-i - 1, true)) e := by
    intro e
    have h0 : (M.addApex m c).φ.SameCycle (Sum.inr (-i - 1, true)) (Sum.inr (-i, false)) := by
      have := (hface (Sum.inr (-i - 1 + 1, false))).2 (Or.inr (Or.inl rfl))
      rwa [hj] at this
    rw [face_eq_iff]
    exact ⟨fun h => h0.trans h.symm, fun h => (h0.symm.trans h).symm⟩
  simp only [hsame, hface]
  constructor
  · rintro ⟨hx, e, he, rfl⟩
    rcases he with rfl | rfl | ⟨k, hk, rfl⟩
    · exact absurd (addApex_vert_inr_true M _) hx
    · left; rw [hj]
    · right; exact ⟨k, hk, addApex_vert_inl M hc _⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨fun h => ?_, Sum.inr (-i - 1 + 1, false), Or.inr (Or.inl rfl), by rw [hj]⟩
      exact apexIncl_ne_apexVertex M hc (M.vert (c (-i))) (h1.symm.trans h)
    · exact ⟨apexIncl_ne_apexVertex M hc _, _, Or.inr (Or.inr ⟨k, hk, rfl⟩),
        addApex_vert_inl M hc _⟩

end ApexPDisc

/-! ## CMap 版的盘（`Disc`） -/

section ApexDisc

open Fin.NatCast

/-- 中心点处的旋转转 `k` 次：`inr (j, true) ↦ inr (j - k, true)`。 -/
lemma addApex_σ_pow_inr_true (k : ℕ) (j : Fin (m + 1)) :
    ((M.addApex m c).σ ^ k) (Sum.inr (j, true)) = Sum.inr (j - (k : Fin (m + 1)), true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, addApex_σ_inr_true, Nat.cast_succ, sub_sub]

/-- 中心点处的半边恰有 `m + 1` 个。 -/
lemma addApex_card_apexVertex (hc : Injective c) :
    (Finset.univ.filter fun d => (M.addApex m c).vert d = M.apexVertex m c).card = m + 1 := by
  have h : (Finset.univ : Finset (Fin (m + 1))).card =
      (Finset.univ.filter fun d => (M.addApex m c).vert d = M.apexVertex m c).card := by
    refine Finset.card_bij (fun j _ => Sum.inr (j, true)) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, addApex_vert_inr_true M j⟩
    · intro j₁ _ j₂ _ h
      simpa using h
    · intro x hx
      obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc x).1 (Finset.mem_filter.1 hx).2
      exact ⟨j, Finset.mem_univ _, rfl⟩
  rw [← h, Finset.card_univ, Fintype.card_fin]

/-- 简单球面地图在面 `B` 里加中心点得到的盘（CMap 版 `Disc`）：`x0 = inr (0, true)`，
`n = m + 1`。 -/
noncomputable def apexDisc (hS : M.IsSimple) (hs : M.IsSphere)
    (hcv : Injective fun i => M.vert (c i)) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : Disc (M.addApex m c) where
  x0 := Sum.inr (0, true)
  n := m + 1
  sphere := addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs
  deg_ω := M.addApex_card_apexVertex (M.injective_of_vert_comp hcv)
  head_ne d hd := by
    have hc := M.injective_of_vert_comp hcv
    obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc d).1 hd
    rw [addApex_head_inr_true M hc]
    exact apexIncl_ne_apexVertex M hc _
  term_inj i j h := by
    have hc := M.injective_of_vert_comp hcv
    rw [addApex_σ_pow_inr_true, addApex_σ_pow_inr_true, Fin.cast_val_eq_self,
      Fin.cast_val_eq_self, addApex_head_inr_true M hc, addApex_head_inr_true M hc] at h
    exact sub_right_injective (hcv (apexIncl_injective M hc h))
  noLoop := (M.addApex_isSimple hS hcv).head_ne
  noMulti := (M.addApex_isSimple hS hcv).eq_of_vert_head

variable (hS : M.IsSimple) (hs : M.IsSphere) (hcv : Injective fun i => M.vert (c i))
  {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))

@[simp] lemma apexDisc_x0 : (M.apexDisc hS hs hcv hB hseg).x0 = Sum.inr (0, true) := rfl
@[simp] lemma apexDisc_n : (M.apexDisc hS hs hcv hB hseg).n = m + 1 := rfl

/-- 盘的中心点就是 `apexVertex`。 -/
lemma apexDisc_ω : (M.apexDisc hS hs hcv hB hseg).ω = M.apexVertex m c := rfl

/-- 第 `i` 个端点半边是 `inr (-i, true)`。 -/
theorem apexDisc_tDart (i : Fin (m + 1)) :
    (M.apexDisc hS hs hcv hB hseg).tDart i = Sum.inr (-i, true) := by
  change ((M.addApex m c).σ ^ (i : ℕ)) (Sum.inr (0, true)) = _
  rw [addApex_σ_pow_inr_true, Fin.cast_val_eq_self, zero_sub]

/-- 第 `i` 个端点是 `c (-i)` 所在顶点的像。 -/
theorem apexDisc_t (i : Fin (m + 1)) :
    (M.apexDisc hS hs hcv hB hseg).t i = M.apexEnd c i := by
  change (M.addApex m c).head ((M.apexDisc hS hs hcv hB hseg).tDart i) = _
  rw [apexDisc_tDart]
  exact addApex_head_inr_true M (M.injective_of_vert_comp hcv) _

/-- 第 `i` 个 gap（`ω` 处从 `tDart i` 转到下一个半边的角）所在的面是 `inr (-i - 1, true)` 的面。 -/
theorem apexDisc_cornerFace_tDart (i : Fin (m + 1)) :
    (M.addApex m c).cornerFace ((M.apexDisc hS hs hcv hB hseg).tDart i) =
      (M.addApex m c).face (Sum.inr (-i - 1, true)) := by
  rw [apexDisc_tDart, cornerFace, addApex_σ_inr_true]

/-- 第 `i` 个 gap 所在面的全部半边：`inr (-i - 1, true)`、`inr (-i, false)`，以及 `B` 上从
`σ (c (-i - 1))` 走到 `α (c (-i))` 的那一段 `(φ ^ k) (σ (c (-i - 1)))`（`k ≤ n`）。 -/
theorem apexDisc_gap_iff (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c (-i - 1))) (-i) n) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).face x = (M.addApex m c).cornerFace ((M.apexDisc hS hs hcv hB hseg).tDart i) ↔
      x = Sum.inr (-i - 1, true) ∨ x = Sum.inr (-i, false) ∨
        ∃ k ≤ n, x = Sum.inl ((M.φ ^ k) (M.σ (c (-i - 1)))) := by
  have hc := M.injective_of_vert_comp hcv
  have hj : -i - 1 + 1 = -i := sub_add_cancel _ _
  have hn' : M.FirstHitAt c (M.σ (c (-i - 1))) (-i - 1 + 1) n := by rw [hj]; exact hn
  have hface := addApex_face_apex_iff (M := M) hc hB hseg (-i - 1) hn' x
  rw [hj] at hface
  rw [apexDisc_cornerFace_tDart, face_eq_iff, ← hface]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end ApexDisc

end Apex

end GNW.CMap
