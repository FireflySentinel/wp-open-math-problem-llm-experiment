module

public import GNW.TorusHomologyBasic
public import GNW.TorusHomologyRadial
public import GNW.TorusHomologyWalk

@[expose] public section

/-!
# 组合地图上沿允许半边的 BFS 生成树

对组合地图 `N` 与半边谓词 `A`，若从根顶点 `r` 沿允许半边（从 `vert d` 走到 `head d`，`A d`）
可达每个顶点，就有距离 `dist` 与父半边 `par`：对 `v ≠ r`，`A (par v)`，`head (par v) = v`，
`dist (vert (par v)) < dist v`（`CMap.BFSTree`）。由此：

* `BFSTree.pot`：沿树积分，`η (par v) = pot v - pot (vert (par v))`。
* `BFSTree.eq_zero_of_balanced`：反对称、每个顶点处和为零、只在树半边上非零的函数为零。
* `BFSTree.card_edges`：树边恰有 `V - 1` 条。
* `BFSTree.up`：从 `v` 沿树走到根的链，边界为 `[v] - [r]`；`BFSTree.loop x` 是 `x` 的基本圈。
* `BFSTree.upList`、`BFSTree.loopList`：同样的链写成途径（半边列表）。
* `BFSTree.sigma_ne_of_not_isTreeDart`：不在树上的半边 `d` 有 `σ d ≠ d`。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)

/-! ## 一般引理 -/

/-- 同一条边上的半边恰为 `d` 与 `α d`。 -/
lemma edge_eq_edge_iff_or (d d' : D) : N.edge d' = N.edge d ↔ d' = d ∨ d' = N.α d := by
  rw [edge_eq_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have key : ∀ k : ℕ, (N.α ^ k) d' = d' ∨ (N.α ^ k) d' = N.α d' := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · right; rfl
        · left; exact N.α_α d'
    rcases key k with h | h
    · left; rw [← hk, h]
    · right; rw [← hk, h, N.α_α]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

/-- 重数为 `n` 的链在顶点 `v` 处的边界（出减入）。 -/
def chainBd (n : D → ℤ) (v : N.Vertex) : ℤ :=
  ∑ d ∈ Finset.univ.filter (fun d => N.vert d = v), N.flowN n d

lemma balancedN_iff_chainBd (n : D → ℤ) : N.BalancedN n ↔ ∀ v, N.chainBd n v = 0 := Iff.rfl

lemma chainBd_add (n m : D → ℤ) (v : N.Vertex) :
    N.chainBd (n + m) v = N.chainBd n v + N.chainBd m v := by
  simp only [chainBd, flowN, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma chainBd_sub (n m : D → ℤ) (v : N.Vertex) :
    N.chainBd (n - m) v = N.chainBd n v - N.chainBd m v := by
  simp only [chainBd, flowN, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma chainBd_zero (v : N.Vertex) : N.chainBd 0 v = 0 := by
  simp [chainBd, flowN]

lemma chainBd_single (d₀ : D) (v : N.Vertex) :
    N.chainBd (Pi.single d₀ 1) v =
      (if N.vert d₀ = v then 1 else 0) - (if N.head d₀ = v then 1 else 0) := by
  have e1 : ∀ d, (Pi.single d₀ (1 : ℤ) : D → ℤ) d = if d = d₀ then 1 else 0 :=
    fun d => Pi.single_apply d₀ 1 d
  have e2 : ∀ d, (Pi.single d₀ (1 : ℤ) : D → ℤ) (N.α d) = if d = N.α d₀ then 1 else 0 := by
    intro d
    rw [Pi.single_apply]
    have : N.α d = d₀ ↔ d = N.α d₀ :=
      ⟨fun h => by rw [← h, N.α_α'], fun h => by rw [h, N.α_α']⟩
    simp only [this]
  simp only [chainBd, flowN, Finset.sum_sub_distrib]
  simp only [e2]
  simp only [e1, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- 上边缘在每个面上之和为零。 -/
lemma sum_face_coboundary (a : N.Vertex → ℤ) (F : N.Face) :
    ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), (a (N.head d) - a (N.vert d)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp N.φ (fun x => if N.face x = F then a (N.vert x) else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [N.face_φ]
  simp only [N.φ_apply, N.vert_σ]
  rfl

/-- 面函数在半边上的拉回是闭链。 -/
lemma balancedN_face (b : N.Face → ℤ) : N.BalancedN (fun d => b (N.face d)) := by
  intro v
  simp only [flowN]
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp N.σ (fun x => if N.vert x = v then b (N.face x) else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [N.vert_σ, N.face_α_eq_face_σ]

/-- 链与上闭链配对的伴随：`∑ a d (b d - b (α d)) = ∑ b d (a d - a (α d))`。 -/
lemma sum_mul_flowN_comm (a b : D → ℤ) :
    ∑ d, a d * N.flowN b d = ∑ d, b d * N.flowN a d := by
  have e : ∑ d, a d * b (N.α d) = ∑ d, b d * a (N.α d) := by
    rw [← Equiv.sum_comp N.α]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [N.α_α']; ring
  simp only [flowN, mul_sub, Finset.sum_sub_distrib, e]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ## BFS 树 -/

/-- 沿允许半边走一步：从 `vert d` 走到 `head d`。 -/
def AStep (A : D → Prop) (v w : N.Vertex) : Prop := ∃ d, A d ∧ N.vert d = v ∧ N.head d = w

/-- 沿允许半边 `A` 的 BFS 生成树：距离与父半边。 -/
structure BFSTree (A : D → Prop) (r : N.Vertex) where
  /-- 到根的距离。 -/
  dist : N.Vertex → ℕ
  /-- 父半边：从父顶点走到 `v`。 -/
  par : N.Vertex → D
  par_A : ∀ v, v ≠ r → A (par v)
  head_par : ∀ v, v ≠ r → N.head (par v) = v
  dist_lt : ∀ v, v ≠ r → dist (N.vert (par v)) < dist v

/-- `k` 步内沿允许半边可达。 -/
def BFSReach (A : D → Prop) (r : N.Vertex) : ℕ → N.Vertex → Prop
  | 0, v => v = r
  | k + 1, v => BFSReach A r k v ∨ ∃ d, A d ∧ BFSReach A r k (N.vert d) ∧ N.head d = v

/-- 从根沿允许半边可达每个顶点时，BFS 树存在。 -/
theorem exists_bfsTree (A : D → Prop) (r : N.Vertex)
    (hreach : ∀ v, Relation.ReflTransGen (N.AStep A) r v) : Nonempty (N.BFSTree A r) := by
  classical
  have hex : ∀ v, ∃ k, N.BFSReach A r k v := by
    intro v
    induction hreach v with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨d, hA, hv, hh⟩ := hbc
      refine ⟨k + 1, Or.inr ⟨d, hA, ?_, hh⟩⟩
      rw [hv]; exact hk
  have hpar : ∀ v, v ≠ r → ∃ d, A d ∧ N.head d = v ∧
      Nat.find (hex (N.vert d)) < Nat.find (hex v) := by
    intro v hv
    have hs := Nat.find_spec (hex v)
    have hpos : Nat.find (hex v) ≠ 0 := by
      intro h0
      rw [h0] at hs
      exact hv hs
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hj] at hs
    simp only [BFSReach] at hs
    rcases hs with hs | ⟨d, hA, hd, hh⟩
    · exact absurd hs (Nat.find_min (hex v) (by omega))
    · refine ⟨d, hA, hh, ?_⟩
      have : Nat.find (hex (N.vert d)) ≤ j := Nat.find_min' _ hd
      omega
  obtain ⟨d0, -⟩ := N.vert_surjective r
  let par : N.Vertex → D := fun v => if h : v = r then d0 else Classical.choose (hpar v h)
  have hspec : ∀ v (h : v ≠ r), par v = Classical.choose (hpar v h) := fun v h => by
    simp only [par, dif_neg h]
  refine ⟨⟨fun v => Nat.find (hex v), par, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩⟩
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).1
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).2.1
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).2.2

namespace BFSTree

variable {N} {A : D → Prop} {r : N.Vertex} (T : N.BFSTree A r)

/-- 沿树的归纳。 -/
theorem ind (P : N.Vertex → Prop) (h0 : P r) (hs : ∀ v, v ≠ r → P (N.vert (T.par v)) → P v)
    (v : N.Vertex) : P v := by
  suffices h : ∀ k v, T.dist v ≤ k → P v from h _ v le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases h : v = r
    · rw [h]; exact h0
    · have := T.dist_lt v h; omega
  | succ k ih =>
    intro v hv
    by_cases h : v = r
    · rw [h]; exact h0
    · exact hs v h (ih _ (by have := T.dist_lt v h; omega))

/-- 树半边：某个 `par u`（`u ≠ r`）或它的反向。 -/
def IsTreeDart (d : D) : Prop := ∃ u, u ≠ r ∧ (d = T.par u ∨ d = N.α (T.par u))

lemma isTreeDart_α {d : D} : T.IsTreeDart (N.α d) ↔ T.IsTreeDart d := by
  constructor
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨u, hu, Or.inr (by rw [← h, N.α_α'])⟩
    · exact ⟨u, hu, Or.inl (N.α.injective h)⟩
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨u, hu, Or.inr (by rw [h])⟩
    · exact ⟨u, hu, Or.inl (by rw [h, N.α_α'])⟩

lemma isTreeDart_par {u : N.Vertex} (hu : u ≠ r) : T.IsTreeDart (T.par u) := ⟨u, hu, Or.inl rfl⟩

lemma isTreeDart_α_par {u : N.Vertex} (hu : u ≠ r) : T.IsTreeDart (N.α (T.par u)) :=
  ⟨u, hu, Or.inr rfl⟩

lemma head_α_par (u : N.Vertex) : N.head (N.α (T.par u)) = N.vert (T.par u) := by
  simp [head]

lemma vert_α_par {u : N.Vertex} (hu : u ≠ r) : N.vert (N.α (T.par u)) = u := T.head_par u hu

/-! ### 积分 -/

/-- 沿树积分：`pot r = 0`，`pot v = η (par v) + pot (vert (par v))`。 -/
noncomputable def pot (η : D → ℤ) (v : N.Vertex) : ℤ :=
  if h : v = r then 0 else η (T.par v) + pot η (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h

lemma pot_root (η : D → ℤ) : T.pot η r = 0 := by
  rw [pot]; simp

lemma pot_of_ne (η : D → ℤ) {v : N.Vertex} (hv : v ≠ r) :
    T.pot η v = η (T.par v) + T.pot η (N.vert (T.par v)) := by
  rw [pot, dif_neg hv]

lemma pot_spec (η : D → ℤ) {v : N.Vertex} (hv : v ≠ r) :
    η (T.par v) = T.pot η v - T.pot η (N.vert (T.par v)) := by
  rw [T.pot_of_ne η hv]; ring

/-- 反对称的 `η` 在树半边上等于 `pot η` 的上边缘。 -/
lemma eq_coboundary_of_isTreeDart (η : D → ℤ) (hα : ∀ d, η (N.α d) = -η d) {d : D}
    (hd : T.IsTreeDart d) : η d = T.pot η (N.head d) - T.pot η (N.vert d) := by
  obtain ⟨u, hu, rfl | rfl⟩ := hd
  · rw [T.pot_spec η hu, T.head_par u hu]
  · rw [hα, T.pot_spec η hu, T.head_α_par u, T.vert_α_par hu]
    ring

/-! ### 向根的链与基本圈 -/

/-- 从 `v` 沿树走到根的链：`up r = 0`，`up v = [α (par v)] + up (vert (par v))`。 -/
noncomputable def up (v : N.Vertex) : D → ℤ :=
  if h : v = r then 0 else Pi.single (N.α (T.par v)) 1 + up (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h

lemma up_root : T.up r = 0 := by
  rw [up]; simp

lemma up_of_ne {v : N.Vertex} (hv : v ≠ r) :
    T.up v = Pi.single (N.α (T.par v)) 1 + T.up (N.vert (T.par v)) := by
  rw [up, dif_neg hv]

lemma up_supp {v : N.Vertex} {d : D} (h : T.up v d ≠ 0) : ∃ u, u ≠ r ∧ d = N.α (T.par u) := by
  revert h
  refine T.ind (fun v => T.up v d ≠ 0 → ∃ u, u ≠ r ∧ d = N.α (T.par u)) ?_ ?_ v
  · intro h
    rw [T.up_root] at h
    exact absurd rfl h
  · intro v hv ih h
    rw [T.up_of_ne hv, Pi.add_apply, Pi.single_apply] at h
    by_cases hd : d = N.α (T.par v)
    · exact ⟨v, hv, hd⟩
    · rw [if_neg hd, zero_add] at h
      exact ih h

lemma chainBd_up (v w : N.Vertex) :
    N.chainBd (T.up v) w = (if v = w then 1 else 0) - (if r = w then 1 else 0) := by
  refine T.ind (fun v => N.chainBd (T.up v) w = (if v = w then 1 else 0) - (if r = w then 1 else 0))
    ?_ ?_ v
  · rw [T.up_root, N.chainBd_zero, sub_self]
  · intro v hv ih
    rw [T.up_of_ne hv, N.chainBd_add, N.chainBd_single, ih, T.vert_α_par hv, T.head_α_par v]
    ring

/-- 半边 `x` 的基本圈：`x` 加上从 `head x` 到根、再从根回到 `vert x` 的树路径。 -/
noncomputable def loop (x : D) : D → ℤ := Pi.single x 1 + T.up (N.head x) - T.up (N.vert x)

lemma loop_balanced (x : D) : N.BalancedN (T.loop x) := by
  intro w
  show N.chainBd (T.loop x) w = 0
  unfold loop
  rw [N.chainBd_sub, N.chainBd_add, N.chainBd_single, T.chainBd_up, T.chainBd_up]
  ring

lemma up_eq_zero_of_not_isTreeDart {d : D} (hd : ¬ T.IsTreeDart d) (v : N.Vertex) :
    T.up v d = 0 := by
  by_contra h
  obtain ⟨u, hu, rfl⟩ := T.up_supp h
  exact hd (T.isTreeDart_α_par hu)

lemma loop_supp (x : D) {d : D} (h : T.loop x d ≠ 0) : d = x ∨ T.IsTreeDart d := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hdx, hd⟩ := hcon
  apply h
  simp only [loop, Pi.sub_apply, Pi.add_apply, Pi.single_apply, if_neg hdx,
    T.up_eq_zero_of_not_isTreeDart hd]
  ring

lemma loop_self (x : D) (hx : ¬ T.IsTreeDart x) : T.loop x x = 1 := by
  simp only [loop, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
    T.up_eq_zero_of_not_isTreeDart hx]
  ring

lemma loop_eq_zero (x : D) {d : D} (hd : ¬ T.IsTreeDart d) (hdx : d ≠ x) : T.loop x d = 0 := by
  by_contra h
  rcases T.loop_supp x h with h' | h'
  · exact hdx h'
  · exact hd h'

/-! ### 树上的闭链为零 -/

/-- 反对称、每个顶点处和为零、只在树半边上非零的函数为零。 -/
theorem eq_zero_of_balanced (f : D → ℤ) (hα : ∀ d, f (N.α d) = -f d)
    (hsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => N.vert d = v), f d = 0)
    (hsupp : ∀ d, f d ≠ 0 → T.IsTreeDart d) : f = 0 := by
  classical
  have hpar : ∀ v, v ≠ r → f (T.par v) = 0 := by
    by_contra hcon
    push_neg at hcon
    let S := Finset.univ.filter (fun v => v ≠ r ∧ f (T.par v) ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨v, hv, hf⟩ := hcon
      exact ⟨v, by simp [S, hv, hf]⟩
    obtain ⟨v, hvS, hmax⟩ := S.exists_max_image T.dist hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
    obtain ⟨hvr, hfv⟩ := hvS
    have hsv := hsum v
    rw [Finset.sum_eq_single (N.α (T.par v))] at hsv
    · rw [hα] at hsv
      exact hfv (neg_eq_zero.1 hsv)
    · intro d hd hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      by_contra hfd
      obtain ⟨u, hu, hdu | hdu⟩ := hsupp d hfd
      · subst hdu
        have hlt : T.dist v < T.dist u := by rw [← hd]; exact T.dist_lt u hu
        have huS : u ∈ S := by simp [S, hu, hfd]
        have := hmax u huS
        omega
      · apply hne
        have huv : u = v := by rw [← T.vert_α_par hu, ← hdu]; exact hd
        rw [hdu, huv]
    · intro h
      exfalso
      apply h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact T.vert_α_par hvr
  funext d
  by_contra hfd
  obtain ⟨u, hu, hdu | hdu⟩ := hsupp d hfd
  · exact hfd (by rw [hdu]; exact hpar u hu)
  · apply hfd
    rw [hdu, hα, hpar u hu, neg_zero]
    rfl

/-! ### 树边计数 -/

/-- 树边。 -/
def edges : Finset N.Edge :=
  (Finset.univ.filter (fun v => v ≠ r)).image (fun v => N.edge (T.par v))

lemma mem_edges_edge (d : D) : N.edge d ∈ T.edges ↔ T.IsTreeDart d := by
  unfold edges IsTreeDart
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, (N.edge_eq_edge_iff_or _ _).1 he.symm⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, ((N.edge_eq_edge_iff_or _ _).2 h).symm⟩

theorem card_edges : T.edges.card = Fintype.card N.Vertex - 1 := by
  classical
  unfold edges
  rw [Finset.card_image_of_injOn]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  · intro v hv w hw hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hw
    rcases (N.edge_eq_edge_iff_or _ _).1 hvw with h | h
    · rw [← T.head_par v hv, ← T.head_par w hw, h]
    · exfalso
      have h1 : N.vert (T.par v) = w := by rw [h]; exact T.head_par w hw
      have h2 : N.vert (T.par w) = v := by
        have := T.head_par v hv
        rw [h, T.head_α_par] at this
        exact this
      have a1 := T.dist_lt v hv
      have a2 := T.dist_lt w hw
      rw [h1] at a1
      rw [h2] at a2
      omega

/-! ### 不在树上的半边 -/

/-- 不在树上的半边 `d` 有 `σ d ≠ d`（只有一个半边的顶点，其边必在树上）。 -/
lemma sigma_ne_of_not_isTreeDart {d : D} (hd : ¬ T.IsTreeDart d) : N.σ d ≠ d := by
  classical
  intro hσ
  have honly : ∀ e, N.vert e = N.vert d → e = d := by
    intro e he
    rw [vert_eq_iff] at he
    exact (he.symm.eq_of_left hσ).symm
  by_cases hv : N.vert d = r
  · have hne : N.head d ≠ r := by
      intro h
      have := honly (N.α d) (by rw [hv]; exact h)
      exact N.α_ne d this
    let S := Finset.univ.filter (fun u => u ≠ r)
    obtain ⟨u, huS, hmin⟩ := S.exists_min_image T.dist ⟨N.head d, by simp [S, hne]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
    have hw : N.vert (T.par u) = r := by
      by_contra hw
      have := hmin (N.vert (T.par u)) (by simp [S, hw])
      have := T.dist_lt u huS
      omega
    apply hd
    exact ⟨u, huS, Or.inl (honly _ (by rw [hw, hv])).symm⟩
  · apply hd
    exact ⟨N.vert d, hv, Or.inr (honly _ (T.head_par _ hv)).symm⟩

/-! ### 途径 -/

/-- 从 `v` 沿树走到根的途径（半边列表）。 -/
noncomputable def upList (v : N.Vertex) : List D :=
  if h : v = r then [] else N.α (T.par v) :: upList (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h

lemma upList_root : T.upList r = [] := by
  rw [upList]; simp

lemma upList_of_ne {v : N.Vertex} (hv : v ≠ r) :
    T.upList v = N.α (T.par v) :: T.upList (N.vert (T.par v)) := by
  rw [upList, dif_neg hv]

lemma isVWalk_upList (v : N.Vertex) : N.IsVWalk v (T.upList v) r := by
  refine T.ind (fun v => N.IsVWalk v (T.upList v) r) ?_ ?_ v
  · rw [T.upList_root]; rfl
  · intro v hv ih
    rw [T.upList_of_ne hv, isVWalk_cons, T.head_α_par]
    exact ⟨T.vert_α_par hv, ih⟩

lemma mem_upList {v : N.Vertex} {d : D} (h : d ∈ T.upList v) : T.IsTreeDart d := by
  revert h
  refine T.ind (fun v => d ∈ T.upList v → T.IsTreeDart d) ?_ ?_ v
  · intro h
    rw [T.upList_root] at h
    simp at h
  · intro v hv ih h
    rw [T.upList_of_ne hv, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact T.isTreeDart_α_par hv
    · exact ih h

lemma sum_up_mul (g : D → ℤ) (v : N.Vertex) :
    ∑ d, T.up v d * g d = ((T.upList v).map g).sum := by
  refine T.ind (fun v => ∑ d, T.up v d * g d = ((T.upList v).map g).sum) ?_ ?_ v
  · rw [T.up_root, T.upList_root]; simp
  · intro v hv ih
    rw [T.up_of_ne hv, T.upList_of_ne hv, List.map_cons, List.sum_cons, ← ih]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- 半边 `x` 的基本圈写成途径：从根走到 `vert x`，过 `x`，再从 `head x` 走回根。 -/
noncomputable def loopList (x : D) : List D :=
  (T.upList (N.vert x)).reverse.map N.α ++ x :: T.upList (N.head x)

lemma isVWalk_loopList (x : D) : N.IsVWalk r (T.loopList x) r := by
  unfold loopList
  refine (T.isVWalk_upList _).reverse.append ?_
  rw [isVWalk_cons]
  exact ⟨rfl, T.isVWalk_upList _⟩

lemma mem_loopList {x d : D} (h : d ∈ T.loopList x) : d = x ∨ T.IsTreeDart d := by
  unfold loopList at h
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons] at h
  rcases h with ⟨e, he, rfl⟩ | h | h
  · exact Or.inr ((T.isTreeDart_α).2 (T.mem_upList he))
  · exact Or.inl h
  · exact Or.inr (T.mem_upList h)

lemma loopList_ne_nil (x : D) : T.loopList x ≠ [] := by
  simp [loopList]

/-- 反对称的 `g` 沿基本圈途径之和等于它与基本圈 `loop x` 的配对。 -/
lemma sum_loopList (x : D) (g : D → ℤ) (hg : ∀ d, g (N.α d) = -g d) :
    ((T.loopList x).map g).sum = ∑ d, T.loop x d * g d := by
  have hrev : ∀ L : List D, ((L.reverse.map N.α).map g).sum = -(L.map g).sum := by
    intro L
    rw [List.map_map, List.map_reverse, List.sum_reverse]
    induction L with
    | nil => simp
    | cons d L ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
      ring
  unfold loopList loop
  rw [List.map_append, List.sum_append, hrev, ← T.sum_up_mul, List.map_cons, List.sum_cons,
    ← T.sum_up_mul]
  simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

end BFSTree

end CMap

end GNW
