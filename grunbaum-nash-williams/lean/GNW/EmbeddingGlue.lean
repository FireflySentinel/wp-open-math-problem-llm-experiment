module

public import GNW.Embedding

@[expose] public section

/-!
# 切开后的顶点投影回原地图

`splitCorners cs` 只在同一顶点处的两个角之间换接（每对 `(c, e)` 同在 `σ` 的一个圈里），
所以切开后每个顶点（`σ'` 的轨道）都落在原来的一个顶点里。这给出顶点投影
`CMap.splitProj`，底图的相邻关系随之投影；盘里的路、接线粘回后就是原图里的途径。
-/

open Equiv Function

namespace GNW

/-- 若置换 `τ` 把每个元素送到与它 `f`-同圈的元素，则 `τ` 的轨道落在 `f` 的轨道里。 -/
lemma Perm.sameCycle_of_sameCycle_of_apply {α : Type*} {f τ : Perm α}
    (h : ∀ x, f.SameCycle (τ x) x) {d e : α} (hde : τ.SameCycle d e) : f.SameCycle d e := by
  obtain ⟨n, rfl⟩ := hde
  suffices key : ∀ n : ℤ, f.SameCycle ((τ ^ n) d) d from (key n).symm
  intro n
  induction n using Int.induction_on with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact (h _).trans ih
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
    have := h (τ⁻¹ ((τ ^ (-(n : ℤ))) d))
    rw [show τ (τ⁻¹ ((τ ^ (-(n : ℤ))) d)) = (τ ^ (-(n : ℤ))) d by simp] at this
    exact this.symm.trans ih

namespace CMap

variable {D : Type*} [DecidableEq D] (M : CMap D)

/-- 角对列表中每一对都在同一顶点处。 -/
def PairsAtVertices (cs : List (D × D)) : Prop := ∀ p ∈ cs, M.σ.SameCycle p.1 p.2

lemma prod_swap_sameCycle (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.σ.SameCycle ((cs.map fun p => swap p.1 p.2).prod d) d := by
  induction cs generalizing d with
  | nil => exact Perm.SameCycle.refl _ _
  | cons p cs ih =>
    have hp : M.σ.SameCycle p.1 p.2 := h p (by simp)
    have hcs : M.PairsAtVertices cs := fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    have h1 := ih hcs d
    set x := (cs.map fun p => swap p.1 p.2).prod d
    have h2 : M.σ.SameCycle (swap p.1 p.2 x) x := by
      by_cases hx1 : x = p.1
      · rw [hx1, swap_apply_left]; exact hp.symm
      by_cases hx2 : x = p.2
      · rw [hx2, swap_apply_right]; exact hp
      rw [swap_apply_of_ne_of_ne hx1 hx2]
    exact h2.trans h1

/-- 切开后的旋转把每个半边送到原地图里同一顶点的半边。 -/
lemma splitCorners_σ_sameCycle (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.σ.SameCycle ((M.splitCorners cs).σ d) d := by
  show M.σ.SameCycle (M.σ ((cs.map fun p => swap p.1 p.2).prod d)) d
  exact Perm.sameCycle_apply_left.2 (M.prod_swap_sameCycle cs h d)

/-- 切开后同一顶点的半边在原地图里也同一顶点。 -/
lemma sameCycle_of_splitCorners (cs : List (D × D)) (h : M.PairsAtVertices cs) {d e : D}
    (hde : (M.splitCorners cs).σ.SameCycle d e) : M.σ.SameCycle d e :=
  Perm.sameCycle_of_sameCycle_of_apply (M.splitCorners_σ_sameCycle cs h) hde

/-- 切开后的顶点投影到原顶点。 -/
def splitProj (cs : List (D × D)) (h : M.PairsAtVertices cs) :
    (M.splitCorners cs).Vertex → M.Vertex :=
  Quotient.lift M.vert (fun _ _ hde => (M.vert_eq_iff _ _).2 (M.sameCycle_of_splitCorners cs h hde))

@[simp] lemma splitProj_vert (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.splitProj cs h ((M.splitCorners cs).vert d) = M.vert d := rfl

@[simp] lemma splitProj_head (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.splitProj cs h ((M.splitCorners cs).head d) = M.head d := rfl

lemma splitProj_surjective (cs : List (D × D)) (h : M.PairsAtVertices cs) :
    Surjective (M.splitProj cs h) := by
  intro v
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  exact ⟨_, M.splitProj_vert cs h d⟩

/-- 切开后的相邻关系投影成原地图的相邻关系。 -/
lemma Adj.splitProj {cs : List (D × D)} (h : M.PairsAtVertices cs)
    {u v : (M.splitCorners cs).Vertex} (huv : (M.splitCorners cs).Adj u v) :
    M.Adj (M.splitProj cs h u) (M.splitProj cs h v) := by
  obtain ⟨d, rfl, rfl⟩ := huv
  exact ⟨d, rfl, rfl⟩

/-- 粘回后的度：原顶点 `v` 处半边集 `F` 的度，等于切开后投影到 `v` 的各个副本处的度之和。 -/
lemma card_filter_vert_eq_sum [Fintype D] (cs : List (D × D)) (h : M.PairsAtVertices cs)
    (F : Finset D) (v : M.Vertex) :
    (F.filter fun d => M.vert d = v).card =
      ∑ u ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v),
        (F.filter fun d => (M.splitCorners cs).vert d = u).card := by
  have H : ∀ d ∈ F.filter (fun d => M.vert d = v),
      (M.splitCorners cs).vert d ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_filter, splitProj_vert]
    exact ⟨Finset.mem_univ _, hd.2⟩
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_filter] at hu
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd, -⟩, h2⟩; exact ⟨hd, h2⟩
  · rintro ⟨hd, h2⟩
    refine ⟨⟨hd, ?_⟩, h2⟩
    rw [← hu.2, ← h2, splitProj_vert]

omit [DecidableEq D] in
/-- 闭曲线的角对都在同一顶点处。 -/
lemma VFCurve.pairsAtVertices {n : ℕ} (S : M.VFCurve n) : M.PairsAtVertices S.pairs := by
  intro p hp
  simp only [VFCurve.pairs, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact S.same_vertex i

end CMap

end GNW
