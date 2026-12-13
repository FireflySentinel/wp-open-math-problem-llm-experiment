module

public import GNW.TorusFamilyCycles

@[expose] public section

/-!
# `famW` 张成 `ℤ²`（GNW/TorusFamily.lean 中 `famW_spans` 的证明）

曲线经过的各面段拼成图上的闭途径，其类就是曲线的类；闭途径（`D(∅)` 中的弧组）分解成节点两两
不同的闭途径，各自改接（`rewire ∅`）得到圈组，圈组再分成圈。于是每条曲线的类属于 `famW` 生成的
加法子群。取类为 `(1,0)`、`(0,1)` 的曲线即得。

辅助引理都放在命名空间 `GNW.CMap.FamSpans` 里。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

namespace CMap

namespace FamSpans

/-! ## 列表上的两个求和、一个伸缩排列 -/

lemma list_sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ] (l : List α) (g : α → List β)
    (f : β → γ) : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma list_sum_map_range {γ : Type*} [AddCommMonoid γ] (k : ℕ) (f : ℕ → γ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- 每段 `P i 0, …, P i (k i)`：各段去掉末项的并加上各段首项，等于各段去掉首项的并加上各段末项。 -/
lemma telescope_mset {ι β : Type*} (P : ι → ℕ → β) (k : ι → ℕ) (l : List ι) :
    (((l.flatMap fun i => (List.range (k i)).map fun j => P i (j + 1)) : List β) : Multiset β) +
        ((l.map fun i => P i 0 : List β) : Multiset β) =
      (((l.flatMap fun i => (List.range (k i)).map fun j => P i j) : List β) : Multiset β) +
        ((l.map fun i => P i (k i) : List β) : Multiset β) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : ((List.range (k i + 1)).map fun j => P i j) =
        P i 0 :: (List.range (k i)).map fun j => P i (j + 1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have e' : ((List.range (k i + 1)).map fun j => P i j) =
        (List.range (k i)).map (fun j => P i j) ++ [P i (k i)] := by
      rw [List.range_succ, List.map_append]
      rfl
    have key : ((((List.range (k i)).map fun j => P i (j + 1)) : List β) : Multiset β) + {P i 0} =
        ((((List.range (k i)).map fun j => P i j) : List β) : Multiset β) + {P i (k i)} := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_coe, ← e, e', ← Multiset.coe_add,
        Multiset.coe_singleton]
    simp only [List.flatMap_cons, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    rw [add_add_add_comm, key, ih, add_add_add_comm]

lemma telescope_perm {ι β : Type*} (P : ι → ℕ → β) (k : ι → ℕ) (l : List ι)
    (hc : (l.map fun i => P i (k i)).Perm (l.map fun i => P i 0)) :
    (l.flatMap fun i => (List.range (k i)).map fun j => P i (j + 1)).Perm
      (l.flatMap fun i => (List.range (k i)).map fun j => P i j) := by
  have h := telescope_mset P k l
  rw [Multiset.coe_eq_coe.2 hc] at h
  exact Multiset.coe_eq_coe.1 (add_right_cancel h)

lemma finRange_add_one_perm (n : ℕ) :
    ((List.finRange (n + 1)).map fun i : Fin (n + 1) => i + 1).Perm (List.finRange (n + 1)) := by
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (add_left_injective 1))
    (List.nodup_finRange _)]
  intro a
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨a - 1, sub_add_cancel a 1⟩

/-! ## `D(∅)` 中的弧 -/

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

lemma isFamily_empty : M.IsFamily (∅ : Finset D) :=
  ⟨fun _ => by simp, fun _ => by simp, fun _ hd => by simp at hd⟩

variable (M) in
/-- `D(∅)` 中标号为 `x` 的弧 `(vert x)⁻ → (head x)⁺`。 -/
noncomputable def emptyArc (x : D) : M.Arc :=
  ⟨M.vIn ∅ (M.vert x), some x, M.vOut ∅ (M.head x)⟩

lemma emptyArc_isArc (x : D) : M.IsArc ∅ (emptyArc M x) := Or.inr ⟨x, rfl⟩

lemma emptyArc_src (x : D) : (emptyArc M x).src = Sum.inr (M.vert x) := by
  show M.vIn ∅ (M.vert x) = _
  exact vIn_of_not (by simp)

lemma emptyArc_tgt (x : D) : (emptyArc M x).tgt = Sum.inr (M.vert (M.φ x)) := by
  show M.vOut ∅ (M.head x) = _
  have h : M.vOut ∅ (M.head x) = Sum.inr (M.head x) := vOut_of_not (by simp)
  rw [h]
  simp [head]

lemma arcCls_emptyArc (ω : D → ℤ × ℤ) (x : D) : M.arcCls ω (emptyArc M x) = ω x := by
  unfold arcCls
  rw [emptyArc_src]
  simp [nodeVolt, labVolt, emptyArc]

/-! ## 曲线给出的弧组 -/

variable {n : ℕ} (S : M.VFCurve n)

/-- 第 `i` 段第 `j` 步的半边 `φ^j (σ (outC i))`。 -/
def segHalf (i : Fin (n + 1)) (j : ℕ) : D := (M.φ ^ j) (M.σ (S.outC i))

lemma segHalf_succ (i : Fin (n + 1)) (j : ℕ) :
    segHalf S i (j + 1) = M.φ (segHalf S i j) := by
  simp only [segHalf, pow_succ', Perm.mul_apply]

/-- 第 `i` 段的弧。 -/
noncomputable def segArcs (i : Fin (n + 1)) : List M.Arc :=
  (List.range (S.segLen i)).map fun j => emptyArc M (segHalf S i j)

/-- 曲线的全部弧。 -/
noncomputable def arcs : List M.Arc := (List.finRange (n + 1)).flatMap (segArcs S)

lemma arcs_isArc : ∀ a ∈ arcs S, M.IsArc ∅ a := by
  intro a ha
  simp only [arcs, segArcs, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨i, -, j, -, rfl⟩ := ha
  exact emptyArc_isArc _

lemma map_src_arcs : (arcs S).map Arc.src =
    (List.finRange (n + 1)).flatMap fun i => (List.range (S.segLen i)).map fun j =>
      (Sum.inr (M.vert (segHalf S i j)) : M.Node) := by
  unfold arcs segArcs
  rw [List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun i => ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => emptyArc_src _

lemma map_tgt_arcs : (arcs S).map Arc.tgt =
    (List.finRange (n + 1)).flatMap fun i => (List.range (S.segLen i)).map fun j =>
      (Sum.inr (M.vert (segHalf S i (j + 1))) : M.Node) := by
  unfold arcs segArcs
  rw [List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun i => ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => by
    rw [segHalf_succ]
    exact emptyArc_tgt _

/-- 弧组的终点序列是起点序列的排列。 -/
lemma arcs_perm : ((arcs S).map Arc.tgt).Perm ((arcs S).map Arc.src) := by
  have hcyc : ((List.finRange (n + 1)).map fun i =>
      (Sum.inr (M.vert (segHalf S i (S.segLen i))) : M.Node)).Perm
      ((List.finRange (n + 1)).map fun i => (Sum.inr (M.vert (segHalf S i 0)) : M.Node)) := by
    have e1 : ((List.finRange (n + 1)).map fun i =>
        (Sum.inr (M.vert (segHalf S i (S.segLen i))) : M.Node)) =
        ((List.finRange (n + 1)).map fun i : Fin (n + 1) => i + 1).map
          fun i => (Sum.inr (M.vert (S.inC i)) : M.Node) := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => by
        show (Sum.inr (M.vert (segHalf S i (S.segLen i))) : M.Node) =
          Sum.inr (M.vert (S.inC (i + 1)))
        rw [segHalf, S.pow_segLen i, M.vert_σ]
    have e2 : ((List.finRange (n + 1)).map fun i =>
        (Sum.inr (M.vert (segHalf S i 0)) : M.Node)) =
        (List.finRange (n + 1)).map fun i => (Sum.inr (M.vert (S.inC i)) : M.Node) :=
      List.map_congr_left fun i _ => by
        rw [segHalf, pow_zero, Perm.one_apply, M.vert_σ, (M.vert_eq_iff _ _).2 (S.same_vertex i)]
    rw [e1, e2]
    exact (finRange_add_one_perm n).map _
  rw [map_tgt_arcs, map_src_arcs]
  exact telescope_perm (fun i j => (Sum.inr (M.vert (segHalf S i j)) : M.Node)) S.segLen _ hcyc

/-- 弧组的类就是曲线的类。 -/
lemma walkCls_arcs (τ : M.TorusCoords) : M.walkCls τ.ω (arcs S) = τ.curveCls S := by
  unfold walkCls arcs TorusCoords.curveCls
  rw [list_sum_map_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((segArcs S i).map (M.arcCls τ.ω)).sum = τ.segDisp S i
  unfold segArcs TorusCoords.segDisp
  rw [List.map_map, ← list_sum_map_range]
  congr 1
  exact List.map_congr_left fun j _ => arcCls_emptyArc _ _

end FamSpans

namespace TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- 曲线的类属于 `famW` 生成的加法子群。 -/
theorem curveCls_mem_closure_famW {n : ℕ} (S : M.VFCurve n) :
    τ.curveCls S ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)) := by
  rw [← FamSpans.walkCls_arcs S τ]
  obtain ⟨Ws, hWs, hperm⟩ :=
    CMap.exists_simpleDecomp (FamSpans.arcs_isArc S) (FamSpans.arcs_perm S)
  rw [← walkCls_perm τ.ω hperm, walkCls_flatten]
  apply AddSubgroup.list_sum_mem
  intro y hy
  obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hy
  have hfam := (hWs W hW).rewire_isFamily FamSpans.isFamily_empty
  have hsum := (hWs W hW).rewire_sum τ.ω τ.ω_α FamSpans.isFamily_empty
  rw [Finset.sum_empty, zero_sub] at hsum
  have h : M.walkCls τ.ω W = -τ.cls (M.rewire ∅ W) := by
    unfold TorusCoords.cls
    rw [hsum, neg_neg]
  rw [h]
  exact neg_mem (hfam.cls_mem_closure_famW τ)

theorem famW_spans_aux (hτ : τ.IsGood) : Lattice.Spans (famW τ) := by
  by_contra hns
  have h0 : ∀ X ∈ (τ.famW : Set (ℤ × ℤ)), ∀ Y ∈ (τ.famW : Set (ℤ × ℤ)), GNW.det X Y = 0 := by
    intro X hX Y hY
    by_contra hne
    exact hns ⟨X, hX, Y, hY, hne⟩
  have h1 : ∀ Y ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)),
      ∀ X ∈ (τ.famW : Set (ℤ × ℤ)), GNW.det X Y = 0 := by
    intro Y hY
    induction hY using AddSubgroup.closure_induction with
    | mem y hy => exact fun X hX => h0 X hX y hy
    | zero => exact fun X _ => GNW.det_zero_right X
    | add y z _ _ hy hz =>
      exact fun X hX => by rw [GNW.det_add_right, hy X hX, hz X hX, add_zero]
    | neg y _ hy => exact fun X hX => by rw [GNW.det_neg_right, hy X hX, neg_zero]
  have h2 : ∀ X ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)),
      ∀ Y ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)), GNW.det X Y = 0 := by
    intro X hX
    induction hX using AddSubgroup.closure_induction with
    | mem x hx => exact fun Y hY => h1 Y hY x hx
    | zero => exact fun Y _ => GNW.det_zero_left Y
    | add x z _ _ hx hz =>
      exact fun Y hY => by rw [GNW.det_add_left, hx Y hY, hz Y hY, add_zero]
    | neg x _ hx => exact fun Y hY => by rw [GNW.det_neg_left, hx Y hY, neg_zero]
  obtain ⟨n₁, S₁, h₁⟩ := hτ.2.1 (1, 0) (by simp)
  obtain ⟨n₂, S₂, h₂⟩ := hτ.2.1 (0, 1) (by simp)
  have h := h2 _ (curveCls_mem_closure_famW S₁) _ (curveCls_mem_closure_famW S₂)
  rw [h₁, h₂] at h
  simp [GNW.det] at h

end TorusCoords

end CMap

end GNW
