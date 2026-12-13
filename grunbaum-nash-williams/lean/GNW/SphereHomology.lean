module

public import GNW.TorusHomologyTreeBFS
public import GNW.TorusHomologyWalk

@[expose] public section

/-!
# 球面地图上的上闭链与闭链

接口由 br-gnw-lean-d 定下。球面地图（连通且 `V - E + F = 2`）上：

* `IsSphere.exists_vertexPotential`：整数上闭链（反对称、每个面上和为零）是上边缘
  `η d = P (head d) - P (vert d)`。
* `IsSphere.exists_vertexPotential₂`：`ℤ × ℤ` 值的同样结论。
* `IsSphere.exists_facePotential`：整数闭链是面边界的整数组合，即有面高
  `flowN m d = b (face d) - b (face (α d))`。

证法：树—余树分解。取原图的生成树 `T`，再在对偶图（`homDual`，顶点是面）中只用 `T` 以外的边
取生成树 `T'`。由 `V - E + F = 2`，`T` 与 `T'` 的边合起来就是全部边（`SphTreeCotree`）。
上闭链减去沿 `T` 积分得到的上边缘后只在 `T'` 上非零，由 `BFSTree.eq_zero_of_balanced` 为零；
闭链的流量减去沿 `T'` 积分得到的面函数的差后只在 `T` 上非零，同样为零。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {N : CMap D}

/-- 球面地图的树—余树分解：原图的生成树 `T`，对偶图中只用 `T` 以外的边的生成树 `T'`，
二者的半边覆盖全部半边。 -/
structure SphTreeCotree (M : CMap D) where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d

/-- 球面地图（半边非空）有树—余树分解。 -/
theorem IsSphere.exists_sphTreeCotree (h : N.IsSphere) [Nonempty D] :
    Nonempty N.SphTreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  -- 原图的生成树
  have hreach : ∀ v, Relation.ReflTransGen (N.AStep fun _ => True) (N.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := N.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [N.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := N.exists_bfsTree (fun _ => True) (N.vert d0) hreach
  -- 对偶图中不用树边的可达性
  have hreach' : ∀ v, Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (N.homDual.vert d0) v := by
    let R : N.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) v
    let b : N.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : N.BalancedN (fun d => b (N.face d)) := N.balancedN_face b
    have hsupp : ∀ d, N.flowN (fun d => b (N.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (N.face d) → R (N.face (N.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (N.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (N.face (N.α d)) → R (N.face d) := fun hR =>
        hR.tail ⟨N.α d, hT', rfl, by show N.face (N.α (N.α d)) = N.face d; rw [N.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (N.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (N.flowN_α _) hbal hsupp
    have hc : ∀ d, b (N.face (N.α d)) = b (N.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (N.face e) = b (N.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← N.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := N.homDual.vert_surjective v
    have h0 : b (N.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := N.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) hreach'
  -- 计数
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card N.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.vert d0⟩
  have hF : Fintype.card N.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.homDual.vert d0⟩
  have heu : (Fintype.card N.Vertex : ℤ) - Fintype.card N.Edge +
      Fintype.card N.homDual.Vertex = 2 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card N.Face = Fintype.card N.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset N.Edge := T.edges
  let E2 : Finset N.Edge := T'.edges
  have hmem1 : ∀ d, N.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, N.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := N.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card N.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card N.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hL' : (E1 ∪ E2)ᶜ = ∅ := Finset.card_eq_zero.1 hL
  refine ⟨⟨N.vert d0, T, N.homDual.vert d0, T', fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr h2
  exfalso
  have hd : N.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hL'] at hd
  simp at hd

namespace SphTreeCotree

variable {M : CMap D}

/-- 树—余树分解上，整数上闭链是上边缘。 -/
theorem exists_vertexPotential (K : M.SphTreeCotree) (η : D → ℤ) (hη : M.IsCocycle η) :
    ∃ P : M.Vertex → ℤ, ∀ d, η d = P (M.head d) - P (M.vert d) := by
  obtain ⟨hηα, hηF⟩ := hη
  set a := K.T.pot η with ha
  refine ⟨a, fun d => ?_⟩
  -- `ζ = η - δa` 只在对偶树上非零，故为零
  let ζ : D → ℤ := fun d => η d - (a (M.head d) - a (M.vert d))
  have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
    intro d
    show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) =
      -(η d - (a (M.head d) - a (M.vert d)))
    have hh : M.head (M.α d) = M.vert d := by simp [head]
    have hv : M.vert (M.α d) = M.head d := rfl
    rw [hηα, hh, hv]
    ring
  have hζsum : ∀ v : M.homDual.Vertex,
      ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
    intro v
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
        (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
    simp only [ζ]
    rw [Finset.sum_sub_distrib, e1, e2, sub_zero]
  have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exfalso
      apply hd
      show η d - (a (M.head d) - a (M.vert d)) = 0
      rw [K.T.eq_coboundary_of_isTreeDart η hηα h]
      ring
    · exact h
  have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
  have := congrFun hζ d
  simp only [ζ, Pi.zero_apply] at this
  linarith

/-- 树—余树分解上，整数闭链有面高。 -/
theorem exists_facePotential (K : M.SphTreeCotree) (n : D → ℤ) (hn : M.BalancedN n) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) := by
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exact h
    · exact absurd (hg_dual d h) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith

end SphTreeCotree

/-- 球面地图上的整数上闭链是上边缘。 -/
theorem IsSphere.exists_vertexPotential (hs : N.IsSphere) (η : D → ℤ) (hη : N.IsCocycle η) :
    ∃ P : N.Vertex → ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_vertexPotential η hη

/-- `ℤ × ℤ` 值的上闭链是上边缘。 -/
theorem IsSphere.exists_vertexPotential₂ (hs : N.IsSphere) (η : D → ℤ × ℤ)
    (hα : ∀ d, η (N.α d) = -η d)
    (hF : ∀ F : N.Face, ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), η d = 0) :
    ∃ P : N.Vertex → ℤ × ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  have h1 : N.IsCocycle (fun d => (η d).1) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).1 = -(η d).1
      rw [hα]; rfl
    · rw [← Prod.fst_sum, hF F]; rfl
  have h2 : N.IsCocycle (fun d => (η d).2) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).2 = -(η d).2
      rw [hα]; rfl
    · rw [← Prod.snd_sum, hF F]; rfl
  obtain ⟨P1, hP1⟩ := hs.exists_vertexPotential _ h1
  obtain ⟨P2, hP2⟩ := hs.exists_vertexPotential _ h2
  refine ⟨fun v => (P1 v, P2 v), fun d => ?_⟩
  ext
  · exact hP1 d
  · exact hP2 d

/-- 球面地图上的整数闭链有面高。 -/
theorem IsSphere.exists_facePotential (hs : N.IsSphere) (m : D → ℤ) (hm : N.BalancedN m) :
    ∃ b : N.Face → ℤ, ∀ d, N.flowN m d = b (N.face d) - b (N.face (N.α d)) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_facePotential m hm

end GNW.CMap
