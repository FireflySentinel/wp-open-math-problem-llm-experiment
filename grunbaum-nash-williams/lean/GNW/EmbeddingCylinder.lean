module

public import GNW.EmbeddingCut
public import GNW.EmbeddingEuler
public import GNW.EmbeddingGlue

@[expose] public section

/-!
# 圆柱与盘

* 环面地图沿简单闭曲线切开、切开后连通（曲线本质），得到球面地图（圆柱：两个洞是两个新面）。
* 连通地图（圆柱）沿从一个面到另一个面的简单弧切开仍连通，Euler 示性数不变；
  于是从圆柱得到球面地图（盘：一个边界面）。
-/

open Equiv Function

namespace GNW.CMap

set_option linter.unusedSectionVars false

variable {D : Type*} [DecidableEq D] {M : CMap D}

/-- 同一面内的两半边可用 `σ`、`α` 前进步互相到达。 -/
lemma reach_of_face_eq [Finite D] (K : CMap D) {a b : D} (h : K.face a = K.face b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b := by
  rw [face_eq_iff] at h
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)

/-- 环面地图沿简单闭曲线切开，切开后连通时得到球面地图（圆柱）。 -/
theorem VFCurve.cut_isSphere [Fintype D] {n : ℕ} {S : M.VFCurve n} (hM : M.IsTorus)
    (hS : S.IsSimple) (hc : S.cut.Connected) : S.cut.IsSphere :=
  ⟨hc, by rw [VFCurve.cut_euler hS, hM.2]; norm_num⟩

namespace VFArc

variable {bL bR : M.Face} {m : ℕ} {A : M.VFArc bL bR m}

lemma inC_injective (hA : A.IsSimple) : Injective A.inC := fun i j h =>
  hA.1 (by simp only [vertex, h])

lemma outC_injective (hA : A.IsSimple) : Injective A.outC := fun i j h =>
  hA.1 (by rw [← vert_outC, ← vert_outC, h])

lemma inC_ne_outC (hA : A.IsSimple) (i j : Fin (m + 1)) : A.inC i ≠ A.outC j := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact A.ne i h
  · exact hij (hA.1 (show M.vert (A.inC i) = A.vertex j by rw [h, vert_outC]))

theorem cut_σ_inC (hA : A.IsSimple) (i : Fin (m + 1)) : A.cut.σ (A.inC i) = M.σ (A.outC i) := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_left (List.nodup_finRange _) (inC_injective hA)
    (outC_injective hA) (inC_ne_outC hA) (List.mem_finRange i)]

theorem cut_σ_outC (hA : A.IsSimple) (i : Fin (m + 1)) : A.cut.σ (A.outC i) = M.σ (A.inC i) := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_right (List.nodup_finRange _) (inC_injective hA)
    (outC_injective hA) (inC_ne_outC hA) (List.mem_finRange i)]

lemma cut_σ_of_ne {z : D} (hz : ∀ i, z ≠ A.inC i ∧ z ≠ A.outC i) : A.cut.σ z = M.σ z := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_of_forall_ne _ _ _ _ (fun i _ => hz i)]

lemma onFace_α_inC (i : Fin (m + 1)) : A.OnFace (M.α (A.inC i)) := by
  induction i using Fin.cases with
  | zero => exact Or.inl A.face_α_inC_zero
  | succ j => exact Or.inr (Or.inr ⟨j, A.face_α_inC_succ j⟩)

lemma onFace_α_outC (i : Fin (m + 1)) : A.OnFace (M.α (A.outC i)) := by
  induction i using Fin.lastCases with
  | last => exact Or.inr (Or.inl A.face_α_outC_last)
  | cast j => exact Or.inr (Or.inr ⟨j, A.face_α_outC_castSucc j⟩)

/-- 切开后，角对两端的新角在同一个（新边界）面里。 -/
lemma cut_face_σ_inC_eq_outC [Fintype D] (hA : A.IsSimple) (i : Fin (m + 1)) :
    A.cut.face (A.cut.σ (A.inC i)) = A.cut.face (A.cut.σ (A.outC i)) := by
  rw [← face_α_eq_face_σ, ← face_α_eq_face_σ, cut_α,
    cut_face_eq_bnd hA (onFace_α_inC i), cut_face_eq_bnd hA (onFace_α_outC i)]

/-- 连通地图沿简单弧切开仍连通。 -/
theorem cut_connected [Fintype D] (hM : M.Connected) (hA : A.IsSimple) : A.cut.Connected := by
  have step : ∀ x y, (y = M.σ x ∨ y = M.α x) →
      Relation.ReflTransGen (fun x y => y = A.cut.σ x ∨ y = A.cut.α x) x y := by
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ i, x = A.inC i ∨ x = A.outC i
      · obtain ⟨i, rfl | rfl⟩ := hx
        · rw [← cut_σ_outC hA i]
          exact Relation.ReflTransGen.head (Or.inl rfl)
            (reach_of_face_eq _ (cut_face_σ_inC_eq_outC hA i))
        · rw [← cut_σ_inC hA i]
          exact Relation.ReflTransGen.head (Or.inl rfl)
            (reach_of_face_eq _ (cut_face_σ_inC_eq_outC hA i).symm)
      · push Not at hx
        exact Relation.ReflTransGen.single (Or.inl (cut_σ_of_ne hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  intro d e
  induction hM d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)

/-- 球面地图（圆柱）沿两个不同面之间的简单弧切开得到球面地图（盘）。 -/
theorem cut_isSphere [Fintype D] (hM : M.IsSphere) (hA : A.IsSimple) : A.cut.IsSphere :=
  ⟨cut_connected hM.1 hA, by rw [cut_euler hA, hM.2]⟩

/-- 弧的角对都在同一顶点处（用于把切开后的顶点投影回原顶点）。 -/
lemma pairsAtVertices (A : M.VFArc bL bR m) : M.PairsAtVertices A.pairs := by
  intro p hp
  simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact A.same_vertex i

end VFArc

end GNW.CMap
