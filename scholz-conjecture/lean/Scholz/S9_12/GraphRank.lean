module

public import Mathlib

@[expose] public section

/-!
# 第 10.1 节：二部图边向量的秩

顶点 `A ⊕ B`，边集 `E ⊆ A × B`，边向量 `e_a + e_b`。所张空间的维数至少为
顶点数减连通分支数（含孤立点）。

证明：张成空间的对偶零化子中的线性函数 `φ` 满足 `φ(e_b) = -φ(e_a)`，于是在每个连通分支上
由一个顶点的值决定；故零化子的维数不超过分支数。
-/

open Finset

namespace Scholz.S9_12

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- 边集对应的二部图。 -/
def bipGraph (E : Finset (A × B)) : SimpleGraph (A ⊕ B) :=
  SimpleGraph.fromRel fun x y => ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a, b) ∈ E

open Classical in
noncomputable instance (E : Finset (A × B)) : DecidableRel (bipGraph E).Adj := fun _ _ =>
  Classical.propDecidable _

/-- 边向量。 -/
def edgeVec (x : A × B) : (A ⊕ B) → ℚ := Pi.single (Sum.inl x.1) 1 + Pi.single (Sum.inr x.2) 1

/-- 零化子中的函数沿边变号。 -/
lemma annih_adj (E : Finset (A × B)) (φ : Module.Dual ℚ ((A ⊕ B) → ℚ))
    (hφ : ∀ x ∈ E, φ (edgeVec x) = 0) {u v : A ⊕ B} (h : (bipGraph E).Adj u v) :
    φ (Pi.single v 1) = -φ (Pi.single u 1) := by
  rcases h with ⟨_, ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩⟩
  · have := hφ (a, b) h; unfold edgeVec at this; rw [map_add] at this; linarith
  · have := hφ (a, b) h; unfold edgeVec at this; rw [map_add] at this; linarith

lemma annih_walk (E : Finset (A × B)) (φ : Module.Dual ℚ ((A ⊕ B) → ℚ))
    (hφ : ∀ x ∈ E, φ (edgeVec x) = 0) {u v : A ⊕ B} (p : (bipGraph E).Walk u v)
    (hu : φ (Pi.single u 1) = 0) : φ (Pi.single v 1) = 0 := by
  induction p with
  | nil => exact hu
  | cons h _ ih =>
    apply ih
    rw [annih_adj E φ hφ h, hu, neg_zero]

/-- 边向量张成空间的维数至少为顶点数减连通分支数。 -/
theorem finrank_edgeVec_ge (E : Finset (A × B)) :
    Fintype.card (A ⊕ B) - Fintype.card (bipGraph E).ConnectedComponent ≤
      Module.finrank ℚ (Submodule.span ℚ (edgeVec '' (E : Set (A × B)))) := by
  classical
  set W := Submodule.span ℚ (edgeVec '' (E : Set (A × B))) with hW
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fintype_fun_eq_card] at hsum
  -- 零化子到分支取值的单射
  let Φ : W.dualAnnihilator →ₗ[ℚ] ((bipGraph E).ConnectedComponent → ℚ) :=
    { toFun := fun φ C => φ.1 (Pi.single C.out (1 : ℚ))
      map_add' := by intro φ ψ; ext C; simp
      map_smul' := by intro c φ; ext C; simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ0
    have hann : ∀ x ∈ E, φ.1 (edgeVec x) = 0 := by
      intro x hx
      have hmem : edgeVec x ∈ W := Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mp φ.2 _ hmem
    have hall : ∀ v, φ.1 (Pi.single v 1) = 0 := by
      intro v
      set C := (bipGraph E).connectedComponentMk v
      have hC : φ.1 (Pi.single C.out 1) = 0 := by
        have := congrFun hφ0 C; simpa [Φ] using this
      have hreach : (bipGraph E).Reachable C.out v := by
        have := C.out_eq
        exact SimpleGraph.ConnectedComponent.exact this
      obtain ⟨p⟩ := hreach
      exact annih_walk E _ hann p hC
    apply Subtype.ext
    apply (Pi.basisFun ℚ (A ⊕ B)).ext
    intro v
    simp only [Pi.basisFun_apply, Submodule.coe_zero, LinearMap.zero_apply]
    exact hall v
  have hle : Module.finrank ℚ W.dualAnnihilator ≤ Fintype.card (bipGraph E).ConnectedComponent := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

/-- 连通分支数至多为低度数顶点数加 `|V|/(D+1)`：含高度数顶点的分支至少有 `D+1` 个顶点。 -/
theorem card_cc_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Lw : Finset V) (D : ℕ) (hdeg : ∀ v, v ∉ Lw → D ≤ G.degree v) :
    (Fintype.card G.ConnectedComponent : ℝ) ≤ Lw.card + (Fintype.card V : ℝ) / (D + 1) := by
  classical
  set CL := (univ : Finset G.ConnectedComponent).filter fun C => C.out ∈ Lw ∧
    ∀ v, G.connectedComponentMk v = C → v ∈ Lw with hCL
  set CH := (univ : Finset G.ConnectedComponent).filter fun C => ¬ (C.out ∈ Lw ∧
    ∀ v, G.connectedComponentMk v = C → v ∈ Lw) with hCH
  have hsplit : Fintype.card G.ConnectedComponent = CL.card + CH.card := by
    rw [← Finset.card_univ, hCL, hCH, Finset.card_filter_add_card_filter_not]
  -- 低分支：由代表元单射到 Lw
  have hlow : CL.card ≤ Lw.card := by
    apply Finset.card_le_card_of_injOn (fun C => C.out)
    · intro C hC; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hC)).2.1
    · intro C _ C' _ h
      have := congrArg G.connectedComponentMk h
      have e1 : G.connectedComponentMk C.out = C := C.out_eq
      have e2 : G.connectedComponentMk C'.out = C' := C'.out_eq
      rw [← e1, ← e2]; exact this
  -- 高分支：每个至少 D+1 个顶点
  have hsize : ∀ C ∈ CH, D + 1 ≤ (univ.filter fun v => G.connectedComponentMk v = C).card := by
    intro C hC
    have hC' := (Finset.mem_filter.mp hC).2
    obtain ⟨v0, hv0⟩ : ∃ v0, G.connectedComponentMk v0 = C ∧ v0 ∉ Lw := by
      by_contra hcon
      push Not at hcon
      apply hC'
      exact ⟨hcon _ C.out_eq, fun v hv => hcon v hv⟩
    have hsub : insert v0 (G.neighborFinset v0) ⊆ univ.filter fun v => G.connectedComponentMk v = C := by
      intro v hv
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | hv
      · exact hv0.1
      · rw [← hv0.1]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hv).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset])] at hcard
    have := hdeg v0 hv0.2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  have hsum : ∑ C ∈ CH, (univ.filter fun v => G.connectedComponentMk v = C).card ≤ Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset G.ConnectedComponent))
      (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hhigh : (CH.card : ℝ) * (D + 1) ≤ Fintype.card V := by
    have : CH.card * (D + 1) ≤ Fintype.card V := by
      calc CH.card * (D + 1) = ∑ C ∈ CH, (D + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hsize
        _ ≤ _ := hsum
    exact_mod_cast this
  have hD : (0 : ℝ) < D + 1 := by positivity
  have hhigh' : (CH.card : ℝ) ≤ Fintype.card V / (D + 1) := by
    rw [le_div_iff₀ hD]; exact hhigh
  rw [hsplit]; push_cast
  have : (CL.card : ℝ) ≤ Lw.card := by exact_mod_cast hlow
  linarith

end Scholz.S9_12
