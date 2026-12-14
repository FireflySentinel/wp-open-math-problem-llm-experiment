import Mathlib

/-!
# General covolume facts for the back segment of Lemma 3 (§2.4 of the proof with explicit constants)

Lattices in `ι → ℝ`: projection formula for a lattice in `α ⊕ β → ℝ` whose intersection with the
`β`-coordinates is known, sublattice comparisons, empty index sets.
-/

open Module MeasureTheory

noncomputable section
namespace SpherePack
namespace SPXBAux

/-- projection formula: if `P` is the projection of `L` to the `α`-coordinates and `Q` the slice
`L ∩ (0 × ℝ^β)`, then `covol L = covol P · covol Q`. -/
theorem covol_proj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (L : Submodule ℤ (α ⊕ β → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (P : Submodule ℤ (α → ℝ)) [DiscreteTopology P] [IsZLattice ℝ P]
    (Q : Submodule ℤ (β → ℝ)) [DiscreteTopology Q] [IsZLattice ℝ Q]
    (hP : ∀ x, x ∈ P ↔ ∃ w, Sum.elim x w ∈ L) (hQ : ∀ w, w ∈ Q ↔ Sum.elim (0 : α → ℝ) w ∈ L) :
    ZLattice.covolume L = ZLattice.covolume P * ZLattice.covolume Q := by
  classical
  let bP := IsZLattice.basis P
  let bQ := IsZLattice.basis Q
  have hw : ∀ i, ∃ w, Sum.elim (bP i : α → ℝ) w ∈ L := fun i => (hP _).1 (bP i).2
  choose w hwL using hw
  let F : α ⊕ β → (α ⊕ β → ℝ) :=
    Sum.elim (fun i => Sum.elim (bP i : α → ℝ) (w i)) (fun j => Sum.elim (0 : α → ℝ) (bQ j : β → ℝ))
  have hFL : ∀ i, F i ∈ L := by
    rintro (i | j)
    · exact hwL i
    · exact (hQ _).1 (bQ j).2
  let F' : α ⊕ β → L := fun i => ⟨F i, hFL i⟩
  have hF'v : ∀ i, (F' i : α ⊕ β → ℝ) = F i := fun i => rfl
  have hli : LinearIndependent ℤ F' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i, g i • F i = 0 := by
      have := congrArg Subtype.val hg
      simpa [F', Submodule.coe_sum] using this
    have hα : ∑ i, g (Sum.inl i) • bP i = 0 := by
      apply Subtype.ext
      funext a
      have := congrFun hg' (Sum.inl a)
      simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, F, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] at this
      simpa [Submodule.coe_sum] using this
    have hα' : ∀ i, g (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.1 bP.linearIndependent) _ hα
    have hβ : ∑ j, g (Sum.inr j) • bQ j = 0 := by
      apply Subtype.ext
      funext b
      have := congrFun hg' (Sum.inr b)
      simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, F, Sum.elim_inl,
        Sum.elim_inr, hα', zero_smul, Finset.sum_const_zero, zero_add] at this
      simpa [Submodule.coe_sum] using this
    have hβ' : ∀ j, g (Sum.inr j) = 0 :=
      (Fintype.linearIndependent_iff.1 bQ.linearIndependent) _ hβ
    rintro (i | j)
    · exact hα' i
    · exact hβ' j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range F') := by
    rintro ⟨f, hf⟩ -
    have hfP : (fun a => f (Sum.inl a)) ∈ P := (hP _).2 ⟨fun b => f (Sum.inr b), by
      convert hf using 1; funext x; cases x <;> rfl⟩
    set cP := bP.repr ⟨_, hfP⟩ with hcP
    have hsumP : ∑ i, cP i • (bP i : α → ℝ) = fun a => f (Sum.inl a) := by
      have := congrArg Subtype.val (bP.sum_repr ⟨_, hfP⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this
    set g : α ⊕ β → ℝ := f - ∑ i, cP i • F (Sum.inl i) with hg
    have hgL : g ∈ L := sub_mem hf (Submodule.sum_mem _ fun i _ => L.smul_mem _ (hFL _))
    have hgα : ∀ a, g (Sum.inl a) = 0 := by
      intro a
      have := congrFun hsumP a
      simp only [Finset.sum_apply, Pi.smul_apply] at this
      simp only [hg, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, F, Sum.elim_inl]
      rw [this, sub_self]
    have hgQ : (fun b => g (Sum.inr b)) ∈ Q := (hQ _).2 (by
      convert hgL using 1; funext x; cases x with
      | inl a => simp [hgα]
      | inr b => rfl)
    set cQ := bQ.repr ⟨_, hgQ⟩ with hcQ
    have hsumQ : ∑ j, cQ j • (bQ j : β → ℝ) = fun b => g (Sum.inr b) := by
      have := congrArg Subtype.val (bQ.sum_repr ⟨_, hgQ⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this
    have hgeq : g = ∑ j, cQ j • F (Sum.inr j) := by
      funext x
      cases x with
      | inl a =>
        rw [hgα a, Finset.sum_apply]
        simp [F]
      | inr b =>
        have h1 := congrFun hsumQ b
        rw [Finset.sum_apply] at h1 ⊢
        simp only [Pi.smul_apply] at h1 ⊢
        rw [← h1]
        rfl
    have hfeq : f = ∑ i, cP i • F (Sum.inl i) + ∑ j, cQ j • F (Sum.inr j) := by
      rw [← hgeq, hg]; abel
    have hrep : (⟨f, hf⟩ : L) = ∑ i, cP i • F' (Sum.inl i) + ∑ j, cQ j • F' (Sum.inr j) := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, hF'v]
      exact hfeq
    rw [hrep]
    refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  let bL : Basis (α ⊕ β) ℤ L := Basis.mk hli hsp
  have hbL : ∀ i, (bL i : α ⊕ β → ℝ) = F i := fun i => by
    simp only [bL, Basis.mk_apply, hF'v]
  rw [ZLattice.covolume_eq_det L bL, ZLattice.covolume_eq_det P bP, ZLattice.covolume_eq_det Q bQ]
  have hM : (Matrix.of (Subtype.val ∘ ⇑bL) : Matrix (α ⊕ β) (α ⊕ β) ℝ) =
      Matrix.fromBlocks (Matrix.of (Subtype.val ∘ ⇑bP)) (Matrix.of w) 0
        (Matrix.of (Subtype.val ∘ ⇑bQ)) := by
    ext (i | j) (a | b) <;> simp [hbL, F, Matrix.fromBlocks]
  rw [hM, Matrix.det_fromBlocks_zero₂₁, abs_mul]

/-- sublattice: `covol L₁ = covol L₂ · [L₂ : L₁]` -/
theorem covol_eq_mul_relIndex {ι : Type*} [Fintype ι] (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ = ZLattice.covolume L₂ * L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
  have h1 := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ h
  have h2 := ZLattice.covolume_pos L₂ volume
  rw [← h1]
  field_simp

theorem relIndex_pos {ι : Type*} [Fintype ι] (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    1 ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
  have h1 := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ h
  have h2 := ZLattice.covolume_pos L₂ volume
  have h3 := ZLattice.covolume_pos L₁ volume
  have : (0 : ℝ) < L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
    rw [← h1]; positivity
  exact_mod_cast this

/-- a sublattice of full rank has larger covolume -/
theorem covol_le_of_le {ι : Type*} [Fintype ι] (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₂ ≤ ZLattice.covolume L₁ := by
  rw [covol_eq_mul_relIndex L₁ L₂ h]
  have h1 : (1 : ℝ) ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
    exact_mod_cast relIndex_pos L₁ L₂ h
  have h2 := ZLattice.covolume_pos L₂ volume
  nlinarith

/-- covolume over an empty index set -/
theorem covol_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (L : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] : ZLattice.covolume L = 1 := by
  classical
  rw [ZLattice.covolume_eq_det L (IsZLattice.basis L), Matrix.det_isEmpty, abs_one]

end SPXBAux
end SpherePack
