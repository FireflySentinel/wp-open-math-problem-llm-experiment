import SpherePack.SecSubmod

/-!
# Auxiliary lemmas for `SPXBAuxSub.lean`: coordinate sections via `EuclideanSpace`

The coordinate sections of a lattice `Λ ⊆ ι → ℝ` are transported to sections of the lattice
`Λ_E ⊆ EuclideanSpace ℝ ι` by the coordinate subspaces `V_a = {x | x i = 0 for β i ≠ a}`, which are
pairwise orthogonal; submodularity then follows from `SecSubmod.hsec_submodular`.
-/

open Module Real MeasureTheory
noncomputable section
namespace SpherePack
namespace SPXBAux
namespace SubAux

set_option linter.unusedSectionVars false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (β : ι → α)

/-- extension by zero (the same formula as `SPXBAux.ext0`) -/
def ext0' (S : Finset α) : ({i : ι // β i ∈ S} → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := if h : β i ∈ S then f ⟨i, h⟩ else 0
  map_add' f g := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- the coordinate subspace over `S` -/
def Wc (S : Finset α) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, β i ∉ S → x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := by simp
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- the coordinate subspace over a single `a` -/
def Vc (a : α) : Submodule ℝ (EuclideanSpace ℝ ι) := Wc β {a}

lemma vsec_eq (S : Finset α) : SecSubmod.VSec (Vc β) S = Wc β S := by
  apply le_antisymm
  · unfold SecSubmod.VSec
    refine iSup₂_le fun a ha x hx i hi => hx i ?_
    rw [Finset.mem_singleton]
    rintro rfl
    exact hi ha
  · induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = 0 := by
        ext i
        simpa using hx i (Finset.notMem_empty _)
      rw [this]; exact Submodule.zero_mem _
    | insert a S ha ih =>
      intro x hx
      have hV : SecSubmod.VSec (Vc β) (insert a S) = Vc β a ⊔ SecSubmod.VSec (Vc β) S := by
        unfold SecSubmod.VSec; exact Finset.iSup_insert a S _
      rw [hV]
      let P : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => if β i = a then x i else 0)
      have hP : P ∈ Vc β a := by
        intro i hi
        rw [Finset.mem_singleton] at hi
        simp [P, hi]
      have hQ : x - P ∈ Wc β S := by
        intro i hi
        by_cases hia : β i = a
        · simp [P, hia]
        · have : β i ∉ insert a S := by
            rw [Finset.mem_insert]; push Not; exact ⟨hia, hi⟩
          simp [P, hia, hx i this]
      exact Submodule.mem_sup.2 ⟨P, hP, x - P, ih hQ, by abel⟩

lemma vc_orth : Pairwise (fun a b => Vc β a ⟂ Vc β b) := by
  intro a b hab
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hia : β i = a
  · have : β i ∉ ({b} : Finset α) := by
      rw [Finset.mem_singleton, hia]; exact hab
    simp [hv i this]
  · have : β i ∉ ({a} : Finset α) := by rw [Finset.mem_singleton]; exact hia
    simp [hu i this]

lemma sum_ext0 (S : Finset α) (g : {i : ι // β i ∈ S} → ℝ) :
    ∑ i, (if h : β i ∈ S then g ⟨i, h⟩ else 0) = ∑ j, g j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => β i ∈ S)]
  have h2 : ∑ i : {x // ¬β x ∈ S}, (if h : β i ∈ S then g ⟨i, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [i.2]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.2]

/-- the linear map `EuclideanSpace ℝ {i // β i ∈ S} → Wc β S` -/
def PhiL (S : Finset α) : EuclideanSpace ℝ {i : ι // β i ∈ S} →ₗ[ℝ] Wc β S where
  toFun x := ⟨WithLp.toLp 2 (ext0' β S (WithLp.ofLp x)), fun i hi => by simp [ext0', hi]⟩
  map_add' x y := by ext i; simp [ext0']; split_ifs <;> simp
  map_smul' c x := by ext i; simp [ext0']

lemma PhiL_bij (S : Finset α) : Function.Bijective (PhiL β S) := by
  constructor
  · intro x y hxy
    have := congrArg (fun z : Wc β S => (z : EuclideanSpace ℝ ι)) hxy
    ext j
    have h := congrArg (fun z : EuclideanSpace ℝ ι => z j.1) this
    simpa [PhiL, ext0', j.2] using h
  · intro y
    refine ⟨WithLp.toLp 2 (fun j => (y : EuclideanSpace ℝ ι) j.1), ?_⟩
    ext i
    simp only [PhiL, LinearMap.coe_mk, AddHom.coe_mk, ext0']
    by_cases hi : β i ∈ S
    · simp [hi]
    · simp [hi, y.2 i hi]

lemma PhiL_inner (S : Finset α) (x y : EuclideanSpace ℝ {i : ι // β i ∈ S}) :
    inner ℝ (PhiL β S x) (PhiL β S y) = inner ℝ x y := by
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [PhiL, LinearMap.coe_mk, AddHom.coe_mk, ext0', dotProduct, star_trivial]
  rw [← sum_ext0 β S]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- the linear isometry `EuclideanSpace ℝ {i // β i ∈ S} ≃ VSec (Vc β) S` -/
def Phi (S : Finset α) : EuclideanSpace ℝ {i : ι // β i ∈ S} ≃ₗᵢ[ℝ] SecSubmod.VSec (Vc β) S :=
  ((LinearEquiv.ofBijective (PhiL β S) (PhiL_bij β S)).isometryOfInner
    (PhiL_inner β S)).trans (LinearIsometryEquiv.ofEq _ _ (vsec_eq β S).symm)

lemma Phi_coe (S : Finset α) (x : EuclideanSpace ℝ {i : ι // β i ∈ S}) :
    ((Phi β S x : SecSubmod.VSec (Vc β) S) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 (ext0' β S (WithLp.ofLp x)) := rfl

/-- the continuous linear equivalence `({i // β i ∈ S} → ℝ) ≃ VSec (Vc β) S` -/
def phi (S : Finset α) : ({i : ι // β i ∈ S} → ℝ) ≃L[ℝ] SecSubmod.VSec (Vc β) S :=
  (EuclideanSpace.equiv {i : ι // β i ∈ S} ℝ).symm.trans (Phi β S).toContinuousLinearEquiv

lemma phi_coe (S : Finset α) (f : {i : ι // β i ∈ S} → ℝ) :
    ((phi β S f : SecSubmod.VSec (Vc β) S) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 (ext0' β S f) := rfl

lemma phi_mp (S : Finset α) : MeasurePreserving (phi β S) := by
  have h1 := (Phi β S).measurePreserving
  have h2 := PiLp.volume_preserving_toLp {i : ι // β i ∈ S}
  exact h1.comp h2

variable (Λ : Submodule ℤ (ι → ℝ))

/-- the lattice `Λ` in `EuclideanSpace ℝ ι` -/
abbrev ΛE : Submodule ℤ (EuclideanSpace ℝ ι) :=
  ZLattice.comap ℝ Λ (EuclideanSpace.equiv ι ℝ).toLinearMap

lemma comap_phi (S : Finset α) :
    ZLattice.comap ℝ ((ΛE Λ).comap ((SecSubmod.VSec (Vc β) S).subtype.restrictScalars ℤ))
      (phi β S).toLinearMap = Λ.comap ((ext0' β S).restrictScalars ℤ) := by
  ext f
  rfl

lemma comap_phi_symm (S : Finset α) :
    ZLattice.comap ℝ (Λ.comap ((ext0' β S).restrictScalars ℤ)) (phi β S).symm.toLinearMap =
      (ΛE Λ).comap ((SecSubmod.VSec (Vc β) S).subtype.restrictScalars ℤ) := by
  rw [← comap_phi]
  ext x
  simp [ZLattice.comap]

theorem main_aux [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hspan : ∀ S : Finset α,
      Submodule.span ℝ ((Λ.comap ((ext0' β S).restrictScalars ℤ) : Set ({i : ι // β i ∈ S} → ℝ))) = ⊤)
    (S S' : Finset α) :
    2 * Real.log (ZLattice.covolume (Λ.comap ((ext0' β (S ∪ S')).restrictScalars ℤ))) +
      2 * Real.log (ZLattice.covolume (Λ.comap ((ext0' β (S ∩ S')).restrictScalars ℤ))) ≤
    2 * Real.log (ZLattice.covolume (Λ.comap ((ext0' β S).restrictScalars ℤ))) +
      2 * Real.log (ZLattice.covolume (Λ.comap ((ext0' β S').restrictScalars ℤ))) := by
  have hfull : ∀ X : Finset α, Submodule.span ℝ
      (((ΛE Λ).comap ((SecSubmod.VSec (Vc β) X).subtype.restrictScalars ℤ)) :
        Set (SecSubmod.VSec (Vc β) X)) = ⊤ := by
    intro X
    rw [← comap_phi_symm]
    apply ZLattice.comap_span_top ℝ _ (hspan X)
    rw [LinearEquiv.range (phi β X).symm.toLinearEquiv]
    exact Set.subset_univ _
  have key : ∀ X : Finset α,
      SecSubmod.hsec (ΛE Λ) (Vc β) X =
        2 * Real.log (ZLattice.covolume (Λ.comap ((ext0' β X).restrictScalars ℤ))) := by
    intro X
    haveI : DiscreteTopology ((ΛE Λ).comap
        ((SecSubmod.VSec (Vc β) X).subtype.restrictScalars ℤ)) :=
      ZLattice.comap_discreteTopology (K := ℝ) (L := ΛE Λ)
        (e := (SecSubmod.VSec (Vc β) X).subtype) continuous_subtype_val Subtype.val_injective
    haveI : IsZLattice ℝ ((ΛE Λ).comap
        ((SecSubmod.VSec (Vc β) X).subtype.restrictScalars ℤ)) := ⟨hfull X⟩
    unfold SecSubmod.hsec
    rw [← comap_phi, ZLattice.covolume_comap _ volume volume (phi_mp β X)]
  have := SecSubmod.hsec_submodular (ΛE Λ) (Vc β) (vc_orth β) hfull S S'
  rwa [key, key, key, key] at this

end SubAux
end SPXBAux
end SpherePack
