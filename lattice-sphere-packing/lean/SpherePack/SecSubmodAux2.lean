import Mathlib

/-!
# Auxiliary lemmas for `SecSubmod.lean`: covolumes as Gram determinants, indices
-/

open Module Real MeasureTheory
noncomputable section
namespace SpherePack
namespace SecSubmodAux

/-- The squared covolume of a lattice is the Gram determinant of any `ℤ`-basis. -/
lemma covol_sq_eq_det_gram {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (bZ : Basis κ ℤ L) :
    (ZLattice.covolume L) ^ 2 = (Matrix.gram ℝ (fun i => (bZ i : W))).det := by
  have hcard : Fintype.card κ = finrank ℝ W := by
    rw [← ZLattice.rank ℝ L, Module.finrank_eq_card_basis bZ]
  let b₀ : OrthonormalBasis κ ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq hcard).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume bZ b₀.toBasis]
  have hvol : (volume : Measure W).real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
    simp
  rw [hvol, mul_one, sq_abs, Matrix.gram_eq_conjTranspose_mul b₀, Matrix.det_mul,
    Matrix.det_conjTranspose, Basis.det_apply]
  simp only [star_trivial, sq]
  congr 2

/-- Gram determinant of the concatenation of two mutually orthogonal families. -/
lemma det_gram_sum_elim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (u : ι → E) (w : κ → E) (h : ∀ i j, inner ℝ (u i) (w j) = 0) :
    (Matrix.gram ℝ (Sum.elim u w)).det = (Matrix.gram ℝ u).det * (Matrix.gram ℝ w).det := by
  have : Matrix.gram ℝ (Sum.elim u w) = Matrix.fromBlocks (Matrix.gram ℝ u) 0 0 (Matrix.gram ℝ w) := by
    ext (i | i) (j | j) <;> simp [Matrix.gram_apply, h, real_inner_comm]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

/-- The index inequality behind submodularity. -/
lemma relIndex_mul_le {G : Type*} [AddCommGroup G] (D₁ M₁ D₂ M₂ D M₃ : AddSubgroup G)
    (hM1 : M₁ ≤ M₃) (hM2 : M₂ ≤ M₃) (hD1 : D₁ ≤ D) (hD2 : D₂ ≤ D)
    (hkey : ∀ x ∈ M₁, ∀ y ∈ M₂, x + y ∈ D → x ∈ D₁ ∧ y ∈ D₂) (hfin : D.relIndex M₃ ≠ 0) :
    D₁.relIndex M₁ * D₂.relIndex M₂ ≤ D.relIndex M₃ := by
  let s : M₁ × M₂ →+ M₃ :=
    { toFun := fun p => ⟨p.1 + p.2, M₃.add_mem (hM1 p.1.2) (hM2 p.2.2)⟩
      map_zero' := by ext; simp
      map_add' := by intro p q; ext; simp; abel }
  let Φ : M₁ × M₂ →+ M₃ ⧸ D.addSubgroupOf M₃ := (QuotientAddGroup.mk' _).comp s
  have hker : Φ.ker = (D₁.addSubgroupOf M₁).prod (D₂.addSubgroupOf M₂) := by
    ext ⟨x, y⟩
    simp only [AddMonoidHom.mem_ker, Φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
    constructor
    · intro h
      exact hkey x x.2 y y.2 h
    · rintro ⟨hx, hy⟩
      exact D.add_mem (hD1 hx) (hD2 hy)
  have : Finite (M₃ ⧸ D.addSubgroupOf M₃) := by
    have : (D.addSubgroupOf M₃).FiniteIndex := ⟨hfin⟩
    exact AddSubgroup.finite_quotient_of_finiteIndex
  calc D₁.relIndex M₁ * D₂.relIndex M₂ = Φ.ker.index := by
        rw [hker, AddSubgroup.index_prod]; rfl
    _ = Nat.card Φ.range := AddSubgroup.index_ker Φ
    _ ≤ Nat.card (M₃ ⧸ D.addSubgroupOf M₃) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = D.relIndex M₃ := rfl

section Sub

set_option linter.unusedSectionVars false

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma map_comap_inf (W : Submodule ℝ E) (Λ : Submodule ℤ E) :
    (Λ.comap (W.subtype.restrictScalars ℤ)).toAddSubgroup.map
      (W.subtype.restrictScalars ℤ).toAddMonoidHom = (Λ ⊓ W.restrictScalars ℤ).toAddSubgroup := by
  ext x
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
    LinearMap.toAddMonoidHom_coe, LinearMap.coe_restrictScalars, Submodule.coe_subtype,
    Submodule.mem_inf, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
  · rintro ⟨hxΛ, hxW⟩; exact ⟨⟨x, hxW⟩, hxΛ, rfl⟩

/-- Index formula: for a family `u` in `W ∩ Λ` that is an `ℝ`-basis of `W`,
`(covol(Λ ∩ W) · [Λ ∩ W : span_ℤ u])² = det gram u`. -/
lemma idx_lemma (W : Submodule ℝ E) (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (hfullW : Submodule.span ℝ ((Λ.comap (W.subtype.restrictScalars ℤ) : Set W)) = ⊤)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → E) (hu : ∀ i, u i ∈ W) (huΛ : ∀ i, u i ∈ Λ)
    (hli : LinearIndependent ℝ u) (hspan : W ≤ Submodule.span ℝ (Set.range u)) :
    (ZLattice.covolume (Λ.comap (W.subtype.restrictScalars ℤ)) volume *
      ((Submodule.span ℤ (Set.range u)).toAddSubgroup.relIndex
        (Λ ⊓ W.restrictScalars ℤ).toAddSubgroup : ℝ)) ^ 2 = (Matrix.gram ℝ u).det := by
  set ΛW := Λ.comap (W.subtype.restrictScalars ℤ) with hΛW
  haveI : DiscreteTopology ΛW := ZLattice.comap_discreteTopology (K := ℝ) (L := Λ)
    (e := W.subtype) continuous_subtype_val Subtype.val_injective
  haveI : IsZLattice ℝ ΛW := ⟨hfullW⟩
  let uW : ι → W := fun i => ⟨u i, hu i⟩
  have huW : W.subtype ∘ uW = u := rfl
  have hliW : LinearIndependent ℝ uW :=
    LinearIndependent.of_comp W.subtype (by rw [huW]; exact hli)
  have hspW : ⊤ ≤ Submodule.span ℝ (Set.range uW) := by
    intro w _
    have hw : (w : E) ∈ Submodule.span ℝ (Set.range u) := hspan w.2
    rw [← huW, Set.range_comp, ← Submodule.map_span] at hw
    obtain ⟨w', hw', hww'⟩ := Submodule.mem_map.1 hw
    rw [show w = w' from Subtype.ext hww'.symm]; exact hw'
  let b₁ : Basis ι ℝ W := Basis.mk hliW hspW
  have hb₁ : ∀ i, b₁ i = uW i := fun i => Basis.mk_apply hliW hspW i
  set DW := Submodule.span ℤ (Set.range b₁) with hDW
  have hle : DW ≤ ΛW := by
    rw [hDW, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show ((b₁ i : W) : E) ∈ Λ
    rw [hb₁]; exact huΛ i
  have hidx := ZLattice.covolume_div_covolume_eq_relIndex' DW ΛW hle
  have hcov := covol_sq_eq_det_gram DW (b₁.restrictScalars ℤ)
  have hgram : Matrix.gram ℝ (fun i => ((b₁.restrictScalars ℤ i : DW) : W)) = Matrix.gram ℝ u := by
    ext i j
    simp only [Matrix.gram_apply, Basis.restrictScalars_apply, hb₁, Submodule.coe_inner, uW]
  have hmapD : DW.toAddSubgroup.map (W.subtype.restrictScalars ℤ).toAddMonoidHom =
      (Submodule.span ℤ (Set.range u)).toAddSubgroup := by
    have hm : Submodule.map (W.subtype.restrictScalars ℤ) DW = Submodule.span ℤ (Set.range u) := by
      rw [hDW, Submodule.map_span]
      congr 1
      rw [← Set.range_comp]
      congr 1
      ext i
      simp [hb₁, uW]
    ext x
    rw [Submodule.mem_toAddSubgroup, ← hm, Submodule.mem_map, AddSubgroup.mem_map]
    simp only [Submodule.mem_toAddSubgroup, LinearMap.toAddMonoidHom_coe]
  have hrel : DW.toAddSubgroup.relIndex ΛW.toAddSubgroup =
      (Submodule.span ℤ (Set.range u)).toAddSubgroup.relIndex
        (Λ ⊓ W.restrictScalars ℤ).toAddSubgroup := by
    rw [← AddSubgroup.relIndex_map_map_of_injective _ _
      (f := (W.subtype.restrictScalars ℤ).toAddMonoidHom) Subtype.val_injective, hmapD,
      map_comap_inf]
  have hpos := ZLattice.covolume_pos ΛW volume
  rw [← hrel, ← hidx, mul_div_cancel₀ _ hpos.ne', hcov, hgram]

/-- A `ℤ`-basis of the section lattice `Λ ∩ W`, as a family in `E`. -/
lemma family_of_lattice (W : Submodule ℝ E) (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (hfullW : Submodule.span ℝ ((Λ.comap (W.subtype.restrictScalars ℤ) : Set W)) = ⊤) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (b : κ → E), (∀ i, b i ∈ W) ∧
      (∀ i, b i ∈ Λ) ∧ LinearIndependent ℝ b ∧ W ≤ Submodule.span ℝ (Set.range b) ∧
      Submodule.span ℤ (Set.range b) = Λ ⊓ W.restrictScalars ℤ := by
  classical
  set ΛW := Λ.comap (W.subtype.restrictScalars ℤ) with hΛW
  haveI : DiscreteTopology ΛW := ZLattice.comap_discreteTopology (K := ℝ) (L := Λ)
    (e := W.subtype) continuous_subtype_val Subtype.val_injective
  haveI : IsZLattice ℝ ΛW := ⟨hfullW⟩
  let B := Module.Free.chooseBasis ℤ ΛW
  let bR := B.ofZLatticeBasis ℝ ΛW
  have hbR : ∀ i, bR i = (B i : W) := fun i => Basis.ofZLatticeBasis_apply ℝ ΛW B i
  have hbR' : (fun i => (B i : W)) = bR := funext fun i => (hbR i).symm
  refine ⟨_, inferInstance, inferInstance, fun i => ((B i : ΛW) : W), fun i => (B i : W).2,
    fun i => (B i).2, ?_, ?_, ?_⟩
  · have h1 : LinearIndependent ℝ (fun i => (B i : W)) := by
      rw [hbR']; exact bR.linearIndependent
    exact h1.map' W.subtype (Submodule.ker_subtype W)
  · intro x hx
    have h1 : Submodule.span ℝ (Set.range (fun i => (B i : W))) = ⊤ := by
      rw [hbR']; exact bR.span_eq
    have : Set.range (fun i => ((B i : ΛW) : W) : _ → E) =
        W.subtype '' Set.range (fun i => (B i : W)) := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, h1, Submodule.map_top, Submodule.range_subtype]
    exact hx
  · have h1 : Submodule.span ℤ (Set.range (fun i => (B i : W))) = ΛW := by
      rw [hbR']; exact Basis.ofZLatticeBasis_span ℝ ΛW B
    have : Set.range (fun i => ((B i : ΛW) : W) : _ → E) =
        (W.subtype.restrictScalars ℤ) '' Set.range (fun i => (B i : W)) := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, h1]
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.map_toAddSubgroup]
    exact map_comap_inf W Λ

lemma span_sum_elim {ι κ : Type*} (f : ι → E) (g : κ → E) :
    Submodule.span ℤ (Set.range (Sum.elim f g)) =
      Submodule.span ℤ (Set.range f) ⊔ Submodule.span ℤ (Set.range g) := by
  rw [Set.Sum.elim_range, Submodule.span_union]

lemma orth_sum_zero {VA VB VC : Submodule ℝ E} (hAB : VA ⟂ VB) (hBC : VB ⟂ VC)
    {p q r : E} (hp : p ∈ VA) (hq : q ∈ VB) (hr : r ∈ VC) (h : p + q + r = 0) : q = 0 := by
  have h1 : inner ℝ q p = 0 := by rw [real_inner_comm]; exact hAB.inner_eq hp hq
  have h2 : inner ℝ q r = 0 := hBC.inner_eq hq hr
  have h3 : inner ℝ q (p + q + r) = 0 := by rw [h, inner_zero_right]
  rw [inner_add_right, inner_add_right, h1, h2, zero_add, add_zero] at h3
  exact inner_self_eq_zero.1 h3

/-- The decomposition step of submodularity. -/
lemma key_decomp {VA VB VC : Submodule ℝ E} (hAB : VA ⟂ VB) (hAC : VA ⟂ VC) (hBC : VB ⟂ VC)
    (Λ : Submodule ℤ E) {x y : E} (hxΛ : x ∈ Λ) (hx : x ∈ VA ⊔ VB) (hyΛ : y ∈ Λ)
    (hy : y ∈ VA ⊔ VC)
    (hxy : x + y ∈ (Λ ⊓ VA.restrictScalars ℤ) ⊔
      ((Λ ⊓ VB.restrictScalars ℤ) ⊔ (Λ ⊓ VC.restrictScalars ℤ))) :
    x ∈ (Λ ⊓ VA.restrictScalars ℤ) ⊔ (Λ ⊓ VB.restrictScalars ℤ) ∧
      y ∈ (Λ ⊓ VA.restrictScalars ℤ) ⊔ (Λ ⊓ VC.restrictScalars ℤ) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y₁, hy₁, y₃, hy₃, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, ha, bc, hbc, habc⟩ := Submodule.mem_sup.1 hxy
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hbc
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem] at ha hb hc
  have hsum : (x₁ + y₁ - a) + (x₂ - b) + (y₃ - c) = 0 := by
    rw [← sub_eq_zero.2 habc.symm]; abel
  have hp : x₁ + y₁ - a ∈ VA := VA.sub_mem (VA.add_mem hx₁ hy₁) ha.2
  have hq : x₂ - b ∈ VB := VB.sub_mem hx₂ hb.2
  have hr : y₃ - c ∈ VC := VC.sub_mem hy₃ hc.2
  have hxb : x₂ = b := sub_eq_zero.1 (orth_sum_zero hAB hBC hp hq hr hsum)
  have hyc : y₃ = c := by
    have hsum' : (x₁ + y₁ - a) + (y₃ - c) + (x₂ - b) = 0 := by rw [← hsum]; abel
    exact sub_eq_zero.1 (orth_sum_zero hAC hBC.symm hp hr hq hsum')
  subst hxb hyc
  constructor
  · refine Submodule.add_mem_sup ?_ (Submodule.mem_inf.2 ⟨hb.1, hb.2⟩)
    refine Submodule.mem_inf.2 ⟨?_, hx₁⟩
    have := Λ.sub_mem hxΛ hb.1
    simpa using this
  · refine Submodule.add_mem_sup ?_ (Submodule.mem_inf.2 ⟨hc.1, hc.2⟩)
    refine Submodule.mem_inf.2 ⟨?_, hy₁⟩
    have := Λ.sub_mem hyΛ hc.1
    simpa using this

end Sub

end SecSubmodAux
end SpherePack
