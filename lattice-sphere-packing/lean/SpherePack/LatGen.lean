import Mathlib

/-!
# General facts on lattices used by `Lat.lean`

Block determinants, Gram determinants and volumes of fundamental domains, transport of
covolumes along linear equivalences, lattices sandwiched between multiples of a lattice,
the identity `covol (X ⊓ Y) covol (X ⊔ Y) = covol X covol Y`, the CRT gluing of lattices at
distinct primes, and covolumes of block-product lattices.
-/

open Module MeasureTheory Submodule ZSpan Matrix

noncomputable section
namespace SpherePack
namespace LatGen

/-! ### Block diagonal determinants -/

theorem det_blockdiag {ι α R : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [CommRing R] (M : Matrix ι ι R) (β : ι → α) (h : ∀ i j, β i ≠ β j → M i j = 0) :
    M.det = ∏ a, (M.toSquareBlock β a).det := by
  classical
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have hM : M.BlockTriangular β := fun i j hij => h i j (ne_of_gt hij)
  rw [hM.det]
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro a _ ha
  have : IsEmpty {i // β i = a} :=
    ⟨fun ⟨i, hi⟩ => ha (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)⟩
  exact Matrix.det_isEmpty

/-! ### Gram determinants -/

theorem det_gram_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) : 0 ≤ (Matrix.gram ℝ v).det :=
  (Matrix.posSemidef_gram ℝ v).det_nonneg

theorem volume_real_fd_eq_sqrt_det_gram {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ F) :
    volume.real (fundamentalDomain b) = √(Matrix.gram ℝ b).det := by
  have hcard : Fintype.card (Fin (finrank ℝ F)) = Fintype.card ι := by
    simp [finrank_eq_card_basis b]
  let o : OrthonormalBasis ι ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (Fintype.equivOfCardEq hcard)
  rw [measureReal_fundamentalDomain b volume o.toBasis]
  have h1 : volume.real (fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, measureReal_def, o.volume_parallelepiped]
    simp
  rw [h1, mul_one]
  have hg : Matrix.gram ℝ b = (o.toBasis.toMatrix b)ᵀ * o.toBasis.toMatrix b := by
    ext j k
    simp only [Matrix.gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [← o.sum_inner_mul_inner (b j) (b k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (b j) (o i)]
  rw [hg, Matrix.det_mul, Matrix.det_transpose, ← Basis.det_apply, ← sq, Real.sqrt_sq_eq_abs]

/-- If the family splits into mutually orthogonal blocks, its Gram determinant is the product of
the Gram determinants of the blocks. -/
theorem det_gram_blocks {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (v : ι → F)
    (β : ι → α) (h : ∀ i j, β i ≠ β j → inner ℝ (v i) (v j) = 0) :
    (Matrix.gram ℝ v).det = ∏ a, (Matrix.gram ℝ (fun i : {i // β i = a} => v i)).det := by
  rw [det_blockdiag _ β (fun i j hij => by simp [Matrix.gram, h i j hij])]
  rfl

/-! ### Transport of covolumes -/

theorem covol_eq_covol_comap_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : (ι → ℝ) ≃L[ℝ] F)
    (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume L μ = ZLattice.covolume (ZLattice.comap ℝ L φ.toLinearMap) *
      μ.real (fundamentalDomain ((Pi.basisFun ℝ ι).map φ.toLinearEquiv)) := by
  set M := ZLattice.comap ℝ L φ.toLinearMap
  let bM : Basis ι ℤ M := IsZLattice.basis M
  let e : M ≃ₗ[ℤ] L := (ZLattice.comap_equiv ℝ L φ.toLinearEquiv).symm
  let bL : Basis ι ℤ L := bM.map e
  rw [ZLattice.covolume_eq_det_mul_measureReal L μ bL ((Pi.basisFun ℝ ι).map φ.toLinearEquiv),
    ZLattice.covolume_eq_det M bM]
  congr 2
  rw [Basis.det_map, Pi.basisFun_det_apply]
  congr 1
  ext k i
  have h := (ZLattice.comap_equiv ℝ L φ.toLinearEquiv).apply_symm_apply (bM k)
  have h' := congrArg (fun z : M => (z : ι → ℝ) i) h
  simp only [ZLattice.comap_equiv_apply] at h'
  simpa [bL, e] using h'

theorem volume_real_fd_pi_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    volume.real (fundamentalDomain ((Pi.basisFun ℝ ι).map A)) =
      |LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
  rw [volume_real_fundamentalDomain, ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [LinearMap.toMatrix'_apply]

theorem covol_span_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] (b : Basis ι ℝ F) :
    ZLattice.covolume (span ℤ (Set.range b)) μ = μ.real (fundamentalDomain b) :=
  ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ)

/-! ### The standard lattice -/

abbrev Zpi (ι : Type*) [Fintype ι] : Submodule ℤ (ι → ℝ) :=
  span ℤ (Set.range (Pi.basisFun ℝ ι))

theorem mem_Zpi {ι : Type*} [Fintype ι] (x : ι → ℝ) : x ∈ Zpi ι ↔ ∀ i, ∃ m : ℤ, x i = m := by
  rw [Basis.mem_span_iff_repr_mem]
  simp [Pi.basisFun_repr, eq_comm]

theorem of_basisFun (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.of ⇑(Pi.basisFun ℝ ι) = 1 := by
  ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem covol_Zpi (ι : Type*) [Fintype ι] [DecidableEq ι] : ZLattice.covolume (Zpi ι) = 1 := by
  rw [covol_span_basis, volume_real_fundamentalDomain, of_basisFun]
  simp

theorem natsmul_mem {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) {x : E}
    (hx : x ∈ L) (n : ℕ) : (n : ℝ) • x ∈ L := by
  rw [Nat.cast_smul_eq_nsmul]; exact L.toAddSubmonoid.nsmul_mem hx n

theorem intsmul_mem {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) {x : E}
    (hx : x ∈ L) (n : ℤ) : (n : ℝ) • x ∈ L := by
  rw [Int.cast_smul_eq_zsmul]; exact L.smul_mem n hx

/-! ### Sandwiched lattices -/

theorem sandwich {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R L : Submodule ℤ E)
    [DiscreteTopology R] [IsZLattice ℝ R] (N : ℕ) (hN : 0 < N)
    (h1 : ∀ x ∈ R, (N : ℝ) • x ∈ L) (h2 : ∀ x ∈ L, (N : ℝ) • x ∈ R) :
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : DiscreteTopology L := by
    let f : L → R := fun x => ⟨(N : ℝ) • (x : E), h2 x x.2⟩
    refine DiscreteTopology.of_continuous_injective (f := f) ?_ ?_
    · exact Continuous.subtype_mk ((continuous_const_smul _).comp continuous_subtype_val) _
    · intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (smul_right_injective E hN' this)
  refine ⟨hd, ⟨?_⟩⟩
  rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := R), Submodule.span_le]
  intro x hx
  have : x = (N : ℝ)⁻¹ • ((N : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ hN', one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 x hx))

theorem zlat_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L L' : Submodule ℤ E}
    (h : L = L') [DiscreteTopology L'] [IsZLattice ℝ L'] :
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L := by
  subst h; exact ⟨inferInstance, inferInstance⟩

/-! ### Covolumes in `ι → ℝ` -/

section Pi
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem covol_comap_equiv (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (L : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L] (L' : Submodule ℤ (ι → ℝ))
    (hL' : ∀ x, x ∈ L' ↔ A x ∈ L) :
    ZLattice.covolume L' = ZLattice.covolume L / |LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
  have hA : LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) ≠ 0 := (LinearEquiv.isUnit_det' A).ne_zero
  have h := covol_eq_covol_comap_mul volume A.toContinuousLinearEquiv L
  rw [volume_real_fd_pi_map] at h
  have hL'eq : L' = ZLattice.comap ℝ L A.toContinuousLinearEquiv.toLinearMap := by
    ext x; rw [hL']; rfl
  rw [hL'eq, h]
  field_simp
  rfl

theorem covol_smul_comap (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (c : ℝ) (hc : c ≠ 0) (L' : Submodule ℤ (ι → ℝ)) (hL' : ∀ x, x ∈ L' ↔ c • x ∈ L) :
    ZLattice.covolume L' = ZLattice.covolume L / |c| ^ Fintype.card ι := by
  rw [covol_comap_equiv (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) c hc) L L' hL']
  congr 1
  have : ((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) c hc : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
      (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = c • LinearMap.id := by ext; simp
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Module.finrank_fintype_fun_eq_card]

/-- diagonal scaling -/
def diagEquiv (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (d i) (hd i))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem diagEquiv_apply (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) (x : ι → ℝ) (i : ι) :
    diagEquiv d hd x i = d i * x i := rfl

theorem det_diagEquiv (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    LinearMap.det (diagEquiv d hd : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = ∏ i, d i := by
  rw [← LinearMap.det_toMatrix']
  have : LinearMap.toMatrix' (diagEquiv d hd : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = Matrix.diagonal d := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]
  rw [this, Matrix.det_diagonal]

omit [DecidableEq ι] in
theorem covol_inf_mul_sup (X Y : Submodule ℤ (ι → ℝ)) [DiscreteTopology X] [IsZLattice ℝ X]
    [DiscreteTopology Y] [IsZLattice ℝ Y] [DiscreteTopology ↥(X ⊓ Y)] [IsZLattice ℝ (X ⊓ Y)]
    [DiscreteTopology ↥(X ⊔ Y)] [IsZLattice ℝ (X ⊔ Y)] :
    ZLattice.covolume (X ⊓ Y) * ZLattice.covolume (X ⊔ Y) =
      ZLattice.covolume X * ZLattice.covolume Y := by
  have h1 := ZLattice.covolume_div_covolume_eq_relIndex (X ⊓ Y) X inf_le_left
  have h2 := ZLattice.covolume_div_covolume_eq_relIndex Y (X ⊔ Y) le_sup_right
  have e1 : (X ⊓ Y).toAddSubgroup.relIndex X.toAddSubgroup =
      Y.toAddSubgroup.relIndex X.toAddSubgroup :=
    AddSubgroup.inf_relIndex_left X.toAddSubgroup Y.toAddSubgroup
  have e2 : Y.toAddSubgroup.relIndex (X ⊔ Y).toAddSubgroup =
      Y.toAddSubgroup.relIndex X.toAddSubgroup := by
    rw [Submodule.sup_toAddSubgroup]
    exact AddSubgroup.relIndex_sup_right X.toAddSubgroup Y.toAddSubgroup
  rw [e1] at h1
  rw [e2, ← h1] at h2
  have hX := ZLattice.covolume_pos X
  have hS := ZLattice.covolume_pos (X ⊔ Y)
  field_simp at h2
  linarith [h2]

theorem covol_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (L' : Submodule ℤ (ι → ℝ)) (hL' : ∀ x, x ∈ L' ↔ (fun k => x (e.symm k)) ∈ L) :
    ZLattice.covolume L' = ZLattice.covolume L := by
  let φ : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have h := covol_eq_covol_comap_mul volume φ.toContinuousLinearEquiv L
  have hb : (Pi.basisFun ℝ ι).map φ.toContinuousLinearEquiv.toLinearEquiv =
      (Pi.basisFun ℝ κ).reindex e.symm := by
    ext i k
    simp [φ, Pi.single_apply, Equiv.symm_apply_eq]
  rw [hb, fundamentalDomain_reindex, volume_real_fundamentalDomain, of_basisFun, det_one,
    abs_one, mul_one] at h
  have hL'eq : L' = ZLattice.comap ℝ L φ.toContinuousLinearEquiv.toLinearMap := by
    ext x; rw [hL']; rfl
  rw [hL'eq, h]

end Pi


/-! ### CRT gluing at distinct primes -/

section CRT
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `{x | c • x ∈ L}` -/
def smulPre (c : ℝ) (L : Submodule ℤ (ι → ℝ)) : Submodule ℤ (ι → ℝ) where
  carrier := {x | c • x ∈ L}
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_ofPred_eq, smul_add] at *; exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro n x hx; simp only [Set.mem_ofPred_eq] at *; rw [smul_comm]; exact L.smul_mem n hx

omit [Fintype ι] [DecidableEq ι] in
theorem mem_smulPre (c : ℝ) (L : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) :
    x ∈ smulPre c L ↔ c • x ∈ L := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem smul_nat_nat (a b : ℕ) (x : ι → ℝ) : (a : ℝ) • (b : ℝ) • x = ((a * b : ℕ) : ℝ) • x := by
  rw [smul_smul, Nat.cast_mul]

variable {J : Type*} [DecidableEq J] (p : J → ℕ) (M : J → Submodule ℤ (ι → ℝ))

/-- CRT gluing: `{x | Q x ∈ ℤ^ι, (Q / p_j) x ∈ M_j}` with `Q = ∏_{j ∈ s} p_j`. -/
def crtLat (s : Finset J) : Submodule ℤ (ι → ℝ) where
  carrier := {x | ((∏ j ∈ s, p j : ℕ) : ℝ) • x ∈ Zpi ι ∧
    ∀ j ∈ s, ((∏ k ∈ s.erase j, p k : ℕ) : ℝ) • x ∈ M j}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [smul_add]; exact add_mem hx1 hy1,
      fun j hj => by rw [smul_add]; exact add_mem (hx2 j hj) (hy2 j hj)⟩
  zero_mem' := ⟨by simp, fun j _ => by simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [smul_comm]; exact Submodule.smul_mem _ c hx1
    · rw [smul_comm]; exact Submodule.smul_mem _ c (hx2 j hj)

omit [DecidableEq ι] in
theorem mem_crtLat (s : Finset J) (x : ι → ℝ) : x ∈ crtLat p M s ↔
    ((∏ j ∈ s, p j : ℕ) : ℝ) • x ∈ Zpi ι ∧
      ∀ j ∈ s, ((∏ k ∈ s.erase j, p k : ℕ) : ℝ) • x ∈ M j := Iff.rfl

variable {p M}
variable (hp : ∀ j, 0 < p j) (hinj : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
  (h1 : ∀ j, ∀ x ∈ Zpi ι, (p j : ℝ) • x ∈ M j) (h2 : ∀ j, ∀ x ∈ M j, (p j : ℝ) • x ∈ Zpi ι)
include h1 h2

omit [DecidableEq ι] in
theorem crtLat_sandwich (s : Finset J) :
    (∀ x ∈ Zpi ι, ((∏ j ∈ s, p j : ℕ) : ℝ) • x ∈ crtLat p M s) ∧
      (∀ x ∈ crtLat p M s, ((∏ j ∈ s, p j : ℕ) : ℝ) • x ∈ Zpi ι) := by
  refine ⟨fun x hx => ⟨?_, fun j hj => ?_⟩, fun x hx => hx.1⟩
  · rw [smul_nat_nat]; exact natsmul_mem _ hx _
  · have hQ : (∏ k ∈ s, p k) = p j * ∏ k ∈ s.erase j, p k := (Finset.mul_prod_erase s p hj).symm
    have : ((∏ k ∈ s.erase j, p k : ℕ) : ℝ) • ((∏ j ∈ s, p j : ℕ) : ℝ) • x =
        (((∏ k ∈ s.erase j, p k) * (∏ k ∈ s.erase j, p k) : ℕ) : ℝ) • ((p j : ℝ) • x) := by
      rw [hQ, smul_smul, smul_smul]; congr 1; push_cast; ring
    rw [this]; exact natsmul_mem _ (h1 j x hx) _

include hp in
omit [DecidableEq ι] in
theorem M_lat (j : J) : ∃ _ : DiscreteTopology (M j), IsZLattice ℝ (M j) :=
  sandwich (Zpi ι) (M j) (p j) (hp j) (h1 j) (h2 j)

include hp hinj in
theorem crt (s : Finset J) :
    ∃ (_ : DiscreteTopology (crtLat p M s)) (_ : IsZLattice ℝ (crtLat p M s)),
      ZLattice.covolume (crtLat p M s) = ∏ j ∈ s, ZLattice.covolume (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : crtLat p M ∅ = Zpi ι := by ext x; simp [mem_crtLat]
    rw [this]; exact ⟨inferInstance, inferInstance, by simp [covol_Zpi]⟩
  | insert a s ha ih =>
    obtain ⟨_, _, hcov⟩ := ih
    obtain ⟨_, _⟩ := M_lat hp h1 h2 a
    set q := p a with hq
    set Q := ∏ j ∈ s, p j with hQ
    have hqpos : 0 < q := hp a
    have hQpos : 0 < Q := Finset.prod_pos fun j _ => hp j
    have hsw := crtLat_sandwich h1 h2 s
    let X := smulPre (Q : ℝ) (M a)
    let Y := smulPre (q : ℝ) (crtLat p M s)
    let Z := smulPre ((q * Q : ℕ) : ℝ) (Zpi ι)
    -- lattices
    obtain ⟨_, _⟩ : ∃ _ : DiscreteTopology X, IsZLattice ℝ X := by
      refine sandwich (Zpi ι) X (q * Q) (Nat.mul_pos hqpos hQpos) (fun x hx => ?_) (fun x hx => ?_)
      · show (Q : ℝ) • ((q * Q : ℕ) : ℝ) • x ∈ M a
        have : (Q : ℝ) • ((q * Q : ℕ) : ℝ) • x = ((Q * Q : ℕ) : ℝ) • ((q : ℝ) • x) := by
          rw [smul_smul, smul_smul]; congr 1; push_cast; ring
        rw [this]; exact natsmul_mem _ (h1 a x hx) _
      · have hx' : (Q : ℝ) • x ∈ M a := hx
        have : ((q * Q : ℕ) : ℝ) • x = (q : ℝ) • (Q : ℝ) • x := by
          rw [smul_smul]; congr 1; push_cast; ring
        rw [this]; exact h2 a _ hx'
    obtain ⟨_, _⟩ : ∃ _ : DiscreteTopology Y, IsZLattice ℝ Y := by
      refine sandwich (Zpi ι) Y (q * Q) (Nat.mul_pos hqpos hQpos) (fun x hx => ?_) (fun x hx => ?_)
      · show (q : ℝ) • ((q * Q : ℕ) : ℝ) • x ∈ crtLat p M s
        have : (q : ℝ) • ((q * Q : ℕ) : ℝ) • x = (Q : ℝ) • ((q * q : ℕ) : ℝ) • x := by
          rw [smul_smul, smul_smul]; congr 1; push_cast; ring
        rw [this]; exact hsw.1 _ (natsmul_mem _ hx _)
      · have hx' : (q : ℝ) • x ∈ crtLat p M s := hx
        have : ((q * Q : ℕ) : ℝ) • x = (Q : ℝ) • (q : ℝ) • x := by
          rw [smul_smul]; congr 1; push_cast; ring
        rw [this]; exact hsw.2 _ hx'
    obtain ⟨_, _⟩ : ∃ _ : DiscreteTopology Z, IsZLattice ℝ Z := by
      refine sandwich (Zpi ι) Z (q * Q) (Nat.mul_pos hqpos hQpos) (fun x hx => ?_) (fun x hx => hx)
      show ((q * Q : ℕ) : ℝ) • ((q * Q : ℕ) : ℝ) • x ∈ Zpi ι
      rw [smul_nat_nat]; exact natsmul_mem _ hx _
    -- X ⊓ Y is the new lattice
    have hinf : crtLat p M (insert a s) = X ⊓ Y := by
      ext x
      rw [Submodule.mem_inf]
      show x ∈ crtLat p M (insert a s) ↔ (Q : ℝ) • x ∈ M a ∧ (q : ℝ) • x ∈ crtLat p M s
      rw [mem_crtLat, mem_crtLat]
      have hprod : ((∏ j ∈ insert a s, p j : ℕ) : ℝ) • x = (Q : ℝ) • (q : ℝ) • x := by
        rw [Finset.prod_insert ha, ← hQ, ← hq, smul_smul]; congr 1; push_cast; ring
      rw [hprod]
      have herase : ∀ j ∈ s, ((∏ k ∈ (insert a s).erase j, p k : ℕ) : ℝ) • x =
          ((∏ k ∈ s.erase j, p k : ℕ) : ℝ) • (q : ℝ) • x := by
        intro j hj
        have hja : a ≠ j := fun h => ha (h ▸ hj)
        rw [Finset.erase_insert_of_ne hja, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),
          ← hq, smul_smul]
        congr 1; push_cast; ring
      have hea : ((∏ k ∈ (insert a s).erase a, p k : ℕ) : ℝ) = Q := by
        rw [Finset.erase_insert ha, ← hQ]
      constructor
      · rintro ⟨hz, hm⟩
        refine ⟨by rw [← hea]; exact hm a (Finset.mem_insert_self a s), hz, fun j hj => ?_⟩
        rw [← herase j hj]; exact hm j (Finset.mem_insert_of_mem hj)
      · rintro ⟨hXa, hz, hm⟩
        refine ⟨hz, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [hea]; exact hXa
        · rw [herase j hj]; exact hm j hj
    -- X ⊔ Y = Z
    have hsup : X ⊔ Y = Z := by
      apply le_antisymm
      · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
        · have hx' : (Q : ℝ) • x ∈ M a := hx
          show ((q * Q : ℕ) : ℝ) • x ∈ Zpi ι
          have : ((q * Q : ℕ) : ℝ) • x = (q : ℝ) • (Q : ℝ) • x := by
            rw [smul_smul]; congr 1; push_cast; ring
          rw [this]; exact h2 a _ hx'
        · have hx' : (q : ℝ) • x ∈ crtLat p M s := hx
          show ((q * Q : ℕ) : ℝ) • x ∈ Zpi ι
          have : ((q * Q : ℕ) : ℝ) • x = (Q : ℝ) • (q : ℝ) • x := by
            rw [smul_smul]; congr 1; push_cast; ring
          rw [this]; exact hx'.1
      · intro x hx
        have hx' : ((q * Q : ℕ) : ℝ) • x ∈ Zpi ι := hx
        have hcop : Nat.Coprime (Q ^ 2) (q ^ 2) := by
          refine Nat.Coprime.pow 2 2 (Nat.Coprime.prod_left fun j hj => ?_)
          exact hinj j a (fun h => ha (h ▸ hj))
        obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
        have hx_eq : x = (((v * (q : ℤ) ^ 2 : ℤ)) : ℝ) • x + (((u * (Q : ℤ) ^ 2 : ℤ)) : ℝ) • x := by
          rw [← add_smul]
          have : ((v * (q : ℤ) ^ 2 : ℤ) : ℝ) + ((u * (Q : ℤ) ^ 2 : ℤ) : ℝ) = 1 := by
            have := congrArg (fun z : ℤ => (z : ℝ)) huv
            push_cast at this ⊢; linarith
          rw [this, one_smul]
        rw [hx_eq]
        refine Submodule.add_mem_sup ?_ ?_
        · -- in X
          show (Q : ℝ) • (((v * (q : ℤ) ^ 2 : ℤ)) : ℝ) • x ∈ M a
          have : (Q : ℝ) • (((v * (q : ℤ) ^ 2 : ℤ)) : ℝ) • x =
              ((v : ℤ) : ℝ) • ((q : ℝ) • ((q * Q : ℕ) : ℝ) • x) := by
            rw [smul_smul, smul_smul, smul_smul]; congr 1; push_cast; ring
          rw [this]; exact intsmul_mem _ (h1 a _ hx') _
        · -- in Y
          show (q : ℝ) • (((u * (Q : ℤ) ^ 2 : ℤ)) : ℝ) • x ∈ crtLat p M s
          refine ⟨?_, fun j hj => ?_⟩
          · have : ((∏ j ∈ s, p j : ℕ) : ℝ) • (q : ℝ) • (((u * (Q : ℤ) ^ 2 : ℤ)) : ℝ) • x =
                ((u * (Q : ℤ) ^ 2 : ℤ) : ℝ) • ((q * Q : ℕ) : ℝ) • x := by
              rw [← hQ, smul_smul, smul_smul, smul_smul]; congr 1; push_cast; ring
            rw [this]; exact intsmul_mem _ hx' _
          · have hQj : (Q : ℝ) = (p j : ℝ) * ∏ k ∈ s.erase j, (p k : ℝ) := by
              rw [hQ, ← Finset.mul_prod_erase s p hj]; push_cast; ring
            have : ((∏ k ∈ s.erase j, p k : ℕ) : ℝ) • (q : ℝ) • (((u * (Q : ℤ) ^ 2 : ℤ)) : ℝ) • x =
                ((u * ((∏ k ∈ s.erase j, p k : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) •
                  ((p j : ℝ) • ((q * Q : ℕ) : ℝ) • x) := by
              rw [smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; push_cast
              rw [hQj]; ring
            rw [this]; exact intsmul_mem _ (h1 j _ hx') _
    have hsw' := crtLat_sandwich h1 h2 (insert a s)
    obtain ⟨_, _⟩ := sandwich (Zpi ι) (crtLat p M (insert a s)) _
      (Finset.prod_pos fun j _ => hp j) hsw'.1 hsw'.2
    obtain ⟨_, _⟩ := zlat_of_eq hinf.symm
    obtain ⟨_, _⟩ := zlat_of_eq hsup
    refine ⟨inferInstance, inferInstance, ?_⟩
    have key := covol_inf_mul_sup X Y
    rw [← hinf, hsup] at key
    have cX : ZLattice.covolume X = ZLattice.covolume (M a) / |(Q : ℝ)| ^ Fintype.card ι :=
      covol_smul_comap (M a) _ (by exact_mod_cast hQpos.ne') X (fun x => Iff.rfl)
    have cY : ZLattice.covolume Y =
        ZLattice.covolume (crtLat p M s) / |(q : ℝ)| ^ Fintype.card ι :=
      covol_smul_comap (crtLat p M s) _ (by exact_mod_cast hqpos.ne') Y (fun x => Iff.rfl)
    have cZ : ZLattice.covolume Z = ZLattice.covolume (Zpi ι) / |((q * Q : ℕ) : ℝ)| ^ Fintype.card ι :=
      covol_smul_comap (Zpi ι) _ (by exact_mod_cast (Nat.mul_pos hqpos hQpos).ne') Z (fun x => Iff.rfl)
    rw [cX, cY, cZ, covol_Zpi, hcov] at key
    rw [Finset.prod_insert ha]
    have hq0 : (0 : ℝ) < |(q : ℝ)| ^ Fintype.card ι := by positivity
    have hQ0 : (0 : ℝ) < |(Q : ℝ)| ^ Fintype.card ι := by positivity
    have hqQ : |((q * Q : ℕ) : ℝ)| ^ Fintype.card ι = |(q : ℝ)| ^ Fintype.card ι * |(Q : ℝ)| ^ Fintype.card ι := by
      push_cast; rw [abs_mul, mul_pow]
    rw [hqQ] at key
    field_simp at key
    linarith [key]

end CRT

/-! ### Block products -/

theorem covol_sigma {α : Type*} [Fintype α] [DecidableEq α] {κ : α → Type*}
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (M : ∀ a, Submodule ℤ (κ a → ℝ)) [∀ a, DiscreteTopology (M a)] [∀ a, IsZLattice ℝ (M a)]
    (L : Submodule ℤ ((Σ a, κ a) → ℝ)) (hL : ∀ x, x ∈ L ↔ ∀ a, (fun k => x ⟨a, k⟩) ∈ M a)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume L = ∏ a, ZLattice.covolume (M a) := by
  classical
  let e : L ≃ₗ[ℤ] (∀ a, M a) :=
    { toFun := fun x a => ⟨fun k => (x : (Σ a, κ a) → ℝ) ⟨a, k⟩, (hL x).1 x.2 a⟩
      invFun := fun m => ⟨fun i => (m i.1 : κ i.1 → ℝ) i.2, (hL _).2 fun a => (m a).2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by intro x; rfl
      right_inv := by intro m; rfl }
  let b : ∀ a, Basis (κ a) ℤ (M a) := fun a => IsZLattice.basis (M a)
  let bL : Basis (Σ a, κ a) ℤ L := (Pi.basis b).map e.symm
  have hent : ∀ (i j : Σ a, κ a), Matrix.of (Subtype.val ∘ bL) i j =
      ((Pi.single i.1 (b i.1 i.2) : ∀ a, M a) j.1 : κ j.1 → ℝ) j.2 := by
    intro i j
    simp [bL, e, Pi.basis_apply]
  rw [ZLattice.covolume_eq_det L bL, det_blockdiag _ Sigma.fst (fun i j hij => by
    rw [hent, Pi.single_eq_of_ne (Ne.symm hij)]; rfl), Finset.abs_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [ZLattice.covolume_eq_det (M a) (b a)]
  let g : κ a → {x : Σ a, κ a // x.1 = a} := fun k => ⟨⟨a, k⟩, rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun k k' h => ?_, fun x => ?_⟩
    · have := congrArg Subtype.val h
      exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
    · obtain ⟨⟨a', k'⟩, h⟩ := x
      simp only at h; subst h
      exact ⟨k', rfl⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective g hg)]
  congr 2
  ext k k'
  show Matrix.of (Subtype.val ∘ bL) ⟨a, k⟩ ⟨a, k'⟩ = Matrix.of (Subtype.val ∘ b a) k k'
  rw [hent]
  simp


theorem sum_fiberwise_const {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (β : ι → α)
    (G : ι → ℝ) (c : α → ℝ) (h : ∀ i, G i = c (β i)) :
    ∑ i, G i = ∑ a, (Fintype.card {i // β i = a} : ℝ) * c a := by
  rw [← Fintype.sum_fiberwise β G]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun (i : {i // β i = a}) _ => (h i.1).trans (by rw [i.2])]
  simp


theorem covol_blocks {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (β : ι → α) (M : ∀ a, Submodule ℤ ({i // β i = a} → ℝ)) [∀ a, DiscreteTopology (M a)]
    [∀ a, IsZLattice ℝ (M a)] (L : Submodule ℤ (ι → ℝ))
    (hL : ∀ x, x ∈ L ↔ ∀ a, (fun i : {i // β i = a} => x i) ∈ M a)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume L = ∏ a, ZLattice.covolume (M a) := by
  classical
  let e : ι ≃ Σ a, {i // β i = a} := (Equiv.sigmaFiberEquiv β).symm
  let φ : ((Σ a, {i // β i = a}) → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  let L' : Submodule ℤ ((Σ a, {i // β i = a}) → ℝ) :=
    ZLattice.comap ℝ L φ.toContinuousLinearEquiv.toLinearMap
  have h1 := instIsZLatticeComap ℝ L φ.toContinuousLinearEquiv
  have hL' : ∀ x, x ∈ L' ↔ ∀ a, (fun k => x ⟨a, k⟩) ∈ M a := by
    intro x
    show φ x ∈ L ↔ _
    rw [hL]
    refine forall_congr' fun a => ?_
    have : (fun i : {i // β i = a} => φ x i) = (fun k => x ⟨a, k⟩) := by
      funext ⟨i, h⟩
      subst h
      rfl
    rw [this]
  rw [← covol_sigma M L' hL']
  exact covol_reindex e L' L (fun x => by
    show x ∈ L ↔ φ (fun k => x (e.symm k)) ∈ L
    have : φ (fun k => x (e.symm k)) = x := by
      funext i; simp [φ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]
    rw [this])


/-- covolume transport in an inner product space, all structure taken from the inner product -/
theorem covol_ips {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : (ι → ℝ) ≃ₗ[ℝ] F)
    (L : Submodule ℤ F) (M : Submodule ℤ (ι → ℝ)) [DiscreteTopology M] [IsZLattice ℝ M]
    (hM : ∀ f, f ∈ M ↔ φ f ∈ L) :
    haveI : FiniteDimensional ℝ F := LinearEquiv.finiteDimensional φ
    ZLattice.covolume L MeasureTheory.volume =
      ZLattice.covolume M * √(Matrix.gram ℝ (fun i => φ (Pi.single i 1))).det := by
  haveI : FiniteDimensional ℝ F := LinearEquiv.finiteDimensional φ
  let Φ := φ.toContinuousLinearEquiv
  have hL : L = ZLattice.comap ℝ M Φ.symm.toLinearMap := by
    ext x
    show x ∈ L ↔ φ.symm x ∈ M
    rw [hM, LinearEquiv.apply_symm_apply]
  have := instIsZLatticeComap ℝ M Φ.symm
  obtain ⟨_, _⟩ := zlat_of_eq hL
  have hcov := covol_eq_covol_comap_mul MeasureTheory.volume Φ L
  have hcomap : ZLattice.comap ℝ L Φ.toLinearMap = M := by
    ext f; exact (hM f).symm
  rw [hcomap, volume_real_fd_eq_sqrt_det_gram] at hcov
  rw [hcov]
  congr 3
  ext i j
  simp [Matrix.gram, Φ]

end LatGen
end SpherePack
