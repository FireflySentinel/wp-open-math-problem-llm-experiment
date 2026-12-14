import SpherePack.SPAux4

/-!
# Covolume as a Gram determinant
-/

open Module MeasureTheory Submodule
noncomputable section
namespace SpherePack
namespace SPAux

section Gram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gram matrix -/
def gram {ι : Type*} (w : ι → E) : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (w i) (w j)

theorem covol_span_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    ZLattice.covolume (span ℤ (Set.range b)) ^ 2 = (gram b).det := by
  have hcard : Fintype.card ι = finrank ℝ E := (finrank_eq_card_basis b).symm
  let o : OrthonormalBasis ι ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume)]
  rw [ZSpan.measureReal_fundamentalDomain b volume o.toBasis]
  have h1 : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, o.volume_parallelepiped]
    simp
  rw [h1, mul_one, sq_abs, Basis.det_apply]
  have hG : gram b = (o.toBasis.toMatrix b).transpose * o.toBasis.toMatrix b := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
    rw [← o.sum_inner_mul_inner (b i) (b j)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [o.repr_apply_apply, o.repr_apply_apply, real_inner_comm (o k) (b i)]
  rw [hG, Matrix.det_mul, Matrix.det_transpose, sq]

theorem covol_sq_of_basis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    ZLattice.covolume L ^ 2 = (gram (fun i => (b i : E))).det := by
  have := covol_span_sq (b.ofZLatticeBasis ℝ L)
  rw [b.ofZLatticeBasis_span ℝ L] at this
  rw [this]
  congr 1
  ext i j
  simp [gram]

end Gram


/-- matrix determinant lemma in the form used for the metric change -/
lemma det_scaled_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (hG : IsUnit G.det)
    (a γ : ι → ℝ) (hγ : Matrix.mulVec G γ = a) (ha : a ⬝ᵥ γ = 1) (α β : ℝ) (hβ : β ≠ 0) :
    (β • G + (α - β) • Matrix.vecMulVec a a).det = α * β ^ (Fintype.card ι - 1) * G.det := by
  have hβG : IsUnit (β • G).det := by
    rw [Matrix.det_smul]; exact IsUnit.mul ((Ne.isUnit hβ).pow _) hG
  have hvv : (α - β) • Matrix.vecMulVec a a =
      Matrix.replicateCol Unit ((α - β) • a) * Matrix.replicateRow Unit a := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.replicateCol, Matrix.replicateRow, mul_assoc,
      Matrix.mul_apply]
  have hinv : Matrix.mulVec (β • G)⁻¹ a = β⁻¹ • γ := by
    have h1 : Matrix.mulVec (β • G) (β⁻¹ • γ) = a := by
      rw [← hγ]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hβG, Matrix.one_mulVec]
  have hn : 1 ≤ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · exfalso; simp [dotProduct] at ha
    · exact Fintype.card_pos
  rw [hvv, Matrix.det_add_replicateCol_mul_replicateRow hβG,
    Matrix.det_unique (1 + Matrix.replicateRow Unit a * (β • G)⁻¹ * Matrix.replicateCol Unit ((α - β) • a)),
    Matrix.det_smul]
  have hentry : (1 + Matrix.replicateRow Unit a * (β • G)⁻¹ * Matrix.replicateCol Unit ((α - β) • a) :
      Matrix Unit Unit ℝ) default default = 1 + (α - β) * β⁻¹ := by
    have : (Matrix.replicateRow Unit a * (β • G)⁻¹ * Matrix.replicateCol Unit ((α - β) • a) :
        Matrix Unit Unit ℝ) default default = a ⬝ᵥ (Matrix.mulVec (β • G)⁻¹ ((α - β) • a)) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm,
        mul_left_comm, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [Matrix.add_apply, this, Matrix.mulVec_smul, hinv, smul_smul, dotProduct_smul, ha]
    simp
  rw [hentry]
  have : β ^ Fintype.card ι = β * β ^ (Fintype.card ι - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  field_simp
  ring


/-- matrix determinant lemma, general normalisation -/
lemma det_scaled_gram' {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (hG : IsUnit G.det)
    (a γ : ι → ℝ) (hγ : Matrix.mulVec G γ = a) (κ : ℝ) (ha : a ⬝ᵥ γ = κ) (c β : ℝ) (hβ : β ≠ 0)
    (hn : 1 ≤ Fintype.card ι) :
    (β • G + c • Matrix.vecMulVec a a).det = β ^ (Fintype.card ι - 1) * (β + c * κ) * G.det := by
  have hβG : IsUnit (β • G).det := by
    rw [Matrix.det_smul]; exact IsUnit.mul ((Ne.isUnit hβ).pow _) hG
  have hvv : c • Matrix.vecMulVec a a =
      Matrix.replicateCol Unit (c • a) * Matrix.replicateRow Unit a := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.replicateCol, Matrix.replicateRow, mul_assoc,
      Matrix.mul_apply]
  have hinv : Matrix.mulVec (β • G)⁻¹ a = β⁻¹ • γ := by
    have h1 : Matrix.mulVec (β • G) (β⁻¹ • γ) = a := by
      rw [← hγ]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hβG, Matrix.one_mulVec]
  rw [hvv, Matrix.det_add_replicateCol_mul_replicateRow hβG,
    Matrix.det_unique (1 + Matrix.replicateRow Unit a * (β • G)⁻¹ * Matrix.replicateCol Unit (c • a)),
    Matrix.det_smul]
  have hentry : (1 + Matrix.replicateRow Unit a * (β • G)⁻¹ * Matrix.replicateCol Unit (c • a) :
      Matrix Unit Unit ℝ) default default = 1 + c * κ * β⁻¹ := by
    have : (Matrix.replicateRow Unit a * (β • G)⁻¹ * Matrix.replicateCol Unit (c • a) :
        Matrix Unit Unit ℝ) default default = a ⬝ᵥ (Matrix.mulVec (β • G)⁻¹ (c • a)) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm,
        mul_left_comm, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [Matrix.add_apply, this, Matrix.mulVec_smul, hinv, smul_smul, dotProduct_smul, ha]
    simp; ring
  rw [hentry]
  have : β ^ Fintype.card ι = β * β ^ (Fintype.card ι - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  field_simp


/-- determinant of a block-diagonal matrix with blocks of varying size -/
lemma det_blockDiagonal'' {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m' : ι → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    (M : ∀ i, Matrix (m' i) (m' i) R) : (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  classical
  let e := Fintype.equivFin ι
  let b : (Σ i, m' i) → Fin (Fintype.card ι) := fun j => e j.1
  have hBT : (Matrix.blockDiagonal' M).BlockTriangular b := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    apply Matrix.blockDiagonal'_apply_ne
    intro h; subst h; exact lt_irrefl _ hij
  rw [hBT.det_fintype, ← e.prod_comp]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  let φ : m' i ≃ {j : Σ i, m' i // b j = e i} :=
    (Equiv.sigmaSubtype i).symm.trans (Equiv.subtypeEquivRight (fun j => by
      simp only [b]; exact e.apply_eq_iff_eq.symm))
  rw [← Matrix.det_submatrix_equiv_self φ]
  congr 1
  ext x y
  simp [φ, Matrix.toSquareBlock_def, Matrix.blockDiagonal'_apply_eq, Equiv.sigmaSubtype]

end SPAux
end SpherePack
