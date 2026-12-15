import SpherePack.SPRegGram

/-!
# Sections of `ℤ^ι` by rational subspaces

For a subspace `W ⊆ ℝ^ι` spanned by integer vectors, the section `ℤ^ι ∩ W` is a lattice in `W`,
its covolume squared is the Gram determinant of any of its `ℤ`-bases, the section of `Wᗮ` has the
same covolume, and every `dim W` coordinates on which `W` projects isomorphically give an integer
minor (proof of Lemma 5.1, (5.1)).
-/

open Module Matrix Finset MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace SpherePack
namespace SPRegLat
open SPRegGram

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Eu (ι : Type*) := EuclideanSpace ℝ ι

/-- integer points -/
def Zp (ι : Type*) [Fintype ι] : Submodule ℤ (Eu ι) where
  carrier := {F | ∀ x, ∃ m : ℤ, F x = m}
  add_mem' := by
    intro F G hF hG x
    obtain ⟨m, hm⟩ := hF x
    obtain ⟨m', hm'⟩ := hG x
    exact ⟨m + m', by simp [hm, hm']⟩
  zero_mem' := fun x => ⟨0, by simp⟩
  smul_mem' := by
    intro n F hF x
    obtain ⟨m, hm⟩ := hF x
    exact ⟨n * m, by simp [hm]⟩

/-- the section lattice `ℤ^ι ∩ W` as a lattice in `W` -/
def secL (W : Submodule ℝ (Eu ι)) : Submodule ℤ W := (Zp ι).comap (W.subtype.restrictScalars ℤ)

lemma mem_secL {W : Submodule ℝ (Eu ι)} (w : W) : w ∈ secL W ↔ (w : Eu ι) ∈ Zp ι := Iff.rfl

/-- `W` is spanned by integer vectors -/
def IsRat (W : Submodule ℝ (Eu ι)) : Prop :=
  W ≤ Submodule.span ℝ {F | F ∈ W ∧ F ∈ Zp ι}

/-! ### Covolume and Gram determinant -/

lemma gram_coe (W : Submodule ℝ (Eu ι)) {κ : Type*} (c : κ → W) :
    gram ℝ (fun k => (c k : Eu ι)) = gram ℝ c := by
  refine Matrix.ext fun i j => ?_
  simp [gram_apply, Submodule.coe_inner]

theorem covol_sq (W : Submodule ℝ (Eu ι)) {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → W)
    (hli : LinearIndependent ℝ c) (hsp : ⊤ ≤ Submodule.span ℝ (Set.range c))
    (hL : secL W = Submodule.span ℤ (Set.range c)) :
    ZLattice.covolume (secL W) volume ^ 2 = (gram ℝ (fun k => (c k : Eu ι))).det := by
  let bR : Basis κ ℝ W := Basis.mk hli hsp
  have hbR : ⇑bR = c := Basis.coe_mk hli hsp
  have hspan : secL W = Submodule.span ℤ (Set.range bR) := by rw [hbR]; exact hL
  have hcard : Fintype.card κ = finrank ℝ W := (finrank_eq_card_basis bR).symm
  let b₀ : OrthonormalBasis κ ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq hcard).symm
  rw [hspan, ZLattice.covolume_eq_det_mul_measureReal _ volume (bR.restrictScalars ℤ) b₀.toBasis]
  have hfd : volume.real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume)]
    rw [OrthonormalBasis.coe_toBasis, Measure.real, b₀.volume_parallelepiped, ENNReal.toReal_one]
  rw [hfd, mul_one, sq_abs]
  have hfun : ((↑) ∘ (bR.restrictScalars ℤ) : κ → W) = c := by
    funext k; simp [hbR]
  rw [hfun, Basis.det_apply, gram_coe, gram_eq_conjTranspose_mul b₀ c,
    Matrix.conjTranspose_eq_transpose_of_trivial, det_mul, det_transpose, ← sq]
  congr 2

/-! ### The cast `ℤ^ι → ℝ^ι` -/

/-- the cast of integer vectors -/
def castL : (ι → ℤ) →ₗ[ℤ] Eu ι where
  toFun z := WithLp.toLp 2 (fun x => (z x : ℝ))
  map_add' z z' := by ext x; simp
  map_smul' n z := by ext x; simp

@[simp] lemma castL_apply (z : ι → ℤ) (x : ι) : castL z x = (z x : ℝ) := rfl

lemma castL_mem_Zp (z : ι → ℤ) : castL z ∈ Zp ι := fun x => ⟨z x, rfl⟩

lemma exists_castL {F : Eu ι} (hF : F ∈ Zp ι) : ∃ z, castL z = F := by
  choose z hz using hF
  exact ⟨z, by ext x; simp [hz]⟩

lemma inner_castL (z z' : ι → ℤ) : ⟪castL z, castL z'⟫_ℝ = ∑ x, (z x : ℝ) * z' x := by
  simp only [PiLp.inner_apply, castL_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-! ### Smith normal form of `ℤ^ι ∩ W` -/

theorem snf (W : Submodule ℝ (Eu ι)) : ∃ (n : ℕ) (U : Matrix ι ι ℤ) (f : Fin n ↪ ι),
    IsUnit U.det ∧ (∀ i, castL (fun x => U x (f i)) ∈ W) ∧
    (∀ z : ι → ℤ, castL z ∈ W → ∃ m : Fin n → ℤ, z = ∑ i, m i • (fun x => U x (f i))) := by
  let N : Submodule ℤ (ι → ℤ) := (W.restrictScalars ℤ).comap castL
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ ι)
  refine ⟨n, fun x y => snf.bM y x, snf.f, ?_, ?_, ?_⟩
  · have := (Pi.basisFun ℤ ι).isUnit_det snf.bM
    rw [Basis.det_apply] at this
    have heq : (Pi.basisFun ℤ ι).toMatrix snf.bM = fun x y => snf.bM y x := by
      ext x y; simp [Basis.toMatrix_apply]
    rw [heq] at this
    exact this
  · intro i
    have hN : (snf.bN i : ι → ℤ) ∈ N := (snf.bN i).2
    rw [snf.snf i] at hN
    have ha : snf.a i ≠ 0 := by
      intro h
      apply snf.bN.ne_zero i
      ext1
      rw [snf.snf i, h, zero_smul]
      rfl
    change castL (snf.a i • snf.bM (snf.f i)) ∈ W at hN
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at hN
    have h2 := W.smul_mem ((snf.a i : ℝ))⁻¹ hN
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast ha), one_smul] at h2
  · intro z hz
    have hzN : z ∈ N := hz
    refine ⟨fun i => snf.bN.repr ⟨z, hzN⟩ i * snf.a i, ?_⟩
    have h2 := congrArg Subtype.val (snf.bN.sum_repr ⟨z, hzN⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [snf.snf i, smul_smul]

/-! ### Jacobi's complementary minor -/

lemma det_toBlocks₁₁ {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (G H : Matrix (m ⊕ n) (m ⊕ n) ℝ) (hGH : G * H = 1) :
    G.toBlocks₁₁.det = G.det * H.toBlocks₂₂.det := by
  set X : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 H.toBlocks₁₂ 0 H.toBlocks₂₂
  have hcol : ∀ s j, X s (Sum.inr j) = H s (Sum.inr j) := by
    rintro (k | j') j <;> rfl
  have key : G * X = fromBlocks G.toBlocks₁₁ 0 G.toBlocks₂₁ 1 := by
    refine Matrix.ext fun r c => ?_
    rcases c with k | j
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rcases r with i | j' <;> simp [X, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁]
    · rw [Matrix.mul_apply]
      simp_rw [hcol]
      rw [← Matrix.mul_apply, hGH]
      rcases r with i | j' <;> simp [Matrix.one_apply]
  have h := congrArg det key
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at h
  simp only [det_one, one_mul, mul_one] at h
  exact h.symm

/-! ### The rational structure: bases, complement, covolumes -/

section Rat

variable (W : Submodule ℝ (Eu ι))

/-- a basis of `W` that is a `ℤ`-basis of `ℤ^ι ∩ W` -/
structure GoodBasis where
  n : ℕ
  c : Fin n → W
  li : LinearIndependent ℝ c
  sp : ⊤ ≤ Submodule.span ℝ (Set.range c)
  lat : secL W = Submodule.span ℤ (Set.range c)

/-- the main construction: good bases of `W` and `Wᗮ` with equal Gram determinants -/
theorem rat_main (hW : IsRat W) :
    ∃ (b1 : GoodBasis W) (b2 : GoodBasis Wᗮ), IsRat Wᗮ ∧
      (gram ℝ (fun k => (b1.c k : Eu ι))).det = (gram ℝ (fun k => (b2.c k : Eu ι))).det := by
  obtain ⟨n, U, f, hU, hcol, hint⟩ := snf W
  -- real matrices
  let A : Matrix ι ι ℝ := U.map (Int.cast : ℤ → ℝ)
  let Vz : Matrix ι ι ℤ := (Uᵀ)⁻¹
  let B : Matrix ι ι ℝ := Vz.map (Int.cast : ℤ → ℝ)
  have hUT : IsUnit Uᵀ.det := by rwa [det_transpose]
  have hz1 : Uᵀ * Vz = 1 := Matrix.mul_nonsing_inv _ hUT
  have hz2 : Vz * Uᵀ = 1 := Matrix.nonsing_inv_mul _ hUT
  have hmap : ∀ M N : Matrix ι ι ℤ, (M * N).map (Int.cast : ℤ → ℝ) =
      M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := fun M N =>
    (Matrix.map_mul (f := Int.castRingHom ℝ))
  have h1 : Aᵀ * B = 1 := by
    have := congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) hz1
    simp only [hmap, Matrix.map_one _ Int.cast_zero Int.cast_one] at this
    rw [← this, Matrix.transpose_map]
  have h2 : B * Aᵀ = 1 := by
    have := congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) hz2
    simp only [hmap, Matrix.map_one _ Int.cast_zero Int.cast_one] at this
    rw [← this, Matrix.transpose_map]
  have h3 : Bᵀ * A = 1 := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have hdetA : A.det ^ 2 = 1 := by
    have : A.det = (U.det : ℝ) := by
      simp only [A]
      exact (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [this]
    rcases Int.isUnit_iff.1 hU with h | h <;> simp [h]
  -- columns
  let Ucol : ι → Eu ι := fun y => castL (fun x => U x y)
  let Vcol : ι → Eu ι := fun y => castL (fun x => Vz x y)
  have hUcol : ∀ y x, Ucol y x = A x y := fun _ _ => rfl
  have hVcol : ∀ y x, Vcol y x = B x y := fun _ _ => rfl
  have inner_eq : ∀ F G : Eu ι, ⟪F, G⟫_ℝ = ∑ x, F x * G x := by
    intro F G
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hVU : ∀ y y', ⟪Vcol y, Ucol y'⟫_ℝ = if y = y' then 1 else 0 := by
    intro y y'
    rw [inner_eq]
    have := congrFun (congrFun h3 y) y'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    simp only [hUcol, hVcol]
    exact this
  have hexp : ∀ F : Eu ι, F = ∑ y, ⟪Ucol y, F⟫_ℝ • Vcol y := by
    intro F
    ext x
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inner_eq, hUcol,
      hVcol]
    have := congrFun (congrFun h2 x)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ x', ∑ y, A x' y * F x' * B x y = (if x = x' then 1 else 0) * F x' := by
      intro x'
      rw [← this x', Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the gram matrices of the columns
  have hgU : gram ℝ Ucol = Aᵀ * A := by
    refine Matrix.ext fun y y' => ?_
    simp only [gram_apply, inner_eq, hUcol, Matrix.mul_apply, Matrix.transpose_apply]
  have hgV : gram ℝ Vcol = Bᵀ * B := by
    refine Matrix.ext fun y y' => ?_
    simp only [gram_apply, inner_eq, hVcol, Matrix.mul_apply, Matrix.transpose_apply]
  have hdetU : (gram ℝ Ucol).det = 1 := by
    rw [hgU, det_mul, det_transpose, ← sq, hdetA]
  have hdetB : B.det ≠ 0 := by
    intro h0
    have := congrArg det h1
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hliU : LinearIndependent ℝ Ucol :=
    linearIndependent_of_det_gram_ne_zero (by rw [hdetU]; exact one_ne_zero)
  have hliV : LinearIndependent ℝ Vcol := by
    refine linearIndependent_of_det_gram_ne_zero ?_
    rw [hgV, det_mul, det_transpose]
    exact mul_ne_zero hdetB hdetB
  -- W is the span of the columns `f i`
  have hW' : W = Submodule.span ℝ (Set.range fun i => Ucol (f i)) := by
    refine le_antisymm ?_ ?_
    · refine hW.trans (Submodule.span_le.2 ?_)
      rintro F ⟨hFW, hFZ⟩
      obtain ⟨z, rfl⟩ := exists_castL hFZ
      obtain ⟨m, rfl⟩ := hint z hFW
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hcol i)
  have hliUf : LinearIndependent ℝ (fun i => Ucol (f i)) := hliU.comp _ f.injective
  have hfinW : finrank ℝ W = n := by
    rw [hW', finrank_span_eq_card hliUf, Fintype.card_fin]
  -- the good basis of `W`
  let c1 : Fin n → W := fun i => ⟨Ucol (f i), hcol i⟩
  have hli1 : LinearIndependent ℝ c1 := by
    refine LinearIndependent.of_comp W.subtype ?_
    exact hliUf
  have hsp1 : ⊤ ≤ Submodule.span ℝ (Set.range c1) := by
    rw [hli1.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfinW])]
  have hlat1 : secL W = Submodule.span ℤ (Set.range c1) := by
    refine le_antisymm ?_ ?_
    · intro w hw
      obtain ⟨z, hz⟩ := exists_castL ((mem_secL w).1 hw)
      obtain ⟨m, hm⟩ := hint z (by rw [hz]; exact w.2)
      have : w = ∑ i, m i • c1 i := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, c1, ← hz, hm, map_sum,
          map_zsmul]
        rfl
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact castL_mem_Zp _
  let b1 : GoodBasis W := ⟨n, c1, hli1, hsp1, hlat1⟩
  -- the complement
  let J2 := {y : ι // y ∉ Set.range f}
  have hVorth : ∀ j : J2, Vcol j.1 ∈ Wᗮ := by
    intro j
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [hW'] at hu
    have hle : Submodule.span ℝ (Set.range fun i => Ucol (f i)) ≤ (ℝ ∙ Vcol j.1)ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, hVU]
      have : j.1 ≠ f i := fun h => j.2 ⟨i, h.symm⟩
      simp [this]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hu)
  let c2 : J2 → Wᗮ := fun j => ⟨Vcol j.1, hVorth j⟩
  have hliV2 : LinearIndependent ℝ (fun j : J2 => Vcol j.1) := hliV.comp _ Subtype.val_injective
  have hli2 : LinearIndependent ℝ c2 := LinearIndependent.of_comp Wᗮ.subtype hliV2
  have hcardJ2 : Fintype.card J2 = finrank ℝ Wᗮ := by
    have h1' := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace, hfinW] at h1'
    have h2' : Fintype.card J2 = Fintype.card ι - n := by
      rw [Fintype.card_subtype_compl, Set.card_range_of_injective f.injective, Fintype.card_fin]
    omega
  have hsp2 : ⊤ ≤ Submodule.span ℝ (Set.range c2) := by
    rw [hli2.span_eq_top_of_card_eq_finrank' hcardJ2]
  -- expansion of vectors of `Wᗮ` in the `Vcol j`
  have hexp2 : ∀ F ∈ Wᗮ, F = ∑ j : J2, ⟪Ucol j.1, F⟫_ℝ • Vcol j.1 := by
    intro F hF
    conv_lhs => rw [hexp F]
    have hzero : ∀ y : {y // y ∈ Set.range f}, ⟪Ucol y.1, F⟫_ℝ • Vcol y.1 = 0 := by
      intro y
      obtain ⟨i, hi⟩ := y.2
      have : ⟪Ucol y.1, F⟫_ℝ = 0 := by
        rw [← hi]
        exact (Submodule.mem_orthogonal W F).1 hF _ (hcol i)
      rw [this, zero_smul]
    have := Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ Set.range f)
      (fun y => ⟪Ucol y, F⟫_ℝ • Vcol y)
    rw [Finset.sum_eq_zero (fun y _ => hzero y), zero_add] at this
    exact this.symm
  have hlat2 : secL Wᗮ = Submodule.span ℤ (Set.range c2) := by
    refine le_antisymm ?_ ?_
    · intro w hw
      obtain ⟨z, hz⟩ := exists_castL ((mem_secL w).1 hw)
      have hcoef : ∀ j : J2, ∃ m : ℤ, ⟪Ucol j.1, (w : Eu ι)⟫_ℝ = m := by
        intro j
        refine ⟨∑ x, U x j.1 * z x, ?_⟩
        rw [← hz, inner_castL]
        push_cast
        rfl
      choose m hm using hcoef
      have : w = ∑ j, m j • c2 j := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, c2]
        conv_lhs => rw [hexp2 _ w.2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j, Int.cast_smul_eq_zsmul]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact castL_mem_Zp _
  let b2 : GoodBasis Wᗮ := ⟨Fintype.card J2, c2 ∘ (Fintype.equivFin J2).symm,
    hli2.comp _ (Fintype.equivFin J2).symm.injective,
    by rw [EquivLike.range_comp]; exact hsp2,
    by rw [EquivLike.range_comp]; exact hlat2⟩
  have hrat2 : IsRat Wᗮ := by
    intro F hF
    rw [hexp2 F hF]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨hVorth j, castL_mem_Zp _⟩
  refine ⟨b1, b2, hrat2, ?_⟩
  -- Jacobi
  let e : Fin n ⊕ J2 ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun y => y ∈ Set.range f))
  have he1 : ∀ i, e (Sum.inl i) = f i := fun _ => rfl
  have he2 : ∀ j, e (Sum.inr j) = j.1 := fun _ => rfl
  have hGH : (gram ℝ Ucol).submatrix e e * (gram ℝ Vcol).submatrix e e = 1 := by
    rw [Matrix.submatrix_mul_equiv, hgU, hgV]
    have : Aᵀ * A * (Bᵀ * B) = 1 := by
      have hAB : A * Bᵀ = 1 := by
        have := congrArg Matrix.transpose h2
        rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, h1]
    rw [this, Matrix.submatrix_one_equiv]
  have hJ := det_toBlocks₁₁ _ _ hGH
  rw [det_submatrix_equiv_self, hdetU, one_mul] at hJ
  have hb1 : (gram ℝ (fun k => (b1.c k : Eu ι))) = ((gram ℝ Ucol).submatrix e e).toBlocks₁₁ := by
    refine Matrix.ext fun i i' => ?_
    rfl
  have hb2 : (gram ℝ (fun k => (b2.c k : Eu ι))).det =
      (((gram ℝ Vcol).submatrix e e).toBlocks₂₂).det := by
    have : ((gram ℝ Vcol).submatrix e e).toBlocks₂₂ = gram ℝ (fun j : J2 => Vcol j.1) := by
      refine Matrix.ext fun j j' => ?_
      rfl
    rw [this]
    exact det_gram_comp_equiv (fun j : J2 => Vcol j.1) (Fintype.equivFin J2).symm
  rw [hb1, hb2, hJ]

end Rat

/-! ### Consequences -/

theorem covol_eq_compl (W : Submodule ℝ (Eu ι)) (hW : IsRat W) :
    IsRat Wᗮ ∧ ZLattice.covolume (secL W) volume = ZLattice.covolume (secL Wᗮ) volume := by
  obtain ⟨b1, b2, hrat, hdet⟩ := rat_main W hW
  refine ⟨hrat, ?_⟩
  have e1 := covol_sq W b1.c b1.li b1.sp b1.lat
  have e2 := covol_sq Wᗮ b2.c b2.li b2.sp b2.lat
  have p1 : 0 ≤ ZLattice.covolume (secL W) volume := ENNReal.toReal_nonneg
  have p2 : 0 ≤ ZLattice.covolume (secL Wᗮ) volume := ENNReal.toReal_nonneg
  have : ZLattice.covolume (secL W) volume ^ 2 = ZLattice.covolume (secL Wᗮ) volume ^ 2 := by
    rw [e1, e2, hdet]
  exact (pow_left_inj₀ p1 p2 two_ne_zero).1 this

/-- the projection of the coordinate vector `e_x` to `W`, as an element of `W` -/
def uproj (W : Submodule ℝ (Eu ι)) (x : ι) : W :=
  ⟨W.starProjection (EuclideanSpace.single x 1), W.starProjection_apply_mem _⟩

lemma inner_uproj (W : Submodule ℝ (Eu ι)) (x : ι) (w : W) :
    ⟪uproj W x, w⟫_ℝ = (w : Eu ι) x := by
  rw [Submodule.coe_inner]
  have h := W.starProjection_inner_eq_zero (EuclideanSpace.single x 1) w w.2
  rw [inner_sub_left, sub_eq_zero] at h
  simp only [uproj]
  rw [← h, EuclideanSpace.inner_single_left]
  simp

/-- integer minors: for `dim W` coordinates `T` on which the projected coordinate vectors are
independent, `det G(u_T) · det G(c) ≥ 1` for every good basis `c` -/
theorem minor_ge (W : Submodule ℝ (Eu ι)) (b : GoodBasis W) (T : Finset ι)
    (hT : T.card = finrank ℝ W)
    (hli : LinearIndependent ℝ (fun x : T => uproj W x)) :
    1 ≤ (gram ℝ (fun x : T => uproj W x)).det * (gram ℝ b.c).det := by
  have hn : finrank ℝ W = b.n := by
    rw [finrank_eq_card_basis (Basis.mk b.li b.sp), Fintype.card_fin]
  have hcT : Fintype.card (Fin b.n) = Fintype.card T := by
    rw [Fintype.card_fin, Fintype.card_coe, hT, hn]
  let e : Fin b.n ≃ T := Fintype.equivOfCardEq hcT
  let uT : Fin b.n → W := fun k => uproj W (e k)
  have hg : (gram ℝ uT).det = (gram ℝ (fun x : T => uproj W x)).det :=
    det_gram_comp_equiv (fun x : T => uproj W x) e
  have hsq := det_inner_sq uT b.c (by rw [Fintype.card_fin, hn])
  rw [hg] at hsq
  have hint : ∀ j x, ∃ m : ℤ, (b.c j : Eu ι) x = m := by
    intro j x
    have : b.c j ∈ secL W := by rw [b.lat]; exact Submodule.subset_span ⟨j, rfl⟩
    exact this x
  choose M hM using hint
  let Nz : Matrix (Fin b.n) (Fin b.n) ℤ := Matrix.of fun i j => M j (e i)
  have hN : (Matrix.of fun i j => ⟪uT i, b.c j⟫_ℝ) = Nz.map (Int.cast : ℤ → ℝ) := by
    refine Matrix.ext fun i j => ?_
    show ⟪uproj W (e i), b.c j⟫_ℝ = ((M j (e i) : ℤ) : ℝ)
    rw [inner_uproj, hM]
  have hdetN : (Nz.map (Int.cast : ℤ → ℝ)).det = (Nz.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) Nz).symm
  rw [hN, hdetN] at hsq
  have hne : (gram ℝ (fun x : T => uproj W x)).det * (gram ℝ b.c).det ≠ 0 :=
    mul_ne_zero ((det_gram_ne_zero_iff_linearIndependent).2 hli)
      ((det_gram_ne_zero_iff_linearIndependent).2 b.li)
  rw [← hsq] at hne ⊢
  have hz : Nz.det ≠ 0 := by
    intro h; apply hne; simp [h]
  have h1 : (1 : ℝ) ≤ |(Nz.det : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  nlinarith [sq_abs (Nz.det : ℝ), abs_nonneg (Nz.det : ℝ)]

end SPRegLat
end SpherePack
