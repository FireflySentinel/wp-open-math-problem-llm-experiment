import Mathlib

/-!
# Gram determinants: change of basis, orthogonal splitting, Hadamard, frame potential

Generic facts used for the sections of the regular representation (§1 of the proof).
-/

open Module Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace SpherePack
namespace SPRegGram

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option linter.unusedSectionVars false

lemma gram_comb {κ μ : Type*} [Fintype κ] (f : κ → F) (A : Matrix κ μ ℝ) :
    gram ℝ (fun j => ∑ i, A i j • f i) = Aᵀ * gram ℝ f * A := by
  refine Matrix.ext fun j j' => ?_
  rw [gram_apply]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gram_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma gram_comp_equiv {κ μ : Type*} (v : κ → F) (e : μ ≃ κ) :
    gram ℝ (v ∘ e) = (gram ℝ v).submatrix e e := by
  ext i j
  rfl

lemma det_gram_comp_equiv {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (v : κ → F) (e : μ ≃ κ) : (gram ℝ (v ∘ e)).det = (gram ℝ v).det := by
  rw [gram_comp_equiv, det_submatrix_equiv_self]

lemma det_gram_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → F) :
    0 ≤ (gram ℝ v).det :=
  (posSemidef_gram ℝ v).det_nonneg

/-- splitting off an orthogonal part: if `w j - r j ∈ span v` and `r j ⊥ v`, then
`det G(v, w) = det G(v) det G(r)` -/
lemma det_gram_sum_elim {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (v : κ → F) (w r : μ → F) (hw : ∀ j, w j - r j ∈ Submodule.span ℝ (Set.range v))
    (hr : ∀ i j, ⟪v i, r j⟫_ℝ = 0) :
    (gram ℝ (Sum.elim v w)).det = (gram ℝ v).det * (gram ℝ r).det := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hw j)
  have hcomb : Sum.elim v w = fun k => ∑ k', Matrix.fromBlocks (1 : Matrix κ κ ℝ)
      (Matrix.of fun i j => c j i) (0 : Matrix μ κ ℝ) (1 : Matrix μ μ ℝ) k' k • Sum.elim v r k' := by
    funext k
    rcases k with i | j
    · simp [Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Fintype.sum_sum_type, Matrix.one_apply, hc j]
  have hblk : gram ℝ (Sum.elim v r) = fromBlocks (gram ℝ v) 0 0 (gram ℝ r) := by
    ext (i | j) (i' | j') <;> simp [gram_apply, hr, real_inner_comm]
  rw [hcomb, gram_comb, hblk, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁]
  simp

/-- the residual of `x` modulo a subspace -/
def resid (K : Submodule ℝ F) (x : F) : F := x - K.starProjection x

lemma resid_mem_orth (K : Submodule ℝ F) (x : F) : resid K x ∈ Kᗮ :=
  K.sub_starProjection_mem_orthogonal x

lemma sub_resid_mem (K : Submodule ℝ F) (x : F) : x - resid K x ∈ K := by
  simp only [resid, sub_sub_cancel]
  exact K.starProjection_apply_mem x

lemma inner_resid (K : Submodule ℝ F) (x y : F) (hy : y ∈ K) : ⟪y, resid K x⟫_ℝ = 0 := by
  have := resid_mem_orth K x
  rw [Submodule.mem_orthogonal] at this
  exact this y hy

lemma norm_sq_eq_resid (K : Submodule ℝ F) (x : F) :
    ‖x‖ ^ 2 = ‖resid K x‖ ^ 2 + ‖x - resid K x‖ ^ 2 := by
  have h : ⟪resid K x, x - resid K x⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_resid K x _ (sub_resid_mem K x)
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real h
  rw [add_sub_cancel] at this
  nlinarith [this]

lemma norm_resid_sq_le (K : Submodule ℝ F) (x : F) : ‖resid K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq_resid K x]
  nlinarith [sq_nonneg ‖x - resid K x‖]

/-- splitting with the canonical residuals -/
lemma det_gram_sum_elim_resid {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (v : κ → F) (w : μ → F) :
    (gram ℝ (Sum.elim v w)).det =
      (gram ℝ v).det * (gram ℝ (fun j => resid (Submodule.span ℝ (Set.range v)) (w j))).det :=
  det_gram_sum_elim v w _ (fun j => sub_resid_mem _ _)
    (fun i j => inner_resid _ _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Hadamard's inequality for Gram determinants -/
theorem hadamard_fin : ∀ (k : ℕ) (v : Fin k → F), (gram ℝ v).det ≤ ∏ i, ‖v i‖ ^ 2
  | 0, v => by simp
  | k + 1, v => by
    have hre : (gram ℝ v).det =
        (gram ℝ (Sum.elim (fun i : Fin k => v (Fin.castAdd 1 i))
          (fun j : Fin 1 => v (Fin.natAdd k j)))).det := by
      rw [← det_gram_comp_equiv v finSumFinEquiv]
      congr 2
      funext x
      rcases x with i | j <;> simp
    rw [hre, det_gram_sum_elim_resid, Fin.prod_univ_castSucc]
    have ih := hadamard_fin k (fun i : Fin k => v (Fin.castAdd 1 i))
    set K := Submodule.span ℝ (Set.range fun i : Fin k => v (Fin.castAdd 1 i))
    have h1 : (gram ℝ (fun j : Fin 1 => resid K (v (Fin.natAdd k j)))).det =
        ‖resid K (v (Fin.last k))‖ ^ 2 := by
      rw [Matrix.det_unique]
      simp [gram_apply, real_inner_self_eq_norm_sq]
      rfl
    rw [h1]
    have h2 := norm_resid_sq_le K (v (Fin.last k))
    have h3 := det_gram_nonneg (fun i : Fin k => v (Fin.castAdd 1 i))
    have h4 : 0 ≤ ‖resid K (v (Fin.last k))‖ ^ 2 := sq_nonneg _
    calc _ ≤ (∏ i : Fin k, ‖v (Fin.castAdd 1 i)‖ ^ 2) * ‖v (Fin.last k)‖ ^ 2 :=
          mul_le_mul ih h2 h4 (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      _ = _ := rfl

theorem hadamard {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → F) :
    (gram ℝ v).det ≤ ∏ i, ‖v i‖ ^ 2 := by
  let e := (Fintype.equivFin κ).symm
  rw [← det_gram_comp_equiv v e]
  refine (hadamard_fin _ (v ∘ e)).trans (le_of_eq ?_)
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- two orthonormal families: `det G(f, g) ≤ exp(-∑ ⟪f i, g j⟫²)` -/
theorem det_gram_orthonormal_pair {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (f : κ → F) (g : μ → F) (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) :
    (gram ℝ (Sum.elim f g)).det ≤ Real.exp (-∑ i, ∑ j, ⟪f i, g j⟫_ℝ ^ 2) := by
  let r : μ → F := fun j => g j - ∑ i, ⟪f i, g j⟫_ℝ • f i
  have hfi : ∀ i i', ⟪f i', f i⟫_ℝ = if i' = i then 1 else 0 := fun i i' =>
    (orthonormal_iff_ite.1 hf) i' i
  have hr : ∀ i j, ⟪f i, r j⟫_ℝ = 0 := by
    intro i j
    simp only [r, inner_sub_right, inner_sum, real_inner_smul_right, hfi, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
  have hw : ∀ j, g j - r j ∈ Submodule.span ℝ (Set.range f) := by
    intro j
    simp only [r, sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [det_gram_sum_elim f g r hw hr, (gram_eq_one_iff_orthonormal).2 hf, det_one, one_mul]
  have hnorm : ∀ j, ‖r j‖ ^ 2 = 1 - ∑ i, ⟪f i, g j⟫_ℝ ^ 2 := by
    intro j
    have hs : ⟪r j, ∑ i, ⟪f i, g j⟫_ℝ • f i⟫_ℝ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_right, real_inner_comm (f i), hr, mul_zero]
    have h1 : ‖r j‖ ^ 2 = ⟪r j, g j⟫_ℝ := by
      calc ‖r j‖ ^ 2 = ⟪r j, r j⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪r j, g j - ∑ i, ⟪f i, g j⟫_ℝ • f i⟫_ℝ := rfl
        _ = ⟪r j, g j⟫_ℝ := by rw [inner_sub_right, hs, sub_zero]
    rw [h1]
    simp only [r, inner_sub_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hg.1 j, sq, mul_one]
  calc (gram ℝ r).det ≤ ∏ j, ‖r j‖ ^ 2 := hadamard r
    _ = ∏ j, (1 - ∑ i, ⟪f i, g j⟫_ℝ ^ 2) := by simp only [hnorm]
    _ ≤ ∏ j, Real.exp (-∑ i, ⟪f i, g j⟫_ℝ ^ 2) := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
        · rw [← hnorm]; exact sq_nonneg _
        · linarith [Real.add_one_le_exp (-∑ i, ⟪f i, g j⟫_ℝ ^ 2)]
    _ = Real.exp (-∑ i, ∑ j, ⟪f i, g j⟫_ℝ ^ 2) := by
        rw [← Real.exp_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]

/-- frame potential: `(∑ ‖g s‖²)² ≤ dim K · ∑_{s,t} ⟪g s, g t⟫²` for vectors in `K` -/
theorem frame_potential {σ : Type*} [Fintype σ] (K : Submodule ℝ F) (g : σ → F)
    (hg : ∀ s, g s ∈ K) :
    (∑ s, ‖g s‖ ^ 2) ^ 2 ≤ finrank ℝ K * ∑ s, ∑ t, ⟪g s, g t⟫_ℝ ^ 2 := by
  let b := stdOrthonormalBasis ℝ K
  let M : Fin (finrank ℝ K) → σ → ℝ := fun k s => ⟪(b k : F), g s⟫_ℝ
  have hin : ∀ s t, ⟪g s, g t⟫_ℝ = ∑ k, M k s * M k t := by
    intro s t
    have := b.sum_inner_mul_inner (⟨g s, hg s⟩ : K) ⟨g t, hg t⟩
    simp only [Submodule.coe_inner] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [M, real_inner_comm (g s)]
  have hnorm : ∀ s, ‖g s‖ ^ 2 = ∑ k, M k s ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, hin]
    simp only [sq]
  let S : Fin (finrank ℝ K) → Fin (finrank ℝ K) → ℝ := fun k l => ∑ s, M k s * M l s
  have h1 : ∑ s, ‖g s‖ ^ 2 = ∑ k, S k k := by
    simp only [hnorm, S, sq]
    exact Finset.sum_comm
  have h2 : ∑ s, ∑ t, ⟪g s, g t⟫_ℝ ^ 2 = ∑ k, ∑ l, S k l ^ 2 := by
    have e1 : ∀ s t, ⟪g s, g t⟫_ℝ ^ 2 = ∑ k, ∑ l, M k s * M k t * (M l s * M l t) := by
      intro s t; rw [hin, sq, Finset.sum_mul_sum]
    have e2 : ∀ k l, S k l ^ 2 = ∑ s, ∑ t, M k s * M l s * (M k t * M l t) := by
      intro k l; simp only [S]; rw [sq, Finset.sum_mul_sum]
    simp only [e1, e2]
    calc ∑ s, ∑ t, ∑ k, ∑ l, M k s * M k t * (M l s * M l t)
        = ∑ s, ∑ k, ∑ t, ∑ l, M k s * M k t * (M l s * M l t) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ t, ∑ l, M k s * M k t * (M l s * M l t) := Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ l, ∑ t, M k s * M k t * (M l s * M l t) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ s, ∑ t, M k s * M k t * (M l s * M l t) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have h3 : ∑ k, S k k ^ 2 ≤ ∑ k, ∑ l, S k l ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.single_le_sum (f := fun l => S k l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)
  have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (finrank ℝ K))))
    (f := fun k => S k k)
  rw [Finset.card_univ, Fintype.card_fin] at h4
  rw [h1, h2]
  calc (∑ k, S k k) ^ 2 ≤ (finrank ℝ K : ℝ) * ∑ k, S k k ^ 2 := by exact_mod_cast h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

/-- `det(⟪u i, c j⟫)² = det G(u) det G(c)` for two families of `dim F` vectors -/
theorem det_inner_sq {κ : Type*} [Fintype κ] [DecidableEq κ] (u c : κ → F)
    (hκ : Fintype.card κ = finrank ℝ F) :
    (Matrix.of fun i j => ⟪u i, c j⟫_ℝ).det ^ 2 = (gram ℝ u).det * (gram ℝ c).det := by
  let b : OrthonormalBasis κ ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (Fintype.equivFinOfCardEq hκ).symm
  let Mu : Matrix κ κ ℝ := Matrix.of fun i k => ⟪u i, b k⟫_ℝ
  let Mc : Matrix κ κ ℝ := Matrix.of fun j k => ⟪c j, b k⟫_ℝ
  have key : ∀ x y : F, ⟪x, y⟫_ℝ = ∑ k, ⟪x, b k⟫_ℝ * ⟪y, b k⟫_ℝ := by
    intro x y
    rw [← b.sum_inner_mul_inner x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (b k) y]
  have h1 : (Matrix.of fun i j => ⟪u i, c j⟫_ℝ) = Mu * Mcᵀ := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Mu, Mc]
    exact key _ _
  have h2 : gram ℝ u = Mu * Muᵀ := by
    refine Matrix.ext fun i j => ?_
    simp only [gram_apply, Matrix.mul_apply, Matrix.transpose_apply, Mu, Matrix.of_apply]
    exact key _ _
  have h3 : gram ℝ c = Mc * Mcᵀ := by
    refine Matrix.ext fun i j => ?_
    simp only [gram_apply, Matrix.mul_apply, Matrix.transpose_apply, Mc, Matrix.of_apply]
    exact key _ _
  rw [h1, h2, h3]
  simp only [det_mul, det_transpose]
  ring

/-- exchange: if `u x = ∑_{z ∈ T} c z • u z` with `c y ≠ 0`, then `T` can be exchanged at `y` -/
lemma span_exchange {ι : Type*} [DecidableEq ι] (u : ι → F) (T : Finset ι) {x y : ι}
    (hy : y ∈ T) (c : ι → ℝ) (hc : u x = ∑ z ∈ T, c z • u z) (hcy : c y ≠ 0) :
    Submodule.span ℝ (u '' ↑T) ≤ Submodule.span ℝ (u '' ↑(insert x (T.erase y))) := by
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzy : z = y
  · subst hzy
    have hsplit := Finset.add_sum_erase T (fun z' => c z' • u z') hz
    have : u z = (c z)⁻¹ • (u x - ∑ z' ∈ T.erase z, c z' • u z') := by
      rw [hc, ← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcy, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.subset_span ⟨x, by simp, rfl⟩
    · exact Submodule.sum_mem _ fun z' hz' =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨z', by
          simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
            Finset.mem_coe, Set.mem_singleton_iff]
          exact Or.inr ⟨Finset.mem_of_mem_erase hz', Finset.ne_of_mem_erase hz'⟩, rfl⟩)
  · exact Submodule.subset_span ⟨z, by simp [hzy, hz], rfl⟩

end SPRegGram
end SpherePack
