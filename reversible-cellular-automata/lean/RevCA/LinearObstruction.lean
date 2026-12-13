module

public import RevCA.Quat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Ring.Opposite

@[expose] public section

namespace RevCA
open Quat Polynomial

/-! ## Section 4.3: Upper triangularization, Vandermonde eigenvalue lemma, and division-ring obstruction -/

/-! ### Part A: Upper triangularization over `ℂ` and consequences -/

private lemma isUpperTriangular_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A * B).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : k < i
  · rw [hA hik, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hik)
    rw [hB hjk, mul_zero]

private lemma isUpperTriangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hB hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isUpperTriangular_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
  intro i j hij
  simp [Matrix.one_apply, ne_of_gt (show j < i from hij)]

private lemma isUpperTriangular_pow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsUpperTriangular) (k : ℕ) :
    (B ^ k).IsUpperTriangular ∧ ∀ i, (B ^ k) i i = (B i i) ^ k := by
  induction k with
  | zero =>
    exact ⟨isUpperTriangular_one, fun i => by simp⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨isUpperTriangular_mul ih.1 hB, fun i => ?_⟩
    rw [isUpperTriangular_mul_diag ih.1 hB i, ih.2 i, pow_succ]

private lemma isUpperTriangular_aeval {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsUpperTriangular) (p : ℂ[X]) :
    (Polynomial.aeval B p).IsUpperTriangular ∧ ∀ i, (Polynomial.aeval B p) i i = p.eval (B i i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add]
    refine ⟨fun i j hij => by simp [ihp.1 hij, ihq.1 hij], fun i => by simp [eval_add, ihp.2 i, ihq.2 i]⟩
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow := isUpperTriangular_pow hB k
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp [Matrix.smul_mul, Matrix.one_mul, hpow.1 hij]
    · intro i
      simp [eval_monomial, Matrix.smul_mul, Matrix.one_mul, hpow.2 i]

/-- Every complex square matrix is similar to an upper-triangular matrix. -/
theorem exists_upperTriangular_conj :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ (U B : Matrix (Fin n) (Fin n) ℂ),
        IsUnit U.det ∧ B.IsUpperTriangular ∧ M = U * B * U⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro M
    refine ⟨1, 0, by simp, fun i => Fin.elim0 i, ?_⟩
    ext i; exact Fin.elim0 i
  | succ n ih =>
    intro M
    haveI : Nontrivial (Fin (n + 1) → ℂ) := Function.nontrivial
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue M.mulVecLin
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ.exists_hasEigenvector
    have hv₀_eq : M.mulVec v₀ = μ • v₀ := by
      simpa [Module.End.mem_eigenspace_iff] using hv₀_mem
    let L : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ {v₀}
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
    have hfinL : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀_ne
    have hfinSum : Module.finrank ℂ L + Module.finrank ℂ W = n + 1 := by
      rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
    have hfinW : Module.finrank ℂ W = n := by omega
    let bW : Module.Basis (Fin n) ℂ W := Module.finBasisOfFinrankEq ℂ W hfinW
    let v₀L : L := ⟨v₀, Submodule.subset_span (Set.mem_singleton v₀)⟩
    have hv₀L_ne : v₀L ≠ 0 := fun h => hv₀_ne (congr_arg Subtype.val h)
    let bL : Module.Basis Unit ℂ L :=
      Module.Basis.mk
        (v := fun _ : Unit => v₀L)
        (by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          cases i
          simp only [Fintype.sum_unique] at hg
          exact (smul_eq_zero.mp hg).resolve_right hv₀L_ne)
        (by
          intro ⟨x, hx⟩ _
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨fun _ => c, by simp [v₀L]⟩)
    let eLW : (L × W) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) := Submodule.prodEquivOfIsCompl L W hcompl
    let eIdx : Unit ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl ()) Sum.inr
        left_inv := fun x => by cases x with | inl u => cases u; rfl | inr i => simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    let b : Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) :=
      ((bL.prod bW).map eLW).reindex eIdx
    have hb0 : b 0 = v₀ := by
      have h1 : b 0 = eLW (v₀L, 0) := by simp [b, eIdx, bL]
      rw [h1]
      change (v₀L : Fin (n + 1) → ℂ) + (0 : Fin (n + 1) → ℂ) = v₀
      simp [v₀L]
    let stdB : Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) := Pi.basisFun ℂ (Fin (n + 1))
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := stdB.toMatrix b
    let Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := b.toMatrix stdB
    have hPPinv : P * Pinv = 1 := by
      simp [P, Pinv, Module.Basis.toMatrix_mul_toMatrix_flip]
    have hPinvP : Pinv * P = 1 := by
      simp [P, Pinv, Module.Basis.toMatrix_mul_toMatrix_flip]
    have hPunit : IsUnit P.det :=
      isUnit_iff_exists_inv.mpr ⟨Pinv.det, by rw [← Matrix.det_mul, hPPinv, Matrix.det_one]⟩
    have hPinv_eq : P⁻¹ = Pinv := by
      rw [← Matrix.mul_one P⁻¹, ← hPPinv, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul P hPunit, Matrix.one_mul]
    have hPcol0 : P.mulVec (Pi.single 0 1) = v₀ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P, stdB, Module.Basis.toMatrix_apply,
        Pi.basisFun_repr, hb0]
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Pinv * M * P
    have hM₁_col0 : ∀ i : Fin (n + 1), M₁ i 0 = if i = 0 then μ else 0 := by
      intro i
      have hvec : M₁.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
        calc M₁.mulVec (Pi.single 0 1)
            = (Pinv * M).mulVec (P.mulVec (Pi.single 0 1)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Pinv.mulVec (M.mulVec (P.mulVec (Pi.single 0 1))) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Pinv.mulVec (M.mulVec v₀) := by rw [hPcol0]
          _ = Pinv.mulVec (μ • v₀) := by rw [hv₀_eq]
          _ = μ • (Pinv.mulVec (P.mulVec (Pi.single 0 1))) := by
                rw [Matrix.mulVec_smul, hPcol0]
          _ = μ • Pi.single 0 1 := by
                rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
      have hi := congr_fun hvec i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    let M' : Matrix (Fin n) (Fin n) ℂ := fun i j => M₁ i.succ j.succ
    obtain ⟨U', B', hU'unit, hB'tri, hM'eq⟩ := ih M'
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => U' i j)))
    let Qinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => U'⁻¹ i j)))
    have hQ00 : Q 0 0 = 1 := rfl
    have hQ0s : ∀ j : Fin n, Q 0 j.succ = 0 := fun _ => rfl
    have hQs0 : ∀ i : Fin n, Q i.succ 0 = 0 := fun _ => rfl
    have hQss : ∀ i j : Fin n, Q i.succ j.succ = U' i j := fun _ _ => rfl
    have hQi00 : Qinv 0 0 = 1 := rfl
    have hQi0s : ∀ j : Fin n, Qinv 0 j.succ = 0 := fun _ => rfl
    have hQis0 : ∀ i : Fin n, Qinv i.succ 0 = 0 := fun _ => rfl
    have hQiss : ∀ i j : Fin n, Qinv i.succ j.succ = U'⁻¹ i j := fun _ _ => rfl
    have hQQinv : Q * Qinv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hQ00, hQi00, hQ0s, hQis0]
      · simp [hQ00, hQi0s, hQ0s, hQiss, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
      · simp [hQs0, hQi00, hQss, hQis0, Matrix.one_apply, Fin.succ_ne_zero i']
      · simp only [hQs0, hQi0s, hQss, hQiss, mul_zero, zero_add]
        have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv U' hU'unit) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h
    have hQinvQ : Qinv * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hQ00, hQi00, hQi0s, hQs0]
      · simp [hQi00, hQ0s, hQi0s, hQss, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
      · simp [hQis0, hQ00, hQiss, hQs0, Matrix.one_apply, Fin.succ_ne_zero i']
      · simp only [hQis0, hQ0s, hQiss, hQss, mul_zero, zero_add]
        have h := congr_fun (congr_fun (Matrix.nonsing_inv_mul U' hU'unit) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h
    have hQunit : IsUnit Q.det :=
      isUnit_iff_exists_inv.mpr ⟨Qinv.det, by rw [← Matrix.det_mul, hQQinv, Matrix.det_one]⟩
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Qinv * M₁ * Q
    have hBtri : B.IsUpperTriangular := by
      intro i j hij
      have hij' : j < i := hij
      revert hij'
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hij'; exact absurd hij' (Fin.not_lt_zero j)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          change (Qinv * M₁ * Q) i'.succ 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [hQ00, hQs0, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [hQis0, zero_mul, zero_add]
          apply Finset.sum_eq_zero
          intro k _
          rw [hM₁_col0 k.succ]; simp
        · intro hij'
          have hij'' : j' < i' := Fin.succ_lt_succ_iff.mp hij'
          have hsub : B i'.succ j'.succ = B' i' j' := by
            have h1 : B i'.succ j'.succ = (U'⁻¹ * M' * U') i' j' := by
              change (Qinv * M₁ * Q) i'.succ j'.succ = (U'⁻¹ * M' * U') i' j'
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hQ0s, hQss, mul_zero, zero_add]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hQis0, hQiss, zero_mul, zero_add]
              rfl
            rw [h1, hM'eq]
            have h2 : U'⁻¹ * (U' * B' * U'⁻¹) * U' = B' := by
              calc U'⁻¹ * (U' * B' * U'⁻¹) * U'
                  = (U'⁻¹ * U') * B' * (U'⁻¹ * U') := by simp [Matrix.mul_assoc]
                _ = B' := by rw [Matrix.nonsing_inv_mul U' hU'unit, Matrix.one_mul, Matrix.mul_one]
            rw [h2]
          rw [hsub, hB'tri hij'']
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := P * Q
    have hUunit : IsUnit U.det := by
      rw [Matrix.det_mul]; exact hPunit.mul hQunit
    have hUinv : U⁻¹ = Qinv * Pinv := by
      have hmul : (Qinv * Pinv) * U = 1 := by
        calc Qinv * Pinv * (P * Q) = Qinv * (Pinv * P) * Q := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hPinvP, Matrix.mul_one, hQinvQ]
      rw [← Matrix.one_mul U⁻¹, ← hmul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv U hUunit, Matrix.mul_one]
    refine ⟨U, B, hUunit, hBtri, ?_⟩
    rw [hUinv]
    calc M = (P * Pinv) * M * (P * Pinv) := by rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
      _ = P * M₁ * Pinv := by simp [M₁, Matrix.mul_assoc]
      _ = P * ((Q * Qinv) * M₁ * (Q * Qinv)) * Pinv := by rw [hQQinv, Matrix.one_mul, Matrix.mul_one]
      _ = U * B * (Qinv * Pinv) := by simp [U, B, Matrix.mul_assoc]

/-! ### Part B: Vandermonde eigenvalue lemma -/

lemma trace_pow_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) (k : ℕ) :
    Matrix.trace (M ^ k) = ∑ i : Fin n, (B i i) ^ k := by
  have hpow : M ^ k = U * B ^ k * U⁻¹ := by
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv U hU]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hM]
      calc U * B ^ k * U⁻¹ * (U * B * U⁻¹)
          = U * B ^ k * (U⁻¹ * U) * B * U⁻¹ := by simp [Matrix.mul_assoc]
        _ = U * (B ^ k * B) * U⁻¹ := by
            rw [Matrix.nonsing_inv_mul U hU]; simp [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun i _ => (isUpperTriangular_pow hB k).2 i

lemma trace_aeval_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) (p : ℂ[X]) :
    Matrix.trace (Polynomial.aeval M p) = ∑ i : Fin n, p.eval (B i i) := by
  have haeval : Polynomial.aeval M p = U * Polynomial.aeval B p * U⁻¹ := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
    | monomial k a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul]
      have hpow : M ^ k = U * B ^ k * U⁻¹ := by
        induction k with
        | zero => simp [Matrix.mul_nonsing_inv U hU]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, hM]
          calc U * B ^ k * U⁻¹ * (U * B * U⁻¹)
              = U * B ^ k * (U⁻¹ * U) * B * U⁻¹ := by simp [Matrix.mul_assoc]
            _ = U * (B ^ k * B) * U⁻¹ := by
                rw [Matrix.nonsing_inv_mul U hU]; simp [Matrix.mul_assoc]
      rw [hpow]
  rw [haeval, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun i _ => (isUpperTriangular_aeval hB p).2 i

lemma charpoly_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) :
    M.charpoly = ∏ i : Fin n, (X - C (B i i)) := by
  have h1 : M.charpoly = B.charpoly := by
    rw [hM, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul U hU, Matrix.mul_one]
  rw [h1, Matrix.charpoly_of_isUpperTriangular B hB]

lemma det_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) :
    M.det = ∏ i : Fin n, B i i := by
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
  have hcancel : U.det * B.det * (Ring.inverse U.det) = B.det := by
    obtain ⟨u, hu⟩ := hU
    rw [← hu, Ring.inverse_unit]
    calc (u : ℂ) * B.det * (u⁻¹ : ℂˣ) = B.det * ((u : ℂ) * (u⁻¹ : ℂˣ)) := by ring
      _ = B.det := by simp
  rw [hcancel, Matrix.det_of_isUpperTriangular hB]

/-- Vandermonde lemma: if a multiset `S` of nonzero complex numbers satisfies
`∑_{λ ∈ S} λ^k = q` for all `k ≥ 1`, then `S = Multiset.replicate q 1`. -/
theorem multiset_eq_replicate_one_of_sum_pow_eq (S : Multiset ℂ) (h0 : (0 : ℂ) ∉ S) (q : ℕ)
    (hsum : ∀ k : ℕ, 1 ≤ k → (S.map (· ^ k)).sum = (q : ℂ)) :
    S = Multiset.replicate q 1 := by
  classical
  let F : Finset ℂ := insert 1 S.toFinset
  have hF0 : ∀ x ∈ F, x ≠ 0 := by
    intro x hx
    simp only [F, Finset.mem_insert, Multiset.mem_toFinset] at hx
    rcases hx with rfl | hx
    · exact one_ne_zero
    · intro h; subst h; exact h0 hx
  let e : Fin F.card ≃ { x // x ∈ F } := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let f : Fin F.card → ℂ := fun j => (e j).1
  have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  let w : Fin F.card → ℂ := fun j =>
    ((S.count (f j) : ℂ) - if f j = 1 then (q : ℂ) else 0) * f j
  have hw0 : ∀ i : Fin F.card, ∑ j : Fin F.card, w j * f j ^ (i : ℕ) = 0 := by
    intro i
    have hpow_eq : ∑ j : Fin F.card, ((S.count (f j) : ℂ) * f j ^ ((i : ℕ) + 1)) = (q : ℂ) := by
      have h1 : ∑ x ∈ F, (S.count x : ℂ) * x ^ ((i : ℕ) + 1) = (S.map (· ^ ((i : ℕ) + 1))).sum := by
        have hms : ∀ (M : Multiset ℂ) (g : ℂ → ℂ),
            (M.map g).sum = ∑ x ∈ M.toFinset, (M.count x : ℂ) * g x := by
          intro M g
          induction M using Multiset.induction with
          | empty => simp
          | cons a s ih =>
            rw [Multiset.map_cons, Multiset.sum_cons, ih]
            by_cases ha : a ∈ s
            · have htf : (a ::ₘ s).toFinset = s.toFinset := by
                ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
                exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
              rw [htf]
              have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℂ) * g x =
                  ∑ x ∈ s.toFinset.erase a, (s.count x : ℂ) * g x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
              rw [hrest, Multiset.count_cons_self]
              push_cast; ring
            · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
                ext x; simp [Multiset.mem_toFinset, Multiset.mem_cons]
              rw [htf, Finset.sum_insert (by simpa [Multiset.mem_toFinset] using ha)]
              have hrest : ∑ x ∈ s.toFinset, ((a ::ₘ s).count x : ℂ) * g x =
                  ∑ x ∈ s.toFinset, (s.count x : ℂ) * g x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hne : x ≠ a := fun he => ha (he ▸ Multiset.mem_toFinset.mp hx)
                rw [Multiset.count_cons_of_ne hne]
              rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
              simp
        rw [hms S (· ^ ((i : ℕ) + 1))]
        have hsub : S.toFinset ⊆ F := Finset.subset_insert 1 S.toFinset
        symm
        rw [Finset.sum_subset hsub]
        intro x _ hx
        have : S.count x = 0 := Multiset.count_eq_zero.mpr (by simpa using hx)
        simp [this]
      have h2 : ∑ j : Fin F.card, (S.count (f j) : ℂ) * f j ^ ((i : ℕ) + 1) =
          ∑ x ∈ F, (S.count x : ℂ) * x ^ ((i : ℕ) + 1) := by
        rw [← Finset.sum_coe_sort F]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h2, h1, hsum ((i : ℕ) + 1) (Nat.succ_pos _)]
    have hone_eq : ∑ j : Fin F.card, (if f j = 1 then (q : ℂ) else 0) * f j ^ ((i : ℕ) + 1) = (q : ℂ) := by
      have h2 : ∑ j : Fin F.card, (if f j = 1 then (q : ℂ) else 0) * f j ^ ((i : ℕ) + 1) =
          ∑ x ∈ F, (if x = 1 then (q : ℂ) else 0) * x ^ ((i : ℕ) + 1) := by
        rw [← Finset.sum_coe_sort F]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h2, Finset.sum_eq_single (1 : ℂ)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h1; exact absurd (Finset.mem_insert_self 1 S.toFinset) h1
    calc ∑ j : Fin F.card, w j * f j ^ (i : ℕ)
        = ∑ j : Fin F.card, ((S.count (f j) : ℂ) * f j ^ ((i : ℕ) + 1) -
            (if f j = 1 then (q : ℂ) else 0) * f j ^ ((i : ℕ) + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [w]; rw [pow_succ]; ring
      _ = (q : ℂ) - (q : ℂ) := by rw [Finset.sum_sub_distrib, hpow_eq, hone_eq]
      _ = 0 := sub_self _
  have hw_eq : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hw0
  ext x
  by_cases hxF : x ∈ F
  · let j : Fin F.card := e.symm ⟨x, hxF⟩
    have hfj : f j = x := by simp [f, j]
    have hj := congr_fun hw_eq j
    dsimp [w] at hj
    rw [hfj] at hj
    have hdiff : (S.count x : ℂ) - (if x = 1 then (q : ℂ) else 0) = 0 :=
      (mul_eq_zero.mp hj).resolve_right (hF0 x hxF)
    have hce : (S.count x : ℂ) = if x = 1 then (q : ℂ) else 0 := sub_eq_zero.mp hdiff
    by_cases hx1 : x = 1
    · subst hx1
      simp only [↓reduceIte] at hce
      have hnat : S.count 1 = q := by exact_mod_cast hce
      simp [hnat]
    · simp only [hx1, ↓reduceIte] at hce
      have hnat : S.count x = 0 := by exact_mod_cast hce
      simp [hnat, Multiset.count_replicate, Ne.symm hx1]
  · have hxS : x ∉ S := fun h => hxF (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))
    have hx1 : x ≠ 1 := fun h => hxF (h ▸ Finset.mem_insert_self 1 S.toFinset)
    simp [Multiset.count_eq_zero.mpr hxS, Multiset.count_replicate, Ne.symm hx1]

/-! ### Part C: Polynomial spectral projection and `r ≥ 4` for division-ring trace representations -/

/-- Matrix `M` mapped from `ℚ` to `ℂ`. -/
noncomputable abbrev matQtoC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (algebraMap ℚ ℂ)

lemma matQtoC_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    matQtoC (A * B) = matQtoC A * matQtoC B :=
  Matrix.map_mul

lemma matQtoC_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    matQtoC (A ^ k) = (matQtoC A) ^ k := by
  induction k with
  | zero => simp [matQtoC]
  | succ k ih => rw [pow_succ, pow_succ, matQtoC_mul, ih]

lemma matQtoC_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (matQtoC A) = algebraMap ℚ ℂ (Matrix.trace A) := by
  simp [matQtoC, Matrix.trace, Matrix.diag]

lemma matQtoC_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    (matQtoC A).det = algebraMap ℚ ℂ A.det :=
  (RingHom.map_det (algebraMap ℚ ℂ) A).symm

lemma matQtoC_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (p : ℚ[X]) :
    matQtoC (Polynomial.aeval A p) = Polynomial.aeval (matQtoC A) (p.map (algebraMap ℚ ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.map_add, map_add, ← ihp, ← ihq]
    ext i j; simp [matQtoC]
  | monomial k a =>
    ext i j
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, matQtoC,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    congr 1
    simpa [matQtoC] using congr_fun (congr_fun (matQtoC_pow A k) i) j

/-- Core division-ring dimension bound: if `D` is a 4-dimensional division algebra over `ℚ`,
`P : D →ₗ[ℚ] M_d(ℚ)` has `P 1` with nonzero complex eigenvalues equal to `r` copies of `1` (`r ≥ 1`),
and `Tr (P x₁ ⋯ P x_m) = r` whenever `x₁ ⋯ x_m = 1` (`m ≥ 1`), then `4 ≤ r`. -/
theorem four_le_of_divRing_trace_rep {D : Type*} [DivisionRing D] [Algebra ℚ D]
    (hfinD : Module.finrank ℚ D = 4) {d r : ℕ} (hr : 1 ≤ r)
    (P : D →ₗ[ℚ] Matrix (Fin d) (Fin d) ℚ)
    (hP1_eigs : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((P 1) ^ k) = (r : ℚ))
    (hP_prod : ∀ xs : List D, xs ≠ [] → xs.prod = 1 → Matrix.trace (xs.map P).prod = (r : ℚ)) :
    4 ≤ r := by
  classical
  -- Step 1: Upper-triangularize P 1 over ℂ and apply Vandermonde
  obtain ⟨U, B, hU, hB, hP1_eq⟩ := exists_upperTriangular_conj (matQtoC (P 1))
  let diagM : Multiset ℂ := (Finset.univ : Finset (Fin d)).val.map (fun i => B i i)
  let nzM : Multiset ℂ := diagM.filter (· ≠ 0)
  have hnz_sum : ∀ k : ℕ, 1 ≤ k → (nzM.map (· ^ k)).sum = (r : ℂ) := by
    intro k hk
    have htr : Matrix.trace ((matQtoC (P 1)) ^ k) = (r : ℂ) := by
      rw [← matQtoC_pow, matQtoC_trace, hP1_eigs k hk]; simp
    rw [trace_pow_of_upperTriangular_conj hU hB hP1_eq k] at htr
    rw [← htr]
    have hdiag : ∑ i : Fin d, (B i i) ^ k = (diagM.map (· ^ k)).sum := by
      dsimp only [diagM]; rw [Multiset.map_map]; rfl
    rw [hdiag]
    have hsplit : diagM = nzM + diagM.filter (· = 0) := by
      simpa [nzM] using (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) diagM).symm
    conv_rhs => rw [hsplit]
    rw [Multiset.map_add, Multiset.sum_add]
    have hzero : ((diagM.filter (· = 0)).map (· ^ k)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hy0 : y = 0 := (Multiset.mem_filter.mp hy).2
      rw [hy0, zero_pow (by omega)]
    rw [hzero, add_zero]
  have hnz_eq : nzM = Multiset.replicate r 1 :=
    multiset_eq_replicate_one_of_sum_pow_eq nzM (by simp [nzM]) r hnz_sum
  have hdiag_vals : ∀ i : Fin d, B i i = 0 ∨ B i i = 1 := by
    intro i
    by_cases h0 : B i i = 0
    · exact Or.inl h0
    · right
      have hmem : B i i ∈ nzM :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, h0⟩
      rw [hnz_eq] at hmem
      exact Multiset.eq_of_mem_replicate hmem
  have hr_le_d : r ≤ d := by
    have h1 : nzM.card ≤ diagM.card := Multiset.card_le_card (Multiset.filter_le _ _)
    simpa [hnz_eq, diagM] using h1
  have hd_pos : 1 ≤ d := le_trans hr hr_le_d
  -- Step 2: Characteristic polynomial of P 1 over ℚ divides X^d * (X - 1)^d, so (P 1)^d * (P 1 - 1)^d = 0
  have hchar_dvd : (P 1).charpoly ∣ X ^ d * (X - 1) ^ d := by
    -- Show equality over ℂ first, then pull back via injective map
    let n0 : ℕ := (Finset.univ.filter (fun i : Fin d => B i i = 0)).card
    let n1 : ℕ := (Finset.univ.filter (fun i : Fin d => B i i = 1)).card
    have hn0_le : n0 ≤ d := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => B i i = 0)
      simpa using this
    have hn1_le : n1 ≤ d := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => B i i = 1)
      simpa using this
    have hcharC : (matQtoC (P 1)).charpoly = X ^ n0 * (X - 1) ^ n1 := by
      rw [charpoly_of_upperTriangular_conj hU hB hP1_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => B i i = 0)]
      have hleft : ∏ i ∈ Finset.univ.filter (fun i : Fin d => B i i = 0), (X - C (B i i)) = X ^ n0 := by
        calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => B i i = 0), (X - C (B i i))
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => B i i = 0), X := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2]; simp
          _ = X ^ n0 := by simp [n0]
      have hright : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ B i i = 0), (X - C (B i i)) = (X - 1) ^ n1 := by
        have hflt : Finset.univ.filter (fun i : Fin d => ¬ B i i = 0) =
            Finset.univ.filter (fun i : Fin d => B i i = 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hdiag_vals i with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hflt]
        calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => B i i = 1), (X - C (B i i))
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => B i i = 1), (X - 1) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2]; simp
          _ = (X - 1) ^ n1 := by simp [n1]
      rw [hleft, hright]
    have hcharQ : (P 1).charpoly = X ^ n0 * (X - 1) ^ n1 := by
      apply Polynomial.map_injective (algebraMap ℚ ℂ) (RingHom.injective _)
      rw [← Matrix.charpoly_map, hcharC]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    rw [hcharQ]
    exact mul_dvd_mul (pow_dvd_pow X hn0_le) (pow_dvd_pow (X - 1) hn1_le)
  have hnil : Polynomial.aeval (P 1) (X ^ d * (X - 1) ^ d : ℚ[X]) = 0 := by
    obtain ⟨q, hq⟩ := hchar_dvd
    rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  -- Step 3: Polynomial spectral projection E = aeval (P 1) f
  have hcop : IsCoprime (X ^ d : ℚ[X]) ((X - 1) ^ d) := by
    have h1 : IsCoprime (X : ℚ[X]) (X - 1) := ⟨1, -1, by ring⟩
    exact h1.pow
  obtain ⟨u, v, huv⟩ := hcop
  let f : ℚ[X] := u * X ^ d
  have hf0 : f.eval 0 = 0 := by
    simp [f, zero_pow (by omega : d ≠ 0)]
  have hf1 : f.eval 1 = 1 := by
    have h := congr_arg (Polynomial.eval 1) huv
    simp [zero_pow (by omega : d ≠ 0)] at h
    simpa [f] using h
  have h1subf : (1 : ℚ[X]) - f = v * (X - 1) ^ d := by
    dsimp [f]; linear_combination -huv
  let E : Matrix (Fin d) (Fin d) ℚ := Polynomial.aeval (P 1) f
  have hE_idem : E * E = E := by
    have h0 : E * (1 - E) = 0 := by
      calc E * (1 - E)
          = Polynomial.aeval (P 1) (f * ((1 : ℚ[X]) - f)) := by simp [E]
        _ = Polynomial.aeval (P 1) ((u * v) * (X ^ d * (X - 1) ^ d : ℚ[X])) := by
              rw [h1subf]; dsimp [f]; congr 1; ring
        _ = Polynomial.aeval (P 1) (u * v) * Polynomial.aeval (P 1) (X ^ d * (X - 1) ^ d : ℚ[X]) := by
              rw [map_mul]
        _ = 0 := by rw [hnil, mul_zero]
    rw [mul_sub, mul_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have hE_trace : Matrix.trace E = (r : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    rw [← matQtoC_trace]
    dsimp [E]
    rw [matQtoC_aeval, trace_aeval_of_upperTriangular_conj hU hB hP1_eq]
    have hev : ∀ i : Fin d, (f.map (algebraMap ℚ ℂ)).eval (B i i) = if B i i = 1 then 1 else 0 := by
      intro i
      rcases hdiag_vals i with h0 | h1
      · rw [h0]; simp only [zero_ne_one, ↓reduceIte]
        have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℂ) (p := f) (x := (0 : ℚ))
        simpa [hf0] using h
      · rw [h1]; simp only [↓reduceIte]
        have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℂ) (p := f) (x := (1 : ℚ))
        simpa [hf1] using h
    simp_rw [hev]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin d => B i i = 1)).card = r := by
      have h1 : (Finset.univ.filter (fun i : Fin d => B i i = 1)).card = nzM.card := by
        have hflt : Finset.univ.filter (fun i : Fin d => B i i = 1) =
            Finset.univ.filter (fun i : Fin d => B i i ≠ 0) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hdiag_vals i with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hflt]
        have hnz_eq' : nzM = (Finset.univ.val.filter (fun i : Fin d => B i i ≠ 0)).map (fun i => B i i) := by
          dsimp only [nzM, diagM]
          rw [Multiset.filter_map]
          rfl
        rw [hnz_eq', Multiset.card_map]
        rfl
      rw [h1, hnz_eq, Multiset.card_replicate]
    rw [hcard]; simp
  -- Step 4: Inserting E into trace products does not change trace
  have hinsert : ∀ n : ℕ, ∀ l : List (Option D),
      l.count none = n →
      (l.filterMap id) ≠ [] →
      (l.filterMap id).prod = 1 →
      Matrix.trace (l.map (Option.elim' E P)).prod = (r : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro l hcnt hne hprod
      have hmap : ∀ l : List (Option D), l.count none = 0 →
          l.map (Option.elim' E P) = (l.filterMap id).map P := by
        intro l hcnt
        induction l with
        | nil => rfl
        | cons a tl ih =>
          cases a with
          | none => simp at hcnt
          | some x =>
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hcnt
            simp [ih hcnt]
      rw [hmap l hcnt]
      exact hP_prod _ hne hprod
    | succ n ih =>
      intro l hcnt hne hprod
      have hmem : none ∈ l := List.count_pos_iff.mp (by omega)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hcnt12 : (l₁ ++ l₂).count none = n := by
        simp only [List.count_append, List.count_cons_self] at hcnt ⊢
        omega
      -- Expand E = ∑ k ∈ f.support, (f.coeff k) • (P 1)^k
      have hE_sum : E = ∑ k ∈ f.support, f.coeff k • (P 1) ^ k := by
        dsimp [E]
        conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
      have hprod_split :
          ((l₁ ++ none :: l₂).map (Option.elim' E P)).prod =
            ∑ k ∈ f.support, f.coeff k •
              ((l₁ ++ List.replicate k (some (1 : D)) ++ l₂).map (Option.elim' E P)).prod := by
        simp only [List.map_append, List.map_cons, Option.elim'_none, List.prod_append,
          List.prod_cons, hE_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [List.map_replicate, Option.elim'_some, List.prod_replicate, Matrix.mul_assoc]
      rw [hprod_split, Matrix.trace_sum]
      have hterm : ∀ k ∈ f.support,
          Matrix.trace (f.coeff k • ((l₁ ++ List.replicate k (some (1 : D)) ++ l₂).map (Option.elim' E P)).prod) =
            f.coeff k * (r : ℚ) := by
        intro k _
        rw [Matrix.trace_smul, smul_eq_mul]
        congr 1
        apply ih
        · simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
            add_zero]
          simpa [List.count_append] using hcnt12
        · intro hemp
          apply hne
          simp only [List.filterMap_append, List.filterMap_cons_none, List.append_eq_nil_iff] at hemp ⊢
          exact ⟨hemp.1.1, hemp.2⟩
        · simp only [List.filterMap_append, List.filterMap_cons_none, List.prod_append] at hprod ⊢
          have hrep : (List.replicate k (some (1 : D))).filterMap id = List.replicate k (1 : D) := by
            induction k with
            | zero => rfl
            | succ m ihm => simp [List.replicate_succ, ihm]
          rw [hrep, List.prod_replicate, one_pow, mul_one]
          exact hprod
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_f : ∑ k ∈ f.support, f.coeff k = 1 := by
        rw [← hf1, Polynomial.eval_eq_sum, Polynomial.sum_def]
        simp
      rw [hsum_f, one_mul]
  -- Step 5: Restrict E * P x * E to W = range E.mulVecLin
  let W : Submodule ℚ (Fin d → ℚ) := LinearMap.range E.mulVecLin
  let K : Submodule ℚ (Fin d → ℚ) := LinearMap.ker E.mulVecLin
  have hcompl : IsCompl W K := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot, W, K, LinearMap.mem_range,
        LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨⟨u, rfl⟩, hEv⟩
        rw [Matrix.mulVec_mulVec, hE_idem] at hEv
        exact hEv
      · rintro rfl; exact ⟨⟨0, by simp⟩, by simp⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨E.mulVec v, ⟨v, rfl⟩, v - E.mulVec v, ?_, by abel⟩
      simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hE_idem, sub_self]
  let r' : ℕ := Module.finrank ℚ W
  let s' : ℕ := Module.finrank ℚ K
  let bW : Module.Basis (Fin r') ℚ W := Module.finBasisOfFinrankEq ℚ W rfl
  let bK : Module.Basis (Fin s') ℚ K := Module.finBasisOfFinrankEq ℚ K rfl
  let eWK : (W × K) ≃ₗ[ℚ] (Fin d → ℚ) := Submodule.prodEquivOfIsCompl W K hcompl
  let b : Module.Basis (Fin r' ⊕ Fin s') ℚ (Fin d → ℚ) := (bW.prod bK).map eWK
  have hb_inl : ∀ i : Fin r', E.mulVec (b (Sum.inl i)) = b (Sum.inl i) := by
    intro i
    have hmem : b (Sum.inl i) ∈ W := by
      have h1 : b (Sum.inl i) = eWK (bW i, 0) := by simp [b]
      rw [h1]
      change (bW i : Fin d → ℚ) + (0 : Fin d → ℚ) ∈ W
      rw [add_zero]; exact (bW i).2
    rcases hmem with ⟨u, hu⟩
    rw [← hu]
    change E.mulVec (E.mulVec u) = E.mulVec u
    rw [Matrix.mulVec_mulVec, hE_idem]
  have hb_inr : ∀ j : Fin s', E.mulVec (b (Sum.inr j)) = 0 := by
    intro j
    have hmem : b (Sum.inr j) ∈ K := by
      have h1 : b (Sum.inr j) = eWK (0, bK j) := by simp [b]
      rw [h1]
      change (0 : Fin d → ℚ) + (bK j : Fin d → ℚ) ∈ K
      rw [zero_add]; exact (bK j).2
    simpa [K] using hmem
  have hrep_inW : ∀ v ∈ W, ∀ j : Fin s', b.repr v (Sum.inr j) = 0 := by
    intro v hv j
    have hv' : v = eWK (⟨v, hv⟩, 0) := by
      change v = v + 0; simp
    rw [hv']
    have hmap : b.repr (eWK (⟨v, hv⟩, 0)) = (bW.prod bK).repr (⟨v, hv⟩, 0) := by
      simp [b]
    rw [hmap]; simp
  let blockTL : Matrix (Fin d) (Fin d) ℚ →ₗ[ℚ] Matrix (Fin r') (Fin r') ℚ :=
    { toFun := fun T i j => LinearMap.toMatrix b b T.mulVecLin (Sum.inl i) (Sum.inl j)
      map_add' := fun T₁ T₂ => by
        ext i j
        change LinearMap.toMatrix b b (T₁ + T₂).mulVecLin (Sum.inl i) (Sum.inl j) =
          LinearMap.toMatrix b b T₁.mulVecLin (Sum.inl i) (Sum.inl j) +
          LinearMap.toMatrix b b T₂.mulVecLin (Sum.inl i) (Sum.inl j)
        simp [LinearMap.toMatrix_apply, Matrix.add_mulVec]
      map_smul' := fun q T => by
        ext i j
        change LinearMap.toMatrix b b (q • T).mulVecLin (Sum.inl i) (Sum.inl j) =
          q * LinearMap.toMatrix b b T.mulVecLin (Sum.inl i) (Sum.inl j)
        simp [LinearMap.toMatrix_apply, Matrix.smul_mulVec] }
  have hblock_zero_col : ∀ T : Matrix (Fin d) (Fin d) ℚ, T * E = T →
      ∀ k : Fin r' ⊕ Fin s', ∀ j : Fin s',
        LinearMap.toMatrix b b T.mulVecLin k (Sum.inr j) = 0 := by
    intro T hTE k j
    rw [LinearMap.toMatrix_apply]
    have hv : T.mulVec (b (Sum.inr j)) = 0 := by
      rw [← hTE, ← Matrix.mulVec_mulVec, hb_inr j, Matrix.mulVec_zero]
    simp [hv]
  have hblock_zero_row : ∀ T : Matrix (Fin d) (Fin d) ℚ, E * T = T →
      ∀ j : Fin s', ∀ k : Fin r' ⊕ Fin s',
        LinearMap.toMatrix b b T.mulVecLin (Sum.inr j) k = 0 := by
    intro T hET j k
    rw [LinearMap.toMatrix_apply]
    apply hrep_inW _ _ j
    refine ⟨T.mulVec (b k), ?_⟩
    simp [Matrix.mulVec_mulVec, hET]
  have hblock_mul : ∀ T₁ T₂ : Matrix (Fin d) (Fin d) ℚ,
      E * T₁ = T₁ → T₁ * E = T₁ → E * T₂ = T₂ → T₂ * E = T₂ →
      blockTL (T₁ * T₂) = blockTL T₁ * blockTL T₂ := by
    intro T₁ T₂ hET₁ hT₁E hET₂ hT₂E
    ext i j
    have hcomp : LinearMap.toMatrix b b (T₁ * T₂).mulVecLin =
        LinearMap.toMatrix b b T₁.mulVecLin * LinearMap.toMatrix b b T₂.mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.toMatrix_comp b b b]
    change LinearMap.toMatrix b b (T₁ * T₂).mulVecLin (Sum.inl i) (Sum.inl j) = _
    rw [hcomp, Matrix.mul_apply, Fintype.sum_sum_type]
    have hright : ∑ k : Fin s',
        LinearMap.toMatrix b b T₁.mulVecLin (Sum.inl i) (Sum.inr k) *
        LinearMap.toMatrix b b T₂.mulVecLin (Sum.inr k) (Sum.inl j) = 0 := by
      apply Finset.sum_eq_zero
      intro k _; rw [hblock_zero_col T₁ hT₁E, zero_mul]
    rw [hright, add_zero]
    rfl
  have hblock_trace : ∀ T : Matrix (Fin d) (Fin d) ℚ, E * T = T →
      Matrix.trace (blockTL T) = Matrix.trace T := by
    intro T hET
    have htr : Matrix.trace (LinearMap.toMatrix b b T.mulVecLin) = Matrix.trace T := by
      let stdQ := Pi.basisFun ℚ (Fin d)
      have hstd : LinearMap.toMatrix stdQ stdQ T.mulVecLin = T := by
        ext i j; simp [stdQ, LinearMap.toMatrix_apply, Matrix.mulVec_single]
      rw [← LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace ℚ stdQ, hstd]
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have hright : ∑ j : Fin s', LinearMap.toMatrix b b T.mulVecLin (Sum.inr j) (Sum.inr j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _; exact hblock_zero_row T hET j (Sum.inr j)
    rw [hright, add_zero]
    rfl
  have hblock_E : blockTL E = 1 := by
    ext i j
    change LinearMap.toMatrix b b E.mulVecLin (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin r') (Fin r') ℚ) i j
    rw [LinearMap.toMatrix_apply]
    simp only [Matrix.mulVecLin_apply, hb_inl j, Module.Basis.repr_self, Finsupp.single_apply,
      Sum.inl.injEq, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hr'_eq : r' = r := by
    have h1 : Matrix.trace (blockTL E) = Matrix.trace E := hblock_trace E hE_idem
    rw [hblock_E, Matrix.trace_one, Fintype.card_fin, hE_trace] at h1
    exact_mod_cast h1
  -- Step 6: Define P_E(x) = blockTL (E * P x * E) and prove P_E(x) is invertible for x ≠ 0
  let PE : D →ₗ[ℚ] Matrix (Fin r') (Fin r') ℚ :=
    { toFun := fun x => blockTL (E * P x * E)
      map_add' := fun x y => by
        rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun q x => by
        simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hE_sand_L : ∀ x : D, E * (E * P x * E) = E * P x * E := fun x => by
    simp [← Matrix.mul_assoc, hE_idem]
  have hE_sand_R : ∀ x : D, (E * P x * E) * E = E * P x * E := fun x => by
    simp [Matrix.mul_assoc, hE_idem]
  have hPE_inv : ∀ x : D, x ≠ 0 → (PE x).det ≠ 0 := by
    intro x hx
    let A : Matrix (Fin d) (Fin d) ℚ := (E * P x * E) * (E * P x⁻¹ * E)
    have hEA : E * A = A := by simp [A, ← Matrix.mul_assoc, hE_idem]
    have hAE : A * E = A := by simp [A, Matrix.mul_assoc, hE_idem]
    have hblockA : blockTL A = PE x * PE x⁻¹ :=
      hblock_mul _ _ (hE_sand_L x) (hE_sand_R x) (hE_sand_L x⁻¹) (hE_sand_R x⁻¹)
    have htr_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((PE x * PE x⁻¹) ^ k) = (r' : ℚ) := by
      intro k hk
      have hpow_block : ∀ m : ℕ, 1 ≤ m → blockTL (A ^ m) = (PE x * PE x⁻¹) ^ m ∧ E * A ^ m = A ^ m ∧ A ^ m * E = A ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simpa using ⟨hblockA, hEA, hAE⟩
          | succ m' =>
            obtain ⟨hb, hL, hR⟩ := ihm (Nat.succ_pos _)
            refine ⟨?_, ?_, ?_⟩
            · rw [pow_succ A (m' + 1), pow_succ (PE x * PE x⁻¹) (m' + 1),
                  hblock_mul _ _ hL hR hEA hAE, hb, hblockA]
            · rw [pow_succ A (m' + 1), ← Matrix.mul_assoc, hL]
            · rw [pow_succ A (m' + 1), Matrix.mul_assoc, hAE]
      obtain ⟨hb, hL, _⟩ := hpow_block k hk
      rw [← hb, hblock_trace _ hL, hr'_eq]
      -- Express A^k as list product with none's and some's
      let pairL : List (Option D) := [none, some x, none, some x⁻¹, none]
      let fullL : List (Option D) := (List.replicate k pairL).flatten
      have hfull_prod : (fullL.map (Option.elim' E P)).prod = A ^ k := by
        have hpair : (pairL.map (Option.elim' E P)).prod = A := by
          simp only [pairL, A, List.map_cons, List.map_nil, Option.elim'_none, Option.elim'_some,
            List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
          have hEE : E * (E * (P x⁻¹ * E)) = E * (P x⁻¹ * E) := by
            rw [← Matrix.mul_assoc, hE_idem]
          rw [hEE]
        dsimp only [fullL]
        rw [List.map_flatten, List.prod_flatten, List.map_map]
        have hrep : (List.replicate k pairL).map (List.prod ∘ List.map (Option.elim' E P)) =
            List.replicate k A := by
          rw [List.map_replicate]; simp [hpair]
        rw [hrep, List.prod_replicate]
      rw [← hfull_prod]
      apply hinsert (fullL.count none) fullL rfl
      · intro hemp
        cases k with
        | zero => omega
        | succ k' =>
          simp [fullL, pairL, List.replicate_succ] at hemp
      · dsimp [fullL]
        have hflt : (List.replicate k pairL).flatten.filterMap id =
            (List.replicate k [x, x⁻¹]).flatten := by
          induction k with
          | zero => rfl
          | succ m ihm =>
            simp [List.replicate_succ, pairL, ihm]
        rw [hflt, List.prod_flatten, List.map_replicate, List.prod_replicate]
        simp [mul_inv_cancel₀ hx]
    -- Apply Vandermonde to (PE x * PE x⁻¹) over ℂ: all r' eigenvalues are 1, so det = 1
    obtain ⟨U2, B2, hU2, hB2, hM2⟩ := exists_upperTriangular_conj (matQtoC (PE x * PE x⁻¹))
    let d2 : Multiset ℂ := (Finset.univ : Finset (Fin r')).val.map (fun i => B2 i i)
    let nz2 : Multiset ℂ := d2.filter (· ≠ 0)
    have hnz2_sum : ∀ k : ℕ, 1 ≤ k → (nz2.map (· ^ k)).sum = (r' : ℂ) := by
      intro k hk
      have htr : Matrix.trace ((matQtoC (PE x * PE x⁻¹)) ^ k) = (r' : ℂ) := by
        rw [← matQtoC_pow, matQtoC_trace, htr_pow k hk]; simp
      rw [trace_pow_of_upperTriangular_conj hU2 hB2 hM2 k] at htr
      rw [← htr]
      have hdiag : ∑ i : Fin r', (B2 i i) ^ k = (d2.map (· ^ k)).sum := by
        dsimp only [d2]; rw [Multiset.map_map]; rfl
      rw [hdiag]
      have hsplit : d2 = nz2 + d2.filter (· = 0) := by
        simpa [nz2] using (Multiset.filter_add_not (fun z : ℂ => z ≠ 0) d2).symm
      conv_rhs => rw [hsplit]
      rw [Multiset.map_add, Multiset.sum_add]
      have hzero : ((d2.filter (· = 0)).map (· ^ k)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro z hz
        rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
        rw [(Multiset.mem_filter.mp hy).2, zero_pow (by omega)]
      rw [hzero, add_zero]
    have hnz2_eq : nz2 = Multiset.replicate r' 1 :=
      multiset_eq_replicate_one_of_sum_pow_eq nz2 (by simp [nz2]) r' hnz2_sum
    have hall_one : ∀ i : Fin r', B2 i i = 1 := by
      have hcard : nz2.card = d2.card := by simp [hnz2_eq, d2]
      have hsub : nz2 ≤ d2 := Multiset.filter_le _ _
      have heq_all : nz2 = d2 := Multiset.eq_of_le_of_card_le hsub (le_of_eq hcard.symm)
      intro i
      have hmem : B2 i i ∈ Multiset.replicate r' 1 := by
        rw [← hnz2_eq, heq_all]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact Multiset.eq_of_mem_replicate hmem
    have hdetC : (matQtoC (PE x * PE x⁻¹)).det = 1 := by
      rw [det_of_upperTriangular_conj hU2 hB2 hM2]
      simp [hall_one]
    have hdetQ : (PE x * PE x⁻¹).det = 1 := by
      apply (algebraMap ℚ ℂ).injective
      rw [← matQtoC_det, hdetC, map_one]
    rw [Matrix.det_mul] at hdetQ
    intro h0
    rw [h0, zero_mul] at hdetQ
    exact zero_ne_one hdetQ
  -- Step 7: Linear injection D →ₗ[ℚ] (Fin r' → ℚ) via w₀ ≠ 0
  have hr'_pos : 0 < r' := by omega
  let w₀ : Fin r' → ℚ := Pi.single ⟨0, hr'_pos⟩ 1
  have hw₀_ne : w₀ ≠ 0 := by
    intro h; have := congr_fun h ⟨0, hr'_pos⟩; simp [w₀] at this
  let φ : D →ₗ[ℚ] (Fin r' → ℚ) :=
    { toFun := fun x => (PE x).mulVec w₀
      map_add' := fun x y => by simp [map_add, Matrix.add_mulVec]
      map_smul' := fun q x => by simp [map_smul, Matrix.smul_mulVec] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hdet := hPE_inv x hne
    have hunit : IsUnit (PE x).det := isUnit_iff_ne_zero.mpr hdet
    have h0 : w₀ = 0 := by
      calc w₀ = ((PE x)⁻¹ * PE x).mulVec w₀ := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = (PE x)⁻¹.mulVec ((PE x).mulVec w₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (PE x)⁻¹.mulVec 0 := by rw [show (PE x).mulVec w₀ = 0 from hx]
        _ = 0 := Matrix.mulVec_zero _
    exact hw₀_ne h0
  have hle : Module.finrank ℚ D ≤ Module.finrank ℚ (Fin r' → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  rw [hfinD, Module.finrank_fin_fun, hr'_eq] at hle
  exact hle

/-! ### Part D: Main contradiction from Equation (15) -/

/-- Section 4.3 contradiction: there do NOT exist rational linear maps `P, Q` from `Quat`
satisfying Equation (15) for all `n ≥ 1`. -/
theorem no_trace_splitting {d₁ d₂ : ℕ}
    (P : Quat →ₗ[ℚ] Matrix (Fin d₁) (Fin d₁) ℚ)
    (Q : Quat →ₗ[ℚ] Matrix (Fin d₂) (Fin d₂) ℚ)
    (hsplit : ∀ (xs ys : List Quat), xs ≠ [] → xs.length = ys.length →
      Matrix.trace (xs.map P).prod * Matrix.trace (ys.map Q).prod =
        trd xs.prod * trd ys.reverse.prod) :
    False := by
  classical
  -- Step 1: Upper-triangularize P 1 and Q 1 over ℂ
  obtain ⟨U₁, B₁, hU₁, hB₁, hP1⟩ := exists_upperTriangular_conj (matQtoC (P 1))
  obtain ⟨U₂, B₂, hU₂, hB₂, hQ1⟩ := exists_upperTriangular_conj (matQtoC (Q 1))
  let D₁ : Multiset ℂ := (Finset.univ : Finset (Fin d₁)).val.map (fun i => B₁ i i)
  let D₂ : Multiset ℂ := (Finset.univ : Finset (Fin d₂)).val.map (fun i => B₂ i i)
  let S₁ : Multiset ℂ := D₁.filter (· ≠ 0)
  let S₂ : Multiset ℂ := D₂.filter (· ≠ 0)
  let S₁₂ : Multiset ℂ := (S₁.product S₂).map (fun ab => ab.1 * ab.2)
  have hS₁₂_0 : (0 : ℂ) ∉ S₁₂ := by
    intro h
    rcases Multiset.mem_map.mp h with ⟨⟨a, b⟩, hab, hmul⟩
    rcases Multiset.mem_product.mp hab with ⟨ha, hb⟩
    have ha0 : a ≠ 0 := (Multiset.mem_filter.mp ha).2
    have hb0 : b ≠ 0 := (Multiset.mem_filter.mp hb).2
    exact mul_ne_zero ha0 hb0 hmul
  have htr_S₁ : ∀ k : ℕ, 1 ≤ k → (S₁.map (· ^ k)).sum = algebraMap ℚ ℂ (Matrix.trace ((P 1) ^ k)) := by
    intro k hk
    rw [← matQtoC_trace, matQtoC_pow, trace_pow_of_upperTriangular_conj hU₁ hB₁ hP1 k]
    have hdiag : ∑ i : Fin d₁, (B₁ i i) ^ k = (D₁.map (· ^ k)).sum := by
      dsimp only [D₁]; rw [Multiset.map_map]; rfl
    rw [hdiag]
    have hsplitD : D₁ = S₁ + D₁.filter (· = 0) := by
      simpa [S₁] using (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) D₁).symm
    conv_rhs => rw [hsplitD]
    rw [Multiset.map_add, Multiset.sum_add]
    have hz : ((D₁.filter (· = 0)).map (· ^ k)).sum = 0 := by
      apply Multiset.sum_eq_zero; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [(Multiset.mem_filter.mp hy).2, zero_pow (by omega)]
    rw [hz, add_zero]
  have htr_S₂ : ∀ k : ℕ, 1 ≤ k → (S₂.map (· ^ k)).sum = algebraMap ℚ ℂ (Matrix.trace ((Q 1) ^ k)) := by
    intro k hk
    rw [← matQtoC_trace, matQtoC_pow, trace_pow_of_upperTriangular_conj hU₂ hB₂ hQ1 k]
    have hdiag : ∑ i : Fin d₂, (B₂ i i) ^ k = (D₂.map (· ^ k)).sum := by
      dsimp only [D₂]; rw [Multiset.map_map]; rfl
    rw [hdiag]
    have hsplitD : D₂ = S₂ + D₂.filter (· = 0) := by
      simpa [S₂] using (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) D₂).symm
    conv_rhs => rw [hsplitD]
    rw [Multiset.map_add, Multiset.sum_add]
    have hz : ((D₂.filter (· = 0)).map (· ^ k)).sum = 0 := by
      apply Multiset.sum_eq_zero; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [(Multiset.mem_filter.mp hy).2, zero_pow (by omega)]
    rw [hz, add_zero]
  have hS₁₂_sum : ∀ k : ℕ, 1 ≤ k → (S₁₂.map (· ^ k)).sum = (4 : ℂ) := by
    intro k hk
    have hprod_sum : (S₁₂.map (· ^ k)).sum = (S₁.map (· ^ k)).sum * (S₂.map (· ^ k)).sum := by
      dsimp [S₁₂]
      rw [Multiset.map_map]
      have hcomp : ((fun x : ℂ => x ^ k) ∘ fun ab : ℂ × ℂ => ab.1 * ab.2) =
          (fun ab : ℂ × ℂ => ab.1 ^ k * ab.2 ^ k) := by ext ⟨a, b⟩; simp [mul_pow]
      rw [hcomp]
      induction S₁ using Multiset.induction with
      | empty => simp [Multiset.product]
      | cons a s ih =>
        have hprod_cons : (a ::ₘ s).product S₂ = S₂.map (fun b => (a, b)) + s.product S₂ := by
          simp [Multiset.product]
        rw [hprod_cons, Multiset.map_add, Multiset.sum_add, ih,
            Multiset.map_cons, Multiset.sum_cons, add_mul]
        congr 1
        rw [Multiset.map_map]
        induction S₂ using Multiset.induction with
        | empty => simp
        | cons b t iht =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply, mul_add]
          exact congr_arg (a ^ k * b ^ k + ·) iht
    rw [hprod_sum, htr_S₁ k hk, htr_S₂ k hk, ← map_mul]
    have h4 := hsplit (List.replicate k 1) (List.replicate k 1)
      (by simp [Nat.ne_of_gt hk]) (by simp)
    simp only [List.map_replicate, List.prod_replicate, List.reverse_replicate, one_pow, trd_one] at h4
    rw [h4]; norm_num
  have hS₁₂_eq : S₁₂ = Multiset.replicate 4 1 :=
    multiset_eq_replicate_one_of_sum_pow_eq S₁₂ hS₁₂_0 4 hS₁₂_sum
  -- Step 2: Deduce S₁ = replicate r₁ α, S₂ = replicate r₂ α⁻¹, r₁ * r₂ = 4, α ∈ ℚ
  let r₁ : ℕ := S₁.card
  let r₂ : ℕ := S₂.card
  have hr₁₂ : r₁ * r₂ = 4 := by
    have h := congr_arg Multiset.card hS₁₂_eq
    dsimp only [S₁₂] at h
    rw [Multiset.card_map, Multiset.card_replicate] at h
    change (S₁ ×ˢ S₂).card = 4 at h
    rw [Multiset.card_product] at h
    exact h
  have hr₁_pos : 1 ≤ r₁ := by nlinarith
  have hr₂_pos : 1 ≤ r₂ := by nlinarith
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S₁.card)
  obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S₂.card)
  have hαβ : α * β = 1 := by
    have hmem : α * β ∈ S₁₂ :=
      Multiset.mem_map.mpr ⟨(α, β), Multiset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩
    rw [hS₁₂_eq] at hmem
    exact Multiset.eq_of_mem_replicate hmem
  have hα_ne : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβ_eq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  have hS₁_eq : S₁ = Multiset.replicate r₁ α := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, fun x hx => ?_⟩
    have hmem : x * β ∈ S₁₂ :=
      Multiset.mem_map.mpr ⟨(x, β), Multiset.mem_product.mpr ⟨hx, hβ⟩, rfl⟩
    rw [hS₁₂_eq] at hmem
    have h1 : x * β = 1 := Multiset.eq_of_mem_replicate hmem
    rw [hβ_eq] at h1
    exact eq_of_mul_inv_eq_one h1
  have hS₂_eq : S₂ = Multiset.replicate r₂ α⁻¹ := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, fun y hy => ?_⟩
    have hmem : α * y ∈ S₁₂ :=
      Multiset.mem_map.mpr ⟨(α, y), Multiset.mem_product.mpr ⟨hα, hy⟩, rfl⟩
    rw [hS₁₂_eq] at hmem
    have h1 : α * y = 1 := Multiset.eq_of_mem_replicate hmem
    exact eq_inv_of_mul_eq_one_right h1
  -- α is rational: α = Tr(P 1) / r₁
  let αQ : ℚ := Matrix.trace (P 1) / (r₁ : ℚ)
  have hαQ_cast : (algebraMap ℚ ℂ) αQ = α := by
    have h1 := htr_S₁ 1 le_rfl
    rw [hS₁_eq] at h1
    simp only [pow_one, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul] at h1
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [αQ]
    rw [map_div₀, map_natCast, ← h1, mul_div_cancel_left₀ _ hr₁_ne]
  have hαQ_ne : αQ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hαQ_cast; exact hα_ne hαQ_cast.symm
  -- Step 3: Normalize P' = αQ⁻¹ • P and Q' = αQ • Q
  let P' : Quat →ₗ[ℚ] Matrix (Fin d₁) (Fin d₁) ℚ := αQ⁻¹ • P
  let Q' : Quat →ₗ[ℚ] Matrix (Fin d₂) (Fin d₂) ℚ := αQ • Q
  have hP'_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((P' 1) ^ k) = (r₁ : ℚ) := by
    intro k hk
    apply (algebraMap ℚ ℂ).injective
    have h1 : ∀ m : ℕ, (P' 1) ^ m = (αQ⁻¹) ^ m • (P 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, pow_succ, ihm, Matrix.smul_mul]
        simp [P', smul_smul]
    rw [h1 k, Matrix.trace_smul, smul_eq_mul, map_mul, ← htr_S₁ k hk, hS₁_eq]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, map_pow, map_inv₀,
      hαQ_cast, map_natCast]
    rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hα_ne, one_pow, mul_one]
  have hQ'_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((Q' 1) ^ k) = (r₂ : ℚ) := by
    intro k hk
    apply (algebraMap ℚ ℂ).injective
    have h1 : ∀ m : ℕ, (Q' 1) ^ m = αQ ^ m • (Q 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, pow_succ, ihm, Matrix.smul_mul]
        simp [Q', smul_smul]
    rw [h1 k, Matrix.trace_smul, smul_eq_mul, map_mul, ← htr_S₂ k hk, hS₂_eq]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, map_pow,
      hαQ_cast, map_natCast]
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hα_ne, one_pow, mul_one]
  have hsplit' : ∀ (xs ys : List Quat), xs ≠ [] → xs.length = ys.length →
      Matrix.trace (xs.map P').prod * Matrix.trace (ys.map Q').prod =
        trd xs.prod * trd ys.reverse.prod := by
    intro xs ys hne hlen
    have hmapP : ∀ l : List Quat, (l.map P').prod = (αQ⁻¹) ^ l.length • (l.map P).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', P',
          LinearMap.smul_apply, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm]
    have hmapQ : ∀ l : List Quat, (l.map Q').prod = αQ ^ l.length • (l.map Q).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', Q',
          LinearMap.smul_apply, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm]
    rw [hmapP xs, hmapQ ys, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hlen]
    have hcancel : (αQ⁻¹) ^ ys.length * αQ ^ ys.length = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hαQ_ne, one_pow]
    calc (αQ⁻¹) ^ ys.length * Matrix.trace (xs.map P).prod * (αQ ^ ys.length * Matrix.trace (ys.map Q).prod)
        = ((αQ⁻¹) ^ ys.length * αQ ^ ys.length) * (Matrix.trace (xs.map P).prod * Matrix.trace (ys.map Q).prod) := by ring
      _ = trd xs.prod * trd ys.reverse.prod := by rw [hcancel, one_mul, hsplit xs ys hne hlen]
  -- Step 4: Apply four_le_of_divRing_trace_rep to P' on Quat -> 4 ≤ r₁
  have h4_le_r1 : 4 ≤ r₁ := by
    apply four_le_of_divRing_trace_rep finrank_quat hr₁_pos P' hP'_pow
    intro xs hne hprod
    have hk : 1 ≤ xs.length := List.length_pos_of_ne_nil hne
    have h := hsplit' xs (List.replicate xs.length 1) hne (by simp)
    simp only [List.map_replicate, List.prod_replicate, List.reverse_replicate, one_pow,
      hprod, trd_one] at h
    rw [hQ'_pow xs.length hk] at h
    have hr₂_ne : (r₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr₁₂_q : (r₁ : ℚ) * (r₂ : ℚ) = 4 := by exact_mod_cast hr₁₂
    have h2 : Matrix.trace (xs.map P').prod * (r₂ : ℚ) = (r₁ : ℚ) * (r₂ : ℚ) := by
      linarith [h, hr₁₂_q]
    exact mul_right_cancel₀ hr₂_ne h2
  -- Step 5: Apply four_le_of_divRing_trace_rep to Q' on Quatᵐᵒᵖ -> 4 ≤ r₂
  let Qop : Quatᵐᵒᵖ →ₗ[ℚ] Matrix (Fin d₂) (Fin d₂) ℚ :=
    { toFun := fun y => Q' (MulOpposite.unop y)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun q x => by simp [map_smul] }
  have hfin_op : Module.finrank ℚ Quatᵐᵒᵖ = 4 := by
    rw [(MulOpposite.opLinearEquiv ℚ (M := Quat)).symm.finrank_eq, finrank_quat]
  have h4_le_r2 : 4 ≤ r₂ := by
    apply four_le_of_divRing_trace_rep hfin_op hr₂_pos Qop
    · intro k hk; exact hQ'_pow k hk
    · intro ys hne hprod
      let ys' : List Quat := ys.map MulOpposite.unop
      have hne' : ys' ≠ [] := by simp [ys', hne]
      have hk : 1 ≤ ys'.length := List.length_pos_of_ne_nil hne'
      have hrev_prod : ys'.reverse.prod = 1 := by
        have h1 : ∀ l : List Quatᵐᵒᵖ, (l.map MulOpposite.unop).reverse.prod = MulOpposite.unop l.prod := by
          intro l
          induction l with
          | nil => simp
          | cons a tl ih => simp [ih]
        rw [h1 ys, hprod]; rfl
      have h := hsplit' (List.replicate ys'.length 1) ys' (by simp [Nat.ne_of_gt hk]) (by simp)
      simp only [List.map_replicate, List.prod_replicate, one_pow, hrev_prod, trd_one] at h
      rw [hP'_pow ys'.length hk] at h
      have hr₁_ne : (r₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr₁₂_q : (r₁ : ℚ) * (r₂ : ℚ) = 4 := by exact_mod_cast hr₁₂
      have h2 : (r₁ : ℚ) * Matrix.trace (ys'.map Q').prod = (r₁ : ℚ) * (r₂ : ℚ) := by
        linarith [h, hr₁₂_q]
      have hmap : ys.map Qop = ys'.map Q' := by simp [ys', Qop, List.map_map]
      rw [hmap]
      exact mul_left_cancel₀ hr₁_ne h2
  -- Contradiction: 4 ≤ r₁, 4 ≤ r₂, yet r₁ * r₂ = 4!
  nlinarith

end RevCA
