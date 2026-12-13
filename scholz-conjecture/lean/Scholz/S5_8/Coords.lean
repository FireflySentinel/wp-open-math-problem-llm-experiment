module

public import Mathlib
public import Scholz.S5_8.FormalSpace

@[expose] public section

/-!
# §5.1: a coordinate system with bounded heights

"先从定义商空间的行中取极大无关组，附上这些符号各自的单位行。若这些行有依赖，取最小依赖子组，
以满秩的列子式给系数。行数 d 至多 R*_1，元素至多 R*_3，故用 d! (R*_3)^d 即够。……
把这组向量用原符号扩充成基。每个原符号在这组基上的有理坐标的分子分母同样至多 R*_4。"

We realise this with one square matrix. Choose a basis of the relation space W among the small
relations, extend it first by the unit vectors of a prescribed set P of symbols as far as possible,
then by all unit vectors. The resulting n vectors (n = card (Option σ)) are the columns of an
invertible integer matrix M with entries at most max R 1. By Cramer's rule every integer vector x
satisfies M (cramer M x) = det M • x, and the entries of cramer M x are determinants of matrices
with entries at most max R 1 (for x a unit vector).

* If a prescribed unit vector is not among the columns, it lies in the span of W and the other
  prescribed unit vectors: this gives a nonzero integer relation supported on P with coefficients
  at most n! (max R 1)^n (bounded_relation).
* Otherwise the unit-vector columns Bs ⊇ P give coordinates: coord x o = (cramer M x) / det M at the
  column of e_o, which vanish on W, and for every y with y none = 1 the map
  x ↦ ∑_{o ∈ Bs} coord x o * y o is an assignment (Coords.assign).
-/

open Finset Matrix

namespace Scholz.S58

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Integer small relations. -/
def SRZ (val : σ → ℤ) (R : ℕ) : Set (ZV σ) := {x | (∀ o, |x o| ≤ R) ∧ evZ val x = 0}

theorem SRZ_finite (val : σ → ℤ) (R : ℕ) : (SRZ val R).Finite := by
  apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Option σ => Set.Icc (-(R:ℤ)) R)
    (fun _ => Set.finite_Icc _ _))
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro o
  exact abs_le.mp (hx.1 o)

theorem smallRel_eq (val : σ → ℤ) (R : ℕ) : smallRel val R = toQ '' SRZ val R := rfl

/-- The candidate columns: small relations (inl) and unit vectors (inr). -/
def cand : ZV σ ⊕ Option σ → QV σ := Sum.elim toQ (fun o => Pi.single o 1)

/-- Integer version of the candidate columns. -/
def candZ : ZV σ ⊕ Option σ → ZV σ := Sum.elim id (fun o => Pi.single o 1)

theorem cand_eq (i : ZV σ ⊕ Option σ) : cand i = toQ (candZ i) := by
  rcases i with x | o
  · rfl
  · funext r; simp [cand, candZ, toQ, Pi.single_apply]

/-- The output of the construction of §5.1. -/
structure Coords (val : σ → ℤ) (R : ℕ) where
  /-- the columns, indexed by Option σ -/
  col : Option σ → ZV σ ⊕ Option σ
  /-- the column carrying the unit vector e_o, for o ∈ Bs -/
  Bs : Finset (Option σ)
  kidx : Option σ → Option σ
  col_kidx : ∀ o ∈ Bs, col (kidx o) = Sum.inr o
  col_mem : ∀ k, (∃ x ∈ SRZ val R, col k = Sum.inl x) ∨ (∃ o ∈ Bs, col k = Sum.inr o)
  col_inj : Function.Injective col
  /-- the integer matrix with these columns is invertible -/
  det_ne : (Matrix.of fun r k => candZ (col k) r).det ≠ 0
  /-- W is spanned by the relation columns -/
  rel_span : ∀ w ∈ relSpace val R, ∃ c : Option σ → ℚ,
    (∀ k, (∃ o, col k = Sum.inr o) → c k = 0) ∧
    (Matrix.of fun r k => (candZ (col k) r : ℚ)) *ᵥ c = w

namespace Coords

variable {val : σ → ℤ} {R : ℕ} (C : Coords val R)

/-- The integer matrix. -/
def MZ : Matrix (Option σ) (Option σ) ℤ := Matrix.of fun r k => candZ (C.col k) r

/-- The rational matrix. -/
def MQ : Matrix (Option σ) (Option σ) ℚ := Matrix.of fun r k => (candZ (C.col k) r : ℚ)

theorem MQ_eq : C.MQ = C.MZ.map (Int.castRingHom ℚ) := by
  ext r k; simp [MQ, MZ]

theorem detQ : C.MQ.det = (C.MZ.det : ℚ) := by
  rw [MQ_eq]; exact (RingHom.map_det (Int.castRingHom ℚ) C.MZ).symm

theorem detQ_ne : C.MQ.det ≠ 0 := by
  rw [detQ]; exact_mod_cast C.det_ne

theorem MQ_unit : IsUnit C.MQ := by
  rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr C.detQ_ne

theorem MQ_inj : Function.Injective C.MQ.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr C.MQ_unit

/-- Coordinates: coord x o = (cramer M x) (kidx o) / det M. -/
noncomputable def coord (x : QV σ) (o : Option σ) : ℚ :=
  (Matrix.cramer C.MQ x) (C.kidx o) / C.MQ.det

theorem coord_add (x y : QV σ) (o) : C.coord (x + y) o = C.coord x o + C.coord y o := by
  simp [coord, map_add, add_div]

theorem coord_smul (a : ℚ) (x : QV σ) (o) : C.coord (a • x) o = a * C.coord x o := by
  simp [coord, map_smul, mul_div_assoc]

/-- Coordinates vanish on the relation space. -/
theorem coord_rel {w : QV σ} (hw : w ∈ relSpace val R) {o : Option σ} (ho : o ∈ C.Bs) :
    C.coord w o = 0 := by
  obtain ⟨c, hc0, hc⟩ := C.rel_span w hw
  have h1 : C.MQ *ᵥ Matrix.cramer C.MQ w = C.MQ *ᵥ (C.MQ.det • c) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul]
    congr 1
    exact hc.symm
  have h2 := C.MQ_inj h1
  unfold coord
  rw [h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hc0 (C.kidx o) ⟨o, C.col_kidx o ho⟩, mul_zero, zero_div]

/-- Coordinates of a unit column. -/
theorem coord_unit {o o' : Option σ} (ho : o ∈ C.Bs) (ho' : o' ∈ C.Bs) :
    C.coord (Pi.single o 1) o' = if o = o' then 1 else 0 := by
  have hcol : C.MQ *ᵥ Pi.single (C.kidx o) 1 = Pi.single o 1 := by
    funext r
    simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (C.kidx o)]
    · simp [C.col_kidx o ho, candZ, Pi.single_apply]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have h1 : C.MQ *ᵥ Matrix.cramer C.MQ (Pi.single o 1) =
      C.MQ *ᵥ (C.MQ.det • Pi.single (C.kidx o) 1) := by
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hcol]
  have h2 := C.MQ_inj h1
  unfold coord
  rw [h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hk : C.kidx o' = C.kidx o ↔ o = o' := by
    constructor
    · intro h
      have := congrArg C.col h
      rw [C.col_kidx o' ho', C.col_kidx o ho] at this
      exact (Sum.inr_injective this).symm
    · rintro rfl; rfl
  by_cases hoo : o = o'
  · subst hoo; simp [C.detQ_ne]
  · have : C.kidx o' ≠ C.kidx o := fun h => hoo (hk.mp h)
    simp [Pi.single_apply, this, hoo]

/-- Every vector is its coordinate combination modulo W:
det M • x - ∑_{o ∈ Bs} (cramer M x)(kidx o) • e_o lies in W. -/
theorem sub_coord_mem (x : QV σ) :
    x - ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) ∈ relSpace val R := by
  classical
  have hdet := C.detQ_ne
  have hx : x = (C.MQ.det)⁻¹ • (C.MQ *ᵥ Matrix.cramer C.MQ x) := by
    rw [Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  -- split the columns into unit columns and relation columns
  have hsplit : C.MQ *ᵥ Matrix.cramer C.MQ x =
      ∑ k, Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) := by
    funext r
    simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  set S := Finset.univ.filter (fun k => ∃ o ∈ C.Bs, C.col k = Sum.inr o) with hS
  have hunits : ∑ k ∈ S, Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) =
      C.MQ.det • ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) := by
    rw [Finset.smul_sum]
    symm
    apply Finset.sum_nbij' (fun o => C.kidx o) (fun k => (C.col k).elim (fun _ => none) id)
    · intro o ho
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨o, ho, C.col_kidx o ho⟩
    · intro k hk
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨o, ho, hko⟩ := hk
      simp [hko, ho]
    · intro o ho
      simp [C.col_kidx o ho]
    · intro k hk
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨o, ho, hko⟩ := hk
      simp only [hko, Sum.elim_inr, id]
      apply C.col_inj
      rw [C.col_kidx o ho, hko]
    · intro o ho
      simp only [coord, smul_smul]
      rw [mul_div_cancel₀ _ hdet]
      congr 1
      funext r
      simp [C.col_kidx o ho, candZ, Pi.single_apply]
  have hrels : ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ C.Bs, C.col k = Sum.inr o),
      Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) ∈ relSpace val R := by
    apply Submodule.sum_mem
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    apply Submodule.smul_mem
    rcases C.col_mem k with ⟨y, hy, hky⟩ | ⟨o, ho, hko⟩
    · apply Submodule.subset_span
      refine ⟨y, hy, ?_⟩
      funext r; simp [toQ, hky, candZ]
    · exact absurd ⟨o, ho, hko⟩ hk
  have := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k => ∃ o ∈ C.Bs, C.col k = Sum.inr o)
    (fun k => Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)))
  rw [← hS, hunits] at this
  have hx2 : x = ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) +
      (C.MQ.det)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ C.Bs, C.col k = Sum.inr o),
        Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) := by
    calc x = (C.MQ.det)⁻¹ • (C.MQ *ᵥ Matrix.cramer C.MQ x) := hx
      _ = _ := by rw [hsplit, ← this, smul_add, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hmain : x - ∑ o ∈ C.Bs, C.coord x o • (Pi.single o 1 : QV σ) =
      (C.MQ.det)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k => ¬ ∃ o ∈ C.Bs, C.col k = Sum.inr o),
        Matrix.cramer C.MQ x k • (fun r => (candZ (C.col k) r : ℚ)) := by
    rw [sub_eq_iff_eq_add']; exact hx2
  rw [hmain]
  exact Submodule.smul_mem _ _ hrels

/-- The assignment attached to values y of the basis symbols with y none = 1. -/
noncomputable def assignLin (y : Option σ → ℝ) : QV σ →ₗ[ℚ] ℝ where
  toFun x := ∑ o ∈ C.Bs, (C.coord x o : ℝ) * y o
  map_add' x x' := by
    simp only [C.coord_add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [C.coord_smul, Rat.cast_mul, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro o _
    rw [Rat.smul_def]; ring

theorem assignLin_apply (y : Option σ → ℝ) (x : QV σ) :
    C.assignLin y x = ∑ o ∈ C.Bs, (C.coord x o : ℝ) * y o := rfl

/-- The assignment attached to y (requires none ∈ Bs and y none = 1). -/
noncomputable def assign (hnone : none ∈ C.Bs) (y : Option σ → ℝ) (hy : y none = 1) :
    Assignment val R where
  φ := C.assignLin y
  kills x hx := by
    rw [assignLin_apply]
    apply Finset.sum_eq_zero
    intro o ho
    rw [C.coord_rel hx ho]; simp
  one := by
    rw [assignLin_apply]
    have : toQ (oneZ (σ := σ)) = Pi.single none 1 := by
      funext r; simp [toQ, oneZ, Pi.single_apply]
    rw [this, Finset.sum_eq_single none]
    · rw [C.coord_unit hnone hnone]; simp [hy]
    · intro o ho hne; rw [C.coord_unit hnone ho, if_neg (Ne.symm hne)]; simp
    · intro h; exact absurd hnone h

/-- The coordinate of an integer vector under an assignment from y. -/
theorem assign_z (hnone : none ∈ C.Bs) (y : Option σ → ℝ) (hy : y none = 1) (x : ZV σ) :
    (C.assign hnone y hy).z x = ∑ o ∈ C.Bs, (C.coord (toQ x) o : ℝ) * y o := rfl

end Coords

end Scholz.S58
