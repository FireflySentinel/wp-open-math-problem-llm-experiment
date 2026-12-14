import Mathlib

/-!
# Dimension of the space of functions on `∏_j ZMod (q j)` that are sum-zero in the variables `j`
with `¬ T j` and independent of the variables `j` with `T j`

The dimension is `∏_{¬ T j} (q j - 1)`. Proof: the matrix `K(t, t') = ∏_j κ_j(t_j, t'_j)` with
`κ_j(x, y) = 1/q` (if `T j`) or `[x = y] - 1/q` (if `¬ T j`) is a projection onto the space, so
the dimension is its trace `∏_j ∑_x κ_j(x, x)`.
-/

open Module Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace Dim

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ j, NeZero (q j)]
  (T : ι → Prop) [DecidablePred T]

/-- points -/
abbrev P := (j : ι) → ZMod (q j)

/-- functions that are sum-zero in each variable `j` with `¬ T j` and independent of each
variable `j` with `T j` -/
def W : Submodule ℝ (P q → ℝ) where
  carrier := {f | ∀ (t : P q) (j : ι),
    (¬ T j → ∑ s : ZMod (q j), f (Function.update t j s) = 0) ∧
    (T j → ∀ s : ZMod (q j), f (Function.update t j s) = f t)}
  add_mem' := by
    intro f g hf hg t j
    refine ⟨fun h => ?_, fun h s => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, (hf t j).1 h, (hg t j).1 h, add_zero]
    · simp only [Pi.add_apply, (hf t j).2 h s, (hg t j).2 h s]
  zero_mem' := by
    intro t j
    simp
  smul_mem' := by
    intro a f hf t j
    refine ⟨fun h => ?_, fun h s => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hf t j).1 h, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (hf t j).2 h s]

/-- the one-variable kernel -/
def kap (j : ι) (x y : ZMod (q j)) : ℝ :=
  if T j then 1 / (q j : ℝ) else (if x = y then 1 else 0) - 1 / (q j : ℝ)

/-- the kernel of the projection onto `W` -/
def K : Matrix (P q) (P q) ℝ := fun t t' => ∏ j, kap q T j (t j) (t' j)

/-- the partial kernels: `κ_j` on the variables in `J`, the identity on the others -/
def KJ (J : Finset ι) (t t' : P q) : ℝ :=
  ∏ j, if j ∈ J then kap q T j (t j) (t' j) else (if t j = t' j then 1 else 0)

variable {q T}

lemma q_ne (j : ι) : (q j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)

lemma kap_triv {j : ι} (hT : T j) (x y : ZMod (q j)) : kap q T j x y = 1 / (q j : ℝ) := by
  simp [kap, hT]

lemma kap_nontriv {j : ι} (hT : ¬ T j) (x y : ZMod (q j)) :
    kap q T j x y = (if x = y then 1 else 0) - 1 / (q j : ℝ) := by
  simp [kap, hT]

lemma sum_kap_left (j : ι) (hT : ¬ T j) (y : ZMod (q j)) : ∑ x, kap q T j x y = 0 := by
  simp only [kap_nontriv hT]
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card]

lemma sum_kap_diag (j : ι) :
    ∑ x, kap q T j x x = if T j then (1 : ℝ) else (q j : ℝ) - 1 := by
  by_cases hT : T j
  · simp only [kap_triv hT]
    simp [hT, ZMod.card]
  · simp only [kap_nontriv hT]
    simp [hT, ZMod.card]

lemma sum_kap_f {f : P q → ℝ} (hf : f ∈ W q T) (t : P q) (j : ι) :
    ∑ y, kap q T j (t j) y * f (Function.update t j y) = f t := by
  by_cases hT : T j
  · simp only [kap_triv hT, (hf t j).2 hT]
    simp [ZMod.card]
    field_simp [q_ne j]
  · simp only [kap_nontriv hT, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, (hf t j).1 hT,
      mul_zero, sub_zero, ite_mul, one_mul, zero_mul]
    simp [Function.update_eq_self]

lemma K_update (t t' : P q) (j : ι) (s : ZMod (q j)) :
    K q T (Function.update t j s) t' =
      kap q T j s (t' j) * ∏ j' ∈ univ.erase j, kap q T j' (t j') (t' j') := by
  show ∏ j', kap q T j' (Function.update t j s j') (t' j') = _
  rw [← Finset.mul_prod_erase univ (fun j' => kap q T j' (Function.update t j s j') (t' j'))
    (mem_univ j)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j' hj' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]

lemma K_mulVec_mem (g : P q → ℝ) : K q T *ᵥ g ∈ W q T := by
  intro t j
  refine ⟨fun hT => ?_, fun hT s => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t' _ => ?_
    simp only [K_update, mul_assoc, ← Finset.sum_mul]
    rw [sum_kap_left j hT, zero_mul]
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have : K q T t t' = K q T (Function.update t j (t j)) t' := by rw [Function.update_eq_self]
    rw [this, K_update, K_update, kap_triv hT, kap_triv hT]

lemma KJ_empty (t t' : P q) : KJ q T ∅ t t' = if t = t' then 1 else 0 := by
  simp only [KJ, Finset.notMem_empty, ↓reduceIte, Fintype.prod_boole, funext_iff]

lemma KJ_insert {J : Finset ι} {j : ι} (hj : j ∉ J) (t t' : P q) :
    KJ q T (insert j J) t t' = ∑ y, kap q T j (t j) y * KJ q T J (Function.update t j y) t' := by
  have hR : ∀ y, KJ q T J (Function.update t j y) t' = (if y = t' j then 1 else 0) *
      ∏ j' ∈ univ.erase j,
        (if j' ∈ J then kap q T j' (t j') (t' j') else if t j' = t' j' then 1 else 0) := by
    intro y
    unfold KJ
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    simp only [hj, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j' hj' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  have hL : KJ q T (insert j J) t t' = kap q T j (t j) (t' j) *
      ∏ j' ∈ univ.erase j,
        (if j' ∈ J then kap q T j' (t j') (t' j') else if t j' = t' j' then 1 else 0) := by
    unfold KJ
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    simp only [Finset.mem_insert_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j' hj' => ?_
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hj', false_or]
  rw [hL]
  simp only [hR, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

lemma KJ_fix {f : P q → ℝ} (hf : f ∈ W q T) (J : Finset ι) (t : P q) :
    ∑ t', KJ q T J t t' * f t' = f t := by
  induction J using Finset.induction_on generalizing t with
  | empty => simp [KJ_empty]
  | insert j J hj ih =>
    simp only [KJ_insert hj, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih]
    exact sum_kap_f hf t j

lemma K_mulVec_fix {f : P q → ℝ} (hf : f ∈ W q T) : K q T *ᵥ f = f := by
  funext t
  have h := KJ_fix hf univ t
  simp only [KJ, Finset.mem_univ, ↓reduceIte] at h
  exact h

theorem finrank_W : finrank ℝ (W q T) = ∏ j, if T j then 1 else (q j - 1) := by
  have hP : LinearMap.IsProj (W q T) (Matrix.toLin' (K q T)) :=
    ⟨fun g => by rw [Matrix.toLin'_apply]; exact K_mulVec_mem g,
     fun f hf => by rw [Matrix.toLin'_apply]; exact K_mulVec_fix hf⟩
  have h1 := hP.trace
  rw [Matrix.trace_toLin'_eq] at h1
  have h2 : Matrix.trace (K q T) = ∏ j, if T j then (1 : ℝ) else (q j : ℝ) - 1 := by
    simp only [Matrix.trace, Matrix.diag, K]
    rw [← Fintype.prod_sum (fun j x => kap q T j x x)]
    exact Finset.prod_congr rfl fun j _ => sum_kap_diag j
  rw [h2] at h1
  have h3 : ((∏ j, if T j then 1 else (q j - 1) : ℕ) : ℝ) =
      ∏ j, if T j then (1 : ℝ) else (q j : ℝ) - 1 := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)), Nat.cast_one]
  exact_mod_cast h1.symm.trans h3.symm

end Dim
end SpherePack
