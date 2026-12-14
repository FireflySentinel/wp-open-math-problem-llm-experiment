import Mathlib

/-!
# The Galois ring R = (ZMod p^k)[X]/(f) and Teichmüller lifts (§2.3 of the proof with explicit constants)
-/

open Polynomial

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable (p k : ℕ) [hp : Fact p.Prime]

noncomputable instance instFintypeGF : Fintype (GaloisField p k) := Fintype.ofFinite _
noncomputable instance instDecEqGF : DecidableEq (GaloisField p k) := Classical.decEq _

/-- a power basis of 𝔽_P over 𝔽_p -/
def pbF : PowerBasis (ZMod p) (GaloisField p k) := Field.powerBasisOfFiniteOfSeparable _ _

/-- the minimal polynomial of its generator -/
def gpoly : (ZMod p)[X] := minpoly (ZMod p) (pbF p k).gen

lemma gpoly_monic : (gpoly p k).Monic := minpoly.monic (pbF p k).isIntegral_gen

lemma gpoly_natDegree : (gpoly p k).natDegree = (pbF p k).dim := (pbF p k).natDegree_minpoly

lemma pbF_dim (hk : k ≠ 0) : (pbF p k).dim = k := by
  rw [← (pbF p k).finrank, GaloisField.finrank p hk]

/-- the standard lift of a residue -/
def liftZ (c : ZMod p) : ZMod (p ^ k) := (c.val : ZMod (p ^ k))

/-- a monic lift of the minimal polynomial -/
def fpoly : (ZMod (p ^ k))[X] :=
  X ^ (pbF p k).dim + ∑ i : Fin (pbF p k).dim, C (liftZ p k ((gpoly p k).coeff i)) * X ^ (i : ℕ)

lemma fpoly_monic : (fpoly p k).Monic := monic_X_pow_add (degree_sum_fin_lt _)

lemma k_ne_zero (p k : ℕ) [h : Fact (1 < p ^ k)] : k ≠ 0 := by
  rintro rfl; have := h.out; simp at this

variable [hk1 : Fact (1 < p ^ k)]

lemma fpoly_natDegree : (fpoly p k).natDegree = (pbF p k).dim := by
  unfold fpoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

/-- reduction ZMod p^k → ZMod p -/
def redZ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (k_ne_zero p k)) (ZMod p)

lemma redZ_liftZ (c : ZMod p) : redZ p k (liftZ p k c) = c := by
  simp [redZ, liftZ]

lemma redZ_eq_zero_iff (c : ZMod (p ^ k)) : redZ p k c = 0 ↔ ∃ y, c = (p : ZMod (p ^ k)) * y := by
  constructor
  · intro h
    have h1 : ((c.val : ℕ) : ZMod p) = 0 := by
      have : redZ p k ((c.val : ℕ) : ZMod (p ^ k)) = 0 := by rw [ZMod.natCast_zmod_val]; exact h
      simpa [redZ] using this
    rw [ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨t, ht⟩ := h1
    refine ⟨(t : ZMod (p ^ k)), ?_⟩
    rw [← ZMod.natCast_zmod_val c, ht]; push_cast; ring
  · rintro ⟨y, rfl⟩; rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

lemma fpoly_map : (fpoly p k).map (redZ p k) = gpoly p k := by
  conv_rhs => rw [(gpoly_monic p k).as_sum, gpoly_natDegree]
  simp only [fpoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, redZ_liftZ]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => C ((gpoly p k).coeff i) * X ^ i) _)

/-- the Galois ring -/
abbrev Rg := AdjoinRoot (fpoly p k)

/-- its power basis over ZMod p^k -/
def pbR : PowerBasis (ZMod (p ^ k)) (Rg p k) := AdjoinRoot.powerBasis' (fpoly_monic p k)

lemma pbR_dim : (pbR p k).dim = (pbF p k).dim := by
  simp [pbR, fpoly_natDegree]

/-- the reduction R → 𝔽_P -/
def red : Rg p k →+* GaloisField p k :=
  AdjoinRoot.lift ((algebraMap (ZMod p) (GaloisField p k)).comp (redZ p k)) (pbF p k).gen (by
    rw [← Polynomial.eval₂_map, fpoly_map, ← Polynomial.aeval_def]
    exact minpoly.aeval _ _)

lemma red_root : red p k (AdjoinRoot.root (fpoly p k)) = (pbF p k).gen := AdjoinRoot.lift_root _

lemma red_of (c : ZMod (p ^ k)) :
    red p k (AdjoinRoot.of (fpoly p k) c) = algebraMap (ZMod p) _ (redZ p k c) := AdjoinRoot.lift_of _

lemma red_smul (c : ZMod (p ^ k)) (x : Rg p k) : red p k (c • x) = redZ p k c • red p k x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  exact red_of p k c

lemma pbR_gen : (pbR p k).gen = AdjoinRoot.root (fpoly p k) := by simp [pbR]

lemma red_expand (x : Rg p k) :
    red p k x = ∑ i : Fin (pbR p k).dim, redZ p k ((pbR p k).basis.repr x i) • (pbF p k).gen ^ (i : ℕ) := by
  conv_lhs => rw [← (pbR p k).basis.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [red_smul, PowerBasis.coe_basis, pbR_gen, map_pow, red_root]

lemma red_surj : Function.Surjective (red p k) := by
  intro y
  have hd := pbR_dim p k
  refine ⟨∑ i : Fin (pbR p k).dim, liftZ p k ((pbF p k).basis.repr y (Fin.cast hd i)) •
    (pbR p k).gen ^ (i : ℕ), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← (pbF p k).basis.sum_repr y]
  rw [← Equiv.sum_comp (finCongr hd)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [red_smul, redZ_liftZ, pbR_gen, map_pow, red_root, PowerBasis.coe_basis]
  rfl

lemma red_eq_zero_iff (x : Rg p k) : red p k x = 0 ↔ (p : Rg p k) ∣ x := by
  constructor
  · intro h
    have hd := pbR_dim p k
    rw [red_expand] at h
    have hli := (pbF p k).basis.linearIndependent
    have h2 : ∑ i : Fin (pbF p k).dim, redZ p k ((pbR p k).basis.repr x (Fin.cast hd.symm i)) •
        (pbF p k).basis i = 0 := by
      rw [← h, ← Equiv.sum_comp (finCongr hd)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [PowerBasis.coe_basis]
    have h3 := Fintype.linearIndependent_iff.1 hli _ h2
    have h4 : ∀ i : Fin (pbR p k).dim, ∃ y, (pbR p k).basis.repr x i = (p : ZMod (p ^ k)) * y := by
      intro i
      have := h3 (Fin.cast hd i)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      exact (redZ_eq_zero_iff p k _).1 this
    choose y hy using h4
    refine ⟨∑ i, y i • (pbR p k).basis i, ?_⟩
    conv_lhs => rw [← (pbR p k).basis.sum_repr x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hy i]; simp only [Algebra.smul_def, map_mul, map_natCast]; ring
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

lemma p_pow_eq_zero : (p : Rg p k) ^ k = 0 := by
  have : ((p ^ k : ℕ) : Rg p k) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (p ^ k)) (Rg p k)), ZMod.natCast_self, map_zero]
  exact_mod_cast this

lemma p_pow_eq_zero_of_le {j : ℕ} (hj : k ≤ j) : (p : Rg p k) ^ j = 0 := by
  rw [← Nat.add_sub_cancel' hj, pow_add, p_pow_eq_zero, zero_mul]

lemma isUnit_of_red_ne_zero (x : Rg p k) (hx : red p k x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := red_surj p k (red p k x)⁻¹
  have h1 : red p k (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, mul_inv_cancel₀ hx, map_one, sub_self]
  obtain ⟨z, hz⟩ := (red_eq_zero_iff p k _).1 h1
  have hnil : IsNilpotent ((p : Rg p k) * z) := ⟨k, by rw [mul_pow, p_pow_eq_zero, zero_mul]⟩
  have hu : IsUnit (x * y) := by
    have : x * y = 1 + (p : Rg p k) * z := by rw [← hz]; ring
    rw [this]; exact hnil.isUnit_one_add
  exact isUnit_of_mul_isUnit_left hu

/-- a basis of R over ZMod p^k indexed by Fin k -/
def bR : Module.Basis (Fin k) (ZMod (p ^ k)) (Rg p k) :=
  (pbR p k).basis.reindex (finCongr ((pbR_dim p k).trans (pbF_dim p k (k_ne_zero p k))))

/-- coordinates in R -/
def coordR (x : Rg p k) (i : Fin k) : ZMod (p ^ k) := (bR p k).repr x i

lemma coordR_add (x y : Rg p k) (i : Fin k) : coordR p k (x + y) i = coordR p k x i + coordR p k y i := by
  simp [coordR]

lemma coordR_natCast_mul (n : ℕ) (x : Rg p k) (i : Fin k) :
    coordR p k ((n : Rg p k) * x) i = (n : ZMod (p ^ k)) * coordR p k x i := by
  have : (n : Rg p k) * x = (n : ZMod (p ^ k)) • x := by
    rw [Algebra.smul_def, map_natCast]
  rw [this]; simp [coordR]

lemma dvd_iff_coord (j : ℕ) (x : Rg p k) :
    (p : Rg p k) ^ j ∣ x ↔ ∀ i, (p : ZMod (p ^ k)) ^ j ∣ coordR p k x i := by
  constructor
  · rintro ⟨y, rfl⟩ i
    have : (p : Rg p k) ^ j = ((p ^ j : ℕ) : Rg p k) := by push_cast; ring
    rw [this, coordR_natCast_mul]
    exact ⟨coordR p k y i, by push_cast; ring⟩
  · intro h
    choose z hz using h
    refine ⟨∑ i, z i • (bR p k) i, ?_⟩
    conv_lhs => rw [← (bR p k).sum_repr x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : (bR p k).repr x i = coordR p k x i := rfl
    rw [this, hz i]; simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring

/-- the Teichmüller lift, x ↦ (any lift)^(p^(k k)) -/
def Lf (a : GaloisField p k) : Rg p k := Function.surjInv (red_surj p k) a

lemma red_Lf (a : GaloisField p k) : red p k (Lf p k a) = a := Function.surjInv_eq _ a

lemma pow_eq_of_red_eq (x y : Rg p k) (h : red p k x = red p k y) :
    x ^ (p ^ (k * k)) = y ^ (p ^ (k * k)) := by
  have h1 : (p : Rg p k) ∣ x - y := (red_eq_zero_iff p k _).1 (by rw [map_sub, h, sub_self])
  have h2 := dvd_sub_pow_of_dvd_sub h1 (k * k)
  rw [p_pow_eq_zero_of_le p k (by nlinarith), zero_dvd_iff, sub_eq_zero] at h2
  exact h2

def T : GaloisField p k →* Rg p k where
  toFun a := Lf p k a ^ (p ^ (k * k))
  map_one' := by
    rw [pow_eq_of_red_eq p k (Lf p k 1) 1 (by rw [red_Lf, map_one]), one_pow]
  map_mul' a b := by
    rw [← mul_pow]
    exact pow_eq_of_red_eq p k _ _ (by rw [map_mul, red_Lf, red_Lf, red_Lf])

lemma red_T (a : GaloisField p k) : red p k (T p k a) = a := by
  show red p k (Lf p k a ^ (p ^ (k * k))) = a
  rw [map_pow, red_Lf]
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k (k_ne_zero p k)]
  rw [pow_mul, ← hc, FiniteField.pow_card_pow]

lemma T_isUnit (a : GaloisField p k) (ha : a ≠ 0) : IsUnit (T p k a) :=
  isUnit_of_red_ne_zero p k _ (by rw [red_T]; exact ha)

end DigitAux
end SpherePack
