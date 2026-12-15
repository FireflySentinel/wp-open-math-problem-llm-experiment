import SpherePack.Defs
import SpherePack.MachAux

/-!
# Volumes of ellipsoids and a lower bound for the log-determinant (Lemma 3.2)
-/

open MeasureTheory Real Module
open scoped ENNReal
noncomputable section
namespace SpherePack.Ell

namespace EllAux

/-- `x - x² / (2(1-ε)) ≤ log (1 + x)` for `|x| ≤ ε ≤ 1/2`. -/
lemma le_log_one_add {ε x : ℝ} (hε : ε ≤ 1 / 2) (hx : |x| ≤ ε) :
    x - x ^ 2 / (2 * (1 - ε)) ≤ Real.log (1 + x) := by
  have hε0 : 0 ≤ ε := (abs_nonneg x).trans hx
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have h1ε : 0 < 2 * (1 - ε) := by linarith
  have hx1' : 0 < 1 + x := by linarith
  have hne : 1 + x ≠ 0 := hx1'.ne'
  rcases le_or_gt 0 x with h0 | h0
  · -- `log (1 + x) = -log (1 - s)` with `s = x / (1 + x) ∈ [0, 1)`
    have hs0 : 0 ≤ x / (1 + x) := div_nonneg h0 hx1'.le
    have hs1 : x / (1 + x) < 1 := by rw [div_lt_one hx1']; linarith
    have habs : |x / (1 + x)| < 1 := by rw [abs_of_nonneg hs0]; exact hs1
    have hsum := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have h2 : x / (1 + x) + (x / (1 + x)) ^ 2 / 2 ≤ -Real.log (1 - x / (1 + x)) := by
      have h := sum_le_hasSum (Finset.range 2)
        (fun n _ => div_nonneg (pow_nonneg hs0 _) (by positivity)) hsum
      convert h using 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_add]
      ring
    have hlog : 1 - x / (1 + x) = (1 + x)⁻¹ := by
      field_simp
      ring
    rw [hlog, Real.log_inv, neg_neg] at h2
    have e : x / (1 + x) + (x / (1 + x)) ^ 2 / 2 - (x - x ^ 2 / 2) =
        x ^ 4 / (2 * (1 + x) ^ 2) := by
      field_simp
      ring
    have he : 0 ≤ x ^ 4 / (2 * (1 + x) ^ 2) := by positivity
    have key2 : x ^ 2 / 2 ≤ x ^ 2 / (2 * (1 - ε)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) h1ε (by linarith)
    linarith
  · -- `-log (1 + x) = ∑ t^(n+1)/(n+1)` with `t = -x ∈ (0, ε]`, compared with a geometric series
    have ht0 : 0 < -x := by linarith
    have ht1 : -x < 1 := by linarith
    have habs : |-x| < 1 := by rw [abs_of_pos ht0]; exact ht1
    have hsum := Real.hasSum_pow_div_log_of_abs_lt_one habs
    rw [sub_neg_eq_add] at hsum
    have htail := (hasSum_nat_add_iff' 1).mpr hsum
    have hgeo := (hasSum_geometric_of_lt_one ht0.le ht1).mul_left ((-x) ^ 2 / 2)
    have hterm : ∀ n : ℕ,
        (-x) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1) ≤ (-x) ^ 2 / 2 * (-x) ^ n := by
      intro n
      have hp : 0 ≤ (-x) ^ (n + 1 + 1) := pow_nonneg ht0.le _
      have e : (-x) ^ 2 / 2 * (-x) ^ n = (-x) ^ (n + 1 + 1) / 2 := by ring
      rw [e]
      apply div_le_div_of_nonneg_left hp (by norm_num)
      push_cast
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hle := hasSum_le hterm htail hgeo
    have h3 : -Real.log (1 + x) - (-x) ≤ (-x) ^ 2 / 2 * (1 - -x)⁻¹ := by
      convert hle using 2
      simp
    have h4 : (-x) ^ 2 / 2 * (1 - -x)⁻¹ ≤ x ^ 2 / (2 * (1 - ε)) := by
      rw [neg_sq, sub_neg_eq_add, ← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg x) h1ε (by linarith)
    linarith

end EllAux

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Volume of the ellipsoid `{w : ⟪A w, w⟫ ≤ 1}` of a positive definite symmetric operator. -/
theorem volume_ellipsoid (A : W →ₗ[ℝ] W) (hA : A.IsSymmetric)
    (hpos : ∀ w, w ≠ 0 → 0 < inner ℝ (A w) w) :
    0 < LinearMap.det A ∧
      volume {w : W | inner ℝ (A w) w ≤ 1} =
        ENNReal.ofReal (vball (finrank ℝ W) / √(LinearMap.det A)) := by
  classical
  have hn : finrank ℝ W = finrank ℝ W := rfl
  -- `det A > 0` from the eigenvalues
  have hdetA : 0 < LinearMap.det A := by
    rw [hA.det_eq_prod_eigenvalues hn]
    refine Finset.prod_pos fun i _ => ?_
    have hb : A (hA.eigenvectorBasis hn i) =
        hA.eigenvalues hn i • hA.eigenvectorBasis hn i := by
      have h := hA.apply_eigenvectorBasis hn i
      simp only [RCLike.ofReal_real_eq_id, id] at h
      exact h
    have hbn : ‖hA.eigenvectorBasis hn i‖ = 1 := (hA.eigenvectorBasis hn).orthonormal.1 i
    have hb0 : hA.eigenvectorBasis hn i ≠ 0 := fun h => by
      rw [h, norm_zero] at hbn; exact zero_ne_one hbn
    have h := hpos _ hb0
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, hbn] at h
    simpa using h
  -- the volume of the unit ball
  have hball : volume (Metric.closedBall (0 : W) 1) = ENNReal.ofReal (vball (finrank ℝ W)) := by
    rcases subsingleton_or_nontrivial W with hW | hW
    · have h0 : finrank ℝ W = 0 := Module.finrank_zero_of_subsingleton
      have h1 : ∀ w : W, w ∈ parallelepiped (stdOrthonormalBasis ℝ W) := fun w => by
        rw [mem_parallelepiped_iff]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, Subsingleton.elim _ _⟩
      have h2 : ∀ w : W, w ∈ Metric.closedBall (0 : W) 1 := fun w => by
        rw [Subsingleton.elim w 0]; exact Metric.mem_closedBall_self zero_le_one
      have huniv : Metric.closedBall (0 : W) 1 = parallelepiped (stdOrthonormalBasis ℝ W) :=
        Set.ext fun w => ⟨fun _ => h1 w, fun _ => h2 w⟩
      rw [huniv, OrthonormalBasis.volume_parallelepiped, h0]
      simp [vball]
    · rw [InnerProductSpace.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul]
      rfl
  -- a symmetric square root `T` of `A`
  obtain ⟨T, hT, hTT⟩ := SpherePack.Mach.exists_sqrt_of_nonneg hA (fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le)
  have hquad : ∀ w, inner ℝ (A w) w = ‖T w‖ ^ 2 := fun w => by
    rw [← hTT, LinearMap.comp_apply, hT (T w) w, real_inner_self_eq_norm_sq]
  have hset : {w : W | inner ℝ (A w) w ≤ 1} = T ⁻¹' Metric.closedBall 0 1 := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hquad]
    constructor
    · intro h; nlinarith [norm_nonneg (T w)]
    · intro h; nlinarith [norm_nonneg (T w)]
  have hdetT : LinearMap.det A = LinearMap.det T ^ 2 := by
    rw [← hTT, LinearMap.det_comp, sq]
  have hT0 : LinearMap.det T ≠ 0 := by
    intro h
    rw [hdetT, h] at hdetA
    simp at hdetA
  have hsq : √(LinearMap.det A) = |LinearMap.det T| := by
    rw [hdetT, Real.sqrt_sq_eq_abs]
  refine ⟨hdetA, ?_⟩
  rw [hset, MeasureTheory.Measure.addHaar_preimage_linearMap (μ := volume) hT0, hball, hsq,
    abs_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), inv_mul_eq_div]

/-- `det(1+B)^{-1/2} ≤ exp(-tr B/2 + tr B²/(4(1-ε)))` when the quadratic form of the symmetric
operator `B` is bounded by `ε ≤ 1/2`. -/
theorem inv_sqrt_det_le (B : W →ₗ[ℝ] W) (hB : B.IsSymmetric) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hop : ∀ w, |inner ℝ (B w) w| ≤ ε * ‖w‖ ^ 2) :
    0 < LinearMap.det (1 + B) ∧
      1 / √(LinearMap.det (1 + B)) ≤
        Real.exp (-(LinearMap.trace ℝ W B) / 2 + LinearMap.trace ℝ W (B ∘ₗ B) / (4 * (1 - ε))) := by
  classical
  have hn : finrank ℝ W = finrank ℝ W := rfl
  set b := hB.eigenvectorBasis hn with hbdef
  set μ := hB.eigenvalues hn with hμdef
  have hb : ∀ i, B (b i) = μ i • b i := fun i => by
    have h := hB.apply_eigenvectorBasis hn i
    simp only [RCLike.ofReal_real_eq_id, id] at h
    exact h
  have hbn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hμ : ∀ i, |μ i| ≤ ε := by
    intro i
    have h := hop (b i)
    rwa [hb i, real_inner_smul_left, real_inner_self_eq_norm_sq, hbn i, one_pow, mul_one,
      mul_one] at h
  have hpos : ∀ i, 0 < 1 + μ i := fun i => by
    have := (abs_le.mp (hμ i)).1
    linarith
  have hdet : LinearMap.det (1 + B) = ∏ i, (1 + μ i) := by
    rw [← LinearMap.det_toMatrix b.toBasis, map_add, LinearMap.toMatrix_one,
      hB.toMatrix_eigenvectorBasis hn, ← Matrix.diagonal_one, Matrix.diagonal_add,
      Matrix.det_diagonal]
    simp [hμdef]
  have htr1 : LinearMap.trace ℝ W B = ∑ i, μ i := by
    have := hB.trace_eq_sum_eigenvalues hn
    simpa [hμdef] using this
  have htr2 : LinearMap.trace ℝ W (B ∘ₗ B) = ∑ i, μ i ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply, hb i, map_smul, hb i, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hbn i]
    ring
  have hD : 0 < ∏ i, (1 + μ i) := Finset.prod_pos fun i _ => hpos i
  refine ⟨by rw [hdet]; exact hD, ?_⟩
  rw [hdet, htr1, htr2]
  have hsqrt : √(∏ i, (1 + μ i)) = Real.exp (Real.log (∏ i, (1 + μ i)) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD]
    ring_nf
  rw [hsqrt, one_div, ← Real.exp_neg, Real.exp_le_exp, Real.log_prod (fun i _ => (hpos i).ne')]
  have hsum : ∑ i, (μ i - μ i ^ 2 / (2 * (1 - ε))) ≤ ∑ i, Real.log (1 + μ i) :=
    Finset.sum_le_sum fun i _ => EllAux.le_log_one_add hε (hμ i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  have h4 : (∑ i, μ i ^ 2) / (4 * (1 - ε)) = (∑ i, μ i ^ 2) / (2 * (1 - ε)) / 2 := by
    rw [div_div]; congr 1; ring
  rw [h4]
  linarith

end SpherePack.Ell
