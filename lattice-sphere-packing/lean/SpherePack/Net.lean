import Mathlib

/-!
# Nets on the unit sphere and the log-determinant bound
-/

open Real Module
noncomputable section
namespace SpherePack

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Net

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace NetAux

/-- Volume bound: a `1/4`-separated subset of the unit sphere has at most `9^d` points. -/
lemma card_le_of_sphere_separated (T : Finset V) (hT : ∀ x ∈ T, ‖x‖ = 1)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) / 4 < ‖x - y‖) :
    (T.card : ℝ) ≤ 9 ^ finrank ℝ V := by
  borelize V
  let μ : Measure V := Measure.addHaar
  let δ : ℝ := 1 / 8
  let ρ : ℝ := 9 / 8
  have δpos : 0 < δ := by norm_num [δ]
  have ρpos : 0 < ρ := by norm_num [ρ]
  set A := ⋃ c ∈ T, ball (c : V) δ with hA
  have D : Set.Pairwise (T : Set V) (Function.onFun Disjoint fun c => ball (c : V) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := h c hc d hd hcd
    norm_num [δ]
    linarith
  have A_subset : A ⊆ ball (0 : V) ρ := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right, hT x hx]
    norm_num [δ, ρ]
  have I : (T.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ V) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ V) * μ (ball 0 1) :=
    calc
      (T.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ V) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ δpos]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : V) ρ) := measure_mono A_subset
      _ = ENNReal.ofReal (ρ ^ finrank ℝ V) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ ρpos]
  have J : (T.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ V) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ V) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  have K := ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg δpos.le _)] at K
  have hρδ : ρ ^ finrank ℝ V = 9 ^ finrank ℝ V * δ ^ finrank ℝ V := by
    rw [← mul_pow]; norm_num [ρ, δ]
  rw [hρδ] at K
  exact le_of_mul_le_mul_right K (pow_pos δpos _)

/-- The packing number of the unit sphere at scale `1/4` is at most `9^d`. -/
lemma packingNumber_sphere_le :
    packingNumber (1 / 4 : ℝ≥0) (sphere (0 : V) 1) ≤ ((9 ^ finrank ℝ V : ℕ) : ℕ∞) := by
  simp only [packingNumber]
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  by_contra hlt
  push Not at hlt
  have hle : (((9 ^ finrank ℝ V + 1 : ℕ)) : ℕ∞) ≤ C.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr hlt
  obtain ⟨T, hTC, hTcard⟩ := Set.exists_subset_encard_eq hle
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  have hcard : hTfin.toFinset.card = 9 ^ finrank ℝ V + 1 := by
    rw [hTfin.encard_eq_coe_toFinset_card] at hTcard
    exact_mod_cast hTcard
  have key := card_le_of_sphere_separated hTfin.toFinset
    (fun x hx => by
      have := hC (hTC ((Set.Finite.mem_toFinset hTfin).mp hx))
      simpa using this)
    (fun x hx y hy hxy => by
      have h : ((1 / 4 : ℝ≥0) : ℝ≥0∞) < edist x y :=
        hsep (hTC ((Set.Finite.mem_toFinset hTfin).mp hx))
          (hTC ((Set.Finite.mem_toFinset hTfin).mp hy)) hxy
      rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at h
      have h4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
      rw [h4] at h
      exact h)
  rw [hcard] at key
  push_cast at key
  linarith

/-- A `1/4`-net of the unit sphere controls quadratic forms of symmetric operators. -/
lemma quad_le_of_net {S : Set V} (hS : ∀ v : V, ‖v‖ = 1 → ∃ x ∈ S, ‖v - x‖ ≤ 1 / 4)
    (hS1 : ∀ x ∈ S, ‖x‖ = 1) (X : V →ₗ[ℝ] V) (hX : X.IsSymmetric) (c : ℝ)
    (hc : ∀ x ∈ S, |inner ℝ (X x) x| ≤ c) (v : V) :
    |inner ℝ (X v) v| ≤ 2 * c * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne : (sphere (0 : V) 1).Nonempty := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hvn.ne']⟩
  have hcont : Continuous fun w : V => |inner ℝ (X w) w| :=
    continuous_abs.comp ((LinearMap.continuous_of_finiteDimensional X).inner continuous_id)
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn hne hcont.continuousOn
  set M := |inner ℝ (X w₀) w₀| with hMdef
  have hM0 : 0 ≤ M := abs_nonneg _
  have hw₀n : ‖w₀‖ = 1 := by simpa using hw₀
  have hhom : ∀ (r : ℝ) (w : V), inner ℝ (X (r • w)) (r • w) = r ^ 2 * inner ℝ (X w) w := by
    intro r w
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hM : ∀ w : V, |inner ℝ (X w) w| ≤ M * ‖w‖ ^ 2 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : ‖w‖⁻¹ • w ∈ sphere (0 : V) 1 := by simp [norm_smul, hwn.ne']
    have h1 : |inner ℝ (X (‖w‖⁻¹ • w)) (‖w‖⁻¹ • w)| ≤ M := isMaxOn_iff.mp hmax _ hu
    rw [hhom, abs_mul, abs_of_nonneg (by positivity)] at h1
    have h2 : |inner ℝ (X w) w| = ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * |inner ℝ (X w) w|) := by
      field_simp
    rw [h2, mul_comm M]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpol : ∀ a b : V, 2 * |inner ℝ (X a) b| ≤ M * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have hsym : inner ℝ (X b) a = inner ℝ (X a) b := by rw [hX b a, real_inner_comm]
    have key : 4 * inner ℝ (X a) b =
        inner ℝ (X (a + b)) (a + b) - inner ℝ (X (a - b)) (a - b) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      rw [hsym]
      ring
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have h1 := abs_le.mp (hM (a + b))
    have h2 := abs_le.mp (hM (a - b))
    have h3 : M * ‖a + b‖ ^ 2 + M * ‖a - b‖ ^ 2 = 2 * M * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [← mul_add, hpar]
      ring
    have h4 : |inner ℝ (X a) b| ≤ (M * ‖a + b‖ ^ 2 + M * ‖a - b‖ ^ 2) / 4 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [h3] at h4
    linarith
  -- the key step at the maximiser `w₀`
  obtain ⟨x, hxS, hx⟩ := hS w₀ hw₀n
  have hxn : ‖x‖ = 1 := hS1 x hxS
  have hid : inner ℝ (X ((8 : ℝ) • (w₀ - x))) (w₀ + x) =
      8 * (inner ℝ (X w₀) w₀ - inner ℝ (X x) x) := by
    have hs : inner ℝ (X x) w₀ = inner ℝ (X w₀) x := by rw [hX x w₀, real_inner_comm]
    simp only [map_smul, map_sub, real_inner_smul_left, inner_sub_left, inner_add_right]
    rw [hs]
    ring
  have hb : ‖w₀ + x‖ ^ 2 ≤ 4 := by
    have : ‖w₀ + x‖ ≤ 2 := by
      calc ‖w₀ + x‖ ≤ ‖w₀‖ + ‖x‖ := norm_add_le _ _
        _ = 2 := by rw [hw₀n, hxn]; norm_num
    nlinarith [norm_nonneg (w₀ + x)]
  have ha : ‖(8 : ℝ) • (w₀ - x)‖ ^ 2 ≤ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8), mul_pow]
    nlinarith [norm_nonneg (w₀ - x)]
  have h1 := hpol ((8 : ℝ) • (w₀ - x)) (w₀ + x)
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  have h2 : M * (‖(8 : ℝ) • (w₀ - x)‖ ^ 2 + ‖w₀ + x‖ ^ 2) ≤ M * 8 :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  have h3 : |inner ℝ (X w₀) w₀ - inner ℝ (X x) x| ≤ M / 2 := by linarith
  have h4 : M ≤ 2 * c := by
    have h5 : M ≤ |inner ℝ (X x) x| + |inner ℝ (X w₀) w₀ - inner ℝ (X x) x| := by
      rw [hMdef]
      calc |inner ℝ (X w₀) w₀| = |inner ℝ (X x) x + (inner ℝ (X w₀) w₀ - inner ℝ (X x) x)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [hc x hxS]
  calc |inner ℝ (X v) v| ≤ M * ‖v‖ ^ 2 := hM v
    _ ≤ 2 * c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)

end NetAux

/-- A `1/4`-net of the unit sphere with at most `9^d` points controls quadratic forms of
symmetric operators. -/
theorem exists_sphere_net : ∃ S : Finset V, (∀ x ∈ S, ‖x‖ = 1) ∧ (S.card : ℝ) ≤ 9 ^ finrank ℝ V ∧
    ∀ (X : V →ₗ[ℝ] V), X.IsSymmetric → ∀ c : ℝ, (∀ x ∈ S, |inner ℝ (X x) x| ≤ c) →
      ∀ v : V, |inner ℝ (X v) v| ≤ 2 * c * ‖v‖ ^ 2 := by
  have hP := NetAux.packingNumber_sphere_le (V := V)
  have hPtop : packingNumber (1 / 4 : ℝ≥0) (sphere (0 : V) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hP
  set N := maximalSeparatedSet (1 / 4 : ℝ≥0) (sphere (0 : V) 1) with hN
  have hNfin : N.Finite :=
    Set.encard_ne_top_iff.mp (by rw [hN, encard_maximalSeparatedSet hPtop]; exact hPtop)
  have hcov : IsCover (1 / 4 : ℝ≥0) (sphere (0 : V) 1) N := isCover_maximalSeparatedSet hPtop
  have hNsub : N ⊆ sphere 0 1 := maximalSeparatedSet_subset
  have hN1 : ∀ x ∈ N, ‖x‖ = 1 := fun x hx => by simpa using hNsub hx
  refine ⟨hNfin.toFinset, fun x hx => hN1 x ((Set.Finite.mem_toFinset hNfin).mp hx), ?_, ?_⟩
  · have h1 : ((hNfin.toFinset.card : ℕ) : ℕ∞) ≤ ((9 ^ finrank ℝ V : ℕ) : ℕ∞) := by
      rw [← hNfin.encard_eq_coe_toFinset_card, hN, encard_maximalSeparatedSet hPtop]
      exact hP
    have h2 : hNfin.toFinset.card ≤ 9 ^ finrank ℝ V := by exact_mod_cast h1
    exact_mod_cast h2
  · intro X hX c hc v
    refine NetAux.quad_le_of_net (S := N) ?_ hN1 X hX c
      (fun x hx => hc x ((Set.Finite.mem_toFinset hNfin).mpr hx)) v
    intro w hw
    have hw' : w ∈ sphere (0 : V) 1 := by simpa using hw
    obtain ⟨y, hyN, hy⟩ := hcov hw'
    refine ⟨y, hyN, ?_⟩
    have hy' : edist w y ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := hy
    rw [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist, dist_eq_norm] at hy'
    have h4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [h4] at hy'
    exact hy'

end Net

section LogDet

namespace NetAux

/-- `log (1 + x) ≤ x - (1 - κ) x² / 2` for `|x| ≤ κ ≤ 1/2`. -/
lemma log_one_add_le {κ x : ℝ} (hκ : κ ≤ 1 / 2) (hx : |x| ≤ κ) :
    Real.log (1 + x) ≤ x - (1 - κ) * x ^ 2 / 2 := by
  have hκ0 : 0 ≤ κ := (abs_nonneg x).trans hx
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases le_or_gt 0 x with h0 | h0
  · have hy : 0 ≤ x - (1 - κ) * x ^ 2 / 2 := by nlinarith
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hy)
    have key : 0 ≤ κ - (1 - κ) * x := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) key, sq_nonneg (x * ((1 - κ) * x / 2))]
  · have hμ : |-x| < 1 := by rw [abs_neg, abs_of_neg h0]; linarith
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hμ
    have h2 := sum_le_hasSum (Finset.range 2)
      (fun n _ => div_nonneg (pow_nonneg (by linarith) _) (by positivity)) hs
    norm_num [Finset.sum_range_succ] at h2
    nlinarith [mul_nonneg hκ0 (sq_nonneg x)]

end NetAux

/-- `-log det (1 + X) ≥ (1-κ) ‖X‖²_HS / 2` for a traceless symmetric `X` of operator norm `≤ κ ≤ 1/2`. -/
theorem log_det_le {X : V →ₗ[ℝ] V} (hX : X.IsSymmetric) (htr : LinearMap.trace ℝ V X = 0)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hop : ∀ v, |inner ℝ (X v) v| ≤ κ * ‖v‖ ^ 2) :
    0 < LinearMap.det (1 + X) ∧
    Real.log (LinearMap.det (1 + X)) ≤ -(1 - κ) * LinearMap.trace ℝ V (X ∘ₗ X) / 2 := by
  classical
  have hn : finrank ℝ V = finrank ℝ V := rfl
  set b := hX.eigenvectorBasis hn with hbdef
  set μ := hX.eigenvalues hn with hμdef
  have hb : ∀ i, X (b i) = μ i • b i := fun i => by
    have h := hX.apply_eigenvectorBasis hn i
    simp only [RCLike.ofReal_real_eq_id, id] at h
    exact h
  have hbn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hμ : ∀ i, |μ i| ≤ κ := by
    intro i
    have h := hop (b i)
    rwa [hb i, real_inner_smul_left, real_inner_self_eq_norm_sq, hbn i, one_pow, mul_one,
      mul_one] at h
  have hpos : ∀ i, 0 < 1 + μ i := fun i => by
    have := (abs_le.mp (hμ i)).1
    linarith
  have hdet : LinearMap.det (1 + X) = ∏ i, (1 + μ i) := by
    rw [← LinearMap.det_toMatrix b.toBasis, map_add, LinearMap.toMatrix_one,
      hX.toMatrix_eigenvectorBasis hn, ← Matrix.diagonal_one, Matrix.diagonal_add,
      Matrix.det_diagonal]
    simp [hμdef]
  have hsum : ∑ i, μ i = 0 := by
    have := hX.trace_eq_sum_eigenvalues hn
    rw [htr] at this
    simpa [hμdef] using this.symm
  have htr2 : LinearMap.trace ℝ V (X ∘ₗ X) = ∑ i, μ i ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply, hb i, map_smul, hb i, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hbn i]
    ring
  refine ⟨by rw [hdet]; exact Finset.prod_pos fun i _ => hpos i, ?_⟩
  rw [hdet, Real.log_prod (fun i _ => (hpos i).ne'), htr2]
  calc ∑ i, Real.log (1 + μ i) ≤ ∑ i, (μ i - (1 - κ) * μ i ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ => NetAux.log_one_add_le hκ (hμ i)
    _ = ∑ i, μ i - (1 - κ) * (∑ i, μ i ^ 2) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    _ = -(1 - κ) * (∑ i, μ i ^ 2) / 2 := by rw [hsum]; ring

end LogDet

end SpherePack
