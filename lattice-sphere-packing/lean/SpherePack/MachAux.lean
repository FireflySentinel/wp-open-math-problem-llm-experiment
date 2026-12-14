import SpherePack.Defs

/-!
# Auxiliary linear-algebra lemmas for the ellipsoid machine
-/

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack.Mach

section LinAlg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem IsDeformFamily.linearIndependent {m : ℕ} {H : Fin m → V →ₗ[ℝ] V}
    (hH : IsDeformFamily H) : LinearIndependent ℝ H := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h1 := congrArg (fun A : V →ₗ[ℝ] V => LinearMap.trace ℝ V (A ∘ₗ H l)) hc
  have h2 : (∑ i, c i • H i) ∘ₗ H l = ∑ i, c i • (H i ∘ₗ H l) := by
    ext v; simp
  simp only [h2, map_sum, map_smul, hH.orthonormal, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, LinearMap.zero_comp, map_zero] at h1
  exact h1

theorem IsDeformFamily.card_le {m : ℕ} {H : Fin m → V →ₗ[ℝ] V} (hH : IsDeformFamily H) :
    m ≤ finrank ℝ V * finrank ℝ V := by
  have := (IsDeformFamily.linearIndependent hH).fintype_card_le_finrank
  simpa [Module.finrank_linearMap] using this

/-- Bessel's inequality for the Hilbert–Schmidt orthonormal family `H`. -/
theorem IsDeformFamily.sum_sq_le {m : ℕ} {H : Fin m → V →ₗ[ℝ] V} (hH : IsDeformFamily H)
    (v : V) : ∑ k, (inner ℝ (H k v) v) ^ 2 ≤ ‖v‖ ^ 4 := by
  set y : Fin m → ℝ := fun k => inner ℝ (H k v) v with hy
  set S := ∑ k, y k ^ 2 with hS
  set Y : V →ₗ[ℝ] V := ∑ k, y k • H k with hY
  have hYsymm : Y.IsSymmetric := by
    intro u w
    simp only [hY, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, (hH.symm _) u w]
    simp
  have hYv : inner ℝ (Y v) v = S := by
    simp only [hY, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      inner_smul_left, hS, hy]
    simp [sq]
  have htr : LinearMap.trace ℝ V (Y ∘ₗ Y) = S := by
    have : Y ∘ₗ Y = ∑ k, ∑ l, (y k * y l) • (H k ∘ₗ H l) := by
      ext u
      simp [hY, Finset.smul_sum, smul_smul]
    rw [this]
    simp only [map_sum, map_smul, hH.orthonormal, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hS, sq]
  -- `‖Y v‖² ≤ tr(Y²) ‖v‖²`
  have hYn : ‖Y v‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
    let b := stdOrthonormalBasis ℝ V
    have e1 : ‖Y v‖ ^ 2 = ∑ i, (inner ℝ (Y (b i)) v) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      congr 1; ext i
      rw [real_inner_comm (b i), hYsymm (b i) v, sq]
    have e2 : S = ∑ i, ‖Y (b i)‖ ^ 2 := by
      rw [← htr, LinearMap.trace_eq_sum_inner _ b]
      congr 1; ext i
      rw [LinearMap.comp_apply, ← hYsymm, real_inner_self_eq_norm_sq]
    rw [e1, e2, Finset.sum_mul]
    gcongr with i
    have := abs_real_inner_le_norm (Y (b i)) v
    calc (inner ℝ (Y (b i)) v) ^ 2 = |inner ℝ (Y (b i)) v| ^ 2 := (sq_abs _).symm
      _ ≤ (‖Y (b i)‖ * ‖v‖) ^ 2 := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : S ^ 2 ≤ S * ‖v‖ ^ 4 := by
    have h1 : S ^ 2 ≤ ‖Y v‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← hYv]
      have := abs_real_inner_le_norm (Y v) v
      calc (inner ℝ (Y v) v) ^ 2 = |inner ℝ (Y v) v| ^ 2 := (sq_abs _).symm
        _ ≤ (‖Y v‖ * ‖v‖) ^ 2 := by gcongr
        _ = _ := by ring
    calc S ^ 2 ≤ ‖Y v‖ ^ 2 * ‖v‖ ^ 2 := h1
      _ ≤ S * ‖v‖ ^ 2 * ‖v‖ ^ 2 := by gcongr
      _ = S * ‖v‖ ^ 4 := by ring
  rcases hS0.lt_or_eq with h | h
  · nlinarith
  · rw [← h]; positivity

theorem IsDeformFamily.isSymmetric_sum {m : ℕ} {H : Fin m → V →ₗ[ℝ] V} (hH : IsDeformFamily H)
    (y : Fin m → ℝ) : (∑ k, y k • H k).IsSymmetric := by
  intro u w
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, (hH.symm _) u w]
  simp

theorem IsDeformFamily.trace_sum {m : ℕ} {H : Fin m → V →ₗ[ℝ] V} (hH : IsDeformFamily H)
    (y : Fin m → ℝ) : LinearMap.trace ℝ V (∑ k, y k • H k) = 0 := by
  simp [map_sum, map_smul, hH.trace_zero]

theorem IsDeformFamily.trace_sum_comp {m : ℕ} {H : Fin m → V →ₗ[ℝ] V} (hH : IsDeformFamily H)
    (y : Fin m → ℝ) :
    LinearMap.trace ℝ V ((∑ k, y k • H k) ∘ₗ (∑ k, y k • H k)) = ∑ k, y k ^ 2 := by
  have : (∑ k, y k • H k) ∘ₗ (∑ k, y k • H k) = ∑ k, ∑ l, (y k * y l) • (H k ∘ₗ H l) := by
    ext u
    simp [Finset.smul_sum, smul_smul]
  rw [this]
  simp only [map_sum, map_smul, hH.orthonormal, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sq]

/-- Square root of a positive symmetric operator. -/
theorem exists_sqrt_of_nonneg {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (hpos : ∀ v, 0 ≤ inner ℝ (A v) v) :
    ∃ T : V →ₗ[ℝ] V, T.IsSymmetric ∧ T ∘ₗ T = A := by
  classical
  set b := hA.eigenvectorBasis rfl
  set μ := hA.eigenvalues rfl
  have hAb : ∀ i, A (b i) = μ i • b i := fun i => by
    have := hA.apply_eigenvectorBasis rfl i
    simp only [RCLike.ofReal_real_eq_id, id_eq] at this
    exact this
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    have h := hpos (b i)
    rw [hAb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h
    simpa using h
  let T : V →ₗ[ℝ] V :=
    { toFun := fun v => ∑ i, (√(μ i) * inner ℝ (b i) v) • b i
      map_add' := by
        intro u w
        simp [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp [inner_smul_right, Finset.smul_sum, smul_smul, mul_left_comm] }
  have hT : ∀ v, T v = ∑ i, (√(μ i) * inner ℝ (b i) v) • b i := fun v => rfl
  have hTb : ∀ j, T (b j) = √(μ j) • b j := by
    intro j
    rw [hT]
    simp [orthonormal_iff_ite.mp b.orthonormal]
  refine ⟨T, ?_, ?_⟩
  · intro u w
    simp only [hT, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    congr 1; ext i
    simp [real_inner_comm]; ring
  · apply b.toBasis.ext
    intro j
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, hTb, map_smul, smul_smul, hAb]
    rw [← sq, Real.sq_sqrt (hμ j)]

end LinAlg

theorem finite_inter_closedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] (r : ℝ) :
    ((L : Set V) ∩ closedBall 0 r).Finite := by
  rw [Set.inter_comm]
  refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall ?_
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  rw [← Submodule.coe_toAddSubgroup]
  exact AddSubgroup.isClosed_of_discreteTopology

section Covol

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem covolume_comap_eq (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : V ≃L[ℝ] V) :
    ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) =
      |LinearMap.det (e.symm.toLinearEquiv.toLinearMap)| * ZLattice.covolume L := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let b₀ := b.ofZLatticeBasis ℝ L
  let b' := b.ofZLatticeComap ℝ L e.toLinearEquiv
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume b' b₀,
    ZLattice.covolume_eq_det_mul_measureReal _ volume b b₀]
  have h1 : ((↑) ∘ b' : _ → V) = (e.symm.toLinearEquiv.toLinearMap) ∘ ((↑) ∘ b) := by
    ext i; simp [b']
  have h2 : ((↑) ∘ b : _ → V) = b₀ := by ext i; simp [b₀]
  rw [h1, Module.Basis.det_comp, h2, Module.Basis.det_self]
  simp

end Covol

theorem vball_pos (d : ℕ) : 0 < vball d := by
  unfold vball
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < d / 2 + 1 by positivity)
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  positivity

theorem exp_two_gt : (7 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (7 : ℝ) < 2.7182818283 ^ 2 := by norm_num
    _ < Real.exp 1 ^ 2 := by gcongr

theorem exp_three_gt : (20 : ℝ) < Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (20 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    _ < Real.exp 1 ^ 3 := by gcongr

/-- The bound used for the net constraints. -/
theorem net_aux {D ℓ : ℝ} (hD : 1 ≤ D) (hℓ3 : 3 ≤ ℓ) (hℓD : ℓ ≤ D)
    (hℓ : ℓ ≤ D ^ ((1 : ℝ) / 10) / 1000) :
    2 * (9 : ℝ) ^ D * (4 * ℓ) * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) ≤ 1 := by
  have hDpos : 0 < D := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have hp : 0 ≤ D ^ ((1 : ℝ) / 10) := by positivity
  have e1 : D ^ ((6 : ℝ) / 5) = D ^ ((1 : ℝ) / 10) * D ^ ((11 : ℝ) / 10) := by
    rw [← Real.rpow_add hDpos]; norm_num
  have e2 : D ≤ D ^ ((11 : ℝ) / 10) := by
    calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ D ^ ((11 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have hA : 7 * D ≤ D ^ ((6 : ℝ) / 5) / (128 * ℓ) := by
    rw [le_div_iff₀ (by positivity), e1]
    calc 7 * D * (128 * ℓ) ≤ 7 * D * (128 * (D ^ ((1 : ℝ) / 10) / 1000)) := by gcongr
      _ = 112 / 125 * (D ^ ((1 : ℝ) / 10) * D) := by ring
      _ ≤ D ^ ((1 : ℝ) / 10) * D := by
          have : 0 ≤ D ^ ((1 : ℝ) / 10) * D := by positivity
          linarith
      _ ≤ D ^ ((1 : ℝ) / 10) * D ^ ((11 : ℝ) / 10) := by gcongr
  have h9 : (9 : ℝ) ^ D ≤ Real.exp (3 * D) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [exp_three_gt]) hDpos.le
  have hℓe : ℓ ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hX : Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ)) ≤ Real.exp (-(7 * D)) := by
    apply Real.exp_le_exp.2
    rw [neg_div]
    linarith
  calc 2 * (9 : ℝ) ^ D * (4 * ℓ) * Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * ℓ))
      ≤ 2 * Real.exp (3 * D) * (4 * Real.exp D) * Real.exp (-(7 * D)) := by gcongr
    _ = 8 * Real.exp (-(3 * D)) := by
        rw [show 2 * Real.exp (3 * D) * (4 * Real.exp D) * Real.exp (-(7 * D)) =
          8 * (Real.exp (3 * D) * Real.exp D * Real.exp (-(7 * D))) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ 8 * Real.exp (-3) := by gcongr; linarith
    _ ≤ 1 := by
        rw [Real.exp_neg]
        have := exp_three_gt
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith

theorem exp_two_lt : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
    _ < 8 := by norm_num

section Bump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Lipschitz bump `min 1 (max 0 (d + 1 - d ‖x‖))`: `1` on the closed unit ball, `0` outside
radius `1 + 1/d`. -/
def bump (d : ℝ) (x : E) : ℝ := min 1 (max 0 (d + 1 - d * ‖x‖))

omit [FiniteDimensional ℝ E] in
lemma bump_nonneg (d : ℝ) (x : E) : 0 ≤ bump d x := le_min zero_le_one (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
lemma bump_le_one (d : ℝ) (x : E) : bump d x ≤ 1 := min_le_left _ _

omit [FiniteDimensional ℝ E] in
lemma bump_eq_one {d : ℝ} (hd : 0 ≤ d) {x : E} (hx : ‖x‖ ≤ 1) : bump d x = 1 := by
  unfold bump
  apply min_eq_left
  apply le_max_of_le_right
  have := mul_le_mul_of_nonneg_left hx hd
  linarith

omit [FiniteDimensional ℝ E] in
lemma bump_eq_zero {d : ℝ} (hd : 0 < d) {x : E} (hx : 1 + 1 / d ≤ ‖x‖) : bump d x = 0 := by
  unfold bump
  have : d + 1 - d * ‖x‖ ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hx hd.le
    rw [mul_add, mul_one, mul_one_div_cancel hd.ne'] at this
    linarith
  rw [max_eq_left this, min_eq_right zero_le_one]

omit [FiniteDimensional ℝ E] in
lemma bump_lipschitz {d : ℝ} (hd : 0 ≤ d) : LipschitzWith (Real.toNNReal d) (bump (E := E) d) := by
  have hlin : LipschitzWith (Real.toNNReal d) (fun v : E => d + 1 - d * ‖v‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    rw [Real.dist_eq, Real.coe_toNNReal _ hd, dist_eq_norm]
    rw [show d + 1 - d * ‖u‖ - (d + 1 - d * ‖w‖) = d * (‖w‖ - ‖u‖) by ring, abs_mul,
      abs_of_nonneg hd]
    gcongr
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u w
  exact (hlin.const_max 0).const_min 1

variable [MeasurableSpace E] [BorelSpace E]

lemma integrable_of_vanish {f : E → ℝ} (hf : Continuous f) (r : ℝ)
    (h : ∀ x, r < ‖x‖ → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E) r)
    (fun x hx => h x (by simpa [mem_closedBall_zero_iff] using hx)))

lemma integral_bump_le [Nontrivial E] {d : ℕ} (hd : 1 ≤ d) (hE : finrank ℝ E ≤ d) :
    ∫ x : E, bump (d : ℝ) x ≤ Real.exp 1 * vball (finrank ℝ E) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < d := by linarith
  have hr : (0 : ℝ) ≤ 1 + 1 / d := by positivity
  have hvb := vball_pos (finrank ℝ E)
  have hle : ∀ v, bump (d : ℝ) v ≤ (closedBall (0 : E) (1 + 1 / d)).indicator 1 v := by
    intro v
    by_cases hv : v ∈ closedBall (0 : E) (1 + 1 / d)
    · rw [Set.indicator_of_mem hv]; exact bump_le_one _ v
    · rw [Set.indicator_of_notMem hv, bump_eq_zero hDpos]
      rw [mem_closedBall_zero_iff, not_le] at hv
      exact hv.le
  have hind : Integrable ((closedBall (0 : E) (1 + 1 / d)).indicator (1 : E → ℝ)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne)
  calc ∫ v, bump (d : ℝ) v ≤ ∫ v, (closedBall (0 : E) (1 + 1 / d)).indicator 1 v :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (bump_nonneg _)) hind
          (Filter.Eventually.of_forall hle)
    _ = volume.real (closedBall (0 : E) (1 + 1 / d)) :=
        integral_indicator_one measurableSet_closedBall
    _ = (1 + 1 / d) ^ finrank ℝ E * vball (finrank ℝ E) := by
        have hv : volume (closedBall (0 : E) (1 + 1 / d)) =
            ENNReal.ofReal (1 + 1 / d) ^ finrank ℝ E * ENNReal.ofReal (vball (finrank ℝ E)) :=
          InnerProductSpace.volume_closedBall _ _
        rw [measureReal_def, hv, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hvb.le]
    _ ≤ (1 + 1 / d) ^ d * vball (finrank ℝ E) := by
        gcongr
        · have : (0 : ℝ) ≤ 1 / d := by positivity
          linarith
    _ ≤ Real.exp 1 * vball (finrank ℝ E) := by
        gcongr
        calc (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / d)) ^ d :=
              pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp

end Bump

theorem asymp_facts : ∃ d₂ : ℕ, ∀ d : ℕ, d₂ ≤ d →
    3 ≤ Real.log d ∧ 40 * Real.log d ≤ (d : ℝ) ^ ((1 : ℝ) / 3) ∧
    2 * (9 : ℝ) ^ d * (4 * Real.log d) *
      Real.exp (-((d : ℝ) ^ ((6 : ℝ) / 5)) / (128 * Real.log d)) ≤ 1 := by
  have h1 : ∀ᶠ D : ℝ in Filter.atTop, 3 ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually_ge_atTop 3
  have hb : ∀ r c : ℝ, 0 < r → 0 < c →
      ∀ᶠ D : ℝ in Filter.atTop, Real.log D ≤ c * D ^ r := by
    intro r c hr hc
    filter_upwards [(isLittleO_log_rpow_atTop hr).bound hc, Filter.eventually_ge_atTop 1]
      with D hD hD1
    rwa [Real.norm_of_nonneg (Real.log_nonneg hD1),
      Real.norm_of_nonneg (by positivity)] at hD
  have h2 : ∀ᶠ D : ℝ in Filter.atTop, 40 * Real.log D ≤ D ^ ((1 : ℝ) / 3) := by
    filter_upwards [hb (1 / 3) (1 / 40) (by norm_num) (by norm_num)] with D hD
    linarith
  have h4 : ∀ᶠ D : ℝ in Filter.atTop, 2 * (9 : ℝ) ^ D * (4 * Real.log D) *
      Real.exp (-(D ^ ((6 : ℝ) / 5)) / (128 * Real.log D)) ≤ 1 := by
    filter_upwards [h1, hb (1 / 10) (1 / 1000) (by norm_num) (by norm_num),
      Filter.eventually_ge_atTop 1] with D hl3 hl hD1
    refine net_aux hD1 hl3 ?_ (by linarith)
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < D)]
  obtain ⟨d₂, hd₂⟩ := Filter.eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and h4)))
  refine ⟨d₂, fun d hd => ?_⟩
  obtain ⟨a, b, c⟩ := hd₂ d hd
  refine ⟨a, b, ?_⟩
  rwa [Real.rpow_natCast] at c

end SpherePack.Mach
