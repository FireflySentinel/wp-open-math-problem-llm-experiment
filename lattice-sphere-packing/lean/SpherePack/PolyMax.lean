import SpherePack.Potential
import SpherePack.PotCalc

/-!
# Lemma 3.1: the maximum principle on a polytope

`Pt t y = erfc (y / (2√t))` and `Ft t y = ∫₀ᵗ Pt u y du` are the functions `φ_t`, `Φ_t` of the paper.
-/

open Real Module
noncomputable section
namespace SpherePack

namespace PolyMaxAux

open MeasureTheory Set Filter Topology PotCalc

/-! ### Continuity of `P_t` and `F_t` -/

lemma pm_continuous_Pt_y (t : ℝ) : Continuous fun y => Pt t y := by
  unfold Pt
  exact pc_continuous_erfc.comp (continuous_id.div_const _)

lemma pm_continuousAt_Pt_t {t : ℝ} (ht : 0 < t) (y : ℝ) : ContinuousAt (fun u => Pt u y) t := by
  unfold Pt
  have h2 : 2 * √t ≠ 0 := by positivity
  exact pc_continuous_erfc.continuousAt.comp
    (continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt) h2)

lemma pm_Ft_sub_abs_le (t t' y : ℝ) : |Ft t y - Ft t' y| ≤ 2 * |t - t'| := by
  unfold Ft
  rw [intervalIntegral.integral_interval_sub_left (pc_intervalIntegrable_Pt y 0 t)
    (pc_intervalIntegrable_Pt y 0 t')]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t') (b := t) (C := 2)
    (f := fun u => Pt u y) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pc_Pt_nonneg _ _)]
      exact erfc_le_two _)
  rwa [Real.norm_eq_abs] at h

lemma pm_continuous_Ft_y (t : ℝ) : Continuous fun y => Ft t y := by
  unfold Ft
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 2)
    (fun y => (pc_measurable_Pt_left y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun u _ => ?_) intervalIntegrable_const
    (ae_of_all _ fun u _ => pm_continuous_Pt_y u)
  rw [Real.norm_eq_abs, abs_of_nonneg (pc_Pt_nonneg _ _)]
  exact erfc_le_two _

lemma pm_continuous_Ft : Continuous fun p : ℝ × ℝ => Ft p.1 p.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨t0, y0⟩ ε hε
  obtain ⟨η, hη, hy⟩ := Metric.continuous_iff.1 (pm_continuous_Ft_y t0) y0 (ε / 2) (by linarith)
  refine ⟨min η (ε / 4), lt_min hη (by linarith), ?_⟩
  rintro ⟨t, y⟩ h
  rw [Prod.dist_eq] at h
  have h1 : dist t t0 < ε / 4 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_right _ _))
  have h2 : dist y y0 < η := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_left _ _))
  have h3 := hy y h2
  rw [Real.dist_eq] at h1 h3 ⊢
  have h4 := pm_Ft_sub_abs_le t t0 y
  calc |Ft t y - Ft t0 y0| ≤ |Ft t y - Ft t0 y| + |Ft t0 y - Ft t0 y0| := abs_sub_le _ _ _
    _ < ε := by linarith

/-! ### The time inequality -/

lemma pm_time {J : Type*} [Fintype J] (y : J → ℝ) (hy : ∀ j, 0 ≤ y j) {t K : ℝ} (ht : 0 < t)
    (hle : ∀ h ∈ Ioo 0 t, ∑ j, (Ft t (y j) - Ft (t - h) (y j)) ≤ K * h) :
    ∑ j, Pt t (y j) ≤ K := by
  have hev : ∀ᶠ h in 𝓝[>] (0:ℝ), ∑ j, Pt (t - h) (y j) ≤ K := by
    filter_upwards [Ioo_mem_nhdsGT ht] with h hh
    have hh0 : 0 < h := hh.1
    have hsum : h * ∑ j, Pt (t - h) (y j) ≤ ∑ j, (Ft t (y j) - Ft (t - h) (y j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => pc_Ft_sub_ge (by linarith [hh.2]) hh0.le (hy j)
    have := (hsum.trans (hle h hh))
    nlinarith
  have htend : Tendsto (fun h => ∑ j, Pt (t - h) (y j)) (𝓝[>] (0:ℝ)) (𝓝 (∑ j, Pt t (y j))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have hlin : Tendsto (fun h : ℝ => t - h) (𝓝 0) (𝓝 t) :=
      (continuous_const.sub continuous_id).tendsto' 0 t (by simp)
    exact ((pm_continuousAt_Pt_t ht (y j)).tendsto.comp hlin).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend hev

/-! ### The space inequality along a face -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma pm_space {J : Type*} [Fintype J] (a : J → F) (ha : ∀ j, ‖a j‖ = 1) (b : J → ℝ)
    {t : ℝ} (ht : 0 < t) {x e : F} (hx : ∀ j, inner ℝ (a j) x ≤ b j) (he : ‖e‖ = 1)
    (hJ : ∀ j, b j - inner ℝ (a j) x = 0 → inner ℝ (a j) e = 0)
    (hmax : ∀ z : F, (∀ j, inner ℝ (a j) z ≤ b j) →
      ‖z‖ ^ 2 / 2 - ∑ j, Ft t (b j - inner ℝ (a j) z) ≤
        ‖x‖ ^ 2 / 2 - ∑ j, Ft t (b j - inner ℝ (a j) x)) :
    1 ≤ ∑ j, inner ℝ (a j) e ^ 2 * Pt t (b j - inner ℝ (a j) x) := by
  set y : J → ℝ := fun j => b j - inner ℝ (a j) x with hydef
  set c : J → ℝ := fun j => inner ℝ (a j) e with hcdef
  have hy : ∀ j, 0 ≤ y j := fun j => by simp only [hydef]; linarith [hx j]
  have hc1 : ∀ j, |c j| ≤ 1 := fun j => by
    have := abs_real_inner_le_norm (a j) e
    rwa [ha j, he, one_mul] at this
  -- for small `ε > 0` the segment `x ± ε e` stays in the polytope
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ∀ j, ε * |c j| ≤ y j := by
    suffices hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, ε * |c j| ≤ y j by
      filter_upwards [self_mem_nhdsWithin, hall] with ε hε h
      exact ⟨hε, h⟩
    rw [Filter.eventually_all]
    intro j
    rcases (hy j).eq_or_lt with h0 | hpos
    · have hc0 : c j = 0 := hJ j h0.symm
      exact Eventually.of_forall fun ε => by rw [hc0, abs_zero, mul_zero]; exact (hy j)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with ε hε hεy
      have hε0 : 0 < ε := hε
      have hεy' : ε < y j := hεy
      calc ε * |c j| ≤ ε * 1 := mul_le_mul_of_nonneg_left (hc1 j) hε0.le
        _ ≤ y j := by linarith
  have hev2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 1 ≤ ∑ j, c j ^ 2 * Pt t (y j - ε * |c j|) := by
    filter_upwards [hev] with ε ⟨hε0, hεy⟩
    have hinp : ∀ j, inner ℝ (a j) (x + ε • e) = inner ℝ (a j) x + ε * c j := fun j => by
      rw [inner_add_right, real_inner_smul_right]
    have hinm : ∀ j, inner ℝ (a j) (x - ε • e) = inner ℝ (a j) x - ε * c j := fun j => by
      rw [inner_sub_right, real_inner_smul_right]
    have hmemp : ∀ j, inner ℝ (a j) (x + ε • e) ≤ b j := fun j => by
      rw [hinp]
      have h1 := hεy j
      have h2 : ε * c j ≤ ε * |c j| := mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
      simp only [hydef] at h1
      linarith
    have hmemm : ∀ j, inner ℝ (a j) (x - ε • e) ≤ b j := fun j => by
      rw [hinm]
      have h1 := hεy j
      have h2 : -(ε * c j) ≤ ε * |c j| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε0.le
      simp only [hydef] at h1
      linarith
    have hp := hmax _ hmemp
    have hm := hmax _ hmemm
    simp only [hinp, hinm] at hp hm
    have hnorm : ‖x + ε • e‖ ^ 2 + ‖x - ε • e‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ε ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε0, he]
      ring
    have hsd : ∀ j, Ft t (b j - (inner ℝ (a j) x + ε * c j)) + Ft t (b j - (inner ℝ (a j) x - ε * c j))
        - 2 * Ft t (b j - inner ℝ (a j) x) ≤ ε ^ 2 * (c j ^ 2 * Pt t (y j - ε * |c j|)) := by
      intro j
      have habs : |ε * c j| ≤ y j := by rw [abs_mul, abs_of_pos hε0]; exact hεy j
      have h := pc_Ft_second_diff (τ := t) (y := y j) (δ := ε * c j) ht habs
      have e1 : b j - (inner ℝ (a j) x + ε * c j) = y j - ε * c j := by simp only [hydef]; ring
      have e2 : b j - (inner ℝ (a j) x - ε * c j) = y j + ε * c j := by simp only [hydef]; ring
      rw [e1, e2, abs_mul, abs_of_pos hε0] at *
      calc Ft t (y j - ε * c j) + Ft t (y j + ε * c j) - 2 * Ft t (b j - inner ℝ (a j) x)
          = Ft t (y j + ε * c j) + Ft t (y j - ε * c j) - 2 * Ft t (y j) := by
            simp only [hydef]; ring
        _ ≤ (ε * c j) ^ 2 * Pt t (y j - ε * |c j|) := h
        _ = ε ^ 2 * (c j ^ 2 * Pt t (y j - ε * |c j|)) := by ring
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hsd j
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hε2 : 0 < ε ^ 2 := by positivity
    have hkey : ε ^ 2 * 1 ≤ ε ^ 2 * ∑ j, c j ^ 2 * Pt t (y j - ε * |c j|) := by
      nlinarith
    exact le_of_mul_le_mul_left hkey hε2
  have htend : Tendsto (fun ε => ∑ j, c j ^ 2 * Pt t (y j - ε * |c j|)) (𝓝[>] (0:ℝ))
      (𝓝 (∑ j, c j ^ 2 * Pt t (y j))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have hcont : Continuous fun ε : ℝ => c j ^ 2 * Pt t (y j - ε * |c j|) :=
      continuous_const.mul ((pm_continuous_Pt_y t).comp
        (continuous_const.sub (continuous_id.mul continuous_const)))
    have := hcont.tendsto 0
    simp only [zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend hev2

/-! ### Combining the two inequalities -/

lemma pm_combine [FiniteDimensional ℝ F] {J : Type*} [Fintype J] (a : J → F)
    (ha : ∀ j, ‖a j‖ = 1) (y : J → ℝ) {t δ : ℝ} (hδ : 0 < δ)
    (htime : ∑ j, Pt t (y j) ≤ (finrank ℝ F : ℝ) - δ)
    (hspace : ∀ e : F, ‖e‖ = 1 → (∀ j, y j = 0 → inner ℝ (a j) e = 0) →
      1 ≤ ∑ j, inner ℝ (a j) e ^ 2 * Pt t (y j)) : False := by
  classical
  let J' := {j // y j = 0}
  let L : F →ₗ[ℝ] (J' → ℝ) := LinearMap.pi fun j : J' => innerₛₗ ℝ (a j.1)
  let E : Submodule ℝ F := LinearMap.ker L
  have hL : ∀ v : F, v ∈ E → ∀ j, y j = 0 → inner ℝ (a j) v = 0 := by
    intro v hv j hj
    have h := congrFun (LinearMap.mem_ker.1 hv) ⟨j, hj⟩
    simpa [L] using h
  -- dimension count: `dim E + #J ≥ q`
  have hrank : finrank ℝ F ≤ finrank ℝ E + Fintype.card J' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fintype_fun_eq_card] at h2
    change finrank ℝ (LinearMap.range L) + finrank ℝ E = finrank ℝ F at h1
    omega
  have hcardJ : (Fintype.card J' : ℝ) = ∑ j, if y j = 0 then (1:ℝ) else 0 := by
    rw [Finset.sum_boole, Fintype.card_subtype]
  -- an orthonormal basis of `E`
  let B := stdOrthonormalBasis ℝ E
  let v : Fin (finrank ℝ E) → F := fun k => (B k : F)
  have hv : Orthonormal ℝ v := B.orthonormal.comp_linearIsometry E.subtypeₗᵢ
  have hvE : ∀ k, v k ∈ E := fun k => (B k).2
  have hspace' : ∀ k, 1 ≤ ∑ j, inner ℝ (a j) (v k) ^ 2 * Pt t (y j) :=
    fun k => hspace (v k) (hv.1 k) (hL (v k) (hvE k))
  have hsumk := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hspace' k
  rw [Finset.sum_comm] at hsumk
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul] at hsumk
  -- termwise comparison
  have hterm : ∀ j, (∑ k, inner ℝ (a j) (v k) ^ 2) * Pt t (y j) + (if y j = 0 then 1 else 0)
      ≤ Pt t (y j) := by
    intro j
    by_cases hj : y j = 0
    · have h0 : ∀ k, inner ℝ (a j) (v k) = 0 := fun k => hL (v k) (hvE k) j hj
      simp only [h0, hj, ite_true]
      simp [Pt, erfc_zero]
    · simp only [hj, ite_false, add_zero]
      have hb : ∑ k, inner ℝ (a j) (v k) ^ 2 ≤ 1 := by
        have h := hv.sum_inner_products_le (x := a j) (s := Finset.univ)
        rw [ha j, one_pow] at h
        refine le_trans (le_of_eq ?_) h
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
      have hP := pc_Pt_nonneg t (y j)
      nlinarith
  have htot := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_add_distrib, ← hcardJ] at htot
  have hrank' : (finrank ℝ F : ℝ) ≤ (finrank ℝ E : ℝ) + (Fintype.card J' : ℝ) := by
    exact_mod_cast hrank
  linarith

end PolyMaxAux

open PolyMaxAux in
/-- Lemma 3.1. Let `C` be a bounded polytope in a Euclidean space of dimension `q`, given by
inequalities `⟪a j, x⟫ ≤ b j` with `‖a j‖ = 1` and `b j > 0`. For every `s > 0`,
`max_{x ∈ C} ‖x‖²/2 ≥ q s - ∑ⱼ Φ_s(b j)`. -/
theorem polytope_max {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {J : Type*} [Fintype J] (a : J → F) (ha : ∀ j, ‖a j‖ = 1)
    (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (hbdd : Bornology.IsBounded {x : F | ∀ j, inner ℝ (a j) x ≤ b j}) {s : ℝ} (hs : 0 < s) :
    ∃ x : F, (∀ j, inner ℝ (a j) x ≤ b j) ∧
      (finrank ℝ F : ℝ) * s - ∑ j, Ft s (b j) ≤ ‖x‖ ^ 2 / 2 := by
  classical
  set q : ℝ := (finrank ℝ F : ℝ) with hq
  set C : Set F := {x : F | ∀ j, inner ℝ (a j) x ≤ b j} with hCdef
  have hCc : IsClosed C := by
    rw [hCdef, Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hCK : IsCompact C := Metric.isCompact_of_isClosed_isBounded hCc hbdd
  have h0C : (0:F) ∈ C := fun j => by rw [inner_zero_right]; exact (hb j).le
  obtain ⟨x0, hx0C, hx0max⟩ := hCK.exists_isMaxOn ⟨0, h0C⟩
    ((continuous_norm.pow 2).div_const 2).continuousOn
  refine ⟨x0, hx0C, ?_⟩
  -- for every `δ > 0`, the maximum of `U - δ t` over `[0, s] × C` is attained at time zero
  have key : ∀ δ > 0, q * s - ∑ j, Ft s (b j) - δ * s ≤ ‖x0‖ ^ 2 / 2 := by
    intro δ hδ
    set V : ℝ × F → ℝ := fun p =>
      q * p.1 + ‖p.2‖ ^ 2 / 2 - ∑ j, Ft p.1 (b j - inner ℝ (a j) p.2) - δ * p.1 with hV
    have hVc : Continuous V := by
      refine (((continuous_const.mul continuous_fst).add
        ((continuous_norm.comp continuous_snd).pow 2 |>.div_const 2)).sub
        (continuous_finsetSum _ fun j _ => ?_)).sub (continuous_const.mul continuous_fst)
      exact pm_continuous_Ft.comp (continuous_fst.prodMk
        (continuous_const.sub (continuous_const.inner continuous_snd)))
    have hK : IsCompact (Set.Icc 0 s ×ˢ C) := isCompact_Icc.prod hCK
    obtain ⟨⟨t1, x1⟩, ⟨ht1, hx1⟩, hmax⟩ := hK.exists_isMaxOn ⟨(s, 0), ⟨⟨hs.le, le_rfl⟩, h0C⟩⟩
      hVc.continuousOn
    have hmax' : ∀ p ∈ Set.Icc 0 s ×ˢ C, V p ≤ V (t1, x1) := fun p hp => hmax hp
    have ht10 : t1 = 0 := by
      by_contra hne
      have ht1pos : 0 < t1 := lt_of_le_of_ne ht1.1 (Ne.symm hne)
      set y : J → ℝ := fun j => b j - inner ℝ (a j) x1 with hydef
      have hy : ∀ j, 0 ≤ y j := fun j => by simp only [hydef]; linarith [hx1 j]
      have htime : ∑ j, Pt t1 (y j) ≤ q - δ := by
        refine pm_time y hy ht1pos fun h hh => ?_
        have hmem : (t1 - h, x1) ∈ Set.Icc 0 s ×ˢ C :=
          ⟨⟨by linarith [hh.2], by linarith [hh.1, ht1.2]⟩, hx1⟩
        have h1 := hmax' _ hmem
        simp only [hV] at h1
        rw [Finset.sum_sub_distrib]
        linarith
      have hsp : ∀ e : F, ‖e‖ = 1 → (∀ j, y j = 0 → inner ℝ (a j) e = 0) →
          1 ≤ ∑ j, inner ℝ (a j) e ^ 2 * Pt t1 (y j) := by
        intro e he hJ
        refine pm_space a ha b ht1pos hx1 he hJ fun z hz => ?_
        have h1 := hmax' (t1, z) ⟨ht1, hz⟩
        simp only [hV] at h1
        linarith
      exact pm_combine a ha y hδ htime hsp
    have h1 := hmax' (s, 0) ⟨⟨hs.le, le_rfl⟩, h0C⟩
    have h2 := hx0max hx1
    subst ht10
    have hF0 : ∀ y, Ft 0 y = 0 := fun y => by simp [Ft]
    simp only [hV, hF0, Finset.sum_const_zero, norm_zero, inner_zero_right, sub_zero,
      mul_zero] at h1
    simp only [Pi.pow_apply] at h2
    have hz : (0:ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [hz] at h1
    have h2' : ‖x1‖ ^ 2 / 2 ≤ ‖x0‖ ^ 2 / 2 := h2
    linarith
  by_contra hcon
  push Not at hcon
  set g := q * s - ∑ j, Ft s (b j) - ‖x0‖ ^ 2 / 2 with hg
  have hgpos : 0 < g := by rw [hg]; linarith
  have := key (g / (2 * s)) (by positivity)
  have e : g / (2 * s) * s = g / 2 := by field_simp
  rw [e] at this
  linarith

end SpherePack
