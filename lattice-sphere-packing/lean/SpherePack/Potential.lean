import Mathlib

/-!
# The potential functions `erfc`, `P_t`, `F_t`

`erfc x = 2/√π ∫_x^∞ e^{-w²} dw`, `P_t(y) = erfc (y / (2√t))`, `F_t(y) = ∫_0^t P_u(y) du`
These are the functions `φ_t = P_t` and `Φ_t = F_t` of §3 of the paper: `φ_t(b) = 2 P{√(2t) ξ ≥ b}`
for a standard normal `ξ`. They are used in Lemma 3.1 (`PolyMax.lean`) and Lemma 3.2 (`ShellKernel.lean`,
`Shell.lean`).
-/

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace SpherePack

/-- `erfc x = 2/√π ∫_x^∞ e^{-w²} dw`. -/
def erfc (x : ℝ) : ℝ := 2 / √π * ∫ w in Ioi x, Real.exp (-w ^ 2)

/-- `P_t(y) = erfc (y / (2 √t))`. -/
def Pt (t y : ℝ) : ℝ := erfc (y / (2 * √t))

/-- `F_t(y) = ∫_0^t P_u(y) du`. -/
def Ft (t y : ℝ) : ℝ := ∫ u in (0:ℝ)..t, Pt u y

/-! Auxiliary lemmas live in `SpherePack.PotAux`. -/

namespace PotAux

/-! ### Gaussian integrals -/

lemma integrable_exp_neg_sq : Integrable (fun w : ℝ => Real.exp (-w ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

lemma integral_Ioi_zero_exp_neg_sq : ∫ w in Ioi (0:ℝ), Real.exp (-w ^ 2) = √π / 2 := by
  simpa using integral_gaussian_Ioi 1

lemma integral_exp_neg_sq : ∫ w : ℝ, Real.exp (-w ^ 2) = √π := by
  simpa using integral_gaussian 1

lemma tendsto_exp_neg_sq : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))

/-! ### `erfc` -/

lemma erfc_eq_one_sub (x : ℝ) :
    erfc x = 1 - 2 / √π * ∫ w in (0:ℝ)..x, Real.exp (-w ^ 2) := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi'
    (integrable_exp_neg_sq.integrableOn (s := Ioi 0))
    (integrable_exp_neg_sq.integrableOn (s := Ioi x))
  rw [integral_Ioi_zero_exp_neg_sq] at h
  have hpi : (0:ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [erfc, ← h]
  field_simp
  ring

lemma hasDerivAt_erfc (x : ℝ) : HasDerivAt erfc (-(2 / √π * Real.exp (-x ^ 2))) x := by
  have hc : Continuous fun w : ℝ => Real.exp (-w ^ 2) := by fun_prop
  have h := ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (2 / √π)).const_sub 1
  have he : erfc = fun x => 1 - 2 / √π * ∫ w in (0:ℝ)..x, Real.exp (-w ^ 2) :=
    funext erfc_eq_one_sub
  rw [he]
  exact h

lemma continuous_erfc : Continuous erfc :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_erfc x).continuousAt

lemma measurable_erfc : Measurable erfc := continuous_erfc.measurable

end PotAux

open PotAux

lemma erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  unfold erfc
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun w _ => (Real.exp_pos _).le)

lemma erfc_le_two (x : ℝ) : erfc x ≤ 2 := by
  unfold erfc
  have hpi : (0:ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  have h : ∫ w in Ioi x, Real.exp (-w ^ 2) ≤ √π := by
    rw [← integral_exp_neg_sq]
    exact setIntegral_le_integral integrable_exp_neg_sq
      (ae_of_all _ fun w => (Real.exp_pos _).le)
  calc 2 / √π * ∫ w in Ioi x, Real.exp (-w ^ 2) ≤ 2 / √π * √π := by gcongr
    _ = 2 := by field_simp

lemma erfc_zero : erfc 0 = 1 := by
  rw [erfc_eq_one_sub]; simp

lemma erfc_antitone : Antitone erfc := by
  intro x y hxy
  unfold erfc
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set integrable_exp_neg_sq.integrableOn
      (ae_of_all _ fun w => (Real.exp_pos _).le) (Ioi_subset_Ioi hxy).eventuallyLE)
    (by positivity)

/-- Gaussian tail bound. -/
lemma erfc_le_exp {x : ℝ} (hx : 0 ≤ x) : erfc x ≤ Real.exp (-x ^ 2) := by
  have hpi : (0:ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  have hcov : ∫ t in Ioi (0:ℝ), Real.exp (-(t + x) ^ 2) = ∫ w in Ioi x, Real.exp (-w ^ 2) := by
    have := integral_comp_mul_deriv_Ioi (f := fun t => t + x) (f' := fun _ => 1)
      (g := fun w => Real.exp (-w ^ 2)) (a := 0)
      (by fun_prop) (tendsto_atTop_add_const_right _ x tendsto_id)
      (fun t _ => ((hasDerivAt_id' t).add_const x).hasDerivWithinAt)
      (by fun_prop) integrable_exp_neg_sq.integrableOn
      (by simpa using (integrable_exp_neg_sq.comp_add_right x).integrableOn)
    simpa using this
  have hle : ∫ t in Ioi (0:ℝ), Real.exp (-(t + x) ^ 2) ≤
      ∫ t in Ioi (0:ℝ), Real.exp (-x ^ 2) * Real.exp (-t ^ 2) := by
    refine setIntegral_mono_on (integrable_exp_neg_sq.comp_add_right x).integrableOn
      (integrable_exp_neg_sq.integrableOn.const_mul _) measurableSet_Ioi fun t ht => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 0 < t := ht
    nlinarith
  rw [integral_const_mul, integral_Ioi_zero_exp_neg_sq] at hle
  unfold erfc
  rw [← hcov]
  calc 2 / √π * ∫ t in Ioi (0:ℝ), Real.exp (-(t + x) ^ 2)
      ≤ 2 / √π * (Real.exp (-x ^ 2) * (√π / 2)) := by gcongr
    _ = Real.exp (-x ^ 2) := by field_simp

namespace PotAux

lemma tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_exp_neg_sq
    (Eventually.of_forall erfc_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx using erfc_le_exp hx

/-! ### `P_t` and `F_t` -/

lemma measurable_Pt_left (y : ℝ) : Measurable fun u => Pt u y := by
  unfold Pt
  exact measurable_erfc.comp
    (measurable_const.div (measurable_const.mul Real.continuous_sqrt.measurable))

lemma intervalIntegrable_Pt (y a b : ℝ) : IntervalIntegrable (fun u => Pt u y) volume a b := by
  refine (intervalIntegrable_const (c := (2:ℝ))).mono_fun'
    (measurable_Pt_left y).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  show ‖erfc (y / (2 * √u))‖ ≤ 2
  rw [Real.norm_of_nonneg (erfc_nonneg _)]
  exact erfc_le_two _

lemma Pt_nonneg (u y : ℝ) : 0 ≤ Pt u y := erfc_nonneg _

lemma Pt_le_one (u : ℝ) {y : ℝ} (hy : 0 ≤ y) : Pt u y ≤ 1 :=
  calc Pt u y = erfc (y / (2 * √u)) := rfl
    _ ≤ erfc 0 := erfc_antitone (div_nonneg hy (by positivity))
    _ = 1 := erfc_zero

end PotAux

lemma Ft_nonneg {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : 0 ≤ Ft t y :=
  intervalIntegral.integral_nonneg ht fun u _ => Pt_nonneg u y

lemma Ft_le {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : Ft t y ≤ t := by
  have h := intervalIntegral.integral_mono_on ht (intervalIntegrable_Pt y 0 t)
    intervalIntegrable_const (fun u _ => Pt_le_one u hy)
  unfold Ft
  simpa using h

lemma Ft_zero_right {t : ℝ} (ht : 0 ≤ t) : Ft t 0 = t := by
  simp [Ft, Pt, erfc_zero]

/-- `F_t` is antitone in `y` on `[0, ∞)`. -/
lemma Ft_antitoneOn {t : ℝ} (ht : 0 ≤ t) : AntitoneOn (Ft t) (Ici 0) := by
  intro y₁ _ y₂ _ h
  apply intervalIntegral.integral_mono_on ht (intervalIntegrable_Pt _ _ _)
    (intervalIntegrable_Pt _ _ _)
  intro u _
  exact erfc_antitone (by gcongr)

/-- Crude tail bound used for the operator-norm constraints. -/
lemma Ft_le_exp {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : Ft t y ≤ t * Real.exp (-y ^ 2 / (4 * t)) := by
  have hpt : ∀ u ∈ Ioo (0:ℝ) t, Pt u y ≤ Real.exp (-y ^ 2 / (4 * t)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hut : u ≤ t := hu.2.le
    calc Pt u y = erfc (y / (2 * √u)) := rfl
      _ ≤ Real.exp (-(y / (2 * √u)) ^ 2) := erfc_le_exp (div_nonneg hy (by positivity))
      _ = Real.exp (-y ^ 2 / (4 * u)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hu0.le]
          congr 1
          ring
      _ ≤ Real.exp (-y ^ 2 / (4 * t)) := by
          apply Real.exp_le_exp.2
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
  have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le (intervalIntegrable_Pt y 0 t)
    (intervalIntegrable_const (c := Real.exp (-y ^ 2 / (4 * t)))) hpt
  unfold Ft
  simpa using h

end SpherePack
