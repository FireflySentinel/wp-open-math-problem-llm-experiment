import Mathlib

/-!
# The potential functions `erfc`, `P_t`, `F_t`

`erfc x = 2/√π ∫_x^∞ e^{-w²} dw`, `P_t(y) = erfc (y / (2√t))`, `F_t(y) = ∫_0^t P_u(y) du`
(§5.1 of the proof of the `d² (log log d)²` bound). These are used by the constrained walk (`Walk.lean`) and by the
shell integral bound (`Shell.lean`).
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

/-! ### The radial integral (27) -/

namespace PotAux

/-- (27) of the proof of the `d² (log log d)²` bound with `a = 1/√(4uz)`: `∫_0^∞ e^w erfc(a w) dw ≤ 2 e^{1/(4a²)}`.
Antiderivative: `e^w erfc(a w) - e^{1/(4a²)} erfc(a w - 1/(2a))`. -/
lemma integral_exp_mul_erfc {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun w => Real.exp w * erfc (a * w)) (Ioi 0) ∧
    ∫ w in Ioi (0:ℝ), Real.exp w * erfc (a * w) ≤ 2 * Real.exp (1 / (4 * a ^ 2)) := by
  set C := Real.exp (1 / (4 * a ^ 2)) with hC
  have ha' : a ≠ 0 := ha.ne'
  have key : ∀ w, Real.exp w * Real.exp (-(a * w) ^ 2) =
      C * Real.exp (-(a * w - 1 / (2 * a)) ^ 2) := by
    intro w
    rw [hC, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  set G : ℝ → ℝ := fun w => Real.exp w * erfc (a * w) - C * erfc (a * w - 1 / (2 * a))
    with hGdef
  have hderiv : ∀ w ∈ Ici (0:ℝ), HasDerivAt G (Real.exp w * erfc (a * w)) w := by
    intro w _
    have h1 := (hasDerivAt_erfc (a * w)).comp w ((hasDerivAt_id' w).const_mul a)
    have h2 := (hasDerivAt_erfc (a * w - 1 / (2 * a))).comp w
      (((hasDerivAt_id' w).const_mul a).sub_const (1 / (2 * a)))
    refine (((Real.hasDerivAt_exp w).mul h1).sub (h2.const_mul C)).congr_deriv ?_
    simp only [Function.comp_apply]
    linear_combination (-(2 / √π * a)) * key w
  have hpos : ∀ w ∈ Ioi (0:ℝ), 0 ≤ Real.exp w * erfc (a * w) :=
    fun w _ => mul_nonneg (Real.exp_pos w).le (erfc_nonneg _)
  have hlin : Tendsto (fun w => a * w - 1 / (2 * a)) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-(1 / (2 * a))) (tendsto_id.const_mul_atTop ha)
  have hlim2 : Tendsto (fun w => erfc (a * w - 1 / (2 * a))) atTop (𝓝 0) :=
    tendsto_erfc_atTop.comp hlin
  have hlim1 : Tendsto (fun w => Real.exp w * erfc (a * w)) atTop (𝓝 0) := by
    have hup : Tendsto (fun w => C * Real.exp (-(a * w - 1 / (2 * a)) ^ 2)) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_sq.comp hlin).const_mul C
      rw [mul_zero] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun w => mul_nonneg (Real.exp_pos w).le (erfc_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 0] with w hw
    rw [← key w]
    exact mul_le_mul_of_nonneg_left (erfc_le_exp (mul_nonneg ha.le hw)) (Real.exp_pos w).le
  have hG : Tendsto G atTop (𝓝 0) := by
    have h := hlim1.sub (hlim2.const_mul C)
    rw [mul_zero, sub_zero] at h
    exact h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hG, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hG]
  have hG0 : G 0 = 1 - C * erfc (-(1 / (2 * a))) := by
    simp only [hGdef, mul_zero, Real.exp_zero, erfc_zero, one_mul, zero_sub]
  rw [hG0]
  have hC0 : 0 ≤ C := by rw [hC]; exact (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_left (erfc_le_two (-(1 / (2 * a)))) hC0
  linarith

end PotAux

/-- Radial integral bound, (27) of the proof of the `d² (log log d)²` bound integrated in `u`:
`∫_0^∞ e^w F_s(c w) dw ≤ 2 ∫_0^s e^{u/c²} du`. -/
lemma integral_exp_mul_Ft_le {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    IntegrableOn (fun w => Real.exp w * Ft s (c * w)) (Ioi 0) ∧
    ∫ w in Ioi (0:ℝ), Real.exp w * Ft s (c * w) ≤ 2 * ∫ u in (0:ℝ)..s, Real.exp (u / c ^ 2) := by
  rcases hs.eq_or_lt with rfl | hs0
  · simp [Ft]
  set F : ℝ × ℝ → ℝ := fun p => Real.exp p.1 * erfc (c * p.1 / (2 * √p.2)) with hFdef
  have hFm : Measurable F := (Real.measurable_exp.comp measurable_fst).mul
    (measurable_erfc.comp ((measurable_const.mul measurable_fst).div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_snd))))
  set a₀ := c / (2 * √s) with ha₀
  have ha₀pos : 0 < a₀ := by positivity
  have hcore := integral_exp_mul_erfc ha₀pos
  have hFint :
      Integrable F ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc (0:ℝ) s))) := by
    have hg := Integrable.mul_prod (μ := volume.restrict (Ioi (0:ℝ)))
      (ν := volume.restrict (Ioc (0:ℝ) s)) hcore.1 (integrable_const (1:ℝ))
    refine hg.mono' hFm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2.1
    have hp3 : p.2 ≤ s := hp.2.2
    simp only [hFdef, mul_one]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (erfc_nonneg _))]
    refine mul_le_mul_of_nonneg_left (erfc_antitone ?_) (Real.exp_pos _).le
    rw [ha₀, div_mul_eq_mul_div]
    gcongr
  have hfun : ∀ w, ∫ u in Ioc (0:ℝ) s, F (w, u) = Real.exp w * Ft s (c * w) := by
    intro w
    simp only [hFdef, Ft, Pt]
    rw [intervalIntegral.integral_of_le hs, integral_const_mul]
  refine ⟨?_, ?_⟩
  · have h : (fun w => Real.exp w * Ft s (c * w)) = fun w => ∫ u in Ioc (0:ℝ) s, F (w, u) :=
      funext fun w => (hfun w).symm
    rw [IntegrableOn, h]
    exact hFint.integral_prod_left
  · have hswap := integral_integral_swap (μ := volume.restrict (Ioi (0:ℝ)))
      (ν := volume.restrict (Ioc (0:ℝ) s)) (f := fun w u => F (w, u)) hFint
    have hbound : ∀ u ∈ Ioc (0:ℝ) s, ∫ w in Ioi (0:ℝ), F (w, u) ≤ 2 * Real.exp (u / c ^ 2) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have hb := (integral_exp_mul_erfc (a := c / (2 * √u)) (by positivity)).2
      have he1 : ∀ w, F (w, u) = Real.exp w * erfc (c / (2 * √u) * w) := by
        intro w
        simp only [hFdef]
        congr 2
        ring
      have he2 : 1 / (4 * (c / (2 * √u)) ^ 2) = u / c ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hu0.le]
        field_simp
        ring
      simp_rw [he1]
      rw [← he2]
      exact hb
    have hcont : Continuous fun u : ℝ => 2 * Real.exp (u / c ^ 2) := by fun_prop
    calc ∫ w in Ioi (0:ℝ), Real.exp w * Ft s (c * w)
        = ∫ w in Ioi (0:ℝ), ∫ u in Ioc (0:ℝ) s, F (w, u) := by simp_rw [hfun]
      _ = ∫ u in Ioc (0:ℝ) s, ∫ w in Ioi (0:ℝ), F (w, u) := hswap
      _ ≤ ∫ u in Ioc (0:ℝ) s, 2 * Real.exp (u / c ^ 2) :=
          setIntegral_mono_on hFint.integral_prod_right hcont.integrableOn_Ioc
            measurableSet_Ioc hbound
      _ = 2 * ∫ u in (0:ℝ)..s, Real.exp (u / c ^ 2) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hs]

end SpherePack
