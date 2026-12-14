import SpherePack.Potential

/-!
# Auxiliary lemmas for `Shell.lean`: Lipschitz continuity of `F_s` in `y`
-/

open MeasureTheory Real Set
noncomputable section
namespace SpherePack
namespace ShellAux

lemma erfc_sub_le (x y : ℝ) : |erfc x - erfc y| ≤ 2 * |x - y| := by
  have hint : Integrable (fun w : ℝ => Real.exp (-w ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hpi : 1 ≤ √π := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have key : ∀ a b : ℝ, a ≤ b → |erfc a - erfc b| ≤ 2 * |a - b| := by
    intro a b hab
    have h1 : erfc a - erfc b = 2 / √π * ∫ w in a..b, Real.exp (-w ^ 2) := by
      rw [erfc, erfc, ← mul_sub, intervalIntegral.integral_Ioi_sub_Ioi hint.integrableOn hab]
    have h2 : ‖∫ w in a..b, Real.exp (-w ^ 2)‖ ≤ 1 * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro w _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    rw [h1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / √π)]
    rw [Real.norm_eq_abs, one_mul, abs_sub_comm] at h2
    have h3 : 2 / √π ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
  rcases le_total x y with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x h

lemma erfc_continuous : Continuous erfc := by
  have : LipschitzWith (Real.toNNReal 2) erfc := by
    apply LipschitzWith.of_dist_le'
    intro x y
    simpa [Real.dist_eq] using erfc_sub_le x y
  exact this.continuous

lemma Pt_sub_le {u : ℝ} (hu : 0 < u) (y y' : ℝ) :
    |Pt u y - Pt u y'| ≤ |y - y'| * u ^ (-(1:ℝ) / 2) := by
  unfold Pt
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  calc |erfc (y / (2 * √u)) - erfc (y' / (2 * √u))| ≤ 2 * |y / (2 * √u) - y' / (2 * √u)| :=
        erfc_sub_le _ _
    _ = |y - y'| * u ^ (-(1:ℝ) / 2) := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * √u),
          Real.sqrt_eq_rpow, show (-(1:ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hu.le]
        field_simp

lemma Pt_intervalIntegrable (y s : ℝ) : IntervalIntegrable (fun u => Pt u y) volume 0 s := by
  have hmeas : Measurable fun u : ℝ => Pt u y := by
    unfold Pt
    exact erfc_continuous.measurable.comp (by fun_prop)
  refine (intervalIntegrable_const (c := (2:ℝ))).mono_fun' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  simp only [Pt, Real.norm_eq_abs]
  rw [abs_of_nonneg (erfc_nonneg _)]
  exact erfc_le_two _

lemma Ft_sub_le {s : ℝ} (hs : 0 ≤ s) (y y' : ℝ) :
    |Ft s y - Ft s y'| ≤ 2 * √s * |y - y'| := by
  unfold Ft
  rw [← intervalIntegral.integral_sub (Pt_intervalIntegrable y s) (Pt_intervalIntegrable y' s)]
  have hint : IntervalIntegrable (fun u : ℝ => |y - y'| * u ^ (-(1:ℝ) / 2)) volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le hs
    (f := fun u => Pt u y - Pt u y') (g := fun u => |y - y'| * u ^ (-(1:ℝ) / 2))
    (Filter.Eventually.of_forall fun u hu => by
      rw [Real.norm_eq_abs]; exact Pt_sub_le hu.1 y y') hint
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num
  ring

lemma Ft_lipschitz {s : ℝ} (hs : 0 ≤ s) : LipschitzWith (Real.toNNReal (2 * √s)) (Ft s) := by
  apply LipschitzWith.of_dist_le'
  intro x y
  simpa [Real.dist_eq] using Ft_sub_le hs x y

end ShellAux
end SpherePack
