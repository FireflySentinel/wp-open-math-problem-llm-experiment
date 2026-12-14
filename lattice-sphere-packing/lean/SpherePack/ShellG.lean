import SpherePack.ShellAux
import SpherePack.ShellPolar

/-!
# The majorant `g` of `Shell.lean` and its pointwise properties
-/

open MeasureTheory Real Module Metric Set
noncomputable section
namespace SpherePack
namespace ShellAux

set_option linter.unusedSectionVars false

/-- Change of variables `r = exp (w / n)` on `(1, ∞)`. -/
lemma lintegral_Ioi_one_cov {n : ℕ} (hn : 1 ≤ n) (F : ℝ → ℝ) :
    ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal (r ^ (n - 1) * F (n * Real.log r)) =
      ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (Real.exp w * F w / n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have himg : (fun w : ℝ => Real.exp (w / n)) '' Ioi 0 = Ioi 1 := by
    ext r
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_pos hw hn0)
    · intro hr
      refine ⟨n * Real.log r, mul_pos hn0 (Real.log_pos hr), ?_⟩
      have : (n:ℝ) * Real.log r / n = Real.log r := by field_simp
      rw [this, Real.exp_log (by linarith)]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f' := fun w => Real.exp (w / n) * (1 / n))
    (fun w _ => ((hasDerivAt_id' w).div_const (n:ℝ)).exp.hasDerivWithinAt)]
  · apply lintegral_congr
    intro w
    have e2 : (n:ℝ) * (w / n) = w := by field_simp
    have e3 : Real.exp (w / n) * Real.exp (w / n) ^ (n - 1) = Real.exp w := by
      rw [← pow_succ', Nat.sub_add_cancel hn, ← Real.exp_nat_mul, e2]
    rw [Real.log_exp, e2, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
    congr 1
    rw [← e3]
    field_simp
  · intro x _ y _ hxy
    have := Real.exp_injective hxy
    exact (div_left_inj' hn0.ne').1 this

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} (H : Fin m → V →ₗ[ℝ] V)

/-- The argument of `F_s` in the majorant. -/
def shellArg (ε K₀ : ℝ) (v : V) : ℝ :=
  K₀ * (min (Real.log (max ‖v‖ 1)) 1 / √(((max ‖v‖ 1)⁻¹) ^ 4 * Zfun H v + ε))

/-- The majorant. -/
def shellG (s ε K₀ : ℝ) (v : V) : ℝ :=
  min (Ft s (shellArg H ε K₀ v)) (max 0 (s * (4 - 2 * ‖v‖)))

lemma shellArg_nonneg {ε K₀ : ℝ} (hK₀ : 0 ≤ K₀) (v : V) : 0 ≤ shellArg H ε K₀ v := by
  unfold shellArg
  apply mul_nonneg hK₀
  apply div_nonneg _ (Real.sqrt_nonneg _)
  apply le_min _ zero_le_one
  exact Real.log_nonneg (le_max_right _ _)

lemma shellG_nonneg {s ε K₀ : ℝ} (hs : 0 ≤ s) (hK₀ : 0 ≤ K₀) (v : V) : 0 ≤ shellG H s ε K₀ v :=
  le_min (Ft_nonneg hs (shellArg_nonneg H hK₀ v)) (le_max_left _ _)

lemma shellG_le_Ft {s ε K₀ : ℝ} (v : V) : shellG H s ε K₀ v ≤ Ft s (shellArg H ε K₀ v) :=
  min_le_left _ _

lemma shellG_le {s ε K₀ : ℝ} (hs : 0 ≤ s) (hK₀ : 0 ≤ K₀) (v : V) : shellG H s ε K₀ v ≤ s :=
  (shellG_le_Ft H v).trans (Ft_le hs (shellArg_nonneg H hK₀ v))

lemma shellG_eq_zero {s ε K₀ : ℝ} (hs : 0 ≤ s) (hK₀ : 0 ≤ K₀) {v : V} (hv : 2 < ‖v‖) :
    shellG H s ε K₀ v = 0 := by
  apply le_antisymm _ (shellG_nonneg H hs hK₀ v)
  refine (min_le_right _ _).trans (le_of_eq ?_)
  apply max_eq_left
  nlinarith

lemma shellG_locallyLipschitz {s ε K₀ : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    LocallyLipschitz (shellG H s ε K₀) := by
  have hZ : ContDiff ℝ 1 (Zfun H) := Zfun_contDiff H
  have hpos : ∀ p : ℝ × ℝ × V, 0 < p.2.1 ^ 4 * Zfun H p.2.2 + ε := fun p => by
    have := Zfun_nonneg H p.2.2
    positivity
  have hin : ContDiff ℝ 1 (fun p : ℝ × ℝ × V => p.2.1 ^ 4 * Zfun H p.2.2 + ε) := by
    fun_prop
  have hΨ : ContDiff ℝ 1 (fun p : ℝ × ℝ × V => p.1 / √(p.2.1 ^ 4 * Zfun H p.2.2 + ε)) :=
    contDiff_fst.div (hin.sqrt fun p => (hpos p).ne') fun p => (Real.sqrt_pos.2 (hpos p)).ne'
  have h1 : LocallyLipschitz (fun v : V => min (Real.log (max ‖v‖ 1)) 1) :=
    ((lip_log_max.comp lipschitzWith_one_norm).locallyLipschitz).min (LocallyLipschitz.const 1)
  have h2 : LocallyLipschitz (fun v : V => (max ‖v‖ 1)⁻¹) :=
    (lip_inv_max.comp lipschitzWith_one_norm).locallyLipschitz
  have hL : LocallyLipschitz (fun v : V => (min (Real.log (max ‖v‖ 1)) 1, (max ‖v‖ 1)⁻¹, v)) :=
    h1.prodMk (h2.prodMk LocallyLipschitz.id)
  have hmul : LocallyLipschitz (fun x : ℝ => K₀ * x) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun x : ℝ => K₀ * x)).locallyLipschitz
  have harg : LocallyLipschitz (shellArg H ε K₀) :=
    hmul.comp (hΨ.locallyLipschitz.comp hL)
  have hχ : LocallyLipschitz (fun v : V => max 0 (s * (4 - 2 * ‖v‖))) := by
    have : LocallyLipschitz (fun r : ℝ => s * (4 - 2 * r)) :=
      (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => s * (4 - 2 * r))).locallyLipschitz
    exact (LocallyLipschitz.const 0).max (this.comp lipschitzWith_one_norm.locallyLipschitz)
  exact ((Ft_lipschitz hs).locallyLipschitz.comp harg).min hχ

lemma shellArg_smul {ε K₀ : ℝ} {ω : V} (hω : ‖ω‖ = 1) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    shellArg H ε K₀ (r • ω) = K₀ / √(Zfun H ω + ε) * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hn : ‖r • ω‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  have hmax : max r 1 = r := max_eq_left hr1.le
  have hlog : Real.log r ≤ 1 := by
    have := Real.log_le_log hr0 hr2
    linarith [Real.log_two_lt_d9]
  unfold shellArg
  rw [hn, hmax, min_eq_left hlog, Zfun_smul]
  have : r⁻¹ ^ 4 * (r ^ 4 * Zfun H ω) = Zfun H ω := by
    field_simp
  rw [this]
  ring

lemma shellArg_le_bval {κ ε : ℝ} (hm : 0 < m) (h8κ : 8 * κ ≤ 1) (hε : 0 < ε) {v : V}
    (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ ≤ 1 + 4 * κ) (hS : ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0) :
    shellArg H ε ((1 - 8 * κ) * finrank ℝ V) v ≤ bval H v := by
  set r := ‖v‖ with hr
  set S := ∑ k, (inner ℝ (H k v) v) ^ 2 with hSdef
  set d : ℝ := (finrank ℝ V : ℝ) with hd
  have hr0 : 0 < r := by linarith
  have hS0 : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set q := √S with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hS0
  have hqS : q ^ 2 = S := Real.sq_sqrt hS0.le
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set σ := √((m:ℝ) / 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσ2 : σ ^ 2 = (m:ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hZ : Zfun H v = (d * q / (2 * σ)) ^ 2 := by
    unfold Zfun
    rw [← hSdef, ← hd, ← hqS, div_pow, mul_pow, mul_pow, hσ2]
    field_simp
  have hmax : max r 1 = r := max_eq_left hv1.le
  have hb : √(r⁻¹ ^ 4 * Zfun H v) = d * q / (2 * σ * r ^ 2) := by
    rw [hZ]
    have : r⁻¹ ^ 4 * (d * q / (2 * σ)) ^ 2 = (d * q / (2 * σ * r ^ 2)) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hv1.le
  have hlog1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
  have hK : 0 ≤ 1 - 8 * κ := by linarith
  -- the key one-variable inequality
  have hkey : 2 * ((1 - 8 * κ) * Real.log r) * r ^ 2 ≤ r ^ 2 - 1 := by
    have s1 : (1 - 8 * κ) * Real.log r ≤ (1 - 2 * (r - 1)) * (r - 1) := by
      calc (1 - 8 * κ) * Real.log r ≤ (1 - 8 * κ) * (r - 1) :=
            mul_le_mul_of_nonneg_left hlog1 hK
        _ ≤ (1 - 2 * (r - 1)) * (r - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have s2 : r ^ 2 - 1 - 2 * ((1 - 2 * (r - 1)) * (r - 1)) * r ^ 2 =
        (r - 1) ^ 2 * (4 * r ^ 2 - 2 * r - 1) := by ring
    have s3 : 0 ≤ (r - 1) ^ 2 * (4 * r ^ 2 - 2 * r - 1) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    have s4 : 2 * ((1 - 8 * κ) * Real.log r) * r ^ 2 ≤ 2 * ((1 - 2 * (r - 1)) * (r - 1)) * r ^ 2 := by
      have : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    linarith
  unfold shellArg bval
  rw [← hr, hmax, ← hSdef, ← hq, ← hσ]
  set a := √(r⁻¹ ^ 4 * Zfun H v + ε) with ha
  have hb0 : 0 < d * q / (2 * σ * r ^ 2) ∨ d = 0 := by
    rcases eq_or_lt_of_le hd0 with h | h
    · exact Or.inr h.symm
    · exact Or.inl (by positivity)
  have hab : d * q / (2 * σ * r ^ 2) ≤ a := by
    rw [← hb]
    apply Real.sqrt_le_sqrt
    linarith
  have hmin : min (Real.log r) 1 ≤ Real.log r := min_le_left _ _
  have hmin0 : 0 ≤ min (Real.log r) 1 := le_min hlog0 zero_le_one
  rcases hb0 with hb0 | hd00
  · have ha0 : 0 < a := lt_of_lt_of_le hb0 hab
    have hd0' : 0 < d := by
      rcases eq_or_lt_of_le hd0 with h | h
      · rw [← h] at hb0; simp at hb0
      · exact h
    calc (1 - 8 * κ) * d * (min (Real.log r) 1 / a)
        ≤ (1 - 8 * κ) * d * (Real.log r / (d * q / (2 * σ * r ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc min (Real.log r) 1 / a ≤ Real.log r / a := div_le_div_of_nonneg_right hmin ha0.le
            _ ≤ Real.log r / (d * q / (2 * σ * r ^ 2)) := div_le_div_of_nonneg_left hlog0 hb0 hab
      _ = σ * (2 * ((1 - 8 * κ) * Real.log r) * r ^ 2) / q := by
          field_simp
      _ ≤ σ * (r ^ 2 - 1) / q := by
          apply div_le_div_of_nonneg_right _ hq0.le
          exact mul_le_mul_of_nonneg_left hkey hσ0.le
  · rw [hd00, mul_zero, zero_mul]
    apply div_nonneg (mul_nonneg hσ0.le (by nlinarith)) hq0.le

lemma ZfunW_nonneg (W : Submodule ℝ V) (x : W) : 0 ≤ ZfunW H W x := by
  unfold ZfunW
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)

lemma ZfunW_continuous (W : Submodule ℝ V) : Continuous (ZfunW H W) := by
  have hH : ∀ k, Continuous (H k) := fun k => (H k).continuous_of_finiteDimensional
  unfold ZfunW
  exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
    (((hH k).comp continuous_subtype_val).inner continuous_subtype_val).pow 2)

lemma Zfun_eq_ZfunW (W : Submodule ℝ V) (x : W) :
    (finrank ℝ W : ℝ) ^ 2 * Zfun H (x : V) = (finrank ℝ V : ℝ) ^ 2 * ZfunW H W x := by
  unfold Zfun ZfunW
  ring

end ShellAux
end SpherePack
