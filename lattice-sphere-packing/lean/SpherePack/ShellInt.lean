import SpherePack.ShellG

/-!
# The integral of the majorant `g` of `Shell.lean`
-/

open MeasureTheory Real Module Metric Set
noncomputable section
namespace SpherePack
namespace ShellAux

set_option linter.unusedSectionVars false

lemma vball_pos (n : ℕ) : 0 < vball n := by
  unfold vball
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

lemma toSphere_univ_eq : (volume : Measure V).toSphere univ =
    (finrank ℝ V : ENNReal) * ENNReal.ofReal (vball (finrank ℝ V)) := by
  rw [Measure.toSphere_apply_univ, InnerProductSpace.volume_ball]
  simp [vball]

/-- The shell integral bound, for an abstract nonnegative continuous `g` with the radial control
`g(r ω) ≤ F_s(c(ω) · n log r)` on `1 < r ≤ 2`, where `c(ω) = (1 - 8κ) / √(Y ω + ε')`. -/
lemma shell_integral_aux (g Y : V → ℝ) {s κ ε ε' : ℝ} (hs : 0 ≤ s) (h8κ : 8 * κ ≤ 1 / 2)
    (hε' : 0 < ε') (hε'ε : ε' ≤ ε)
    (hgc : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hgs : ∀ x, g x ≤ s)
    (hg2 : ∀ x, 2 < ‖x‖ → g x = 0) (hYc : Continuous Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hgr : ∀ ω : V, ‖ω‖ = 1 → ∀ r : ℝ, 1 < r → r ≤ 2 →
      g (r • ω) ≤ Ft s ((1 - 8 * κ) / √(Y ω + ε') * (finrank ℝ V * Real.log r)))
    (hZ : ∀ u : ℝ, 0 ≤ u → u ≤ s →
      Integrable (fun ω : sphere (0:V) 1 => Real.exp (u / (1 - 8 * κ) ^ 2 * Y ω))
        (volume : Measure V).toSphere ∧
      ∫ ω : sphere (0:V) 1, Real.exp (u / (1 - 8 * κ) ^ 2 * Y ω)
          ∂((volume : Measure V).toSphere) ≤
        finrank ℝ V * vball (finrank ℝ V) *
          Real.exp (u / (1 - 8 * κ) ^ 2 + (u / (1 - 8 * κ) ^ 2 + 1) * ε))
    (hnum : ∀ u, 0 ≤ u → u ≤ s → u / (1 - 8 * κ) ^ 2 * (1 + 2 * ε) + ε ≤ u + 1) :
    ∫ v, g v ≤ vball (finrank ℝ V) * (s + 2 * Real.exp (s + 2)) := by
  set n := finrank ℝ V with hn_def
  have hn : 1 ≤ n := Module.finrank_pos
  set d : ℝ := (n : ℝ) with hd_def
  have hd0 : 0 < d := by rw [hd_def]; exact_mod_cast hn
  have h1κ : 0 < 1 - 8 * κ := by linarith
  set σ := (volume : Measure V).toSphere with hσ
  have hvb := vball_pos n
  set A := (1 - 8 * κ) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  -- per-direction constant
  let c : sphere (0:V) 1 → ℝ := fun ω => (1 - 8 * κ) / √(Y ω + ε')
  have hc : ∀ ω, 0 < c ω := fun ω => by
    have := hY0 (ω : V)
    exact div_pos h1κ (Real.sqrt_pos.2 (by positivity))
  have hc2 : ∀ ω (u : ℝ), u / c ω ^ 2 = u / A * ε' + u / A * Y ω := by
    intro ω u
    have := hY0 (ω : V)
    simp only [c]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  let φ : sphere (0:V) 1 → ℝ → ℝ := fun ω u =>
    2 / d * Real.exp (u / A * ε') * Real.exp (u / A * Y ω)
  have hφ0 : ∀ ω u, 0 ≤ φ ω u := fun ω u => by positivity
  have hφc : ∀ ω, Continuous (φ ω) := fun ω => by fun_prop
  -- Step 1: pass to the lower Lebesgue integral and polar coordinates
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0) hgc.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [lintegral_polar (fun v => ENNReal.ofReal (g v))
    (ENNReal.measurable_ofReal.comp hgc.measurable)]
  -- Step 2: the radial integral for a fixed direction
  have hinner : ∀ ω : sphere (0:V) 1, (∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • (ω:V)))) ≤
        ENNReal.ofReal (s / d) + ENNReal.ofReal (∫ u in (0:ℝ)..s, φ ω u) := by
    intro ω
    have hω : ‖(ω : V)‖ = 1 := by simp
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    apply add_le_add
    · calc ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • (ω:V)))
          ≤ ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (r ^ (n - 1) * s) := by
            apply lintegral_mono
            intro r
            show ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • (ω:V))) ≤
              ENNReal.ofReal (r ^ (n - 1) * s)
            rw [ENNReal.ofReal_mul' hs]
            gcongr
            exact hgs _
        _ = ENNReal.ofReal (∫ r in Ioc (0:ℝ) 1, r ^ (n - 1) * s) := by
            rw [ofReal_integral_eq_lintegral_ofReal]
            · exact (by fun_prop : Continuous fun r : ℝ => r ^ (n - 1) * s).integrableOn_Ioc
            · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
                fun r hr => mul_nonneg (pow_nonneg hr.1.le _) hs)
        _ = ENNReal.ofReal (s / d) := by
            congr 1
            rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
              integral_pow]
            have : ((n - 1 : ℕ) : ℝ) + 1 = d := by rw [Nat.cast_sub hn]; simp [hd_def]
            rw [this]
            simp
            field_simp
    · calc ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • (ω:V)))
          ≤ ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal (r ^ (n - 1) * Ft s (c ω * (n * Real.log r))) := by
            apply setLIntegral_mono' measurableSet_Ioi
            intro r hr
            have hr1 : 1 < r := hr
            have hFt0 : 0 ≤ Ft s (c ω * (n * Real.log r)) := by
              have := Real.log_pos hr1
              have := hc ω
              exact Ft_nonneg hs (by positivity)
            rw [ENNReal.ofReal_mul' hFt0]
            gcongr
            by_cases hr2 : r ≤ 2
            · exact hgr ω hω r hr1 hr2
            · have h2 : 2 < ‖r • (ω:V)‖ := by
                rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
                linarith
              rw [show g (r • (ω:V)) = 0 from hg2 _ h2]
              exact hFt0
        _ = ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (Real.exp w * Ft s (c ω * w) / n) :=
            lintegral_Ioi_one_cov hn (fun w => Ft s (c ω * w))
        _ = ENNReal.ofReal (∫ w in Ioi (0:ℝ), Real.exp w * Ft s (c ω * w) / n) := by
            rw [ofReal_integral_eq_lintegral_ofReal]
            · exact (integral_exp_mul_Ft_le hs (hc ω)).1.div_const _
            · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
                fun w hw => div_nonneg (mul_nonneg (Real.exp_pos _).le
                  (Ft_nonneg hs (mul_nonneg (hc ω).le (le_of_lt hw)))) (by positivity))
        _ ≤ ENNReal.ofReal (∫ u in (0:ℝ)..s, φ ω u) := by
            apply ENNReal.ofReal_le_ofReal
            rw [integral_div]
            have h1 := (integral_exp_mul_Ft_le hs (hc ω)).2
            have h2 : ∫ u in (0:ℝ)..s, φ ω u =
                2 / d * ∫ u in (0:ℝ)..s, Real.exp (u / c ω ^ 2) := by
              rw [← intervalIntegral.integral_const_mul]
              congr 1
              ext u
              simp only [φ]
              rw [hc2, Real.exp_add]
              ring
            rw [h2, div_le_iff₀ hd0]
            calc _ ≤ 2 * ∫ u in (0:ℝ)..s, Real.exp (u / c ω ^ 2) := h1
              _ = 2 / d * (∫ u in (0:ℝ)..s, Real.exp (u / c ω ^ 2)) * d := by field_simp
  -- Step 3: the angular integral
  have hswap : ∫⁻ ω, ENNReal.ofReal (∫ u in (0:ℝ)..s, φ ω u) ∂σ ≤
      ENNReal.ofReal (2 * vball n * Real.exp (s + 2)) := by
    have e1 : ∀ ω, ENNReal.ofReal (∫ u in (0:ℝ)..s, φ ω u) =
        ∫⁻ u in Ioc 0 s, ENNReal.ofReal (φ ω u) := by
      intro ω
      rw [intervalIntegral.integral_of_le hs, ofReal_integral_eq_lintegral_ofReal
        ((hφc ω).integrableOn_Ioc) (Filter.Eventually.of_forall (hφ0 ω))]
    rw [lintegral_congr e1]
    have hmeas : Measurable (Function.uncurry fun (ω : sphere (0:V) 1) (u : ℝ) =>
        ENNReal.ofReal (φ ω u)) := by
      have : Continuous (fun p : sphere (0:V) 1 × ℝ => φ p.1 p.2) := by
        simp only [φ]; fun_prop
      exact ENNReal.measurable_ofReal.comp this.measurable
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc ∫⁻ u in Ioc 0 s, ∫⁻ ω, ENNReal.ofReal (φ ω u) ∂σ
        ≤ ∫⁻ u in Ioc 0 s, ENNReal.ofReal (2 * vball n * Real.exp (u + 1)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro u hu
          have hu0 : 0 ≤ u := hu.1.le
          obtain ⟨hint, hle⟩ := hZ u hu0 hu.2
          rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (2 / d * Real.exp (u / A * ε')))
            (Filter.Eventually.of_forall fun ω => hφ0 ω u)]
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul]
          calc 2 / d * Real.exp (u / A * ε') * ∫ ω, Real.exp (u / A * Y ω) ∂σ
              ≤ 2 / d * Real.exp (u / A * ε) * (d * vball n * Real.exp (u / A + (u / A + 1) * ε)) := by
                gcongr 2 / d * ?_ * ?_
                · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hε'ε (by positivity))
            _ = 2 * vball n * Real.exp (u / A * (1 + 2 * ε) + ε) := by
                rw [show u / A * (1 + 2 * ε) + ε = u / A * ε + (u / A + (u / A + 1) * ε) by ring,
                  Real.exp_add (u / A * ε) (u / A + (u / A + 1) * ε)]
                generalize Real.exp (u / A * ε) = a
                generalize Real.exp (u / A + (u / A + 1) * ε) = b
                field_simp
            _ ≤ 2 * vball n * Real.exp (u + 1) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hnum u hu0 hu.2)) (by positivity)
      _ = ENNReal.ofReal (∫ u in Ioc 0 s, 2 * vball n * Real.exp (u + 1)) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((by fun_prop : Continuous fun u : ℝ => 2 * vball n * Real.exp (u + 1)).integrableOn_Ioc)
            (Filter.Eventually.of_forall fun u => by positivity)]
      _ ≤ ENNReal.ofReal (2 * vball n * Real.exp (s + 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_add_right (fun x => Real.exp x), integral_exp]
          have h1 : Real.exp (s + 1) ≤ Real.exp (s + 2) := Real.exp_le_exp.2 (by linarith)
          have h2 := Real.exp_pos (0 + 1)
          nlinarith
  calc ∫⁻ ω, (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal (g (r • (ω:V)))) ∂σ
      ≤ ∫⁻ ω, (ENNReal.ofReal (s / d) + ENNReal.ofReal (∫ u in (0:ℝ)..s, φ ω u)) ∂σ :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (s / d) * σ univ + ∫⁻ ω, ENNReal.ofReal (∫ u in (0:ℝ)..s, φ ω u) ∂σ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ ≤ ENNReal.ofReal (s * vball n) + ENNReal.ofReal (2 * vball n * Real.exp (s + 2)) := by
        refine add_le_add (le_of_eq ?_) hswap
        rw [hσ, toSphere_univ_eq, ← hn_def, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← hd_def]
        field_simp
    _ = ENNReal.ofReal (vball n * (s + 2 * Real.exp (s + 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end ShellAux
end SpherePack
