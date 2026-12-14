import SpherePack.Concentration
import SpherePack.Potential
import SpherePack.ShellInt
import SpherePack.ShellNum

/-!
# The shell integral (Lemma 5 of the proof of the `d² (log log d)²` bound, analytic part)

A Lipschitz majorant `g` of `v ↦ F_s(b_v)` on the shell `1 < ‖v‖ ≤ 1 + 4κ`, supported in the ball
of radius 2, whose integral over `V` and over every subspace `W` (of dimension `j`, its own volume) is at
most `v_j (s + 2 e^{s+2})` (Lemma 6 of the proof: constraints from all supports). Note
`b_v ≥ (1-4κ) √(2m) log‖v‖ / α(v/‖v‖)` with `α² = ∑_k ⟪H_k ω, ω⟫²`, and `√(2m)/α = j/√Z_W`, so one
function `g` serves all subspaces.

Suggested proof: `b_v ≥ (1 - 4κ) d log‖v‖ / √Z(v/‖v‖)` on the shell; take
`g(v) = F_s((1-4κ) d log⁺‖v‖ / √(Z(v/‖v‖) + η)) · cutoff(‖v‖)` (for `‖v‖ ≤ 1` this is `s · cutoff`);
in polar coordinates (`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`,
`r = e^{w/d}`) use `integral_exp_mul_Ft_le` and `integral_exp_Z_le`.
-/

open MeasureTheory Real Module Metric
noncomputable section
namespace SpherePack

open SpherePack.ShellAux

theorem shell_majorant : ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ {m : ℕ} (H : Fin m → V →ₗ[ℝ] V), IsDeformFamily H →
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    ∀ s : ℝ, 1 ≤ s → s ≤ 20 * Real.log (finrank ℝ V) →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ (finrank ℝ V : ℝ) ^ (-(1 : ℝ) / 3) →
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∃ K : NNReal, LipschitzWith K g) ∧
      (∀ v, 2 < ‖v‖ → g v = 0) ∧
      (∀ v, 1 < ‖v‖ → ‖v‖ ≤ 1 + 4 * κ → ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0 → Ft s (bval H v) ≤ g v) ∧
      ∫ v, g v ≤ vball (finrank ℝ V) * (s + 2 * Real.exp (s + 2)) ∧
      ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
        ∫ x : W, g x ≤ vball (finrank ℝ W) * (s + 2 * Real.exp (s + 2)) := by
  obtain ⟨d₁, hd₁⟩ := integral_exp_Z_le
  refine ⟨max d₁ (10 ^ 40), ?_⟩
  intro V _ _ _ _ _ hdV m H hH hm s hs1 hs2 κ hκ0 hκ1
  have hn40 : 10 ^ 40 ≤ finrank ℝ V := le_trans (le_max_right _ _) hdV
  have hd₁n : d₁ ≤ finrank ℝ V := le_trans (le_max_left _ _) hdV
  have hnR : (10:ℝ) ^ 40 ≤ (finrank ℝ V : ℝ) := by exact_mod_cast hn40
  have hpos : 0 < finrank ℝ V := lt_of_lt_of_le (by norm_num) hn40
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨h8κ, hε0, hnum⟩ := shell_numerics hnR hs0 hs2 hκ0 hκ1
  have hdpos : (0:ℝ) < (finrank ℝ V : ℝ) := by exact_mod_cast hpos
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hdpos _) hm
    exact_mod_cast this
  have hK₀ : 0 ≤ (1 - 8 * κ) * (finrank ℝ V : ℝ) := mul_nonneg (by linarith) hdpos.le
  have hA : 0 < (1 - 8 * κ) ^ 2 := by
    have : 0 < 1 - 8 * κ := by linarith
    positivity
  set ε := (finrank ℝ V : ℝ) ^ (-(1:ℝ) / 4) with hε_def
  set g := shellG H s ε ((1 - 8 * κ) * finrank ℝ V) with hg_def
  have hgc : Continuous g := (shellG_locallyLipschitz H hs0 hε0).continuous
  -- the bound on every subspace
  have hW : ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
      ∫ x : W, g x ≤ vball (finrank ℝ W) * (s + 2 * Real.exp (s + 2)) := by
    intro W hWpos
    have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
    have hjd : finrank ℝ W ≤ finrank ℝ V := Submodule.finrank_le W
    have hj0 : (0:ℝ) < (finrank ℝ W : ℝ) := by exact_mod_cast hWpos
    have hjdR : (finrank ℝ W : ℝ) ≤ (finrank ℝ V : ℝ) := by exact_mod_cast hjd
    set ε' := ((finrank ℝ W : ℝ) / finrank ℝ V) ^ 2 * ε with hε'_def
    have hε'0 : 0 < ε' := by positivity
    have hε'ε : ε' ≤ ε := by
      have h1 : ((finrank ℝ W : ℝ) / finrank ℝ V) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        exact pow_le_pow_left₀ hj0.le hjdR 2
      calc ε' ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε0.le
        _ = ε := one_mul ε
    refine shell_integral_aux (fun x : W => g x) (ZfunW H W) (ε' := ε') hs0 h8κ hε'0 hε'ε
      (hgc.comp continuous_subtype_val) (fun x => shellG_nonneg H hs0 hK₀ _)
      (fun x => shellG_le H hs0 hK₀ _)
      (fun x hx => shellG_eq_zero H hs0 hK₀ (by simpa using hx))
      (ZfunW_continuous H W) (ZfunW_nonneg H W) ?_ ?_ (fun u hu0 hus => (hnum u hu0 hus).2)
    · intro ω hω r hr1 hr2
      have hω' : ‖(ω : V)‖ = 1 := by simpa using hω
      show g ((r • ω : W) : V) ≤ _
      rw [Submodule.coe_smul]
      refine (shellG_le_Ft H _).trans (le_of_eq ?_)
      rw [shellArg_smul H hω' hr1 hr2]
      congr 1
      have hZW := Zfun_eq_ZfunW H W ω
      have hY0 := ZfunW_nonneg H W ω
      have hZ' : Zfun H (ω : V) + ε =
          ((finrank ℝ V : ℝ) / finrank ℝ W) ^ 2 * (ZfunW H W ω + ε') := by
        rw [hε'_def]
        field_simp
        linear_combination hZW
      rw [hZ', Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp
    · intro u hu0 hus
      exact hd₁ hd₁n H hH hm W hWpos (u / (1 - 8 * κ) ^ 2) (div_nonneg hu0 hA.le)
        (hnum u hu0 hus).1
  refine ⟨g, shellG_nonneg H hs0 hK₀,
    lipschitz_of_locallyLipschitz (shellG_locallyLipschitz H hs0 hε0)
      (fun v hv => shellG_eq_zero H hs0 hK₀ hv),
    fun v hv => shellG_eq_zero H hs0 hK₀ hv, ?_, ?_, hW⟩
  · intro v hv1 hv2 hS
    have hb0 : 0 ≤ bval H v := by
      unfold bval
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)) (Real.sqrt_nonneg _)
    apply le_min
    · exact Ft_antitoneOn hs0 (shellArg_nonneg H hK₀ v) hb0
        (shellArg_le_bval H hm0 (by linarith) hε0 hv1 hv2 hS)
    · refine (Ft_le hs0 hb0).trans (le_max_of_le_right ?_)
      have : 0 ≤ s * (3 - 2 * ‖v‖) := mul_nonneg hs0 (by linarith)
      nlinarith
  · -- the whole space, via `W = ⊤`
    have htop := hW ⊤ (by rw [finrank_top]; exact hpos)
    rw [finrank_top] at htop
    let e := LinearIsometryEquiv.ofTop (E := V) (⊤ : Submodule ℝ V) rfl
    rw [← (e.measurePreserving).integral_comp e.toHomeomorph.measurableEmbedding]
    simpa [e] using htop

end SpherePack
