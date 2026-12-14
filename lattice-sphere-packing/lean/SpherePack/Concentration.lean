import SpherePack.Defs
import SpherePack.Net
import SpherePack.ConcSub
import SpherePack.ConcNum

/-!
# Exponential moments of `Z` on spheres of subspaces ((26) of the proof)

Route (different from the Lipschitz-concentration argument of the paper):
For a subspace `W` of dimension `j` (the case `W = V` included) and `P_W` its projection, `M` below is
`j √(u/m) P_W (∑ ξ_k H_k) P_W` on `W`; it is no longer traceless, the extra term `tr M / j` is linear in `ξ`
with `∑_k tr(P_W H_k)² ≤ j ≤ d`, which costs `e^{u d/m}` only; `tr_W (P_W X P_W)² ≤ tr_V X²`.
1. Gaussian linearisation: `e^{uZ(ω)} = E_ξ exp(ω^T M_ξ ω)` with `ξ ~ N(0, I_m)`,
   `M_ξ = d √(u/m) ∑ ξ_k H_k`.
2. For symmetric `M` with `‖M‖_op ≤ d/4`:
   `∫_sphere e^{ω^T M ω} dσ ≤ ∫_sphere (1 - 2ω^T M ω/d)^{-d/2} dσ = σ(S) ∏ (1 - 2λ_i/d)^{-1/2}
      ≤ σ(S) exp(tr M / d + (1 + 8‖M‖_op/d) ‖M‖²_HS / d²)`
   (polar coordinates for `∫ exp(-(d/2)|v|² + v^T M v) dv`, computed in an eigenbasis).
3. `‖∑ ξ_k H_k‖_op ≤ 12 √d` outside the event `∃ x ∈ net, |⟪(∑ ξ_k H_k) x, x⟫| > 6√d`
   (net of size `9^d`); on that event bound the indicator by
   `∑_{x ∈ net} ∑_± exp(±3√d ⟪(∑ ξ_k H_k) x, x⟫ - 18 d)` and integrate in `ξ` first.
4. `E_ξ exp(⟨a, ξ⟩ + c |ξ|²) = (1 - 2c)^{-m/2} e^{|a|²/(2(1-2c))}`.
-/

open MeasureTheory Real Module Metric
open scoped ENNReal
noncomputable section
namespace SpherePack

namespace Conc

lemma ennreal_combine {K Q P e : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (he : 0 ≤ e)
    (n : ℕ) :
    ENNReal.ofReal K * ENNReal.ofReal Q + (n : ℝ≥0∞) * (2 * (ENNReal.ofReal K *
      ENNReal.ofReal (P * e))) = ENNReal.ofReal (K * Q + n * (2 * (K * (P * e)))) := by
  have hPe : 0 ≤ P * e := mul_nonneg hP he
  rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (mul_nonneg hK hQ)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hK hPe)))]

/-- Splitting off the Gaussian weight. -/
lemma exp_split {m : ℕ} (c₀ : ℝ) (b ξ : Fin m → ℝ) :
    Real.exp (c₀ + ∑ k, (-(ξ k) ^ 2 / 2 + b k * ξ k)) =
      Real.exp (∑ k, -(ξ k) ^ 2 / 2) * Real.exp (c₀ + ∑ k, b k * ξ k) := by
  rw [← Real.exp_add, Finset.sum_add_distrib]
  ring_nf

end Conc

open Conc

set_option maxHeartbeats 1000000 in
theorem integral_exp_Z_le : ∃ d₀ : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V], d₀ ≤ finrank ℝ V →
    ∀ {m : ℕ} (H : Fin m → V →ₗ[ℝ] V), IsDeformFamily H →
    (finrank ℝ V : ℝ) ^ ((19 : ℝ) / 10) ≤ m →
    ∀ (W : Submodule ℝ V), 0 < finrank ℝ W →
    ∀ u : ℝ, 0 ≤ u → u ≤ 40 * Real.log (finrank ℝ V) →
    Integrable (fun ω : sphere (0 : W) 1 => Real.exp (u * ZfunW H W ω)) (volume : Measure W).toSphere ∧
    ∫ ω : sphere (0 : W) 1, Real.exp (u * ZfunW H W ω) ∂((volume : Measure W).toSphere) ≤
      finrank ℝ W * vball (finrank ℝ W) *
        Real.exp (u + (u + 1) * (finrank ℝ V : ℝ) ^ (-(1 : ℝ) / 4)) := by
  obtain ⟨d₀, hd₀⟩ := conc_numerics
  refine ⟨d₀, ?_⟩
  intro V _ _ _ _ _ hdV m H hH hm W hW u hu0 hu
  obtain ⟨hd1, hκD, hc14, hnum⟩ := hd₀ (finrank ℝ V) hdV m hm u hu0 hu
    ((finrank ℝ V : ℝ) * √(u / m)) (12 * ((finrank ℝ V : ℝ) * √(u / m)) * √(finrank ℝ V : ℝ))
    ((1 + 8 * (12 * ((finrank ℝ V : ℝ) * √(u / m)) * √(finrank ℝ V : ℝ)) / (finrank ℝ V : ℝ)) *
      ((finrank ℝ V : ℝ) * √(u / m)) ^ 2 / (finrank ℝ V : ℝ) ^ 2) rfl rfl rfl
  set d := finrank ℝ V with hd
  set D : ℝ := (d : ℝ) with hD
  set β := √(u / m) with hβ
  set lam := D * β with hlam
  set κ := 12 * lam * √D with hκ
  set c := (1 + 8 * κ / D) * lam ^ 2 / D ^ 2 with hc
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hd1
  have hD0 : 0 < D := by linarith
  have hmpos : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ D ^ ((19 : ℝ) / 10) := Real.one_le_rpow hD1 (by norm_num)
    linarith
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = u / m := Real.sq_sqrt (div_nonneg hu0 hmpos.le)
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  -- the subspace
  set j := finrank ℝ W with hj
  set J : ℝ := (j : ℝ) with hJ
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast hW
  have hJ0 : 0 < J := by linarith
  have hJD : J ≤ D := by rw [hJ, hD]; exact_mod_cast Submodule.finrank_le W
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) hW
  set lamW := J * β with hlamW
  set κW := 12 * lamW * √D with hκW
  have hlamW0 : 0 ≤ lamW := by rw [hlamW]; positivity
  have hlamWle : lamW ≤ lam := mul_le_mul_of_nonneg_right hJD hβ0
  have h12 : 12 * β * √D ≤ 1 / 4 := by
    have h : D * (12 * β * √D) ≤ D * (1 / 4) := by
      calc D * (12 * β * √D) = κ := by rw [hκ, hlam]; ring
        _ ≤ D / 4 := hκD
        _ = D * (1 / 4) := by ring
    exact le_of_mul_le_mul_left h hD0
  have hκWJ : κW ≤ (finrank ℝ W : ℝ) / 4 := by
    show κW ≤ J / 4
    calc κW = J * (12 * β * √D) := by rw [hκW, hlamW]; ring
      _ ≤ J * (1 / 4) := mul_le_mul_of_nonneg_left h12 hJ0.le
      _ = J / 4 := by ring
  have hcW : (1 + 8 * κW / J) * lamW ^ 2 / J ^ 2 = c := by
    rw [hc, hκW, hκ, hlamW, hlam]
    field_simp
  set σ := (volume : Measure W).toSphere with hσ
  set K : ℝ := J * vball j with hK
  have hK0 : 0 ≤ K := by
    rw [hK, hJ, d_vball_eq j hW]
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < J / 2)
    positivity
  have hσuniv : σ Set.univ = ENNReal.ofReal K := toSphere_univ_eq
  -- quadratic coordinates
  set q : V → Fin m → ℝ := fun v k => inner ℝ (H k v) v with hq
  have hqc : ∀ k, Continuous fun v : V => q v k := fun k =>
    (H k).continuous_of_finiteDimensional.inner continuous_id
  have hq1 : ∀ v : V, ‖v‖ = 1 → ∑ k, (q v k) ^ 2 ≤ 1 := by
    intro v hv
    have := sum_sq_inner_le hH v
    rwa [hv, one_pow] at this
  have hω1 : ∀ ω : sphere (0 : W) 1, ‖((ω : W) : V)‖ = 1 := fun ω => norm_eq_of_mem_sphere ω
  set a : sphere (0 : W) 1 → Fin m → ℝ := fun ω k => lamW * q ((ω : W) : V) k with ha
  have hameas : ∀ k, Measurable fun ω : sphere (0 : W) 1 => a ω k := fun k =>
    (continuous_const.mul ((hqc k).comp
      (continuous_subtype_val.comp continuous_subtype_val))).measurable
  have hlamW2 : lamW ^ 2 = J ^ 2 * (u / m) := by rw [hlamW, mul_pow, hβ2]
  have huZ : ∀ ω : sphere (0 : W) 1, u * ZfunW H W ω = ∑ k, (a ω k) ^ 2 / 2 := by
    intro ω
    have h1 : ∑ k, (a ω k) ^ 2 / 2 = lamW ^ 2 / 2 * ∑ k, (q ((ω : W) : V) k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ha]
      ring
    rw [h1, hlamW2]
    show u * (J ^ 2 / (2 * m) * ∑ k, (inner ℝ (H k ((ω : W) : V)) ((ω : W) : V)) ^ 2) = _
    simp only [hq]
    field_simp
  -- the Gaussian weight and the function `F`
  set P := √(2 * π) ^ m with hP
  have hP0 : 0 < P := by positivity
  set G : (Fin m → ℝ) → ℝ := fun ξ => Real.exp (∑ k, -(ξ k) ^ 2 / 2) with hG
  set F : (Fin m → ℝ) → ℝ≥0∞ := fun ξ =>
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, ξ k * a ω k)) ∂σ with hF
  have hFmeas : Measurable F := by
    have hj : Measurable fun p : sphere (0 : W) 1 × (Fin m → ℝ) =>
        ENNReal.ofReal (Real.exp (∑ k, p.2 k * a p.1 k)) := by
      refine ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (Finset.measurable_sum _ fun k _ => ?_))
      exact ((measurable_pi_apply k).comp measurable_snd).mul ((hameas k).comp measurable_fst)
    exact hj.lintegral_prod_left'
  -- general Fubini identity
  have hfub : ∀ (b : Fin m → ℝ) (c₀ : ℝ),
      ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (Real.exp (c₀ + ∑ k, (-(ξ k) ^ 2 / 2 + b k * ξ k))) * F ξ =
        ∫⁻ ω, ENNReal.ofReal (P * Real.exp (c₀ + ∑ k, (b k + a ω k) ^ 2 / 2)) ∂σ :=
    fun b c₀ => fubini_gauss σ a hameas b c₀
  -- main identity
  have hmain : ENNReal.ofReal P * ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ZfunW H W ω)) ∂σ =
      ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (G ξ) * F ξ := by
    have h := hfub (fun _ => 0) 0
    have hl : ∀ ξ : Fin m → ℝ, Real.exp (0 + ∑ k, (-(ξ k) ^ 2 / 2 + (fun _ => (0 : ℝ)) k * ξ k)) =
        G ξ := by
      intro ξ
      simp only [hG, zero_mul, add_zero, zero_add]
    simp_rw [hl] at h
    rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul hP0.le, huZ]
    simp only [zero_add]
  -- the net
  obtain ⟨S, hS1, hScard, hSnet⟩ := exists_sphere_net (V := V)
  set t := 3 * √D with ht
  have ht2 : t ^ 2 = 9 * D := by rw [ht, mul_pow, Real.sq_sqrt hD0.le]; ring
  have htD : t * (6 * √D) = 18 * D := by
    rw [ht]
    have := Real.mul_self_sqrt hD0.le
    linarith [show 3 * √D * (6 * √D) = 18 * (√D * √D) by ring]
  set τ := tauW H W with hτ
  have hτsq : ∑ k, (τ k) ^ 2 ≤ J := sum_tauW_sq_le hH W
  set A : (Fin m → ℝ) → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal (K * Real.exp (β * ∑ k, τ k * ξ k + c * ∑ k, (ξ k) ^ 2)) with hA
  set E : V → (Fin m → ℝ) → ℝ≥0∞ := fun x ξ =>
    ENNReal.ofReal (Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + (t * q x k) * ξ k))) * F ξ +
    ENNReal.ofReal (Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + (-(t * q x k)) * ξ k))) * F ξ
    with hE
  -- pointwise bound in `ξ`
  have hpt : ∀ ξ : Fin m → ℝ,
      ENNReal.ofReal (G ξ) * F ξ ≤ ENNReal.ofReal (G ξ) * A ξ + ∑ x ∈ S, E x ξ := by
    intro ξ
    by_cases hgood : ∀ x ∈ S, |∑ k, ξ k * q x k| ≤ 6 * √D
    · have hFA : F ξ ≤ A ξ := by
        set X : V →ₗ[ℝ] V := ∑ k, (lamW * ξ k) • H k with hX
        have hXs : X.IsSymmetric := comb_symm hH _
        set Mξ : W →ₗ[ℝ] W := compr W X with hMξ
        have hXinner : ∀ v : V, inner ℝ (X v) v = lamW * ∑ k, ξ k * q v k := by
          intro v
          rw [hX, comb_apply_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hq]
          ring
        have hFM : F ξ = ∫⁻ ω, ENNReal.ofReal (Real.exp (inner ℝ (Mξ ω) (ω : W))) ∂σ := by
          refine lintegral_congr fun ω => ?_
          rw [hMξ, compr_inner, hXinner, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [ha]
          ring
        have hS' : ∀ x ∈ S, |inner ℝ (X x) x| ≤ lamW * (6 * √D) := by
          intro x hx
          rw [hXinner, abs_mul, abs_of_nonneg hlamW0]
          exact mul_le_mul_of_nonneg_left (hgood x hx) hlamW0
        have hop : ∀ w : W, |inner ℝ (Mξ w) w| ≤ κW * ‖w‖ ^ 2 := by
          intro w
          rw [hMξ, compr_inner]
          have := hSnet X hXs _ hS' (w : V)
          calc _ ≤ 2 * (lamW * (6 * √D)) * ‖(w : V)‖ ^ 2 := this
            _ = κW * ‖w‖ ^ 2 := by rw [hκW]; norm_cast; ring
        have hL := lintegral_sphere_exp_quad_le Mξ (compr_symm W hXs) hκWJ hop
        rw [hFM]
        refine hL.trans (ENNReal.ofReal_le_ofReal ?_)
        have htr : LinearMap.trace ℝ W Mξ = lamW * ∑ k, τ k * ξ k := by
          rw [hMξ, hX, compr_comb_trace, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [hτ]; ring
        have htr2 : LinearMap.trace ℝ W (Mξ ∘ₗ Mξ) ≤ lamW ^ 2 * ∑ k, (ξ k) ^ 2 := by
          calc LinearMap.trace ℝ W (Mξ ∘ₗ Mξ) ≤ LinearMap.trace ℝ V (X ∘ₗ X) :=
                compr_trace_sq_le W hXs
            _ = ∑ k, (lamW * ξ k) ^ 2 := by rw [hX, comb_trace_sq hH]
            _ = lamW ^ 2 * ∑ k, (ξ k) ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
        show J * vball j * Real.exp (LinearMap.trace ℝ W Mξ / J +
            (1 + 8 * κW / J) * LinearMap.trace ℝ W (Mξ ∘ₗ Mξ) / J ^ 2) ≤
          K * Real.exp (β * ∑ k, τ k * ξ k + c * ∑ k, (ξ k) ^ 2)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
        have hκW0 : 0 ≤ κW := by rw [hκW]; positivity
        have e1 : LinearMap.trace ℝ W Mξ / J = β * ∑ k, τ k * ξ k := by
          rw [htr, hlamW]
          field_simp
        have e2 : (1 + 8 * κW / J) * LinearMap.trace ℝ W (Mξ ∘ₗ Mξ) / J ^ 2 ≤
            c * ∑ k, (ξ k) ^ 2 := by
          rw [← hcW]
          have hpos : 0 ≤ (1 + 8 * κW / J) / J ^ 2 := by positivity
          calc (1 + 8 * κW / J) * LinearMap.trace ℝ W (Mξ ∘ₗ Mξ) / J ^ 2
              = (1 + 8 * κW / J) / J ^ 2 * LinearMap.trace ℝ W (Mξ ∘ₗ Mξ) := by ring
            _ ≤ (1 + 8 * κW / J) / J ^ 2 * (lamW ^ 2 * ∑ k, (ξ k) ^ 2) :=
                mul_le_mul_of_nonneg_left htr2 hpos
            _ = _ := by ring
        linarith
      calc ENNReal.ofReal (G ξ) * F ξ ≤ ENNReal.ofReal (G ξ) * A ξ := by gcongr
        _ ≤ _ := le_self_add
    · push Not at hgood
      obtain ⟨x, hxS, hx⟩ := hgood
      set y := ∑ k, ξ k * q x k with hy
      have hsplitP : Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + (t * q x k) * ξ k)) =
          G ξ * Real.exp (-18 * D + t * y) := by
        rw [exp_split, hy, Finset.mul_sum]
        congr 3
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hsplitN : Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + (-(t * q x k)) * ξ k)) =
          G ξ * Real.exp (-18 * D - t * y) := by
        rw [exp_split, hy, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 3
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-18 * D + t * y)) +
          ENNReal.ofReal (Real.exp (-18 * D - t * y)) := by
        have ht0 : 0 ≤ t := by rw [ht]; positivity
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0] at hx
          have : 18 * D ≤ t * y := by
            rw [← htD]
            exact mul_le_mul_of_nonneg_left hx.le ht0
          have h1 : 1 ≤ Real.exp (-18 * D + t * y) := Real.one_le_exp (by linarith)
          calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ ENNReal.ofReal (Real.exp (-18 * D + t * y)) := ENNReal.ofReal_le_ofReal h1
            _ ≤ _ := le_self_add
        · rw [abs_of_neg hy0] at hx
          have : 18 * D ≤ -(t * y) := by
            rw [← htD, ← mul_neg]
            exact mul_le_mul_of_nonneg_left hx.le ht0
          have h1 : 1 ≤ Real.exp (-18 * D - t * y) := Real.one_le_exp (by linarith)
          calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ ENNReal.ofReal (Real.exp (-18 * D - t * y)) := ENNReal.ofReal_le_ofReal h1
            _ ≤ _ := le_add_self
      have hEx : ENNReal.ofReal (G ξ) * F ξ ≤ E x ξ := by
        simp only [hE]
        rw [hsplitP, hsplitN, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (Real.exp_pos _).le, ← add_mul, ← mul_add]
        calc ENNReal.ofReal (G ξ) * F ξ = ENNReal.ofReal (G ξ) * 1 * F ξ := by rw [mul_one]
          _ ≤ _ := by gcongr
      calc ENNReal.ofReal (G ξ) * F ξ ≤ E x ξ := hEx
        _ ≤ ∑ x ∈ S, E x ξ := Finset.single_le_sum (f := fun x => E x ξ) (fun _ _ => zero_le) hxS
        _ ≤ _ := le_add_self
  -- the Gaussian (good) term
  set bq := 1 / 2 - c with hbq
  have hbq4 : 1 / 4 ≤ bq := by rw [hbq]; linarith
  have hbq0 : 0 < bq := by linarith
  have hAint : ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (G ξ) * A ξ =
      ENNReal.ofReal K * ENNReal.ofReal
        (∏ k, (√(π / bq) * Real.exp ((β * τ k) ^ 2 / (4 * bq)))) := by
    rw [← lintegral_gauss_quad hbq0 (fun k => β * τ k),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ => ?_
    simp only [hA, hG]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK0]
    congr 1
    rw [mul_left_comm, ← Real.exp_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbq]
    ring
  have hAmeas : Measurable fun ξ : Fin m → ℝ => ENNReal.ofReal (G ξ) * A ξ := by
    have h1 : Measurable fun ξ : Fin m → ℝ => ENNReal.ofReal (G ξ) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (Finset.measurable_sum _ fun k _ => (((measurable_pi_apply k).pow_const 2).neg).div_const 2))
    have h2 : Measurable A :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul (Finset.measurable_sum _ fun k _ =>
          measurable_const.mul (measurable_pi_apply k))).add
        (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
          (measurable_pi_apply k).pow_const 2)))))
    exact h1.mul h2
  -- the error terms
  set B : ℝ≥0∞ := ENNReal.ofReal K * ENNReal.ofReal (P * Real.exp (-9 * D + lam ^ 2)) with hB
  have herr1 : ∀ x ∈ S, ∀ s : ℝ, s ^ 2 = 9 * D →
      ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal
        (Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + (s * q x k) * ξ k))) * F ξ ≤ B := by
    intro x hx s hs
    rw [hfub (fun k => s * q x k) (-18 * D)]
    calc ∫⁻ ω, ENNReal.ofReal (P * Real.exp (-18 * D + ∑ k, (s * q x k + a ω k) ^ 2 / 2)) ∂σ
        ≤ ∫⁻ _ω, ENNReal.ofReal (P * Real.exp (-9 * D + lam ^ 2)) ∂σ := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP0.le
          have hqx := hq1 x (hS1 x hx)
          have hqω := hq1 _ (hω1 ω)
          have hsum : ∑ k, (s * q x k + a ω k) ^ 2 / 2 ≤
              s ^ 2 * ∑ k, (q x k) ^ 2 + lamW ^ 2 * ∑ k, (q ((ω : W) : V) k) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [ha]
            nlinarith [sq_nonneg (s * q x k - lamW * q ((ω : W) : V) k)]
          have h1 : s ^ 2 * ∑ k, (q x k) ^ 2 ≤ 9 * D := by
            rw [hs]
            nlinarith
          have h2 : lamW ^ 2 * ∑ k, (q ((ω : W) : V) k) ^ 2 ≤ lamW ^ 2 := by
            nlinarith [sq_nonneg lamW]
          have h3 : lamW ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hlamW0 hlamWle 2
          linarith
      _ = B := by
          rw [lintegral_const, hσuniv, hB, mul_comm]
  have hm1 : ∀ b : Fin m → ℝ, Measurable fun ξ : Fin m → ℝ =>
      ENNReal.ofReal (Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + b k * ξ k))) * F ξ := by
    intro b
    have h : Measurable fun ξ : Fin m → ℝ =>
        ENNReal.ofReal (Real.exp (-18 * D + ∑ k, (-(ξ k) ^ 2 / 2 + b k * ξ k))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.add
        (Finset.measurable_sum _ fun k _ =>
          (((measurable_pi_apply k).pow_const 2).neg.div_const 2).add
            (measurable_const.mul (measurable_pi_apply k)))))
    exact h.mul hFmeas
  have hEmeas : ∀ x ∈ S, Measurable (E x) := by
    intro x _
    exact (hm1 fun k => t * q x k).add (hm1 fun k => -(t * q x k))
  have hEint : ∀ x ∈ S, ∫⁻ ξ, E x ξ ≤ 2 * B := by
    intro x hx
    simp only [hE]
    rw [lintegral_add_left (hm1 fun k => t * q x k)]
    have h1 := herr1 x hx t ht2
    have h2 := herr1 x hx (-t) (by rw [neg_sq, ht2])
    have e2 : ∀ ξ : Fin m → ℝ, ∑ k, (-(ξ k) ^ 2 / 2 + (-(t * q x k)) * ξ k) =
        ∑ k, (-(ξ k) ^ 2 / 2 + (-t * q x k) * ξ k) := by
      intro ξ
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [e2]
    calc _ ≤ B + B := add_le_add h1 h2
      _ = 2 * B := by rw [two_mul]
  -- assembling
  set Q := ∏ k, (√(π / bq) * Real.exp ((β * τ k) ^ 2 / (4 * bq))) with hQ
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun k _ => by positivity
  have hQle : Q ≤ √(π / (1 / 2 - c)) ^ m * Real.exp (u * D / m) := by
    rw [hQ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, hbq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hs : ∑ k, (β * τ k) ^ 2 / (4 * bq) = β ^ 2 * (∑ k, (τ k) ^ 2) / (4 * bq) := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← hbq, hs, hβ2, div_le_iff₀ (by positivity)]
    have h1 : u / m * ∑ k, (τ k) ^ 2 ≤ u / m * D :=
      mul_le_mul_of_nonneg_left (hτsq.trans hJD) (div_nonneg hu0 hmpos.le)
    have h2 : u * D / m = u / m * D := by ring
    have h3 : 0 ≤ u / m * D := by positivity
    nlinarith
  have hbound : ENNReal.ofReal P * ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ZfunW H W ω)) ∂σ ≤
      ENNReal.ofReal P * ENNReal.ofReal (K * Real.exp (u + (u + 1) * D ^ (-(1 : ℝ) / 4))) := by
    rw [hmain]
    calc ∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (G ξ) * F ξ
        ≤ ∫⁻ ξ : Fin m → ℝ, (ENNReal.ofReal (G ξ) * A ξ + ∑ x ∈ S, E x ξ) := lintegral_mono hpt
      _ = (∫⁻ ξ : Fin m → ℝ, ENNReal.ofReal (G ξ) * A ξ) + ∑ x ∈ S, ∫⁻ ξ, E x ξ := by
          rw [lintegral_add_left hAmeas, lintegral_finsetSum S hEmeas]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal Q + ∑ _x ∈ S, 2 * B := by
          rw [hAint]
          exact add_le_add le_rfl (Finset.sum_le_sum hEint)
      _ = ENNReal.ofReal (K * Q +
            S.card * (2 * (K * (P * Real.exp (-9 * D + lam ^ 2))))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hB]
          exact ennreal_combine hK0 hQ0 hP0.le (Real.exp_pos _).le _
      _ ≤ ENNReal.ofReal (P * (K * Real.exp (u + (u + 1) * D ^ (-(1 : ℝ) / 4)))) := by
          apply ENNReal.ofReal_le_ofReal
          set Q₀ := √(π / (1 / 2 - c)) ^ m with hQ₀
          set e := Real.exp (-9 * D + lam ^ 2) with he
          set X := Real.exp (u * D / m) with hXe
          have he0 : 0 ≤ e := (Real.exp_pos _).le
          have h1 : K * Q + S.card * (2 * (K * (P * e))) = K * P * (Q / P + 2 * S.card * e) := by
            field_simp
          have h2 : Q / P + 2 * S.card * e ≤ Q₀ / P * X + 2 * 9 ^ d * e := by
            have : (S.card : ℝ) ≤ 9 ^ d := hScard
            have hQP : Q / P ≤ Q₀ / P * X := by
              rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hQle hP0.le
            gcongr
          rw [h1]
          calc K * P * (Q / P + 2 * S.card * e) ≤ K * P * (Q₀ / P * X + 2 * 9 ^ d * e) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ K * P * Real.exp (u + (u + 1) * D ^ (-(1 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hnum (by positivity)
            _ = _ := by ring
      _ = _ := ENNReal.ofReal_mul hP0.le
  have hI : ∫⁻ ω, ENNReal.ofReal (Real.exp (u * ZfunW H W ω)) ∂σ ≤
      ENNReal.ofReal (K * Real.exp (u + (u + 1) * D ^ (-(1 : ℝ) / 4))) :=
    (ENNReal.mul_le_mul_iff_right (by simpa using hP0) ENNReal.ofReal_ne_top).mp hbound
  -- conclusion
  have hZc : Continuous fun ω : sphere (0 : W) 1 => Real.exp (u * ZfunW H W ω) := by
    simp only [ZfunW]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun k _ =>
        ((hqc k).comp (continuous_subtype_val.comp continuous_subtype_val)).pow 2)))
  have hnn : 0 ≤ᵐ[σ] fun ω : sphere (0 : W) 1 => Real.exp (u * ZfunW H W ω) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  refine ⟨⟨hZc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (lt_of_le_of_lt hI ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hZc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hI

end SpherePack
