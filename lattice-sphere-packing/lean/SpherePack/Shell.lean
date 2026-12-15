import SpherePack.ShellKernel
import SpherePack.ShellNum
import SpherePack.ShellAux

/-!
# Lemma 3.2: the shell integral

A Lipschitz majorant \`g\` of \`v ↦ Φ_s(b_v)\` on the shell \`1 < ‖v‖ ≤ 1 + 4κ\`, supported in the ball
of radius 2, whose integral over every subspace \`W\` of dimension \`j ≥ 1\` (and over \`V\`) is at most
\`κ_j (s + 2 e^{s+2})\`.

The majorant is \`min (Φ_s(b̃_v)) (max 0 (s (4 - 2‖v‖)))\` with the regularised offset
\`b̃_v = √(m/2) (‖v‖² - 1)₊ / √(∑ c_k² + η) ≤ b_v\`; it is Lipschitz because \`η > 0\`. Writing
\`Φ_s = ∫₀ˢ φ_t dt\`, the integral over \`W\` is bounded for each \`t\` by \`shell_kernel\` (the random
ellipsoid section volume, Lemma 3.2) at time \`(1 + 1/(4s)) t\` where \`∑ c_k² ≥ 4 s η\`, and by a
Gaussian tail near the unit sphere where \`∑ c_k² < 4 s η\`.
-/

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack

namespace Ell

open SpherePack.ShellAux

section Defs

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A locally Lipschitz function vanishing outside a ball is Lipschitz. -/
lemma lipschitz_of_locallyLipschitz' {g : V → ℝ} (hg : LocallyLipschitz g) {R : ℝ}
    (hR : ∀ v, R < ‖v‖ → g v = 0) : ∃ K : NNReal, LipschitzWith K g := by
  have hc : IsCompact (closedBall (0 : V) (R + 1)) := isCompact_closedBall _ _
  obtain ⟨K, hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨Real.toNNReal (K + max M 0), LipschitzWith.of_dist_le' fun x y => ?_⟩
  have hK0 : (0:ℝ) ≤ K := K.2
  have key : ∀ x y : V, R + 1 < ‖x‖ → dist (g x) (g y) ≤ (K + max M 0) * dist x y := by
    intro x y hx
    rw [hR x (by linarith)]
    by_cases hy : R < ‖y‖
    · rw [hR y hy, dist_self]; positivity
    · replace hy := not_lt.1 hy
      have hdist : 1 ≤ dist x y := by
        rw [dist_eq_norm]
        have := norm_sub_norm_le x y
        linarith
      have hgy : ‖g y‖ ≤ M := hM y (by rw [mem_closedBall_zero_iff]; linarith)
      rw [dist_comm, dist_zero_right]
      calc ‖g y‖ ≤ max M 0 := hgy.trans (le_max_left _ _)
        _ = max M 0 * 1 := (mul_one _).symm
        _ ≤ (K + max M 0) * dist x y := by
          apply mul_le_mul (by linarith) hdist (by norm_num) (by positivity)
  by_cases hx : R + 1 < ‖x‖
  · exact key x y hx
  by_cases hy : R + 1 < ‖y‖
  · rw [dist_comm, dist_comm x]; exact key y x hy
  replace hx := not_lt.1 hx
  replace hy := not_lt.1 hy
  have := hK.dist_le_mul x (by rwa [mem_closedBall_zero_iff]) y (by rwa [mem_closedBall_zero_iff])
  calc dist (g x) (g y) ≤ K * dist x y := this
    _ ≤ (K + max M 0) * dist x y := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      linarith [le_max_right M 0]

variable {m : ℕ} (H : Fin m → V →ₗ[ℝ] V)

/-- The regularised offset \`b̃_v = √(m/2) (‖v‖² - 1)₊ / √(∑ c_k² + η)\`. -/
def btil (η : ℝ) (v : V) : ℝ :=
  √((m : ℝ) / 2) * max (‖v‖ ^ 2 - 1) 0 / √(∑ k, (inner ℝ (H k v) v) ^ 2 + η)

/-- The majorant \`min (Φ_s(b̃_v)) (max 0 (s (4 - 2‖v‖)))\`. -/
def gReg (s η : ℝ) (v : V) : ℝ := min (Ft s (btil H η v)) (max 0 (s * (4 - 2 * ‖v‖)))

lemma btil_nonneg (η : ℝ) (v : V) : 0 ≤ btil H η v := by
  unfold btil
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) (Real.sqrt_nonneg _)

lemma gReg_nonneg {s : ℝ} (hs : 0 ≤ s) (η : ℝ) (v : V) : 0 ≤ gReg H s η v :=
  le_min (Ft_nonneg hs (btil_nonneg H η v)) (le_max_left _ _)

lemma gReg_le_Ft (s η : ℝ) (v : V) : gReg H s η v ≤ Ft s (btil H η v) := min_le_left _ _

lemma gReg_le {s : ℝ} (hs : 0 ≤ s) (η : ℝ) (v : V) : gReg H s η v ≤ s :=
  (gReg_le_Ft H s η v).trans (Ft_le hs (btil_nonneg H η v))

lemma gReg_eq_zero {s : ℝ} (hs : 0 ≤ s) (η : ℝ) {v : V} (hv : 2 < ‖v‖) : gReg H s η v = 0 := by
  apply le_antisymm _ (gReg_nonneg H hs η v)
  refine (min_le_right _ _).trans (le_of_eq ?_)
  apply max_eq_left
  nlinarith

lemma btil_locallyLipschitz {η : ℝ} (hη : 0 < η) : LocallyLipschitz (btil H η) := by
  have hH : ∀ k, ContDiff ℝ 1 (H k) := fun k => by
    simpa using (LinearMap.toContinuousLinearMap (H k)).contDiff
  have hc : ContDiff ℝ 1 (fun v : V => ∑ k, (inner ℝ (H k v) v) ^ 2 + η) :=
    (ContDiff.sum fun k _ => ((hH k).inner ℝ contDiff_id).pow 2).add contDiff_const
  have hpos : ∀ v : V, 0 < ∑ k, (inner ℝ (H k v) v) ^ 2 + η := fun v => by positivity
  have hΨ : ContDiff ℝ 1 (fun p : ℝ × V =>
      √((m : ℝ) / 2) * p.1 / √(∑ k, (inner ℝ (H k p.2) p.2) ^ 2 + η)) :=
    (contDiff_const.mul contDiff_fst).div ((hc.comp contDiff_snd).sqrt fun p => (hpos p.2).ne')
      fun p => (Real.sqrt_pos.2 (hpos p.2)).ne'
  have h1 : LocallyLipschitz (fun v : V => max (‖v‖ ^ 2 - 1) 0) :=
    (((contDiff_norm_sq ℝ).sub contDiff_const :
      ContDiff ℝ 1 (fun v : V => ‖v‖ ^ 2 - 1)).locallyLipschitz).max (LocallyLipschitz.const 0)
  exact hΨ.locallyLipschitz.comp (h1.prodMk LocallyLipschitz.id)

lemma gReg_locallyLipschitz {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    LocallyLipschitz (gReg H s η) := by
  have hχ : LocallyLipschitz (fun v : V => max 0 (s * (4 - 2 * ‖v‖))) := by
    have : LocallyLipschitz (fun r : ℝ => s * (4 - 2 * r)) :=
      (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => s * (4 - 2 * r))).locallyLipschitz
    exact (LocallyLipschitz.const 0).max (this.comp lipschitzWith_one_norm.locallyLipschitz)
  exact ((Ft_lipschitz hs).locallyLipschitz.comp (btil_locallyLipschitz H hη)).min hχ

lemma Ft_bval_le_gReg {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) {v : V} (hv1 : 1 < ‖v‖)
    (hv2 : ‖v‖ ≤ 3 / 2) (hc : ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0) :
    Ft s (bval H v) ≤ gReg H s η v := by
  have hS0 : 0 ≤ ∑ k, (inner ℝ (H k v) v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSpos : 0 < ∑ k, (inner ℝ (H k v) v) ^ 2 := lt_of_le_of_ne hS0 (Ne.symm hc)
  have hnum : 0 ≤ √((m : ℝ) / 2) * (‖v‖ ^ 2 - 1) := mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
  have hb0 : 0 ≤ bval H v := div_nonneg hnum (Real.sqrt_nonneg _)
  have hle : btil H η v ≤ bval H v := by
    unfold btil bval
    rw [max_eq_left (by nlinarith)]
    exact div_le_div_of_nonneg_left hnum (Real.sqrt_pos.2 hSpos)
      (Real.sqrt_le_sqrt (by linarith))
  apply le_min
  · exact Ft_antitoneOn hs (Set.mem_Ici.2 (btil_nonneg H η v)) (Set.mem_Ici.2 hb0) hle
  · refine (Ft_le hs hb0).trans (le_max_of_le_right ?_)
    have : 0 ≤ s * (3 - 2 * ‖v‖) := mul_nonneg hs (by linarith)
    nlinarith

lemma continuous_btil {η : ℝ} (hη : 0 < η) : Continuous (btil H η) :=
  (btil_locallyLipschitz H hη).continuous

end Defs

lemma ofReal_Ft {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    ENNReal.ofReal (Ft s y) = ∫⁻ t in Ioc 0 s, ENNReal.ofReal (Pt t y) := by
  rw [Ft, intervalIntegral.integral_of_le hs, ofReal_integral_eq_lintegral_ofReal]
  · exact (Pt_intervalIntegrable y s).1
  · exact Filter.Eventually.of_forall fun t => PotAux.Pt_nonneg t y

lemma Pt_le_exp {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : Pt t y ≤ Real.exp (-(y ^ 2) / (4 * t)) := by
  have h := erfc_le_exp (x := y / (2 * √t)) (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt ht.le] at h
  have e : -(y ^ 2 / (2 ^ 2 * t)) = -(y ^ 2) / (4 * t) := by ring
  rw [e] at h
  exact h

lemma measurable_Pt_uncurry : Measurable (fun p : ℝ × ℝ => Pt p.1 p.2) := by
  unfold Pt
  exact erfc_continuous.measurable.comp (measurable_snd.div
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_fst)))

section Integral

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 2000000 in
/-- Lemma 3.2 integrated in time, for the regularised majorant. -/
theorem integral_gReg_le {m : ℕ} (hm : 0 < m) (H : Fin m → V →ₗ[ℝ] V) (hH : IsDeformFamily H)
    (W : Submodule ℝ V) (hW : 0 < finrank ℝ W) {s η ε ρ : ℝ} (hs : 1 ≤ s) (hη : 0 < η)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hρ : 0 ≤ ρ)
    (hN : ∀ t, 0 < t → t ≤ s + 1 / 4 →
      2 * t / (m * (1 - ε)) ≤ 1 / 2 ∧
      (1 - 2 * t / (m * (1 - ε))) ^ (-(m : ℝ) / 2) *
          Real.exp (t * finrank ℝ W / (2 * m * (1 - 2 * t / (m * (1 - ε))))) ≤
        Real.exp (t + 1 / 4) ∧
      (2 : ℝ) ^ finrank ℝ W * (2 * 9 ^ finrank ℝ V) * Real.exp (-(ε ^ 2 * m) / (32 * t)) ≤ 1)
    (hN4 : √(1 + ρ) ^ finrank ℝ W +
      (2 : ℝ) ^ finrank ℝ W * Real.exp (-(m * ρ ^ 2) / (8 * s * (4 * s + 1) * η)) ≤ 3) :
    ∫ w : W, gReg H s η w ≤ vball (finrank ℝ W) * (s + 2 * Real.exp (s + 2)) := by
  classical
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  set j := finrank ℝ W with hj
  set vb := vball j with hvb
  have hvb0 : 0 < vb := Mach.vball_pos j
  have hs0 : 0 ≤ s := by linarith
  have hs0' : 0 < s := by linarith
  set l2 : ℝ := 1 + 1 / (4 * s) with hl2
  have hl21 : 1 ≤ l2 := by rw [hl2]; linarith [show (0:ℝ) ≤ 1 / (4 * s) by positivity]
  have hl2s : l2 * s = s + 1 / 4 := by rw [hl2]; field_simp
  set e₀ := Real.exp (-(m * ρ ^ 2) / (8 * s * (4 * s + 1) * η)) with he₀
  set ann : Set W := {w | 1 < ‖w‖ ∧ ‖w‖ ≤ 2} with hann
  have hannm : MeasurableSet ann :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hbc : Continuous fun w : W => btil H η (w : V) :=
    (continuous_btil H hη).comp continuous_subtype_val
  -- the volume of balls in \`W\`
  have hball : ∀ r : ℝ, 0 ≤ r → volume (closedBall (0 : W) r) = ENNReal.ofReal (r ^ j * vb) := by
    intro r hr
    rw [InnerProductSpace.volume_closedBall, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr]
    rfl
  -- for each time, the bound from Lemma 3.2
  have hTime : ∀ t ∈ Ioc 0 s, ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H η w))) w
      ≤ ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + 1 / 4) + 1) + 3 * vb) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hts : t ≤ s := ht.2
    have ht' : 0 < l2 * t := by positivity
    have ht's : l2 * t ≤ s + 1 / 4 := by rw [← hl2s]; exact mul_le_mul_of_nonneg_left hts (by linarith)
    obtain ⟨hx, hG, hB⟩ := hN (l2 * t) ht' ht's
    set h : W → ℝ := fun w => Real.exp (-(m * (‖w‖ ^ 2 - 1) ^ 2) / (8 * t * (4 * s + 1) * η)) with hh
    have hpt : ∀ w : W, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H η w))) w ≤
        (shellSet H W).indicator (fun w => ENNReal.ofReal (Pt (l2 * t) (bval H (w : V)))) w +
        ann.indicator (fun w => ENNReal.ofReal (h w)) w := by
      intro w
      by_cases hw : w ∈ ann
      · rw [indicator_of_mem hw, indicator_of_mem hw]
        have hw1 : 1 < ‖(w : V)‖ := hw.1
        set S := ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 with hS
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
        set num := √((m : ℝ) / 2) * (‖(w : V)‖ ^ 2 - 1) with hnum
        have hnum0 : 0 ≤ num := mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
        have hbt : btil H η w = num / √(S + η) := by
          rw [btil, max_eq_left (by nlinarith)]
        by_cases hSK : 4 * s * η ≤ S
        · -- the main part: compare with the exact offset at a slightly later time
          have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hSK
          have hwS : w ∈ shellSet H W := ⟨hw.1, hw.2, hSpos.ne'⟩
          rw [indicator_of_mem hwS]
          refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          have hbv : bval H w = num / √S := rfl
          unfold Pt
          apply erfc_antitone
          rw [hbt, hbv, Real.sqrt_mul (by linarith) t]
          have hsq : √(S + η) ≤ √S * √l2 := by
            rw [← Real.sqrt_mul hS0]
            apply Real.sqrt_le_sqrt
            rw [hl2]
            have : η ≤ S / (4 * s) := by rw [le_div_iff₀ (by positivity)]; linarith
            nlinarith
          have hSe : 0 < √(S + η) := Real.sqrt_pos.2 (by positivity)
          have hst : 0 < √t := Real.sqrt_pos.2 ht0
          have hl : 0 < √l2 := Real.sqrt_pos.2 (by linarith)
          rw [div_div, div_div]
          apply div_le_div_of_nonneg_left hnum0 (by positivity)
          nlinarith [Real.sqrt_nonneg S]
        · -- near the unit sphere: a Gaussian tail
          push_neg at hSK
          refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
          have hbt0 : 0 ≤ btil H η w := btil_nonneg H η w
          refine (Pt_le_exp ht0 hbt0).trans (Real.exp_le_exp.2 ?_)
          set y₀ := num / √((4 * s + 1) * η) with hy₀
          have hy₀b : y₀ ≤ btil H η w := by
            rw [hbt, hy₀]
            exact div_le_div_of_nonneg_left hnum0 (Real.sqrt_pos.2 (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith))
          have hy₀0 : 0 ≤ y₀ := by positivity
          have hy2 : y₀ ^ 2 = m * (‖(w : V)‖ ^ 2 - 1) ^ 2 / (2 * ((4 * s + 1) * η)) := by
            rw [hy₀, div_pow, hnum, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp
          have h1 : y₀ ^ 2 ≤ btil H η w ^ 2 := pow_le_pow_left₀ hy₀0 hy₀b 2
          have h2 : -(btil H η w ^ 2) / (4 * t) ≤ -(y₀ ^ 2) / (4 * t) := by
            apply div_le_div_of_nonneg_right (by linarith) (by positivity)
          refine h2.trans (le_of_eq ?_)
          rw [hy2]
          have hnw : ‖(w : V)‖ = ‖w‖ := rfl
          rw [hnw]
          field_simp
          ring
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, add_zero]
        exact bot_le
    have hann_h : ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w ≤
        ENNReal.ofReal (vb * (√(1 + ρ) ^ j + 2 ^ j * e₀)) := by
      have hpt2 : ∀ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w ≤
          (closedBall (0 : W) √(1 + ρ)).indicator (fun _ => 1) w +
          (closedBall (0 : W) 2).indicator (fun _ => ENNReal.ofReal e₀) w := by
        intro w
        by_cases hw : w ∈ ann
        · rw [indicator_of_mem hw]
          have hw2 : w ∈ closedBall (0 : W) 2 := by rw [mem_closedBall_zero_iff]; exact hw.2
          by_cases hρw : ‖w‖ ^ 2 ≤ 1 + ρ
          · have hwb : w ∈ closedBall (0 : W) √(1 + ρ) := by
              rw [mem_closedBall_zero_iff]; exact Real.le_sqrt_of_sq_le hρw
            rw [indicator_of_mem hwb]
            refine le_add_right ?_
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            rw [hh, Real.exp_le_one_iff]
            have : 0 ≤ m * (‖w‖ ^ 2 - 1) ^ 2 / (8 * t * (4 * s + 1) * η) := by positivity
            rw [neg_div]; linarith
          · push_neg at hρw
            rw [indicator_of_mem hw2]
            refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
            rw [hh, he₀]
            apply Real.exp_le_exp.2
            rw [neg_div, neg_div, neg_le_neg_iff]
            have hρ2 : ρ ^ 2 ≤ (‖w‖ ^ 2 - 1) ^ 2 := pow_le_pow_left₀ hρ (by linarith) 2
            have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            calc m * ρ ^ 2 / (8 * s * (4 * s + 1) * η)
                ≤ m * (‖w‖ ^ 2 - 1) ^ 2 / (8 * s * (4 * s + 1) * η) := by gcongr
              _ ≤ m * (‖w‖ ^ 2 - 1) ^ 2 / (8 * t * (4 * s + 1) * η) := by gcongr
        · rw [indicator_of_notMem hw]; exact bot_le
      calc ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w
          ≤ ∫⁻ w : W, ((closedBall (0 : W) √(1 + ρ)).indicator (fun _ => 1) w +
              (closedBall (0 : W) 2).indicator (fun _ => ENNReal.ofReal e₀) w) := lintegral_mono hpt2
        _ = volume (closedBall (0 : W) √(1 + ρ)) + ENNReal.ofReal e₀ * volume (closedBall (0 : W) 2) := by
            rw [lintegral_add_left ((measurable_const.indicator measurableSet_closedBall)),
              lintegral_indicator_const measurableSet_closedBall,
              lintegral_indicator_const measurableSet_closedBall, one_mul]
        _ = ENNReal.ofReal (vb * (√(1 + ρ) ^ j + 2 ^ j * e₀)) := by
            rw [hball _ (Real.sqrt_nonneg _), hball 2 (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    have hker := shell_kernel hm H hH W hW ht' hε0 hε hx
    calc ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H η w))) w
        ≤ ∫⁻ w : W, ((shellSet H W).indicator
            (fun w => ENNReal.ofReal (Pt (l2 * t) (bval H (w : V)))) w +
            ann.indicator (fun w => ENNReal.ofReal (h w)) w) := lintegral_mono hpt
      _ = (∫⁻ w : W, (shellSet H W).indicator
            (fun w => ENNReal.ofReal (Pt (l2 * t) (bval H (w : V)))) w) +
          ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (h w)) w := by
          refine lintegral_add_right _ (Measurable.indicator ?_ hannm)
          refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
          simp only [hh]
          fun_prop
      _ ≤ ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + 1 / 4) + 1)) +
          ENNReal.ofReal (vb * (√(1 + ρ) ^ j + 2 ^ j * e₀)) := by
          refine add_le_add (hker.trans (ENNReal.ofReal_le_ofReal ?_)) hann_h
          gcongr
      _ ≤ ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + 1 / 4) + 1) + 3 * vb) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : vb * (√(1 + ρ) ^ j + 2 ^ j * e₀) ≤ vb * 3 := by gcongr
          linarith
  -- the time integral
  have hexpint : ∫ t in (0:ℝ)..s, Real.exp (l2 * t + 1 / 4) =
      Real.exp (l2 * s + 1 / 4) / l2 - Real.exp (l2 * 0 + 1 / 4) / l2 := by
    have hl20 : l2 ≠ 0 := by linarith
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.exp (l2 * t + 1 / 4) / l2)
    · intro t _
      refine ((((hasDerivAt_id t).const_mul l2).add_const (1 / 4)).exp.div_const l2).congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    · exact (by fun_prop : Continuous fun t => Real.exp (l2 * t + 1 / 4)).intervalIntegrable _ _
  have hTint : ∫⁻ t in Ioc 0 s, ENNReal.ofReal (2 * vb * (Real.exp (l2 * t + 1 / 4) + 1) + 3 * vb) ≤
      ENNReal.ofReal (2 * vb * Real.exp (s + 1 / 2) + 5 * vb * s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun t => 2 * vb * (Real.exp (l2 * t + 1 / 4) + 1) + 3 * vb).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun t => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_of_le hs0]
    have hint : ∫ t in (0:ℝ)..s, (2 * vb * (Real.exp (l2 * t + 1 / 4) + 1) + 3 * vb) =
        2 * vb * (∫ t in (0:ℝ)..s, Real.exp (l2 * t + 1 / 4)) + 5 * vb * s := by
      have hc : Continuous fun t => Real.exp (l2 * t + 1 / 4) := by fun_prop
      have i1 : IntervalIntegrable (fun t => 2 * vb * (Real.exp (l2 * t + 1 / 4) + 1)) volume 0 s :=
        (by fun_prop : Continuous fun t => 2 * vb * (Real.exp (l2 * t + 1 / 4) + 1)).intervalIntegrable _ _
      have hA := intervalIntegral.integral_add i1 (intervalIntegrable_const (c := 3 * vb))
      have hB : ∫ t in (0:ℝ)..s, 2 * vb * (Real.exp (l2 * t + 1 / 4) + 1) =
          2 * vb * ∫ t in (0:ℝ)..s, (Real.exp (l2 * t + 1 / 4) + 1) :=
        intervalIntegral.integral_const_mul _ _
      have hC := intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 s)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 s)
      rw [hA, hB, hC]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [hint, hexpint]
    have h1 : Real.exp (l2 * s + 1 / 4) / l2 ≤ Real.exp (s + 1 / 2) := by
      rw [div_le_iff₀ (by linarith), hl2s]
      have : Real.exp (s + 1 / 4 + 1 / 4) = Real.exp (s + 1 / 2) := by ring_nf
      rw [this]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hl21
    have h2 : 0 ≤ Real.exp (l2 * 0 + 1 / 4) / l2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left
      (show Real.exp (l2 * s + 1 / 4) / l2 - Real.exp (l2 * 0 + 1 / 4) / l2 ≤ Real.exp (s + 1 / 2) by
        linarith) (show (0:ℝ) ≤ 2 * vb by positivity)
    linarith
  -- assemble
  have hgc : Continuous fun w : W => gReg H s η w :=
    (gReg_locallyLipschitz H hs0 hη).continuous.comp continuous_subtype_val
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w : W => gReg_nonneg H hs0 η (w : V))
    (hgc.aestronglyMeasurable (μ := volume))]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hpt0 : ∀ w : W, ENNReal.ofReal (gReg H s η w) ≤
      (closedBall (0 : W) 1).indicator (fun _ => ENNReal.ofReal s) w +
      ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H η w))) w := by
    intro w
    by_cases h1 : ‖w‖ ≤ 1
    · rw [indicator_of_mem (show w ∈ closedBall (0 : W) 1 by rwa [mem_closedBall_zero_iff])]
      exact le_add_right (ENNReal.ofReal_le_ofReal (gReg_le H hs0 η w))
    · push_neg at h1
      by_cases h2 : ‖w‖ ≤ 2
      · rw [indicator_of_mem (show w ∈ ann from ⟨h1, h2⟩)]
        exact le_add_left (ENNReal.ofReal_le_ofReal (gReg_le_Ft H s η w))
      · push_neg at h2
        rw [show gReg H s η w = 0 from gReg_eq_zero H hs0 η h2, ENNReal.ofReal_zero]
        exact bot_le
  have hFm : Measurable (Function.uncurry fun (w : W) (t : ℝ) =>
      ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H η w))) w) := by
    have : (Function.uncurry fun (w : W) (t : ℝ) =>
        ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H η w))) w) =
        (ann ×ˢ (univ : Set ℝ)).indicator (fun p : W × ℝ => ENNReal.ofReal (Pt p.2 (btil H η p.1))) := by
      ext ⟨w, t⟩
      by_cases hw : w ∈ ann
      · simp [Function.uncurry, indicator_of_mem hw, hw]
      · simp [Function.uncurry, indicator_of_notMem hw, hw]
    rw [this]
    refine Measurable.indicator ?_ (hannm.prod MeasurableSet.univ)
    exact ENNReal.measurable_ofReal.comp (measurable_Pt_uncurry.comp
      (measurable_snd.prodMk (hbc.measurable.comp measurable_fst)))
  have hshell : ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H η w))) w ≤
      ENNReal.ofReal (2 * vb * Real.exp (s + 1 / 2) + 5 * vb * s) := by
    have e : ∀ w : W, ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H η w))) w =
        ∫⁻ t in Ioc 0 s, ann.indicator (fun w => ENNReal.ofReal (Pt t (btil H η w))) w := by
      intro w
      by_cases hw : w ∈ ann
      · simp only [indicator_of_mem hw]; exact ofReal_Ft hs0 _
      · simp only [indicator_of_notMem hw, lintegral_zero]
    simp_rw [e]
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    exact (setLIntegral_mono' measurableSet_Ioc hTime).trans hTint
  calc ∫⁻ w : W, ENNReal.ofReal (gReg H s η w)
      ≤ ∫⁻ w : W, ((closedBall (0 : W) 1).indicator (fun _ => ENNReal.ofReal s) w +
          ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H η w))) w) := lintegral_mono hpt0
    _ = (∫⁻ w : W, (closedBall (0 : W) 1).indicator (fun _ => ENNReal.ofReal s) w) +
          ∫⁻ w : W, ann.indicator (fun w => ENNReal.ofReal (Ft s (btil H η w))) w :=
        lintegral_add_left (measurable_const.indicator measurableSet_closedBall) _
    _ ≤ ENNReal.ofReal (s * vb) + ENNReal.ofReal (2 * vb * Real.exp (s + 1 / 2) + 5 * vb * s) := by
        refine add_le_add (le_of_eq ?_) hshell
        rw [lintegral_indicator_const measurableSet_closedBall, hball 1 zero_le_one, one_pow, one_mul,
          ← ENNReal.ofReal_mul hs0]
    _ ≤ ENNReal.ofReal (vb * (s + 2 * Real.exp (s + 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have he2 : Real.exp (s + 2) = Real.exp s * Real.exp 2 := Real.exp_add s 2
        have he12 : Real.exp (s + 1 / 2) = Real.exp s * Real.exp (1 / 2) := Real.exp_add s _
        have h7 : 7 < Real.exp 2 := Mach.exp_two_gt
        have h3 : Real.exp (1 / 2) ≤ 3 := by
          have := Real.exp_one_lt_d9
          have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
          linarith
        have hes : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
        have hes0 : 0 < Real.exp s := Real.exp_pos s
        rw [he2, he12]
        have key : 2 * Real.exp s * Real.exp (1 / 2) + 5 * s ≤ 2 * Real.exp s * Real.exp 2 := by
          have h4 := mul_le_mul_of_nonneg_left (show Real.exp (1 / 2) + 4 ≤ Real.exp 2 by linarith)
            hes0.le
          nlinarith
        have key2 := mul_le_mul_of_nonneg_left key hvb0.le
        linarith

end Integral

end Ell

open Ell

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
  obtain ⟨d₁, hd₁⟩ := shell_numerics
  refine ⟨max d₁ 512, ?_⟩
  intro V _ _ _ _ _ hdV m H hH hm s hs1 hs2 κ hκ0 hκ1
  have hd1 : d₁ ≤ finrank ℝ V := le_trans (le_max_left _ _) hdV
  have hd512 : 512 ≤ finrank ℝ V := le_trans (le_max_right _ _) hdV
  obtain ⟨hε12, -, hN, hN4⟩ := hd₁ (finrank ℝ V) hd1 (m : ℝ) hm s hs1 hs2
  have hdR : (512 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hd512
  have hdpos : (0 : ℝ) < finrank ℝ V := by linarith
  have hpos : 0 < finrank ℝ V := by omega
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hdpos _) hm
    exact_mod_cast this
  have hs0 : 0 ≤ s := by linarith
  set ε := (finrank ℝ V : ℝ) ^ (-(1 : ℝ) / 3) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hdpos _
  have hε8 : ε ≤ 1 / 8 := by
    have h8 : (8 : ℝ) ≤ (finrank ℝ V : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (8 : ℝ) = ((8 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (finrank ℝ V : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
    rw [hε, show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hdpos.le]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set η : ℝ := 1 / (finrank ℝ V : ℝ) ^ 4 with hη
  have hη0 : 0 < η := by positivity
  have hW : ∀ W : Submodule ℝ V, 0 < finrank ℝ W →
      ∫ x : W, gReg H s η x ≤ vball (finrank ℝ W) * (s + 2 * Real.exp (s + 2)) := by
    intro W hWpos
    have hjd : finrank ℝ W ≤ finrank ℝ V := Submodule.finrank_le W
    refine integral_gReg_le hm0 H hH W hWpos hs1 hη0 hε0 hε12 (ρ := 1 / (finrank ℝ V : ℝ))
      (by positivity) (fun t ht hts => hN t ht hts (finrank ℝ W) hjd) (hN4 (finrank ℝ W) hjd)
  refine ⟨gReg H s η, gReg_nonneg H hs0 η,
    lipschitz_of_locallyLipschitz' (gReg_locallyLipschitz H hs0 hη0)
      (fun v hv => gReg_eq_zero H hs0 η hv),
    fun v hv => gReg_eq_zero H hs0 η hv, ?_, ?_, hW⟩
  · intro v hv1 hv2 hc
    exact Ft_bval_le_gReg H hs0 hη0 hv1 (by linarith) hc
  · -- the whole space, via \`W = ⊤\`
    have htop := hW ⊤ (by rw [finrank_top]; exact hpos)
    rw [finrank_top] at htop
    let e := LinearIsometryEquiv.ofTop (E := V) (⊤ : Submodule ℝ V) rfl
    rw [← (e.measurePreserving).integral_comp e.toHomeomorph.measurableEmbedding]
    simpa [e] using htop

end SpherePack
