import SpherePack.GaussHalf
import SpherePack.Ellipsoid
import SpherePack.Net
import SpherePack.Compr
import SpherePack.GaussInt
import SpherePack.MachAux

/-!
# Lemma 3.2: the cost of the shell through random ellipsoids

For a standard Gaussian `Z = ∑ z_k H_k` in the deformation space and `Y = 2√(t/m) Z`, the cost
`φ_t(b_v)` of a vector `v` with `‖v‖ > 1` is twice the probability that `v^T (1 + Y) v ≤ 1`.
Integrating over a subspace `W` gives twice the expected volume of the part of the shell inside the
random ellipsoid `{w ∈ W : w^T (1 + Y) w ≤ 1}`. When `‖Y‖_op ≤ ε` (which a net controls) this
ellipsoid has volume `κ_j det(1 + Y_W)^{-1/2}`, and the Gaussian expectation of the latter is
`(1 + o(1)) e^t`.
-/

open MeasureTheory Real Module Metric Set
open scoped ENNReal
noncomputable section
namespace SpherePack.Ell

open SpherePack.Conc SpherePack.Mach

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `Y_t(z) = 2√(t/m) ∑ z_k H_k` (so `1 + Y_t(z) = A_x` with `x = √(2t) z`). -/
def Yop {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (t : ℝ) (z : Fin m → ℝ) : V →ₗ[ℝ] V :=
  ∑ k, (2 * √(t / m) * z k) • H k

/-- The quadratic form of `Y_t(z)` at `v`, as a linear form in `z`. -/
def qf {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (t : ℝ) (z : Fin m → ℝ) (v : V) : ℝ :=
  ∑ k, (2 * √(t / m) * inner ℝ (H k v) v) * z k

lemma inner_Yop {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (t : ℝ) (z : Fin m → ℝ) (v : V) :
    inner ℝ (Yop H t z v) v = qf H t z v := by
  rw [Yop, comb_apply_inner, qf]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The shell `1 < ‖w‖ ≤ 2` in `W`, without the vectors whose constraint is vacuous. -/
def shellSet {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (W : Submodule ℝ V) : Set W :=
  {w : W | 1 < ‖w‖ ∧ ‖w‖ ≤ 2 ∧ ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 ≠ 0}

lemma continuous_cH {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (k : Fin m) :
    Continuous fun v : V => inner ℝ (H k v) v :=
  ((H k).continuous_of_finiteDimensional).inner continuous_id

lemma measurableSet_shellSet {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (W : Submodule ℝ V) :
    MeasurableSet (shellSet H W) := by
  have hc : Continuous fun w : W => ∑ k, (inner ℝ (H k w) (w : V)) ^ 2 :=
    continuous_finset_sum _ fun k _ => ((continuous_cH H k).comp continuous_subtype_val).pow 2
  refine (measurableSet_lt measurable_const continuous_norm.measurable).inter
    ((measurableSet_le continuous_norm.measurable measurable_const).inter ?_)
  exact (isOpen_compl_singleton.preimage hc).measurableSet

lemma continuous_qf {m : ℕ} (H : Fin m → V →ₗ[ℝ] V) (t : ℝ) :
    Continuous fun p : V × (Fin m → ℝ) => qf H t p.2 p.1 := by
  unfold qf
  refine continuous_finset_sum _ fun k _ => ?_
  exact (continuous_const.mul ((continuous_cH H k).comp continuous_fst)).mul
    ((continuous_apply k).comp continuous_snd)

/-- Step 1: `φ_t(b_v) = 2 P{v^T (1 + Y) v ≤ 1}`. -/
lemma ofReal_Pt_bval {m : ℕ} (hm : 0 < m) (H : Fin m → V →ₗ[ℝ] V) {t : ℝ} (ht : 0 < t)
    {v : V} (hv : 1 < ‖v‖) (hc : ∑ k, (inner ℝ (H k v) v) ^ 2 ≠ 0) :
    ENNReal.ofReal (Pt t (bval H v)) = ENNReal.ofReal (2 / √(2 * π) ^ m) *
      ∫⁻ z, {z : Fin m → ℝ | ‖v‖ ^ 2 + qf H t z v ≤ 1}.indicator gw z := by
  set c : Fin m → ℝ := fun k => inner ℝ (H k v) v with hcdef
  set N := √(∑ k, c k ^ 2) with hN
  have hS0 : 0 ≤ ∑ k, c k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNpos : 0 < N := Real.sqrt_pos.2 (lt_of_le_of_ne hS0 (Ne.symm hc))
  have hN2 : N ^ 2 = ∑ k, c k ^ 2 := Real.sq_sqrt hS0
  have hM : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set u : Fin m → ℝ := fun k => -c k / N with hu
  have hu1 : ∑ k, u k ^ 2 = 1 := by
    simp only [hu, div_pow, neg_sq]
    rw [← Finset.sum_div, ← hN2, div_self (by positivity)]
  set τ := √(t / m) with hτ
  have hτpos : 0 < τ := Real.sqrt_pos.2 (by positivity)
  set β := (‖v‖ ^ 2 - 1) / (2 * τ * N) with hβ
  have hset : {z : Fin m → ℝ | ‖v‖ ^ 2 + qf H t z v ≤ 1} = {z | β ≤ ∑ k, u k * z k} := by
    ext z
    simp only [mem_setOf_eq]
    have e1 : qf H t z v = 2 * τ * ∑ k, c k * z k := by
      rw [qf, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [hcdef]; ring
    have e2 : ∑ k, u k * z k = -(∑ k, c k * z k) / N := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [hu]; ring
    rw [e1, e2, hβ, div_le_div_iff₀ (by positivity) hNpos]
    constructor
    · intro h; nlinarith
    · intro h
      have h' : (‖v‖ ^ 2 - 1) * N ≤ -(∑ k, c k * z k) * (2 * τ) * N := by linarith
      have := le_of_mul_le_mul_right h' hNpos
      linarith
  rw [hset, lintegral_gw_halfspace u hu1 β, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have harg : β / √2 = bval H v / (2 * √t) := by
    rw [hβ, bval, hτ, Real.sqrt_div' t hM.le, Real.sqrt_div' (m : ℝ) (by norm_num : (0:ℝ) ≤ 2)]
    have h2 : (0 : ℝ) < √2 := by positivity
    have hm' : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 hM
    have ht' : (0 : ℝ) < √t := Real.sqrt_pos.2 ht
    rw [← hN]
    field_simp
  rw [Pt, ← harg]
  have hpi : (0 : ℝ) < √(2 * π) ^ m := by positivity
  field_simp

/-- Lemma 3.2 for a fixed time `t`: uniformly over subspaces `W` of dimension `j ≥ 1`,
`∫_{w ∈ W, 1 < ‖w‖ ≤ 2} φ_t(b_w) dw ≤ 2 κ_j (E det(1 + Y_W)^{-1/2} + 2^j P{‖Y‖_op > ε})`, with the
Gaussian expectation computed explicitly and the probability bounded through a net. -/
theorem shell_kernel {m : ℕ} (hm : 0 < m) (H : Fin m → V →ₗ[ℝ] V) (hH : IsDeformFamily H)
    (W : Submodule ℝ V) (hW : 0 < finrank ℝ W) {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) (hx : 2 * t / (m * (1 - ε)) ≤ 1 / 2) :
    ∫⁻ w : W, (shellSet H W).indicator (fun w => ENNReal.ofReal (Pt t (bval H (w : V)))) w ≤
      ENNReal.ofReal (2 * vball (finrank ℝ W) *
        ((1 - 2 * t / (m * (1 - ε))) ^ (-(m : ℝ) / 2) *
            Real.exp (t * finrank ℝ W / (2 * m * (1 - 2 * t / (m * (1 - ε))))) +
          2 ^ finrank ℝ W * (2 * 9 ^ finrank ℝ V) * Real.exp (-(ε ^ 2 * m) / (32 * t)))) := by
  classical
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  set j := finrank ℝ W with hj
  set d := finrank ℝ V with hd
  set M : ℝ := (m : ℝ) with hMdef
  have hM : 0 < M := Nat.cast_pos.2 hm
  set r := 1 - 2 * t / (M * (1 - ε)) with hr
  have hr2 : 1 / 2 ≤ r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  set lam := t / (M * (1 - ε)) with hlam
  have hlam2 : 2 * lam = 2 * t / (M * (1 - ε)) := by rw [hlam]; ring
  set τ := √(t / M) with hτ
  have hτ2 : τ ^ 2 = t / M := Real.sq_sqrt (by positivity)
  set c₀ : ℝ := 2 / √(2 * π) ^ m with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set vb := vball j with hvb
  have hvb0 : 0 < vb := vball_pos j
  -- the net
  obtain ⟨S, hS1, hScard, hSnet⟩ := exists_sphere_net (V := V)
  set bad : Set (Fin m → ℝ) := {z | ∃ ω ∈ S, ε / 2 < |qf H t z ω|} with hbad
  have hbadm : MeasurableSet bad := by
    have : bad = ⋃ ω ∈ S, {z : Fin m → ℝ | ε / 2 < |qf H t z ω|} := by
      ext z; simp [hbad]
    rw [this]
    refine Finset.measurableSet_biUnion S fun ω _ => ?_
    refine measurableSet_lt measurable_const (Continuous.measurable ?_)
    exact (continuous_abs.comp ((continuous_qf H t).comp (continuous_const.prodMk continuous_id)))
  -- the exponent of the Gaussian expectation
  set a : Fin m → ℝ := fun k => -τ * tauW H W k with ha
  set Q : (Fin m → ℝ) → ℝ := fun z => ∑ k, (lam * z k ^ 2 + a k * z k) with hQ
  -- Step 3: the volume of the shell inside the random ellipsoid
  set E : (Fin m → ℝ) → Set W := fun z => {w : W | ‖w‖ ^ 2 + qf H t z w ≤ 1} with hE
  have hvol : ∀ z, volume (shellSet H W ∩ E z) ≤
      ENNReal.ofReal (vb * Real.exp (Q z)) + bad.indicator (fun _ => ENNReal.ofReal (2 ^ j * vb)) z := by
    intro z
    by_cases hz : z ∈ bad
    · rw [indicator_of_mem hz]
      refine le_add_left ?_
      calc volume (shellSet H W ∩ E z) ≤ volume (closedBall (0 : W) 2) := by
            refine measure_mono fun w hw => ?_
            rw [mem_closedBall_zero_iff]; exact hw.1.2.1
        _ = ENNReal.ofReal (2 ^ j * vb) := by
            rw [InnerProductSpace.volume_closedBall, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (by norm_num)]
            rfl
    · rw [indicator_of_notMem hz, add_zero]
      have hgood : ∀ ω ∈ S, |inner ℝ (Yop H t z ω) ω| ≤ ε / 2 := by
        intro ω hω
        rw [inner_Yop]
        by_contra h
        exact hz ⟨ω, hω, lt_of_not_ge h⟩
      have hYs : (Yop H t z).IsSymmetric := comb_symm hH _
      have hop : ∀ v : V, |inner ℝ (Yop H t z v) v| ≤ ε * ‖v‖ ^ 2 := by
        intro v
        have := hSnet (Yop H t z) hYs (ε / 2) hgood v
        linarith
      set B := compr W (Yop H t z) with hB
      have hBs : B.IsSymmetric := compr_symm W hYs
      have hBw : ∀ w : W, inner ℝ (B w) w = qf H t z w := by
        intro w; rw [hB, compr_inner, inner_Yop]
      have hBop : ∀ w : W, |inner ℝ (B w) w| ≤ ε * ‖w‖ ^ 2 := by
        intro w; rw [hBw, ← inner_Yop]; exact hop w
      have hAw : ∀ w : W, inner ℝ ((1 + B) w) w = ‖w‖ ^ 2 + qf H t z w := by
        intro w
        rw [LinearMap.add_apply, Module.End.one_apply, inner_add_left, real_inner_self_eq_norm_sq,
          hBw]
      have hAs : (1 + B).IsSymmetric := by
        intro u w
        simp only [LinearMap.add_apply, Module.End.one_apply, inner_add_left, inner_add_right,
          hBs u w]
      have hApos : ∀ w : W, w ≠ 0 → 0 < inner ℝ ((1 + B) w) w := by
        intro w hw
        rw [hAw, ← hBw]
        have h1 := (abs_le.1 (hBop w)).1
        have h2 : 0 < ‖w‖ ^ 2 := by positivity
        nlinarith
      obtain ⟨-, hvolE⟩ := volume_ellipsoid (1 + B) hAs hApos
      obtain ⟨hdet, hinv⟩ := inv_sqrt_det_le B hBs hε0.le hε hBop
      have hEz : E z = {w : W | inner ℝ ((1 + B) w) w ≤ 1} := by
        ext w; simp only [hE, mem_setOf_eq, hAw]
      have hexp : -(LinearMap.trace ℝ W B) / 2 + LinearMap.trace ℝ W (B ∘ₗ B) / (4 * (1 - ε)) ≤
          Q z := by
        have htr : LinearMap.trace ℝ W B = ∑ k, (2 * τ * z k) * tauW H W k := by
          rw [hB, Yop, compr_comb_trace]
        have htr2 : LinearMap.trace ℝ W (B ∘ₗ B) ≤ ∑ k, (2 * τ * z k) ^ 2 := by
          calc LinearMap.trace ℝ W (B ∘ₗ B) ≤ LinearMap.trace ℝ V (Yop H t z ∘ₗ Yop H t z) :=
                compr_trace_sq_le W hYs
            _ = ∑ k, (2 * τ * z k) ^ 2 := by rw [Yop, comb_trace_sq hH]
        have e1 : -(∑ k, (2 * τ * z k) * tauW H W k) / 2 = ∑ k, a k * z k := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by simp only [ha]; ring
        have e2 : (∑ k, (2 * τ * z k) ^ 2) / (4 * (1 - ε)) = ∑ k, lam * z k ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hlam, mul_pow, mul_pow, hτ2]
          field_simp
          ring
        have : LinearMap.trace ℝ W (B ∘ₗ B) / (4 * (1 - ε)) ≤
            (∑ k, (2 * τ * z k) ^ 2) / (4 * (1 - ε)) :=
          div_le_div_of_nonneg_right htr2 (by positivity)
        show _ ≤ ∑ k, (lam * z k ^ 2 + a k * z k)
        rw [Finset.sum_add_distrib, htr, e1, ← e2]
        linarith
      calc volume (shellSet H W ∩ E z) ≤ volume (E z) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (vb / √(LinearMap.det (1 + B))) := by rw [hEz, hvolE]
        _ ≤ ENNReal.ofReal (vb * Real.exp (Q z)) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left (hinv.trans (Real.exp_le_exp.2 hexp)) hvb0.le
  -- Step 2: Fubini
  set T : Set (W × (Fin m → ℝ)) := {p | p.1 ∈ shellSet H W ∧ ‖p.1‖ ^ 2 + qf H t p.2 p.1 ≤ 1}
    with hT
  have hTm : MeasurableSet T := by
    show MeasurableSet ((Prod.fst ⁻¹' shellSet H W) ∩
      {p : W × (Fin m → ℝ) | ‖p.1‖ ^ 2 + qf H t p.2 p.1 ≤ 1})
    refine (measurable_fst (measurableSet_shellSet H W)).inter ?_
    refine measurableSet_le (Continuous.measurable ?_) measurable_const
    have h1 : Continuous fun p : W × (Fin m → ℝ) => ((p.1 : V), p.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact ((continuous_norm.comp continuous_fst).pow 2).add ((continuous_qf H t).comp h1)
  set F : W → (Fin m → ℝ) → ℝ≥0∞ := fun w z => T.indicator (fun p => gw p.2) (w, z) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have : Function.uncurry F = T.indicator (fun p => gw p.2) := by
      ext ⟨w, z⟩; rfl
    rw [this]
    exact (measurable_gw.comp measurable_snd).indicator hTm
  have step1 : ∀ w : W, (shellSet H W).indicator
      (fun w => ENNReal.ofReal (Pt t (bval H (w : V)))) w = ENNReal.ofReal c₀ * ∫⁻ z, F w z := by
    intro w
    by_cases hw : w ∈ shellSet H W
    · rw [indicator_of_mem hw, ofReal_Pt_bval hm H ht (v := (w : V)) hw.1 hw.2.2]
      congr 1
      refine lintegral_congr fun z => ?_
      simp only [hF, hT]
      by_cases hz : ‖(w : V)‖ ^ 2 + qf H t z w ≤ 1
      · rw [indicator_of_mem (show z ∈ _ from hz), indicator_of_mem (show (w, z) ∈ T from ⟨hw, hz⟩)]
      · rw [indicator_of_notMem (show z ∉ _ from hz),
          indicator_of_notMem (show (w, z) ∉ T from fun h => hz h.2)]
    · rw [indicator_of_notMem hw]
      have : ∀ z, F w z = 0 := fun z => indicator_of_notMem (fun h => hw h.1) _
      simp [this]
  have hinner : ∀ z, ∫⁻ w, F w z = gw z * volume (shellSet H W ∩ E z) := by
    intro z
    have : (fun w => F w z) = (shellSet H W ∩ E z).indicator (fun _ => gw z) := by
      ext w
      simp only [hF, hT, hE]
      by_cases h : w ∈ shellSet H W ∩ E z
      · rw [indicator_of_mem h, indicator_of_mem (show (w, z) ∈ T from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show (w, z) ∉ T from h)]
    rw [this, lintegral_indicator_const ((measurableSet_shellSet H W).inter ?_)]
    refine measurableSet_le (Continuous.measurable ?_) measurable_const
    have h1 : Continuous fun w : W => ((w : V), z) := continuous_subtype_val.prodMk continuous_const
    exact (continuous_norm.pow 2).add ((continuous_qf H t).comp h1)
  -- Step 4: the Gaussian integrals
  have hGauss : ∫⁻ z, gw z * ENNReal.ofReal (vb * Real.exp (Q z)) =
      ENNReal.ofReal (vb * ∏ k, (√(π / (1 / 2 - lam)) * Real.exp (a k ^ 2 / (4 * (1 / 2 - lam))))) := by
    have hb : 0 < 1 / 2 - lam := by
      have : 2 * lam ≤ 1 / 2 := by rw [hlam2]; exact hx
      linarith
    have e : ∀ z, gw z * ENNReal.ofReal (vb * Real.exp (Q z)) = ENNReal.ofReal vb *
        ENNReal.ofReal (Real.exp (∑ k, (-(1 / 2 - lam) * (z k) ^ 2 + a k * z k))) := by
      intro z
      rw [gw, ENNReal.ofReal_mul hvb0.le, ← mul_assoc, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal vb),
        mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      rw [hQ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gauss_quad hb a,
      ← ENNReal.ofReal_mul hvb0.le]
  have hBad : ∫⁻ z, gw z * bad.indicator (fun _ => ENNReal.ofReal (2 ^ j * vb)) z ≤
      ENNReal.ofReal (2 ^ j * vb) * ENNReal.ofReal
        (S.card * (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t)))) := by
    have e : ∀ z, gw z * bad.indicator (fun _ => ENNReal.ofReal (2 ^ j * vb)) z =
        ENNReal.ofReal (2 ^ j * vb) * bad.indicator gw z := by
      intro z
      by_cases hz : z ∈ bad
      · rw [indicator_of_mem hz, indicator_of_mem hz, mul_comm]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero]
    simp_rw [e]
    rw [lintegral_const_mul _ (measurable_gw.indicator hbadm)]
    gcongr
    have hpt : ∀ z, bad.indicator gw z ≤
        ∑ ω ∈ S, {z : Fin m → ℝ | ε / 2 ≤ |qf H t z ω|}.indicator gw z := by
      intro z
      by_cases hz : z ∈ bad
      · obtain ⟨ω, hω, hlt⟩ := hz
        rw [indicator_of_mem (show z ∈ bad from ⟨ω, hω, hlt⟩)]
        refine le_trans ?_ (Finset.single_le_sum (f := fun ω =>
          {z : Fin m → ℝ | ε / 2 ≤ |qf H t z ω|}.indicator gw z) (fun _ _ => bot_le) hω)
        rw [indicator_of_mem (show z ∈ {z : Fin m → ℝ | ε / 2 ≤ |qf H t z ω|} from hlt.le)]
      · rw [indicator_of_notMem hz]; exact bot_le
    have htail : ∀ ω ∈ S, ∫⁻ z, {z : Fin m → ℝ | ε / 2 ≤ |qf H t z ω|}.indicator gw z ≤
        ENNReal.ofReal (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t))) := by
      intro ω hω
      set ac : Fin m → ℝ := fun k => 2 * √(t / m) * inner ℝ (H k ω) ω with hac
      have hsum : ∑ k, ac k ^ 2 ≤ 4 * t / M := by
        have hb := IsDeformFamily.sum_sq_le hH ω
        rw [hS1 ω hω, one_pow] at hb
        calc ∑ k, ac k ^ 2 = 4 * (t / M) * ∑ k, (inner ℝ (H k ω) ω) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [hac]
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              ring
          _ ≤ 4 * (t / M) * 1 := by gcongr
          _ = 4 * t / M := by ring
      have h := lintegral_gw_tail_abs ac (σ2 := 4 * t / M) (β := ε / 2) (by positivity) hsum
        (by positivity)
      have hexp : -(ε / 2) ^ 2 / (2 * (4 * t / M)) = -(ε ^ 2 * M) / (32 * t) := by
        field_simp; ring
      rw [hexp] at h
      exact h
    calc ∫⁻ z, bad.indicator gw z ≤ ∫⁻ z, ∑ ω ∈ S, {z : Fin m → ℝ | ε / 2 ≤ |qf H t z ω|}.indicator gw z :=
          lintegral_mono hpt
      _ = ∑ ω ∈ S, ∫⁻ z, {z : Fin m → ℝ | ε / 2 ≤ |qf H t z ω|}.indicator gw z := by
          rw [lintegral_finset_sum]
          intro ω _
          refine measurable_gw.indicator (measurableSet_le measurable_const (Continuous.measurable ?_))
          exact continuous_abs.comp ((continuous_qf H t).comp (continuous_const.prodMk continuous_id))
      _ ≤ ∑ ω ∈ S, ENNReal.ofReal (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t))) :=
          Finset.sum_le_sum htail
      _ = ENNReal.ofReal (S.card * (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
  -- assemble
  have hmain : ∫⁻ w : W, (shellSet H W).indicator
      (fun w => ENNReal.ofReal (Pt t (bval H (w : V)))) w ≤
      ENNReal.ofReal c₀ * (ENNReal.ofReal
        (vb * ∏ k, (√(π / (1 / 2 - lam)) * Real.exp (a k ^ 2 / (4 * (1 / 2 - lam))))) +
        ENNReal.ofReal (2 ^ j * vb) * ENNReal.ofReal
          (S.card * (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t))))) := by
    simp_rw [step1]
    rw [lintegral_const_mul _ (by
      exact Measurable.lintegral_prod_right' (f := Function.uncurry F) hFm)]
    gcongr
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    simp_rw [hinner]
    calc ∫⁻ z, gw z * volume (shellSet H W ∩ E z)
        ≤ ∫⁻ z, (gw z * ENNReal.ofReal (vb * Real.exp (Q z)) +
            gw z * bad.indicator (fun _ => ENNReal.ofReal (2 ^ j * vb)) z) := by
          refine lintegral_mono fun z => ?_
          rw [← mul_add]
          gcongr
          exact hvol z
      _ = (∫⁻ z, gw z * ENNReal.ofReal (vb * Real.exp (Q z))) +
            ∫⁻ z, gw z * bad.indicator (fun _ => ENNReal.ofReal (2 ^ j * vb)) z := by
          have hQm : Measurable Q := by
            simp only [hQ]
            exact Finset.measurable_sum _ fun k _ =>
              ((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).add
                (measurable_const.mul (measurable_pi_apply k)))
          rw [lintegral_add_left (f := fun z => gw z * ENNReal.ofReal (vb * Real.exp (Q z)))
            (measurable_gw.mul (ENNReal.measurable_ofReal.comp
              (measurable_const.mul (Real.measurable_exp.comp hQm))))]
      _ ≤ _ := by rw [hGauss]; exact add_le_add le_rfl hBad
  set X : ℝ := c₀ * (vb * ∏ k, (√(π / (1 / 2 - lam)) * Real.exp (a k ^ 2 / (4 * (1 / 2 - lam)))) +
      2 ^ j * vb * (S.card * (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t))))) with hX
  have hXeq : ENNReal.ofReal c₀ * (ENNReal.ofReal
      (vb * ∏ k, (√(π / (1 / 2 - lam)) * Real.exp (a k ^ 2 / (4 * (1 / 2 - lam))))) +
      ENNReal.ofReal (2 ^ j * vb) * ENNReal.ofReal
        (S.card * (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t))))) = ENNReal.ofReal X := by
    rw [hX, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hc₀0.le]
  refine hmain.trans (hXeq.trans_le (ENNReal.ofReal_le_ofReal ?_))
  rw [hX]
  have hb : 1 / 2 - lam = r / 2 := by rw [hr, hlam]; ring
  have hprod : ∏ k, (√(π / (1 / 2 - lam)) * Real.exp (a k ^ 2 / (4 * (1 / 2 - lam)))) =
      √(2 * π) ^ m * (r ^ (-(M : ℝ) / 2) *
        Real.exp (t / M * ∑ k, (tauW H W k) ^ 2 / (2 * r))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, hb]
    have e1 : √(π / (r / 2)) = √(2 * π) * (√r)⁻¹ := by
      rw [show π / (r / 2) = (2 * π) / r by field_simp, Real.sqrt_div' _ hr0.le, div_eq_mul_inv]
    have e2 : r ^ (-(M : ℝ) / 2) = ((√r)⁻¹) ^ m := by
      rw [show -(M : ℝ) / 2 = -((1 / 2) * (m : ℝ)) by rw [hMdef]; ring, Real.rpow_neg hr0.le,
        Real.rpow_mul hr0.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast, inv_pow]
    have e3 : ∑ k, a k ^ 2 / (4 * (r / 2)) = t / M * ∑ k, (tauW H W k) ^ 2 / (2 * r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ha, mul_pow, neg_sq, hτ2]
      field_simp
      ring
    rw [e1, e2, e3, mul_pow]
    ring
  have htau := sum_tauW_sq_le hH W
  have hexp1 : Real.exp (t / M * ∑ k, (tauW H W k) ^ 2 / (2 * r)) ≤
      Real.exp (t * j / (2 * M * r)) := by
    apply Real.exp_le_exp.2
    have h1 : ∑ k, tauW H W k ^ 2 / (2 * r) ≤ j / (2 * r) := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right htau (by positivity)
    calc t / M * ∑ k, tauW H W k ^ 2 / (2 * r) ≤ t / M * (j / (2 * r)) := by gcongr
      _ = t * j / (2 * M * r) := by field_simp
  have hS : (S.card : ℝ) ≤ 9 ^ d := hScard
  have hpi : 0 < √(2 * π) ^ m := by positivity
  have hrp : 0 < r ^ (-(M : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  rw [hprod]
  have hfin : c₀ * √(2 * π) ^ m = 2 := by rw [hc₀]; field_simp
  calc c₀ * (vb * (√(2 * π) ^ m * (r ^ (-(M : ℝ) / 2) *
          Real.exp (t / M * ∑ k, (tauW H W k) ^ 2 / (2 * r)))) +
        2 ^ j * vb * (S.card * (2 * √(2 * π) ^ m * Real.exp (-(ε ^ 2 * M) / (32 * t)))))
      = 2 * vb * (r ^ (-(M : ℝ) / 2) * Real.exp (t / M * ∑ k, (tauW H W k) ^ 2 / (2 * r)) +
          2 ^ j * (2 * S.card) * Real.exp (-(ε ^ 2 * M) / (32 * t))) := by
        linear_combination (vb * (r ^ (-(M : ℝ) / 2) *
          Real.exp (t / M * ∑ k, (tauW H W k) ^ 2 / (2 * r))) +
          2 ^ j * vb * S.card * 2 * Real.exp (-(ε ^ 2 * M) / (32 * t))) * hfin
    _ ≤ 2 * vb * (r ^ (-(M : ℝ) / 2) * Real.exp (t * j / (2 * M * r)) +
          2 ^ j * (2 * 9 ^ d) * Real.exp (-(ε ^ 2 * M) / (32 * t))) := by
        gcongr

end SpherePack.Ell
