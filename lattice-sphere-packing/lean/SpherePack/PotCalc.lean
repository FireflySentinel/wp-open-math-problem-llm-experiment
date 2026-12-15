import SpherePack.Potential

/-!
# Calculus of `erfc`, `P_t`, `F_t` (the functions `φ_t`, `Φ_t` of §3) used in Lemma 3.1

The main outputs are
* `pc_Ft_sub_ge`: `F_τ(y) - F_{τ-h}(y) ≥ h P_{τ-h}(y)`;
* `pc_Ft_second_diff`: `F_τ(y+δ) + F_τ(y-δ) - 2F_τ(y) ≤ δ² P_τ(y-|δ|)` for `|δ| ≤ y`;
* `pc_Pt_sub_le`, `pc_one_sub_le_Pt`: Lipschitz bounds for `P_τ` when `τ ≥ 1`.

The second-difference bound uses the closed form
`F_τ(y) = (τ + y²/2) erfc(y/(2√τ)) - y √(τ/π) e^{-y²/(4τ)}` (`pc_Ft_eq_gW`), whose second
`y`-derivative is `P_τ(y)`.
-/

open MeasureTheory Real Set Filter Topology
noncomputable section
namespace SpherePack.PotCalc

lemma pc_integrable_exp_neg_sq : Integrable (fun w : ℝ => Real.exp (-w ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

lemma pc_erfc_eq_sub (x : ℝ) :
    erfc x = 2 / √π * ((∫ w in Ioi 0, Real.exp (-w ^ 2)) - ∫ w in (0:ℝ)..x, Real.exp (-w ^ 2)) := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' pc_integrable_exp_neg_sq.integrableOn
    pc_integrable_exp_neg_sq.integrableOn, sub_sub_cancel]
  rfl

lemma pc_hasDerivAt_erfc (x : ℝ) : HasDerivAt erfc (-(2 / √π) * Real.exp (-x ^ 2)) x := by
  have h1 : HasDerivAt (fun u => ∫ w in (0:ℝ)..u, Real.exp (-w ^ 2)) (Real.exp (-x ^ 2)) x :=
    (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 x).hasDerivAt
  have h2 := (h1.const_sub (∫ w in Ioi 0, Real.exp (-w ^ 2))).const_mul (2 / √π)
  have he : erfc = fun x => 2 / √π * ((∫ w in Ioi 0, Real.exp (-w ^ 2)) -
      ∫ w in (0:ℝ)..x, Real.exp (-w ^ 2)) := funext pc_erfc_eq_sub
  rw [he]
  convert h2 using 1
  ring

lemma pc_continuous_erfc : Continuous erfc :=
  continuous_iff_continuousAt.2 fun x => (pc_hasDerivAt_erfc x).continuousAt

lemma pc_erfc_sub_le {a b : ℝ} (hab : a ≤ b) : erfc a - erfc b ≤ 2 / √π * (b - a) := by
  have hint : ∀ c d : ℝ, IntervalIntegrable (fun w : ℝ => Real.exp (-w ^ 2)) volume c d :=
    fun c d => (by fun_prop : Continuous fun w : ℝ => Real.exp (-w ^ 2)).intervalIntegrable c d
  have h := intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)
  have hle : ∫ w in a..b, Real.exp (-w ^ 2) ≤ ∫ w in a..b, (1:ℝ) :=
    intervalIntegral.integral_mono_on hab (hint a b) intervalIntegrable_const (fun w _ => by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg w])
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  have e : erfc a - erfc b = 2 / √π * ∫ w in a..b, Real.exp (-w ^ 2) := by
    rw [pc_erfc_eq_sub, pc_erfc_eq_sub, ← h]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

lemma pc_one_le_sqrt_pi : 1 ≤ √π := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])

/-! ### `P_t` -/

lemma pc_Pt_nonneg (t y : ℝ) : 0 ≤ Pt t y := erfc_nonneg _

lemma pc_Pt_antitone_y {t : ℝ} (_ht : 0 ≤ t) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) : Pt t y₂ ≤ Pt t y₁ := by
  unfold Pt
  exact erfc_antitone (div_le_div_of_nonneg_right h (by positivity))

lemma pc_Pt_mono_t {y : ℝ} (hy : 0 ≤ y) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h : t₁ ≤ t₂) :
    Pt t₁ y ≤ Pt t₂ y := by
  unfold Pt
  apply erfc_antitone
  have hs1 : 0 < √t₁ := Real.sqrt_pos.2 h1
  have hs : √t₁ ≤ √t₂ := Real.sqrt_le_sqrt h
  exact div_le_div_of_nonneg_left hy (by positivity) (by linarith)

lemma pc_Pt_sub_le {t y δ : ℝ} (ht : 1 ≤ t) (hδ : 0 ≤ δ) : Pt t (y - δ) - Pt t y ≤ δ := by
  unfold Pt
  have hst : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hsp := pc_one_le_sqrt_pi
  have h := pc_erfc_sub_le (a := (y - δ) / (2 * √t)) (b := y / (2 * √t))
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have e : 2 / √π * (y / (2 * √t) - (y - δ) / (2 * √t)) = δ / (√π * √t) := by
    field_simp; ring
  rw [e] at h
  have : δ / (√π * √t) ≤ δ := div_le_self hδ (by nlinarith)
  linarith

lemma pc_one_sub_le_Pt {t y : ℝ} (ht : 1 ≤ t) (hy : 0 ≤ y) : 1 - y ≤ Pt t y := by
  have h := pc_Pt_sub_le (y := y) ht hy
  have h0 : Pt t (y - y) = 1 := by simp [Pt, erfc_zero]
  linarith

lemma pc_measurable_Pt_left (y : ℝ) : Measurable (fun u => Pt u y) := by
  unfold Pt
  exact pc_continuous_erfc.measurable.comp
    (measurable_const.div (measurable_const.mul Real.continuous_sqrt.measurable))

lemma pc_intervalIntegrable_Pt (y a b : ℝ) : IntervalIntegrable (fun u => Pt u y) volume a b := by
  refine (intervalIntegrable_const (c := (2:ℝ))).mono_fun
    (pc_measurable_Pt_left y).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (pc_Pt_nonneg _ _), abs_of_pos two_pos]
  exact erfc_le_two _

/-! ### `F_t` in the time variable -/

lemma pc_Ft_sub_ge {τ h y : ℝ} (hτh : 0 < τ - h) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    h * Pt (τ - h) y ≤ Ft τ y - Ft (τ - h) y := by
  unfold Ft
  rw [intervalIntegral.integral_interval_sub_left (pc_intervalIntegrable_Pt y 0 τ)
    (pc_intervalIntegrable_Pt y 0 (τ - h))]
  have := intervalIntegral.integral_mono_on (a := τ - h) (b := τ)
    (f := fun _ => Pt (τ - h) y) (g := fun u => Pt u y) (by linarith) intervalIntegrable_const
    (pc_intervalIntegrable_Pt y _ _) (fun u hu => pc_Pt_mono_t hy hτh hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at this
  exact this

/-! ### The closed form -/

/-- Closed form of `F_{t²}(y)`. -/
def pc_gW (t y : ℝ) : ℝ :=
  (t ^ 2 + y ^ 2 / 2) * erfc (y / (2 * t)) - y * t / √π * Real.exp (-(y / (2 * t)) ^ 2)

/-- `∂_y pc_gW`. -/
def pc_gW1 (t y : ℝ) : ℝ := y * erfc (y / (2 * t)) - 2 * t / √π * Real.exp (-(y / (2 * t)) ^ 2)

lemma pc_hasDerivAt_gW_y {t : ℝ} (ht : t ≠ 0) (y : ℝ) :
    HasDerivAt (fun z => pc_gW t z) (pc_gW1 t y) y := by
  have hw : HasDerivAt (fun z : ℝ => z / (2 * t)) (1 / (2 * t)) y :=
    (hasDerivAt_id' y).div_const (2 * t)
  have hE : HasDerivAt (fun z => erfc (z / (2 * t))) _ y :=
    HasDerivAt.comp (h₂ := erfc) y (pc_hasDerivAt_erfc _) hw
  have hX : HasDerivAt (fun z => Real.exp (-(z / (2 * t)) ^ 2)) _ y := ((hw.fun_pow 2).fun_neg).exp
  have hA : HasDerivAt (fun z : ℝ => t ^ 2 + z ^ 2 / 2) _ y :=
    (((hasDerivAt_id' y).fun_pow 2).div_const 2).const_add (t ^ 2)
  have hB : HasDerivAt (fun z : ℝ => z * t / √π) _ y := ((hasDerivAt_id' y).mul_const t).div_const √π
  have := (hA.fun_mul hE).fun_sub (hB.fun_mul hX)
  unfold pc_gW pc_gW1
  convert this using 1
  have hpi : √π ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

lemma pc_hasDerivAt_gW1_y {t : ℝ} (ht : t ≠ 0) (y : ℝ) :
    HasDerivAt (fun z => pc_gW1 t z) (erfc (y / (2 * t))) y := by
  have hw : HasDerivAt (fun z : ℝ => z / (2 * t)) (1 / (2 * t)) y :=
    (hasDerivAt_id' y).div_const (2 * t)
  have hE : HasDerivAt (fun z => erfc (z / (2 * t))) _ y :=
    HasDerivAt.comp (h₂ := erfc) y (pc_hasDerivAt_erfc _) hw
  have hX : HasDerivAt (fun z => Real.exp (-(z / (2 * t)) ^ 2)) _ y := ((hw.fun_pow 2).fun_neg).exp
  have := ((hasDerivAt_id' y).fun_mul hE).fun_sub (hX.const_mul (2 * t / √π))
  unfold pc_gW1
  convert this using 1
  have hpi : √π ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

lemma pc_hasDerivAt_gW_t (y : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => pc_gW s y) (2 * t * erfc (y / (2 * t))) t := by
  have hw : HasDerivAt (fun s : ℝ => y / (2 * s)) (y / 2 * -(t ^ 2)⁻¹) t := by
    convert (hasDerivAt_inv ht).const_mul (y / 2) using 1
    funext s; ring
  have hE : HasDerivAt (fun s => erfc (y / (2 * s))) _ t :=
    HasDerivAt.comp (h₂ := erfc) t (pc_hasDerivAt_erfc _) hw
  have hX : HasDerivAt (fun s => Real.exp (-(y / (2 * s)) ^ 2)) _ t := ((hw.fun_pow 2).fun_neg).exp
  have hA : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2 / 2) _ t :=
    ((hasDerivAt_id' t).fun_pow 2).add_const (y ^ 2 / 2)
  have hB : HasDerivAt (fun s : ℝ => y * s / √π) _ t := ((hasDerivAt_id' t).const_mul y).div_const √π
  have := (hA.fun_mul hE).fun_sub (hB.fun_mul hX)
  unfold pc_gW
  convert this using 1
  have hpi : √π ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

lemma pc_gW_abs_le {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : |pc_gW t y| ≤ 3 * t ^ 2 + y * t := by
  unfold pc_gW
  have hw : 0 ≤ y / (2 * t) := by positivity
  set w := y / (2 * t) with hw_def
  have hE0 := erfc_nonneg w
  have hE := erfc_le_exp hw
  have hX0 := Real.exp_pos (-w ^ 2)
  have hX1 : Real.exp (-w ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg w])
  have hsp := pc_one_le_sqrt_pi
  have hwX : w ^ 2 * Real.exp (-w ^ 2) ≤ 1 := by
    have h1 := Real.add_one_le_exp (w ^ 2)
    have h' : Real.exp (w ^ 2) * Real.exp (-w ^ 2) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 hX0.le]
  have hy2 : y ^ 2 = 4 * t ^ 2 * w ^ 2 := by rw [hw_def]; field_simp; ring
  have hterm1 : 0 ≤ (t ^ 2 + y ^ 2 / 2) * erfc w := by positivity
  have hterm1' : (t ^ 2 + y ^ 2 / 2) * erfc w ≤ 3 * t ^ 2 := by
    calc (t ^ 2 + y ^ 2 / 2) * erfc w ≤ (t ^ 2 + y ^ 2 / 2) * Real.exp (-w ^ 2) := by gcongr
      _ = t ^ 2 * Real.exp (-w ^ 2) + 2 * t ^ 2 * (w ^ 2 * Real.exp (-w ^ 2)) := by
          rw [hy2]; ring
      _ ≤ t ^ 2 * 1 + 2 * t ^ 2 * 1 := by gcongr
      _ = 3 * t ^ 2 := by ring
  have hterm2 : 0 ≤ y * t / √π * Real.exp (-w ^ 2) := by positivity
  have hterm2' : y * t / √π * Real.exp (-w ^ 2) ≤ y * t := by
    calc y * t / √π * Real.exp (-w ^ 2) ≤ y * t / √π * 1 := by gcongr
      _ ≤ y * t := by rw [mul_one]; exact div_le_self (by positivity) hsp
  rw [abs_le]; constructor <;> linarith

lemma pc_tendsto_gW_sqrt_zero {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun u => pc_gW (√u) y) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun u => 3 * u + y * √u)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < √u := Real.sqrt_pos.2 hu
    have := pc_gW_abs_le hu' hy
    rw [Real.sq_sqrt (le_of_lt hu)] at this
    simpa [Real.norm_eq_abs] using this
  · have : Tendsto (fun u : ℝ => 3 * u + y * √u) (𝓝 0) (𝓝 (3 * 0 + y * √0)) :=
      ((continuous_const.mul continuous_id).add
        (continuous_const.mul Real.continuous_sqrt)).tendsto 0
    simp only [mul_zero, Real.sqrt_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- The closed form of `F_τ(y)` for `τ > 0`, `y ≥ 0`. -/
lemma pc_Ft_eq_gW {τ y : ℝ} (hτ : 0 < τ) (hy : 0 ≤ y) : Ft τ y = pc_gW (√τ) y := by
  unfold Ft
  have hderiv : ∀ u ∈ Ioo 0 τ, HasDerivAt (fun u => pc_gW (√u) y) (Pt u y) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hs : 0 < √u := Real.sqrt_pos.2 hu0
    have h1 : HasDerivAt (fun u => pc_gW (√u) y)
        (2 * √u * erfc (y / (2 * √u)) * (1 / (2 * √u))) u :=
      (pc_hasDerivAt_gW_t y hs.ne').comp u (Real.hasDerivAt_sqrt hu0.ne')
    convert h1 using 1
    unfold Pt
    field_simp
  have hcont : Tendsto (fun u => pc_gW (√u) y) (𝓝[<] τ) (𝓝 (pc_gW (√τ) y)) := by
    have hs : 0 < √τ := Real.sqrt_pos.2 hτ
    have h1 : HasDerivAt (fun u => pc_gW (√u) y)
        (2 * √τ * erfc (y / (2 * √τ)) * (1 / (2 * √τ))) τ :=
      (pc_hasDerivAt_gW_t y hs.ne').comp τ (Real.hasDerivAt_sqrt hτ.ne')
    exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτ hderiv
    (pc_intervalIntegrable_Pt y 0 τ) (pc_tendsto_gW_sqrt_zero hy) hcont, sub_zero]

/-- Symmetric second differences of a function with bounded second derivative. -/
lemma pc_second_diff_le {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) {y δ M : ℝ}
    (hM : ∀ x ∈ Icc (y - |δ|) (y + |δ|), f'' x ≤ M) :
    f (y + δ) + f (y - δ) - 2 * f y ≤ M * δ ^ 2 := by
  have hD : Convex ℝ (Icc (y - |δ|) (y + |δ|)) := convex_Icc _ _
  have hφ' : ∀ x, HasDerivAt (fun z => f z - M / 2 * (z - y) ^ 2) (f' x - M * (x - y)) x := by
    intro x
    have := (hf x).fun_sub ((((hasDerivAt_id' x).sub_const y).fun_pow 2).const_mul (M / 2))
    convert this using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hφ'' : ∀ x, HasDerivAt (fun x => f' x - M * (x - y)) (f'' x - M) x := by
    intro x
    have := (hf' x).fun_sub (((hasDerivAt_id' x).sub_const y).const_mul M)
    convert this using 1
    ring
  have hconc : ConcaveOn ℝ (Icc (y - |δ|) (y + |δ|)) (fun z => f z - M / 2 * (z - y) ^ 2) :=
    concaveOn_of_hasDerivWithinAt2_nonpos hD
      (fun x _ => (hφ' x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ' x).hasDerivWithinAt) (fun x _ => (hφ'' x).hasDerivWithinAt)
      (fun x hx => by have := hM x (interior_subset hx); linarith)
  have h1 : y - δ ∈ Icc (y - |δ|) (y + |δ|) :=
    ⟨by linarith [le_abs_self δ], by linarith [neg_abs_le δ]⟩
  have h2 : y + δ ∈ Icc (y - |δ|) (y + |δ|) :=
    ⟨by linarith [neg_abs_le δ], by linarith [le_abs_self δ]⟩
  have := hconc.2 h1 h2 (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * (y - δ) + 1 / 2 * (y + δ) = y := by ring
  rw [e] at this
  ring_nf at this ⊢
  linarith

/-- Second differences of `F_τ` in `y`. -/
lemma pc_Ft_second_diff {τ y δ : ℝ} (hτ : 0 < τ) (hδy : |δ| ≤ y) :
    Ft τ (y + δ) + Ft τ (y - δ) - 2 * Ft τ y ≤ δ ^ 2 * Pt τ (y - |δ|) := by
  have ht : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  have h0 : 0 ≤ |δ| := abs_nonneg δ
  rw [pc_Ft_eq_gW hτ (by linarith [neg_abs_le δ]), pc_Ft_eq_gW hτ (by linarith [le_abs_self δ]),
    pc_Ft_eq_gW hτ (by linarith)]
  have := pc_second_diff_le (f := fun z => pc_gW (√τ) z) (f' := fun z => pc_gW1 (√τ) z)
    (f'' := fun z => erfc (z / (2 * √τ))) (fun x => pc_hasDerivAt_gW_y ht x)
    (fun x => pc_hasDerivAt_gW1_y ht x) (y := y) (δ := δ) (M := Pt τ (y - |δ|))
    (fun x hx => pc_Pt_antitone_y hτ.le hx.1)
  linarith

end SpherePack.PotCalc
