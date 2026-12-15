import SpherePack.PrimesXAuxAsym

/-!
# The consequences of `Good d` used by the main theorem: `C_n ≤ e U M` and the fibre hypotheses of
`SPX.lemma3` (as verified in the proof of Proposition 7.2)
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

variable {Pm : PX}

/-! ### `C_n ≤ e U M` -/

lemma RegU.Cs_le (h : RegU Pm) : ∀ b, b ≤ Pm.c.n →
    Cs Pm b ≤ Pm.U * (∏ j ∈ Sb Pm.c b, (Pm.c.p j : ℝ) ^ (Pm.c.k j)) *
      (1 + (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D)) ^ b := by
  intro b
  induction b with
  | zero => intro _; rw [Cs_zero, Sb_zero, prod_empty]; simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hrec := h.Cs_succ_le m (by omega)
    set σ := (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D) with hσ
    have hσ0 : 0 ≤ σ := by positivity
    have hA : Pm.Aj ⟨m, by omega⟩ * (1 + σ) + 1 ≤ (Pm.c.p ⟨m, by omega⟩ : ℝ) ^ (Pm.c.k ⟨m, by omega⟩) * (1 + σ) := by
      unfold PX.Aj; nlinarith
    have hC0 : 0 ≤ Cs Pm m := le_trans (by positivity) (h.Cs_ge m)
    rw [Sb_succ Pm.c m (by omega), prod_insert (not_mem_Sb Pm.c m (by omega)), pow_succ]
    calc Cs Pm (m + 1) ≤ Cs Pm m * (Pm.Aj ⟨m, by omega⟩ * (1 + σ) + 1) := hrec
      _ ≤ Cs Pm m * ((Pm.c.p ⟨m, by omega⟩ : ℝ) ^ (Pm.c.k ⟨m, by omega⟩) * (1 + σ)) :=
          mul_le_mul_of_nonneg_left hA hC0
      _ ≤ Pm.U * (∏ j ∈ Sb Pm.c m, (Pm.c.p j : ℝ) ^ (Pm.c.k j)) * (1 + σ) ^ m *
            ((Pm.c.p ⟨m, by omega⟩ : ℝ) ^ (Pm.c.k ⟨m, by omega⟩) * (1 + σ)) :=
          mul_le_mul_of_nonneg_right ih' (by positivity)
      _ = _ := by ring

lemma RegU.Cn_le (h : RegU Pm) : Cs Pm Pm.c.n ≤ Real.exp 1 * Pm.U * Pm.c.M := by
  have h1 := h.Cs_le Pm.c.n le_rfl
  rw [Sb_n] at h1
  have hM : (Pm.c.M : ℝ) = ∏ j, (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by unfold Config.M; push_cast; rfl
  set σ := (Pm.c.n : ℝ) ^ 2 * Real.exp (-Pm.D) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hnσ : (Pm.c.n : ℝ) * σ ≤ 1 := by
    rw [hσ, ← mul_assoc, ← pow_succ', Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h.nD
  have hpow : (1 + σ) ^ Pm.c.n ≤ Real.exp 1 := by
    calc (1 + σ) ^ Pm.c.n ≤ Real.exp σ ^ Pm.c.n := by
          apply pow_le_pow_left₀ (by positivity); linarith [Real.add_one_le_exp σ]
      _ = Real.exp (Pm.c.n * σ) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hnσ
  rw [← hM] at h1
  have hUM : (0 : ℝ) ≤ Pm.U * Pm.c.M := by positivity
  calc Cs Pm Pm.c.n ≤ Pm.U * Pm.c.M * (1 + σ) ^ Pm.c.n := h1
    _ ≤ Pm.U * Pm.c.M * Real.exp 1 := mul_le_mul_of_nonneg_left hpow hUM
    _ = Real.exp 1 * Pm.U * Pm.c.M := by ring

/-! ### helper identities -/

lemma exp_neg_sLj (j : Fin Pm.c.n) (s : ℕ) (hp : 0 < (Pm.c.p j : ℝ)) :
    Real.exp (-((s : ℝ) * Pm.Lj j)) = ((Pm.c.p j : ℝ) ^ s)⁻¹ := by
  unfold PX.Lj
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]

lemma pow_sub_mul (p : ℝ) (hp : 0 < p) (k s : ℕ) (hs : s ≤ k) : p ^ (k - s) * p ^ s = p ^ k := by
  rw [← pow_add, Nat.sub_add_cancel hs]

/-! ### the fibre facts -/

section Fib
variable {CXmax eps₀ : ℝ} {p0 k0 : ℕ} (h : Inp Pm CXmax eps₀ p0 k0)
include h

lemma Inp.fib_one (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)) (hj : j ∈ I) (hl : I.card = 1) :
    Pm.u I = Pm.u (I.erase j) ∧ Pm.delta I.card = 1 / 8 ∧
      Pm.z I.card j * Pm.L ≤ (Pm.c.k j + 1 / 4) * Real.log (Pm.c.p j) := by
  have hJ : (I.erase j).card = 0 := by rw [card_erase_of_mem hj, hl]
  refine ⟨?_, ?_, ?_⟩
  · rw [u_small I (by omega), u_small _ (by omega)]
  · rw [hl]; rfl
  · rw [hl, PX.z_one]
    have hL := h.L0
    have hLj := (h.pw j).2.2.1
    have hk : (0 : ℝ) ≤ Pm.c.k j := by positivity
    show (↑(Pm.c.k j) * Pm.Lj j / Pm.L + 1 / 4) * Pm.L ≤ (↑(Pm.c.k j) + 1 / 4) * Pm.Lj j
    have e : (↑(Pm.c.k j) * Pm.Lj j / Pm.L + 1 / 4) * Pm.L = ↑(Pm.c.k j) * Pm.Lj j + Pm.L / 4 := by
      field_simp
    rw [e]; nlinarith

set_option maxHeartbeats 600000 in
lemma Inp.fib_front (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)) (hj : j ∈ I) (h2 : 2 ≤ I.card)
    (hb : I.card ≤ Pm.bstar) :
    2 ≤ Pm.s I.card j ∧ 2 * Pm.s I.card j ≤ Pm.c.k j ∧ 0 < Pm.delta I.card ∧
      Pm.delta I.card ≤ 1 / 8 ∧
      Pm.z I.card j * Pm.L ≤ 2 * Pm.s I.card j * Real.log (Pm.c.p j) - Pm.delta I.card * Pm.L ∧
      Pm.delta I.card * Pm.L ≤ Real.log (Pm.c.p j) / 4 ∧ Pm.u (I.erase j) ≤ Pm.u I ∧
      0 < Pm.beta I.card ∧ Pm.beta I.card ≤ 1 ∧
      (Pm.c.k j : ℝ) * ⌈(Pm.u I : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - Pm.s I.card j)⌉₊ ≤
        2 * Pm.beta I.card * Pm.u (I.erase j) := by
  have hR := h.rechyp
  have hU := h.regU
  set l := I.card with hl
  have hIn : l ≤ Pm.c.n := by rw [hl]; simpa using card_le_univ I
  have hL := h.L0
  have hLj := (h.pw j).2.2.1
  have hLj0 := h.Lj_pos j
  obtain ⟨hs2, h2s, -, hδ8, -, -, -⟩ := hR.room l h2 hIn j
  have hδ := (Pm.F_front l h2 hb).2
  have hz := Pm.z_front l h2 hb j
  have hβ := Pm.beta_front l hb
  have hr := hR.front_ratio l h2 hb j
  rw [hβ] at hr
  obtain ⟨huv, hvle⟩ := hU.u_fiber I j hj h2 hIn
  rw [← hl] at hvle
  have hpj : (0 : ℝ) < Pm.c.p j := by have := h.p_pos j; linarith
  have hβpos : 0 < Pm.betaF l := by unfold PX.betaF; positivity
  have hβ1 : Pm.betaF l ≤ 1 := by
    unfold PX.betaF
    apply Real.exp_le_one_iff.mpr
    have hE0 : 0 ≤ Pm.E := by linarith [h.E_ge]
    split_ifs <;> linarith
  refine ⟨hs2, h2s, by rw [hδ]; norm_num, hδ8, ?_, ?_, huv, by rw [hβ]; exact hβpos,
    by rw [hβ]; exact hβ1, ?_⟩
  · rw [hz]
    have e : (2 * (Pm.s l j : ℝ) * Pm.Lj j / Pm.L - Pm.delta l) * Pm.L =
        2 * (Pm.s l j : ℝ) * Pm.Lj j - Pm.delta l * Pm.L := by
      rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    exact le_of_eq e
  · rw [hδ]
    show 1 / 8 * Pm.L ≤ Pm.Lj j / 4
    linarith
  · -- the ceiling bound
    rw [hβ]
    set s := Pm.s l j with hsdef
    set u := Pm.u (I.erase j) with hu
    set v := Pm.u I with hv
    set a := Pm.F l - Pm.F (l - 1) with ha
    have hae : Pm.aL l = a := rfl
    rw [hae] at hr
    have hsk : s ≤ Pm.c.k j := by omega
    have hK := h.K_pos
    -- e^{-a L} ≤ (β/(2K)) p^{-s}
    have hexp : Real.exp (-(a * Pm.L)) ≤ Pm.betaF l / (2 * Pm.K) * ((Pm.c.p j : ℝ) ^ s)⁻¹ := by
      calc Real.exp (-(a * Pm.L)) ≤ Real.exp (-Real.log (2 * Pm.K / Pm.betaF l) + -((s : ℝ) * Pm.Lj j)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = _ := by
          rw [Real.exp_add, exp_neg_sLj j s hpj, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hA : Pm.Aj j ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by unfold PX.Aj; linarith
    have hA0 : 0 ≤ Pm.Aj j := le_trans zero_le_one (hU.A1 j)
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hpk : (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) * (Pm.c.p j : ℝ) ^ s = (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
      pow_sub_mul _ hpj _ _ hsk
    have hps : 0 < (Pm.c.p j : ℝ) ^ s := by positivity
    have hpks : 0 < (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) := by positivity
    -- v / p^{k-s} ≤ u β / K
    have hvq : (v : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) ≤ u * Pm.betaF l / Pm.K := by
      rw [div_le_iff₀ hpks]
      calc (v : ℝ) ≤ 2 * u * (Real.exp (-(a * Pm.L)) * Pm.Aj j) := hvle
        _ ≤ 2 * u * (Pm.betaF l / (2 * Pm.K) * ((Pm.c.p j : ℝ) ^ s)⁻¹ * (Pm.c.p j : ℝ) ^ (Pm.c.k j)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hexp hA hA0 (by positivity)
        _ = u * Pm.betaF l / Pm.K * (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) := by
            rw [← hpk]; field_simp
    have hceil : (⌈(v : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s)⌉₊ : ℝ) ≤ u * Pm.betaF l / Pm.K + 1 :=
      le_trans (Nat.ceil_lt_add_one (by positivity)).le (by linarith)
    have hbu : Pm.K ≤ Pm.betaF l * u := by
      have := h.betaU_front l
      have hUu : (Pm.U : ℝ) ≤ u := by exact_mod_cast hU.u_ge _ (by rw [card_erase_of_mem hj]; omega)
      calc Pm.K ≤ Pm.betaF l * Pm.U := this
        _ ≤ Pm.betaF l * u := mul_le_mul_of_nonneg_left hUu hβpos.le
    have hkK := h.k_K j
    have hk0 : (0 : ℝ) ≤ Pm.c.k j := by positivity
    have hx : 0 ≤ u * Pm.betaF l / Pm.K + 1 := by positivity
    calc (Pm.c.k j : ℝ) * ⌈(v : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s)⌉₊
        ≤ (Pm.c.k j : ℝ) * (u * Pm.betaF l / Pm.K + 1) := mul_le_mul_of_nonneg_left hceil hk0
      _ ≤ Pm.K * (u * Pm.betaF l / Pm.K + 1) := mul_le_mul_of_nonneg_right hkK.2 hx
      _ = u * Pm.betaF l + Pm.K := by
          rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hK.ne']
      _ ≤ 2 * Pm.betaF l * u := by linarith [hbu]

/-- `β_l ≥ ε₀/(2T²)` in the back range -/
lemma Inp.beta_back_low (l : ℕ) (hb : Pm.bstar < l) (hn : l ≤ Pm.c.n) :
    eps₀ / (2 * Pm.T ^ 2) ≤ Pm.beta l := by
  have hR := h.rechyp
  refine le_trans ?_ (hR.beta_back_bounds l hb (by omega)).1
  have hb1 : (1 : ℝ) ≤ Pm.bstar := by exact_mod_cast rbstar1 hR
  have hnT := h.n_le_T
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
  have hL := h.L0
  have hLT : Pm.L ≤ Pm.T := by
    rw [h.T_eq]; have := h.L_bounds; have := Real.add_one_le_exp Pm.H; linarith
  have hT0 : 0 < Pm.T := by linarith [h.T1]
  have he0 := h.e0
  rw [div_le_div_iff₀ (mul_pos two_pos (pow_pos hT0 2)) (mul_pos (mul_pos two_pos (by linarith)) hL)]
  have h1 : (Pm.c.n : ℝ) * Pm.L ≤ Pm.T * Pm.T := mul_le_mul hnT hLT hL.le hT0.le
  have h2 : eps₀ * 1 ≤ Pm.eps * Pm.bstar :=
    mul_le_mul h.eps0 hb1 zero_le_one (by linarith [h.eps0])
  nlinarith [mul_le_mul_of_nonneg_left h1 he0.le, mul_le_mul_of_nonneg_right h2 (sq_nonneg Pm.T)]

lemma Inp.beta_back_pos (l : ℕ) (hb : Pm.bstar < l) (hn : l ≤ Pm.c.n) : 0 < Pm.beta l := by
  have hT0 : 0 < Pm.T := by linarith [h.T1]
  exact lt_of_lt_of_le (div_pos h.e0 (mul_pos two_pos (pow_pos hT0 2))) (h.beta_back_low l hb hn)

set_option maxHeartbeats 600000 in
lemma Inp.back_v (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)) (hj : j ∈ I) (h2 : 2 ≤ I.card)
    (hb : Pm.bstar < I.card) :
    (Pm.u I : ℝ) ≤ Pm.beta I.card * Pm.u (I.erase j) *
      (Pm.c.p j : ℝ) ^ (Pm.c.k j - Pm.s I.card j) * √(Real.log (Pm.c.k j) / Pm.c.k j) := by
  have hR := h.rechyp
  have hU := h.regU
  set l := I.card with hl
  have hIn : l ≤ Pm.c.n := by rw [hl]; simpa using card_le_univ I
  have hL := h.L0
  have hβpos := h.beta_back_pos l hb hIn
  have hr := hR.back_ratio l hb hIn j
  have h2s := (hR.room l h2 hIn j).2.1
  obtain ⟨-, hvle⟩ := hU.u_fiber I j hj h2 hIn
  rw [← hl] at hvle
  have hpj : (0 : ℝ) < Pm.c.p j := by have := h.p_pos j; linarith
  set s := Pm.s l j with hsdef
  set u := Pm.u (I.erase j) with hu
  set v := Pm.u I with hv
  set a := Pm.F l - Pm.F (l - 1) with ha
  have hae : Pm.aL l = a := rfl
  rw [hae] at hr
  have hK := h.K_pos
  have hlK1 : 1 < Real.log Pm.K := by
    have := h.logK.1; have := h.logH; have := h.Hbig; nlinarith
  have hlam : Real.exp (-(Pm.lam * Pm.L)) = √(Real.log Pm.K / Pm.K) := by
    have e : Pm.lam * Pm.L = Real.log (Pm.K / Real.log Pm.K) / 2 := by
      unfold PX.lam; field_simp
    rw [e, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.log_div hK.ne' (by linarith),
      Real.log_div (by linarith) hK.ne']
    congr 1; ring
  have hlogb : Real.exp (-Real.log (4 / Pm.beta l)) = Pm.beta l / 4 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hβpos), inv_div]
  have hexp : Real.exp (-(a * Pm.L)) ≤
      ((Pm.c.p j : ℝ) ^ s)⁻¹ * √(Real.log Pm.K / Pm.K) * (Pm.beta l / 4) := by
    calc Real.exp (-(a * Pm.L)) ≤
          Real.exp (-((s : ℝ) * Pm.Lj j) + -(Pm.lam * Pm.L) + -Real.log (4 / Pm.beta l)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_add, hlam, hlogb, exp_neg_sLj j s hpj]
  have hA : Pm.Aj j ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by unfold PX.Aj; linarith
  have hA0 : 0 ≤ Pm.Aj j := le_trans zero_le_one (hU.A1 j)
  have hsk : s ≤ Pm.c.k j := by omega
  have hpk : (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) * (Pm.c.p j : ℝ) ^ s = (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
    pow_sub_mul _ hpj _ _ hsk
  have hkK := h.k_K j
  have hkk : Real.log Pm.K / Pm.K ≤ Real.log (Pm.c.k j) / Pm.c.k j := by
    have he : Real.exp 1 ≤ (Pm.c.k j : ℝ) := by
      have := Real.exp_one_lt_d9
      have := h.k0_le j
      have : (0 : ℝ) ≤ k0 := by positivity
      linarith
    exact Real.log_div_self_antitoneOn he (le_trans he hkK.2) hkK.2
  have hsq := Real.sqrt_le_sqrt hkk
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hps : 0 < (Pm.c.p j : ℝ) ^ s := by positivity
  set P := (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) with hP
  set S := √(Real.log Pm.K / Pm.K) with hS
  set β := Pm.beta l with hβd
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hP0 : 0 ≤ P := by positivity
  have step1 : (v : ℝ) ≤ 2 * u * (((Pm.c.p j : ℝ) ^ s)⁻¹ * S * (β / 4) * (P * (Pm.c.p j : ℝ) ^ s)) := by
    rw [hpk]
    calc (v : ℝ) ≤ 2 * u * (Real.exp (-(a * Pm.L)) * Pm.Aj j) := hvle
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hexp hA hA0 (by positivity)
  have step2 : 2 * u * (((Pm.c.p j : ℝ) ^ s)⁻¹ * S * (β / 4) * (P * (Pm.c.p j : ℝ) ^ s)) =
      β * u * P * S / 2 := by
    field_simp
    ring
  rw [step2] at step1
  have h0 : 0 ≤ β * u * P := by positivity
  have := mul_le_mul_of_nonneg_left hsq h0
  have : 0 ≤ β * u * P * S := by positivity
  linarith

set_option maxHeartbeats 600000 in
lemma Inp.fib_back {β₀ : ℝ} (hβ₀ : Pm.eps ≤ 8 * β₀) (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n))
    (hj : j ∈ I) (h2 : 2 ≤ I.card) (hb : Pm.bstar < I.card) :
    2 ≤ Pm.s I.card j ∧ (Pm.s I.card j : ℝ) ≤ Real.log (Pm.c.k j) / 10 ∧ Pm.s I.card j ∣ Pm.c.k j ∧
      Pm.c.k j ∣ Pm.u I ∧ Pm.z I.card j = 2 * Pm.s I.card j - Pm.delta I.card ∧
      0 < Pm.delta I.card ∧ Pm.delta I.card ≤ 1 / 16 ∧ Pm.u (I.erase j) ≤ Pm.u I ∧
      0 < Pm.beta I.card ∧ Pm.beta I.card ≤ β₀ ∧
      (Pm.u I : ℝ) ≤ Pm.beta I.card * Pm.u (I.erase j) * (Pm.c.p j : ℝ) ^ (Pm.c.k j - Pm.s I.card j) *
        √(Real.log (Pm.c.k j) / Pm.c.k j) ∧
      (Pm.c.k j : ℝ) ≤ Pm.beta I.card * Pm.u (I.erase j) := by
  have hR := h.rechyp
  have hU := h.regU
  set l := I.card with hl
  have hIn : l ≤ Pm.c.n := by rw [hl]; simpa using card_le_univ I
  have hL := h.L0
  obtain ⟨-, -, hs2, hsh, -⟩ := hR.back l hb hIn
  have hs := Pm.s_back l hb j
  have hδl := (Pm.F_back l h2 hb).2
  have hz := Pm.z_back l h2 hb j
  obtain ⟨-, -, hδ1, -, -, -, -⟩ := hR.room l h2 hIn j
  have hβb := hR.beta_back_bounds l hb (by omega)
  have hβ0 := h.beta_back_pos l hb hIn
  set s := Pm.sB l (Pm.F (l - 1)) with hsdef
  have hkK := h.k_K j
  have hlk := h.logk j
  obtain ⟨huv, -⟩ := hU.u_fiber I j hj h2 hIn
  refine ⟨by rw [hs]; exact hs2, ?_, ?_, ?_, hz, ?_, ?_, huv, hβ0, ?_, h.back_v j I hj h2 hb, ?_⟩
  · rw [hs]
    have : (s : ℝ) ≤ Pm.hstar := by exact_mod_cast hsh
    linarith
  · rw [hs]
    have h1 : s ∣ Pm.Dh := by
      unfold PX.Dh lcmUpTo
      exact Finset.dvd_lcm (s := Finset.Icc 1 Pm.hstar) (f := id)
        (Finset.mem_Icc.2 ⟨le_trans (by norm_num) hs2, hsh⟩)
    rw [h.kf j]
    exact Dvd.dvd.mul_right h1 _
  · have hkU := h.k_dvd_U j
    by_cases hI : I.card ≤ 1
    · rw [u_small I hI]; exact hkU
    · push Not at hI; rw [u_big I hI]; exact Dvd.dvd.mul_right hkU _
  · exact lt_of_lt_of_le (div_pos one_pos (mul_pos two_pos hL)) hδ1
  · rw [hδl]
    unfold PX.deltaB
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast h.n1
    have hln : (l : ℝ) - 1 ≤ Pm.c.n := by
      have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hIn
      linarith
    have heps0 : 0 < Pm.eps := lt_of_lt_of_le h.e0 h.eps0
    have : Pm.eps * ((l : ℝ) - 1) / (8 * Pm.c.n) ≤ Pm.eps / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith [hβb.2]
  · have := h.betaU_low (Pm.beta l) (h.beta_back_low l hb hIn)
    have hUu : (Pm.U : ℝ) ≤ Pm.u (I.erase j) := by
      exact_mod_cast hU.u_ge _ (by rw [card_erase_of_mem hj]; omega)
    calc (Pm.c.k j : ℝ) ≤ Pm.K := hkK.2
      _ ≤ Pm.beta l * Pm.U := this
      _ ≤ Pm.beta l * Pm.u (I.erase j) := mul_le_mul_of_nonneg_left hUu hβ0.le

end Fib

end PrimesXAux
end X
end SpherePack
