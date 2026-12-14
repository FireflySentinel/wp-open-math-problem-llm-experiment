import SpherePack.PrimesXAuxAsym

/-!
# The consequences of `Good d` used by the main theorem: `C_n ≤ e U M` and the fibre hypotheses of
`SPX.lemma3` (§2.2 of the proof with explicit constants)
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

lemma exp_BF (h : Reg Pm) (l : ℕ) (hb : 0 < Pm.betaF l) :
    Real.exp (-(Pm.BF l * Pm.L)) = Pm.betaF l / (4 * Pm.K) := by
  have hL := h.L0
  have hK := h.K0
  have hBL : Pm.BF l * Pm.L = Real.log (4 * Pm.K / Pm.betaF l) := by unfold PX.BF; field_simp
  rw [hBL, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

lemma exp_neg_sLj (j : Fin Pm.c.n) (s : ℕ) (hp : 0 < (Pm.c.p j : ℝ)) :
    Real.exp (-((s : ℝ) * Pm.Lj j)) = ((Pm.c.p j : ℝ) ^ s)⁻¹ := by
  unfold PX.Lj
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]

lemma pow_sub_mul (p : ℝ) (hp : 0 < p) (k s : ℕ) (hs : s ≤ k) : p ^ (k - s) * p ^ s = p ^ k := by
  rw [← pow_add, Nat.sub_add_cancel hs]

lemma betaF_pos (h : Reg Pm) (l : ℕ) (h2 : 2 ≤ l) : 0 < Pm.betaF l := by
  unfold PX.betaF
  have hL := h.L0
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast h.n1
  have : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hr : 0 < Pm.L ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hL _
  split_ifs <;> positivity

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
  · rw [hl, z_one]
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
  have hR := h.reg
  have hU := h.regU
  set l := I.card with hl
  have hIn : l ≤ Pm.c.n := by rw [hl]; simpa using card_le_univ I
  have hL := h.L0
  have hLj := (h.pw j).2.2.1
  have hLj2 := (h.pw j).2.2.2
  have hw := h.w1
  have hLj0 := h.Lj_pos j
  obtain ⟨hy2, hyK, -⟩ := hR.front_y l h2 hb hIn
  obtain ⟨hBF, -, -, haj⟩ := hR.front_a l h2 hb hIn
  have hs := s_front Pm l hb j
  have hδ := (layer_front Pm l h2 hb).2
  have hz := z_front Pm l h2 hb j
  have hβ := beta_front Pm l hb
  set y := Pm.yF l (Pm.F (l - 1)) with hy
  set s := Pm.sF l (Pm.F (l - 1)) j with hsdef
  have hsge := sF_ge Pm l (Pm.F (l - 1)) j
  have hsle := sF_le Pm l (Pm.F (l - 1)) j (by positivity)
  rw [← hsdef] at hsge hsle
  have hLLj : Pm.L / Pm.Lj j ≤ 1 := by rw [div_le_one hLj0]; exact hLj
  have hLLj2 : 1 / 2 < Pm.L / Pm.Lj j := by
    rw [lt_div_iff₀ hLj0]; linarith [h.L4000]
  have hyL : y * Pm.L / Pm.Lj j = y * (Pm.L / Pm.Lj j) := by ring
  -- s bounds
  have hs2R : (1 : ℝ) < s := by
    have : 1 < y * (Pm.L / Pm.Lj j) := by nlinarith
    rw [hyL] at hsge; linarith
  have hs2 : 2 ≤ s := by exact_mod_cast hs2R
  have hsK : (s : ℝ) ≤ 0.34 * Pm.K + 1 := by
    have : y * (Pm.L / Pm.Lj j) ≤ y := by
      have : 0 ≤ y := by linarith
      nlinarith
    rw [hyL] at hsle; linarith
  have hkK := h.k_K j
  have h2s : 2 * s ≤ Pm.c.k j := by
    have : (2 * s : ℝ) ≤ Pm.c.k j := by nlinarith [h.K_pos, hR.Kbig]
    exact_mod_cast this
  -- u, v
  obtain ⟨huv, hvle⟩ := hU.u_fiber I j hj h2 hIn
  rw [← hl] at hvle
  have hpj : (0 : ℝ) < Pm.c.p j := by have := h.p_pos j; linarith
  have hβpos := betaF_pos hR l h2
  have hβ1 : Pm.betaF l ≤ 1 := by
    unfold PX.betaF
    have hL4 : Pm.L ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h.L4000]) (by norm_num)
    have hL40 : 0 ≤ Pm.L ^ (-(4 : ℝ)) := (Real.rpow_pos_of_pos hL _).le
    have hn : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast h.n1
    have hl1 : ((l : ℝ) - 1) / Pm.c.n ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hIn
      linarith
    have hl0 : 0 ≤ ((l : ℝ) - 1) / Pm.c.n := by
      apply div_nonneg _ (by linarith)
      have : (2 : ℝ) ≤ l := by exact_mod_cast h2
      linarith
    have hif : (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) ≤ 1 := by
      split_ifs
      · rw [div_le_one (by linarith)]
        have : Real.exp (-2 * Pm.E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.E_ge])
        linarith
      · exact le_rfl
    have hif0 : 0 ≤ (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by
      split_ifs <;> positivity
    have e : Pm.L ^ (-(4 : ℝ)) * ((l : ℝ) - 1) / Pm.c.n *
        (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) =
        Pm.L ^ (-(4 : ℝ)) * (((l : ℝ) - 1) / Pm.c.n) *
        (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) := by ring
    rw [e]
    calc Pm.L ^ (-(4 : ℝ)) * (((l : ℝ) - 1) / Pm.c.n) *
          (if l = 2 then Real.exp (-2 * Pm.E) / Pm.c.n else 1) ≤ 1 * 1 * 1 := by
          apply mul_le_mul (mul_le_mul hL4 hl1 hl0 (by norm_num)) hif hif0 (by norm_num)
      _ = 1 := by norm_num
  refine ⟨by rw [hs]; exact hs2, by rw [hs]; exact h2s, by rw [hδ]; norm_num, by rw [hδ],
    ?_, ?_, huv, by rw [hβ]; exact hβpos, by rw [hβ]; exact hβ1, ?_⟩
  · rw [hz, hδ, hs]
    have : y * Pm.L ≤ (s : ℝ) * Pm.Lj j := by
      have e : y * Pm.L = y * Pm.L / Pm.Lj j * Pm.Lj j := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right hsge hLj0.le
    show (2 * y - 1 / 8) * Pm.L ≤ 2 * (s : ℝ) * Pm.Lj j - 1 / 8 * Pm.L
    nlinarith
  · rw [hδ]
    show 1 / 8 * Pm.L ≤ Pm.Lj j / 4
    linarith
  · -- the ceiling bound
    rw [hs, hβ]
    set u := Pm.u (I.erase j) with hu
    set v := Pm.u I with hv
    set a := Pm.F l - Pm.F (l - 1) with ha
    have haj' := haj j
    rw [← hsdef] at haj'
    have hsk : s ≤ Pm.c.k j := by omega
    -- e^{-a L} ≤ (β/(4K)) p^{-s}
    have hexp : Real.exp (-(a * Pm.L)) ≤ Pm.betaF l / (4 * Pm.K) * ((Pm.c.p j : ℝ) ^ s)⁻¹ := by
      have : Pm.BF l * Pm.L + (s : ℝ) * Pm.Lj j ≤ a * Pm.L := by
        have := mul_le_mul_of_nonneg_right haj' hL.le
        have e : (Pm.BF l + (s : ℝ) * Pm.Lj j / Pm.L) * Pm.L = Pm.BF l * Pm.L + (s : ℝ) * Pm.Lj j := by
          field_simp
        linarith
      calc Real.exp (-(a * Pm.L)) ≤ Real.exp (-(Pm.BF l * Pm.L) + -((s : ℝ) * Pm.Lj j)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, exp_BF hR l hβpos, exp_neg_sLj j s hpj]
    have hA : Pm.Aj j ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by unfold PX.Aj; linarith
    have hA0 : 0 ≤ Pm.Aj j := le_trans zero_le_one (hU.A1 j)
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hpk : (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) * (Pm.c.p j : ℝ) ^ s = (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
      pow_sub_mul _ hpj _ _ hsk
    have hps : 0 < (Pm.c.p j : ℝ) ^ s := by positivity
    have hpks : 0 < (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) := by positivity
    have hK := h.K_pos
    -- v / p^{k-s} ≤ u β / (2K)
    have hvq : (v : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) ≤ u * Pm.betaF l / (2 * Pm.K) := by
      rw [div_le_iff₀ hpks]
      calc (v : ℝ) ≤ 2 * u * (Real.exp (-(a * Pm.L)) * Pm.Aj j) := hvle
        _ ≤ 2 * u * (Pm.betaF l / (4 * Pm.K) * ((Pm.c.p j : ℝ) ^ s)⁻¹ * (Pm.c.p j : ℝ) ^ (Pm.c.k j)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hexp hA hA0 (by positivity)
        _ = u * Pm.betaF l / (2 * Pm.K) * (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) := by
            rw [← hpk]; field_simp; ring
    have hceil : (⌈(v : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s)⌉₊ : ℝ) ≤ u * Pm.betaF l / (2 * Pm.K) + 1 :=
      le_trans (Nat.ceil_lt_add_one (by positivity)).le (by linarith)
    have hbu : Pm.K ≤ Pm.betaF l * u := by
      have := h.betaU_front l h2 hIn
      have hUu : (Pm.U : ℝ) ≤ u := by exact_mod_cast hU.u_ge _ (by rw [card_erase_of_mem hj]; omega)
      calc Pm.K ≤ Pm.betaF l * Pm.U := this
        _ ≤ Pm.betaF l * u := mul_le_mul_of_nonneg_left hUu hβpos.le
    have hk0 : (0 : ℝ) ≤ Pm.c.k j := by positivity
    calc (Pm.c.k j : ℝ) * ⌈(v : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k j - s)⌉₊
        ≤ (Pm.c.k j : ℝ) * (u * Pm.betaF l / (2 * Pm.K) + 1) := mul_le_mul_of_nonneg_left hceil hk0
      _ ≤ Pm.K * (u * Pm.betaF l / (2 * Pm.K)) + Pm.K := by
          have hx : 0 ≤ u * Pm.betaF l / (2 * Pm.K) + 1 := by positivity
          have := mul_le_mul_of_nonneg_right hkK.2 hx
          linarith
      _ = u * Pm.betaF l / 2 + Pm.K := by field_simp
      _ ≤ 2 * Pm.betaF l * u := by
          have hβu0 : 0 ≤ Pm.betaF l * u := by positivity
          have e : u * Pm.betaF l / 2 = Pm.betaF l * u / 2 := by ring
          rw [e]
          linarith [hbu]

set_option maxHeartbeats 600000 in
lemma Inp.back_v (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)) (hj : j ∈ I) (h2 : 2 ≤ I.card)
    (hb : Pm.bstar < I.card) :
    (Pm.u I : ℝ) ≤ Pm.betaB I.card (Pm.delta (I.card - 1)) * Pm.u (I.erase j) *
      (Pm.c.p j : ℝ) ^ (Pm.c.k j - Pm.sB I.card (Pm.F (I.card - 1))) *
        √(Real.log (Pm.c.k j) / Pm.c.k j) := by
  have hR := h.reg
  have hU := h.regU
  set l := I.card with hl
  have hIn : l ≤ Pm.c.n := by rw [hl]; simpa using card_le_univ I
  have hL := h.L0
  have hLj2 := (h.pw j).2.2.2
  have hinv := hR.inv (l - 1) (by omega) (by omega)
  set δ' := Pm.delta (l - 1) with hδ'
  set s := Pm.sB l (Pm.F (l - 1)) with hsdef
  obtain ⟨hs2, hsM, -, -⟩ := hR.back_s l hb hIn
  have hhs := hR.hs0
  have hkK := h.k_K j
  have hMf : Mf Pm / 2 + 1.01 = 0.51 * Pm.hstar + 8.01 := by unfold Mf; ring
  have hpj : (0 : ℝ) < Pm.c.p j := by have := h.p_pos j; linarith
  have heps0 : 0 < Pm.eps := lt_of_lt_of_le h.e0 h.eps0
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast h.n1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hδ'0 : 0 < δ' := lt_of_lt_of_le (by positivity) hinv.2.1
  have hβpos : 0 < Pm.betaB l δ' := by unfold PX.betaB; positivity
  obtain ⟨-, hvle⟩ := hU.u_fiber I j hj h2 hIn
  rw [← hl] at hvle
  set u := Pm.u (I.erase j) with hu
  set v := Pm.u I with hv
  set a := Pm.F l - Pm.F (l - 1) with ha
  obtain ⟨hF, -⟩ := layer_back Pm l h2 hb
  have haeq : a * Pm.L = s * Pm.Lp + Pm.lam * Pm.L + Real.log (4 / Pm.betaB l δ') := by
    have : a = Pm.aB l (Pm.F (l - 1)) δ' := by rw [ha, hF]; ring
    rw [this]
    unfold PX.aB
    rw [add_mul, add_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne']
  have hK := h.K_pos
  have hlK1 : 1 < Real.log Pm.K := by
    have := h.logK.1; have := h.logH; have := h.Hbig; nlinarith
  have hlam : Real.exp (-(Pm.lam * Pm.L)) = √(Real.log Pm.K / Pm.K) := by
    have e : Pm.lam * Pm.L = Real.log (Pm.K / Real.log Pm.K) / 2 := by
      unfold PX.lam; field_simp
    rw [e, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.log_div hK.ne' (by linarith),
      Real.log_div (by linarith) hK.ne']
    congr 1; ring
  have hsLp : Real.exp (-((s : ℝ) * Pm.Lp)) ≤ ((Pm.c.p j : ℝ) ^ s)⁻¹ := by
    rw [← exp_neg_sLj j s hpj]
    apply Real.exp_le_exp.mpr
    have : (s : ℝ) * Pm.Lj j ≤ s * Pm.Lp := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); unfold PX.Lp; exact hLj2
    linarith
  have hlogb : Real.exp (-Real.log (4 / Pm.betaB l δ')) = Pm.betaB l δ' / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hexp : Real.exp (-(a * Pm.L)) ≤
      ((Pm.c.p j : ℝ) ^ s)⁻¹ * √(Real.log Pm.K / Pm.K) * (Pm.betaB l δ' / 4) := by
    rw [haeq, show -((s : ℝ) * Pm.Lp + Pm.lam * Pm.L + Real.log (4 / Pm.betaB l δ')) =
      -((s : ℝ) * Pm.Lp) + -(Pm.lam * Pm.L) + -Real.log (4 / Pm.betaB l δ') by ring,
      Real.exp_add, Real.exp_add, hlam, hlogb]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hsLp (Real.sqrt_nonneg _)
  have hA : Pm.Aj j ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by unfold PX.Aj; linarith
  have hA0 : 0 ≤ Pm.Aj j := le_trans zero_le_one (hU.A1 j)
  have hsk : s ≤ Pm.c.k j := by
    have hKh := hR.hK
    have : (s : ℝ) ≤ Pm.c.k j := by linarith
    exact_mod_cast this
  have hpk : (Pm.c.p j : ℝ) ^ (Pm.c.k j - s) * (Pm.c.p j : ℝ) ^ s = (Pm.c.p j : ℝ) ^ (Pm.c.k j) :=
    pow_sub_mul _ hpj _ _ hsk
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
  set β := Pm.betaB l δ' with hβd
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
  have hR := h.reg
  have hU := h.regU
  set l := I.card with hl
  have hIn : l ≤ Pm.c.n := by rw [hl]; simpa using card_le_univ I
  have hL := h.L0
  have hLj := (h.pw j).2.2.1
  have hLj2 := (h.pw j).2.2.2
  have hLj0 := h.Lj_pos j
  obtain ⟨hs2, hsM, -, hlog⟩ := hR.back_s l hb hIn
  have hs := s_back Pm l hb j
  have hδl := (layer_back Pm l h2 hb).2
  have hz := z_back Pm l h2 hb j
  have hβ := beta_back Pm l hb
  have hinv := hR.inv (l - 1) (by omega) (by omega)
  set δ' := Pm.delta (l - 1) with hδ'
  set s := Pm.sB l (Pm.F (l - 1)) with hsdef
  have hdB := deltaB_bounds Pm l (Pm.F (l - 1)) (by linarith [h.L4000])
  have hhs := hR.hs0
  have hkK := h.k_K j
  have hlk := h.logk j
  have hMf : Mf Pm / 2 + 1.01 = 0.51 * Pm.hstar + 8.01 := by unfold Mf; ring
  have hsh : s ≤ Pm.hstar := by
    have : (s : ℝ) ≤ Pm.hstar := by linarith
    exact_mod_cast this
  have hpj : (0 : ℝ) < Pm.c.p j := by have := h.p_pos j; linarith
  have heps0 : 0 < Pm.eps := lt_of_lt_of_le h.e0 h.eps0
  have hn : (0 : ℝ) < Pm.c.n := by exact_mod_cast h.n1
  have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast h2
    linarith
  have hδ'0 : 0 < δ' := lt_of_lt_of_le (by positivity) hinv.2.1
  have hβpos : 0 < Pm.betaB l δ' := by unfold PX.betaB; positivity
  obtain ⟨huv, hvle⟩ := hU.u_fiber I j hj h2 hIn
  rw [← hl] at hvle
  refine ⟨by rw [hs]; exact hs2, ?_, ?_, ?_, ?_, ?_, ?_, huv, by rw [hβ]; exact hβpos, ?_, ?_, ?_⟩
  · rw [hs]; linarith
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
  · rw [hz, hs]
  · rw [hδl]; linarith [hdB.1, show (0 : ℝ) < 10 / (16 * Pm.L) by positivity]
  · rw [hδl]; exact hdB.2
  · rw [hβ]
    unfold PX.betaB
    rw [div_le_iff₀ hn]
    have hln : (l : ℝ) - 1 ≤ Pm.c.n := by
      have : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hIn
      linarith
    have : Pm.eps * ((l : ℝ) - 1) * δ' ≤ Pm.eps * Pm.c.n * (1 / 8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hln heps0.le) hinv.2.2 hδ'0.le (by positivity)
    nlinarith
  · rw [hs, hβ]
    exact h.back_v j I hj h2 hb
  · rw [hβ]
    have := h.betaU_back l h2 hIn δ' hinv.2.1
    have hUu : (Pm.U : ℝ) ≤ Pm.u (I.erase j) := by
      exact_mod_cast hU.u_ge _ (by rw [card_erase_of_mem hj]; omega)
    calc (Pm.c.k j : ℝ) ≤ Pm.K := hkK.2
      _ ≤ Pm.betaB l δ' * Pm.U := this
      _ ≤ Pm.betaB l δ' * Pm.u (I.erase j) := mul_le_mul_of_nonneg_left hUu hβpos.le

end Fib

end PrimesXAux
end X
end SpherePack
