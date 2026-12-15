import SpherePack.LatX
import SpherePack.PrimesXAuxFacts
import SpherePack.PrimesXAuxExist

/-!
# Parameters exist, their consequences, and the final count (Lemma 7.1, §7.1, (7.9), proof of Lemma 8.2,
§8)

* existence: primes in `[X, 16X]` with logarithms in a window `[L, L + w]` (via `D_{2m}/D_m ∣ C(2m,m) ∣ D_{2m}`), the
  longest prefix with (7.1), the greedy decomposition of the proof of Lemma 8.2;
* consequences: dimension count, `r_i ≥ 2`, `M ≤ d`, the hypotheses of `SPX.lemma3` for every fibre `(j, I)`
  ((7.1), (7.6), (7.9), (7.10) and the bounds on `g`);
* §8 is in `PrimesX6.lean`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace PX

theorem good_exists : ∃ CX₀ : ℝ, ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 16 → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∃ Pm : PX, Pm.eps = eps ∧ Pm.CX = CX₀ ∧ Pm.Good d :=
  ⟨1, fun eps he0 he1 => PrimesXAux.exists_good eps he0 he1⟩

theorem good_facts : ∀ (p₀ k₀ : ℕ) (β₀ eps₀ CXmax : ℝ), 0 < β₀ → 0 < eps₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ Pm : PX, Pm.Good d → eps₀ ≤ Pm.eps → Pm.eps ≤ 8 * β₀ → Pm.CX ≤ CXmax →
    finrank ℝ (Pm.c.V Pm.mult) = d ∧ (∀ i, 2 ≤ Pm.mult i) ∧ (∀ I, 1 ≤ Pm.u I) ∧
    (Pm.c.M : ℝ) ≤ d ∧
    (∀ j, p₀ ≤ Pm.c.p j ∧ 16 ≤ Pm.c.k j ∧ (Pm.c.k j : ℝ) ≤ (Pm.c.p j : ℝ) ^ ((2 : ℝ) / 3)) ∧
    0 < Pm.L ∧ (∀ j, Pm.L ≤ Real.log (Pm.c.p j)) ∧ (∀ j, Real.log (Pm.c.p j) ≤ 2 * Pm.L) ∧
    (∀ j, k₀ ≤ Pm.c.k j) ∧
    (∀ (j : Fin Pm.c.n) (I : Finset (Fin Pm.c.n)), j ∈ I →
      let u := Pm.u (I.erase j)
      let v := Pm.u I
      let fp := Pm.fpar j I
      let β := Pm.beta I.card
      let p := Pm.c.p j
      let k := Pm.c.k j
      (fp.l = 1 → v = u ∧ fp.δ = 1 / 8 ∧ fp.z * fp.L ≤ (k + 1 / 4) * Real.log p) ∧
      (2 ≤ fp.l → fp.front = true → 2 ≤ fp.s ∧ 2 * fp.s ≤ k ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 8 ∧
        fp.z * fp.L ≤ 2 * fp.s * Real.log p - fp.δ * fp.L ∧ fp.δ * fp.L ≤ Real.log p / 4 ∧ u ≤ v ∧
        0 < β ∧ β ≤ 1 ∧ (k : ℝ) * ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ ≤ 2 * β * u) ∧
      (2 ≤ fp.l → fp.front = false → 2 ≤ fp.s ∧ (fp.s : ℝ) ≤ Real.log k / 10 ∧ fp.s ∣ k ∧ k ∣ v ∧
        fp.z = 2 * fp.s - fp.δ ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 16 ∧ u ≤ v ∧ 0 < β ∧ β ≤ β₀ ∧
        (v : ℝ) ≤ β * u * (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ∧ (k : ℝ) ≤ β * u)) := by
  intro p₀ k₀ β₀ eps₀ CXmax hβ₀ he₀
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp
    (PrimesXAux.eventually_HBig (Real.log CXmax + Real.log (1 / eps₀) + 20) p₀ k₀)
  set H₁ := max H₀ 10 with hH₁
  refine ⟨⌈Real.exp (Real.exp H₁)⌉₊ + 1, ?_⟩
  intro d hd Pm hG he hβ hCX
  obtain ⟨hT, hCX1, heps0, heps1, hn1, hpw, hkf, hs1, hs2, hdec, hRn, hRest⟩ := hG
  have hd1 : Real.exp (Real.exp H₁) ≤ d := by
    have := Nat.le_ceil (Real.exp (Real.exp H₁))
    have : (⌈Real.exp (Real.exp H₁)⌉₊ : ℝ) ≤ d := by exact_mod_cast (by omega : ⌈Real.exp (Real.exp H₁)⌉₊ ≤ d)
    linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (Real.exp_pos _) hd1
  have hTge : Real.exp H₁ ≤ Pm.T := by
    rw [hT, Real.le_log_iff_exp_le hd0]; exact hd1
  have hT0 : 0 < Pm.T := lt_of_lt_of_le (Real.exp_pos _) hTge
  have hHge : H₁ ≤ Pm.H := by
    unfold PX.H; rw [Real.le_log_iff_exp_le hT0]; exact hTge
  have hT1 : 1 < Pm.T := by
    have : Real.exp 0 < Real.exp H₁ := Real.exp_lt_exp.mpr (by rw [hH₁]; linarith [le_max_right H₀ 10])
    rw [Real.exp_zero] at this; linarith
  have hXw : 0 < Pm.Xw := by
    have hH0 : 0 < Pm.H := by
      have := hH₀ Pm.H (le_trans (le_max_left _ _) hHge); linarith [this.big]
    have hlH : 0 < Real.log Pm.H := by
      have := hH₀ Pm.H (le_trans (le_max_left _ _) hHge); linarith [this.logH1]
    unfold PX.Xw; have : 0 < Pm.CX := by linarith
    positivity
  have hLw1 : Real.log Pm.Xw - Pm.w ≤ Pm.L := by
    obtain ⟨hp1, -, -, hL2⟩ := hpw ⟨0, hn1⟩
    have := Real.log_le_log hXw hp1
    show Real.log Pm.Xw - Pm.w ≤ Pm.L
    unfold PX.Lj at hL2; linarith
  have hLw2 : Pm.L ≤ Real.log 16 + Real.log Pm.Xw := by
    obtain ⟨hp1, hp2, hL1, -⟩ := hpw ⟨0, hn1⟩
    have hpos : (0 : ℝ) < Pm.c.p ⟨0, hn1⟩ := lt_of_lt_of_le hXw hp1
    have := Real.log_le_log hpos hp2
    rw [Real.log_mul (by norm_num) hXw.ne'] at this
    unfold PX.Lj at hL1; linarith
  have h : PrimesXAux.Inp Pm CXmax eps₀ p₀ k₀ :=
    { T1 := hT1, CX1 := hCX1, CX2 := hCX, e0 := he₀, eps0 := he, eps1 := heps1, n1 := hn1,
      Lw1 := hLw1, Lw2 := hLw2, pw := hpw, kf := hkf, sum1 := hs1, sum2 := hs2,
      H := hH₀ Pm.H (le_trans (le_max_left _ _) hHge) }
  have hU := h.regU
  have hdT : (d : ℝ) = Real.exp Pm.T := by rw [hT, Real.exp_log hd0]
  -- M ≤ d e^{-10D}
  have hM : (Pm.c.M : ℝ) ≤ d * Real.exp (-(10 * Pm.D)) := by
    have e1 : (Pm.c.M : ℝ) = Real.exp (∑ j, (Pm.c.k j : ℝ) * Pm.Lj j) := by
      unfold Config.M
      push_cast
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => h.pk_eq j
    rw [e1, hdT, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hD0 : 0 ≤ Pm.D := by rw [h.D_eq]; have := h.K_pos; have := h.L0; positivity
  have hMd : (Pm.c.M : ℝ) ≤ d := by
    refine le_trans hM ?_
    have : Real.exp (-(10 * Pm.D)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  -- R_n ≥ 2
  have hCpos : 0 < Pm.Cb Pm.c.n le_rfl := by
    have h1 := hU.Cs_ge Pm.c.n
    rw [← PrimesXAux.Cb_eq Pm Pm.c.n le_rfl] at h1
    have : (1 : ℝ) ≤ Pm.U := by exact_mod_cast hU.U1
    exact_mod_cast (show (0 : ℝ) < Pm.Cb Pm.c.n le_rfl by linarith)
  have hRn2 : 2 ≤ Pm.R Pm.c.n := by
    rw [hRn, Nat.le_div_iff_mul_le hCpos]
    have hC := hU.Cn_le
    rw [← PrimesXAux.Cb_eq Pm Pm.c.n le_rfl] at hC
    have hUu := h.U_up
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hU0 : (0 : ℝ) ≤ Pm.U := by positivity
    have hM0 : (0 : ℝ) ≤ Pm.c.M := by positivity
    have : (2 * Pm.Cb Pm.c.n le_rfl : ℝ) ≤ d := by
      calc (2 * Pm.Cb Pm.c.n le_rfl : ℝ) ≤ 2 * (Real.exp 1 * Pm.U * Pm.c.M) := by linarith
        _ ≤ 2 * (3 * Pm.U * (d * Real.exp (-(10 * Pm.D)))) := by
            have := mul_le_mul he3 (le_refl (Pm.U : ℝ)) hU0 (by norm_num)
            have h2 := mul_le_mul this hM hM0 (by positivity)
            linarith
        _ = 6 * Pm.U * Real.exp (-(10 * Pm.D)) * d := by ring
        _ ≤ Real.exp (10 * Pm.D) * Real.exp (-(10 * Pm.D)) * d := by
            apply mul_le_mul_of_nonneg_right _ hd0.le
            exact mul_le_mul_of_nonneg_right hUu (Real.exp_pos _).le
        _ = d := by rw [← Real.exp_add]; simp
    have : 2 * Pm.Cb Pm.c.n le_rfl ≤ d := by exact_mod_cast this
    omega
  refine ⟨?_, ?_, ?_, hMd, ?_, h.L0, fun j => (hpw j).2.2.1, fun j => h.logp_le j, ?_, ?_⟩
  · rw [PrimesXAux.finrank_eq, ← hdec]
  · intro i
    have h1 := PrimesXAux.mult_ge Pm hn1 i
    have h2 := hU.u_pos (Pm.c.trivSet i) (by simpa using Finset.card_le_univ (Pm.c.trivSet i))
    nlinarith
  · intro I
    exact hU.u_pos I (by simpa using Finset.card_le_univ I)
  · intro j
    refine ⟨?_, ?_, h.k_le_p j⟩
    · have := h.p0_le j; exact_mod_cast this
    · have := h.k0_le j
      have : (16 : ℝ) ≤ Pm.c.k j := by have : (0 : ℝ) ≤ k₀ := by positivity
                                       linarith
      exact_mod_cast this
  · intro j
    have := h.k0_le j
    have : (k₀ : ℝ) ≤ Pm.c.k j := by linarith
    exact_mod_cast this
  · intro j I hj
    dsimp only
    have hl : (Pm.fpar j I).l = I.card := rfl
    have hs : (Pm.fpar j I).s = Pm.s I.card j := rfl
    have hδ : (Pm.fpar j I).δ = Pm.delta I.card := rfl
    have hz : (Pm.fpar j I).z = Pm.z I.card j := rfl
    have hL : (Pm.fpar j I).L = Pm.L := rfl
    have hfr : (Pm.fpar j I).front = decide (I.card ≤ Pm.bstar) := rfl
    rw [hl, hs, hδ, hz, hL, hfr]
    refine ⟨fun hl1 => h.fib_one j I hj hl1, fun h2 hf => ?_, fun h2 hf => ?_⟩
    · exact h.fib_front j I hj h2 (of_decide_eq_true hf)
    · have hb : Pm.bstar < I.card := by
        have := of_decide_eq_false hf
        omega
      exact h.fib_back hβ j I hj h2 hb

end PX
end X
end SpherePack
