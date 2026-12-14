import SpherePack.PrimesXAuxFacts
import SpherePack.PrimesXAuxPrime
import SpherePack.PrimesXAuxGreedy

/-!
# Existence of good parameters (§2.1, (6), (19) of the proof with explicit constants)

The primes of a window `[L, L + w]` in `[X, 16X]`, sorted, the longest prefix with
`∑ k_j L_j ≤ T - 10 D`, and the greedy decomposition of `d`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

/-- the empty configuration -/
def c0 : Config where
  n := 0
  p := fun j => j.elim0
  prime := fun j => j.elim0
  odd := fun j => j.elim0
  inj := fun a _ _ => a.elim0
  k := fun j => j.elim0
  one_le_k := fun j => j.elim0

/-- the configuration of the first `n` primes of an injective enumeration -/
def cfg (m : ℕ) (e : Fin m → ℕ) (he : Function.Injective e) (hp : ∀ i, (e i).Prime)
    (hodd : ∀ i, e i ≠ 2) (κ : Fin m → ℕ) (hκ : ∀ i, 1 ≤ κ i) (n : ℕ) (hn : n ≤ m) : Config where
  n := n
  p := fun j => e (Fin.castLE hn j)
  prime := fun j => hp _
  odd := fun j => hodd _
  inj := fun _ _ h => Fin.castLE_injective hn (he h)
  k := fun j => κ (Fin.castLE hn j)
  one_le_k := fun j => hκ _

/-- the layers do not depend on the decomposition fields -/
lemma layer_with (Pm : PX) (R : ℕ → ℕ) (R0 Rm1 : ℕ) :
    (⟨Pm.c, Pm.T, Pm.L, Pm.eps, Pm.CX, R, R0, Rm1⟩ : PX).layer = Pm.layer := by
  funext l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | l + 2 =>
      have h := ih (l + 1) (by omega)
      simp only [PX.layer] at h ⊢
      rw [h]
      rfl

lemma u_with (Pm : PX) (R : ℕ → ℕ) (R0 Rm1 : ℕ) :
    (⟨Pm.c, Pm.T, Pm.L, Pm.eps, Pm.CX, R, R0, Rm1⟩ : PX).u = Pm.u := by
  funext I
  unfold PX.u PX.F
  rw [layer_with]
  rfl

lemma Cb_with (Pm : PX) (R : ℕ → ℕ) (R0 Rm1 : ℕ) (b : ℕ) (hb : b ≤ Pm.c.n) :
    (⟨Pm.c, Pm.T, Pm.L, Pm.eps, Pm.CX, R, R0, Rm1⟩ : PX).Cb b hb = Pm.Cb b hb := by
  unfold PX.Cb PX.multPre
  rw [u_with]

set_option maxHeartbeats 1000000 in
theorem exists_good (eps : ℝ) (he0 : 0 < eps) (he1 : eps ≤ 1 / 16) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ Pm : PX, Pm.eps = eps ∧ Pm.CX = 1 ∧ Pm.Good d := by
  classical
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp
    (eventually_HBig (Real.log 1 + Real.log (1 / eps) + 20) 0 0)
  set H₁ := max H₀ 10 with hH₁
  refine ⟨⌈Real.exp (Real.exp H₁)⌉₊ + 1, ?_⟩
  intro d hd
  have hd1 : Real.exp (Real.exp H₁) ≤ d := by
    have := Nat.le_ceil (Real.exp (Real.exp H₁))
    have : (⌈Real.exp (Real.exp H₁)⌉₊ : ℝ) ≤ d := by
      exact_mod_cast (by omega : ⌈Real.exp (Real.exp H₁)⌉₊ ≤ d)
    linarith
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (Real.exp_pos _) hd1
  set T := Real.log d with hT
  have hTge : Real.exp H₁ ≤ T := by rw [hT, Real.le_log_iff_exp_le hd0]; exact hd1
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTge
  have hHge : H₁ ≤ Real.log T := by rw [Real.le_log_iff_exp_le hT0]; exact hTge
  have hT1 : 1 < T := by
    have : Real.exp 0 < Real.exp H₁ := Real.exp_lt_exp.mpr (by rw [hH₁]; linarith [le_max_right H₀ 10])
    rw [Real.exp_zero] at this; linarith
  have hHB := hH₀ (Real.log T) (le_trans (le_max_left _ _) hHge)
  -- the preliminary parameters
  set Xw0 : ℝ := 1 * T ^ ((2 : ℝ) / 3) * (Real.log T) ^ ((1 : ℝ) / 3) * Real.log (Real.log T) with hXw0
  set Pre : PX := ⟨c0, T, Real.log Xw0, eps, 1, fun _ => 0, 0, 0⟩ with hPre
  have hPreX : Pre.Xw = Xw0 := rfl
  have hB0 : Base Pre 1 eps 0 0 :=
    { T1 := hT1, CX1 := le_rfl, CX2 := le_rfl, e0 := he0, eps0 := le_rfl, eps1 := he1,
      Lw1 := by
        show Real.log Pre.Xw - Pre.w ≤ Real.log Xw0
        rw [hPreX]
        have : 0 < Pre.w := by
          show 0 < 1 / Real.log (Real.log T); have := hHB.logH1; positivity
        linarith
      Lw2 := by
        show Real.log Xw0 ≤ Real.log 16 + Real.log Pre.Xw
        rw [hPreX]; have := Real.log_nonneg (show (1 : ℝ) ≤ 16 by norm_num); linarith
      H := hHB }
  -- the window
  obtain ⟨L, Q, hL1, hL2, hQ, hQsum⟩ := prime_window Pre.Xw Pre.w hB0.Xw_big hB0.w0
  set Pm₀ : PX := ⟨c0, T, L, eps, 1, fun _ => 0, 0, 0⟩ with hPm₀
  have hB : Base Pm₀ 1 eps 0 0 :=
    { T1 := hT1, CX1 := le_rfl, CX2 := le_rfl, e0 := he0, eps0 := le_rfl, eps1 := he1,
      Lw1 := by
        show Real.log Pre.Xw - Pre.w ≤ L
        linarith [hB0.w0]
      Lw2 := by
        show L ≤ Real.log 16 + Real.log Pre.Xw
        linarith
      H := hHB }
  have hXeq : Pm₀.Xw = Pre.Xw := rfl
  have hweq : Pm₀.w = Pre.w := rfl
  -- enumeration of the window
  set m := Q.card with hm
  set e : Fin m → ℕ := fun i => Q.orderEmbOfFin rfl i with he
  have he_mem : ∀ i, e i ∈ Q := fun i => Q.orderEmbOfFin_mem rfl i
  have he_inj : Function.Injective e := (Q.orderEmbOfFin rfl).injective
  have hXbig := hB.Xw_big
  have heQ : ∀ i, (e i).Prime ∧ Pm₀.Xw ≤ e i ∧ (e i : ℝ) ≤ 16 * Pm₀.Xw ∧ Pm₀.L ≤ Real.log (e i) ∧
      Real.log (e i) ≤ Pm₀.L + Pm₀.w := fun i => hQ (e i) (he_mem i)
  have hodd : ∀ i, e i ≠ 2 := by
    intro i h2
    have := (heQ i).2.1
    rw [h2] at this
    push_cast at this
    linarith
  set κ : Fin m → ℕ := fun i => Pm₀.Dh * ⌊Pm₀.D / Real.log (e i) / Pm₀.Dh⌋₊ with hκdef
  have hκ : ∀ i, 1 ≤ κ i ∧ Pm₀.D - Pm₀.E / 2 ≤ (κ i : ℝ) * Real.log (e i) ∧
      (κ i : ℝ) * Real.log (e i) ≤ Pm₀.D :=
    fun i => hB.kgen (Real.log (e i)) (heQ i).2.2.2.1 (heQ i).2.2.2.2
  set D := Pm₀.D with hD
  have hD0 : 0 < D := by rw [hD, hB.D_eq]; have := hB.K_pos; have := hB.L0; positivity
  have hE := hB.E_le
  have hTD := hB.T_ge_D
  -- the partial sums
  set g : ℕ → ℝ := fun i => if h : i < m then (κ ⟨i, h⟩ : ℝ) * Real.log (e ⟨i, h⟩) else 0 with hg
  have hgle : ∀ i, g i ≤ D := by
    intro i; simp only [hg]; split_ifs with h
    · exact (hκ ⟨i, h⟩).2.2
    · exact hD0.le
  have hgsum : ∑ i ∈ range m, g i = ∑ i : Fin m, (κ i : ℝ) * Real.log (e i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [hg, dif_pos i.2]
  have hSm : T - 10 * D < ∑ i ∈ range m, g i := by
    rw [hgsum]
    have hlow : (m : ℝ) * (D - Pm₀.E / 2) ≤ ∑ i : Fin m, (κ i : ℝ) * Real.log (e i) := by
      have := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) => (hκ i).2.1)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    -- `m ℓ₁ ≥ ∑ log q`
    set ℓ₁ := Real.log (16 * Pm₀.Xw) with hℓ₁
    have hX0 := hB.Xw_pos
    have hlq : ∑ q ∈ Q, Real.log q ≤ m * ℓ₁ := by
      have : ∑ q ∈ Q, Real.log q ≤ ∑ _q ∈ Q, ℓ₁ := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hp, hq1, hq2, -, -⟩ := hQ q hq
        exact Real.log_le_log (by linarith) (by rw [hXeq]; exact hq2)
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    set N : ℝ := (⌊Real.log 16 / Pm₀.w⌋₊ : ℝ) + 1 with hN
    have hN0 : 0 < N := by positivity
    have hsel := hB.select
    rw [← hN, ← hℓ₁] at hsel
    have hQs : 9 * Pm₀.Xw ≤ N * (m * ℓ₁) := by
      rw [hN, hweq, hXeq]
      calc 9 * Pre.Xw ≤ ((⌊Real.log 16 / Pre.w⌋₊ : ℝ) + 1) * ∑ q ∈ Q, Real.log q := hQsum
        _ ≤ _ := mul_le_mul_of_nonneg_left hlq (by positivity)
    have hℓ0 : 0 < ℓ₁ := Real.log_pos (by linarith)
    have hTm : T < 8 / 9 * D * m := by
      have h1 : T * (N * ℓ₁) < 8 / 9 * D * (N * (m * ℓ₁)) := by
        calc T * (N * ℓ₁) < 8 * D * Pm₀.Xw := hsel
          _ ≤ 8 / 9 * D * (N * (m * ℓ₁)) := by nlinarith
      have hNl : 0 < N * ℓ₁ := by positivity
      have e2 : 8 / 9 * D * (N * (m * ℓ₁)) = (8 / 9 * D * m) * (N * ℓ₁) := by ring
      rw [e2] at h1
      exact lt_of_mul_lt_mul_right h1 hNl.le
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  -- the prefix
  have hm1 : 1 ≤ m := by
    by_contra h0
    push Not at h0
    have : m = 0 := by omega
    rw [this, range_zero, sum_empty] at hSm
    linarith
  have hex : ∃ t, t + 1 ≤ m ∧ T - 10 * D < ∑ i ∈ range (t + 1), g i :=
    ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hm1]; exact hSm⟩
  set n := Nat.find hex with hn
  obtain ⟨hnm, hnS⟩ := Nat.find_spec hex
  rw [← hn] at hnm hnS
  have hg0 : g 0 ≤ D := hgle 0
  have hn1 : 1 ≤ n := by
    by_contra h0
    push Not at h0
    have h0' : n = 0 := by omega
    rw [h0', zero_add, sum_range_one] at hnS
    linarith
  have hS2 : ∑ i ∈ range n, g i ≤ T - 10 * D := by
    have hmin := Nat.find_min hex (show n - 1 < n by omega)
    rw [Nat.sub_add_cancel hn1] at hmin
    push Not at hmin
    exact hmin (by omega)
  have hS1 : T - 11 * D ≤ ∑ i ∈ range n, g i := by
    rw [sum_range_succ] at hnS
    have := hgle n
    linarith
  -- the configuration
  have hnm' : n ≤ m := by omega
  have hprime : ∀ i, (e i).Prime := fun i => (heQ i).1
  set c := cfg m e he_inj hprime hodd κ (fun i => (hκ i).1) n hnm' with hc
  set Pm₁ : PX := ⟨c, T, L, eps, 1, fun _ => 0, 0, 0⟩ with hPm₁
  have hsumc : ∑ j : Fin Pm₁.c.n, (Pm₁.c.k j : ℝ) * Pm₁.Lj j = ∑ i ∈ range n, g i := by
    show ∑ j : Fin n, (κ (Fin.castLE hnm' j) : ℝ) * Real.log (e (Fin.castLE hnm' j)) = _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    have hj : j.val < m := lt_of_lt_of_le j.2 hnm'
    simp only [hg, dif_pos hj]
    rfl
  have hInp : Inp Pm₁ 1 eps 0 0 :=
    { T1 := hT1, CX1 := le_rfl, CX2 := le_rfl, e0 := he0, eps0 := le_rfl, eps1 := he1,
      Lw1 := hB.Lw1, Lw2 := hB.Lw2, H := hHB, n1 := hn1,
      pw := fun j => (heQ (Fin.castLE hnm' j)).2,
      kf := fun j => rfl,
      sum1 := by rw [hsumc]; exact hS1
      sum2 := by rw [hsumc]; exact hS2 }
  have hU := hInp.regU
  have hR := hInp.reg
  -- the greedy decomposition
  set U := Pm₁.U with hUdef
  set C : ℕ → ℕ := fun b => if h : b ≤ n then Pm₁.Cb b h else 1 with hC
  have hCb : ∀ b (h : b ≤ n), C b = Pm₁.Cb b h := fun b h => by simp only [hC, dif_pos h]
  have hU1 : 1 ≤ U := hU.U1
  have hCpos : ∀ b, 1 ≤ b → b ≤ n → 0 < C b := by
    intro b _ hb
    rw [hCb b hb]
    have h1 := hU.Cs_ge b
    rw [← Cb_eq Pm₁ b hb] at h1
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU1
    exact_mod_cast (show (0 : ℝ) < Pm₁.Cb b hb by linarith)
  set Qd := Real.exp Pm₁.D with hQd
  have hQ1 : 1 ≤ Qd := Real.one_le_exp (by rw [hInp.D_eq]; have := hInp.K_pos; have := hInp.L0; positivity)
  have hσ : (Pm₁.c.n : ℝ) ^ 2 * Real.exp (-Pm₁.D) ≤ 1 := by
    have h3 := hU.nD
    have hn1R : (1 : ℝ) ≤ Pm₁.c.n := by exact_mod_cast hn1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have : (Pm₁.c.n : ℝ) ^ 2 ≤ (Pm₁.c.n : ℝ) ^ 3 := pow_le_pow_right₀ hn1R (by norm_num)
    linarith
  have hAQ : ∀ j, Pm₁.Aj j ≤ Qd - 1 := by
    intro j; have := hU.pk j; unfold PX.Aj; linarith
  have hrat : ∀ b, b < n → Cs Pm₁ (b + 1) ≤ 3 * Qd * Cs Pm₁ b := by
    intro b hb
    have h1 := hU.Cs_succ_le b hb
    have hA := hAQ ⟨b, hb⟩
    have hA0 : 0 ≤ Pm₁.Aj ⟨b, hb⟩ := le_trans zero_le_one (hU.A1 _)
    have hC0 : 0 ≤ Cs Pm₁ b := le_trans (by positivity) (hU.Cs_ge b)
    have hσ0 : 0 ≤ (Pm₁.c.n : ℝ) ^ 2 * Real.exp (-Pm₁.D) := by positivity
    have : Pm₁.Aj ⟨b, hb⟩ * (1 + (Pm₁.c.n : ℝ) ^ 2 * Real.exp (-Pm₁.D)) + 1 ≤ 3 * Qd := by nlinarith
    calc Cs Pm₁ (b + 1) ≤ Cs Pm₁ b * (Pm₁.Aj ⟨b, hb⟩ * (1 + (Pm₁.c.n : ℝ) ^ 2 *
          Real.exp (-Pm₁.D)) + 1) := h1
      _ ≤ Cs Pm₁ b * (3 * Qd) := mul_le_mul_of_nonneg_left this hC0
      _ = 3 * Qd * Cs Pm₁ b := by ring
  have hρ : ∀ b, 1 ≤ b → b < n → (C (b + 1) : ℝ) ≤ 3 * Qd * C b := by
    intro b _ hb
    rw [hCb (b + 1) hb, hCb b hb.le]
    have e1 := Cb_eq Pm₁ (b + 1) hb
    have e2 := Cb_eq Pm₁ b hb.le
    rw [e1, e2]
    exact hrat b hb
  have hρ' : (C 1 : ℝ) ≤ 2 * Qd * U := by
    rw [hCb 1 hn1]
    have e1 := Cb_eq Pm₁ 1 hn1
    rw [e1]
    have h1 := hU.Cs_succ_le 0 hn1
    rw [Cs_zero] at h1
    have hA := hAQ ⟨0, hn1⟩
    have hA0 : 0 ≤ Pm₁.Aj ⟨0, hn1⟩ := le_trans zero_le_one (hU.A1 _)
    have hσ0 : 0 ≤ (Pm₁.c.n : ℝ) ^ 2 * Real.exp (-Pm₁.D) := by positivity
    have : Pm₁.Aj ⟨0, hn1⟩ * (1 + (Pm₁.c.n : ℝ) ^ 2 * Real.exp (-Pm₁.D)) + 1 ≤ 2 * Qd := by
      nlinarith
    have hU0 : (0 : ℝ) ≤ Pm₁.U := by positivity
    calc Cs Pm₁ (0 + 1) ≤ Pm₁.U * (Pm₁.Aj ⟨0, hn1⟩ * (1 + (Pm₁.c.n : ℝ) ^ 2 *
          Real.exp (-Pm₁.D)) + 1) := h1
      _ ≤ Pm₁.U * (2 * Qd) := mul_le_mul_of_nonneg_left this hU0
      _ = 2 * Qd * U := by ring
  have hrest := greedy_rest_le C U d n (3 * Qd) (2 * Qd) hn1 hU1 hCpos hρ hρ'
  let Pm : PX := ⟨Pm₁.c, Pm₁.T, Pm₁.L, Pm₁.eps, Pm₁.CX, fun b => gR C d n b, grem C d n n / U,
    grem C d n n % U⟩
  have hCbPm : ∀ b (h : b ≤ n), Pm.Cb b h = Pm₁.Cb b h := fun b h => Cb_with Pm₁ _ _ _ b h
  refine ⟨Pm, rfl, rfl, ?_⟩
  refine ⟨rfl, le_rfl, he0, he1, hn1, hInp.pw, hInp.kf, hInp.sum1, hInp.sum2, ?_, ?_, ?_⟩
  · -- the decomposition of `d`
    have htot := greedy_total C U d n
    show d = (∑ b ∈ (Finset.Icc 1 n).attach, gR C d n b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) +
      grem C d n n / U * U + grem C d n n % U
    have e1 : ∑ b ∈ (Finset.Icc 1 n).attach, gR C d n b * Pm.Cb b (Finset.mem_Icc.mp b.2).2 =
        ∑ b ∈ Finset.Icc 1 n, gR C d n b * C b := by
      rw [← Finset.sum_attach (Finset.Icc 1 n) (fun b => gR C d n b * C b)]
      apply sum_congr rfl
      intro b _
      rw [hCbPm, ← hCb]
    rw [e1]
    exact htot
  · show gR C d n n = d / Pm.Cb n le_rfl
    rw [gR_top, hCbPm, ← hCb]
  · show ((∑ b ∈ Finset.Ico 1 n, gR C d n b : ℕ) : ℝ) + ((grem C d n n / U : ℕ) : ℝ) +
        ((grem C d n n % U : ℕ) : ℝ) ≤ 4 * n * Qd + U
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hQ0 : 0 ≤ Qd := by linarith
    nlinarith

end PrimesXAux
end X
end SpherePack
