import SpherePack.PrimesX6Aux13

/-!
# The remaining estimates of §8: the dimension `C_n`, the floor in `u_{[n]}`, and the small terms
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX} {d : ℕ} {eps₀ CXmax : ℝ}

/-- `l (log n + 1) ≤ F_l L` for `2 ≤ l ≤ n` -/
lemma PFacts.F_lower_log (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax)
    (hr : Pm.RecHyp) :
    ∀ l, 2 ≤ l → l ≤ Pm.c.n → (l : ℝ) * (Real.log Pm.c.n + 1) ≤ Pm.F l * Pm.L := by
  intro l hl hln
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hlogn := hp.logn_le hHB hg.hn
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hg.hn
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  -- Lemma 7.3: `F̄_l ≥ (√π/2) K/√l`
  have hFb := hr.Fbar_lower l hl hln
  unfold PX.Fbar at hFb
  have hFl : √π / 2 * Pm.K * √(l : ℝ) ≤ Pm.F l := by
    have hsl0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 hlpos
    have h1 : √π / 2 * Pm.K / √(l : ℝ) * l ≤ Pm.F l / l * l := mul_le_mul_of_nonneg_right hFb hlpos.le
    have h2 : Pm.F l / l * l = Pm.F l := div_mul_cancel₀ _ hlpos.ne'
    have h3 : √π / 2 * Pm.K / √(l : ℝ) * l = √π / 2 * Pm.K * √(l : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hsl0.ne', mul_assoc (√π / 2 * Pm.K),
        Real.mul_self_sqrt hlpos.le]
    linarith
  have hln' : (l : ℝ) ≤ Pm.c.n := by exact_mod_cast hln
  have hsl : √(l : ℝ) ≤ √(Pm.c.n : ℝ) := Real.sqrt_le_sqrt hln'
  have hsl0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 hlpos
  have hsn : √(Pm.c.n : ℝ) ≤ 0.27 * Pm.K := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hpi : (1.7 : ℝ) ≤ √π := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; have := Real.pi_gt_three; nlinarith
  have hlog0 : 0 ≤ Real.log Pm.c.n := Real.log_nonneg hn1
  -- `√n (log n + 1) ≤ (√π/2) K L`
  have key : √(Pm.c.n : ℝ) * (Real.log Pm.c.n + 1) ≤ √π / 2 * Pm.K * Pm.L := by
    calc √(Pm.c.n : ℝ) * (Real.log Pm.c.n + 1) ≤ (0.27 * Pm.K) * (Pm.L + 1) :=
          mul_le_mul hsn (by linarith) (by linarith) (by positivity)
      _ ≤ (0.27 * Pm.K) * (1.1 * Pm.L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ ≤ (1.7 / 2) * Pm.K * Pm.L := by nlinarith
      _ ≤ √π / 2 * Pm.K * Pm.L := by gcongr
  have hsq : (l : ℝ) = √(l : ℝ) * √(l : ℝ) := (Real.mul_self_sqrt hlpos.le).symm
  calc (l : ℝ) * (Real.log Pm.c.n + 1) = √(l : ℝ) * (√(l : ℝ) * (Real.log Pm.c.n + 1)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hlpos.le]
    _ ≤ √(l : ℝ) * (√(Pm.c.n : ℝ) * (Real.log Pm.c.n + 1)) := by gcongr
    _ ≤ √(l : ℝ) * (√π / 2 * Pm.K * Pm.L) := by gcongr
    _ = (√π / 2 * Pm.K * √(l : ℝ)) * Pm.L := by ring
    _ ≤ Pm.F l * Pm.L := by gcongr

/-- `∏ A_j' ≤ M ≤ e^{T - 10D}` and `log ∏ A_j' ≥ T - 11 D - n log 2` -/
lemma prodA_bounds (hg : GoodFacts Pm d) :
    ∏ j, Pm.Aj j ≤ Real.exp (Pm.T - 10 * Pm.D) ∧
      Pm.T - 11 * Pm.D - Pm.c.n * Real.log 2 ≤ Real.log (∏ j, Pm.Aj j) := by
  have hM := log_M Pm
  have hpos : ∀ j, 0 < Pm.Aj j := fun j => lt_of_lt_of_le zero_lt_one (Aj_ge_one Pm j)
  have hMpos : (0 : ℝ) < Pm.c.M := by
    unfold Config.M; push_cast
    apply prod_pos; intro j _; have := (Pm.c.prime j).pos; positivity
  constructor
  · have h1 : ∏ j, Pm.Aj j ≤ (Pm.c.M : ℝ) := by
      unfold Config.M; push_cast
      apply Finset.prod_le_prod₀ (fun j _ => (hpos j).le)
      intro j _; unfold PX.Aj; linarith
    have h2 : (Pm.c.M : ℝ) ≤ Real.exp (Pm.T - 10 * Pm.D) := by
      rw [← Real.exp_log hMpos]; apply Real.exp_le_exp.2; rw [hM]; exact hg.hsum2
    linarith
  · rw [Real.log_prod (fun j _ => (hpos j).ne')]
    have : ∀ j ∈ (univ : Finset (Fin Pm.c.n)), (Pm.c.k j : ℝ) * Pm.Lj j - Real.log 2 ≤
        Real.log (Pm.Aj j) := by
      intro j _
      have hp3 : (3 : ℝ) ≤ Pm.c.p j := by
        have h3 : 3 ≤ Pm.c.p j := by
          rcases Nat.lt_or_ge (Pm.c.p j) 3 with h | h
          · exfalso; have := (Pm.c.prime j).two_le; exact Pm.c.odd j (by omega)
          · exact h
        exact_mod_cast h3
      have hpk : (2 : ℝ) ≤ (Pm.c.p j : ℝ) ^ (Pm.c.k j) := by
        calc (2 : ℝ) ≤ (Pm.c.p j : ℝ) ^ 1 := by rw [pow_one]; linarith
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (Pm.c.one_le_k j)
      have hA : (Pm.c.p j : ℝ) ^ (Pm.c.k j) / 2 ≤ Pm.Aj j := by unfold PX.Aj; linarith
      have := Real.log_le_log (by positivity) hA
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
      unfold PX.Lj; push_cast at this ⊢; linarith
    have h1 := sum_le_sum this
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [hg.hsum1]

/-- `F_n ≤ K²` -/
lemma PFacts.Fn_le (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax)
    (hr : Pm.RecHyp) (heps₀ : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) : Pm.F Pm.c.n ≤ Pm.K ^ 2 := by
  have hN := hp.numHyp hg hHB hr heps₀ heps
  have hF := hN.F_n_final
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  obtain ⟨hl0, hl1⟩ := hp.lam_range hHB
  have hn0 : (0 : ℝ) ≤ Pm.c.n := Nat.cast_nonneg _
  have h2l : (0 : ℝ) < 2 - Pm.lam := by linarith
  have hQ7 := hHB.hQ7
  have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hlH : 0 ≤ Real.log Pm.H := by linarith [hHB.hF.hl1]
  have hlog4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have hCF : 100000 + 16 * Real.log (4 / eps₀) ≤ 2 * Pm.H := by
    rw [show (4 : ℝ) / eps₀ = 4 * (1 / eps₀) by ring, Real.log_mul (by norm_num) (by positivity)]
    have := hp.hH
    linarith
  have h1 : (3 + Pm.lam) * Pm.c.n ≤ 0.24 * Pm.K ^ 2 := by nlinarith
  have h2 : π * Pm.K ^ 2 / (16 * (2 - Pm.lam)) ≤ 0.12 * Pm.K ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_lt_d2
    have : 0 ≤ Pm.K ^ 2 := sq_nonneg _
    nlinarith
  have h3 : (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n / Pm.L ≤ 0.22 * Pm.K ^ 2 := by
    rw [div_le_iff₀ hLpos]
    have hLge := hp.hLge
    calc (100000 + 16 * Real.log (4 / eps₀)) * Pm.c.n ≤ (2 * Pm.H) * Pm.c.n := by gcongr
      _ ≤ (3 * Pm.L) * Pm.c.n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ 3 * Pm.L * (0.0707 * Pm.K ^ 2) := by gcongr
      _ ≤ 0.22 * Pm.K ^ 2 * Pm.L := by nlinarith [sq_nonneg Pm.K]
  linarith

/-- `e^{-F_n L} ∏ A_j' ≥ 2` -/
lemma PFacts.floor_arg (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax)
    (hr : Pm.RecHyp) (heps₀ : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) :
    2 ≤ Real.exp (-Pm.F Pm.c.n * Pm.L) * ∏ j, Pm.Aj j := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hFn := hp.Fn_le hg hHB hr heps₀ heps
  obtain ⟨-, hlogA⟩ := prodA_bounds hg
  have hApos : 0 < ∏ j, Pm.Aj j := prod_pos fun j _ => lt_of_lt_of_le zero_lt_one (Aj_ge_one Pm j)
  have hLH := hp.hLle
  have hK2 : Pm.K ^ 2 ≤ 6.25 * Real.exp (2 * Pm.H / 3) := by
    have := pow_le_pow_left₀ hKpos.le hp.hK2 2
    have e : (2.5 * Real.exp (Pm.H / 3)) ^ 2 = 6.25 * Real.exp (2 * Pm.H / 3) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have hD : Pm.D ≤ 2.5 * Real.exp (Pm.H / 3) * Pm.H :=
    mul_le_mul hp.hK2 hLH hLpos.le (by positivity)
  have hFL : Pm.F Pm.c.n * Pm.L ≤ 6.25 * Real.exp (2 * Pm.H / 3) * Pm.H := by
    have hF0 : 0 ≤ Pm.F Pm.c.n := le_trans hKpos.le (hr.F_pos _ hg.hn le_rfl)
    calc Pm.F Pm.c.n * Pm.L ≤ Pm.K ^ 2 * Pm.H := mul_le_mul hFn hLH hLpos.le (sq_nonneg _)
      _ ≤ 6.25 * Real.exp (2 * Pm.H / 3) * Pm.H := by gcongr
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hQ8 := hHB.hQ8
  have hCF0 : 0 ≤ CF eps₀ := by
    unfold CF; have : 0 ≤ Real.log (4 / eps₀) := by
      apply Real.log_nonneg; rw [le_div_iff₀ heps₀]
      have := heps; have := hg.heps1; linarith
    linarith
  have he1 : 38.25 * Pm.H + 2 ≤ Real.exp (Pm.H / 3) := by nlinarith
  have hee : Real.exp (Pm.H / 3) * Real.exp (2 * Pm.H / 3) = Real.exp Pm.H := by
    rw [← Real.exp_add]; ring_nf
  have he23 : Real.exp (Pm.H / 3) ≤ Real.exp (2 * Pm.H / 3) := Real.exp_le_exp.2 (by linarith)
  have he0 : 1 ≤ Real.exp (Pm.H / 3) := Real.one_le_exp (by linarith)
  -- the exponent
  have key : 1 ≤ -Pm.F Pm.c.n * Pm.L + Real.log (∏ j, Pm.Aj j) := by
    have hT := hp.hTH
    have : Pm.T - 11 * Pm.D - Pm.c.n * Real.log 2 - Pm.F Pm.c.n * Pm.L ≥ 1 := by
      have h1 : (Pm.c.n : ℝ) * Real.log 2 ≤ Real.exp (2 * Pm.H / 3) := by
        have : (Pm.c.n : ℝ) * Real.log 2 ≤ Pm.c.n * 1 := by
          apply mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        linarith
      have h2 : Real.exp Pm.H ≥ (38.25 * Pm.H + 2) * Real.exp (2 * Pm.H / 3) := by
        rw [← hee]; exact mul_le_mul_of_nonneg_right he1 (by positivity)
      have h3 : 11 * Pm.D ≤ 27.5 * Pm.H * Real.exp (2 * Pm.H / 3) := by
        have : 11 * Pm.D ≤ 27.5 * Real.exp (Pm.H / 3) * Pm.H := by linarith
        nlinarith
      have h4 : (1 : ℝ) ≤ Real.exp (2 * Pm.H / 3) := by linarith
      rw [hT]
      nlinarith
    linarith
  have hex := Real.add_one_le_exp (-Pm.F Pm.c.n * Pm.L + Real.log (∏ j, Pm.Aj j))
  rw [Real.exp_add, Real.exp_log hApos] at hex
  linarith

/-- `2 C_n ≤ d` -/
lemma PFacts.Cn_le (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax)
    (hr : Pm.RecHyp) (heps₀ : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) :
    0 < (Pm.Cb Pm.c.n le_rfl : ℝ) ∧ 2 * (Pm.Cb Pm.c.n le_rfl : ℝ) ≤ d ∧
      (Pm.Cb Pm.c.n le_rfl : ℝ) ≤ Pm.U * (∏ j, Pm.Aj j) * (2 * Pm.c.n + 4) := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hg.hn
  have hF0 : ∀ l, l ≤ Pm.c.n → 0 ≤ Pm.F l := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hlp
    · subst h0; simp [PX.F, PX.layer]
    · exact le_trans hKpos.le (hr.F_pos l hlp hl)
  have hCb := Cb_le Pm hF0 hLpos.le
  have hsw := sum_wt_le Pm hg.hn (hp.F_lower_log hg hHB hr)
  have hU0 : (0 : ℝ) ≤ Pm.U := Nat.cast_nonneg _
  have hA0 : 0 ≤ ∏ j, Pm.Aj j := prod_nonneg fun j _ => le_trans zero_le_one (Aj_ge_one Pm j)
  have hCn : (Pm.Cb Pm.c.n le_rfl : ℝ) ≤ Pm.U * (∏ j, Pm.Aj j) * (2 * Pm.c.n + 4) := by
    calc (Pm.Cb Pm.c.n le_rfl : ℝ) ≤ Pm.U * (∏ j, Pm.Aj j) * ∑ T : Finset (Fin Pm.c.n), wt Pm T.card := hCb
      _ ≤ Pm.U * (∏ j, Pm.Aj j) * (2 * Pm.c.n + 4) := by gcongr
  have hT0 := hp.hT0
  have hUpos : 0 < Pm.U := by
    unfold PX.U
    exact Nat.mul_pos (Nat.ceil_pos.2 (by positivity)) (lcmUpTo_pos _)
  -- positivity of `C_n`, through the all-trivial index
  have hn2 : 2 ≤ Pm.c.n := by have := (hp.bstar_range hHB); omega
  have hfl := hp.floor_arg hg hHB hr heps₀ heps
  have hCpos : 0 < Pm.Cb Pm.c.n le_rfl := by
    unfold PX.Cb Config.dS
    apply Finset.sum_pos' (fun i _ => Nat.zero_le _)
    refine ⟨(Pm.c.pre Pm.c.n le_rfl).allTriv, mem_univ _, ?_⟩
    have htf : Pm.c.trivFull Pm.c.n le_rfl (Pm.c.pre Pm.c.n le_rfl).allTriv = univ := by
      ext j
      constructor
      · intro _; exact mem_univ _
      · intro _
        unfold Config.trivFull
        refine Finset.mem_map.2 ⟨j, ?_, rfl⟩
        simp [Config.trivSet, Config.allTriv]
        exact Finset.mem_univ _
    apply Nat.mul_pos
    · unfold Config.adim; simp [Config.allTriv]
    · unfold PX.multPre
      rw [htf, u_univ Pm hn2]
      apply Nat.mul_pos hUpos
      apply Nat.floor_pos.2
      linarith
  refine ⟨by exact_mod_cast hCpos, ?_, hCn⟩
  -- `2 C_n ≤ d`
  have hdpos : (0 : ℝ) < d := by
    have : (0 : ℝ) < Real.log d := by rw [← hg.hT]; exact hT0
    by_contra hc; push_neg at hc
    have : Real.log (d : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith
  have hd : (d : ℝ) = Real.exp Pm.T := by rw [hg.hT, Real.exp_log hdpos]
  obtain ⟨hA1, -⟩ := prodA_bounds hg
  have hU : (Pm.U : ℝ) ≤ 2 * Real.exp (8 * Pm.H) * Real.exp (4 * Pm.E) * Real.exp (6 * (Pm.K + 1)) := by
    unfold PX.U
    push_cast
    have hx1 : 1 ≤ Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) := by
      have : 1 ≤ Pm.T ^ (8 : ℕ) := one_le_pow₀ (by rw [hp.hTH]; exact Real.one_le_exp (by linarith))
      have : 1 ≤ Real.exp (4 * Pm.E) := Real.one_le_exp (by linarith [hp.hE0])
      nlinarith
    have hc : (⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ : ℝ) ≤ 2 * (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E) by positivity)
      linarith
    have hT8 : Pm.T ^ (8 : ℕ) = Real.exp (8 * Pm.H) := by rw [hp.hTH, ← Real.exp_nat_mul]; norm_num
    have hlcm : (lcmUpTo ⌈Pm.K⌉₊ : ℝ) ≤ Real.exp (6 * (Pm.K + 1)) := by
      have hpos : (0 : ℝ) < lcmUpTo ⌈Pm.K⌉₊ := by exact_mod_cast lcmUpTo_pos _
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.2
      have := log_lcmUpTo_le ⌈Pm.K⌉₊
      have := Nat.ceil_lt_add_one hKpos.le
      linarith
    calc (⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ : ℝ) * (lcmUpTo ⌈Pm.K⌉₊ : ℝ)
        ≤ (2 * (Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E))) * Real.exp (6 * (Pm.K + 1)) := by
          gcongr
      _ = 2 * Real.exp (8 * Pm.H) * Real.exp (4 * Pm.E) * Real.exp (6 * (Pm.K + 1)) := by
          rw [hT8]; ring
  have h2n : 2 * (Pm.c.n : ℝ) + 4 ≤ 6 * Real.exp Pm.H := by
    have : Real.exp (2 * Pm.H / 3) ≤ Real.exp Pm.H := Real.exp_le_exp.2 (by linarith)
    have : 1 ≤ Real.exp Pm.H := Real.one_le_exp (by linarith)
    linarith
  have hD10 : 9 * Pm.H + 4 * Pm.E + 6 * Pm.K + 6 + 4 ≤ 10 * Pm.D := by
    unfold PX.D
    have h1 := mul_le_mul_of_nonneg_left (show (10 : ℝ) ≤ Pm.L by linarith) hKpos.le
    have hE0 := hp.hE0
    have hHpos' : 0 ≤ Pm.H := by linarith
    linarith
  have hlog24 : Real.log 24 ≤ 4 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (24 : ℝ) ≤ Real.exp 4 := by
      rw [e]
      calc (24 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := by gcongr
    exact (Real.log_le_iff_le_exp (by norm_num)).2 h4
  calc 2 * (Pm.Cb Pm.c.n le_rfl : ℝ) ≤ 2 * (Pm.U * (∏ j, Pm.Aj j) * (2 * Pm.c.n + 4)) := by gcongr
    _ ≤ 2 * ((2 * Real.exp (8 * Pm.H) * Real.exp (4 * Pm.E) * Real.exp (6 * (Pm.K + 1))) *
          Real.exp (Pm.T - 10 * Pm.D) * (6 * Real.exp Pm.H)) := by
        have hA0' : 0 ≤ ∏ j, Pm.Aj j := prod_nonneg fun j _ => le_trans zero_le_one (Aj_ge_one Pm j)
        gcongr
    _ = 24 * Real.exp (Pm.T + (9 * Pm.H + 4 * Pm.E + 6 * Pm.K + 6 - 10 * Pm.D)) := by
        rw [show (24 : ℝ) * Real.exp (Pm.T + (9 * Pm.H + 4 * Pm.E + 6 * Pm.K + 6 - 10 * Pm.D)) =
          24 * (Real.exp (8 * Pm.H) * Real.exp (4 * Pm.E) * Real.exp (6 * (Pm.K + 1)) *
            Real.exp (Pm.T - 10 * Pm.D) * Real.exp Pm.H) by
          simp only [← Real.exp_add]; congr 1; ring_nf]
        ring
    _ ≤ Real.exp (Real.log 24) * Real.exp (Pm.T + (9 * Pm.H + 4 * Pm.E + 6 * Pm.K + 6 - 10 * Pm.D)) := by
        rw [Real.exp_log (by norm_num)]
    _ = Real.exp (Pm.T + (Real.log 24 + 9 * Pm.H + 4 * Pm.E + 6 * Pm.K + 6 - 10 * Pm.D)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp Pm.T := by apply Real.exp_le_exp.2; linarith
    _ = d := hd.symm

/-- `11 D + 4H ≤ T^{2/3} H^{1/3}/H` -/
lemma PFacts.small (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    11 * Pm.D + 4 * Pm.H ≤ Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) / Pm.H := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hD : Pm.D ≤ 2.5 * Real.exp (Pm.H / 3) * Pm.H :=
    mul_le_mul hp.hK2 hp.hLle hLpos.le (by positivity)
  have hT23 : Pm.T ^ ((2 : ℝ) / 3) = Real.exp (Pm.H / 3) * Real.exp (Pm.H / 3) := by
    rw [hp.hTH, ← Real.exp_mul, ← Real.exp_add]; ring_nf
  have hH13 : 1 ≤ Pm.H ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith [hp.hH]) (by norm_num)
  have he1 : 1 ≤ Real.exp (Pm.H / 3) := Real.one_le_exp (by linarith)
  have hQ9 := hHB.hQ9
  have h1 : 11 * Pm.D + 4 * Pm.H ≤ 32 * Pm.H * Real.exp (Pm.H / 3) := by nlinarith
  have h2 : 32 * Pm.H * Real.exp (Pm.H / 3) ≤ Real.exp (Pm.H / 3) * Real.exp (Pm.H / 3) / Pm.H := by
    rw [le_div_iff₀ hHpos]
    have : 32 * Pm.H * Real.exp (Pm.H / 3) * Pm.H = (32 * Pm.H ^ 2) * Real.exp (Pm.H / 3) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hQ9 (by positivity)
  have h3 : Real.exp (Pm.H / 3) * Real.exp (Pm.H / 3) / Pm.H ≤
      Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) / Pm.H := by
    rw [hT23]
    apply div_le_div_of_nonneg_right _ hHpos.le
    have : 0 ≤ Real.exp (Pm.H / 3) * Real.exp (Pm.H / 3) := by positivity
    nlinarith
  linarith

end PXc
end PrimesX6Aux
end X
end SpherePack
