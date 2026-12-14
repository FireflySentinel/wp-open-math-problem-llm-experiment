import SpherePack.Params
import SpherePack.PrimesCore
import SpherePack.PrimesExist

/-!
# Existence of the parameters and the final count (§2.1, §4.2, end of §5 of the proof)

* existence: `X ≤ P ≤ X(log X)²` with more than `2k²` primes in `[P, P(1+1/k)]` (central binomial coefficient
  lower bound for the number of primes), the longest prefix with (6), `s_l`, `g_l`, `U` by (7), (8), and the
  greedy decomposition (19);
* consequences used elsewhere (dimension count, `r_i ≥ 2`, `M ≤ d`, the hypotheses of `SP.lemma3`), and
* `r₀² M ≥ d³ exp(-C₁ T^{2/3} (log T)^{1/3})` (`r₀ ≥ R_n u_n`, `log(C/u_n) = O(nL)`, `n ~ k²`).
-/

open Module Real
noncomputable section
namespace SpherePack

namespace PrimesAux

lemma log_u (Ly : Layers) (hU : 1 ≤ Ly.U) (hg : ∀ l, 1 ≤ Ly.g l) (l : ℕ) :
    Real.log (Ly.u l) = Real.log Ly.U + ∑ h ∈ Finset.Icc 1 l, Real.log (Ly.g h) := by
  unfold Layers.u; push_cast
  have hU0 : (0 : ℝ) < Ly.U := by exact_mod_cast hU
  have hg0 : ∀ h, (0 : ℝ) < Ly.g h := fun h => by exact_mod_cast hg h
  rw [Real.log_mul hU0.ne' (Finset.prod_pos (fun h _ => hg0 h)).ne',
    Real.log_prod (fun h _ => (hg0 h).ne')]

lemma Sig_eq_Icc (k n : ℕ) : (Sig k n : ℝ) = ∑ h ∈ Finset.Icc 1 n, (sSeq k h : ℝ) := by
  induction n with
  | zero => simp [Sig]
  | succ n ih =>
    rw [Sig_succ, Finset.sum_Icc_succ_top (by omega)]; push_cast; rw [ih]

lemma Apre_ge_one (c : Config) (P : ℝ) (hP : 2 ≤ P) (hp : ∀ j, P ≤ c.p j) (b : ℕ) (hb : b ≤ c.n) :
    1 ≤ Apre c b hb := by
  unfold Apre
  apply Finset.one_le_prod₀
  intro j _
  have h1 : (2 : ℝ) ≤ c.p (Fin.castLE hb j) := le_trans hP (hp _)
  have h2 : (2 : ℝ) ≤ ((c.p (Fin.castLE hb j)) : ℝ) ^ c.k := by
    calc (2 : ℝ) ≤ c.p (Fin.castLE hb j) := h1
      _ = ((c.p (Fin.castLE hb j)) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c.one_le_k
  linarith

end PrimesAux

namespace Params

open PrimesAux in
set_option maxHeartbeats 4000000 in
theorem good_exists : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ Pm : Params, Pm.Good d := by
  classical
  obtain ⟨T₀, hT₀16, hasym⟩ := asym
  refine ⟨⌈Real.exp T₀⌉₊ + 1, fun d hd => ?_⟩
  have hdR : Real.exp T₀ < d := by
    have h1 := Nat.le_ceil (Real.exp T₀)
    have h2 : ((⌈Real.exp T₀⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2; linarith
  have hd0 : (0 : ℝ) < d := lt_trans (Real.exp_pos _) hdR
  set T := Real.log d with hTdef
  have hTT₀ : T₀ ≤ T := by
    rw [hTdef, ← Real.log_exp T₀]; exact (Real.log_lt_log (Real.exp_pos _) hdR).le
  obtain ⟨hlogT, hℓ, hx3, hx40, hxT, hℓ64, hℓ2, h2T, hdense, hTx, hT9⟩ := hasym T hTT₀
  set x := (T / Real.log (T ^ 400)) ^ ((1 : ℝ) / 3) with hxdef
  set k := 2 * ⌊x / 2⌋₊ with hkdef
  obtain ⟨hkx, hxk, hk16, hkev⟩ := k_facts x hx40
  have hT16 : 16 ≤ T := le_trans hT₀16 hTT₀
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hkT : (k : ℝ) ≤ T := by linarith
  have hmT : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le hT0.le
  have hm : 32 * (k : ℝ) * (⌊T⌋₊ : ℕ) * Real.log (T ^ 400) < T ^ 400 := by
    have h1 : 32 * (k : ℝ) * (⌊T⌋₊ : ℕ) ≤ 32 * T * T :=
      mul_le_mul (by linarith) hmT (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.log (T ^ 400))
    linarith
  have hk1 : 1 ≤ k := by omega
  obtain ⟨P, Q, hXP, hPX, hQ, hQcard⟩ :=
    exists_dense_interval (T ^ 400) k ⌊T⌋₊ hk1 hℓ64 hℓ2 (by linarith) hm
  -- sorting the primes
  set N := Q.card with hNdef
  set f := Q.orderEmbOfFin rfl with hfdef
  have hfQ : ∀ j, f j ∈ Q := fun j => Finset.orderEmbOfFin_mem Q rfl j
  have hNT : T < N := by
    have h1 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hQcard
    have h2 := Nat.lt_floor_add_one T
    push_cast at h1; linarith
  set L := Real.log P with hLdef
  have hT3 : T ^ 3 ≤ T ^ 400 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT2 : 40 ≤ T ^ 2 := by nlinarith only [hT16]
  have h40T3 : 40 * T ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; nlinarith only [hT2, hT0]
  have hP0 : 0 < P := by linarith
  have hL1 : 400 * Real.log T ≤ L := by rw [← hℓ]; exact Real.log_le_log (by positivity) hXP
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkL : 1 ≤ (k : ℝ) * L := by
    have : (400 : ℝ) ≤ L := by linarith
    nlinarith only [hk1R, this]
  have hk0 : (0 : ℝ) < k := by linarith
  have hfP : ∀ j, P ≤ f j ∧ (f j : ℝ) ≤ P * (1 + 1 / k) := fun j => ⟨(hQ _ (hfQ j)).2.1, (hQ _ (hfQ j)).2.2⟩
  have hFb : ∀ j, (k : ℝ) * L ≤ k * Real.log (f j) ∧ (k : ℝ) * Real.log (f j) ≤ k * L + 1 := by
    intro j
    obtain ⟨h1, h2⟩ := hfP j
    constructor
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h1) hk0.le
    · have h3 := Real.log_le_log (by linarith) h2
      rw [Real.log_mul hP0.ne' (by positivity)] at h3
      have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / k by positivity)
      have : (k : ℝ) * Real.log (f j) ≤ k * (L + 1 / k) := mul_le_mul_of_nonneg_left (by linarith) hk0.le
      have e : (k : ℝ) * (L + 1 / k) = k * L + 1 := by field_simp
      linarith
  -- partial sums
  set F : ℕ → ℝ := fun j => if h : j < N then (k : ℝ) * Real.log (f ⟨j, h⟩) else 0 with hFdef
  set S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, F j with hSdef
  have hSsucc : ∀ m, S (m + 1) = S m + F m := fun m => by simp only [hSdef, Finset.sum_range_succ]
  have hSge : ∀ m, m ≤ N → (m : ℝ) * (k * L) ≤ S m := by
    intro m
    induction m with
    | zero => intro _; simp [hSdef]
    | succ m ih =>
      intro hm
      rw [hSsucc]
      have h1 := ih (by omega)
      have h2 : (k : ℝ) * L ≤ F m := by
        simp only [hFdef, dif_pos (show m < N by omega)]; exact (hFb _).1
      push_cast; linarith
  set n := Nat.findGreatest (fun m => S m ≤ T - 10 * k * L) N with hndef
  have hnN : n ≤ N := Nat.findGreatest_le N
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hkLT : 11 * ((k : ℝ) * L) + 1 ≤ T := by
    have hL2 : L ≤ 800 * Real.log T := by
      have h1 := Real.log_le_log hP0 hPX
      have hℓpos : 0 < Real.log (T ^ 400) := by rw [hℓ]; linarith
      have hT400 : T ^ 400 ≠ 0 := (pow_pos hT0 400).ne'
      rw [Real.log_mul hT400 (pow_pos hℓpos 2).ne', hℓ, Real.log_pow] at h1
      have h2 := log_le_half (400 * Real.log T) (by linarith)
      push_cast at h1
      linarith
    have hx0 : 0 < x := by linarith
    have h3 : x ^ 3 * Real.log (T ^ 400) = T := by
      have hℓpos : 0 < Real.log (T ^ 400) := by rw [hℓ]; linarith
      rw [hx3]; field_simp
    have h4 : (k : ℝ) * L ≤ x * (800 * Real.log T) := mul_le_mul hkx hL2 (by linarith) (by linarith)
    have h5 : x * (800 * Real.log T) * x ^ 2 = 2 * T := by
      calc x * (800 * Real.log T) * x ^ 2 = 2 * (x ^ 3 * (400 * Real.log T)) := by ring
        _ = 2 * T := by rw [← hℓ, h3]
    have hx2 : 1600 ≤ x ^ 2 := by nlinarith only [hx40]
    have h6 : x * (800 * Real.log T) * 1600 ≤ 2 * T := by
      rw [← h5]; apply mul_le_mul_of_nonneg_left hx2; positivity
    nlinarith only [h4, h6, hT16]
  have hS1 : S 1 ≤ T - 10 * k * L := by
    have : S 1 = F 0 := by simp [hSdef]
    rw [this]
    simp only [hFdef, dif_pos (show 0 < N by omega)]
    have := (hFb ⟨0, by omega⟩).2
    linarith
  have hn1 : 1 ≤ n := Nat.le_findGreatest (P := fun m => S m ≤ T - 10 * k * L) hN1 hS1
  have hSn : S n ≤ T - 10 * k * L :=
    Nat.findGreatest_spec (P := fun m => S m ≤ T - 10 * k * L) hN1 hS1
  have hnlt : n < N := by
    rcases lt_or_eq_of_le hnN with h | h
    · exact h
    · exfalso
      have h1 := hSge N le_rfl
      rw [← h] at h1
      rw [h] at hSn
      have h2 : (N : ℝ) * (k * L) ≥ N := by nlinarith only [hkL, (by positivity : (0 : ℝ) ≤ N)]
      have h3 : 0 ≤ 10 * (k : ℝ) * L := by nlinarith only [hkL]
      rw [h] at h1
      linarith
  have hSn12 : T - 12 * k * L ≤ S n := by
    have h1 : ¬ S (n + 1) ≤ T - 10 * k * L :=
      Nat.findGreatest_is_greatest (P := fun m => S m ≤ T - 10 * k * L) (Nat.lt_succ_self n) hnlt
    rw [hSsucc] at h1
    have h2 : F n ≤ k * L + 1 := by simp only [hFdef, dif_pos hnlt]; exact (hFb _).2
    nlinarith only [h1, h2, hkL]
  -- the configuration
  let c : Config :=
    { n := n
      p := fun j => f (Fin.castLE hnN j)
      prime := fun j => (hQ _ (hfQ _)).1
      odd := fun j => by
        have h1 : (16 : ℝ) ≤ f (Fin.castLE hnN j) := by
          have := (hfP (Fin.castLE hnN j)).1; linarith
        have h2 : 16 ≤ f (Fin.castLE hnN j) := by exact_mod_cast h1
        omega
      inj := fun a b h => Fin.castLE_injective hnN (f.injective h)
      k := k
      one_le_k := hk1 }
  have hsumS : ∑ j, (c.k : ℝ) * Real.log (c.p j) = S n := by
    simp only [hSdef]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    simp only [hFdef, dif_pos (lt_of_lt_of_le j.2 hnN)]
    rfl
  let Ly : Layers :=
    { U := ⌈T ^ (8 : ℕ)⌉₊
      g := fun l => if l ≤ 1 then 1 else ⌊P ^ ((k : ℝ) - sSeq k l) / T ^ (4 : ℕ)⌋₊
      s := sSeq k }
  have hcp : ∀ j, P ≤ c.p j ∧ (c.p j : ℝ) ≤ P * (1 + 1 / c.k) := fun j => hfP _
  have hsum1 : ∑ j, (c.k : ℝ) * Real.log (c.p j) ≤ T - 10 * c.k * Real.log P := by
    rw [hsumS]; exact hSn
  have hsum2 : T - 12 * c.k * Real.log P ≤ ∑ j, (c.k : ℝ) * Real.log (c.p j) := by
    rw [hsumS]; exact hSn12
  have hs : ∀ l, Ly.s l = sSeq c.k l := fun l => rfl
  have hg1 : Ly.g 1 = 1 := by simp [Ly]
  have hgl : ∀ l, 2 ≤ l → Ly.g l = ⌊P ^ ((c.k : ℝ) - Ly.s l) / T ^ (4 : ℕ)⌋₊ := by
    intro l hl; simp only [Ly, if_neg (show ¬ l ≤ 1 by omega)]; rfl
  obtain ⟨_, _, _, _, _, _, _, hnT, _, hP2, hr, hδ, _, hgb⟩ :=
    core T x P c Ly hT16 hlogT hℓ hx3 hx40 hxT rfl hXP hPX hcp hsum1 hs hg1 hgl
  have hk2 : 2 ≤ c.k := by show 2 ≤ k; omega
  have hpP : ∀ j, P ≤ c.p j := fun j => (hcp j).1
  have hgP : ∀ l, 2 ≤ l → (Ly.g l : ℝ) ≤ P ^ (c.k - 2) := fun l hl => (hgb l hl).1
  have hU1 : 1 ≤ Ly.U := by
    show 1 ≤ ⌈T ^ (8 : ℕ)⌉₊
    rw [Nat.one_le_ceil_iff]; positivity
  have hU1R : (1 : ℝ) ≤ Ly.U := by exact_mod_cast hU1
  -- prefix dimensions
  set C : ℕ → ℕ := fun b => if hb : b ≤ n then (c.pre b hb).dimL Ly else 1 with hCdef
  have hCb : ∀ b (hb : b ≤ n), C b = (c.pre b hb).dimL Ly := fun b hb => by simp only [hCdef, dif_pos hb]
  have hClow : ∀ b (hb : b ≤ n), (Ly.U : ℝ) * Apre c b hb ≤ C b := by
    intro b hb; rw [hCb b hb]; exact (Cb_bounds c Ly P hP2 hk2 hpP hg1 hgP hr b hb).1
  have hCpos : ∀ b, b ≤ n → 0 < C b := by
    intro b hb
    have h1 := hClow b hb
    have h2 := Apre_ge_one c P hP2 hpP b hb
    have : (0 : ℝ) < C b := by nlinarith only [h1, h2, hU1R]
    exact_mod_cast this
  have hCsucc : ∀ b (hb : b + 1 ≤ n), (C (b + 1) : ℝ) ≤ 3 * P ^ k * (Ly.U * Apre c b (Nat.le_of_succ_le hb)) := by
    intro b hb
    rw [hCb (b + 1) hb]
    exact Cb_succ_le c Ly P hP2 hk2 hpP (fun j => (hcp j).2) hg1 hgP hr hδ b hb
  have hPk0 : (0 : ℝ) ≤ P ^ k := by positivity
  have hRb : ∀ b ∈ Finset.Ico 1 n, (gR C d n b : ℝ) ≤ 3 * P ^ k := by
    intro b hb
    obtain ⟨hb1, hbn⟩ := Finset.mem_Ico.1 hb
    have h1 := gR_mul_lt C d n b hbn (hCpos (b + 1) (by omega))
    have h1R : (gR C d n b : ℝ) * C b < C (b + 1) := by exact_mod_cast h1
    have h2 := hCsucc b (by omega)
    have h3 := hClow b hbn.le
    have hCb0 : (0 : ℝ) < C b := by exact_mod_cast hCpos b hbn.le
    by_contra hc
    have hc' : 3 * P ^ k < (gR C d n b : ℝ) := lt_of_not_ge hc
    have : 3 * P ^ k * C b < (gR C d n b : ℝ) * C b := mul_lt_mul_of_pos_right hc' hCb0
    nlinarith only [this, h1R, h2, h3, hPk0]
  have hR0 : ((grem C d n n / Ly.U : ℕ) : ℝ) ≤ 3 * P ^ k := by
    have h1 := R0_mul_lt C Ly.U d n hn1 (hCpos 1 hn1)
    have h1R : ((grem C d n n / Ly.U : ℕ) : ℝ) * Ly.U < C 1 := by exact_mod_cast h1
    have h2 := hCsucc 0 hn1
    rw [show Apre c 0 (by omega) = 1 from Apre_zero c] at h2
    have hU0 : (0 : ℝ) < Ly.U := by linarith
    by_contra hc
    have hc' : 3 * P ^ k < ((grem C d n n / Ly.U : ℕ) : ℝ) := lt_of_not_ge hc
    have : 3 * P ^ k * Ly.U < ((grem C d n n / Ly.U : ℕ) : ℝ) * Ly.U := mul_lt_mul_of_pos_right hc' hU0
    nlinarith only [this, h1R, h2]
  have hRm1 : ((grem C d n n % Ly.U : ℕ) : ℝ) ≤ Ly.U := by
    have := Nat.mod_lt (grem C d n n) (show 0 < Ly.U by omega)
    exact_mod_cast this.le
  -- the parameters
  refine ⟨⟨c, T, P, Ly, gR C d n, grem C d n n / Ly.U, grem C d n n % Ly.U⟩, ?_⟩
  refine ⟨rfl, rfl, hXP, hPX, hn1, hcp, hsum1, hsum2, hs, rfl, by simp [Ly], hg1, hgl, ?_, ?_, ?_⟩
  · -- (19)
    have h := greedy_total C Ly.U d n
    have hconv : ∑ b ∈ (Finset.Icc 1 n).attach, gR C d n b * (c.pre b (Finset.mem_Icc.mp b.2).2).dimL Ly =
        ∑ b ∈ Finset.Icc 1 n, gR C d n b * C b := by
      rw [← Finset.sum_attach (Finset.Icc 1 n) (fun b => gR C d n b * C b)]
      apply Finset.sum_congr rfl; intro b _
      rw [hCb b (Finset.mem_Icc.mp b.2).2]
    show d = ∑ b ∈ (Finset.Icc 1 n).attach, gR C d n b * (c.pre b (Finset.mem_Icc.mp b.2).2).dimL Ly +
      grem C d n n / Ly.U * Ly.U + grem C d n n % Ly.U
    rw [hconv]; exact h
  · show gR C d n n = d / (c.pre n le_rfl).dimL Ly
    unfold gR; rw [Nat.sub_self, ← hCb n le_rfl]; rfl
  · show ((∑ b ∈ Finset.Ico 1 n, gR C d n b : ℕ) : ℝ) + ((grem C d n n / Ly.U : ℕ) : ℝ) +
      ((grem C d n n % Ly.U : ℕ) : ℝ) ≤ 4 * n * P ^ k + Ly.U
    push_cast
    have h1 : ∑ b ∈ Finset.Ico 1 n, (gR C d n b : ℝ) ≤ ∑ _b ∈ Finset.Ico 1 n, 3 * P ^ k :=
      Finset.sum_le_sum hRb
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have h2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1]; simp
    rw [h2] at h1
    push_cast at hR0 hRm1
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith only [h1, hR0, hRm1, hPk0, hn1R]

open PrimesAux in
set_option maxHeartbeats 4000000 in
theorem good_facts : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p₀ : ℕ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ Pm : Params, Pm.Good d →
    finrank ℝ (Pm.c.V Pm.mult) = d ∧ (∀ i, 2 ≤ Pm.mult i) ∧ (∀ l, 1 ≤ Pm.Ly.g l) ∧ 1 ≤ Pm.Ly.U ∧
    (Pm.c.M : ℝ) ≤ d ∧ 16 ≤ Pm.c.k ∧
    (∀ j, p₀ ≤ Pm.c.p j ∧ (Pm.c.k : ℝ) ≤ (Pm.c.p j : ℝ) ^ ((1 : ℝ) / 10)) ∧
    Pm.Ly.s 1 = Pm.c.k ∧
    (∀ l, 2 ≤ l → l ≤ Pm.c.n → 2 ≤ Pm.Ly.s l ∧ 2 * Pm.Ly.s l ≤ Pm.c.k ∧
      ∀ j, (⌈(Pm.Ly.u (l - 1) * Pm.Ly.g l : ℝ) / (Pm.c.p j : ℝ) ^ (Pm.c.k - Pm.Ly.s l)⌉₊ : ℝ) ≤
        Pm.Ly.u (l - 1)) ∧
    (d : ℝ) ^ 3 * Real.exp (-C₁ * Pm.T ^ ((2 : ℝ) / 3) * Real.log Pm.T ^ ((1 : ℝ) / 3)) ≤
      (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
  obtain ⟨T₀, hT₀16, hasym⟩ := asym
  refine ⟨500, by norm_num, fun p₀ => ⟨⌈Real.exp (max T₀ p₀)⌉₊ + 1, fun d hd Pm hG => ?_⟩⟩
  obtain ⟨hT, hk, hXP, hPX, hn1, hp, hs1, hs2, hs, hU, hg0, hg1, hgl, hdec, hRn, hRb⟩ := hG
  -- d and T
  have hdR : Real.exp (max T₀ p₀) < d := by
    have h1 := Nat.le_ceil (Real.exp (max T₀ p₀))
    have h2 : ((⌈Real.exp (max T₀ p₀)⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2; linarith
  have hd0 : (0 : ℝ) < d := lt_trans (Real.exp_pos _) hdR
  have hTmax : max T₀ p₀ < Pm.T := by
    rw [hT, ← Real.log_exp (max T₀ p₀)]; exact Real.log_lt_log (Real.exp_pos _) hdR
  have hTT₀ : T₀ ≤ Pm.T := le_trans (le_max_left _ _) hTmax.le
  have hTp₀ : (p₀ : ℝ) ≤ Pm.T := le_trans (le_max_right _ _) hTmax.le
  obtain ⟨hlogT, hℓ, hx3, hx40, hxT, hℓ64, hℓ2, h2T, hdense, hTx, hT9⟩ := hasym Pm.T hTT₀
  have hXdef : Pm.X = Pm.T ^ 400 := rfl
  rw [hXdef] at hk hXP hPX
  have hT16 : 16 ≤ Pm.T := le_trans hT₀16 hTT₀
  obtain ⟨hk16, hkx, hxk, hkev, hL1, hL2, hnkL, hnT, h40T, hP2, hr, hδ, hsb, hgb⟩ :=
    core Pm.T _ Pm.P Pm.c Pm.Ly hT16 hlogT hℓ hx3 hx40 hxT hk hXP hPX hp hs1 hs hg1 hgl
  set T := Pm.T with hTdef
  set x := (T / Real.log (T ^ 400)) ^ ((1 : ℝ) / 3) with hxdef
  set P := Pm.P with hPdef
  set k := Pm.c.k with hkdef
  set n := Pm.c.n with hndef
  set L := Real.log P with hLdef
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have hk2 : 2 ≤ k := by omega
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL0 : 0 < L := by linarith
  -- multiplicities
  have hgall : ∀ l, 1 ≤ Pm.Ly.g l := by
    intro l
    rcases Nat.lt_or_ge l 2 with hl | hl
    · interval_cases l
      · rw [hg0]
      · rw [hg1]
    · exact (hgb l hl).2.1
  have hU1 : 1 ≤ Pm.Ly.U := by
    rw [hU, Nat.one_le_ceil_iff]; positivity
  have hpP : ∀ j, P ≤ Pm.c.p j := fun j => (hp j).1
  have hgP : ∀ l, 2 ≤ l → (Pm.Ly.g l : ℝ) ≤ P ^ (Pm.c.k - 2) := fun l hl => (hgb l hl).1
  -- M
  have hlogM := logM_eq Pm.c
  have hM0 : (0 : ℝ) < Pm.c.M := by
    have : 0 < Pm.c.M := by
      unfold Config.M; exact Finset.prod_pos (fun j _ => pow_pos (Pm.c.prime j).pos _)
    exact_mod_cast this
  have hlogM1 : Real.log (Pm.c.M : ℝ) ≤ T - 10 * k * L := by rw [hlogM]; exact hs1
  have hlogM2 : T - 12 * k * L ≤ Real.log (Pm.c.M : ℝ) := by rw [hlogM]; exact hs2
  have hMd : (Pm.c.M : ℝ) ≤ d := by
    have h1 : Real.log (Pm.c.M : ℝ) ≤ Real.log d := by
      rw [← hT]; have : 0 ≤ 10 * (k : ℝ) * L := by positivity
      linarith
    exact (Real.log_le_log_iff hM0 hd0).1 h1
  -- C_n
  have hCb := Cb_bounds Pm.c Pm.Ly P hP2 hk2 hpP hg1 hgP hr n le_rfl
  have hApre1 := Apre_ge_one Pm.c P hP2 hpP n le_rfl
  have hApreM := Apre_le_M Pm.c
  have hU1R : (1 : ℝ) ≤ Pm.Ly.U := by exact_mod_cast hU1
  set Cn := (Pm.c.pre n le_rfl).dimL Pm.Ly with hCndef
  have hCn1 : (1 : ℝ) ≤ Cn := by nlinarith only [hCb.1, hApre1, hU1R]
  have hCnM : (Cn : ℝ) ≤ 2 * Pm.Ly.U * Pm.c.M := by
    have h1 := hCb.2
    have hδ' : 1 + 2 * (n : ℝ) / (P ^ k - 1) ≤ 2 := by linarith
    have h2 : (Pm.Ly.U : ℝ) * Apre Pm.c n le_rfl * (1 + 2 * n / (P ^ k - 1)) ≤
        Pm.Ly.U * Pm.c.M * 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hApreM (by positivity)) hδ' _ (by positivity)
      have : 0 ≤ 2 * (n : ℝ) / (P ^ k - 1) := by
        apply div_nonneg (by positivity)
        have : (1 : ℝ) ≤ P ^ k := one_le_pow₀ (by linarith)
        nlinarith only [hδ, this]
      linarith
    linarith
  -- exp(10 k L) ≥ T^9
  have hexpkL : T ^ 9 ≤ Real.exp (10 * k * L) := by
    have h1 : T ^ 9 = Real.exp (9 * Real.log T) := by
      rw [show (9 : ℝ) * Real.log T = Real.log (T ^ 9) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [h1]; apply Real.exp_le_exp.2
    have : (16 : ℝ) ≤ k := by exact_mod_cast hk16
    nlinarith only [this, hL1, hlogT]
  have hUT : (Pm.Ly.U : ℝ) ≤ T ^ 8 + 1 := by
    rw [hU]; have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ T ^ 8 by positivity); linarith
  have hMdexp : (Pm.c.M : ℝ) ≤ d * Real.exp (-(10 * k * L)) := by
    have h1 : (Pm.c.M : ℝ) = Real.exp (Real.log Pm.c.M) := (Real.exp_log hM0).symm
    have h2 : (d : ℝ) = Real.exp T := by rw [hT, Real.exp_log hd0]
    rw [h1, h2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h2Cn : 2 * Cn ≤ d := by
    have hE : Real.exp (-(10 * k * L)) * Real.exp (10 * k * L) = 1 := by
      rw [← Real.exp_add]; simp
    have hEpos : 0 < Real.exp (-(10 * k * L)) := Real.exp_pos _
    have h1 : (2 : ℝ) * Cn ≤ 4 * (T ^ 8 + 1) * (d * Real.exp (-(10 * k * L))) := by
      have : (2 : ℝ) * Cn ≤ 4 * Pm.Ly.U * Pm.c.M := by linarith
      calc (2 : ℝ) * Cn ≤ 4 * Pm.Ly.U * Pm.c.M := this
        _ ≤ 4 * (T ^ 8 + 1) * (d * Real.exp (-(10 * k * L))) := by
            apply mul_le_mul (by linarith) hMdexp (by positivity) (by positivity)
    have h2 : 4 * (T ^ 8 + 1) * (d * Real.exp (-(10 * k * L))) ≤ d := by
      have h3 : 4 * (T ^ 8 + 1) * Real.exp (-(10 * k * L)) ≤ 1 := by
        calc 4 * (T ^ 8 + 1) * Real.exp (-(10 * k * L)) ≤ Real.exp (10 * k * L) * Real.exp (-(10 * k * L)) :=
              mul_le_mul_of_nonneg_right (hT9.trans hexpkL) hEpos.le
          _ = 1 := by rw [mul_comm]; exact hE
      nlinarith only [h3, hd0]
    have : ((2 * Cn : ℕ) : ℝ) ≤ d := by push_cast; linarith
    exact_mod_cast this
  have hCnpos : 0 < Cn := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hCn1)
  have hRn2 : 2 ≤ Pm.R n := by
    rw [hRn]; exact (Nat.le_div_iff_mul_le hCnpos).2 (by linarith)
  -- the all-trivial multiplicity
  have hu1 : ∀ l, 1 ≤ Pm.Ly.u l := one_le_u Pm.Ly hU1 hgall
  have hmultge : ∀ i, Pm.R n * Pm.Ly.u ((Finset.univ.filter
      (fun j : Fin Pm.c.n => j.val < Pm.c.n ∧ i j = none)).card) ≤ Pm.mult i :=
    fun i => multG_ge Pm.c Pm.Ly Pm.R Pm.R0 Pm.Rm1 hn1 i
  refine ⟨?_, ?_, hgall, hU1, hMd, hk16, ?_, ?_, ?_, ?_⟩
  · -- dimension
    rw [Config.finrank_V]
    show ∑ i ∈ Finset.univ, Pm.c.adim i * Pm.c.multG Pm.Ly Pm.R Pm.R0 Pm.Rm1 i = d
    rw [sum_adim_multG]
    exact hdec.symm
  · intro i
    have h1 := hmultge i
    have h2 := hu1 ((Finset.univ.filter (fun j : Fin Pm.c.n => j.val < Pm.c.n ∧ i j = none)).card)
    nlinarith only [h1, h2, hRn2]
  · intro j
    have hpj : P ≤ Pm.c.p j := hpP j
    have hT400 : T ≤ T ^ 400 := le_self_pow₀ hT1 (by norm_num)
    constructor
    · have : (p₀ : ℝ) ≤ Pm.c.p j := by linarith
      exact_mod_cast this
    · have h1 : (T ^ 400) ^ ((1 : ℝ) / 10) ≤ (Pm.c.p j : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : (T ^ 400) ^ ((1 : ℝ) / 10) = T ^ (40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
      have h3 : T ≤ T ^ (40 : ℝ) := by
        calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
          _ ≤ T ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      linarith
  · rw [hs 1, sSeq_one]
  · intro l hl hln
    obtain ⟨hs2l, hskl⟩ := hsb l hl
    refine ⟨hs2l, hskl, fun j => ?_⟩
    have hgl' := (hgb l hl).2.2.2
    have hpj : P ≤ Pm.c.p j := hpP j
    have hsk : Pm.Ly.s l ≤ k := by omega
    have hpow : P ^ ((k : ℝ) - Pm.Ly.s l) ≤ (Pm.c.p j : ℝ) ^ (k - Pm.Ly.s l) := by
      rw [show ((k : ℝ) - Pm.Ly.s l) = ((k - Pm.Ly.s l : ℕ) : ℝ) by rw [Nat.cast_sub hsk],
        Real.rpow_natCast]
      exact pow_le_pow_left₀ hP0.le hpj _
    have hPpos : 0 < P ^ ((k : ℝ) - Pm.Ly.s l) := by positivity
    have hu0 : (0 : ℝ) ≤ Pm.Ly.u (l - 1) := by positivity
    have hT4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT1
    apply Nat.cast_le.2
    rw [Nat.ceil_le, div_le_iff₀ (lt_of_lt_of_le hPpos hpow)]
    calc (Pm.Ly.u (l - 1) : ℝ) * Pm.Ly.g l ≤ Pm.Ly.u (l - 1) * (P ^ ((k : ℝ) - Pm.Ly.s l) / T ^ 4) :=
          mul_le_mul_of_nonneg_left hgl' hu0
      _ ≤ Pm.Ly.u (l - 1) * P ^ ((k : ℝ) - Pm.Ly.s l) :=
          mul_le_mul_of_nonneg_left (div_le_self hPpos.le hT4) hu0
      _ ≤ Pm.Ly.u (l - 1) * (Pm.c.p j : ℝ) ^ (k - Pm.Ly.s l) := mul_le_mul_of_nonneg_left hpow hu0
  · -- the final count
    set W := T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3) with hWdef
    set un := Pm.Ly.u n with hundef
    have hun1 : (1 : ℝ) ≤ un := by exact_mod_cast hu1 n
    set V : ℝ := (un : ℝ) / Pm.Ly.U with hVdef
    have hV0 : 0 < V := by positivity
    have hCnR : (0 : ℝ) < Cn := by linarith
    -- R_n ≥ d / (2 C_n)
    have hdiv : (d : ℝ) < (Pm.R n + 1) * Cn := by
      have h := Nat.lt_div_mul_add (a := d) hCnpos
      have hRn' : Pm.R n = d / Cn := hRn
      rw [← hRn'] at h
      have : (d : ℝ) < ((Pm.R n * Cn + Cn : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    have hRnR : (2 : ℝ) ≤ Pm.R n := by exact_mod_cast hRn2
    have hRge : (d : ℝ) / (2 * Cn) ≤ Pm.R n := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hdiv, hRnR, hCnR]
    have hmA : (Pm.R n : ℝ) * un ≤ Pm.mult Pm.c.allTriv := by
      have h := hmultge Pm.c.allTriv
      rw [card_allTriv_filter] at h
      exact_mod_cast h
    have hmult : (d : ℝ) * V / (4 * Pm.c.M) ≤ Pm.mult Pm.c.allTriv := by
      have h1 : (d : ℝ) / (4 * Pm.Ly.U * Pm.c.M) ≤ (d : ℝ) / (2 * Cn) := by
        apply div_le_div_of_nonneg_left hd0.le (by positivity); linarith
      calc (d : ℝ) * V / (4 * Pm.c.M) = (d : ℝ) / (4 * Pm.Ly.U * Pm.c.M) * un := by
            rw [hVdef]; field_simp
        _ ≤ (d : ℝ) / (2 * Cn) * un := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Pm.R n * un := mul_le_mul_of_nonneg_right hRge (by positivity)
        _ ≤ _ := hmA
    have hE : (d : ℝ) ^ 2 * V ^ 2 / (16 * Pm.c.M) ≤ (Pm.mult Pm.c.allTriv : ℝ) ^ 2 * Pm.c.M := by
      have h0 : 0 ≤ (d : ℝ) * V / (4 * Pm.c.M) := by positivity
      have h1 := pow_le_pow_left₀ h0 hmult 2
      calc (d : ℝ) ^ 2 * V ^ 2 / (16 * Pm.c.M) = ((d : ℝ) * V / (4 * Pm.c.M)) ^ 2 * Pm.c.M := by
            field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hM0.le
    refine le_trans ?_ hE
    -- logarithmic estimate of V
    have hlogV : Real.log V = ∑ h ∈ Finset.Icc 1 n, Real.log (Pm.Ly.g h) := by
      rw [hVdef, Real.log_div (by positivity) (by positivity), log_u Pm.Ly hU1 hgall n]; ring
    have hlog2 := Real.log_two_lt_d9
    have hlog2T : Real.log (2 * T ^ 4) ≤ 5 * Real.log T := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      push_cast; linarith
    have hlog2T0 : 0 ≤ Real.log (2 * T ^ 4) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT1
      linarith
    have hterm : ∀ h ∈ Finset.Icc 1 n,
        ((k : ℝ) - Pm.Ly.s h) * L - Real.log (2 * T ^ 4) ≤ Real.log (Pm.Ly.g h) := by
      intro h hh
      rcases Nat.lt_or_ge h 2 with h2 | h2
      · have : h = 1 := by have := (Finset.mem_Icc.1 hh).1; omega
        subst this
        rw [hg1, hs 1, sSeq_one]; simp; linarith
      · have hlow := (hgb h h2).2.2.1
        have hpos : 0 < P ^ ((k : ℝ) - Pm.Ly.s h) / (2 * T ^ 4) := by positivity
        have := Real.log_le_log hpos hlow
        rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hP0] at this
        linarith
    have hsumV : (n : ℝ) * k * L - L * (Sig k n) - n * Real.log (2 * T ^ 4) ≤ Real.log V := by
      rw [hlogV]
      have hsum_eq : ∑ h ∈ Finset.Icc 1 n, (((k : ℝ) - Pm.Ly.s h) * L - Real.log (2 * T ^ 4)) =
          (n : ℝ) * k * L - L * (Sig k n) - n * Real.log (2 * T ^ 4) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.sum_const, Nat.card_Icc, Sig_eq_Icc]
        simp only [hs, nsmul_eq_mul]; push_cast; ring
      rw [← hsum_eq]
      exact Finset.sum_le_sum hterm
    have hSig : (Sig k n : ℝ) ≤ 5 * n + (k : ℝ) ^ 2 := Sig_le k hk16 hkev n hn1
    have hlogMup : Real.log (Pm.c.M : ℝ) ≤ n * k * L + n := by
      rw [hlogM]
      have hk0 : (0 : ℝ) < k := by linarith
      calc ∑ j, (Pm.c.k : ℝ) * Real.log (Pm.c.p j) ≤ ∑ _j : Fin Pm.c.n, ((k : ℝ) * L + 1) := by
            apply Finset.sum_le_sum; intro j _
            have hpj := hp j
            have h1 : Real.log (Pm.c.p j) ≤ L + 1 / k := by
              have h3 := Real.log_le_log (by linarith [hpj.1]) hpj.2
              rw [Real.log_mul hP0.ne' (by positivity)] at h3
              have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / k by positivity)
              linarith
            calc (Pm.c.k : ℝ) * Real.log (Pm.c.p j) ≤ k * (L + 1 / k) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = k * L + 1 := by field_simp
        _ = n * k * L + n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- the bracket
    have hx0 : 0 < x := by linarith
    set Q := T / x with hQdef
    have hℓ0 : 0 < Real.log (T ^ 400) := by rw [hℓ]; linarith
    have h3 : x ^ 3 * Real.log (T ^ 400) = T := by rw [hx3]; field_simp
    have hQ : x ^ 2 * (400 * Real.log T) = Q := by
      rw [hQdef, ← hℓ, eq_div_iff hx0.ne']
      calc x ^ 2 * Real.log (T ^ 400) * x = x ^ 3 * Real.log (T ^ 400) := by ring
        _ = T := h3
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkx2 : (k : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hk0 hkx 2
    have hk2L : (k : ℝ) ^ 2 * L ≤ 2 * Q := by
      calc (k : ℝ) ^ 2 * L ≤ x ^ 2 * (800 * Real.log T) :=
            mul_le_mul hkx2 hL2 hL0.le (by positivity)
        _ = 2 * Q := by rw [← hQ]; ring
    have hkL2 : (k : ℝ) * L ≤ 2 * Q := by
      have : (k : ℝ) * L ≤ (k : ℝ) ^ 2 * L := by
        rw [sq, mul_assoc]; nlinarith only [hk1R, hL0, mul_pos (by linarith : (0:ℝ) < k) hL0]
      linarith
    have hnL : (n : ℝ) * L ≤ 2 * Q := by
      rw [hQdef, mul_div_assoc', le_div_iff₀ hx0]
      have hx2k : x ≤ 2 * k := by linarith
      have hnL0 : 0 ≤ (n : ℝ) * L := by positivity
      calc (n : ℝ) * L * x ≤ (n : ℝ) * L * (2 * k) := mul_le_mul_of_nonneg_left hx2k hnL0
        _ = 2 * ((n : ℝ) * k * L) := by ring
        _ ≤ 2 * T := by linarith
    have hnn : (n : ℝ) ≤ n * L := by
      have : (1 : ℝ) ≤ L := by linarith
      nlinarith only [this, (by positivity : (0 : ℝ) ≤ n)]
    have hQ4 : 4 ≤ Q := by rw [hQdef, le_div_iff₀ hx0]; linarith
    have hlog16 : Real.log 16 ≤ Q := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      linarith
    have hn5 : (n : ℝ) * Real.log (2 * T ^ 4) ≤ n * L := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have hLSig : L * (Sig k n) ≤ L * (5 * n + (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hSig hL0.le
    have hfin : 3 * T - 500 * W ≤ 2 * T + 2 * Real.log V - Real.log 16 - Real.log (Pm.c.M : ℝ) := by
      have e1 : L * (5 * n + (k : ℝ) ^ 2) = 5 * ((n : ℝ) * L) + (k : ℝ) ^ 2 * L := by ring
      have e2 : 12 * (k : ℝ) * L = 12 * ((k : ℝ) * L) := by ring
      have hW : Q ≤ 8 * W := by
        have e : 8 * W = 8 * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3) := by rw [hWdef]; ring
        rw [e]; exact hTx
      linarith
    have hd3 : (d : ℝ) ^ 3 * Real.exp (-500 * T ^ ((2 : ℝ) / 3) * Real.log T ^ ((1 : ℝ) / 3)) =
        Real.exp (3 * T - 500 * W) := by
      have hdT : (d : ℝ) = Real.exp T := by rw [hT, Real.exp_log hd0]
      rw [hdT, ← Real.exp_nat_mul, ← Real.exp_add, hWdef]; push_cast; ring_nf
    have hE' : (d : ℝ) ^ 2 * V ^ 2 / (16 * Pm.c.M) =
        Real.exp (2 * T + 2 * Real.log V - Real.log 16 - Real.log (Pm.c.M : ℝ)) := by
      have hdT : (d : ℝ) = Real.exp T := by rw [hT, Real.exp_log hd0]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log hM0,
        Real.exp_log (by norm_num : (0 : ℝ) < 16),
        show 2 * T = ((2 : ℕ) : ℝ) * T by norm_num, Real.exp_nat_mul,
        show 2 * Real.log V = ((2 : ℕ) : ℝ) * Real.log V by norm_num, Real.exp_nat_mul,
        Real.exp_log hV0, ← hdT]
      field_simp
    rw [hd3, hE']
    exact Real.exp_le_exp.2 hfin

end Params
end SpherePack
