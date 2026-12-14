import Mathlib
import SpherePack.DigitSumAux5

/-!
# Digit sums (§2.3 of the proof with explicit constants)

For `0 ≤ u < P = p^k` let `σ(u)` be the base-`p` digit sum and `r_u = σ(u)/(p-1)`; `F(v) = Pr(r_u ≤ v)` for
`u` uniform. There is `z₀ ≤ k/2 + 1` (a point of the grid `ℤ/(p-1)`) with `F(z₀) ≥ q = √(log k / k)` and
`E[(z₀ + h + 2 - r_u)₊] = O(1)` for `h = O(log k)`. (Log-concavity of `F` on the grid via Cauchy–Binet, Hoeffding,
and a fourth-moment lower bound on groups of digits.)
-/

open Real
noncomputable section
namespace SpherePack
namespace DigitSum

/-- base-`p` digit sum -/
def sigma (p u : ℕ) : ℕ := (Nat.digits p u).sum

/-- `F(v) = #{u < p^k : σ(u)/(p-1) ≤ v} / p^k` -/
def cdf (p k : ℕ) (v : ℝ) : ℝ :=
  (((Finset.range (p ^ k)).filter (fun u => (sigma p u : ℝ) / (p - 1) ≤ v)).card : ℝ) / (p : ℝ) ^ k

open DigitSumAux Finset in
set_option maxHeartbeats 4000000 in
theorem digit_estimate : ∃ (k₀ : ℕ) (C₁ : ℝ), ∀ p : ℕ, 3 ≤ p → ∀ k : ℕ, k₀ ≤ k →
    ∀ h : ℝ, 0 ≤ h → h ≤ Real.log k →
    ∃ z₀ : ℝ, (∃ m : ℕ, z₀ = m / (p - 1 : ℝ)) ∧ z₀ ≤ k / 2 + 1 ∧
      √(Real.log k / k) ≤ cdf p k z₀ ∧
      (∑ u ∈ Finset.range (p ^ k), max 0 (z₀ + h + 2 - (sigma p u : ℝ) / (p - 1))) / (p : ℝ) ^ k ≤ C₁ := by
  classical
  obtain ⟨k₀, hk₀⟩ := asymK
  refine ⟨k₀, 17, fun p hp k hk h hh0 hh => ?_⟩
  obtain ⟨hl64, hq8, hqk, hg2, hke4, hqlog, hq4⟩ := hk₀ k hk
  set lk := Real.log k with hlk
  set q := √(lk / k) with hq
  have hp2 : 2 ≤ p := by omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have he4 : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1R : (1 : ℝ) ≤ k := by linarith only [hke4, Real.add_one_le_exp 4]
  have hk1 : 1 ≤ k := by exact_mod_cast hk1R
  have hl0 : 0 < lk := by linarith
  set N : ℝ := (p : ℝ) ^ k with hNdef
  have hN : 0 < N := by positivity
  have hc : 2 * cc p = (p : ℝ) - 1 := by unfold cc; ring
  have hc1 : 1 ≤ cc p := by linarith
  set μ : ℝ := k * cc p with hμ
  set sk : ℝ := √(k * lk) with hskdef
  have hsk2 : sk ^ 2 = k * lk := Real.sq_sqrt (by positivity)
  have hsk0 : 0 < sk := Real.sqrt_pos.2 (by positivity)
  have hsk1 : 1 ≤ sk := by
    have : (1 : ℝ) ≤ k * lk := by nlinarith only [hl64, hk1R]
    rw [hskdef]; calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(k * lk) := Real.sqrt_le_sqrt this
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hqsk : lk / sk = q := by
    have h1 : (lk / sk) ^ 2 = q ^ 2 := by
      rw [div_pow, hsk2, hq, Real.sq_sqrt (by positivity)]; field_simp
    exact (pow_left_inj₀ (by positivity) hq0.le (by norm_num : 2 ≠ 0)).1 h1
  set Q := q * N with hQ
  -- the point t₂ near the median
  set t₂ : ℕ := (k * (p - 1) + 1) / 2 with ht₂def
  have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have ht₂a : (k : ℤ) * ((p : ℤ) - 1) ≤ 2 * (t₂ : ℤ) + 1 := by
    have h1 : k * (p - 1) ≤ 2 * t₂ + 1 := by omega
    have h2 : ((k * (p - 1) : ℕ) : ℤ) ≤ ((2 * t₂ + 1 : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast [show 1 ≤ p by omega] at h2
    linarith
  have ht₂b : (t₂ : ℝ) ≤ μ + 1 / 2 := by
    have h1 : 2 * t₂ ≤ k * (p - 1) + 1 := by omega
    have h2 : ((2 * t₂ : ℕ) : ℝ) ≤ ((k * (p - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    rw [hpm1] at h2
    have e : (k : ℝ) * ((p : ℝ) - 1) = 2 * (k * cc p) := by rw [← hc]; ring
    rw [hμ]; linarith
  have hGt₂ : N / 2 ≤ G p k t₂ := G_half p k hp2 t₂ ht₂a
  -- the first grid point with F ≥ q
  have hQN : Q ≤ N / 2 := by rw [hQ]; nlinarith only [hq8, hN]
  have hex : ∃ t : ℕ, Q ≤ G p k t := ⟨t₂, by linarith⟩
  set t₀ := Nat.find hex with ht₀def
  have ht₀ : Q ≤ G p k t₀ := Nat.find_spec hex
  have ht₀min : ∀ t < t₀, G p k t < Q := fun t ht => not_le.1 (Nat.find_min hex ht)
  have ht₀t₂ : t₀ ≤ t₂ := Nat.find_min' hex (by linarith)
  -- Hoeffding
  have hhoeff : ∀ t : ℤ, (t : ℝ) ≤ μ - ((p : ℝ) - 1) * sk → G p k t < Q := by
    intro t ht
    have hsk' : 0 ≤ ((p : ℝ) - 1) * sk := by positivity
    have h1 := G_hoeffding p hp k hk1 t (by rw [hμ] at ht; linarith)
    have h2 : 2 * lk ≤ (k * cc p - t) ^ 2 / (2 * k * cc p ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 2 * cc p * sk ≤ k * cc p - t := by rw [hμ] at ht; rw [hc]; linarith
      have h4 : (2 * cc p * sk) ^ 2 ≤ (k * cc p - t) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 : (2 * cc p * sk) ^ 2 = 4 * cc p ^ 2 * (k * lk) := by rw [mul_pow, hsk2]; ring
      nlinarith only [h4, h5]
    have h6 : Real.exp (-(k * cc p - t) ^ 2 / (2 * k * cc p ^ 2)) ≤ Real.exp (-(2 * lk)) := by
      apply Real.exp_le_exp.2; rw [neg_div]; linarith
    have h7 : Real.exp (-(2 * lk)) = 1 / (k : ℝ) ^ 2 := by
      rw [Real.exp_neg, show 2 * lk = ((2 : ℕ) : ℝ) * lk by norm_num, Real.exp_nat_mul,
        hlk, Real.exp_log hk0]; ring
    calc G p k t ≤ N * Real.exp (-(k * cc p - t) ^ 2 / (2 * k * cc p ^ 2)) := h1
      _ ≤ N * (1 / (k : ℝ) ^ 2) := by rw [← h7]; exact mul_le_mul_of_nonneg_left h6 hN.le
      _ < N * q := mul_lt_mul_of_pos_left hqk hN
      _ = Q := by rw [hQ]; ring
  have ht₀low : μ - ((p : ℝ) - 1) * sk < t₀ := by
    by_contra hcon
    have := hhoeff t₀ (by push_cast; linarith)
    push_cast at this
    linarith
  -- groups of digits
  set g : ℕ := ⌈200 * lk⌉₊ with hgdef
  have hg1R : 200 * lk ≤ g := Nat.le_ceil _
  have hg2R : (g : ℝ) ≤ 200 * lk + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hg1 : 1 ≤ g := by
    have : (1 : ℝ) ≤ g := by linarith
    exact_mod_cast this
  have hgk : 2 * g ≤ k := by
    have : (2 * g : ℝ) ≤ k := by linarith
    exact_mod_cast this
  set m : ℕ := k / g with hmdef
  set r : ℕ := k - g * m with hrdef
  have hgm : g * m ≤ k := Nat.mul_div_le k g
  have hkgr : g * m + r = k := by omega
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hm1 : 1 ≤ m := by omega
  have hgmR : (k : ℝ) / 2 ≤ g * m := by
    have h1 : k < g * m + g := by
      have := Nat.lt_div_mul_add (a := k) (show 0 < g by omega)
      rw [Nat.mul_comm (k / g) g] at this; exact this
    have h2 : ((k : ℕ) : ℝ) < (g * m + g : ℕ) := by exact_mod_cast h1
    push_cast at h2
    have h3 : (2 * g : ℝ) ≤ k := by exact_mod_cast hgk
    linarith
  set t₁' : ℤ := g * ⌊m * cc p - √(m * vv p / 2)⌋ + ⌊r * cc p⌋ with ht₁'def
  have hGt₁ : N / (2 * 48 ^ g) ≤ G p k t₁' := by
    have := G_group p hp g m r hm1
    rw [hkgr] at this; exact this
  have ht₁up : (t₁' : ℝ) ≤ μ - 2 * ((p : ℝ) - 1) * sk := by
    set τ := √(m * vv p / 2) with hτ
    have hfl1 := Int.floor_le ((m : ℝ) * cc p - τ)
    have hfl2 := Int.floor_le ((r : ℝ) * cc p)
    have hgR : (0 : ℝ) ≤ g := by positivity
    have h1 : (t₁' : ℝ) ≤ g * ((m : ℝ) * cc p - τ) + r * cc p := by
      rw [ht₁'def]; push_cast
      have := mul_le_mul_of_nonneg_left hfl1 hgR
      linarith
    have hkR : (k : ℝ) = g * m + r := by exact_mod_cast hkgr.symm
    have hτ2 : τ ^ 2 = m * vv p / 2 := Real.sq_sqrt (by have := vv_pos p hp2; positivity)
    have hv := vv_ge p (by omega)
    have h2 : 4 * cc p * sk ≤ g * τ :=
      group_dev g m k lk (cc p) (vv p) τ sk hg1R hgmR hv hτ2 hsk2 hgR (by positivity) (by linarith)
        (Real.sqrt_nonneg _) hsk0.le hk0.le hl0.le
    have e1 : (μ : ℝ) - 2 * ((p : ℝ) - 1) * sk = (g * m + r) * cc p - 4 * cc p * sk := by
      rw [hμ, hkR, ← hc]; ring
    rw [e1]
    have e2 : g * ((m : ℝ) * cc p - τ) + r * cc p = (g * m + r) * cc p - g * τ := by ring
    linarith
  have hG48 : 2 * (48 : ℝ) ^ g ≤ (k : ℝ) ^ 801 := by
    have h48 : (48 : ℝ) ≤ Real.exp 4 := exp4_ge
    have h1 : (48 : ℝ) ^ g ≤ Real.exp 4 ^ g := pow_le_pow_left₀ (by norm_num) h48 g
    have h2 : Real.exp 4 ^ g = Real.exp (4 * g) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (4 * g) ≤ Real.exp (4 + 800 * lk) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (4 + 800 * lk) = Real.exp 4 * (k : ℝ) ^ 800 := by
      rw [Real.exp_add, show 800 * lk = ((800 : ℕ) : ℝ) * lk by norm_num, Real.exp_nat_mul, hlk,
        Real.exp_log hk0]
    have h5 : (k : ℝ) ^ 801 = k * (k : ℝ) ^ 800 := by ring
    have hk800 : 0 < (k : ℝ) ^ 800 := by positivity
    have h6 : 2 * (Real.exp 4 * (k : ℝ) ^ 800) ≤ k * (k : ℝ) ^ 800 := by
      have := mul_le_mul_of_nonneg_right hke4 hk800.le; linarith
    linarith
  have ht₁pos : 0 ≤ t₁' := by
    by_contra hcon
    have := G_neg p k (not_le.1 hcon)
    have hpos : 0 < N / (2 * 48 ^ g) := by positivity
    linarith
  set t₁ : ℕ := t₁'.toNat with ht₁def
  have ht₁eq : (t₁ : ℤ) = t₁' := Int.toNat_of_nonneg ht₁pos
  have ht₁R : (t₁ : ℝ) = t₁' := by exact_mod_cast ht₁eq
  -- the log of the counting function
  set f : ℕ → ℝ := fun n => Real.log (G p k n) with hfdef
  have hGpos : ∀ n : ℕ, 0 < G p k n := fun n => lt_of_lt_of_le one_pos (G_pos p k hp2 (by positivity))
  have hfconc : ∀ n, 1 ≤ n → f (n - 1) + f (n + 1) ≤ 2 * f n := by
    intro n hn
    have h := G_logconcave p hp2 k n
    have e1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by push_cast [hn]; ring
    have e2 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2] at h
    simp only [hfdef]
    rw [← Real.log_mul (hGpos _).ne' (hGpos _).ne', show 2 * Real.log (G p k n) = Real.log (G p k n ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (mul_pos (hGpos _) (hGpos _)) h
  -- positions
  have hpsk : 2 ≤ ((p : ℝ) - 1) * sk := by nlinarith only [hp1, hsk1]
  have hμpos : 2 * ((p : ℝ) - 1) * sk ≤ μ := by
    have : (0 : ℝ) ≤ t₁' := by exact_mod_cast ht₁pos
    linarith
  have ht₀1 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ t₀ := by linarith
    exact_mod_cast this
  have ht₀m1 : ((t₀ - 1 : ℕ) : ℝ) = (t₀ : ℝ) - 1 := by rw [Nat.cast_sub ht₀1]; simp
  have hdistL : ((p : ℝ) - 1) * sk / 2 ≤ ((t₀ - 1 : ℕ) : ℝ) - t₁ := by
    rw [ht₀m1, ht₁R]; linarith
  have hxy : t₁ < t₀ - 1 := by
    have : (t₁ : ℝ) < ((t₀ - 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  set W : ℝ := t₀ + ((p : ℝ) - 1) * (h + 2) with hWdef
  set Tw : ℕ := ⌊W⌋₊ with hTwdef
  have hW0 : 0 ≤ W := by positivity
  have hTw1 : t₀ ≤ Tw := by
    apply Nat.le_floor; rw [hWdef]
    have : 0 ≤ ((p : ℝ) - 1) * (h + 2) := by positivity
    linarith
  have hTw2 : (Tw : ℝ) ≤ W := Nat.floor_le hW0
  have hTw3 : W < (Tw : ℝ) + 1 := Nat.lt_floor_add_one W
  -- left slope
  have hL := slope f hfconc t₁ (t₀ - 1) Tw hxy (by omega)
  have hf1 : f (t₀ - 1) < Real.log Q :=
    Real.log_lt_log (hGpos _) (ht₀min (t₀ - 1) (by omega))
  have hNk : N / (k : ℝ) ^ 801 ≤ G p k t₁ := by
    have h1 : N / (k : ℝ) ^ 801 ≤ N / (2 * 48 ^ g) :=
      div_le_div_of_nonneg_left hN.le (by positivity) hG48
    rw [show ((t₁ : ℕ) : ℤ) = t₁' from ht₁eq]; linarith
  have hf2 : Real.log N - 801 * lk ≤ f t₁ := by
    have := Real.log_le_log (by positivity) hNk
    rw [Real.log_div hN.ne' (by positivity)] at this
    have hl801 : Real.log ((k : ℝ) ^ 801) = 801 * lk := by rw [Real.log_pow, hlk]; norm_num
    simp only [hfdef]; linarith
  have hlogQ : Real.log Q = Real.log q + Real.log N := by rw [hQ, Real.log_mul hq0.ne' hN.ne']
  have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq0.le (by linarith)
  have hdiffL : f (t₀ - 1) - f t₁ ≤ 801 * lk := by linarith
  have hTwd : ((Tw : ℝ) - ((t₀ - 1 : ℕ) : ℝ)) ≤ ((p : ℝ) - 1) * (lk + 3) := by
    rw [ht₀m1]
    have : ((p : ℝ) - 1) * (h + 2) + 1 ≤ ((p : ℝ) - 1) * (lk + 3) := by nlinarith only [hp1, hh]
    linarith
  have hTwd0 : 0 ≤ ((Tw : ℝ) - ((t₀ - 1 : ℕ) : ℝ)) := by
    have : ((t₀ - 1 : ℕ) : ℝ) ≤ Tw := by exact_mod_cast (show t₀ - 1 ≤ Tw by omega)
    linarith
  have hfTw : f Tw ≤ Real.log (2 * Q) := by
    have h1 : f Tw - f (t₀ - 1) ≤ (801 * lk) * (((p : ℝ) - 1) * (lk + 3)) / (((p : ℝ) - 1) * sk / 2) :=
      chord_bound _ _ _ _ _ _ _ hTwd0 hL (by positivity) hdistL hdiffL hTwd (by positivity)
    have h5 : (801 * lk) * (((p : ℝ) - 1) * (lk + 3)) / (((p : ℝ) - 1) * sk / 2) =
        1602 * (lk / sk) * (lk + 3) := by
      field_simp; ring
    rw [h5, hqsk] at h1
    have h6 : 1602 * q * (lk + 3) ≤ Real.log 2 := by linarith
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hGTw : G p k Tw ≤ 2 * Q := by
    have := Real.exp_le_exp.2 hfTw
    rwa [Real.exp_log (hGpos _), Real.exp_log (by positivity)] at this
  -- right slope
  have hTwt₂ : Tw < t₂ := by
    by_contra hcon
    have h1 : G p k t₂ ≤ G p k Tw := G_mono p k (by exact_mod_cast (not_lt.1 hcon))
    have : 2 * Q < N / 2 := by rw [hQ]; nlinarith only [hq8, hN]
    linarith
  have hdistR : (t₂ : ℝ) - Tw ≤ 2 * ((p : ℝ) - 1) * sk := by
    have : (t₀ : ℝ) ≤ Tw := by exact_mod_cast hTw1
    linarith
  have hdistR0 : 0 < (t₂ : ℝ) - Tw := by
    have : (Tw : ℝ) < t₂ := by exact_mod_cast hTwt₂
    linarith
  have hdiffR : 1 / 4 * lk ≤ f t₂ - f Tw := by
    have h1 : Real.log (N / 2) ≤ f t₂ := Real.log_le_log (by positivity) hGt₂
    have h2 : Real.log (N / 2) - Real.log (2 * Q) = Real.log (1 / (4 * q)) := by
      rw [← Real.log_div (by positivity) (by positivity), hQ]; congr 1; field_simp; ring
    linarith
  set sR := (f t₂ - f Tw) / ((t₂ : ℝ) - Tw) with hsRdef
  have hsR : q / (8 * ((p : ℝ) - 1)) ≤ sR := by
    rw [hsRdef, le_div_iff₀ hdistR0]
    have h1 : q / (8 * ((p : ℝ) - 1)) * ((t₂ : ℝ) - Tw) ≤ q / (8 * ((p : ℝ) - 1)) * (2 * ((p : ℝ) - 1) * sk) :=
      mul_le_mul_of_nonneg_left hdistR (by positivity)
    have h2 : q / (8 * ((p : ℝ) - 1)) * (2 * ((p : ℝ) - 1) * sk) = 1 / 4 * (q * sk) := by field_simp; ring
    have h3 : q * sk = lk := by rw [← hqsk]; field_simp
    linarith
  have hsR0 : 0 < sR := lt_of_lt_of_le (by positivity) hsR
  have hft : ∀ t : ℕ, t ≤ Tw → f t ≤ f Tw - ((Tw : ℝ) - t) * sR := by
    intro t ht
    rcases lt_or_eq_of_le ht with ht' | ht'
    · have h := slope f hfconc t Tw t₂ ht' hTwt₂
      rw [hsRdef]
      have : (f t₂ - f Tw) / ((t₂ : ℝ) - Tw) * ((Tw : ℝ) - t) ≤ f Tw - f t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hdistR0]; linarith
      linarith
    · rw [ht']; simp
  have hGt : ∀ t : ℕ, t ≤ Tw → G p k t ≤ 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) := by
    intro t ht
    have h1 := hft t ht
    have h2 : G p k t = Real.exp (f t) := (Real.exp_log (hGpos t)).symm
    rw [h2]
    calc Real.exp (f t) ≤ Real.exp (f Tw - ((Tw : ℝ) - t) * sR) := Real.exp_le_exp.2 h1
      _ = G p k Tw * Real.exp (-(((Tw : ℝ) - t) * sR)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hGpos _)]
      _ ≤ 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) :=
          mul_le_mul_of_nonneg_right hGTw (Real.exp_pos _).le
  have hsumG : ∑ t ∈ range (Tw + 1), G p k t ≤ 2 * Q * (1 + 1 / sR) := by
    have h1 : ∑ t ∈ range (Tw + 1), G p k t ≤ ∑ t ∈ range (Tw + 1), 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) :=
      sum_le_sum (fun t ht => hGt t (by have := mem_range.1 ht; omega))
    have h2 : ∑ t ∈ range (Tw + 1), 2 * Q * Real.exp (-(((Tw : ℝ) - t) * sR)) =
        2 * Q * ∑ j ∈ range (Tw + 1), Real.exp (-sR) ^ j := by
      rw [mul_sum, ← sum_range_reflect]
      apply sum_congr rfl; intro j hj
      have hj' := mem_range.1 hj
      congr 1
      rw [← Real.exp_nat_mul]; congr 1
      push_cast [show j ≤ Tw by omega]; ring
    have h34 := geom_exp_le sR hsR0 (Tw + 1)
    have hQ0 : 0 ≤ 2 * Q := by positivity
    calc ∑ t ∈ range (Tw + 1), G p k t ≤ 2 * Q * ∑ j ∈ range (Tw + 1), Real.exp (-sR) ^ j := by rw [← h2]; exact h1
      _ ≤ 2 * Q * (1 + 1 / sR) := mul_le_mul_of_nonneg_left h34 hQ0
  -- the choice of z₀
  refine ⟨(t₀ : ℝ) / ((p : ℝ) - 1), ⟨t₀, rfl⟩, ?_, ?_, ?_⟩
  · have : (t₀ : ℝ) ≤ μ + 1 / 2 := le_trans (by exact_mod_cast ht₀t₂) ht₂b
    rw [div_le_iff₀ (by linarith)]
    have e : ((k : ℝ) / 2 + 1) * ((p : ℝ) - 1) = k * cc p + ((p : ℝ) - 1) := by rw [← hc]; ring
    rw [e, ← hμ]; linarith
  · -- F(z₀) ≥ q
    have hcdf : cdf p k ((t₀ : ℝ) / ((p : ℝ) - 1)) = G p k t₀ / N := by
      have hfil : (Finset.range (p ^ k)).filter (fun u => (sigma p u : ℝ) / (p - 1) ≤ (t₀ : ℝ) / ((p : ℝ) - 1)) =
          (Finset.range (p ^ k)).filter (fun u => ((sig p u : ℕ) : ℤ) ≤ ((t₀ : ℕ) : ℤ)) := by
        apply Finset.filter_congr
        intro u _
        rw [div_le_div_iff_of_pos_right (by linarith)]
        unfold sigma
        constructor <;> intro hh' <;> exact_mod_cast hh'
      unfold cdf G
      rw [S_indicator, hfil]
    rw [hcdf, le_div_iff₀ hN]; rw [hQ] at ht₀; linarith
  · -- the expectation
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hmax : ∀ u ∈ range (p ^ k), max 0 ((t₀ : ℝ) / ((p : ℝ) - 1) + h + 2 - (sigma p u : ℝ) / (p - 1)) ≤
        (∑ t ∈ range (Tw + 1), if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) / ((p : ℝ) - 1) := by
      intro u _
      have e : (t₀ : ℝ) / ((p : ℝ) - 1) + h + 2 - (sigma p u : ℝ) / (p - 1) = (W - sig p u) / ((p : ℝ) - 1) := by
        rw [hWdef]; unfold sigma sig; field_simp; ring
      rw [e]
      rw [le_div_iff₀ hpm, max_mul_of_nonneg _ _ hpm.le, zero_mul, div_mul_cancel₀ _ hpm.ne']
      have hcount : (∑ t ∈ range (Tw + 1), if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) =
          ((Tw + 1 - sig p u : ℕ) : ℝ) := by
        rw [sum_boole]
        have : (range (Tw + 1)).filter (fun t : ℕ => ((sig p u : ℕ) : ℤ) ≤ ((t : ℕ) : ℤ)) =
            Ico (sig p u) (Tw + 1) := by
          ext t; simp only [mem_filter, mem_range, mem_Ico, Nat.cast_le]; omega
        rw [this, Nat.card_Ico]
      rw [hcount]
      apply max_le (by positivity)
      by_cases hs : sig p u ≤ Tw
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · have : (Tw : ℝ) + 1 ≤ sig p u := by exact_mod_cast (show Tw + 1 ≤ sig p u by omega)
        have : W - sig p u ≤ 0 := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) (Tw + 1 - sig p u)]
    have hswap : ∑ u ∈ range (p ^ k), (∑ t ∈ range (Tw + 1), if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) =
        ∑ t ∈ range (Tw + 1), G p k t := by
      rw [sum_comm]; rfl
    calc (∑ u ∈ range (p ^ k), max 0 ((t₀ : ℝ) / ((p : ℝ) - 1) + h + 2 - (sigma p u : ℝ) / (p - 1))) / N
        ≤ (∑ u ∈ range (p ^ k), (∑ t ∈ range (Tw + 1),
            if ((sig p u : ℕ) : ℤ) ≤ (t : ℤ) then (1 : ℝ) else 0) / ((p : ℝ) - 1)) / N :=
          div_le_div_of_nonneg_right (sum_le_sum hmax) hN.le
      _ = (∑ t ∈ range (Tw + 1), G p k t) / ((p : ℝ) - 1) / N := by rw [← sum_div, hswap]
      _ ≤ 2 * Q * (1 + 1 / sR) / ((p : ℝ) - 1) / N := by
          apply div_le_div_of_nonneg_right _ hN.le
          exact div_le_div_of_nonneg_right hsumG hpm.le
      _ = 2 * q * (1 + 1 / sR) / ((p : ℝ) - 1) := by rw [hQ]; field_simp
      _ ≤ 17 := final_arith q ((p : ℝ) - 1) sR hq0 hq8 hp1 hsR hsR0

end DigitSum
end SpherePack
