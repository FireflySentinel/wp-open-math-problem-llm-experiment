import SpherePack.PrimesX6Aux12

/-!
# From the parameter facts to `NumHyp` and the remaining estimates
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux
namespace PXc
variable {Pm : PX}

lemma xstar_cube_ge : (0.069 : ℝ) ≤ xstar ^ 3 := by
  rw [xstar_cube]; have := Real.pi_gt_d2; linarith

lemma xstar_cube_le : xstar ^ 3 ≤ (0.07 : ℝ) := by
  rw [xstar_cube]; have := Real.pi_lt_d2; linarith

section
variable {d : ℕ} {eps₀ CXmax : ℝ}

/-- basic consequences -/
lemma PFacts.basics (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    0 < Pm.H ∧ 0 < Pm.L ∧ 10 ^ 10 ≤ Pm.L ∧ Pm.H ^ 3 ≤ Pm.K ∧ 0 < Pm.K ∧
      Pm.E + Pm.H + 10 ≤ Pm.K ∧ (Pm.c.n : ℝ) ≤ Real.exp (2 * Pm.H / 3) ∧
      (Pm.c.n : ℝ) ≤ 0.0707 * Pm.K ^ 2 := by
  have hH := hp.hH
  have hHpos : 0 < Pm.H := by linarith
  have hLpos : 0 < Pm.L := by linarith [hp.hLge]
  have hK1 := hp.hK1
  have hQ4 := hHB.hQ4
  have hQ5 := hHB.hQ5
  have hK3 : Pm.H ^ 3 ≤ Pm.K := by
    have : Pm.H ^ 3 ≤ Real.exp (Pm.H / 3) / Pm.H := by
      rw [le_div_iff₀ hHpos]; nlinarith
    linarith
  have hKpos : 0 < Pm.K := lt_of_lt_of_le (by positivity) hK3
  have hKE : Pm.E + Pm.H + 10 ≤ Pm.K := by
    have h1 : 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) + Pm.H + 10 ≤ Real.exp (Pm.H / 3) / Pm.H := by
      rw [le_div_iff₀ hHpos]
      have : (2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) + Pm.H + 10) * Pm.H ≤
          (2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) * Pm.H + Pm.H + 10) * Pm.H := by
        have : 0 ≤ 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) := by positivity
        have : 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) ≤ 2 * Real.exp (0.06 * Pm.H) * (Pm.H + 1) * Pm.H := by
          nlinarith
        nlinarith
      linarith
    linarith [hp.hE1]
  have hnK : (Pm.c.n : ℝ) ≤ 0.0707 * Pm.K ^ 2 := by
    have h1 := hp.hn2
    have h2 : xstar ^ 3 * (1 + 1 / Pm.H) ≤ 0.0707 := by
      have : 1 / Pm.H ≤ 0.001 := by rw [div_le_iff₀ hHpos]; linarith
      have := xstar_cube_le
      have : 0 ≤ xstar ^ 3 := by have := xstar_pos; positivity
      nlinarith
    calc (Pm.c.n : ℝ) ≤ xstar ^ 3 * Pm.K ^ 2 * (1 + 1 / Pm.H) := h1
      _ = xstar ^ 3 * (1 + 1 / Pm.H) * Pm.K ^ 2 := by ring
      _ ≤ 0.0707 * Pm.K ^ 2 := by gcongr
  have hne : (Pm.c.n : ℝ) ≤ Real.exp (2 * Pm.H / 3) := by
    have : Pm.K ^ 2 ≤ 6.25 * Real.exp (2 * Pm.H / 3) := by
      have := pow_le_pow_left₀ hKpos.le hp.hK2 2
      have e : (2.5 * Real.exp (Pm.H / 3)) ^ 2 = 6.25 * Real.exp (2 * Pm.H / 3) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      linarith
    have : 0 < Real.exp (2 * Pm.H / 3) := Real.exp_pos _
    nlinarith
  exact ⟨hHpos, hLpos, by linarith [hp.hLge], hK3, hKpos, hKE, hne, hnK⟩

end

section
variable {d : ℕ} {eps₀ CXmax : ℝ}

lemma PFacts.lam_range (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    0 ≤ Pm.lam ∧ Pm.lam ≤ 3 / 10 := by
  obtain ⟨hHpos, -⟩ := hp.basics hHB
  have hF := hHB.hF
  have hl1 := hF.hl1; have hl2 := hF.hl2; have hl6 := hF.hl6; have hH := hp.hH
  constructor
  · have : 3 * Real.log Pm.H / Pm.H ≤ 1 / 4 := by rw [div_le_iff₀ hHpos]; linarith
    linarith [hp.hlam2]
  · have : 9 / 8 * Real.log Pm.H / Pm.H ≥ 0 := by positivity
    have : 3 / 8 * Real.log (Real.log Pm.H) / Pm.H ≥ 0 := by positivity
    have : 3 / Pm.H ≤ 1 / 20 := by rw [div_le_iff₀ hHpos]; linarith
    linarith [hp.hlam1]

lemma PFacts.hstar_bounds (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    Pm.L / 200 ≤ (Pm.hstar : ℝ) ∧ (Pm.hstar : ℝ) ≤ Pm.L / 100 ∧ 1 ≤ (Pm.hstar : ℝ) := by
  obtain ⟨-, hLpos, hL10, -⟩ := hp.basics hHB
  have h1 : (Pm.hstar : ℝ) ≤ Pm.L / 100 := Nat.floor_le (by positivity)
  have h2 : Pm.L / 100 - 1 < (Pm.hstar : ℝ) := Nat.sub_one_lt_floor _
  refine ⟨by linarith, h1, by linarith⟩

lemma PFacts.hyp {d : ℕ} (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax)
    (hHB : HBig Pm.H eps₀ CXmax) (hbn : Pm.bstar ≤ Pm.c.n) : Hyp Pm := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, -⟩ := hp.basics hHB
  obtain ⟨hl0, hl1⟩ := hp.lam_range hHB
  exact ⟨by linarith, hp.hw0, hp.hw1, fun j => ⟨(hg.hp j).2.2.1, (hg.hp j).2.2.2⟩, hg.hn, hbn,
    by have : (1 : ℝ) ≤ Pm.H ^ 3 := one_le_pow₀ (by linarith [hp.hH])
       linarith, hp.hE0, hg.heps0, hg.heps1, hl0, hl1⟩

/-- `K²/h_*² ≥ 2` and `K²/h_*² + 1 < n` -/
lemma PFacts.bstar_range (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    2 ≤ Pm.bstar ∧ Pm.bstar < Pm.c.n := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  obtain ⟨hh1, hh2, hh3⟩ := hp.hstar_bounds hHB
  have hH := hp.hH
  have hLH := hp.hLle
  have hLge := hp.hLge
  have hhH : (Pm.hstar : ℝ) ≤ Pm.H := by linarith
  have hhpos : (0 : ℝ) < Pm.hstar := by linarith
  have hKH : Pm.H ^ 2 ≤ Pm.K := by
    have : Pm.H ^ 2 ≤ Pm.H ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hK1000 : 1000 ≤ Pm.K := by
    have : (1000 : ℝ) ≤ Pm.H ^ 2 := by nlinarith
    linarith
  constructor
  · have hk2 : (2 : ℝ) ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (Pm.hstar : ℝ) ^ 2 ≤ Pm.H ^ 2 := pow_le_pow_left₀ hhpos.le hhH 2
      have h2 : Pm.H ^ 2 ≤ Pm.K := hKH
      have h3 : 2 * Pm.K ≤ Pm.K ^ 2 := by nlinarith
      nlinarith
    have hc := Nat.le_ceil (Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2)
    have h2 : (2 : ℝ) ≤ (Pm.bstar : ℝ) := hk2.trans hc
    exact_mod_cast h2
  · have hb := Nat.ceil_lt_add_one (show 0 ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 by positivity)
    have h1 : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ 90000 * Pm.K ^ 2 / Pm.H ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : Pm.H ^ 2 ≤ 90000 * (Pm.hstar : ℝ) ^ 2 := by
        have : Pm.H ≤ 300 * (Pm.hstar : ℝ) := by linarith
        nlinarith
      nlinarith [sq_nonneg Pm.K]
    have h2 : 90000 * Pm.K ^ 2 / Pm.H ^ 2 ≤ 0.001 * Pm.K ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 90000 ≤ 0.001 * Pm.H ^ 2 := by nlinarith
      nlinarith [sq_nonneg Pm.K]
    have h3 := hp.hn1
    have h4 := xstar_cube_ge
    have hK2 : 1000 ≤ Pm.K ^ 2 := by
      have := mul_le_mul hK1000 hK1000 (by norm_num) hKpos.le
      nlinarith
    have : (Pm.bstar : ℝ) < Pm.c.n := by
      have : (Pm.bstar : ℝ) < Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 + 1 := hb
      nlinarith
    exact_mod_cast this

end

section
variable {d : ℕ} {eps₀ CXmax : ℝ}

/-- `B₂ = (log (4 K L⁴ n) + log n + 2E)/L` -/
def B2 (Pm : PX) : ℝ := (Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) + (Real.log Pm.c.n + 2 * Pm.E)) / Pm.L

lemma PFacts.log4KLn (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) (hn : 1 ≤ Pm.c.n) :
    Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) ≤ 10 * Pm.L ∧ Real.log Pm.c.n ≤ Pm.L ∧
      0 ≤ Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hn
  have hLH := hp.hLle
  have hLge := hp.hLge
  have h1 : 4 * Pm.K * Pm.L ^ 4 * Pm.c.n ≤ 10 * Pm.H ^ 4 * Real.exp Pm.H := by
    have hL4 : Pm.L ^ 4 ≤ Pm.H ^ 4 := pow_le_pow_left₀ hLpos.le hLH 4
    have he : Real.exp (Pm.H / 3) * Real.exp (2 * Pm.H / 3) = Real.exp Pm.H := by
      rw [← Real.exp_add]; ring_nf
    calc 4 * Pm.K * Pm.L ^ 4 * Pm.c.n ≤ 4 * (2.5 * Real.exp (Pm.H / 3)) * Pm.H ^ 4 *
          Real.exp (2 * Pm.H / 3) := by gcongr; exact hp.hK2
      _ = 10 * Pm.H ^ 4 * (Real.exp (Pm.H / 3) * Real.exp (2 * Pm.H / 3)) := by ring
      _ = 10 * Pm.H ^ 4 * Real.exp Pm.H := by rw [he]
  have hpos : 0 < 4 * Pm.K * Pm.L ^ 4 * Pm.c.n := by positivity
  have h2 : Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) ≤ Real.log 10 + 4 * Real.log Pm.H + Pm.H := by
    calc Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) ≤ Real.log (10 * Pm.H ^ 4 * Real.exp Pm.H) :=
          Real.log_le_log hpos h1
      _ = Real.log 10 + 4 * Real.log Pm.H + Pm.H := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]; push_cast; ring
  have hQ6 := hHB.hQ6
  refine ⟨by linarith, ?_, ?_⟩
  · have : Real.log Pm.c.n ≤ 2 * Pm.H / 3 := by
      calc Real.log Pm.c.n ≤ Real.log (Real.exp (2 * Pm.H / 3)) := Real.log_le_log (by linarith) hne
        _ = 2 * Pm.H / 3 := Real.log_exp _
    linarith
  · apply Real.log_nonneg
    have : 1 ≤ Pm.L ^ 4 := one_le_pow₀ (by linarith)
    have : 1 ≤ Pm.K := by nlinarith [hp.hH]
    have : (1 : ℝ) ≤ 4 * Pm.K * Pm.L ^ 4 := by nlinarith
    nlinarith

lemma PFacts.K1000 (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) : 1000 ≤ Pm.K := by
  obtain ⟨hHpos, hLpos, hL10, hK3, -⟩ := hp.basics hHB
  have h1 : Pm.H ≤ Pm.H ^ 3 := le_self_pow₀ (by linarith [hp.hH]) (by norm_num)
  linarith [hp.hH]

lemma PFacts.Kn (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    Pm.K ^ 2 ≤ 30 * Pm.c.n ∧ 32 * (Pm.c.n : ℝ) ≤ π * Pm.K ^ 2 := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, -⟩ := hp.basics hHB
  have hK1000 := hp.K1000 hHB
  have hH := hp.hH
  constructor
  · have h3 := hp.hn1
    have h4 := xstar_cube_ge
    have hK2 : 1000 ≤ Pm.K ^ 2 := by
      have := mul_le_mul hK1000 hK1000 (by norm_num) hKpos.le
      nlinarith
    nlinarith
  · have h1 := hp.hn2
    rw [xstar_cube] at h1
    have : 1 / Pm.H ≤ 0.001 := by rw [div_le_iff₀ hHpos]; linarith
    have hpi := Real.pi_pos
    have e : 32 * (2 * π / 91 * Pm.K ^ 2 * (1 + 1 / Pm.H)) = (π * Pm.K ^ 2) * (64 / 91 * (1 + 1 / Pm.H)) := by
      ring
    have h2 : 64 / 91 * (1 + 1 / Pm.H) ≤ 1 := by linarith
    have h3 : 0 ≤ π * Pm.K ^ 2 := by positivity
    have : (π * Pm.K ^ 2) * (64 / 91 * (1 + 1 / Pm.H)) ≤ π * Pm.K ^ 2 := by
      calc (π * Pm.K ^ 2) * (64 / 91 * (1 + 1 / Pm.H)) ≤ (π * Pm.K ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = π * Pm.K ^ 2 := by ring
    linarith

lemma PFacts.nb (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    (0 : ℝ) < Pm.bstar ∧ (Pm.c.n : ℝ) / Pm.bstar ≤ Pm.L ^ 2 := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  obtain ⟨hb2, hbn⟩ := hp.bstar_range hHB
  obtain ⟨hh1, hh2, hh3⟩ := hp.hstar_bounds hHB
  have hbpos : (0 : ℝ) < Pm.bstar := by
    have : (2 : ℝ) ≤ Pm.bstar := by exact_mod_cast hb2
    linarith
  refine ⟨hbpos, ?_⟩
  have hbge : Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 ≤ Pm.bstar := Nat.le_ceil _
  have hb2' : 10000 * Pm.K ^ 2 / Pm.L ^ 2 ≤ Pm.bstar := by
    have : 10000 * Pm.K ^ 2 / Pm.L ^ 2 ≤ Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (Pm.hstar : ℝ) ^ 2 ≤ (Pm.L / 100) ^ 2 := pow_le_pow_left₀ (by linarith) hh2 2
      have e : (Pm.L / 100) ^ 2 = Pm.L ^ 2 / 10000 := by ring
      have h2 : 10000 * (Pm.hstar : ℝ) ^ 2 ≤ Pm.L ^ 2 := by rw [e] at h1; linarith
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg Pm.K)
      linarith
    linarith
  rw [div_le_iff₀ hbpos]
  calc (Pm.c.n : ℝ) ≤ 0.0707 * Pm.K ^ 2 := hnK
    _ ≤ Pm.L ^ 2 * (10000 * Pm.K ^ 2 / Pm.L ^ 2) := by
        rw [show Pm.L ^ 2 * (10000 * Pm.K ^ 2 / Pm.L ^ 2) = 10000 * Pm.K ^ 2 by field_simp]
        nlinarith [sq_nonneg Pm.K]
    _ ≤ Pm.L ^ 2 * Pm.bstar := by gcongr

lemma PFacts.logE (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax)
    (heps₀ : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) :
    Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) ≤ Pm.L / 10 := by
  obtain ⟨hHpos, hLpos, hL10, -⟩ := hp.basics hHB
  obtain ⟨hbpos, hnb⟩ := hp.nb hHB
  have hLH := hp.hLle
  have hLge := hp.hLge
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hg.hn
  have hepos : 0 < Pm.eps := hg.heps0
  have h1 : 32 * (Pm.c.n : ℝ) * Pm.L / (5 * Pm.eps * Pm.bstar) ≤ 7 * Pm.L ^ 3 / eps₀ := by
    have e : 32 * (Pm.c.n : ℝ) * Pm.L / (5 * Pm.eps * Pm.bstar) =
        (32 / 5) * Pm.L * ((Pm.c.n : ℝ) / Pm.bstar) / Pm.eps := by field_simp
    rw [e]
    calc (32 / 5) * Pm.L * ((Pm.c.n : ℝ) / Pm.bstar) / Pm.eps ≤ (32 / 5) * Pm.L * Pm.L ^ 2 / Pm.eps := by
          apply div_le_div_of_nonneg_right _ hepos.le
          exact mul_le_mul_of_nonneg_left hnb (by positivity)
      _ ≤ (32 / 5) * Pm.L * Pm.L ^ 2 / eps₀ :=
          div_le_div_of_nonneg_left (by positivity) heps₀ heps
      _ ≤ 7 * Pm.L ^ 3 / eps₀ := by
          apply div_le_div_of_nonneg_right _ heps₀.le
          have : 0 ≤ Pm.L ^ 3 := by positivity
          have e2 : (32 / 5) * Pm.L * Pm.L ^ 2 = 6.4 * Pm.L ^ 3 := by ring
          linarith
  have h2 : Real.log (7 * Pm.L ^ 3 / eps₀) = Real.log 7 + 3 * Real.log Pm.L + Real.log (1 / eps₀) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h3 : Real.log Pm.L ≤ Real.log Pm.H := Real.log_le_log hLpos hLH
  have hQ7 := hHB.hQ7
  have hpos : 0 < 32 * (Pm.c.n : ℝ) * Pm.L / (5 * Pm.eps * Pm.bstar) := by positivity
  calc Real.log (32 * Pm.c.n * Pm.L / (5 * Pm.eps * Pm.bstar)) ≤ Real.log (7 * Pm.L ^ 3 / eps₀) :=
        Real.log_le_log hpos h1
    _ ≤ Pm.H / 15 := by rw [h2]; linarith
    _ ≤ Pm.L / 10 := by linarith

lemma PFacts.wlog (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax) :
    Pm.w * (Real.log Pm.c.n - Real.log Pm.bstar) ≤ 3 := by
  obtain ⟨hHpos, hLpos, hL10, -⟩ := hp.basics hHB
  obtain ⟨hbpos, hnb⟩ := hp.nb hHB
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hg.hn
  have h1 : Real.log Pm.c.n - Real.log Pm.bstar ≤ 2 * Real.log Pm.H := by
    rw [← Real.log_div (by positivity) hbpos.ne']
    calc Real.log ((Pm.c.n : ℝ) / Pm.bstar) ≤ Real.log (Pm.L ^ 2) := Real.log_le_log (by positivity) hnb
      _ = 2 * Real.log Pm.L := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * Real.log Pm.H := by gcongr; exact hp.hLle
  have := hp.hwl
  have hw0 := hp.hw0
  have := mul_le_mul_of_nonneg_left h1 hw0.le
  linarith

lemma PFacts.numHyp (hg : GoodFacts Pm d) (hp : PFacts Pm eps₀ CXmax) (hHB : HBig Pm.H eps₀ CXmax)
    (heps₀ : 0 < eps₀) (heps : eps₀ ≤ Pm.eps) : NumHyp Pm (B2 Pm) eps₀ := by
  obtain ⟨hHpos, hLpos, hL10, hK3, hKpos, hKE, hne, hnK⟩ := hp.basics hHB
  obtain ⟨hb2, hbn⟩ := hp.bstar_range hHB
  have h := hp.hyp hg hHB hbn.le
  obtain ⟨hh1, hh2, hh3⟩ := hp.hstar_bounds hHB
  obtain ⟨hlog1, hlog2, hlog0⟩ := hp.log4KLn hHB hg.hn
  have hLH := hp.hLle
  have hn1 : (1 : ℝ) ≤ Pm.c.n := by exact_mod_cast hg.hn
  have hE0 := hp.hE0
  -- `B_l` bounds
  have hB : ∀ l, 3 ≤ l → Pm.BF l ≤ 10 := by
    intro l hl
    have := h.BF_le l (by omega)
    rw [if_neg (by omega), add_zero] at this
    calc Pm.BF l ≤ Real.log (4 * Pm.K * Pm.L ^ 4 * Pm.c.n) / Pm.L := this
      _ ≤ 10 * Pm.L / Pm.L := by gcongr
      _ = 10 := by field_simp
  have hB2 : Pm.BF 2 ≤ B2 Pm := by
    have := h.BF_le 2 le_rfl
    rw [if_pos rfl] at this
    exact this
  have hB20 : 0 ≤ B2 Pm := by
    unfold B2
    have : 0 ≤ Real.log Pm.c.n := Real.log_nonneg hn1
    positivity
  have hB2le : B2 Pm ≤ 11 + 2 * (Pm.E / Pm.L) := by
    unfold B2
    rw [div_le_iff₀ hLpos]
    have : (11 + 2 * (Pm.E / Pm.L)) * Pm.L = 11 * Pm.L + 2 * Pm.E := by field_simp
    rw [this]
    linarith
  have hB2K : (2 * B2 Pm + 4) * Pm.hstar ≤ Pm.K := by
    have h1 : (2 * B2 Pm + 4) * Pm.hstar ≤ (26 + 4 * (Pm.E / Pm.L)) * (Pm.L / 100) := by
      apply mul_le_mul (by linarith) hh2 (by linarith) (by positivity)
    have h2 : (26 + 4 * (Pm.E / Pm.L)) * (Pm.L / 100) = 0.26 * Pm.L + 0.04 * Pm.E := by
      field_simp; ring
    linarith
  have hKL : Pm.L ^ 3 ≤ Pm.K := le_trans (pow_le_pow_left₀ hLpos.le hLH 3) hK3
  obtain ⟨hKn1, hKn2⟩ := hp.Kn hHB
  exact ⟨h, hb2, hbn, hB, hB2, hB20, hB2K, hh1, hKL, by linarith, hKn1, hKn2,
    hp.logE hg hHB heps₀ heps, hp.wlog hg hHB, heps₀, heps⟩

end

end PXc
end PrimesX6Aux
end X
end SpherePack
