import SpherePack.PrimesX6Aux9

/-!
# §6.3 of the proof with explicit constants: the final real inequality

`2 L^{1/3} A(λ) ≤ C_* H^{1/3} (1 - (76/273) log H/H + (32/91) log log H/H + (c_L/2 + 4)/H)`, and the
bound for `2 F_n L + 11 D + extra`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesX6Aux

/-- the H-largeness facts used in the expansion -/
structure HFacts (H cL : ℝ) : Prop where
  hcL : 0 ≤ cL
  hH : 100 ≤ H
  hl1 : 3 ≤ Real.log H
  hl2 : 3 / 2 ≤ Real.log (Real.log H)
  hl3 : Real.log (Real.log H) ≤ Real.log H
  hl4 : 9 * Real.log H ^ 2 ≤ H
  hl5 : Real.log (Real.log H) + cL + 1 ≤ (2 / 3) * Real.log H
  hl6 : 12 * Real.log H ≤ H

set_option maxHeartbeats 800000 in
theorem core_expansion (H L lam cL : ℝ) (hF : HFacts H cL)
    (hL1 : (2 / 3) * H + Real.log H / 3 + Real.log (Real.log H) - 1 ≤ L)
    (hL2 : L ≤ (2 / 3) * H + Real.log H / 3 + Real.log (Real.log H) + cL)
    (hlam1 : lam ≤ 1 / 4 - 9 / 8 * Real.log H / H - 3 / 8 * Real.log (Real.log H) / H + 3 / H)
    (hlam2 : 1 / 4 - 3 * Real.log H / H ≤ lam) :
    2 * L ^ ((1 : ℝ) / 3) * Afun lam ≤ Cstar * H ^ ((1 : ℝ) / 3) *
      (1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H + (cL / 2 + 4) / H) := by
  obtain ⟨hcL, hH, hl1, hl2, hl3, hl4, hl5, hl6⟩ := hF
  set ℓ₂ := Real.log (Real.log H) with hℓ₂
  set ℓ := Real.log H with hℓ
  have hHpos : 0 < H := by linarith
  have hLge : (2 / 3) * H ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hx := xstar_pos
  -- `a = u/3`
  set a := L / (2 * H) - 1 / 3 with ha
  have ha0 : 0 ≤ a := by
    rw [ha, sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have ha1 : a ≤ ℓ / (6 * H) + ℓ₂ / (2 * H) + cL / (2 * H) := by
    rw [ha]
    have : L / (2 * H) ≤ ((2 / 3) * H + ℓ / 3 + ℓ₂ + cL) / (2 * H) :=
      div_le_div_of_nonneg_right hL2 (by positivity)
    have e : ((2 / 3) * H + ℓ / 3 + ℓ₂ + cL) / (2 * H) =
        1 / 3 + ℓ / (6 * H) + ℓ₂ / (2 * H) + cL / (2 * H) := by field_simp; ring
    linarith
  have ha2 : a ≤ 1 := by
    have : ℓ / (6 * H) + ℓ₂ / (2 * H) + cL / (2 * H) ≤ 1 := by
      rw [show ℓ / (6 * H) + ℓ₂ / (2 * H) + cL / (2 * H) = (ℓ / 3 + ℓ₂ + cL) / (2 * H) by
        field_simp; ring, div_le_one (by positivity)]
      linarith
    linarith
  -- `(L/H)^{1/3} ≤ (2/3)^{1/3} (1 + a)`
  have hLH : L = H * ((2 / 3) * (1 + 3 * a)) := by rw [ha]; field_simp; ring
  have hL13 : L ^ ((1 : ℝ) / 3) ≤ H ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (1 + a)) := by
    rw [hLH, Real.mul_rpow hHpos.le (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    have := rpow_one_add_le_one_add_mul_self (show (-1 : ℝ) ≤ 3 * a by linarith)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (1 : ℝ) / 3 ≤ 1 by norm_num)
    linarith
  -- `h = λ - 1/4`
  set h := lam - 1 / 4 with hh
  have hr0 : 0 ≤ 9 / 8 * ℓ / H + 3 / 8 * ℓ₂ / H := by positivity
  have hh1 : h ≤ 3 / H - (9 / 8 * ℓ / H + 3 / 8 * ℓ₂ / H) := by rw [hh]; linarith
  have hh2 : -(3 * ℓ / H) ≤ h := by rw [hh]; linarith
  have hℓH : 3 * ℓ / H ≤ 1 / 4 := by rw [div_le_iff₀ hHpos]; linarith
  have h3H : 3 / H ≤ 3 * ℓ / H := by
    apply div_le_div_of_nonneg_right _ hHpos.le; linarith
  have hhabs1 : h ≤ 3 * ℓ / H := by linarith
  have hhsq : h ^ 2 ≤ 9 * ℓ ^ 2 / H ^ 2 := by
    have : |h| ≤ 3 * ℓ / H := abs_le.2 ⟨by linarith, hhabs1⟩
    have := pow_le_pow_left₀ (abs_nonneg h) this 2
    rw [sq_abs] at this
    calc h ^ 2 ≤ (3 * ℓ / H) ^ 2 := this
      _ = 9 * ℓ ^ 2 / H ^ 2 := by ring
  have hlam_eq : lam = 1 / 4 + h := by rw [hh]; ring
  -- `A(λ) ≤ A(1/4)(1 + b)`
  set b := 36 / 91 * h + 8 / 63 * h ^ 2 with hb
  have hA : Afun lam ≤ 39 / 8 * xstar * (1 + b) := by
    rw [hlam_eq, hb]
    have := Afun_le h (by linarith) (by linarith)
    linarith
  rw [← Afun_quarter] at hA
  have hb0 : 0 ≤ 1 + b := by rw [hb]; nlinarith [sq_nonneg h]
  have hAq : 0 < Afun (1 / 4) := by rw [Afun_quarter]; positivity
  have hAlam : 0 ≤ Afun lam := by
    unfold Afun
    have h2 : (0 : ℝ) < 2 - lam := by linarith
    have h3 : (0 : ℝ) ≤ 3 + lam := by linarith
    have : 0 ≤ (3 + lam) * xstar := mul_nonneg h3 hx.le
    have : 0 ≤ π / (16 * (2 - lam) * xstar ^ 2) := by positivity
    linarith
  have hmain : 2 * L ^ ((1 : ℝ) / 3) * Afun lam ≤ Cstar * H ^ ((1 : ℝ) / 3) * ((1 + a) * (1 + b)) := by
    rw [Cstar_eq]
    calc 2 * L ^ ((1 : ℝ) / 3) * Afun lam
        ≤ 2 * (H ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) ^ ((1 : ℝ) / 3) * (1 + a))) * (Afun (1 / 4) * (1 + b)) := by
          apply mul_le_mul (by linarith) hA hAlam (by positivity)
      _ = _ := by ring
  -- `(1+a)(1+b) ≤ 1 + κ₁ ℓ/H + κ₂ ℓ₂/H + (cL/2 + 4)/H`
  have hb1 : b ≤ 36 / 91 * (3 / H - (9 / 8 * ℓ / H + 3 / 8 * ℓ₂ / H)) + 8 / 63 * (9 * ℓ ^ 2 / H ^ 2) := by
    rw [hb]
    have := mul_le_mul_of_nonneg_left hh1 (show (0 : ℝ) ≤ 36 / 91 by norm_num)
    have := mul_le_mul_of_nonneg_left hhsq (show (0 : ℝ) ≤ 8 / 63 by norm_num)
    linarith
  have hsq : 9 * ℓ ^ 2 / H ^ 2 ≤ 1 / H := by
    rw [div_le_div_iff₀ (by positivity) hHpos]
    calc 9 * ℓ ^ 2 * H ≤ H * H := mul_le_mul_of_nonneg_right hl4 hHpos.le
      _ = 1 * H ^ 2 := by ring
  have hbpos : b ≤ 2 / H := by
    have : 36 / 91 * (3 / H - (9 / 8 * ℓ / H + 3 / 8 * ℓ₂ / H)) ≤ 36 / 91 * (3 / H) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    have : 8 / 63 * (9 * ℓ ^ 2 / H ^ 2) ≤ 8 / 63 * (1 / H) := by gcongr
    have e : 36 / 91 * (3 / H) + 8 / 63 * (1 / H) ≤ 2 / H := by
      rw [show 36 / 91 * (3 / H) + 8 / 63 * (1 / H) = (36 / 91 * 3 + 8 / 63) / H by ring]
      apply div_le_div_of_nonneg_right _ hHpos.le; norm_num
    linarith
  have hab : a * b ≤ 2 / H := by
    rcases le_total b 0 with hb' | hb'
    · have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hb'
      have : (0 : ℝ) ≤ 2 / H := by positivity
      linarith
    · calc a * b ≤ 1 * (2 / H) := mul_le_mul ha2 hbpos hb' (by norm_num)
        _ = 2 / H := by ring
  have hexp : (1 + a) * (1 + b) = 1 + a + b + a * b := by ring
  have hfin : (1 + a) * (1 + b) ≤
      1 - 76 / 273 * ℓ / H + 32 / 91 * ℓ₂ / H + (cL / 2 + 4) / H := by
    rw [hexp]
    have e : ℓ / (6 * H) + ℓ₂ / (2 * H) + cL / (2 * H) +
        (36 / 91 * (3 / H - (9 / 8 * ℓ / H + 3 / 8 * ℓ₂ / H)) + 8 / 63 * (1 / H)) + 2 / H =
        - 76 / 273 * ℓ / H + 32 / 91 * ℓ₂ / H + (cL / 2 + 108 / 91 + 8 / 63 + 2) / H := by
      ring
    have h8 : 8 / 63 * (9 * ℓ ^ 2 / H ^ 2) ≤ 8 / 63 * (1 / H) := by gcongr
    have hc : (cL / 2 + 108 / 91 + 8 / 63 + 2) / H ≤ (cL / 2 + 4) / H := by
      apply div_le_div_of_nonneg_right _ hHpos.le; linarith
    have e2 : 1 - 76 / 273 * ℓ / H + 32 / 91 * ℓ₂ / H + (cL / 2 + 4) / H =
        1 + (-76 / 273 * ℓ / H + 32 / 91 * ℓ₂ / H + (cL / 2 + 4) / H) := by ring
    rw [e2]
    linarith
  calc 2 * L ^ ((1 : ℝ) / 3) * Afun lam ≤ Cstar * H ^ ((1 : ℝ) / 3) * ((1 + a) * (1 + b)) := hmain
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hfin
        have := Cstar_pos
        positivity

lemma rpow_div_two_thirds {L : ℝ} (hL : 0 < L) : L / L ^ ((2 : ℝ) / 3) = L ^ ((1 : ℝ) / 3) := by
  have := Real.rpow_sub hL 1 (2 / 3)
  rw [Real.rpow_one] at this
  rw [← this]; norm_num

lemma rpow_third_div {H : ℝ} (hH : 0 < H) : H ^ ((1 : ℝ) / 3) / H = 1 / H ^ ((2 : ℝ) / 3) := by
  have h1 := Real.rpow_sub hH (1 / 3) 1
  rw [Real.rpow_one] at h1
  rw [← h1, show (1 : ℝ) / 3 - 1 = -(2 / 3) by norm_num, Real.rpow_neg hH.le, one_div]

lemma sq_rpow_third {T : ℝ} (hT : 0 ≤ T) : (T ^ ((1 : ℝ) / 3)) ^ 2 = T ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; norm_num

/-- the rpow facts of the final inequality -/
lemma final_rpow (T L H K : ℝ) (hT : 0 < T) (hL0 : 0 < L) (hH : 0 < H)
    (hB : K * xstar = (T / L) ^ ((1 : ℝ) / 3)) (hLge : (2 / 3) * H ≤ L) :
    (K * xstar) ^ 2 = T ^ ((2 : ℝ) / 3) / L ^ ((2 : ℝ) / 3) ∧
    L * (K * xstar) ^ 2 = T ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) ∧
    (K * xstar) ^ 2 ≤ 1.5 * (T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) / H) := by
  have hX2 : (K * xstar) ^ 2 = T ^ ((2 : ℝ) / 3) / L ^ ((2 : ℝ) / 3) := by
    rw [hB, Real.div_rpow hT.le hL0.le, div_pow, sq_rpow_third hT.le, sq_rpow_third hL0.le]
  refine ⟨hX2, ?_, ?_⟩
  · rw [hX2, mul_div_assoc', mul_comm L, mul_div_assoc, rpow_div_two_thirds hL0]
  · rw [hX2, mul_div_assoc, rpow_third_div hH]
    have h1 : ((2 / 3) * H) ^ ((2 : ℝ) / 3) ≤ L ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hLge (by norm_num)
    rw [Real.mul_rpow (by norm_num) hH.le] at h1
    have h2 : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ ((2 : ℝ) / 3) := by
      have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 2 / 3 by norm_num)
        (show (2 / 3 : ℝ) ≤ 1 by norm_num) (show (2 : ℝ) / 3 ≤ 1 by norm_num)
      simpa using this
    have hH23 : (0 : ℝ) < H ^ ((2 : ℝ) / 3) := by positivity
    have hL23 : (0 : ℝ) < L ^ ((2 : ℝ) / 3) := by positivity
    have hT23 : (0 : ℝ) < T ^ ((2 : ℝ) / 3) := by positivity
    have h3 : (2 / 3) * H ^ ((2 : ℝ) / 3) ≤ L ^ ((2 : ℝ) / 3) := by nlinarith
    rw [div_le_iff₀ hL23]
    calc T ^ ((2 : ℝ) / 3) = 1.5 * (T ^ ((2 : ℝ) / 3) * (1 / H ^ ((2 : ℝ) / 3))) *
          ((2 / 3) * H ^ ((2 : ℝ) / 3)) := by field_simp; ring
      _ ≤ 1.5 * (T ^ ((2 : ℝ) / 3) * (1 / H ^ ((2 : ℝ) / 3))) * L ^ ((2 : ℝ) / 3) := by gcongr

/-- the final real inequality -/
theorem final_real (H T L lam K n D Cerr cL : ℝ) (hF : HFacts H cL)
    (hT : 0 < T) (hL0 : 0 < L) (hK0 : 0 < K)
    (hL1 : (2 / 3) * H + Real.log H / 3 + Real.log (Real.log H) - 1 ≤ L)
    (hL2 : L ≤ (2 / 3) * H + Real.log H / 3 + Real.log (Real.log H) + cL)
    (hlam1 : lam ≤ 1 / 4 - 9 / 8 * Real.log H / H - 3 / 8 * Real.log (Real.log H) / H + 3 / H)
    (hlam2 : 1 / 4 - 3 * Real.log H / H ≤ lam)
    (hB : K * xstar = (T / L) ^ ((1 : ℝ) / 3))
    (hn : n ≤ xstar ^ 3 * K ^ 2 * (1 + 1 / H)) (hn0 : 0 ≤ n) (hCerr : 0 ≤ Cerr)
    (hsmall : 11 * D + 4 * H ≤ T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) / H) :
    2 * L * ((3 + lam) * n + π * K ^ 2 / (16 * (2 - lam)) + Cerr * n / L) + 11 * D + 4 * H ≤
      Cstar * T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) *
        (1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H +
          (cL / 2 + 7 + 2 * Cerr) / H) := by
  have hcore := core_expansion H L lam cL hF hL1 hL2 hlam1 hlam2
  obtain ⟨hcL, hH, hl1, hl2, hl3, hl4, hl5, hl6⟩ := hF
  have hHpos : 0 < H := by linarith
  have hx := xstar_pos
  have hxb := xstar_bounds
  have hLH : L ≤ H := by linarith
  have hLge : (2 / 3) * H ≤ L := by linarith
  have hlam3 : lam ≤ 3 / 10 := by
    have : 9 / 8 * Real.log H / H ≥ 0 := by positivity
    have : 3 / 8 * Real.log (Real.log H) / H ≥ 0 := by positivity
    have : 3 / H ≤ 1 / 20 := by rw [div_le_iff₀ hHpos]; linarith
    linarith
  have hlam0 : 0 ≤ lam := by
    have : 3 * Real.log H / H ≤ 1 / 4 := by rw [div_le_iff₀ hHpos]; linarith
    linarith
  have h2l : (0 : ℝ) < 2 - lam := by linarith
  obtain ⟨hX2, hLX2, hX2le⟩ := final_rpow T L H K hT hL0 hHpos hB hLge
  set Q := T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) with hQ
  have hQpos : 0 < Q := by positivity
  have hQH : 0 < Q / H := by positivity
  -- the main term
  have hmain : 2 * L * ((3 + lam) * n + π * K ^ 2 / (16 * (2 - lam))) ≤
      2 * (L * (K * xstar) ^ 2) * (Afun lam + (3 + lam) * xstar / H) := by
    have hK2 : π * K ^ 2 / (16 * (2 - lam)) = (K * xstar) ^ 2 * (π / (16 * (2 - lam) * xstar ^ 2)) := by
      field_simp
    have hn' : (3 + lam) * n ≤ (K * xstar) ^ 2 * ((3 + lam) * xstar * (1 + 1 / H)) := by
      have : (3 + lam) * n ≤ (3 + lam) * (xstar ^ 3 * K ^ 2 * (1 + 1 / H)) :=
        mul_le_mul_of_nonneg_left hn (by linarith)
      have e : (3 + lam) * (xstar ^ 3 * K ^ 2 * (1 + 1 / H)) =
          (K * xstar) ^ 2 * ((3 + lam) * xstar * (1 + 1 / H)) := by ring
      linarith
    have e : (K * xstar) ^ 2 * ((3 + lam) * xstar * (1 + 1 / H)) +
        (K * xstar) ^ 2 * (π / (16 * (2 - lam) * xstar ^ 2)) =
        (K * xstar) ^ 2 * (Afun lam + (3 + lam) * xstar / H) := by unfold Afun; ring
    have : (3 + lam) * n + π * K ^ 2 / (16 * (2 - lam)) ≤
        (K * xstar) ^ 2 * (Afun lam + (3 + lam) * xstar / H) := by rw [hK2]; linarith
    calc 2 * L * ((3 + lam) * n + π * K ^ 2 / (16 * (2 - lam)))
        ≤ 2 * L * ((K * xstar) ^ 2 * (Afun lam + (3 + lam) * xstar / H)) := by gcongr
      _ = 2 * (L * (K * xstar) ^ 2) * (Afun lam + (3 + lam) * xstar / H) := by ring
  -- the error term `2 C n`
  have herr : 2 * L * (Cerr * n / L) ≤ 6 * Cerr * (Q / H) := by
    have e1 : 2 * L * (Cerr * n / L) = 2 * Cerr * n := by field_simp
    rw [e1]
    have hx3 : xstar ^ 3 ≤ xstar ^ 2 := by
      have := pow_le_pow_of_le_one hx.le hxb.2 (show 2 ≤ 3 by norm_num); linarith
    have h1H : 1 / H ≤ 1 := by rw [div_le_one hHpos]; linarith
    have hn2 : n ≤ 2 * (K * xstar) ^ 2 := by
      calc n ≤ xstar ^ 3 * K ^ 2 * (1 + 1 / H) := hn
        _ ≤ xstar ^ 2 * K ^ 2 * 2 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hx3 (sq_nonneg K)) (by linarith)
              (by positivity) (by positivity)
        _ = 2 * (K * xstar) ^ 2 := by ring
    have h3 : n ≤ 3 * (Q / H) := by linarith
    have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * Cerr by positivity)
    linarith
  -- the term `(3 + λ) x_*/H`
  have hL13H : L ^ ((1 : ℝ) / 3) ≤ H ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hL0.le hLH (by norm_num)
  have hsec : 2 * (L * (K * xstar) ^ 2) * ((3 + lam) * xstar / H) ≤ 7 * (Q / H) := by
    rw [hLX2]
    have h1 : (3 + lam) * xstar ≤ 3.5 := by
      calc (3 + lam) * xstar ≤ 3.3 * 1 := mul_le_mul (by linarith) hxb.2 hx.le (by norm_num)
        _ ≤ 3.5 := by norm_num
    have h2 : 0 ≤ (3 + lam) * xstar := mul_nonneg (by linarith) hx.le
    calc 2 * (T ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) * ((3 + lam) * xstar / H)
        ≤ 2 * (T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3)) * (3.5 / H) := by gcongr
      _ = 7 * (Q / H) := by rw [hQ]; ring
  -- the core term
  have hcoreT : 2 * (L * (K * xstar) ^ 2) * Afun lam ≤ Cstar * Q *
      (1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H + (cL / 2 + 4) / H) := by
    rw [hLX2, hQ]
    calc 2 * (T ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) * Afun lam
        = T ^ ((2 : ℝ) / 3) * (2 * L ^ ((1 : ℝ) / 3) * Afun lam) := by ring
      _ ≤ T ^ ((2 : ℝ) / 3) * (Cstar * H ^ ((1 : ℝ) / 3) *
          (1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H + (cL / 2 + 4) / H)) := by
          gcongr
      _ = _ := by ring
  have hCs := Cstar_ge
  have hrest : 7 * (Q / H) + 6 * Cerr * (Q / H) + Q / H ≤ Cstar * Q * ((3 + 2 * Cerr) / H) := by
    rw [show Cstar * Q * ((3 + 2 * Cerr) / H) = (Cstar * (3 + 2 * Cerr)) * (Q / H) by ring]
    have : 7 + 6 * Cerr + 1 ≤ Cstar * (3 + 2 * Cerr) := by
      have := mul_le_mul_of_nonneg_right hCs (show (0 : ℝ) ≤ 3 + 2 * Cerr by positivity)
      linarith
    have e : 7 * (Q / H) + 6 * Cerr * (Q / H) + Q / H = (7 + 6 * Cerr + 1) * (Q / H) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this hQH.le
  have e1 : 2 * L * ((3 + lam) * n + π * K ^ 2 / (16 * (2 - lam)) + Cerr * n / L) =
      2 * L * ((3 + lam) * n + π * K ^ 2 / (16 * (2 - lam))) + 2 * L * (Cerr * n / L) := by ring
  have e2 : 2 * (L * (K * xstar) ^ 2) * (Afun lam + (3 + lam) * xstar / H) =
      2 * (L * (K * xstar) ^ 2) * Afun lam + 2 * (L * (K * xstar) ^ 2) * ((3 + lam) * xstar / H) := by ring
  have efin : Cstar * Q * (1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H +
      (cL / 2 + 7 + 2 * Cerr) / H) = Cstar * Q * (1 - 76 / 273 * Real.log H / H +
        32 / 91 * Real.log (Real.log H) / H + (cL / 2 + 4) / H) + Cstar * Q * ((3 + 2 * Cerr) / H) := by
    ring
  have hgoal : Cstar * T ^ ((2 : ℝ) / 3) * H ^ ((1 : ℝ) / 3) *
      (1 - 76 / 273 * Real.log H / H + 32 / 91 * Real.log (Real.log H) / H +
        (cL / 2 + 7 + 2 * Cerr) / H) = Cstar * Q * (1 - 76 / 273 * Real.log H / H +
          32 / 91 * Real.log (Real.log H) / H + (cL / 2 + 7 + 2 * Cerr) / H) := by
    rw [hQ]; ring
  rw [e1, hgoal, efin]
  have hsmall' : 11 * D + 4 * H ≤ Q / H := by rw [hQ]; exact hsmall
  linarith

end PrimesX6Aux
end X
end SpherePack
