import SpherePack.DigitAuxPsi

/-!
# Choice of the parameters (proof of Lemma 6.2, using Lemma 6.3) and the assembled statement (Lemma 6.2)
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

lemma hv_le_aux (p s Z m₀ σ : ℕ) (hp : 3 ≤ p) (hZ : Z + 1 ≤ m₀ + 2 * (p - 1)) :
    (((Z + s * (p - 1) - σ + (p - 2)) / (p - 1) : ℕ) : ℝ) ≤
      max 0 ((m₀ : ℝ) / ((p : ℝ) - 1) + ((s : ℝ) + 1) + 2 - (σ : ℝ) / ((p : ℝ) - 1)) := by
  have hd : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hdR : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases h : Z + s * (p - 1) ≤ σ
  · have e : Z + s * (p - 1) - σ + (p - 2) = p - 2 := by omega
    rw [e, Nat.div_eq_of_lt (by omega)]
    simp
  · push_neg at h
    have hN : ((Z + s * (p - 1) - σ + (p - 2) : ℕ) : ℝ) =
        Z + s * ((p : ℝ) - 1) - σ + ((p : ℝ) - 2) := by
      rw [Nat.cast_add, Nat.cast_sub h.le, Nat.cast_add, Nat.cast_mul, hd, h2]
    have hZR : (Z : ℝ) + 1 ≤ m₀ + 2 * ((p : ℝ) - 1) := by
      have : (Z : ℝ) + 1 ≤ (m₀ : ℝ) + 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hZ
      rw [hd] at this; exact this
    refine le_trans Nat.cast_div_le (le_trans ?_ (le_max_right _ _))
    rw [hN, hd, div_le_iff₀ hdR]
    have e : ((m₀ : ℝ) / ((p : ℝ) - 1) + ((s : ℝ) + 1) + 2 - (σ : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) - 1) =
        m₀ + (s + 3) * ((p : ℝ) - 1) - σ := by field_simp; ring
    rw [e]; linarith

lemma pk_q_ge (p k : ℕ) (hp : 3 ≤ p) (hk : (21 : ℝ) ≤ k) (hlk : 20 ≤ Real.log k) :
    2 ≤ (p : ℝ) ^ k * √(Real.log k / k) := by
  have hkR : (0 : ℝ) < k := by linarith
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpk : (k : ℝ) ≤ (p : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h2 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    linarith
  set q := √(Real.log k / k) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Real.log k / k := Real.sq_sqrt (div_nonneg (by linarith) hkR.le)
  set X := (p : ℝ) ^ k * q with hX
  have hX0 : 0 ≤ X := by positivity
  have e : X ^ 2 * k = ((p : ℝ) ^ k) ^ 2 * Real.log k := by
    rw [hX, mul_pow, hq2]; field_simp
  have h3 : ((p : ℝ) ^ k) ^ 2 ≥ (k : ℝ) ^ 2 := pow_le_pow_left₀ hkR.le hpk 2
  have h4 : X ^ 2 * k ≥ 20 * k * k := by rw [e]; nlinarith
  have h5 : X ^ 2 ≥ 20 * k := le_of_mul_le_mul_right (by linarith) hkR
  nlinarith

theorem main : ∃ (p₀ k₀ : ℕ) (c C : ℝ), 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ k : ℕ, k₀ ≤ k → ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ Real.log k / 10 → s ∣ k →
    ∀ (B : AddSubgroup (Fin k → GaloisField p k → ℤ)), (∀ f, f ∈ B ↔ ∀ i, ∑ x, f i x = 0) →
    ∃ (m : ℕ) (J : AddSubgroup (Fin k → GaloisField p k → ℤ))
      (ψ : (Fin k → GaloisField p k → ℤ) → (Fin m → Fin k → ZMod (p ^ s))),
      c * (p : ℝ) ^ (k - s) * √(Real.log k / k) ≤ m ∧
      J ≤ B ∧ (∀ f ∈ B, (p ^ k : ℤ) • f ∈ J) ∧
      (∀ f ∈ B, ψ ((p ^ k : ℤ) • f) = 0) ∧
      ((J.relIndex B : ℕ) : ℝ) ≤ (p : ℝ) ^ (C * k * ((p : ℝ) ^ k - 1)) ∧
      (∀ f ∈ J, ∀ g ∈ J, ψ (f + g) = ψ f + ψ g) ∧
      (∀ y, ∃ f ∈ J, ψ f = y) ∧
      (∀ a f, f ∈ J → (fun i x => f i (x - a)) ∈ J ∧ ψ (fun i x => f i (x - a)) = ψ f) ∧
      (∀ (c' : (GaloisField p k)ˣ) f, f ∈ J →
        (fun i x => f i ((c'⁻¹ : (GaloisField p k)ˣ) * x)) ∈ J) ∧
      (∀ (G : Finset (Fin m)) (c' : (GaloisField p k)ˣ) f, f ∈ J → (∀ g ∈ G, ψ f g = 0) →
        ∀ g ∈ G, ψ (fun i x => f i ((c'⁻¹ : (GaloisField p k)ˣ) * x)) g = 0) := by
  obtain ⟨k₁, C₁, hDE⟩ := DigitSum.digit_estimate
  refine ⟨3, k₁, 1 / 2, 2 * max C₁ 0, by norm_num, ?_⟩
  intro p _ hp3 k hk s hs2 hslog hsk B hB
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hlk : (20 : ℝ) ≤ Real.log k := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    linarith
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; norm_num at hlk
    · exact h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hlogk := Real.log_le_sub_one_of_pos hkR
  have hk21 : (21 : ℝ) ≤ k := by linarith
  have hsR : (s : ℝ) ≤ k / 10 := by linarith
  have hsk' : s ≤ k := by
    have : (s : ℝ) ≤ k := by linarith
    exact_mod_cast this
  haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk0.ne' (by omega)⟩
  have hs1R : (s : ℝ) + 1 ≤ Real.log k := by linarith
  obtain ⟨z₀, ⟨m₀, hz₀⟩, hz₀k, hcdf, hsum⟩ :=
    hDE p hp3 k hk ((s : ℝ) + 1) (by positivity) hs1R
  -- notation
  have hd0 : 0 < p - 1 := by omega
  have hdR : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hdRpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hps : p ≤ p ^ s := Nat.le_self_pow (by omega) p
  have hM0 : 0 < p ^ s - 1 := by omega
  have hP1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
  -- the low digit sums
  set T := (Icc 1 (p ^ k - 1)).filter (fun u => (DigitSum.sigma p u : ℝ) / (p - 1) ≤ z₀) with hT_def
  have hTc : ((range (p ^ k)).filter (fun u => (DigitSum.sigma p u : ℝ) / (p - 1) ≤ z₀)).card ≤
      T.card + 1 := by
    calc _ ≤ (insert 0 T).card := by
          apply Finset.card_le_card
          intro u hu
          rw [Finset.mem_filter, Finset.mem_range] at hu
          rcases Nat.eq_zero_or_pos u with h0 | h0
          · rw [h0]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rw [hT_def, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨h0, by omega⟩, hu.2⟩
      _ ≤ T.card + 1 := Finset.card_insert_le _ _
  have hPq : (p : ℝ) ^ k * √(Real.log k / k) ≤ T.card + 1 := by
    have h1 := hcdf
    unfold DigitSum.cdf at h1
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (((range (p ^ k)).filter (fun u => (DigitSum.sigma p u : ℝ) / (p - 1) ≤ z₀)).card : ℝ) ≤
        T.card + 1 := by exact_mod_cast hTc
    linarith
  -- a residue class mod p^s - 1
  have hMR0 : ((p ^ s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM0.ne'
  obtain ⟨y, hy, hUc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := T) (t := range (p ^ s - 1)) (f := fun u => u % (p ^ s - 1))
    (b := (T.card : ℝ) / ((p ^ s - 1 : ℕ) : ℝ))
    (fun u _ => Finset.mem_range.2 (Nat.mod_lt _ hM0)) ⟨0, Finset.mem_range.2 hM0⟩
    (by rw [Finset.card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
  rw [Finset.mem_range] at hy
  set U := T.filter (fun u => u % (p ^ s - 1) = y) with hU_def
  set Z := y % (p - 1) + (p - 1) * (m₀ / (p - 1) + 1) with hZ_def
  have hZexp : Z = y % (p - 1) + (p - 1) * (m₀ / (p - 1)) + (p - 1) := by rw [hZ_def]; ring
  have hmod : y % (p - 1) < p - 1 := Nat.mod_lt _ hd0
  have hmul : (p - 1) * (m₀ / (p - 1)) ≤ m₀ := Nat.mul_div_le m₀ (p - 1)
  have hm₀Z : m₀ ≤ Z := by
    have := Nat.lt_mul_div_succ m₀ hd0
    omega
  have hZm : Z + 1 ≤ m₀ + 2 * (p - 1) := by omega
  have hmemU : ∀ u ∈ U, (u ∈ Icc 1 (p ^ k - 1) ∧ (DigitSum.sigma p u : ℝ) / (p - 1) ≤ z₀) ∧
      u % (p ^ s - 1) = y := by
    intro u hu
    rw [hU_def, Finset.mem_filter, hT_def, Finset.mem_filter] at hu
    exact hu
  have hσ : ∀ u ∈ U, dsum p k u ≤ m₀ := by
    intro u hu
    obtain ⟨⟨hu1, hu2⟩, _⟩ := hmemU u hu
    rw [Finset.mem_Icc] at hu1
    rw [← sigma_eq_dsum (by omega) k u (by omega)]
    rw [hz₀, div_le_div_iff_of_pos_right hdRpos] at hu2
    exact_mod_cast hu2
  have hdM : ((p - 1 : ℕ) : ℤ) ∣ ((p ^ s - 1 : ℕ) : ℤ) := by
    have := Nat.sub_dvd_pow_sub_pow p 1 s
    rw [one_pow] at this
    exact_mod_cast this
  have hZd' : ((p - 1 : ℕ) : ℤ) ∣ (Z : ℤ) - (y : ℤ) := by
    have h1 : Z % (p - 1) = y % (p - 1) := by
      rw [hZ_def, Nat.add_mul_mod_self_left, Nat.mod_mod]
    exact (Nat.ModEq.dvd (show y ≡ Z [MOD (p - 1)] from h1.symm))
  have H : IHyp p k s Z U :=
    { hs := by omega
      hsP := by
        obtain ⟨t, ht⟩ := hsk
        rw [ht, pow_mul]
        have := Nat.sub_dvd_pow_sub_pow (p ^ s) 1 t
        rwa [one_pow] at this
      hU := fun u hu => (hmemU u hu).1.1
      hZ := fun u hu => le_trans (hσ u hu) hm₀Z
      hZd := fun u hu => by
        obtain ⟨⟨hu1, _⟩, hu3⟩ := hmemU u hu
        rw [Finset.mem_Icc] at hu1
        have h1 : ((p - 1 : ℕ) : ℤ) ∣ (u : ℤ) - (dsum p k u : ℤ) :=
          dsum_modEq (p := p) (k := k) u (by omega)
        have h3 : ((p ^ s - 1 : ℕ) : ℤ) ∣ (u : ℤ) - (y : ℤ) := by
          have h4 : y ≡ u [MOD (p ^ s - 1)] := by
            show y % (p ^ s - 1) = u % (p ^ s - 1)
            rw [hu3, Nat.mod_eq_of_lt hy]
          exact h4.dvd
        have h5 : ((p - 1 : ℕ) : ℤ) ∣ (Z : ℤ) - (dsum p k u : ℤ) := by
          have e : (Z : ℤ) - (dsum p k u : ℤ) = ((Z : ℤ) - y) + ((u : ℤ) - y) * (-1) +
              ((u : ℤ) - (dsum p k u : ℤ)) := by ring
          rw [e]
          exact dvd_add (dvd_add hZd' (Dvd.dvd.mul_right (dvd_trans hdM h3) _)) h1
        have hle : dsum p k u ≤ Z := le_trans (hσ u hu) hm₀Z
        have : ((Z - dsum p k u : ℕ) : ℤ) = (Z : ℤ) - (dsum p k u : ℤ) := by
          rw [Nat.cast_sub hle]
        rw [← this] at h5
        exact Int.natCast_dvd_natCast.1 h5
      hUmod := fun u hu u' hu' => by
        have h1 := (hmemU u hu).2
        have h2 := (hmemU u' hu').2
        have h4 : u' ≡ u [MOD (p ^ s - 1)] := by
          show u' % (p ^ s - 1) = u % (p ^ s - 1)
          rw [h1, h2]
        exact h4.dvd
      hk := fun u hu => by
        have h1 : (Z - dsum p k u) / (p - 1) ≤ Z / (p - 1) := Nat.div_le_div_right (Nat.sub_le _ _)
        have h2 : Z / (p - 1) = m₀ / (p - 1) + 1 := by
          rw [hZ_def, Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt hmod, zero_add]
        have h3 : ((m₀ / (p - 1) : ℕ) : ℝ) ≤ z₀ := by
          rw [hz₀, ← hdR]; exact Nat.cast_div_le
        have h4 : (((Z - dsum p k u) / (p - 1) + s : ℕ) : ℝ) ≤ k := by
          have h5 : (((Z - dsum p k u) / (p - 1) : ℕ) : ℝ) ≤ ((m₀ / (p - 1) : ℕ) : ℝ) + 1 := by
            have : (Z - dsum p k u) / (p - 1) ≤ m₀ / (p - 1) + 1 := by omega
            exact_mod_cast this
          push_cast
          linarith
        exact_mod_cast h4 }
  obtain ⟨J, ψ, hJB, hpk, hψpk, hidx, hadd, hsurj, htr, hmulJ, hG⟩ := construct H B hB
  refine ⟨U.card, J, ψ, ?_, hJB, hpk, hψpk, ?_, hadd, hsurj, htr, hmulJ, hG⟩
  · -- the number of output groups
    have hX2 := pk_q_ge p k hp3 hk21 hlk
    set X := (p : ℝ) ^ k * √(Real.log k / k) with hX
    have hps' : (p : ℝ) ^ (k - s) * (p : ℝ) ^ s = (p : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hsk']
    have hMR : ((p ^ s - 1 : ℕ) : ℝ) = (p : ℝ) ^ s - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hMpos : (0 : ℝ) < ((p ^ s - 1 : ℕ) : ℝ) := by exact_mod_cast hM0
    have hps0 : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    have h1 : (X - 1) / (p : ℝ) ^ s ≤ (T.card : ℝ) / ((p ^ s - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hps0 hMpos]
      have hT1 : X - 1 ≤ T.card := by linarith
      have hM' : ((p ^ s - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ s := by rw [hMR]; linarith
      calc (X - 1) * ((p ^ s - 1 : ℕ) : ℝ) ≤ (T.card : ℝ) * ((p ^ s - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hT1 hMpos.le
        _ ≤ (T.card : ℝ) * (p : ℝ) ^ s := mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _)
    have h2 : 1 / 2 * (p : ℝ) ^ (k - s) * √(Real.log k / k) ≤ (X - 1) / (p : ℝ) ^ s := by
      rw [le_div_iff₀ hps0]
      have e : 1 / 2 * (p : ℝ) ^ (k - s) * √(Real.log k / k) * (p : ℝ) ^ s = X / 2 := by
        rw [hX, ← hps']; ring
      rw [e]; linarith
    have h3 : (T.card : ℝ) / ((p ^ s - 1 : ℕ) : ℝ) ≤ U.card := by
      have := hUc
      rw [hU_def]; exact this
    linarith
  · -- the index
    set S := ∑ v ∈ Icc 1 (p ^ k - 1), min (hv p k s Z v) k with hS_def
    have hsum' : (∑ u ∈ range (p ^ k), max 0 (z₀ + ((s : ℝ) + 1) + 2 -
        (DigitSum.sigma p u : ℝ) / (p - 1))) ≤ C₁ * (p : ℝ) ^ k := by
      rw [div_le_iff₀ (by positivity)] at hsum; exact hsum
    have hSR : (S : ℝ) ≤ C₁ * (p : ℝ) ^ k := by
      rw [hS_def, Nat.cast_sum]
      refine le_trans ?_ hsum'
      refine le_trans (Finset.sum_le_sum (fun v hv' => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg
        (fun v hv' => by rw [Finset.mem_Icc] at hv'; rw [Finset.mem_range]; omega)
        (fun v _ _ => le_max_left _ _))
      rw [Finset.mem_Icc] at hv'
      have h1 : ((min (hv p k s Z v) k : ℕ) : ℝ) ≤ (hv p k s Z v : ℝ) := by
        exact_mod_cast min_le_left _ _
      have h2 := hv_le_aux p s Z m₀ (dsum p k v) hp3 hZm
      rw [sigma_eq_dsum (by omega) k v (by omega), hz₀]
      exact le_trans h1 h2
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    have hPk2 : (2 : ℝ) ≤ (p : ℝ) ^ k := by
      have : (3 : ℝ) ≤ (p : ℝ) ^ k := le_trans hpR (by
        have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) (show 1 ≤ k by omega)
        rwa [pow_one] at this)
      linarith
    have hSC : (S : ℝ) ≤ 2 * max C₁ 0 * ((p : ℝ) ^ k - 1) := by
      have h1 : C₁ * (p : ℝ) ^ k ≤ max C₁ 0 * (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : max C₁ 0 * (p : ℝ) ^ k ≤ max C₁ 0 * (2 * ((p : ℝ) ^ k - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
      linarith
    have hexp : ((k * S : ℕ) : ℝ) ≤ 2 * max C₁ 0 * k * ((p : ℝ) ^ k - 1) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hSC hkR.le
      linarith
    calc ((J.relIndex B : ℕ) : ℝ) ≤ ((p ^ (k * S) : ℕ) : ℝ) := by exact_mod_cast hidx
      _ = (p : ℝ) ^ ((k * S : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ (p : ℝ) ^ (2 * max C₁ 0 * k * ((p : ℝ) ^ k - 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp

end DigitAux
end SpherePack
