import SpherePack.PrimesGreedy
import SpherePack.PrimesAsym

/-!
# Consequences of the parameter choice (§2.1) used by both `good_exists` and `good_facts`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace PrimesAux

lemma sum_klog_ge (c : Config) (P : ℝ) (hP : 0 < P) (hp : ∀ j, P ≤ c.p j) :
    (c.n : ℝ) * c.k * Real.log P ≤ ∑ j, (c.k : ℝ) * Real.log (c.p j) := by
  calc (c.n : ℝ) * c.k * Real.log P = ∑ _j : Fin c.n, (c.k : ℝ) * Real.log P := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ j, (c.k : ℝ) * Real.log (c.p j) := by
        apply sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hP (hp j)) (by positivity)

lemma logM_eq (c : Config) : Real.log (c.M : ℝ) = ∑ j, (c.k : ℝ) * Real.log (c.p j) := by
  unfold Config.M; push_cast
  rw [Real.log_prod (fun j _ => by
    have : (0 : ℝ) < c.p j := by exact_mod_cast (c.prime j).pos
    positivity)]
  apply sum_congr rfl; intro j _; rw [Real.log_pow]

set_option maxHeartbeats 1000000 in
/-- the common consequences of §2.1 -/
theorem core (T x P : ℝ) (c : Config) (Ly : Layers)
    (hT16 : 16 ≤ T) (hlogT : 1 ≤ Real.log T) (hℓ : Real.log (T ^ 400) = 400 * Real.log T)
    (hx3 : x ^ 3 = T / Real.log (T ^ 400)) (hx40 : 40 ≤ x) (hxT : x ≤ T / 4)
    (hk : c.k = 2 * ⌊x / 2⌋₊) (hXP : T ^ 400 ≤ P) (hPX : P ≤ T ^ 400 * Real.log (T ^ 400) ^ 2)
    (hp : ∀ j, P ≤ c.p j ∧ (c.p j : ℝ) ≤ P * (1 + 1 / c.k))
    (hsum : ∑ j, (c.k : ℝ) * Real.log (c.p j) ≤ T - 10 * c.k * Real.log P)
    (hs : ∀ l, Ly.s l = sSeq c.k l) (hg1 : Ly.g 1 = 1)
    (hgl : ∀ l, 2 ≤ l → Ly.g l = ⌊P ^ ((c.k : ℝ) - Ly.s l) / T ^ (4 : ℕ)⌋₊) :
    16 ≤ c.k ∧ (c.k : ℝ) ≤ x ∧ x / 2 ≤ c.k ∧ Even c.k ∧
    400 * Real.log T ≤ Real.log P ∧ Real.log P ≤ 800 * Real.log T ∧
    (c.n : ℝ) * c.k * Real.log P ≤ T ∧ (c.n : ℝ) ≤ T ∧
    40 * T ≤ P ∧ 2 ≤ P ∧
    (c.n : ℝ) * P ^ (c.k - 2) / (P ^ c.k - 1) ≤ 1 / 2 ∧ 2 * (c.n : ℝ) / (P ^ c.k - 1) ≤ 1 / 10 ∧
    (∀ l, 2 ≤ l → 2 ≤ Ly.s l ∧ 2 * Ly.s l ≤ c.k) ∧
    (∀ l, 2 ≤ l → (Ly.g l : ℝ) ≤ P ^ (c.k - 2) ∧ 1 ≤ Ly.g l ∧
      P ^ ((c.k : ℝ) - Ly.s l) / (2 * T ^ 4) ≤ Ly.g l ∧
      (Ly.g l : ℝ) ≤ P ^ ((c.k : ℝ) - Ly.s l) / T ^ 4) := by
  obtain ⟨hkx, hxk, hk16, hkev⟩ := k_facts x hx40
  rw [← hk] at hkx hxk hk16 hkev
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  -- P is large
  have hT3 : T ^ 3 ≤ T ^ 400 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT2 : 40 ≤ T ^ 2 := by nlinarith only [hT16]
  have h40T3 : 40 * T ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; nlinarith only [hT2, hT0]
  have h40T : 40 * T ≤ P := by linarith
  have hP2 : 2 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  -- L
  have hL1 : 400 * Real.log T ≤ Real.log P := by
    rw [← hℓ]; exact Real.log_le_log (by positivity) hXP
  have hL2 : Real.log P ≤ 800 * Real.log T := by
    have h1 := Real.log_le_log hP0 hPX
    have hℓpos : 0 < Real.log (T ^ 400) := by rw [hℓ]; linarith
    have hT400 : T ^ 400 ≠ 0 := (pow_pos hT0 400).ne'
    rw [Real.log_mul hT400 (pow_pos hℓpos 2).ne', hℓ, Real.log_pow] at h1
    have h2 := log_le_half (400 * Real.log T) (by linarith)
    push_cast at h1
    linarith
  have hk1 : (1 : ℝ) ≤ c.k := by exact_mod_cast (show 1 ≤ c.k by omega)
  have hL400 : (400 : ℝ) ≤ Real.log P := by linarith
  have hkL : 1 ≤ (c.k : ℝ) * Real.log P := by nlinarith only [hk1, hL400]
  -- n
  have hnkL : (c.n : ℝ) * c.k * Real.log P ≤ T := by
    have := sum_klog_ge c P hP0 (fun j => (hp j).1)
    linarith
  have hn0 : (0 : ℝ) ≤ c.n := by positivity
  have hnT : (c.n : ℝ) ≤ T := by
    have e : (c.n : ℝ) * c.k * Real.log P = (c.n : ℝ) * ((c.k : ℝ) * Real.log P) := by ring
    rw [e] at hnkL
    nlinarith only [hnkL, hkL, hn0]
  -- powers of P
  have hk2 : 2 ≤ c.k := by omega
  have hPk : P ^ c.k = P ^ (c.k - 2) * P ^ 2 := by rw [← pow_add]; congr 1; omega
  have hPk2 : 1 ≤ P ^ (c.k - 2) := one_le_pow₀ (by linarith)
  have hP2' : 40 * T * P ≤ P ^ 2 := by nlinarith only [h40T, hP0]
  have hP80 : 80 * T ≤ P ^ 2 := by nlinarith only [hP2', hP2, hT0]
  have hPkb : P ^ 2 ≤ P ^ c.k := by rw [hPk]; nlinarith only [hPk2, sq_nonneg P]
  have hPka : 1 < P ^ c.k - 1 + 1 := by nlinarith only [hPkb, hP80, hT1]
  have hr : (c.n : ℝ) * P ^ (c.k - 2) / (P ^ c.k - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (c.n : ℝ) * P ^ (c.k - 2) ≤ T * P ^ (c.k - 2) := mul_le_mul_of_nonneg_right hnT (by positivity)
    have h2 : P ^ (c.k - 2) * (80 * T) ≤ P ^ (c.k - 2) * P ^ 2 := mul_le_mul_of_nonneg_left hP80 (by positivity)
    have h3 : 1 ≤ T * P ^ (c.k - 2) := by nlinarith only [hT1, hPk2]
    rw [hPk]
    nlinarith only [h1, h2, h3]
  have hδ : 2 * (c.n : ℝ) / (P ^ c.k - 1) ≤ 1 / 10 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- the sequence s
  have hsb : ∀ l, 2 ≤ l → 2 ≤ Ly.s l ∧ 2 * Ly.s l ≤ c.k := by
    intro l hl
    obtain ⟨h1, h2, _⟩ := sSeq_bounds c.k hk16 hkev l hl
    rw [hs]; exact ⟨h1, h2⟩
  refine ⟨hk16, hkx, hxk, hkev, hL1, hL2, hnkL, hnT, h40T, hP2, hr, hδ, hsb, ?_⟩
  intro l hl
  obtain ⟨hs2, hsk⟩ := hsb l hl
  have hs2R : (2 : ℝ) ≤ Ly.s l := by exact_mod_cast hs2
  have hskR : 2 * (Ly.s l : ℝ) ≤ c.k := by exact_mod_cast hsk
  have hk16R : (16 : ℝ) ≤ c.k := by exact_mod_cast hk16
  have hT4 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hT1
  have hy0 : 0 ≤ P ^ ((c.k : ℝ) - Ly.s l) / T ^ 4 := by positivity
  have hfl := Nat.floor_le hy0
  have hP8 : P ^ (8 : ℝ) ≤ P ^ ((c.k : ℝ) - Ly.s l) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hP8
  have hPT : T ^ 8 ≤ P ^ 8 := pow_le_pow_left₀ hT0.le (by linarith) 8
  have hT8 : 2 * T ^ 4 ≤ T ^ 8 := by
    have e : T ^ 8 = T ^ 4 * T ^ 4 := by ring
    have h16 : (16 : ℝ) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) hT16 4
    rw [e]; nlinarith only [h16, hT4]
  have hy2 : 2 ≤ P ^ ((c.k : ℝ) - Ly.s l) / T ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [hgl l hl]
  refine ⟨?_, ?_, ?_, hfl⟩
  · calc (⌊P ^ ((c.k : ℝ) - Ly.s l) / T ^ 4⌋₊ : ℝ) ≤ P ^ ((c.k : ℝ) - Ly.s l) / T ^ 4 := hfl
      _ ≤ P ^ ((c.k : ℝ) - Ly.s l) := div_le_self (by positivity) hT4
      _ ≤ P ^ ((c.k : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = P ^ (c.k - 2) := by
          rw [← Real.rpow_natCast]; congr 1; rw [Nat.cast_sub hk2]; norm_num
  · rw [Nat.one_le_floor_iff]; linarith
  · have := floor_ge_half _ hy2
    calc P ^ ((c.k : ℝ) - Ly.s l) / (2 * T ^ 4) = (P ^ ((c.k : ℝ) - Ly.s l) / T ^ 4) / 2 := by
          field_simp
      _ ≤ _ := this

end PrimesAux
end SpherePack
