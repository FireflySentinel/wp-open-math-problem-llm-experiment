import SpherePack.Params

/-!
# Properties (7) of the sequence s_l
-/

open Finset

noncomputable section
namespace SpherePack
namespace EntAux

/-- s_1 + ... + s_m -/
def sSum (k m : ℕ) : ℕ := ∑ h ∈ range m, sSeq k (h + 1)

lemma sSeq_one (k : ℕ) : sSeq k 1 = k := by rw [sSeq]

lemma sSeq_two (k : ℕ) : sSeq k 2 = k / 2 := by rw [sSeq]

lemma sSeq_succ3 (k l : ℕ) :
    sSeq k (l + 3) = ⌈((sSum k (l + 2) : ℕ) : ℚ) / (2 * (l + 2))⌉₊ + 1 := by
  rw [sSeq, sSum, Fin.sum_univ_eq_sum_range (fun h => sSeq k (h + 1))]

lemma sSum_succ (k m : ℕ) : sSum k (m + 1) = sSum k m + sSeq k (m + 1) := by
  simp [sSum, Finset.sum_range_succ]

lemma sSum_le (k m : ℕ) (h : ∀ h < m, sSeq k (h + 1) ≤ k) : sSum k m ≤ k * m := by
  unfold sSum
  calc ∑ h ∈ range m, sSeq k (h + 1) ≤ ∑ h ∈ range m, k :=
        Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.1 hi))
    _ = k * m := by simp [mul_comm]

lemma k_le_sSum (k m : ℕ) (hm : 1 ≤ m) : k ≤ sSum k m := by
  unfold sSum
  have : sSeq k (0 + 1) ≤ ∑ h ∈ range m, sSeq k (h + 1) :=
    Finset.single_le_sum (f := fun h => sSeq k (h + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  simpa [sSeq_one] using this

lemma sSeq_le_k (k : ℕ) (hk : 4 ≤ k) : ∀ l, sSeq k l ≤ k := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l, ih with
    | 0, _ => simp [sSeq]
    | 1, _ => simp [sSeq_one]
    | 2, _ => rw [sSeq_two]; omega
    | l + 3, ih =>
      rw [sSeq_succ3]
      have hS : sSum k (l + 2) ≤ k * (l + 2) :=
        sSum_le k (l + 2) (fun h hh => ih (h + 1) (by omega))
      have : ⌈((sSum k (l + 2) : ℕ) : ℚ) / (2 * (l + 2))⌉₊ ≤ k - 1 := by
        rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
        have h1 : ((sSum k (l + 2) : ℕ) : ℚ) ≤ k * (l + 2) := by exact_mod_cast hS
        have hk' : ((k - 1 : ℕ) : ℚ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hk']
        have h4 : (4 : ℚ) ≤ k := by exact_mod_cast hk
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ k - 2) (by positivity : (0 : ℚ) ≤ l + 2)]
      omega

lemma sSeq_le_km1 (k : ℕ) (hk : 4 ≤ k) (l : ℕ) (hl : 2 ≤ l) : sSeq k l ≤ k - 1 := by
  match l, hl with
  | 2, _ => rw [sSeq_two]; omega
  | l + 3, _ =>
    rw [sSeq_succ3]
    have hS : sSum k (l + 2) ≤ k * (l + 2) :=
      sSum_le k (l + 2) (fun h _ => sSeq_le_k k hk (h + 1))
    have : ⌈((sSum k (l + 2) : ℕ) : ℚ) / (2 * (l + 2))⌉₊ ≤ k - 2 := by
      rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
      have h1 : ((sSum k (l + 2) : ℕ) : ℚ) ≤ k * (l + 2) := by exact_mod_cast hS
      have hk' : ((k - 2 : ℕ) : ℚ) = k - 2 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hk']
      have h4 : (4 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ k - 4) (by positivity : (0 : ℚ) ≤ l + 2)]
    omega

lemma two_le_sSeq (k : ℕ) (hk : 4 ≤ k) (l : ℕ) (hl : 2 ≤ l) : 2 ≤ sSeq k l := by
  match l, hl with
  | 2, _ => rw [sSeq_two]; omega
  | l + 3, _ =>
    rw [sSeq_succ3]
    have hS : k ≤ sSum k (l + 2) := k_le_sSum k (l + 2) (by omega)
    have : 0 < ⌈((sSum k (l + 2) : ℕ) : ℚ) / (2 * (l + 2))⌉₊ := by
      rw [Nat.ceil_pos]
      have : (4 : ℚ) ≤ (sSum k (l + 2) : ℕ) := by exact_mod_cast le_trans hk hS
      positivity
    omega

/-- (7): 2 s_l - s̄_l ≥ 1 for l ≥ 2, in the form l + (s_1 + ... + s_l) ≤ 2 l s_l -/
lemma sSeq_key (k : ℕ) (hk : 16 ≤ k) (l : ℕ) (hl : 2 ≤ l) : l + sSum k l ≤ 2 * l * sSeq k l := by
  match l, hl with
  | 2, _ =>
    have : sSum k 2 = k + k / 2 := by
      simp [sSum, Finset.sum_range_succ, sSeq_one, sSeq_two]
    rw [this, sSeq_two]; omega
  | m + 3, _ =>
    rw [sSum_succ k (m + 2), show m + 2 + 1 = m + 3 from rfl]
    have hs := sSeq_succ3 k m
    set SS := sSum k (m + 2) with hSS
    set s := sSeq k (m + 3) with hsdef
    have hc := Nat.le_ceil (((SS : ℕ) : ℚ) / (2 * (m + 2)))
    have hsq : ((SS : ℕ) : ℚ) / (2 * (m + 2)) + 1 ≤ (s : ℚ) := by
      rw [hs]; push_cast; linarith
    have hSSle : ((SS : ℕ) : ℚ) ≤ (2 * (m + 2)) * ((s : ℚ) - 1) := by
      have := (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (m + 2))).1 (by linarith : ((SS : ℕ) : ℚ) / (2 * (m + 2)) ≤ (s : ℚ) - 1)
      linarith
    have : ((m + 3 : ℕ) : ℚ) + ((SS + s : ℕ) : ℚ) ≤ ((2 * (m + 3) * s : ℕ) : ℚ) := by
      push_cast
      have hs0 : (0 : ℚ) ≤ s := by positivity
      nlinarith
    exact_mod_cast this

end EntAux
end SpherePack
