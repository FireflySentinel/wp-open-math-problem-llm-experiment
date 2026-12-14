import SpherePack.Params

/-!
# The sequence `s_l` (7): `2 ≤ s_l ≤ k/2` for `l ≥ 2` and `∑_{h ≤ l} s_h ≤ 5 l + k²`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace PrimesAux

/-- `Σ_l = s_1 + ⋯ + s_l` -/
def Sig (k l : ℕ) : ℕ := ∑ h ∈ range l, sSeq k (h + 1)

lemma sSeq_one (k : ℕ) : sSeq k 1 = k := by rw [sSeq]
lemma sSeq_two (k : ℕ) : sSeq k 2 = k / 2 := by rw [sSeq]
lemma sSeq_succ (k l : ℕ) (hl : 2 ≤ l) :
    sSeq k (l + 1) = ⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  rw [show m + 2 + 1 = m + 3 by ring, sSeq]
  unfold Sig
  rw [← Fin.sum_univ_eq_sum_range (fun h => sSeq k (h + 1))]
  push_cast
  ring_nf

lemma Sig_succ (k l : ℕ) : Sig k (l + 1) = Sig k l + sSeq k (l + 1) := by
  unfold Sig; rw [sum_range_succ]

lemma Sig_one (k : ℕ) : Sig k 1 = k := by unfold Sig; simp [sSeq_one]
lemma Sig_two (k : ℕ) : Sig k 2 = k + k / 2 := by
  rw [Sig_succ, Sig_one, sSeq_two]

lemma ceil_le_add_one (x : ℚ) (hx : 0 ≤ x) : (⌈x⌉₊ : ℚ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le

/-- (7): `2 ≤ s_l`, `2 s_l ≤ k` and `4 Σ_l ≤ 3 k l` for `l ≥ 2` -/
theorem sSeq_bounds (k : ℕ) (hk : 16 ≤ k) (hke : Even k) :
    ∀ l, 2 ≤ l → 2 ≤ sSeq k l ∧ 2 * sSeq k l ≤ k ∧ 4 * Sig k l ≤ 3 * k * l := by
  obtain ⟨r, hr⟩ := hke
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    rw [sSeq_two, Sig_two]
    refine ⟨by omega, by omega, by omega⟩
  | succ l hl ih =>
    obtain ⟨_, _, hS⟩ := ih
    rw [sSeq_succ k l hl]
    have hSq : ((Sig k l : ℕ) : ℚ) / (2 * l) ≤ 3 * k / 8 := by
      have hl0 : (0 : ℚ) < l := by exact_mod_cast (show 0 < l by omega)
      rw [div_le_iff₀ (by positivity)]
      have : (4 * Sig k l : ℚ) ≤ 3 * k * l := by exact_mod_cast hS
      nlinarith
    have hpos : (0 : ℚ) < ((Sig k l : ℕ) : ℚ) / (2 * l) := by
      have h1 : 1 ≤ Sig k l := by
        have : Sig k 1 ≤ Sig k l := by
          unfold Sig; exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            (fun _ _ _ => Nat.zero_le _)
        rw [Sig_one] at this; omega
      have : (0 : ℚ) < ((Sig k l : ℕ) : ℚ) := by exact_mod_cast h1
      positivity
    have hc1 : 1 ≤ ⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ := Nat.one_le_iff_ne_zero.2
      (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact hpos)
    have hc2 : (⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ : ℚ) ≤ 3 * k / 8 + 1 :=
      (ceil_le_add_one _ hpos.le).trans (by linarith)
    have hkq : (16 : ℚ) ≤ k := by exact_mod_cast hk
    have hc3 : 2 * (⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ + 1) ≤ k := by
      have : (2 * ((⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ : ℚ) + 1) : ℚ) ≤ k := by linarith
      exact_mod_cast this
    refine ⟨by omega, hc3, ?_⟩
    rw [Sig_succ, sSeq_succ k l hl]
    have e : 3 * k * (l + 1) = 3 * k * l + 3 * k := by ring
    rw [e]
    omega

/-- `D_{l+1} ≤ D_l (1 + 1/(2l))` with `D_l = Σ_l - 4 l` -/
lemma Sig_rec (k l : ℕ) (hl : 2 ≤ l) :
    ((Sig k (l + 1) : ℝ) - 4 * (l + 1)) ≤ ((Sig k l : ℝ) - 4 * l) * (1 + 1 / (2 * l)) := by
  rw [Sig_succ, sSeq_succ k l hl]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hx : (0 : ℚ) ≤ ((Sig k l : ℕ) : ℚ) / (2 * l) := by positivity
  have hc := ceil_le_add_one _ hx
  have hcR : (⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ : ℝ) ≤ (Sig k l : ℝ) / (2 * l) + 1 := by
    have : ((⌈((Sig k l : ℕ) : ℚ) / (2 * l)⌉₊ : ℚ) : ℝ) ≤ ((((Sig k l : ℕ) : ℚ) / (2 * l) + 1 : ℚ) : ℝ) := by
      exact_mod_cast hc
    push_cast at this; exact this
  push_cast
  have e : ((Sig k l : ℝ) - 4 * l) * (1 + 1 / (2 * l)) = (Sig k l : ℝ) + (Sig k l : ℝ) / (2 * l) - 4 * l - 2 := by
    field_simp; ring
  rw [e]; linarith

/-- `Σ_l ≤ 5 l + k²` -/
theorem Sig_le (k : ℕ) (hk : 16 ≤ k) (hke : Even k) (l : ℕ) (hl : 1 ≤ l) :
    (Sig k l : ℝ) ≤ 5 * l + (k : ℝ) ^ 2 := by
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge l 2 with h1 | h2
  · have : l = 1 := by omega
    subst this; rw [Sig_one]; push_cast; nlinarith
  · -- squares of the positive part
    have key : ∀ m, 2 ≤ m → (max ((Sig k m : ℝ) - 4 * m) 0) ^ 2 ≤ 3 / 4 * (k : ℝ) ^ 2 * (2 * m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Sig_two]
        obtain ⟨r, hr⟩ := hke
        have : ((k + k / 2 : ℕ) : ℝ) = 3 * r := by
          rw [hr]; push_cast [show (r + r) / 2 = r by omega]; ring
        rw [this, hr]; push_cast
        rcases le_total (3 * (r : ℝ) - 4 * 2) 0 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      | succ m hm ih =>
        have hrec := Sig_rec k m hm
        have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        rcases le_total ((Sig k (m + 1) : ℝ) - 4 * (m + 1)) 0 with h | h
        · rw [max_eq_right h]
          have : (0 : ℝ) ≤ 3 / 4 * (k : ℝ) ^ 2 * (2 * (m + 1) - 1) := by
            apply mul_nonneg (by positivity); linarith
          nlinarith
        · rw [max_eq_left h]
          have hD : 0 < (Sig k m : ℝ) - 4 * m ∨ (Sig k (m + 1) : ℝ) - 4 * (m + 1) = 0 := by
            rcases lt_or_eq_of_le h with h' | h'
            · left
              by_contra hc
              have hc : (Sig k m : ℝ) - 4 * m ≤ 0 := not_lt.1 hc
              have : ((Sig k m : ℝ) - 4 * m) * (1 + 1 / (2 * m)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
              linarith
            · right; linarith
          rcases hD with hD | hD
          · rw [max_eq_left hD.le] at ih
            have h1 : ((Sig k (m + 1) : ℝ) - 4 * (m + 1)) ^ 2 ≤
                (((Sig k m : ℝ) - 4 * m) * (1 + 1 / (2 * m))) ^ 2 := pow_le_pow_left₀ h hrec 2
            have h2 : (((Sig k m : ℝ) - 4 * m) * (1 + 1 / (2 * m))) ^ 2 ≤
                3 / 4 * (k : ℝ) ^ 2 * (2 * m - 1) * (1 + 1 / (2 * m)) ^ 2 := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_right ih (by positivity)
            have h3 : (2 * (m : ℝ) - 1) * (1 + 1 / (2 * m)) ^ 2 ≤ 2 * (m + 1) - 1 := by
              have hm' : (0 : ℝ) < m := by linarith
              rw [show (1 : ℝ) + 1 / (2 * m) = (2 * m + 1) / (2 * m) by field_simp]
              rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
            have h4 : 3 / 4 * (k : ℝ) ^ 2 * (2 * m - 1) * (1 + 1 / (2 * m)) ^ 2 ≤
                3 / 4 * (k : ℝ) ^ 2 * (2 * (m + 1) - 1) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
            linarith
          · rw [hD]; have : (0 : ℝ) ≤ 3 / 4 * (k : ℝ) ^ 2 * (2 * (m + 1) - 1) := by
              apply mul_nonneg (by positivity); linarith
            nlinarith
    have hk2 := key l h2
    have hl0 : (2 : ℝ) ≤ l := by exact_mod_cast h2
    have hmax : max ((Sig k l : ℝ) - 4 * l) 0 ≤ (k : ℝ) ^ 2 + l := by
      have h0 : 0 ≤ max ((Sig k l : ℝ) - 4 * l) 0 := le_max_right _ _
      have : (max ((Sig k l : ℝ) - 4 * l) 0) ^ 2 ≤ ((k : ℝ) ^ 2 + l) ^ 2 := by nlinarith
      exact (sq_le_sq₀ h0 (by positivity)).1 this
    have := le_max_left ((Sig k l : ℝ) - 4 * l) 0
    linarith

end PrimesAux
end SpherePack
