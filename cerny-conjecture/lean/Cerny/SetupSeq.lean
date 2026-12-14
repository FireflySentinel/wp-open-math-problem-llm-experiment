import Cerny.AsymBase

/-!
# Section 2.2 along the sequence: choosing P, L, v, e and J
-/

open Filter Topology Finset

namespace Cerny

universe u

/-- J / 8^J is eventually small. -/
lemma eventually_J_small (ε : ℝ) (hε : 0 < ε) : ∃ J0 : ℕ, ∀ J ≥ J0, (J : ℝ) ≤ ε * 8 ^ J := by
  obtain ⟨J0, hJ0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨J0, fun J hJ => ?_⟩
  have h1 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : ((1 : ℝ) / 4) ^ J ≤ (1 / 4) ^ J0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
  have h3 : (8 : ℝ) ^ J = 2 ^ J * 4 ^ J := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
  have h4 : (4 : ℝ) ^ J * (1 / 4) ^ J = 1 := by rw [← mul_pow]; norm_num
  have h5 : (0 : ℝ) < 4 ^ J := by positivity
  have h6 : (1 : ℝ) ≤ ε * 4 ^ J := by
    have : (1 / 4 : ℝ) ^ J < ε := lt_of_le_of_lt h2 hJ0
    nlinarith
  rw [h3]
  have h7 : (0 : ℝ) ≤ 2 ^ J := by positivity
  nlinarith

/-- Nat.log 2 tends to infinity. -/
lemma log2_ge (N : ℕ) : ∃ X0 : ℕ, ∀ X ≥ X0, N ≤ Nat.log 2 X := by
  refine ⟨2 ^ N, fun X hX => ?_⟩
  exact Nat.le_log_of_pow_le (by norm_num) hX

variable (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ)

/-- The data of Section 2.2 along the sequence. -/
theorem setup_seq (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop) (t : ℕ → ℕ)
    (ht : Tendsto (fun k => (t k : ℝ) / (A.n k : ℝ) ^ 2) (𝓕 : Filter ℕ) (𝓝 0)) :
    ∃ (Su : ∀ k, Setup (A.δ k)) (J : ℕ → ℕ),
      (∀ M : ℝ, ∀ᶠ k in (𝓕 : Filter ℕ), M * A.n k ≤ (Su k).P) ∧
      (∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).e : ℝ) ≤ ε * A.n k) ∧
      (∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).B : ℝ) ≤ ε * (A.n k : ℝ) ^ 2) ∧
      (∀ k, t k ≤ (Su k).L) ∧
      (∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ J k) ∧
      (∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
        (2 : ℝ) ^ (J k) * J k * (Su k).B ≤ ε * (A.n k : ℝ) ^ 2) := by
  classical
  -- basic sequences
  set n := A.n with hn
  have hn_ge : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ n k := fun N =>
    hbig.eventually (eventually_ge_atTop N)
  let P : ℕ → ℕ := fun k => n k * (Nat.sqrt (n k) + 1)
  let L0 : ℕ → ℕ := fun k => max (P k) (t k)
  let X : ℕ → ℕ := fun k => n k ^ 2 / (L0 k + P k)
  let K : ℕ → ℕ := fun k => max 1 (Nat.log 2 (X k) / 2)
  have hPn : ∀ k, Fintype.card (A.Q k) - 1 ≤ P k := by
    intro k
    show Fintype.card (A.Q k) - 1 ≤ n k * (Nat.sqrt (n k) + 1)
    have : n k = Fintype.card (A.Q k) := rfl
    calc Fintype.card (A.Q k) - 1 ≤ n k := by rw [this]; omega
      _ ≤ n k * (Nat.sqrt (n k) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hex : ∀ k, ∃ Su : Setup (A.δ k), Su.P = P k ∧ L0 k ≤ Su.L ∧
      Su.L ≤ 2 ^ K k * (L0 k + P k) ∧ K k * Su.e ≤ Fintype.card (A.Q k) ∧
      Dmax (A.δ k) Su.L + Su.m = Fintype.card (A.Q k) :=
    fun k => exists_setup (δ := A.δ k) (P k) (L0 k) (K k) (hPn k) (le_max_left _ _)
  choose Su hSuP hSuL0 hSuL hSue hSuD using hex
  have hnR : ∀ k, (0 : ℝ) ≤ n k := fun k => Nat.cast_nonneg _
  -- P / n → ∞
  have hP_big : ∀ M : ℝ, ∀ᶠ k in (𝓕 : Filter ℕ), M * n k ≤ P k := by
    intro M
    obtain ⟨N, hN⟩ : ∃ N : ℕ, M ≤ N := exists_nat_ge M
    filter_upwards [hn_ge (N * N)] with k hk
    have hs : N ≤ Nat.sqrt (n k) := Nat.le_sqrt.2 hk
    have hsR : (N : ℝ) ≤ Nat.sqrt (n k) := by exact_mod_cast hs
    show M * n k ≤ ((n k * (Nat.sqrt (n k) + 1) : ℕ) : ℝ)
    push_cast
    nlinarith [hnR k]
  -- P = o(n²)
  have hP_small : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), (P k : ℝ) ≤ ε * (n k : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 / ε ^ 2 ≤ N := exists_nat_ge _
    filter_upwards [hn_ge (N + 1)] with k hk
    set s := Nat.sqrt (n k) with hsdef
    have hs2 : s * s ≤ n k := Nat.sqrt_le (n k)
    have hs1 : 1 ≤ s := Nat.le_sqrt.2 (by omega)
    have hs2R : (s : ℝ) * s ≤ n k := by exact_mod_cast hs2
    have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hnN : (N : ℝ) + 1 ≤ n k := by exact_mod_cast hk
    have h4 : 4 ≤ ε ^ 2 * n k := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 hN
      nlinarith
    have hsq : ((s : ℝ) + 1) ^ 2 ≤ (ε * n k) ^ 2 := by nlinarith
    have hlin : (s : ℝ) + 1 ≤ ε * n k := by
      have h0 : (0 : ℝ) ≤ ε * n k := by positivity
      nlinarith [sq_nonneg ((s : ℝ) + 1 - ε * n k), sq_nonneg ((s : ℝ) + 1 + ε * n k)]
    show ((n k * (s + 1) : ℕ) : ℝ) ≤ ε * (n k : ℝ) ^ 2
    push_cast
    nlinarith [hnR k]
  -- t = o(n²)
  have ht_small : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), (t k : ℝ) ≤ ε * (n k : ℝ) ^ 2 := by
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε), hn_ge 1] with k hk hk1
    have hpos : (0 : ℝ) < (n k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n k := by exact_mod_cast hk1
      positivity
    rw [div_lt_iff₀ hpos] at hk
    exact hk.le
  -- L0 + P = o(n²)
  have hLP_small : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((L0 k + P k : ℕ) : ℝ) ≤ ε * (n k : ℝ) ^ 2 := by
    intro ε hε
    filter_upwards [hP_small (ε / 3) (by positivity), ht_small (ε / 3) (by positivity)] with k h1 h2
    have : ((L0 k : ℕ) : ℝ) ≤ P k + t k := by
      have : L0 k ≤ P k + t k := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      exact_mod_cast this
    push_cast
    linarith
  -- X → ∞
  have hX_big : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ X k := by
    intro N
    filter_upwards [hLP_small (1 / (N + 1)) (by positivity), hn_ge 1] with k hk hk1
    show N ≤ n k ^ 2 / (L0 k + P k)
    have hpos : 0 < L0 k + P k := by
      have : 1 ≤ P k := Nat.one_le_iff_ne_zero.2 (by
        simp only [P]; apply Nat.mul_ne_zero <;> omega)
      omega
    rw [Nat.le_div_iff_mul_le hpos]
    have h1 : (N : ℝ) * ((L0 k + P k : ℕ) : ℝ) ≤ (n k : ℝ) ^ 2 := by
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ N)
      calc (N : ℝ) * ((L0 k + P k : ℕ) : ℝ) ≤ N * (1 / (N + 1) * (n k : ℝ) ^ 2) := this
        _ ≤ (n k : ℝ) ^ 2 := by
          rw [← mul_assoc]
          have : (N : ℝ) * (1 / (N + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one hN1]; linarith
          nlinarith [sq_nonneg (n k : ℝ)]
    exact_mod_cast h1
  -- K → ∞ and K = log/2 eventually
  have hK_big : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ K k ∧ K k = Nat.log 2 (X k) / 2 := by
    intro N
    obtain ⟨X0, hX0⟩ := log2_ge (2 * N + 2)
    filter_upwards [hX_big X0] with k hk
    have := hX0 (X k) hk
    constructor
    · show N ≤ max 1 (Nat.log 2 (X k) / 2); omega
    · show max 1 (Nat.log 2 (X k) / 2) = Nat.log 2 (X k) / 2; omega
  -- e = o(n)
  have he_small : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).e : ℝ) ≤ ε * n k := by
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ε ≤ N := exists_nat_ge _
    filter_upwards [hK_big (N + 1)] with k hk
    have h1 : ((K k * (Su k).e : ℕ) : ℝ) ≤ n k := by exact_mod_cast hSue k
    push_cast at h1
    have hK : (N : ℝ) + 1 ≤ K k := by exact_mod_cast hk.1
    have hεN : 1 ≤ ε * (N + 1) := by
      have := (div_le_iff₀ hε).1 hN
      nlinarith
    have he0 : (0 : ℝ) ≤ (Su k).e := Nat.cast_nonneg _
    nlinarith
  -- L = o(n²)
  have hL_small : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).L : ℝ) ≤ ε * (n k : ℝ) ^ 2 := by
    intro ε hε
    filter_upwards [hLP_small (ε ^ 2) (by positivity), hK_big 1, hn_ge 1] with k h1 hk hk1
    have hXne : X k ≠ 0 := by
      intro h0; have := hk.2; rw [h0] at this; simp at this; omega
    have h4K : 2 ^ (2 * K k) ≤ X k := by
      calc 2 ^ (2 * K k) ≤ 2 ^ Nat.log 2 (X k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ X k := Nat.pow_log_le_self 2 hXne
    have hXmul : X k * (L0 k + P k) ≤ n k ^ 2 := Nat.div_mul_le_self _ _
    have hLsq : (Su k).L * (Su k).L ≤ n k ^ 2 * (L0 k + P k) := by
      have h2 := hSuL k
      calc (Su k).L * (Su k).L ≤ (2 ^ K k * (L0 k + P k)) * (2 ^ K k * (L0 k + P k)) :=
            Nat.mul_le_mul h2 h2
        _ = 2 ^ (2 * K k) * (L0 k + P k) * (L0 k + P k) := by ring
        _ ≤ X k * (L0 k + P k) * (L0 k + P k) := by gcongr
        _ ≤ n k ^ 2 * (L0 k + P k) := Nat.mul_le_mul_right _ hXmul
    have hLsqR : ((Su k).L : ℝ) * (Su k).L ≤ (n k : ℝ) ^ 2 * ((L0 k + P k : ℕ) : ℝ) := by
      exact_mod_cast hLsq
    have h3 : ((Su k).L : ℝ) * (Su k).L ≤ (ε * (n k : ℝ) ^ 2) * (ε * (n k : ℝ) ^ 2) := by
      calc _ ≤ (n k : ℝ) ^ 2 * ((L0 k + P k : ℕ) : ℝ) := hLsqR
        _ ≤ (n k : ℝ) ^ 2 * (ε ^ 2 * (n k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hL0 : (0 : ℝ) ≤ (Su k).L := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ ε * (n k : ℝ) ^ 2 := by positivity
    nlinarith
  -- B = o(n²)
  have hB_small : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).B : ℝ) ≤ ε * (n k : ℝ) ^ 2 := by
    intro ε hε
    filter_upwards [hL_small (ε / 2) (by positivity), hP_small (ε / 2) (by positivity)] with k h1 h2
    show (((Su k).L + (Su k).P : ℕ) : ℝ) ≤ _
    rw [hSuP k]
    push_cast
    linarith
  -- J
  let J : ℕ → ℕ := fun k => Nat.log 2 (n k ^ 2 / (Su k).B) / 4
  have hBpos : ∀ k, 1 ≤ n k → 0 < (Su k).B := by
    intro k hk
    show 0 < (Su k).L + (Su k).P
    rw [hSuP k]
    have : 1 ≤ P k := Nat.one_le_iff_ne_zero.2 (by simp only [P]; apply Nat.mul_ne_zero <;> omega)
    omega
  have hY_big : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ n k ^ 2 / (Su k).B := by
    intro N
    filter_upwards [hB_small (1 / (N + 1)) (by positivity), hn_ge 1] with k hk hk1
    rw [Nat.le_div_iff_mul_le (hBpos k hk1)]
    have h1 : (N : ℝ) * ((Su k).B : ℝ) ≤ (n k : ℝ) ^ 2 := by
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      calc (N : ℝ) * ((Su k).B : ℝ) ≤ N * (1 / (N + 1) * (n k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ (n k : ℝ) ^ 2 := by
          rw [← mul_assoc]
          have : (N : ℝ) * (1 / (N + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one hN1]; linarith
          nlinarith [sq_nonneg (n k : ℝ)]
    exact_mod_cast h1
  have hJ_big : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ J k := by
    intro N
    obtain ⟨Y0, hY0⟩ := log2_ge (4 * N)
    filter_upwards [hY_big Y0] with k hk
    have := hY0 _ hk
    show N ≤ Nat.log 2 (n k ^ 2 / (Su k).B) / 4
    omega
  have hJB : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (2 : ℝ) ^ (J k) * J k * (Su k).B ≤ ε * (n k : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨J0, hJ0⟩ := eventually_J_small ε hε
    filter_upwards [hJ_big J0, hY_big 1, hn_ge 1] with k hk hY hk1
    have hYne : n k ^ 2 / (Su k).B ≠ 0 := by omega
    have h16 : 16 ^ J k * (Su k).B ≤ n k ^ 2 := by
      calc 16 ^ J k * (Su k).B = 2 ^ (4 * J k) * (Su k).B := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ Nat.log 2 (n k ^ 2 / (Su k).B) * (Su k).B := by
            gcongr
            show 4 * (Nat.log 2 (n k ^ 2 / (Su k).B) / 4) ≤ _
            omega
        _ ≤ (n k ^ 2 / (Su k).B) * (Su k).B := by gcongr; exact Nat.pow_log_le_self 2 hYne
        _ ≤ n k ^ 2 := Nat.div_mul_le_self _ _
    have h16R : (16 : ℝ) ^ J k * (Su k).B ≤ (n k : ℝ) ^ 2 := by exact_mod_cast h16
    have hJ := hJ0 (J k) hk
    have hB0 : (0 : ℝ) ≤ (Su k).B := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ 2 ^ J k := by positivity
    calc (2 : ℝ) ^ J k * J k * (Su k).B ≤ 2 ^ J k * (ε * 8 ^ J k) * (Su k).B := by gcongr
      _ = ε * ((16 : ℝ) ^ J k * (Su k).B) := by
          rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring
      _ ≤ ε * (n k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h16R hε.le
  refine ⟨Su, J, ?_, he_small, hB_small, fun k => (le_max_right _ _).trans (hSuL0 k), hJ_big, hJB⟩
  intro M
  filter_upwards [hP_big M] with k hk
  rw [hSuP k]; exact hk

end Cerny
