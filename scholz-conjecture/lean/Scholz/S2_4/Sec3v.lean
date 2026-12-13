module

public import Scholz.S2_4.Sec3u

@[expose] public section

/-!
# 窗口上的 γ、β

D = S_i，X = 2^D，E = D / 2^60。
* γ_s = paths_s · 2^{D(s+1)+E} / 2^n（整除，故恰为整数）；
* β_s = 2^E X^s − Σ_{t<s} γ_t X^{s−t−1}（整数）；
* β_{s+1} = X β_s − γ_s；β_s · 2^n = 2^E X^s (2^n − Σ_{t<s} paths_t)；
* β_{2^j} · 2^n = 2^E X^{2^j} (2^n − Y_{i+j})（j ≤ 20），β_s > 0（s ≤ 2^20）。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- E = D / 2^60。 -/
noncomputable def Ex (i : ℕ) : ℕ := P.Sval i / 2 ^ 60

/-- γ_s。 -/
noncomputable def gam (i s : ℕ) : ℕ := P.paths i s * 2 ^ (P.Sval i * (s + 1) + P.Ex i) / 2 ^ P.n

/-- β_s。 -/
noncomputable def bet (i s : ℕ) : ℤ :=
  2 ^ P.Ex i * (2 ^ P.Sval i) ^ s -
    ∑ t ∈ Finset.range s, (P.gam i t : ℤ) * (2 ^ P.Sval i) ^ (s - t - 1)

lemma bet_succ (i s : ℕ) : P.bet i (s + 1) = 2 ^ P.Sval i * P.bet i s - P.gam i s := by
  have this : ∀ t ∈ Finset.range s, (P.gam i t : ℤ) * (2 ^ P.Sval i) ^ (s + 1 - t - 1) =
      2 ^ P.Sval i * ((P.gam i t : ℤ) * (2 ^ P.Sval i) ^ (s - t - 1)) := by
    intro t ht; rw [Finset.mem_range] at ht
    rw [show s + 1 - t - 1 = (s - t - 1) + 1 by omega, pow_succ]; ring
  unfold bet
  rw [Finset.sum_range_succ, mul_sub, Finset.mul_sum, Finset.sum_congr rfl this,
    show s + 1 - s - 1 = 0 by omega, pow_zero, pow_succ]
  ring

section W

variable {i : ℕ} (hw : P.Win i)
include hw

lemma Jset_card {s : ℕ} (hs : s < 2 ^ 20) : (P.Jset i s).card ≤ 20 := by
  unfold Jset
  calc ((bitsF s).image (P.wg i)).card ≤ (bitsF s).card := Finset.card_image_le
    _ ≤ (Finset.range 20).card := Finset.card_le_card (fun k hk =>
        Finset.mem_range.mpr (lt_of_mem_bitsF hs hk))
    _ = 20 := Finset.card_range 20

lemma sum_Jset {s : ℕ} (hs : s < 2 ^ 20) (f : ℕ → ℝ) :
    ∑ j ∈ P.Jset i s, f j = ∑ k ∈ bitsF s, f (P.wg i k) := by
  unfold Jset
  rw [Finset.sum_image]
  intro a ha b hb he
  exact P.wg_inj' hw (lt_of_mem_bitsF hs ha) (lt_of_mem_bitsF hs hb) he

/-- 窗口位模式的跨度和：|Σ_{J_s} l − s D| ≤ 20 D/2^70。 -/
lemma sumJ_near {s : ℕ} (hs : s < 2 ^ 20) :
    |∑ j ∈ P.Jset i s, (P.C.l 10 j : ℝ) - s * P.Sval i| ≤ 20 * (P.Sval i / 2 ^ 70) := by
  rw [P.sum_Jset hw hs]
  have hsum : (s : ℝ) = ∑ k ∈ bitsF s, (2 : ℝ) ^ k := by
    have := Finset.sum_toFinset_bitIndices_two_pow s
    unfold bitsF; exact_mod_cast this.symm
  rw [hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hcard : ((bitsF s).card : ℝ) ≤ 20 := by
    have : (bitsF s).card ≤ 20 := by
      calc (bitsF s).card ≤ (Finset.range 20).card :=
            Finset.card_le_card (fun k hk => Finset.mem_range.mpr (lt_of_mem_bitsF hs hk))
        _ = 20 := Finset.card_range 20
    exact_mod_cast this
  calc |∑ k ∈ bitsF s, ((P.C.l 10 (P.wg i k) : ℝ) - 2 ^ k * P.Sval i)|
      ≤ ∑ k ∈ bitsF s, |(P.C.l 10 (P.wg i k) : ℝ) - 2 ^ k * P.Sval i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ bitsF s, ((P.Sval i : ℝ) / 2 ^ 70) := by
        apply Finset.sum_le_sum; intro k hk
        exact P.span_near hw k (by have := lt_of_mem_bitsF hs hk; omega)
    _ = (bitsF s).card * ((P.Sval i : ℝ) / 2 ^ 70) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 20 * ((P.Sval i : ℝ) / 2 ^ 70) := by
        apply mul_le_mul_of_nonneg_right hcard; positivity

lemma Ex_ge : (P.Sval i : ℝ) / 2 ^ 60 - 1 ≤ P.Ex i := by
  have h := Nat.lt_div_mul_add (a := P.Sval i) (b := 2 ^ 60) (by positivity)
  have : (P.Sval i : ℝ) < (P.Ex i : ℝ) * 2 ^ 60 + 2 ^ 60 := by
    unfold Ex; exact_mod_cast h
  rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]; linarith

/-- 整除所需的指数不等式。 -/
lemma exp_ineq {s : ℕ} (hs : s < 2 ^ 20) :
    ∑ j ∈ P.Jset i s, (P.C.l 10 j + 1) + (2 * 10 + 3) * P.C.nB 10 + 2 ^ 15 * P.K ≤
      s * P.Sval i + 2 ^ 20 * P.K + P.Ex i := by
  have h1 := P.sumJ_near hw hs
  rw [abs_le] at h1
  have h2 := P.Jset_card hw hs
  have h3 := P.nB_le' 10 le_rfl
  have h4 := P.Ex_ge hw
  have hK := P.K_ge
  have hD := P.D_ge hw
  have e : ((∑ j ∈ P.Jset i s, (P.C.l 10 j + 1) : ℕ) : ℝ) =
      ∑ j ∈ P.Jset i s, (P.C.l 10 j : ℝ) + (P.Jset i s).card := by
    push_cast; rw [Finset.sum_add_distrib]; simp
  have h2r : ((P.Jset i s).card : ℝ) ≤ 20 := by exact_mod_cast h2
  have key : ((∑ j ∈ P.Jset i s, (P.C.l 10 j + 1) + (2 * 10 + 3) * P.C.nB 10 + 2 ^ 15 * P.K : ℕ) : ℝ) ≤
      ((s * P.Sval i + 2 ^ 20 * P.K + P.Ex i : ℕ) : ℝ) := by
    push_cast at h3 ⊢
    rw [show (∑ j ∈ P.Jset i s, ((P.C.l 10 j : ℝ) + 1)) =
      ∑ j ∈ P.Jset i s, (P.C.l 10 j : ℝ) + (P.Jset i s).card by rw [Finset.sum_add_distrib]; simp]
    have : (P.Sval i : ℝ) / 2 ^ 70 * 20 ≤ (P.Sval i : ℝ) / 2 ^ 60 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ P.Sval i := Nat.cast_nonneg _
      nlinarith
    nlinarith
  exact_mod_cast key

/-- γ 的整除性：γ_s · 2^n = paths_s · 2^{D(s+1)+E}。 -/
theorem gam_exact {s : ℕ} (hs : s < 2 ^ 20) :
    P.gam i s * 2 ^ P.n = P.paths i s * 2 ^ (P.Sval i * (s + 1) + P.Ex i) := by
  classical
  have hIF := P.Iset_sub i (by have := hw.lt; omega)
  have hJF : P.Jset i s ⊆ P.C.Fset 10 := fun t ht => ((P.mem_Rem).mp (P.Jset_Rem hw hs t ht)).1
  have hdis : Disjoint (P.Iset i) (P.Jset i s) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    unfold Jset at ht2; rw [Finset.mem_image] at ht2
    obtain ⟨k, hk, rfl⟩ := ht2
    unfold Iset at ht1; rw [Finset.mem_image] at ht1
    obtain ⟨m, hm, he⟩ := ht1
    rw [Finset.mem_range] at hm
    unfold wg at he
    have := P.gate_inj (by have := hw.lt; omega)
      (by have := hw.lt; have := lt_of_mem_bitsF hs hk; omega) he
    omega
  have hd := P.dvd_Prod (P.Iset i) hIF (P.Jset i s) hJF hdis
  have hsum : ∑ j ∈ P.Iset i ∪ P.Jset i s, (P.C.l 10 j + 1) =
      (P.Sval i - 2 ^ 20 * P.K) + ∑ j ∈ P.Jset i s, (P.C.l 10 j + 1) := by
    rw [Finset.sum_union hdis]; unfold Sval; omega
  have hnH : P.n ≤ P.C.H 10 + 2 ^ 15 * P.K := by
    have := P.n_le_H; exact_mod_cast this
  have hSge := P.Sval_ge i
  have hex := P.exp_ineq hw hs
  have hne : P.n ≤ (P.C.H 10 - (∑ j ∈ P.Iset i ∪ P.Jset i s, (P.C.l 10 j + 1) +
      (2 * 10 + 3) * P.C.nB 10)) + (P.Sval i * (s + 1) + P.Ex i) := by
    rw [hsum, show P.Sval i * (s + 1) = s * P.Sval i + P.Sval i by ring]
    generalize s * P.Sval i = A at hex ⊢
    omega
  have hdiv : 2 ^ P.n ∣ P.paths i s * 2 ^ (P.Sval i * (s + 1) + P.Ex i) := by
    unfold paths xI
    exact dvd_trans (Nat.pow_dvd_pow 2 hne) (by rw [pow_add]; exact Nat.mul_dvd_mul hd dvd_rfl)
  unfold gam
  exact Nat.div_mul_cancel hdiv

/-- β_s · 2^n = 2^E X^s (2^n − Σ_{t<s} paths_t)。 -/
theorem bet_mul {s : ℕ} (hs : s ≤ 2 ^ 20) :
    P.bet i s * 2 ^ P.n = 2 ^ P.Ex i * (2 ^ P.Sval i) ^ s *
      (2 ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℤ)) := by
  have hX : ∀ m, ((2 : ℤ) ^ P.Sval i) ^ m = 2 ^ (P.Sval i * m) := fun m => (pow_mul 2 _ m).symm
  have hterm : ∀ t ∈ Finset.range s, (P.gam i t : ℤ) * (2 ^ P.Sval i) ^ (s - t - 1) * 2 ^ P.n =
      2 ^ P.Ex i * (2 ^ P.Sval i) ^ s * (P.paths i t : ℤ) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h := P.gam_exact hw (s := t) (by omega)
    have hz : ((P.gam i t : ℤ) * 2 ^ P.n) = (P.paths i t : ℤ) * 2 ^ (P.Sval i * (t + 1) + P.Ex i) := by
      exact_mod_cast h
    rw [hX, hX]
    have he : P.Sval i * (t + 1) + P.Ex i + P.Sval i * (s - t - 1) = P.Ex i + P.Sval i * s := by
      have : P.Sval i * (t + 1) + P.Sval i * (s - t - 1) = P.Sval i * s := by
        rw [← mul_add]; congr 1; omega
      omega
    calc (P.gam i t : ℤ) * 2 ^ (P.Sval i * (s - t - 1)) * 2 ^ P.n
        = ((P.gam i t : ℤ) * 2 ^ P.n) * 2 ^ (P.Sval i * (s - t - 1)) := by ring
      _ = (P.paths i t : ℤ) * (2 ^ (P.Sval i * (t + 1) + P.Ex i) * 2 ^ (P.Sval i * (s - t - 1))) := by
          rw [hz]; ring
      _ = (P.paths i t : ℤ) * 2 ^ (P.Ex i + P.Sval i * s) := by rw [← pow_add, he]
      _ = _ := by rw [pow_add]; ring
  unfold bet
  rw [sub_mul, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.sum_congr rfl hterm]

lemma sum_paths_le {s : ℕ} (hs : s ≤ 2 ^ 20) :
    ∑ t ∈ Finset.range s, P.paths i t ≤ P.Yi (i + 20) := by
  rw [P.Yi_add_eq_sum (by have := hw.lt; omega)]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hs)

theorem bet_pos {s : ℕ} (hs : s ≤ 2 ^ 20) : 0 < P.bet i s := by
  have h := P.bet_mul hw hs
  have hY := P.Yi_lt (i := i + 20) (by have := hw.lt; omega)
  have hle := P.sum_paths_le hw hs
  have hpos : (0 : ℤ) < 2 ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℤ) := by
    have : (∑ t ∈ Finset.range s, (P.paths i t : ℤ)) ≤ (P.Yi (i + 20) : ℤ) := by exact_mod_cast hle
    have : (P.Yi (i + 20) : ℤ) < 2 ^ P.n := by exact_mod_cast hY
    linarith
  have h2 : (0 : ℤ) < 2 ^ P.Ex i * (2 ^ P.Sval i) ^ s * (2 ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℤ)) :=
    mul_pos (by positivity) hpos
  rw [← h] at h2
  exact pos_of_mul_pos_left h2 (by positivity)

theorem bet_two_pow {j : ℕ} (hj : j ≤ 20) :
    P.bet i (2 ^ j) * 2 ^ P.n = 2 ^ P.Ex i * (2 ^ P.Sval i) ^ (2 ^ j) * (2 ^ P.n - P.Yi (i + j)) := by
  rw [P.bet_mul hw (Nat.pow_le_pow_right (by norm_num) hj),
    P.Yi_add_eq_sum (by have := hw.lt; omega)]
  push_cast; ring

end W

end Scholz.Setting
