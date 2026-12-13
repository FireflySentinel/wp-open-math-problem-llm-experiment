module

public import Scholz.S2_4.Sec3v

@[expose] public section

/-!
# β 的上界

* 路径数：paths_t · X^t ≤ 2^n · 2^E（t < 2^20）；
* 余项：(2^n − Y_{i+20}) · X^{2^20} ≤ 2^n · 2^E；
* 于是 0 < β_s ≤ 2^{2E+2}（s ≤ 2^20），且 8 (2^{2E+2})^2 < X；
* γ 的秩一：γ_{s+2^p+2^q} γ_s = γ_{s+2^p} γ_{s+2^q}（两位物理上分离）。
-/

namespace Scholz

/-- 2^{87}(k+1) ≤ 2^k（k ≥ 128）。 -/
lemma lin_le_pow {k : ℕ} (hk : 128 ≤ k) : 2 ^ 87 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 ^ 87 ≤ 2 ^ 87 * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [pow_succ 2 k]
    have : 2 ^ 87 * (k + 1 + 1) = 2 ^ 87 * (k + 1) + 2 ^ 87 := by ring
    rw [this]
    calc 2 ^ 87 * (k + 1) + 2 ^ 87 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih (le_trans h1 ih)
      _ = 2 ^ k * 2 := by ring

namespace Setting

open Finset Chain

variable (P : Setting)

section W

variable {i : ℕ} (hw : P.Win i)
include hw

lemma D_ge_nat : 2 ^ 120 ≤ P.Sval i := by
  have h1 := P.D_ge hw
  have h2 := P.K_ge
  have : (2 : ℝ) ^ 120 ≤ P.Sval i := by
    calc (2 : ℝ) ^ 120 = (2 : ℝ) ^ 100 * (2 : ℝ) ^ 20 := by norm_num
      _ ≤ (2 : ℝ) ^ 100 * (P.K : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1
  exact_mod_cast this

lemma Ex_le : (P.Ex i : ℝ) ≤ P.Sval i / 2 ^ 60 := by
  have h := Nat.div_mul_le_self (P.Sval i) (2 ^ 60)
  have : (P.Ex i : ℝ) * 2 ^ 60 ≤ P.Sval i := by unfold Ex; exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]; exact this

/-- 路径数的实数上界。 -/
lemma paths_le_real {t : ℕ} (ht : t < 2 ^ 20) :
    (P.paths i t : ℝ) ≤
      2 ^ P.n * ∏ j ∈ P.Jset i t, ((2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ P.C.l 10 j) := by
  have hJF : ∀ j ∈ P.Jset i t, j ∈ P.C.Fset 10 := fun j hj =>
    ((P.mem_Rem).mp (P.Jset_Rem hw ht j hj)).1
  have h1 : P.paths i t ≤ P.C.Prod (P.C.Fset 10) (fun _ => 1) P.C.N (P.Jset i t) := by
    unfold paths
    apply P.C.Prod_mono
    intro u; unfold xI ind; split_ifs <;> omega
  have h2 := P.C.Prod_ones_le (P.C.Fset 10) (P.Jset i t)
    (fun j hj => ((P.C.mem_Fset).mp (hJF j hj)).1) P.C.N le_rfl
  have haN : (P.C.a P.C.N : ℝ) ≤ 2 ^ P.n := by
    have : P.C.a P.C.N ≤ 2 ^ P.n := by rw [P.hY]; exact Nat.sub_le _ _
    exact_mod_cast this
  have h3 : ∏ t ∈ P.Jset i t, ((P.C.sv t : ℝ) / P.C.a t) ≤
      ∏ j ∈ P.Jset i t, ((2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ P.C.l 10 j) := by
    apply Finset.prod_le_prod₀
    · intro j _; positivity
    · intro j hj
      obtain ⟨⟨h0, hN⟩, -⟩ := (P.C.mem_Fset).mp (hJF j hj)
      have hb : (0 : ℝ) < P.C.bv j := by exact_mod_cast P.C.bv_pos h0 hN
      have hab : (P.C.bv j : ℝ) ≤ P.C.a j := by
        have := P.C.bv_add_sv h0 hN
        have : P.C.bv j ≤ P.C.a j := by omega
        exact_mod_cast this
      calc (P.C.sv j : ℝ) / P.C.a j ≤ (P.C.sv j : ℝ) / P.C.bv j :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb hab
        _ ≤ _ := P.sv_div_bv_le (hJF j hj)
  have h1r : (P.paths i t : ℝ) ≤ P.C.Prod (P.C.Fset 10) (fun _ => 1) P.C.N (P.Jset i t) := by
    exact_mod_cast h1
  have hp0 : (0 : ℝ) ≤ ∏ t ∈ P.Jset i t, ((P.C.sv t : ℝ) / P.C.a t) := by
    apply Finset.prod_nonneg; intro j _; positivity
  calc (P.paths i t : ℝ) ≤ P.C.Prod (P.C.Fset 10) (fun _ => 1) P.C.N (P.Jset i t) := h1r
    _ ≤ P.C.a P.C.N * ∏ t ∈ P.Jset i t, ((P.C.sv t : ℝ) / P.C.a t) := h2
    _ ≤ 2 ^ P.n * ∏ j ∈ P.Jset i t, ((2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2) ^ P.C.l 10 j) :=
        mul_le_mul haN h3 hp0 (by positivity)

/-- (A) paths_t · 2^{D t} ≤ 2^n · 2^E。 -/
theorem paths_mul_le {t : ℕ} (ht : t < 2 ^ 20) :
    P.paths i t * 2 ^ (P.Sval i * t) ≤ 2 ^ P.n * 2 ^ P.Ex i := by
  have h1 := P.paths_le_real hw ht
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← pow_mul] at h1
  have hexp : 2 ^ 15 * P.K * (P.Jset i t).card + P.Sval i * t ≤
      P.Ex i + ∑ j ∈ P.Jset i t, P.C.l 10 j := by
    have hs := P.sumJ_near hw ht
    rw [abs_le] at hs
    have hc := P.Jset_card hw ht
    have hEx := P.Ex_ge hw
    have hD := P.D_ge hw
    have hD120 : (2 : ℝ) ^ 120 ≤ P.Sval i := by exact_mod_cast P.D_ge_nat hw
    have hcr : ((P.Jset i t).card : ℝ) ≤ 20 := by exact_mod_cast hc
    have hKJ : (P.K : ℝ) * (P.Jset i t).card ≤ P.K * 20 :=
      mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg _)
    have : ((2 ^ 15 * P.K * (P.Jset i t).card + P.Sval i * t : ℕ) : ℝ) ≤
        ((P.Ex i + ∑ j ∈ P.Jset i t, P.C.l 10 j : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ (2 ^ 15 * P.K * (P.Jset i t).card + P.Sval i * t) ≤
      2 ^ (P.Ex i + ∑ j ∈ P.Jset i t, P.C.l 10 j) := pow_le_pow_right₀ (by norm_num) hexp
  have key : (P.paths i t : ℝ) * 2 ^ (P.Sval i * t) ≤ 2 ^ P.n * 2 ^ P.Ex i := by
    calc (P.paths i t : ℝ) * 2 ^ (P.Sval i * t)
        ≤ 2 ^ P.n * (2 ^ (2 ^ 15 * P.K * (P.Jset i t).card) *
            (1 / 2) ^ ∑ j ∈ P.Jset i t, P.C.l 10 j) * 2 ^ (P.Sval i * t) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 ^ P.n * (2 ^ (2 ^ 15 * P.K * (P.Jset i t).card + P.Sval i * t) *
            (1 / 2) ^ ∑ j ∈ P.Jset i t, P.C.l 10 j) := by rw [pow_add]; ring
      _ ≤ 2 ^ P.n * (2 ^ (P.Ex i + ∑ j ∈ P.Jset i t, P.C.l 10 j) *
            (1 / 2) ^ ∑ j ∈ P.Jset i t, P.C.l 10 j) := by gcongr
      _ = 2 ^ P.n * 2 ^ P.Ex i := by
          rw [pow_add, mul_assoc (2 ^ P.Ex i), ← mul_pow]; norm_num
  exact_mod_cast key

/-- F ≤ 2^{D/2^{62}}，F 为 (6) 中的对数因子。 -/
lemma F_le :
    (2 ^ 18 * P.K + 4 * Real.logb 2 (P.C.l 10 (P.gate (i + 20)) + 2 ^ 17 * P.K) + 9 : ℝ) ≤
      2 ^ (P.Sval i / 2 ^ 62) := by
  have hsp := P.span_near hw 20 le_rfl
  rw [abs_le] at hsp
  have hwg : P.wg i 20 = P.gate (i + 20) := rfl
  rw [hwg] at hsp
  have hD := P.D_ge hw
  have hD120 : (2 : ℝ) ^ 120 ≤ P.Sval i := by exact_mod_cast P.D_ge_nat hw
  have hK := P.K_ge
  have hy : (0 : ℝ) < P.C.l 10 (P.gate (i + 20)) + 2 ^ 17 * P.K := by positivity
  have hlog := logb_le_two_mul _ hy
  have hF : (2 ^ 18 * P.K + 4 * Real.logb 2 (P.C.l 10 (P.gate (i + 20)) + 2 ^ 17 * P.K) + 9 : ℝ) ≤
      2 ^ 25 * P.Sval i := by
    have : (P.Sval i : ℝ) / 2 ^ 70 ≤ P.Sval i := div_le_self (by positivity) (by norm_num)
    nlinarith
  -- 2^25 D ≤ 2^k
  set k := P.Sval i / 2 ^ 62 with hk
  have hk128 : 128 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by positivity)]
    have := P.D_ge_nat hw
    calc 128 * 2 ^ 62 ≤ 2 ^ 120 := by norm_num
      _ ≤ _ := this
  have hlt := Nat.lt_mul_div_succ (P.Sval i) (show 0 < 2 ^ 62 by positivity)
  rw [← hk] at hlt
  have hnat : 2 ^ 25 * P.Sval i ≤ 2 ^ k := by
    calc 2 ^ 25 * P.Sval i ≤ 2 ^ 25 * (2 ^ 62 * (k + 1)) := Nat.mul_le_mul_left _ hlt.le
      _ = 2 ^ 87 * (k + 1) := by ring
      _ ≤ 2 ^ k := lin_le_pow hk128
  have : (2 : ℝ) ^ 25 * P.Sval i ≤ 2 ^ k := by exact_mod_cast hnat
  linarith

/-- (B) 余项：R_{i+20} · 2^{D · 2^20} ≤ 2^E。 -/
theorem R_mul_le : P.Rval (i + 20) * 2 ^ (P.Sval i * 2 ^ 20) ≤ 2 ^ P.Ex i := by
  have hi : i + 20 < P.C.nF 10 := by have := hw.lt; omega
  have h6 := P.R_le_six hi
  have hF := P.F_le hw
  set k := P.Sval i / 2 ^ 62 with hk
  set l20 := P.C.l 10 (P.gate (i + 20)) with hl20
  have hsp := P.span_near hw 20 le_rfl
  rw [abs_le] at hsp
  have hwg : P.wg i 20 = P.gate (i + 20) := rfl
  rw [hwg, ← hl20] at hsp
  have hR0 := P.R_ge (i := i + 20) hi.le
  have hexp : 2 ^ 15 * P.K + P.Sval i * 2 ^ 20 + k ≤ P.Ex i + l20 := by
    have hEx := P.Ex_ge hw
    have hD := P.D_ge hw
    have hD120 : (2 : ℝ) ^ 120 ≤ P.Sval i := by exact_mod_cast P.D_ge_nat hw
    have hkr : (k : ℝ) ≤ P.Sval i / 2 ^ 62 := by
      have h := Nat.div_mul_le_self (P.Sval i) (2 ^ 62)
      have : (k : ℝ) * 2 ^ 62 ≤ P.Sval i := by rw [hk]; exact_mod_cast h
      rw [le_div_iff₀ (by positivity)]; exact this
    have : ((2 ^ 15 * P.K + P.Sval i * 2 ^ 20 + k : ℕ) : ℝ) ≤ ((P.Ex i + l20 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ (2 ^ 15 * P.K + P.Sval i * 2 ^ 20 + k) ≤ 2 ^ (P.Ex i + l20) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hF0 : (0 : ℝ) ≤ 2 ^ 18 * P.K + 4 * Real.logb 2 (l20 + 2 ^ 17 * P.K) + 9 := by
    have : (0 : ℝ) ≤ Real.logb 2 (l20 + 2 ^ 17 * P.K) := by
      apply Real.logb_nonneg (by norm_num)
      have := P.K_ge; push_cast; nlinarith [(Nat.cast_nonneg l20 : (0 : ℝ) ≤ l20)]
    positivity
  calc P.Rval (i + 20) * 2 ^ (P.Sval i * 2 ^ 20)
      ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2 : ℝ) ^ l20 *
          (2 ^ 18 * P.K + 4 * Real.logb 2 (l20 + 2 ^ 17 * P.K) + 9) * 2 ^ (P.Sval i * 2 ^ 20) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ ≤ (2 : ℝ) ^ (2 ^ 15 * P.K) * (1 / 2 : ℝ) ^ l20 * 2 ^ k * 2 ^ (P.Sval i * 2 ^ 20) := by
        gcongr
    _ = 2 ^ (2 ^ 15 * P.K + P.Sval i * 2 ^ 20 + k) * (1 / 2 : ℝ) ^ l20 := by
        rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ (P.Ex i + l20) * (1 / 2 : ℝ) ^ l20 := by gcongr
    _ = 2 ^ P.Ex i := by rw [pow_add, mul_assoc, ← mul_pow]; norm_num

/-- β 的上界：β_s ≤ 3 · 2^{2E}。 -/
theorem bet_le {s : ℕ} (hs : s ≤ 2 ^ 20) : (P.bet i s : ℝ) ≤ 3 * 2 ^ (2 * P.Ex i) := by
  have hb := P.bet_mul hw hs
  have hbr : (P.bet i s : ℝ) * 2 ^ P.n = 2 ^ P.Ex i * (2 ^ P.Sval i) ^ s *
      (2 ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℝ)) := by exact_mod_cast hb
  have hY := P.Yi_add_eq_sum (i := i) (j := 20) (by have := hw.lt; omega)
  have hYr : (P.Yi (i + 20) : ℝ) = ∑ t ∈ Finset.range (2 ^ 20), (P.paths i t : ℝ) := by
    rw [hY]; push_cast; rfl
  have hsplit := Finset.sum_range_add_sum_Ico (fun t => (P.paths i t : ℝ)) hs
  set X : ℝ := 2 ^ P.Sval i with hX
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ (by norm_num)
  have hX2 : (2 : ℝ) ≤ X := by
    rw [hX]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P.Sval i := pow_le_pow_right₀ (by norm_num) (P.Sval_pos i)
  have hn0 : (0 : ℝ) < 2 ^ P.n := by positivity
  -- 余项部分
  have hRpart : X ^ s * (2 ^ P.n - P.Yi (i + 20)) ≤ 2 ^ P.n * 2 ^ P.Ex i := by
    have hR := P.R_mul_le hw
    have hpos : (0 : ℝ) ≤ 2 ^ P.n - P.Yi (i + 20) := by
      have := P.Yi_lt (i := i + 20) (by have := hw.lt; omega)
      have : (P.Yi (i + 20) : ℝ) < 2 ^ P.n := by exact_mod_cast this
      linarith
    have hXs : X ^ s ≤ X ^ (2 ^ 20) := pow_le_pow_right₀ hX1 hs
    have e : X ^ (2 ^ 20) = 2 ^ (P.Sval i * 2 ^ 20) := by rw [hX, ← pow_mul]
    unfold Rval at hR
    rw [← e] at hR
    have : X ^ (2 ^ 20) * (2 ^ P.n - P.Yi (i + 20)) = 2 ^ P.n * ((1 - P.Yi (i + 20) / 2 ^ P.n) * X ^ (2 ^ 20)) := by
      field_simp
    calc X ^ s * (2 ^ P.n - P.Yi (i + 20)) ≤ X ^ (2 ^ 20) * (2 ^ P.n - P.Yi (i + 20)) :=
          mul_le_mul_of_nonneg_right hXs hpos
      _ = 2 ^ P.n * ((1 - P.Yi (i + 20) / 2 ^ P.n) * X ^ (2 ^ 20)) := this
      _ ≤ 2 ^ P.n * 2 ^ P.Ex i := mul_le_mul_of_nonneg_left hR hn0.le
  -- 路径部分
  have hterm : ∀ t ∈ Finset.Ico s (2 ^ 20), X ^ s * (P.paths i t : ℝ) ≤
      2 ^ P.n * 2 ^ P.Ex i * (1 / 2) ^ (t - s) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have hA := P.paths_mul_le hw ht.2
    have hAr : (P.paths i t : ℝ) * 2 ^ (P.Sval i * t) ≤ 2 ^ P.n * 2 ^ P.Ex i := by exact_mod_cast hA
    have e : (2 : ℝ) ^ (P.Sval i * t) = X ^ s * X ^ (t - s) := by
      rw [hX, ← pow_add, ← pow_mul, Nat.add_sub_cancel' ht.1]
    rw [e] at hAr
    have h2 : (2 : ℝ) ^ (t - s) ≤ X ^ (t - s) := pow_le_pow_left₀ (by norm_num) hX2 _
    have h3 : X ^ s * (P.paths i t : ℝ) * 2 ^ (t - s) ≤ 2 ^ P.n * 2 ^ P.Ex i := by
      calc X ^ s * (P.paths i t : ℝ) * 2 ^ (t - s) ≤ X ^ s * (P.paths i t : ℝ) * X ^ (t - s) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg (by linarith) s) (Nat.cast_nonneg _))
        _ = (P.paths i t : ℝ) * (X ^ s * X ^ (t - s)) := by ring
        _ ≤ _ := hAr
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact h3
  have hsum : ∑ t ∈ Finset.Ico s (2 ^ 20), X ^ s * (P.paths i t : ℝ) ≤ 2 ^ P.n * 2 ^ P.Ex i * 2 := by
    calc ∑ t ∈ Finset.Ico s (2 ^ 20), X ^ s * (P.paths i t : ℝ)
        ≤ ∑ t ∈ Finset.Ico s (2 ^ 20), 2 ^ P.n * 2 ^ P.Ex i * (1 / 2 : ℝ) ^ (t - s) :=
          Finset.sum_le_sum hterm
      _ = 2 ^ P.n * 2 ^ P.Ex i * ∑ k ∈ Finset.range (2 ^ 20 - s), (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          congr 1; apply Finset.sum_congr rfl; intro k _; congr 1; omega
      _ ≤ 2 ^ P.n * 2 ^ P.Ex i * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
  have hmain : X ^ s * (2 ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℝ)) ≤
      3 * (2 ^ P.n * 2 ^ P.Ex i) := by
    have e : (2 : ℝ) ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℝ) =
        (2 ^ P.n - P.Yi (i + 20)) + ∑ t ∈ Finset.Ico s (2 ^ 20), (P.paths i t : ℝ) := by
      rw [hYr, ← hsplit]; ring
    rw [e, mul_add, Finset.mul_sum]
    linarith
  have hE0 : (0 : ℝ) < 2 ^ P.Ex i := by positivity
  have : (P.bet i s : ℝ) * 2 ^ P.n ≤ 3 * 2 ^ (2 * P.Ex i) * 2 ^ P.n := by
    rw [hbr, mul_assoc]
    calc (2 : ℝ) ^ P.Ex i * (X ^ s * (2 ^ P.n - ∑ t ∈ Finset.range s, (P.paths i t : ℝ)))
        ≤ 2 ^ P.Ex i * (3 * (2 ^ P.n * 2 ^ P.Ex i)) := mul_le_mul_of_nonneg_left hmain hE0.le
      _ = 3 * 2 ^ (2 * P.Ex i) * 2 ^ P.n := by rw [two_mul, pow_add]; ring
  exact le_of_mul_le_mul_right this hn0

/-- 整数形式的界：|β_s| ≤ 2^{2E+2}。 -/
theorem abs_bet_le {s : ℕ} (hs : s ≤ 2 ^ 20) : |P.bet i s| ≤ 2 ^ (2 * P.Ex i + 2) := by
  rw [abs_of_pos (P.bet_pos hw hs)]
  have h := P.bet_le hw hs
  have : (P.bet i s : ℝ) ≤ ((2 ^ (2 * P.Ex i + 2) : ℤ) : ℝ) := by
    push_cast; rw [pow_add]; nlinarith [(by positivity : (0 : ℝ) < 2 ^ (2 * P.Ex i))]
  exact_mod_cast this

/-- 8 (2^{2E+2})^2 < X。 -/
theorem Bm_small : 8 * ((2 : ℤ) ^ (2 * P.Ex i + 2)) ^ 2 < 2 ^ P.Sval i := by
  have hE := P.Ex_le hw
  have hD120 : (2 : ℝ) ^ 120 ≤ P.Sval i := by exact_mod_cast P.D_ge_nat hw
  have hlt : 4 * P.Ex i + 7 < P.Sval i := by
    have : ((4 * P.Ex i + 7 : ℕ) : ℝ) < P.Sval i := by push_cast; linarith
    exact_mod_cast this
  have e : 8 * ((2 : ℤ) ^ (2 * P.Ex i + 2)) ^ 2 = 2 ^ (4 * P.Ex i + 7) := by
    rw [← pow_mul, show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; ring
  rw [e]
  exact pow_lt_pow_right₀ (by norm_num) hlt

/-- γ 的秩一。 -/
theorem gam_rank_one {p q s : ℕ} (hp : p < 20) (hq : q < 20)
    (hsep : 2 ≤ Int.natAbs ((P.piw i p : ℤ) - P.piw i q)) (hs : s + 2 ^ p + 2 ^ q < 2 ^ 20)
    (hpb : s.testBit p = false) (hqb : s.testBit q = false) (hpq : p ≠ q) :
    P.gam i (s + 2 ^ p + 2 ^ q) * P.gam i s = P.gam i (s + 2 ^ p) * P.gam i (s + 2 ^ q) := by
  have h := P.paths_rank_one hw hp hq hsep hs hpb hqb hpq
  have hsp : s + 2 ^ p < 2 ^ 20 := lt_of_le_of_lt (Nat.le_add_right _ _) hs
  have hsq : s + 2 ^ q < 2 ^ 20 :=
    lt_of_le_of_lt (by rw [add_assoc, add_comm (2 ^ p), ← add_assoc]; exact Nat.le_add_right _ _) hs
  have hs0 : s < 2 ^ 20 := lt_of_le_of_lt (Nat.le_add_right _ _) hsp
  have e1 := P.gam_exact hw hs
  have e2 := P.gam_exact hw hs0
  have e3 := P.gam_exact hw hsp
  have e4 := P.gam_exact hw hsq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ P.n * 2 ^ P.n by positivity)
  set D := P.Sval i
  set E := P.Ex i
  calc P.gam i (s + 2 ^ p + 2 ^ q) * P.gam i s * (2 ^ P.n * 2 ^ P.n)
      = (P.gam i (s + 2 ^ p + 2 ^ q) * 2 ^ P.n) * (P.gam i s * 2 ^ P.n) := by ring
    _ = (P.paths i (s + 2 ^ p + 2 ^ q) * P.paths i s) *
          2 ^ (D * (s + 2 ^ p + 2 ^ q + 1) + E + (D * (s + 1) + E)) := by
        rw [e1, e2, pow_add (2 : ℕ) (D * (s + 2 ^ p + 2 ^ q + 1) + E)]; ring
    _ = (P.paths i (s + 2 ^ p) * P.paths i (s + 2 ^ q)) *
          2 ^ (D * (s + 2 ^ p + 1) + E + (D * (s + 2 ^ q + 1) + E)) := by
        rw [h]; congr 2; ring
    _ = (P.gam i (s + 2 ^ p) * 2 ^ P.n) * (P.gam i (s + 2 ^ q) * 2 ^ P.n) := by
        rw [e3, e4, pow_add (2 : ℕ) (D * (s + 2 ^ p + 1) + E)]; ring
    _ = P.gam i (s + 2 ^ p) * P.gam i (s + 2 ^ q) * (2 ^ P.n * 2 ^ P.n) := by ring

end W

end Setting

end Scholz
