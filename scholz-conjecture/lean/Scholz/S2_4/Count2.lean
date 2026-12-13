module

public import Scholz.S2_4.Count

@[expose] public section

/-!
# 2.2 节：(3)

z ≥ 10 时 J(z) ≤ 2^8 (K+z+20) 2^{−z}，m_B(z) ≤ 2^6 (K+z+20)。
证明：把 F(z) 的门按 r = ⌊g_j⌋ 分组，r ≤ g_j < r+1 的门在阈值 r+1 下是 B，
故 J(z) ≤ Σ_{r≥z} 2·2^{−r} m_B(r+1)，再代入 m_B(r+1) ≤ 8(K + J(z) + r + 11)。
-/

namespace Scholz

open Finset

namespace Chain

variable (C : Chain)

/-- ⌊g_j⌋：最大的 r 使 2^r·sv_j ≤ bv_j。 -/
noncomputable def fl (j : ℕ) : ℕ := Nat.log 2 (C.bv j / C.sv j)

lemma div_pos' {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.bv j / C.sv j ≠ 0 := by
  have hs := C.sv_pos h0 hN
  have hle := C.sv_le_bv h0 hN
  exact (Nat.div_pos hle hs).ne'

lemma pow_fl_le {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : 2 ^ C.fl j * C.sv j ≤ C.bv j := by
  have h1 := Nat.pow_log_le_self 2 (C.div_pos' h0 hN)
  calc 2 ^ C.fl j * C.sv j ≤ (C.bv j / C.sv j) * C.sv j := Nat.mul_le_mul_right _ h1
    _ ≤ C.bv j := Nat.div_mul_le_self _ _

lemma lt_pow_fl_succ {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    C.bv j < 2 ^ (C.fl j + 1) * C.sv j := by
  have hs := C.sv_pos h0 hN
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (C.bv j / C.sv j)
  have h2 : C.bv j < (C.bv j / C.sv j + 1) * C.sv j := by
    have := Nat.div_add_mod (C.bv j) (C.sv j)
    have := Nat.mod_lt (C.bv j) hs
    nlinarith
  calc C.bv j < (C.bv j / C.sv j + 1) * C.sv j := h2
    _ ≤ 2 ^ (C.fl j + 1) * C.sv j := Nat.mul_le_mul_right _ (by unfold fl; omega)

lemma le_fl_of_F {z j : ℕ} (hj : j ∈ C.Fset z) : z ≤ C.fl j := by
  obtain ⟨⟨h0, hN⟩, hg⟩ := (C.mem_Fset).mp hj
  have h := (C.g_ge_iff h0 hN).mp hg
  have hs := C.sv_pos h0 hN
  have : 2 ^ z ≤ C.bv j / C.sv j := (Nat.le_div_iff_mul_le hs).mpr h
  exact Nat.le_log_of_pow_le (by norm_num) this

lemma fl_lt {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) : C.fl j < C.a C.N + 1 := by
  have h1 : C.fl j < 2 ^ C.fl j := Nat.lt_two_pow_self
  have h2 := C.pow_fl_le h0 hN
  have hs := C.sv_pos h0 hN
  have h3 : C.bv j ≤ C.a C.N := C.a_le_of_le (by have := C.bp_lt j h0 hN; omega) le_rfl
  have : 2 ^ C.fl j ≤ C.bv j := le_trans (Nat.le_mul_of_pos_right _ hs) h2
  omega

lemma mem_B_fl_succ {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) (h2 : 2 ≤ C.fl j) :
    j ∈ C.Bset (C.fl j + 1) := by
  rw [C.mem_Bset]
  refine ⟨⟨h0, hN⟩, (C.g_lt_iff h0 hN).mpr (C.lt_pow_fl_succ h0 hN), ?_⟩
  rw [C.δ_ge_iff h0 hN]
  have hp := C.pow_fl_le h0 hN
  have h4 : 4 ≤ 2 ^ C.fl j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ C.fl j := Nat.pow_le_pow_right (by norm_num) h2
  have h4s : 4 * C.sv j ≤ C.bv j := le_trans (Nat.mul_le_mul_right _ h4) hp
  have hsum := C.bv_add_sv h0 hN
  have hprev := C.bv_le_prev h0 hN
  have h45 : 4 * C.a j ≤ 5 * C.a (j - 1) := by omega
  have := Nat.pow_le_pow_left h45 4
  rw [mul_pow, mul_pow] at this
  norm_num at this
  omega

lemma Jterm_le {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    Real.logb 2 ((C.a j : ℝ) / C.bv j) ≤ 2 * (1 / 2) ^ C.fl j := by
  have hb : (0 : ℝ) < C.bv j := by exact_mod_cast C.bv_pos h0 hN
  have hs : (0 : ℝ) < C.sv j := by exact_mod_cast C.sv_pos h0 hN
  have e : (C.a j : ℝ) / C.bv j = 1 + (C.sv j : ℝ) / C.bv j := by
    rw [← C.bv_add_sv h0 hN]; push_cast; field_simp
  rw [e]
  refine le_trans (logb_one_add_le_two_mul _ (by positivity)) ?_
  have hp : (2 : ℝ) ^ C.fl j * C.sv j ≤ C.bv j := by exact_mod_cast C.pow_fl_le h0 hN
  have : (C.sv j : ℝ) / C.bv j ≤ (1 / 2) ^ C.fl j := by
    rw [div_le_iff₀ hb, one_div_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- J(z) ≤ Σ_{r ∈ [z, z+M)} 2·(1/2)^r·m_B(r+1)，M = a_N + 1。 -/
lemma J_le_sum (z : ℕ) (hz : 2 ≤ z) :
    C.Jsum z ≤ ∑ r ∈ Ico z (z + (C.a C.N + 1)), 2 * (1 / 2 : ℝ) ^ r * C.nB (r + 1) := by
  classical
  unfold Jsum
  have step1 : ∑ j ∈ C.Fset z, Real.logb 2 ((C.a j : ℝ) / C.bv j) ≤
      ∑ j ∈ C.Fset z, 2 * (1 / 2 : ℝ) ^ C.fl j := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hj
    exact C.Jterm_le h0 hN
  refine le_trans step1 ?_
  have hmaps : ∀ j ∈ C.Fset z, C.fl j ∈ Ico z (z + (C.a C.N + 1)) := by
    intro j hj
    obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hj
    rw [Finset.mem_Ico]
    exact ⟨C.le_fl_of_F hj, by have := C.fl_lt h0 hN; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_Ico] at hr
  have e : ∑ j ∈ (C.Fset z).filter (fun j => C.fl j = r), 2 * (1 / 2 : ℝ) ^ C.fl j =
      ∑ j ∈ (C.Fset z).filter (fun j => C.fl j = r), 2 * (1 / 2 : ℝ) ^ r := by
    apply Finset.sum_congr rfl
    intro j hj; rw [(Finset.mem_filter.mp hj).2]
  rw [e, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((C.Fset z).filter (fun j => C.fl j = r)).card ≤ C.nB (r + 1) := by
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨⟨h0, hN⟩, -⟩ := (C.mem_Fset).mp hj.1
    have := C.mem_B_fl_succ h0 hN (by omega)
    rwa [hj.2] at this
  have : (((C.Fset z).filter (fun j => C.fl j = r)).card : ℝ) ≤ C.nB (r + 1) := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) ≤ 2 * (1 / 2) ^ r := by positivity
  nlinarith

end Chain

namespace Setting

variable (P : Setting)

/-- (3) 第一式：z ≥ 10 时 J(z) ≤ 2^8 (K+z+20)/2^z。 -/
theorem J_le (z : ℕ) (hz : 10 ≤ z) :
    P.C.Jsum z ≤ 2 ^ 8 * (P.K + z + 20) / 2 ^ z := by
  set J := P.C.Jsum z with hJ
  set M := P.C.a P.C.N + 1
  have h1 := P.C.J_le_sum z (by omega)
  have h2 : ∑ r ∈ Ico z (z + M), 2 * (1 / 2 : ℝ) ^ r * P.C.nB (r + 1) ≤
      ∑ r ∈ Ico z (z + M), (16 * (P.K + J + 11) * (1 / 2 : ℝ) ^ r + 16 * ((r : ℝ) * (1 / 2) ^ r)) := by
    apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hb := P.nB_le (r + 1) (by omega)
    have hJa := P.C.Jsum_anti (show z ≤ r + 1 by omega)
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
    push_cast at hb
    nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have g1 := geom_sum_le z M
  have g2 := geom_sum_mul_le z M
  have hJ0 := P.C.Jsum_nonneg z
  have hK0 : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  set t := (1 / 2 : ℝ) ^ z with ht
  have ht0 : 0 ≤ t := by positivity
  have ht10 : t ≤ 1 / 1024 := by
    rw [ht]
    calc (1 / 2 : ℝ) ^ z ≤ (1 / 2) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hz
      _ = 1 / 1024 := by norm_num
  have key : J ≤ 32 * t * (P.K + J + 11) + 32 * (z + 1) * t := by
    have : 16 * (P.K + J + 11) * ∑ r ∈ Ico z (z + M), (1 / 2 : ℝ) ^ r ≤
        16 * (P.K + J + 11) * (2 * t) :=
      mul_le_mul_of_nonneg_left g1 (by positivity)
    nlinarith
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hfinal : J ≤ 256 * t * (P.K + z + 20) := by
    nlinarith [mul_nonneg ht0 hJ0, mul_nonneg ht0 hK0, mul_nonneg ht0 hz0,
      mul_nonneg (sub_nonneg.mpr ht10) hJ0]
  have e : (2 : ℝ) ^ 8 * (P.K + z + 20) / 2 ^ z = 256 * t * (P.K + z + 20) := by
    rw [ht, one_div_pow]; ring
  rw [e]; exact hfinal

/-- (3) 第二式：z ≥ 10 时 m_B(z) ≤ 2^6 (K+z+20)。 -/
theorem nB_le' (z : ℕ) (hz : 10 ≤ z) : (P.C.nB z : ℝ) ≤ 2 ^ 6 * (P.K + z + 20) := by
  have h1 := P.nB_le z (by omega)
  have h2 := P.J_le z hz
  have h3 : (2 : ℝ) ^ 8 * (P.K + z + 20) / 2 ^ z ≤ (P.K + z + 20) / 4 := by
    have hz2 : (2 : ℝ) ^ 10 ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) hz
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ P.K + z + 20 := by positivity
    nlinarith
  have : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  linarith

/-- z ≥ 10 时 J(z) ≤ (K+z+20)/4。 -/
theorem J_le' (z : ℕ) (hz : 10 ≤ z) : P.C.Jsum z ≤ (P.K + z + 20) / 4 := by
  have h2 := P.J_le z hz
  have h3 : (2 : ℝ) ^ 8 * (P.K + z + 20) / 2 ^ z ≤ (P.K + z + 20) / 4 := by
    have hz2 : (2 : ℝ) ^ 10 ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) hz
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ P.K + z + 20 := by positivity
    nlinarith
  linarith

/-- z ≥ 10 时 D(z) ≤ 3(K+z+20)。 -/
theorem D_le' (z : ℕ) (hz : 10 ≤ z) : P.C.Dsum z ≤ 3 * (P.K + z + 20) := by
  have h1 := P.D_le z (by omega)
  have h2 := P.J_le' z hz
  have : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  linarith

end Setting

end Scholz
