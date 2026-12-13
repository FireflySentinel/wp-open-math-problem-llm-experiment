module

public import Scholz.S2_4.Sec3x

@[expose] public section

/-!
# 3.3：从平方到精确乘子

* half_pow_mantissa、half_pow_eq_of_ratio：二进制尾数的唯一性；
* three_first：连续三次 (11) 且第一个位置不与跨度相近的门相邻时，其乘子无相互作用（Lf·Rf = 1）；
* step_pow：R_m 为二次幂时，R_m = 2^{−w_m}，Lf·Rf = 1，R_{m+1} = R_m^2。
-/

namespace Scholz

/-- 二进尾数唯一：(1/2)^a u = (1/2)^b v，u, v ∈ [1, 2) ⇒ a = b，u = v。 -/
lemma half_pow_mantissa {a b : ℕ} {u v : ℝ} (hu1 : 1 ≤ u) (hu2 : u < 2) (hv1 : 1 ≤ v)
    (hv2 : v < 2) (h : (1 / 2 : ℝ) ^ a * u = (1 / 2) ^ b * v) : a = b ∧ u = v := by
  have key : ∀ {a b : ℕ} {u v : ℝ}, 1 ≤ u → v < 2 → a < b →
      (1 / 2 : ℝ) ^ b * v < (1 / 2) ^ a * u := by
    intro a b u v hu1 hv2 hab
    have h1 : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ (a + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    have h2 : (0 : ℝ) < (1 / 2) ^ b := by positivity
    have h3 : (0 : ℝ) < (1 / 2) ^ a := by positivity
    calc (1 / 2 : ℝ) ^ b * v < (1 / 2) ^ b * 2 := mul_lt_mul_of_pos_left hv2 h2
      _ ≤ (1 / 2) ^ (a + 1) * 2 := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = (1 / 2) ^ a := by rw [pow_succ]; ring
      _ ≤ (1 / 2) ^ a * u := le_mul_of_one_le_right h3.le hu1
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (key hu1 hv2 hab).ne'
  · refine ⟨rfl, ?_⟩
    have : (0 : ℝ) < (1 / 2) ^ a := by positivity
    exact mul_left_cancel₀ this.ne' h
  · exact absurd h (key hv1 hu2 hab).ne

/-- 比值在 (3/4, 5/4) 内的两个二次幂相等。 -/
lemma half_pow_eq_of_ratio {e w : ℕ} (h1 : 3 / 4 * (1 / 2 : ℝ) ^ w < (1 / 2) ^ e)
    (h2 : (1 / 2 : ℝ) ^ e < 5 / 4 * (1 / 2) ^ w) : e = w := by
  have hw : (0 : ℝ) < (1 / 2) ^ w := by positivity
  rcases lt_trichotomy e w with h | h | h
  · exfalso
    have : (1 / 2 : ℝ) ^ w ≤ (1 / 2) ^ (e + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    rw [pow_succ] at this
    linarith
  · exact h
  · exfalso
    have : (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ (w + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    rw [pow_succ] at this
    linarith

/-- (1/2)^b ≤ c (1/2)^a，c ≤ 64 ⇒ a ≤ b + 6。 -/
lemma le_add_of_half_pow_le {a b : ℕ} {c : ℝ} (hc : c ≤ 64)
    (h : (1 / 2 : ℝ) ^ b ≤ c * (1 / 2) ^ a) : a ≤ b + 6 := by
  by_contra hab; push_neg at hab
  have h1 : (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ (b + 7) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have h2 : (1 / 2 : ℝ) ^ (b + 7) = (1 / 2) ^ b / 128 := by ring
  have h3 : (0 : ℝ) < (1 / 2) ^ b := by positivity
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ a := by positivity
  have : c * (1 / 2 : ℝ) ^ a ≤ 64 * ((1 / 2) ^ b / 128) := by
    calc c * (1 / 2 : ℝ) ^ a ≤ 64 * (1 / 2) ^ a := mul_le_mul_of_nonneg_right hc h4
      _ ≤ 64 * ((1 / 2) ^ b / 128) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  linarith

namespace Setting

open Finset Chain

variable (P : Setting)

/-- 跨度与另一个 F 门相差不超过 100。 -/
def CloseF (f : ℕ) : Prop :=
  ∃ f' ∈ P.C.Fset 10, f' ≠ f ∧ P.C.l 10 f ≤ P.C.l 10 f' + 100 ∧ P.C.l 10 f' ≤ P.C.l 10 f + 100

/-- 第 i 个门物理上与跨度相近的门相邻。 -/
def Near (i : ℕ) : Prop :=
  (P.C.sp (P.gate i) ∈ P.C.Fset 10 ∧ P.CloseF (P.C.sp (P.gate i))) ∨
    (P.HasNext (P.gate i) ∧ P.CloseF (P.nxt (P.gate i)))

/-- (9′) 的整理：相互作用邻居的跨度大于 20。 -/
lemma eta_cases {m : ℕ} (hG : P.Good m) :
    1 ≤ P.Lf m * P.Rf m ∧ (P.Lf m * P.Rf m = 1 ∨
      ∃ f, f ∈ P.Iset m ∧ (f = P.C.sp (P.gate m) ∨ (P.HasNext (P.gate m) ∧ f = P.nxt (P.gate m))) ∧
        20 < P.C.l 10 f ∧ (1 / 2 : ℝ) ^ (P.C.l 10 f + 2) ≤ P.Lf m * P.Rf m - 1 ∧
        P.Lf m * P.Rf m - 1 ≤ 3 * (1 / 2 : ℝ) ^ P.C.l 10 f) := by
  obtain ⟨h1, h2⟩ := P.nine_prime hG
  refine ⟨h1, ?_⟩
  rcases h2 with h | ⟨f, hfI, hfn, hlo, hhi⟩
  · exact Or.inl h
  · right
    refine ⟨f, hfI, hfn, ?_, hlo, hhi⟩
    have hfF : f ∈ P.C.Fset 10 := P.Iset_sub m hG.1.le hfI
    rcases hfn with rfl | ⟨hn, rfl⟩
    · obtain ⟨-, -, -, -, hL, -⟩ := hG
      exact ((P.mem_Rem).mp (hL hfF).1.1).2.2
    · exact ((P.mem_Rem).mp (P.nxt_spec hn).1).2.2

lemma Lr_le {m : ℕ} (hG : P.Good m) : P.Lf m * P.Rf m ≤ 1 + 3 * (1 / 2 : ℝ) ^ 21 := by
  obtain ⟨h1, h2⟩ := P.eta_cases hG
  rcases h2 with h | ⟨f, -, -, hl, -, hhi⟩
  · rw [h]; have : (0 : ℝ) ≤ 3 * (1 / 2) ^ 21 := by positivity
    linarith
  · have : (1 / 2 : ℝ) ^ P.C.l 10 f ≤ (1 / 2) ^ 21 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
    linarith

/-- (11) 处 Q = R：x · Lf · Rf = R_m。 -/
lemma xLR_eq_R {m : ℕ} (hG : P.Good m) (h : P.Rval (m + 1) = P.Rval m ^ 2) :
    (1 / 2 : ℝ) ^ P.wexp m * P.Lf m * P.Rf m = P.Rval m := by
  obtain ⟨hi, hg, he, -⟩ := hG
  have hq := P.Q_nine hi hg he
  have hs := P.Y_succ_of_sq h
  have hY1 := P.Yi_pos hi hg
  have hY : (0 : ℝ) < P.Yi m := by exact_mod_cast (show 0 < P.Yi m by omega)
  rw [hq] at hs
  have := mul_left_cancel₀ hY.ne' hs
  linarith

/-- 三个不同的余下门不能有同一个物理邻居。 -/
lemma not_three_nbr {g0 g1 g2 f : ℕ} (h01 : g0 ≠ g1) (h02 : g0 ≠ g2) (h12 : g1 ≠ g2)
    (r0 : g0 ∈ P.Rem) (r1 : g1 ∈ P.Rem) (r2 : g2 ∈ P.Rem)
    (n0 : f = P.C.sp g0 ∨ (P.HasNext g0 ∧ f = P.nxt g0))
    (n1 : f = P.C.sp g1 ∨ (P.HasNext g1 ∧ f = P.nxt g1))
    (n2 : f = P.C.sp g2 ∨ (P.HasNext g2 ∧ f = P.nxt g2)) : False := by
  have conv : ∀ g, (f = P.C.sp g ∨ (P.HasNext g ∧ f = P.nxt g)) → f = P.C.sp g ∨ P.C.sp f = g := by
    intro g h
    rcases h with h | ⟨hn, rfl⟩
    · exact Or.inl h
    · exact Or.inr (P.nxt_spec hn).2
  rcases conv g0 n0 with a0 | a0 <;> rcases conv g1 n1 with a1 | a1 <;>
    rcases conv g2 n2 with a2 | a2
  · exact h01 (P.next_unique r0 r1 a0.symm a1.symm)
  · exact h01 (P.next_unique r0 r1 a0.symm a1.symm)
  · exact h02 (P.next_unique r0 r2 a0.symm a2.symm)
  · exact h12 (a1.symm.trans a2)
  · exact h12 (P.next_unique r1 r2 a1.symm a2.symm)
  · exact h02 (a0.symm.trans a2)
  · exact h01 (a0.symm.trans a1)
  · exact h01 (a0.symm.trans a1)

/-- η 的代数：L0 ∈ (1, 1.001] 时 L0^2 − 1、L0^4 − 1 都在 [L0 − 1, 5(L0 − 1)] 内。 -/
lemma eta_algebra {L0 : ℝ} (h1 : 1 < L0) (h2 : L0 ≤ 1 + 1 / 1000) :
    L0 - 1 ≤ L0 ^ 2 - 1 ∧ L0 ^ 2 - 1 ≤ 5 * (L0 - 1) ∧
      L0 - 1 ≤ L0 ^ 4 - 1 ∧ L0 ^ 4 - 1 ≤ 5 * (L0 - 1) := by
  have e2 : L0 ^ 2 - 1 = (L0 - 1) * (L0 + 1) := by ring
  have e4 : L0 ^ 4 - 1 = (L0 - 1) * ((L0 + 1) * (L0 ^ 2 + 1)) := by ring
  have hp : 0 < L0 - 1 := by linarith
  have hsq : L0 ^ 2 ≤ 2 := by nlinarith
  have hsq1 : 1 ≤ L0 ^ 2 := by nlinarith
  have hX1 : 1 ≤ (L0 + 1) * (L0 ^ 2 + 1) := by nlinarith
  have hX2 : (L0 + 1) * (L0 ^ 2 + 1) ≤ 5 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; nlinarith
  · rw [e2]; nlinarith
  · rw [e4]; nlinarith
  · rw [e4]; nlinarith

/-- 两个邻居跨度相近（由 η 的比值）。 -/
lemma span_close {a0 a1 : ℕ} {η0 η1 : ℝ}
    (lo0 : (1 / 2 : ℝ) ^ (a0 + 2) ≤ η0) (hi0 : η0 ≤ 3 * (1 / 2 : ℝ) ^ a0)
    (lo1 : (1 / 2 : ℝ) ^ (a1 + 2) ≤ η1) (hi1 : η1 ≤ 3 * (1 / 2 : ℝ) ^ a1)
    (r1 : η0 ≤ η1) (r2 : η1 ≤ 5 * η0) :
    a0 ≤ a1 + 100 ∧ a1 ≤ a0 + 100 := by
  rw [pow_add] at lo0 lo1
  have h1 : (1 / 2 : ℝ) ^ a1 ≤ 60 * (1 / 2) ^ a0 := by norm_num at lo0 lo1 ⊢; linarith
  have h2 : (1 / 2 : ℝ) ^ a0 ≤ 12 * (1 / 2) ^ a1 := by norm_num at lo0 lo1 ⊢; linarith
  have := le_add_of_half_pow_le (by norm_num) h1
  have := le_add_of_half_pow_le (by norm_num) h2
  omega

/-- 连续三次 (11)，且第一个位置不与跨度相近的门相邻：第一个乘子无相互作用。 -/
theorem three_first {k : ℕ} (hG0 : P.Good k) (hG1 : P.Good (k + 1)) (hG2 : P.Good (k + 2))
    (hN0 : ¬ P.Near k)
    (e0 : P.Rval (k + 1) = P.Rval k ^ 2) (e1 : P.Rval (k + 2) = P.Rval (k + 1) ^ 2)
    (e2 : P.Rval (k + 3) = P.Rval (k + 2) ^ 2) : P.Lf k * P.Rf k = 1 := by
  have q0 := P.xLR_eq_R hG0 e0
  have q1 := P.xLR_eq_R hG1 e1
  have q2 := P.xLR_eq_R hG2 e2
  obtain ⟨L0ge, c0⟩ := P.eta_cases hG0
  obtain ⟨L1ge, c1⟩ := P.eta_cases hG1
  obtain ⟨L2ge, c2⟩ := P.eta_cases hG2
  have L0le := P.Lr_le hG0
  obtain ⟨L0, hL0⟩ : ∃ L, L = P.Lf k * P.Rf k := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L, L = P.Lf (k + 1) * P.Rf (k + 1) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L, L = P.Lf (k + 2) * P.Rf (k + 2) := ⟨_, rfl⟩
  rw [mul_assoc, ← hL0] at q0
  rw [mul_assoc, ← hL1] at q1
  rw [mul_assoc, ← hL2] at q2
  rw [← hL0] at L0ge c0 L0le ⊢
  rw [← hL1] at L1ge c1
  rw [← hL2] at L2ge c2
  have hs : (3 : ℝ) * (1 / 2) ^ 21 ≤ 1 / 1000 := by norm_num
  have m1 : (1 / 2 : ℝ) ^ (2 * P.wexp k) * L0 ^ 2 = (1 / 2) ^ P.wexp (k + 1) * L1 := by
    rw [q1, e0, ← q0]; ring
  have m2 : (1 / 2 : ℝ) ^ (4 * P.wexp k) * L0 ^ 4 = (1 / 2) ^ P.wexp (k + 2) * L2 := by
    rw [q2, e1, e0, ← q0]; ring
  have hsq : L0 ^ 2 ≤ 101 / 100 := by nlinarith
  have hL0sq : L0 ^ 2 < 2 := by linarith
  have hL0q : L0 ^ 4 < 2 := by
    have : L0 ^ 4 = (L0 ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hsq1 : 1 ≤ L0 ^ 2 := by nlinarith
  have hq1 : 1 ≤ L0 ^ 4 := by
    have : L0 ^ 4 = (L0 ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have L1le : L1 < 2 := by
    obtain ⟨-, h⟩ := half_pow_mantissa hsq1 hL0sq L1ge (by
      rcases c1 with h | ⟨f, -, -, hl, -, hhi⟩
      · rw [h]; norm_num
      · have : (1 / 2 : ℝ) ^ P.C.l 10 f ≤ (1 / 2) ^ 21 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
        linarith) m1
    rw [← h]; exact hL0sq
  have L2le : L2 < 2 := by
    rcases c2 with h | ⟨f, -, -, hl, -, hhi⟩
    · rw [h]; norm_num
    · have : (1 / 2 : ℝ) ^ P.C.l 10 f ≤ (1 / 2) ^ 21 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
      linarith
  obtain ⟨-, eL1⟩ := half_pow_mantissa hsq1 hL0sq L1ge L1le m1
  obtain ⟨-, eL2⟩ := half_pow_mantissa hq1 hL0q L2ge L2le m2
  by_contra hne
  rcases c0 with h0 | ⟨f0, hf0I, hf0n, -, lo0, hi0⟩
  · exact hne h0
  have hη0 : 0 < L0 - 1 := lt_of_lt_of_le (by positivity) lo0
  have hL0s : L0 ≤ 1 + 1 / 1000 := by linarith
  obtain ⟨hη1a, hη1b, hη2a, hη2b⟩ := eta_algebra (by linarith) hL0s
  rw [eL1] at hη1a hη1b
  rw [eL2] at hη2a hη2b
  rcases c1 with h1 | ⟨f1, hf1I, hf1n, -, lo1, hi1⟩
  · rw [h1] at hη1a; linarith
  rcases c2 with h2 | ⟨f2, hf2I, hf2n, -, lo2, hi2⟩
  · rw [h2] at hη2a; linarith
  obtain ⟨a01, a10⟩ := span_close lo0 hi0 lo1 hi1 hη1a hη1b
  obtain ⟨a02, a20⟩ := span_close lo0 hi0 lo2 hi2 hη2a hη2b
  have hf0F : f0 ∈ P.C.Fset 10 := P.Iset_sub _ hG0.1.le hf0I
  have hf1F : f1 ∈ P.C.Fset 10 := P.Iset_sub _ hG1.1.le hf1I
  have hf2F : f2 ∈ P.C.Fset 10 := P.Iset_sub _ hG2.1.le hf2I
  have nearOf : ∀ f', f' ∈ P.C.Fset 10 → f' ≠ f0 → P.C.l 10 f0 ≤ P.C.l 10 f' + 100 →
      P.C.l 10 f' ≤ P.C.l 10 f0 + 100 → False := by
    intro f' hf' hne' h1 h2
    apply hN0
    have hc : P.CloseF f0 := ⟨f', hf', hne', h1, h2⟩
    rcases hf0n with h | ⟨hn, h⟩
    · rw [h] at hc hf0F; exact Or.inl ⟨hf0F, hc⟩
    · rw [h] at hc; exact Or.inr ⟨hn, hc⟩
  have e01 : f1 = f0 := by
    by_contra h; exact nearOf f1 hf1F h a01 a10
  have e02 : f2 = f0 := by
    by_contra h; exact nearOf f2 hf2F h a02 a20
  rw [e01] at hf1n
  rw [e02] at hf2n
  have hlt0 := hG0.1
  have hlt1 := hG1.1
  have hlt2 := hG2.1
  exact P.not_three_nbr
    (fun h => by have := P.gate_inj hlt0 hlt1 h; omega)
    (fun h => by have := P.gate_inj hlt0 hlt2 h; omega)
    (fun h => by have := P.gate_inj hlt1 hlt2 h; omega)
    hG0.2.1.1 hG1.2.1.1 hG2.2.1.1 hf0n hf1n hf2n

end Setting

end Scholz
