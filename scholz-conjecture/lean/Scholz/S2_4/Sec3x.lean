module

public import Scholz.S2_4.Sec3w

@[expose] public section

/-!
# (11)：一段内除至多三次外 R_{i+j+1} = R_{i+j}^2

令 r_s = β_{s+1}/β_s。由 γ 的秩一与 β 的界，r 在物理上分离的两位上满足对角多重集相等；
由 dep_bits_le，至多三位影响 r。r 与位 j 无关时 β_{2^{j+1}} β_0 = β_{2^j}^2，
代入 (10) 得 R_{i+j+1} = R_{i+j}^2，此时 Y_{i+j+1} = Y_{i+j}(1 + R_{i+j})。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- 位集合（截在 range 20 内）对应的整数。 -/
def sig (T : Finset ℕ) : ℕ := ∑ k ∈ T ∩ Finset.range 20, 2 ^ k

lemma sig_lt (T : Finset ℕ) : sig T < 2 ^ 20 := by
  unfold sig
  calc ∑ k ∈ T ∩ Finset.range 20, 2 ^ k ≤ ∑ k ∈ Finset.range 20, 2 ^ k :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ < 2 ^ 20 := by simp [Finset.sum_range_succ]

lemma sig_of_sub {T : Finset ℕ} (hT : T ⊆ Finset.range 20) : sig T = ∑ k ∈ T, 2 ^ k := by
  unfold sig; rw [Finset.inter_eq_left.mpr hT]

lemma sig_insert {T : Finset ℕ} (hT : T ⊆ Finset.range 20) {p : ℕ} (hp : p < 20) (hpT : p ∉ T) :
    sig (insert p T) = 2 ^ p + sig T := by
  have hT' : insert p T ⊆ Finset.range 20 := Finset.insert_subset (Finset.mem_range.mpr hp) hT
  rw [sig_of_sub hT', sig_of_sub hT, Finset.sum_insert hpT]

lemma bitsF_sig {T : Finset ℕ} (hT : T ⊆ Finset.range 20) : bitsF (sig T) = T := by
  rw [sig_of_sub hT]; unfold bitsF; rw [Finset.toFinset_bitIndices_sum_two_pow]

lemma testBit_sig {T : Finset ℕ} (hT : T ⊆ Finset.range 20) {p : ℕ} (hpT : p ∉ T) :
    (sig T).testBit p = false := by
  rw [Bool.eq_false_iff]; intro h
  rw [← mem_bitsF, bitsF_sig hT] at h
  exact hpT h

lemma sig_bitsF {s : ℕ} (hs : s < 2 ^ 20) : sig (bitsF s) = s := by
  have hsub : bitsF s ⊆ Finset.range 20 := fun k hk => Finset.mem_range.mpr (lt_of_mem_bitsF hs hk)
  rw [sig_of_sub hsub]; unfold bitsF; exact Finset.sum_toFinset_bitIndices_two_pow s

/-- r_s = β_{s+1}/β_s。 -/
noncomputable def rr (i s : ℕ) : ℝ := (P.bet i (s + 1) : ℝ) / P.bet i s

lemma bet_zero (i : ℕ) : P.bet i 0 = 2 ^ P.Ex i := by unfold bet; simp

section W

variable {i : ℕ} (hw : P.Win i)
include hw

lemma betR_pos {s : ℕ} (hs : s ≤ 2 ^ 20) : (0 : ℝ) < P.bet i s := by
  exact_mod_cast P.bet_pos hw hs

lemma rr_pos {s : ℕ} (hs : s < 2 ^ 20) : 0 < P.rr i s :=
  div_pos (P.betR_pos hw hs) (P.betR_pos hw hs.le)

/-- 分离两位上的对角多重集相等。 -/
lemma diag {p q : ℕ} (hp : p < 20) (hq : q < 20) (hpq : p ≠ q)
    (hsep : 2 ≤ Int.natAbs ((P.piw i p : ℤ) - P.piw i q))
    {T : Finset ℕ} (hT : T ⊆ Finset.range 20) (hpT : p ∉ T) (hqT : q ∉ T) :
    (P.rr i (sig T) = P.rr i (sig (insert p T)) ∧
        P.rr i (sig (insert p (insert q T))) = P.rr i (sig (insert q T))) ∨
      (P.rr i (sig T) = P.rr i (sig (insert q T)) ∧
        P.rr i (sig (insert p (insert q T))) = P.rr i (sig (insert p T))) := by
  have hqT' : insert q T ⊆ Finset.range 20 := Finset.insert_subset (Finset.mem_range.mpr hq) hT
  have hpqT : p ∉ insert q T := by rw [Finset.mem_insert]; push_neg; exact ⟨hpq, hpT⟩
  set s := sig T with hsdef
  have e1 : sig (insert p T) = s + 2 ^ p := by rw [sig_insert hT hp hpT]; ring
  have e2 : sig (insert q T) = s + 2 ^ q := by rw [sig_insert hT hq hqT]; ring
  have e3 : sig (insert p (insert q T)) = s + 2 ^ p + 2 ^ q := by
    rw [sig_insert hqT' hp hpqT, sig_insert hT hq hqT]; ring
  rw [e1, e2, e3]
  have hs : s + 2 ^ p + 2 ^ q < 2 ^ 20 := by rw [← e3]; exact sig_lt _
  have hsp : s + 2 ^ p < 2 ^ 20 := lt_of_le_of_lt (Nat.le_add_right _ _) hs
  have hsq : s + 2 ^ q < 2 ^ 20 := by rw [← e2]; exact sig_lt _
  have hs0 : s < 2 ^ 20 := sig_lt _
  have hg := P.gam_rank_one hw hp hq hsep hs (testBit_sig hT hpT) (testBit_sig hT hqT) hpq
  -- γ_s = X β_s − β_{s+1}
  have hγ : ∀ x, (P.gam i x : ℤ) = 2 ^ P.Sval i * P.bet i x - P.bet i (x + 1) := by
    intro x; have := P.bet_succ i x; linarith
  have hgz : ((P.gam i s : ℤ)) * (P.gam i (s + 2 ^ p + 2 ^ q)) =
      (P.gam i (s + 2 ^ p)) * (P.gam i (s + 2 ^ q)) := by
    have : ((P.gam i (s + 2 ^ p + 2 ^ q) * P.gam i s : ℕ) : ℤ) =
        ((P.gam i (s + 2 ^ p) * P.gam i (s + 2 ^ q) : ℕ) : ℤ) := by rw [hg]
    push_cast at this; linarith
  rw [hγ, hγ, hγ, hγ] at hgz
  have hX : (2 : ℤ) ≤ 2 ^ P.Sval i := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P.Sval i := pow_le_pow_right₀ (by norm_num) (P.Sval_pos i)
  have B := fun x (hx : x ≤ 2 ^ 20) => P.abs_bet_le hw hx
  obtain ⟨f1, f2, f3⟩ := three_eqs hX (P.Bm_small hw) hgz
    (B _ hs0.le) (B _ hs0) (B _ hsp.le) (B _ hsp) (B _ hsq.le) (B _ hsq) (B _ hs.le) (B _ hs)
  have r1 : ((P.bet i s : ℝ)) * P.bet i (s + 2 ^ p + 2 ^ q) =
      (P.bet i (s + 2 ^ p) : ℝ) * P.bet i (s + 2 ^ q) := by exact_mod_cast f1
  have r2 : ((P.bet i (s + 1) : ℝ)) * P.bet i (s + 2 ^ p + 2 ^ q + 1) =
      (P.bet i (s + 2 ^ p + 1) : ℝ) * P.bet i (s + 2 ^ q + 1) := by exact_mod_cast f2
  have r3 : (P.bet i s : ℝ) * P.bet i (s + 2 ^ p + 2 ^ q + 1) +
      (P.bet i (s + 1) : ℝ) * P.bet i (s + 2 ^ p + 2 ^ q) =
      (P.bet i (s + 2 ^ p) : ℝ) * P.bet i (s + 2 ^ q + 1) +
        (P.bet i (s + 2 ^ p + 1) : ℝ) * P.bet i (s + 2 ^ q) := by exact_mod_cast f3
  rcases multiset_eq (P.betR_pos hw hs0.le) (P.betR_pos hw hsp.le) (P.betR_pos hw hsq.le)
    (P.betR_pos hw hs.le) r1 r2 r3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; unfold rr; exact ⟨h1, h2⟩
  · right; unfold rr; exact ⟨h1, h2⟩

/-- 至多三位影响 r。 -/
theorem dep_le_three :
    ((Finset.range 20).filter (fun j => ∃ T ⊆ Finset.range 20, j ∉ T ∧
      P.rr i (sig T) ≠ P.rr i (sig (insert j T)))).card ≤ 3 := by
  apply dep_bits_le 20 (fun T => P.rr i (sig T)) (fun T => P.rr_pos hw (sig_lt T)) (P.piw i)
    (P.piw_inj hw)
  intro p hp q hq hpq hsep T hT hpT hqT
  exact P.diag hw hp hq hpq hsep hT hpT hqT

/-- 连乘：β_{a+m} = β_a ∏_{k<m} r_{a+k}。 -/
lemma bet_telescope (a : ℕ) : ∀ m, a + m ≤ 2 ^ 20 →
    (P.bet i (a + m) : ℝ) = P.bet i a * ∏ k ∈ Finset.range m, P.rr i (a + k) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
    unfold rr
    have : (P.bet i (a + m) : ℝ) ≠ 0 := (P.betR_pos hw (by omega)).ne'
    rw [mul_div_cancel₀ _ this]
    rfl

/-- r 与位 j 无关时 β_{2^{j+1}} β_0 = β_{2^j}^2。 -/
lemma bet_sq {j : ℕ} (hj : j < 20)
    (hind : ∀ T ⊆ Finset.range 20, j ∉ T → P.rr i (sig T) = P.rr i (sig (insert j T))) :
    (P.bet i (2 ^ (j + 1)) : ℝ) * P.bet i 0 = (P.bet i (2 ^ j) : ℝ) ^ 2 := by
  have h2j : 2 ^ j + 2 ^ j ≤ 2 ^ 20 := by
    rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hj
  have hshift : ∀ k ∈ Finset.range (2 ^ j), P.rr i (2 ^ j + k) = P.rr i (0 + k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk20 : k < 2 ^ 20 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hj.le)
    have hsub : bitsF k ⊆ Finset.range 20 := fun x hx => Finset.mem_range.mpr (lt_of_mem_bitsF hk20 hx)
    have hjT : j ∉ bitsF k := by
      rw [mem_bitsF, Nat.testBit_eq_false_of_lt hk]; simp
    have := hind (bitsF k) hsub hjT
    rw [sig_insert hsub hj hjT, sig_bitsF hk20] at this
    rw [zero_add, this]
  have t1 := P.bet_telescope hw (2 ^ j) (2 ^ j) h2j
  have t0 := P.bet_telescope hw 0 (2 ^ j) (by omega)
  rw [Finset.prod_congr rfl hshift] at t1
  rw [zero_add] at t0
  have e : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  rw [e, t1, t0]
  ring

/-- (11)：窗口内除至多三次外 R_{i+j+1} = R_{i+j}^2。 -/
theorem eleven :
    ((Finset.range 20).filter (fun j => P.Rval (i + j + 1) ≠ P.Rval (i + j) ^ 2)).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (P.dep_le_three hw)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  refine ⟨hj.1, ?_⟩
  by_contra hno
  push_neg at hno
  apply hj.2
  have hsq := P.bet_sq hw hj.1 (fun T hT hjT => hno T hT hjT)
  have hb1 := P.bet_two_pow hw (j := j + 1) (by omega)
  have hb0 := P.bet_two_pow hw (j := j) (by omega)
  rw [P.bet_zero] at hsq
  have hbR : ∀ m, m ≤ 20 → (P.bet i (2 ^ m) : ℝ) =
      2 ^ P.Ex i * ((2 : ℝ) ^ P.Sval i) ^ (2 ^ m) * P.Rval (i + m) := by
    intro m hm
    have h := P.bet_two_pow hw (j := m) hm
    have hr : ((P.bet i (2 ^ m) * 2 ^ P.n : ℤ) : ℝ) =
        ((2 ^ P.Ex i * (2 ^ P.Sval i) ^ (2 ^ m) * (2 ^ P.n - P.Yi (i + m)) : ℤ) : ℝ) := by rw [h]
    push_cast at hr
    unfold Rval
    have hN : (2 : ℝ) ^ P.n ≠ 0 := by positivity
    field_simp
    linarith
  rw [hbR (j + 1) (by omega), hbR j (by omega)] at hsq
  have hpos : (0 : ℝ) < (2 ^ P.Ex i) ^ 2 * ((2 : ℝ) ^ P.Sval i) ^ (2 ^ (j + 1)) := by positivity
  have e : ((2 : ℝ) ^ P.Sval i) ^ (2 ^ (j + 1)) = (((2 : ℝ) ^ P.Sval i) ^ (2 ^ j)) ^ 2 := by
    rw [pow_succ 2 j, pow_mul]
  have : (2 ^ P.Ex i) ^ 2 * ((2 : ℝ) ^ P.Sval i) ^ (2 ^ (j + 1)) * P.Rval (i + (j + 1)) =
      (2 ^ P.Ex i) ^ 2 * ((2 : ℝ) ^ P.Sval i) ^ (2 ^ (j + 1)) * P.Rval (i + j) ^ 2 := by
    rw [e]; rw [e] at hsq; push_cast at hsq ⊢; linear_combination hsq
  have := mul_left_cancel₀ hpos.ne' this
  rw [show i + (j + 1) = i + j + 1 by ring] at this
  exact this

end W

/-- 平方关系给出乘子：R_{k+1} = R_k^2 ⇒ Y_{k+1} = Y_k (1 + R_k)。 -/
theorem Y_succ_of_sq {k : ℕ} (h : P.Rval (k + 1) = P.Rval k ^ 2) :
    (P.Yi (k + 1) : ℝ) = P.Yi k * (1 + P.Rval k) := by
  unfold Rval at h ⊢
  have hN : (2 : ℝ) ^ P.n ≠ 0 := by positivity
  have e : (P.Yi (k + 1) : ℝ) = 2 ^ P.n * (1 - (1 - (P.Yi k : ℝ) / 2 ^ P.n) ^ 2) := by
    rw [← h]; field_simp; ring
  rw [e]; field_simp; ring

end Scholz.Setting
