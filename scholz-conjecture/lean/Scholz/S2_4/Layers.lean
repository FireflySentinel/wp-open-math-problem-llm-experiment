module

public import Scholz.Chain

@[expose] public section

/-!
# 层高与父项所在层（第 2 节开头）

* G 门的两个父都在前一层；
* F 门（z ≥ 1）的大父在同层；
* 每个门的大父至多跨一层；
* B 门的任一父至多跨 2(z+1) 层。

证明全部化成整数不等式：G 门等价于 8·a(j-1)^4 < a(j)^4，F 门等价于 2^z·sv ≤ bv，
跨过 k 个 G 门时 8^k·a(i)^4 ≤ a(j)^4。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

lemma g_ge_iff {z j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    (z : ℝ) ≤ C.g j ↔ 2 ^ z * C.sv j ≤ C.bv j := by
  unfold g
  have hs : (0 : ℝ) < C.sv j := by exact_mod_cast C.sv_pos h0 hN
  have hb : (0 : ℝ) < C.bv j := by
    have := C.sv_le_bv h0 hN; have := C.sv_pos h0 hN
    exact_mod_cast (show 0 < C.bv j by omega)
  rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos hb hs), Real.rpow_natCast,
    le_div_iff₀ hs]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma g_lt_iff {z j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    C.g j < z ↔ C.bv j < 2 ^ z * C.sv j := by
  rw [← not_le, C.g_ge_iff h0 hN, not_le]

lemma δ_lt_iff {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    C.δ j < 1 / 4 ↔ 8 * C.a (j - 1) ^ 4 < C.a j ^ 4 := by
  unfold δ
  have hp : (0 : ℝ) < C.a (j - 1) := by exact_mod_cast C.a_pos (by omega)
  have hq : (0 : ℝ) < C.a j := by exact_mod_cast C.a_pos hN
  have hx : (0 : ℝ) < (C.a j : ℝ) / C.a (j - 1) := div_pos hq hp
  have e1 : 1 - Real.logb 2 ((C.a j : ℝ) / C.a (j - 1)) < 1 / 4 ↔
      (3 / 4 : ℝ) < Real.logb 2 ((C.a j : ℝ) / C.a (j - 1)) := by
    constructor <;> intro h <;> linarith
  rw [e1, Real.lt_logb_iff_rpow_lt (by norm_num) hx]
  have h8 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  rw [← pow_lt_pow_iff_left₀ hr hx.le (by norm_num : (4 : ℕ) ≠ 0), h8, div_pow,
    lt_div_iff₀ (pow_pos hp 4)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma δ_ge_iff {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    1 / 4 ≤ C.δ j ↔ C.a j ^ 4 ≤ 8 * C.a (j - 1) ^ 4 := by
  rw [← not_lt, C.δ_lt_iff h0 hN, not_lt]

/-! ## 层高的基本性质 -/

lemma h_eq_sum (z j : ℕ) :
    C.h z j = ∑ i ∈ Icc 1 j, (if i ∈ C.Gset z then 1 else 0) := by
  classical
  unfold h; rw [Finset.card_filter]

lemma h_zero (z : ℕ) : C.h z 0 = 0 := by
  rw [h_eq_sum]; simp

lemma h_succ (z j : ℕ) :
    C.h z (j + 1) = C.h z j + (if j + 1 ∈ C.Gset z then 1 else 0) := by
  rw [h_eq_sum, h_eq_sum, Finset.sum_Icc_succ_top (by omega)]

lemma h_le_succ (z j : ℕ) : C.h z (j + 1) ≤ C.h z j + 1 := by
  rw [h_succ]; split_ifs <;> omega

lemma h_mono (z : ℕ) {i j : ℕ} (hij : i ≤ j) : C.h z i ≤ C.h z j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h | h
    · rw [h_succ]; exact le_trans (ih (by omega)) (by omega)
    · rw [h]

lemma h_of_mem_G {z j : ℕ} (hj : j ∈ C.Gset z) : C.h z j = C.h z (j - 1) + 1 := by
  have h0 : 0 < j := ((C.mem_Gset).mp hj).1.1
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [h_succ]; simp [hj]

lemma h_of_not_mem_G {z j : ℕ} (h0 : 0 < j) (hj : j ∉ C.Gset z) : C.h z j = C.h z (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [h_succ]; simp [hj]

lemma F_not_G {z j : ℕ} (hF : j ∈ C.Fset z) : j ∉ C.Gset z := by
  intro hG
  have := ((C.mem_Fset).mp hF).2
  have := ((C.mem_Gset).mp hG).2.1
  linarith

lemma B_not_G {z j : ℕ} (hB : j ∈ C.Bset z) : j ∉ C.Gset z := by
  intro hG
  have := ((C.mem_Bset).mp hB).2.2
  have := ((C.mem_Gset).mp hG).2.2
  linarith

lemma F_not_B {z j : ℕ} (hF : j ∈ C.Fset z) : j ∉ C.Bset z := by
  intro hB
  have := ((C.mem_Fset).mp hF).2
  have := ((C.mem_Bset).mp hB).2.1
  linarith

/-- 跨过 h(j)-h(i) 个 G 门时 8^(h j - h i) · a(i)^4 ≤ a(j)^4。 -/
lemma growth (z : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.N) :
    8 ^ (C.h z j - C.h z i) * C.a i ^ 4 ≤ C.a j ^ 4 := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h | h
    · have ih' := ih (by omega) (by omega)
      have hmono := C.h_mono z (show i ≤ k by omega)
      have hlt : C.a k < C.a (k + 1) := C.a_lt_succ k (by omega)
      have hlt4 : C.a k ^ 4 ≤ C.a (k + 1) ^ 4 := Nat.pow_le_pow_left hlt.le 4
      by_cases hG : k + 1 ∈ C.Gset z
      · have h8 : 8 * C.a k ^ 4 < C.a (k + 1) ^ 4 := by
          have := (C.δ_lt_iff (j := k + 1) (by omega) hj).mp ((C.mem_Gset).mp hG).2.2
          simpa using this
        rw [h_succ]; simp only [hG, ↓reduceIte]
        have : C.h z k + 1 - C.h z i = (C.h z k - C.h z i) + 1 := by omega
        rw [this, pow_succ]
        calc 8 ^ (C.h z k - C.h z i) * 8 * C.a i ^ 4
            = 8 * (8 ^ (C.h z k - C.h z i) * C.a i ^ 4) := by ring
          _ ≤ 8 * C.a k ^ 4 := Nat.mul_le_mul_left _ ih'
          _ ≤ C.a (k + 1) ^ 4 := h8.le
      · rw [h_succ]; simp only [hG, ↓reduceIte, Nat.add_zero]
        exact le_trans ih' hlt4
    · rw [h]; simp

/-- 若 8·a(p)^4 > a(j-1)^4，则 p 与 j-1 同层。 -/
lemma same_layer_of_big (z : ℕ) {p j : ℕ} (hp : p ≤ j - 1) (hj : j ≤ C.N) (h0 : 0 < j)
    (hbig : C.a (j - 1) ^ 4 < 8 * C.a p ^ 4) : C.h z p = C.h z (j - 1) := by
  have hg := C.growth z hp (by omega)
  have hm := C.h_mono z hp
  by_contra hne
  have hk : 1 ≤ C.h z (j - 1) - C.h z p := by omega
  have : 8 ≤ 8 ^ (C.h z (j - 1) - C.h z p) := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ (C.h z (j - 1) - C.h z p) := Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < C.a p ^ 4 := pow_pos (C.a_pos (by omega)) 4
  nlinarith

/-- G 门的小父值的 4 次方的 8 倍大于前项的 4 次方。 -/
lemma G_sv_big {z j : ℕ} (hG : j ∈ C.Gset z) : C.a (j - 1) ^ 4 < 8 * C.sv j ^ 4 := by
  obtain ⟨⟨h0, hN⟩, -, hδ⟩ := (C.mem_Gset).mp hG
  have h8 := (C.δ_lt_iff h0 hN).mp hδ
  have hsum := C.bv_add_sv h0 hN
  have hbv := C.bv_le_prev h0 hN
  set x := C.a (j - 1)
  set y := C.a j
  set t := y - x with ht
  have hxpos : 0 < x := C.a_pos (by omega)
  have hty : t ≤ C.sv j := by omega
  have hyx : y = x + t := by have := C.prev_lt h0 hN; omega
  -- 先证 8 t^4 > x^4
  have key : x ^ 4 < 8 * t ^ 4 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h53 : 5 * t < 3 * x := by
      by_contra h'
      rw [not_lt] at h'
      have := Nat.pow_le_pow_left h' 4
      rw [mul_pow, mul_pow] at this
      have hx4 : 0 < x ^ 4 := pow_pos hxpos 4
      norm_num at this
      omega
    have h58 : 5 * y < 8 * x := by omega
    have := Nat.pow_lt_pow_left h58 (by norm_num : (4 : ℕ) ≠ 0)
    rw [mul_pow, mul_pow] at this
    norm_num at this
    omega
  calc x ^ 4 < 8 * t ^ 4 := key
    _ ≤ 8 * C.sv j ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hty 4)

/-- G 门的两个父都在前一层。 -/
lemma G_bp_layer {z j : ℕ} (hG : j ∈ C.Gset z) : C.h z (C.bp j) + 1 = C.h z j := by
  obtain ⟨⟨h0, hN⟩, -, -⟩ := (C.mem_Gset).mp hG
  have hsv := C.G_sv_big hG
  have hle : C.sv j ≤ C.bv j := C.sv_le_bv h0 hN
  have hbig : C.a (j - 1) ^ 4 < 8 * C.a (C.bp j) ^ 4 :=
    lt_of_lt_of_le hsv (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 4))
  have := C.same_layer_of_big z (by have := C.bp_lt j h0 hN; omega) hN h0 hbig
  rw [C.h_of_mem_G hG, this]

lemma G_sp_layer {z j : ℕ} (hG : j ∈ C.Gset z) : C.h z (C.sp j) + 1 = C.h z j := by
  obtain ⟨⟨h0, hN⟩, -, -⟩ := (C.mem_Gset).mp hG
  have hsv := C.G_sv_big hG
  have := C.same_layer_of_big z (by have := C.sp_lt h0 hN; omega) hN h0 hsv
  rw [C.h_of_mem_G hG, this]

/-- F 门（z ≥ 1）的大父在同层。 -/
lemma F_bp_layer {z j : ℕ} (hz : 1 ≤ z) (hF : j ∈ C.Fset z) : C.h z (C.bp j) = C.h z j := by
  obtain ⟨⟨h0, hN⟩, hg⟩ := (C.mem_Fset).mp hF
  have h2 := (C.g_ge_iff h0 hN).mp hg
  have hsum := C.bv_add_sv h0 hN
  have hprev := C.prev_lt h0 hN
  have hz2 : 2 ≤ 2 ^ z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz
  have hsv2 : 2 * C.sv j ≤ C.bv j := le_trans (Nat.mul_le_mul_right _ hz2) h2
  have h23 : 2 * C.a (j - 1) < 3 * C.bv j := by omega
  have := Nat.pow_lt_pow_left h23 (by norm_num : (4 : ℕ) ≠ 0)
  rw [mul_pow, mul_pow] at this
  norm_num at this
  have hbig : C.a (j - 1) ^ 4 < 8 * C.a (C.bp j) ^ 4 := by
    show C.a (j - 1) ^ 4 < 8 * C.bv j ^ 4
    omega
  have := C.same_layer_of_big z (by have := C.bp_lt j h0 hN; omega) hN h0 hbig
  rw [this, C.h_of_not_mem_G h0 (C.F_not_G hF)]

/-- 每个门的大父至多跨一层。 -/
lemma bp_layer_le (z : ℕ) {j : ℕ} (h0 : 0 < j) (hN : j ≤ C.N) :
    C.h z j ≤ C.h z (C.bp j) + 1 := by
  by_cases hG : j ∈ C.Gset z
  · rw [← C.G_bp_layer hG]
  · rw [C.h_of_not_mem_G h0 hG]
    have hsum := C.bv_add_sv h0 hN
    have hle := C.sv_le_bv h0 hN
    have hprev := C.prev_lt h0 hN
    have h2 : C.a (j - 1) < 2 * C.a (C.bp j) := by unfold bv at hsum hle; omega
    have h16 := Nat.pow_lt_pow_left h2 (by norm_num : (4 : ℕ) ≠ 0)
    rw [mul_pow] at h16
    norm_num at h16
    have hp : C.bp j ≤ j - 1 := by have := C.bp_lt j h0 hN; omega
    have hg := C.growth z hp (by omega)
    have hm := C.h_mono z hp
    by_contra hcon
    have hk : 2 ≤ C.h z (j - 1) - C.h z (C.bp j) := by omega
    have h64 : 64 ≤ 8 ^ (C.h z (j - 1) - C.h z (C.bp j)) := by
      calc 64 = 8 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk
    have hpos : 0 < C.a (C.bp j) ^ 4 := pow_pos (C.a_pos (by omega)) 4
    have hm64 := Nat.mul_le_mul_right (C.a (C.bp j) ^ 4) h64
    linarith

/-- B 门的小父至多跨 2(z+1) 层。 -/
lemma B_sp_layer {z j : ℕ} (hB : j ∈ C.Bset z) : C.h z j ≤ C.h z (C.sp j) + 2 * (z + 1) := by
  obtain ⟨⟨h0, hN⟩, hg, -⟩ := (C.mem_Bset).mp hB
  have hlt := (C.g_lt_iff h0 hN).mp hg
  rw [C.h_of_not_mem_G h0 (C.B_not_G hB)]
  have hsum := C.bv_add_sv h0 hN
  have hprev := C.prev_lt h0 hN
  -- a(j-1) < a j = bv + sv < (2^z + 1) sv ≤ 2^(z+1) sv
  have h1 : C.a (j - 1) < 2 ^ (z + 1) * C.sv j := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    nlinarith
  have h14 := Nat.pow_lt_pow_left h1 (by norm_num : (4 : ℕ) ≠ 0)
  rw [mul_pow, ← pow_mul] at h14
  have hp : C.sp j ≤ j - 1 := by have := C.sp_lt h0 hN; omega
  have hg' := C.growth z hp (by omega)
  have hm := C.h_mono z hp
  set k := C.h z (j - 1) - C.h z (C.sp j) with hk
  have hpos : 0 < C.sv j ^ 4 := pow_pos (C.sv_pos h0 hN) 4
  -- 8^k < 2^(4(z+1))
  have hlt8 : 8 ^ k < 2 ^ ((z + 1) * 4) := by
    unfold sv at hpos h14
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.mul_le_mul_right (C.a (C.sp j) ^ 4) hcon
    omega
  have h8 : (8 : ℕ) ^ k = 2 ^ (3 * k) := by rw [pow_mul]; norm_num
  rw [h8] at hlt8
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt8
  omega

/-- B 门的大父至多跨一层（一般结论的特例）。 -/
lemma B_bp_layer {z j : ℕ} (hB : j ∈ C.Bset z) : C.h z j ≤ C.h z (C.bp j) + 1 := by
  obtain ⟨⟨h0, hN⟩, -, -⟩ := (C.mem_Bset).mp hB
  exact C.bp_layer_le z h0 hN

end Scholz.Chain
