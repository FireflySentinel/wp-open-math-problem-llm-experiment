module

public import Scholz.S2_4.Sec3i

@[expose] public section

/-!
# (9) 的准备：加权路径数的正性、倍增、左邻门的比值、c_R 的形式

* W x u ≥ 1（u ≤ N）；
* 干净门 j 的区间内：W(U + m) = 2^{m−1} W(U + 1)（任意权重）；
* 干净门 j 的入口读 U 至少一次时：W(U) ≤ W(U + 1) ≤ 2 W(U)，从而 2^{l−1} W(U) ≤ W(j − 1) ≤ 2^l W(U)；
* c_R(i) = Wt_{nxt g}(N) · x(nxt g)（有 nxt 时），否则 0。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

lemma W_pos (x : ℕ → ℕ) : ∀ u, u ≤ P.C.N → 1 ≤ P.C.W (P.C.Fset 10) x u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [P.C.W_zero]
    · rw [P.C.W_unfold _ x h0 hu]
      have := ih _ (P.C.bp_lt u h0 hu) (by have := P.C.bp_lt u h0 hu; omega)
      omega

section Seg

variable {j : ℕ} (hj : P.Cl j)
include hj

lemma W_double' (x : ℕ → ℕ) :
    ∀ m, 1 ≤ m → m ≤ P.C.h 10 j - P.C.h 10 (P.C.sp j) →
      P.C.W (P.C.Fset 10) x (P.C.sp j + m) = 2 ^ (m - 1) * P.C.W (P.C.Fset 10) x (P.C.sp j + 1) := by
  intro m hm1 hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hjN := (P.Cl_pos hj).2
      have hje := P.Cl_j_eq hj
      obtain ⟨e1, e2⟩ := P.Cl_double hj (m := k + 1) (by omega) hm
      have hG := P.Cl_G_mid hj (m := k + 1) (by omega) hm
      have hnF : P.C.sp j + (k + 1) ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG
      rw [P.C.W_unfold _ x (by omega) (by omega), if_neg hnF, e1, e2,
        show P.C.sp j + (k + 1) - 1 = P.C.sp j + k by omega, ih (by omega) (by omega)]
      have hp : (2 : ℕ) ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hp]; ring

lemma W_A (x : ℕ → ℕ) : P.C.W (P.C.Fset 10) x (j - 1) =
    2 ^ (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) * P.C.W (P.C.Fset 10) x (P.C.sp j + 1) := by
  have hje := P.Cl_j_eq hj
  have hspan := P.Cl_span hj
  rw [show j - 1 = P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) by omega]
  exact P.W_double' hj x _ (by omega) le_rfl

/-- 第 s 层的 F 门 U 的大父是 U − 1。 -/
lemma U_bp (hUF : P.C.sp j ∈ P.C.Fset 10) : P.C.bp (P.C.sp j) = P.C.sp j - 1 := by
  obtain ⟨⟨hU0, hUN⟩, -⟩ := (P.C.mem_Fset).mp hUF
  have hl := P.C.F_bp_layer (by norm_num) hUF
  have hlt := P.C.bp_lt _ hU0 hUN
  rcases P.Cl_layer_s hj (v := P.C.bp (P.C.sp j)) (by omega) hl with h | ⟨h, _⟩
  · omega
  · exact h

/-- 入口 G 门 U+1 的父都在 {U − 1, U}。 -/
lemma U1_par : (P.C.bp (P.C.sp j + 1) = P.C.sp j ∨
      (P.C.bp (P.C.sp j + 1) = P.C.sp j - 1 ∧ P.C.sp j ∈ P.C.Fset 10)) ∧
    (P.C.sp (P.C.sp j + 1) = P.C.sp j ∨
      (P.C.sp (P.C.sp j + 1) = P.C.sp j - 1 ∧ P.C.sp j ∈ P.C.Fset 10)) := by
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  have hjN := (P.Cl_pos hj).2
  have hG := P.Cl_G_mid hj (m := 1) le_rfl (by omega)
  have hb := P.C.G_bp_layer hG
  have hs := P.C.G_sp_layer hG
  have h1 := P.Cl_hU hj 1 (by omega)
  have hbN : P.C.bp (P.C.sp j + 1) ≤ P.C.N := by
    have := P.C.bp_lt (P.C.sp j + 1) (by omega) (by omega); omega
  have hsN : P.C.sp (P.C.sp j + 1) ≤ P.C.N := by
    have := P.C.sp_lt (j := P.C.sp j + 1) (by omega) (by omega); omega
  exact ⟨P.Cl_layer_s hj hbN (by omega), P.Cl_layer_s hj hsN (by omega)⟩

/-- U 处：W(U − 1) ≤ W(U)（U 为 F 门时）。 -/
lemma W_Um1_le (x : ℕ → ℕ) (hUF : P.C.sp j ∈ P.C.Fset 10) :
    P.C.W (P.C.Fset 10) x (P.C.sp j - 1) ≤ P.C.W (P.C.Fset 10) x (P.C.sp j) := by
  obtain ⟨⟨hU0, hUN⟩, -⟩ := (P.C.mem_Fset).mp hUF
  rw [P.C.W_unfold _ x (u := P.C.sp j) hU0 hUN, P.U_bp hj hUF]
  omega

/-- 入口读 U 至少一次时：W(U) ≤ W(U+1) ≤ 2 W(U)。 -/
lemma W_U1_bounds (x : ℕ → ℕ) (hent : P.C.bp (P.C.sp j + 1) = P.C.sp j) :
    P.C.W (P.C.Fset 10) x (P.C.sp j) ≤ P.C.W (P.C.Fset 10) x (P.C.sp j + 1) ∧
      P.C.W (P.C.Fset 10) x (P.C.sp j + 1) ≤ 2 * P.C.W (P.C.Fset 10) x (P.C.sp j) := by
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  have hjN := (P.Cl_pos hj).2
  have hG := P.Cl_G_mid hj (m := 1) le_rfl (by omega)
  have hnF : P.C.sp j + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG
  rw [P.C.W_unfold _ x (u := P.C.sp j + 1) (by omega) (by omega), if_neg hnF, hent, one_mul]
  obtain ⟨-, hs⟩ := P.U1_par hj
  rcases hs with hs | ⟨hs, hUF⟩
  · rw [hs]; omega
  · rw [hs]
    have := P.W_Um1_le hj x hUF
    omega

/-- 左邻门比值：入口读 U 至少一次时 2^{l−1} W(U) ≤ W(j − 1) ≤ 2^l W(U)。 -/
lemma W_A_bounds (x : ℕ → ℕ) (hent : P.C.bp (P.C.sp j + 1) = P.C.sp j) :
    2 ^ (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) * P.C.W (P.C.Fset 10) x (P.C.sp j) ≤
        P.C.W (P.C.Fset 10) x (j - 1) ∧
      P.C.W (P.C.Fset 10) x (j - 1) ≤
        2 ^ (P.C.h 10 j - P.C.h 10 (P.C.sp j)) * P.C.W (P.C.Fset 10) x (P.C.sp j) := by
  have hspan := P.Cl_span hj
  obtain ⟨b1, b2⟩ := P.W_U1_bounds hj x hent
  rw [P.W_A hj x]
  have hp : (2 : ℕ) ^ (P.C.h 10 j - P.C.h 10 (P.C.sp j)) =
      2 ^ (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  constructor
  · exact Nat.mul_le_mul_left _ b1
  · rw [hp, mul_assoc]; exact Nat.mul_le_mul_left _ b2

end Seg

end Scholz.Setting
