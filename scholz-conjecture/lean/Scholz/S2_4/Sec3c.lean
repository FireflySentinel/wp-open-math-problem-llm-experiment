module

public import Scholz.S2_4.Sec3b

@[expose] public section

/-!
# 3.1 节（三）：干净门的局部结构

对干净的门 j（Cl j），记 U = sp j，s = h(U)，r = h(j)，l = r − s（> 20）。则
* h(U + m) = s + m（0 ≤ m ≤ l），U+1, …, U+l 都是 G 门（各层唯一的点），j = U + l + 1；
* bp j = j − 1（第 r 层的 G 门 A），j + 1 是第 r+1 层的 G 门；
* U+2, …, U+l 都是倍增（两父都是前一个点）；
* 读区间内部点的门只有：内部点 p < j−1 只被 p+1 读；A = j−1 只被 j（大父）和 j+1 读；
  j 只被 j+1 或某个以 j 为小父的 F 门读。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

section Clean

variable {j : ℕ}

lemma Cl_Rem (hj : P.Cl j) : j ∈ P.Rem := hj.1

lemma Cl_F (hj : P.Cl j) : j ∈ P.C.Fset 10 := ((P.mem_Rem).mp hj.1).1

lemma Cl_pos (hj : P.Cl j) : 0 < j ∧ j ≤ P.C.N := ((P.C.mem_Fset).mp (P.Cl_F hj)).1

lemma Cl_span (hj : P.Cl j) : P.C.h 10 (P.C.sp j) + 21 ≤ P.C.h 10 j := by
  have h1 := ((P.mem_Rem).mp hj.1).2.2
  have h2 := P.C.h_mono 10 (P.C.sp_lt (P.Cl_pos hj).1 (P.Cl_pos hj).2).le
  unfold Chain.l at h1; omega

lemma zero_mem_Bd : 0 ∈ P.Bd := by unfold Bd; simp

lemma H_mem_Bd : P.C.H 10 ∈ P.Bd := by unfold Bd; simp

lemma Cl_s (hj : P.Cl j) : 30 < P.C.h 10 (P.C.sp j) := by
  rcases hj.2 0 P.zero_mem_Bd with h | h <;> omega

lemma Cl_r (hj : P.Cl j) : P.C.h 10 j + 30 < P.C.H 10 := by
  rcases hj.2 _ P.H_mem_Bd with h | h
  · have := P.C.h_mono 10 (P.Cl_pos hj).2
    have := P.C.h_mono 10 (P.C.sp_lt (P.Cl_pos hj).1 (P.Cl_pos hj).2).le
    unfold Chain.H at h; omega
  · exact h

lemma Cl_lt_N (hj : P.Cl j) : j < P.C.N := by
  have h := P.Cl_r hj
  by_contra hc
  have : j = P.C.N := by have := (P.Cl_pos hj).2; omega
  unfold Chain.H at h; rw [this] at h; omega

lemma Cl_not_B (hj : P.Cl j) {v : ℕ} (hv : v ∈ P.C.Bset 10)
    (h1 : P.C.h 10 (P.C.sp j) ≤ P.C.h 10 v + 30) (h2 : P.C.h 10 v ≤ P.C.h 10 j + 30) : False := by
  have : P.C.h 10 v ∈ P.Bd := by
    unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
    left; left; left; exact ⟨v, hv, rfl⟩
  rcases hj.2 _ this with h | h <;> omega

lemma Cl_not_Rm (hj : P.Cl j) {v : ℕ} (hv : v ∈ P.Rm)
    (h1 : P.C.h 10 (P.C.sp j) ≤ P.C.h 10 v + 30) (h2 : P.C.h 10 v ≤ P.C.h 10 j + 30) : False := by
  have : P.C.h 10 v ∈ P.Bd := by
    unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
    left; left; right; exact ⟨v, hv, rfl⟩
  rcases hj.2 _ this with h | h <;> omega

lemma Cl_not_Rm_sp (hj : P.Cl j) {v : ℕ} (hv : v ∈ P.Rm)
    (h1 : P.C.h 10 (P.C.sp j) ≤ P.C.h 10 (P.C.sp v) + 30)
    (h2 : P.C.h 10 (P.C.sp v) ≤ P.C.h 10 j + 30) : False := by
  have : P.C.h 10 (P.C.sp v) ∈ P.Bd := by
    unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
    left; right; exact ⟨v, hv, rfl⟩
  rcases hj.2 _ this with h | h <;> omega

/-- 区间附近的 F 门只有 j 本身和头在第 s 层的前一个门。 -/
lemma Cl_F_near (hj : P.Cl j) {v : ℕ} (hv : v ∈ P.C.Fset 10)
    (h1 : P.C.h 10 (P.C.sp j) ≤ P.C.h 10 v) (h2 : P.C.h 10 v ≤ P.C.h 10 j + 20) :
    v = j ∨ (v < j ∧ P.C.h 10 v = P.C.h 10 (P.C.sp j)) := by
  have hvR : v ∈ P.Rem := by
    unfold Rem; rw [Finset.mem_sdiff]
    exact ⟨hv, fun hRm => P.Cl_not_Rm hj hRm (by omega) (by omega)⟩
  rcases lt_trichotomy v j with hlt | heq | hgt
  · right; exact ⟨hlt, by have := P.h_le_h_sp_of_Rem hv hj.1 hlt; omega⟩
  · left; exact heq
  · exfalso
    have h3 := P.h_le_h_sp_of_Rem (P.Cl_F hj) hvR hgt
    have h4 := ((P.mem_Rem).mp hvR).2.2
    have h5 := P.C.h_mono 10 (P.C.sp_lt (((P.C.mem_Fset).mp hv).1.1) ((P.C.mem_Fset).mp hv).1.2).le
    unfold Chain.l at h4; omega

lemma G_of_step {v : ℕ} (h0 : 0 < v) (hN : v ≤ P.C.N) (h : P.C.h 10 (v - 1) < P.C.h 10 v) :
    v ∈ P.C.Gset 10 := by
  by_contra hG
  rw [P.C.h_of_not_mem_G h0 hG] at h; omega

lemma h_succ_le' (v : ℕ) : P.C.h 10 (v + 1) ≤ P.C.h 10 v + 1 := P.C.h_le_succ 10 v

/-- 第 s+m 层逐个只有一个点：h(U + m) = s + m（0 ≤ m ≤ l）。 -/
lemma Cl_h_U_add (hj : P.Cl j) :
    ∀ m, m ≤ P.C.h 10 j - P.C.h 10 (P.C.sp j) →
      P.C.h 10 (P.C.sp j + m) = P.C.h 10 (P.C.sp j) + m := by
  have hspan := P.Cl_span hj
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hU := P.C.sp_lt hj0 hjN
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hle := P.h_succ_le' (P.C.sp j + m)
    rw [show P.C.sp j + (m + 1) = P.C.sp j + m + 1 by ring]
    by_cases hj' : P.C.sp j + m + 1 ≤ j
    · have hge := P.C.h_mono 10 (show P.C.sp j + m ≤ P.C.sp j + m + 1 by omega)
      by_contra hne
      have hsame : P.C.h 10 (P.C.sp j + m + 1) = P.C.h 10 (P.C.sp j) + m := by omega
      have hvN : P.C.sp j + m + 1 ≤ P.C.N := by omega
      have hne_j : P.C.sp j + m + 1 ≠ j := by intro h; rw [h] at hsame; omega
      rcases P.C.trichotomy 10 (j := P.C.sp j + m + 1) (by omega) hvN with hF | hB | hG
      · rcases P.Cl_F_near hj hF (by omega) (by omega) with h | ⟨hlt, hh⟩
        · exact hne_j h
        · have hm0 : m = 0 := by omega
          subst hm0
          exact ((P.mem_Rem).mp hj.1).2.1 ⟨P.C.sp j + 0 + 1, hF, by omega, hlt⟩
      · exact P.Cl_not_B hj hB (by omega) (by omega)
      · have := P.C.h_of_mem_G hG
        simp only [Nat.add_sub_cancel] at this
        omega
    · have := P.C.h_mono 10 (show j ≤ P.C.sp j + m + 1 by omega)
      omega

lemma Cl_j_eq (hj : P.Cl j) :
    j = P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) + 1 := by
  have hspan := P.Cl_span hj
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hU := P.C.sp_lt hj0 hjN
  have hUl := P.Cl_h_U_add hj (P.C.h 10 j - P.C.h 10 (P.C.sp j)) le_rfl
  have hUl1 := P.Cl_h_U_add hj (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) (by omega)
  have hUlj : P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) ≤ j := by
    by_contra hc; rw [not_le] at hc
    have hj1 : j ≤ P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) := by omega
    have := P.C.h_mono 10 hj1
    omega
  have hUlG : P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) ∈ P.C.Gset 10 := by
    apply P.G_of_step (by omega) (by omega)
    rw [show P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) - 1 =
      P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) by omega, hUl1, hUl]; omega
  have hne : P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) ≠ j :=
    fun h => P.C.F_not_G (P.Cl_F hj) (h ▸ hUlG)
  by_contra hc
  have hv : P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) + 1 < j := by omega
  have h1 := P.C.h_mono 10
    (show P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) ≤
      P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) + 1 by omega)
  have h2 := P.C.h_mono 10 hv.le
  have hvh : P.C.h 10 (P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) + 1) = P.C.h 10 j := by
    omega
  rcases P.C.trichotomy 10 (j := P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j)) + 1)
    (by omega) (by omega) with hF | hB | hG
  · rcases P.Cl_F_near hj hF (by omega) (by omega) with h | ⟨_, hh⟩
    · omega
    · omega
  · exact P.Cl_not_B hj hB (by omega) (by omega)
  · have := P.C.G_unique 10 hG hUlG (by rw [hvh, hUl]; omega)
    omega

end Clean

end Scholz.Setting
