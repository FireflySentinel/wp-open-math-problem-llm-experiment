module

public import Scholz.S2_4.Sec3c

@[expose] public section

/-!
# 3.1 节（四）：干净门的读取关系

对干净的门 j，U = sp j，s = h(U)，r = h(j)，l = r − s：
* bp j = j − 1；j + 1 是第 r+1 层的 G 门且 j + 1 ≤ N；
* U + m（1 ≤ m ≤ l）都是 G 门，U + m（2 ≤ m ≤ l）是倍增；
* 第 s 层只有 U，或 U 是 F 门时还有 U − 1；
* 读取：区间内部 p（U < p < j − 1）只被 p + 1 读；j − 1 只被 j（大父）与 j + 1 读；
  j 只被 j + 1 或以 j 为小父的余下 F 门读。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

section Clean

variable {j : ℕ}

lemma Cl_hU (hj : P.Cl j) (m : ℕ) (hm : m ≤ P.C.h 10 j - P.C.h 10 (P.C.sp j)) :
    P.C.h 10 (P.C.sp j + m) = P.C.h 10 (P.C.sp j) + m := P.Cl_h_U_add hj m hm

lemma Cl_G_mid (hj : P.Cl j) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ P.C.h 10 j - P.C.h 10 (P.C.sp j)) :
    P.C.sp j + m ∈ P.C.Gset 10 := by
  have hj0 := P.Cl_pos hj
  have hje := P.Cl_j_eq hj
  apply P.G_of_step (by omega) (by omega)
  have h1 := P.Cl_hU hj m hm
  have h2 := P.Cl_hU hj (m - 1) (by omega)
  rw [show P.C.sp j + m - 1 = P.C.sp j + (m - 1) by omega, h2, h1]; omega

lemma Cl_bp (hj : P.Cl j) : P.C.bp j = j - 1 := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  have hb := P.C.F_bp_layer (by norm_num) (P.Cl_F hj)
  have hblt := P.C.bp_lt j hj0 hjN
  by_contra hne
  have hle : P.C.bp j ≤ P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) := by omega
  have := P.C.h_mono 10 hle
  have := P.Cl_hU hj (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) (by omega)
  omega

lemma Cl_top (hj : P.Cl j) :
    j + 1 ≤ P.C.N ∧ P.C.h 10 (j + 1) = P.C.h 10 j + 1 ∧ j + 1 ∈ P.C.Gset 10 := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hlt := P.Cl_lt_N hj
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  have hle := P.h_succ_le' j
  have hge := P.C.h_mono 10 (show j ≤ j + 1 by omega)
  have hA := P.Cl_hU hj (P.C.h 10 j - P.C.h 10 (P.C.sp j)) le_rfl
  have hAG := P.Cl_G_mid hj (m := P.C.h 10 j - P.C.h 10 (P.C.sp j)) (by omega) le_rfl
  have hh : P.C.h 10 (j + 1) = P.C.h 10 j + 1 := by
    by_contra hne
    have heq : P.C.h 10 (j + 1) = P.C.h 10 j := by omega
    rcases P.C.trichotomy 10 (j := j + 1) (by omega) (by omega) with hF | hB | hG
    · rcases P.Cl_F_near hj hF (by omega) (by omega) with h | ⟨h1, _⟩
      · omega
      · omega
    · exact P.Cl_not_B hj hB (by omega) (by omega)
    · have := P.C.G_unique 10 hG hAG (by rw [heq, hA]; omega)
      omega
  refine ⟨by omega, hh, P.G_of_step (by omega) (by omega) (by simp; omega)⟩

lemma Cl_double (hj : P.Cl j) {m : ℕ} (hm2 : 2 ≤ m)
    (hm : m ≤ P.C.h 10 j - P.C.h 10 (P.C.sp j)) :
    P.C.bp (P.C.sp j + m) = P.C.sp j + m - 1 ∧ P.C.sp (P.C.sp j + m) = P.C.sp j + m - 1 := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hje := P.Cl_j_eq hj
  have hG := P.Cl_G_mid hj (m := m) (by omega) hm
  have hb := P.C.G_bp_layer hG
  have hs := P.C.G_sp_layer hG
  have h0 : 0 < P.C.sp j + m := by omega
  have hN : P.C.sp j + m ≤ P.C.N := by omega
  have hbl := P.C.bp_lt _ h0 hN
  have hsl := P.C.sp_lt h0 hN
  have hspb := P.C.sp_le_bp _ h0 hN
  have e1 := P.Cl_hU hj m hm
  have e2 := P.Cl_hU hj (m - 2) (by omega)
  have key : ∀ p, p < P.C.sp j + m → P.C.h 10 p + 1 = P.C.h 10 (P.C.sp j + m) →
      p = P.C.sp j + m - 1 := by
    intro p hp hph
    by_contra hne
    have : p ≤ P.C.sp j + (m - 2) := by omega
    have := P.C.h_mono 10 this
    omega
  exact ⟨key _ hbl hb, key _ hsl hs⟩

lemma Cl_top_par (hj : P.Cl j) :
    (P.C.bp (j + 1) = j - 1 ∨ P.C.bp (j + 1) = j) ∧
      (P.C.sp (j + 1) = j - 1 ∨ P.C.sp (j + 1) = j) := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  obtain ⟨hN1, hh1, hG1⟩ := P.Cl_top hj
  have hje := P.Cl_j_eq hj
  have hspan := P.Cl_span hj
  have hb := P.C.G_bp_layer hG1
  have hs := P.C.G_sp_layer hG1
  have hbl := P.C.bp_lt _ (by omega) hN1
  have hsl := P.C.sp_lt (j := j + 1) (by omega) hN1
  have e := P.Cl_hU hj (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) (by omega)
  have key : ∀ p, p < j + 1 → P.C.h 10 p + 1 = P.C.h 10 (j + 1) → p = j - 1 ∨ p = j := by
    intro p hp hph
    by_contra hne
    push_neg at hne
    have : p ≤ P.C.sp j + (P.C.h 10 j - P.C.h 10 (P.C.sp j) - 1) := by omega
    have := P.C.h_mono 10 this
    omega
  exact ⟨key _ hbl hb, key _ hsl hs⟩

/-- 第 s 层：只有 U，或 U 是 F 门时还有 U − 1（第 s 层的 G 门）。 -/
lemma Cl_layer_s (hj : P.Cl j) {v : ℕ} (hvN : v ≤ P.C.N)
    (hv : P.C.h 10 v = P.C.h 10 (P.C.sp j)) :
    v = P.C.sp j ∨ (v = P.C.sp j - 1 ∧ P.C.sp j ∈ P.C.Fset 10) := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hU := P.C.sp_lt hj0 hjN
  have hspan := P.Cl_span hj
  have hs30 := P.Cl_s hj
  have h1 := P.Cl_hU hj 1 (by omega)
  -- v ≤ U
  have hvU : v ≤ P.C.sp j := by
    by_contra hc; rw [not_le] at hc
    have := P.C.h_mono 10 (show P.C.sp j + 1 ≤ v by omega); omega
  -- U 不是 B
  have hU0 : 0 < P.C.sp j := by
    by_contra h0; push_neg at h0
    have : P.C.sp j = 0 := by omega
    rw [this, P.C.h_zero] at hs30; omega
  rcases lt_or_eq_of_le hvU with hlt | heq
  · right
    -- U 不是 G（G 是其层的最小点），所以 U 是 F；v 是 G 层首且 v = U - 1
    have hUF : P.C.sp j ∈ P.C.Fset 10 := by
      rcases P.C.trichotomy 10 (j := P.C.sp j) hU0 (by omega) with hF | hB | hG
      · exact hF
      · exact (P.Cl_not_B hj hB (by omega) (by omega)).elim
      · have := P.C.G_eq_of_same_layer hG hv; omega
    refine ⟨?_, hUF⟩
    by_contra hne
    have hv0 : v < P.C.sp j - 1 := by omega
    -- 第 s 层有 v < U - 1 < U：U - 1 也在第 s 层
    have hm := P.C.h_mono 10 (show v ≤ P.C.sp j - 1 by omega)
    have hm2 := P.C.h_mono 10 (show P.C.sp j - 1 ≤ P.C.sp j by omega)
    have hU1 : P.C.h 10 (P.C.sp j - 1) = P.C.h 10 (P.C.sp j) := by omega
    -- U - 1 与 v 都在第 s 层，类型分析
    have classify : ∀ w, 0 < w → w ≤ P.C.N → P.C.h 10 w = P.C.h 10 (P.C.sp j) → w < P.C.sp j →
        w ∈ P.C.Gset 10 := by
      intro w hw0 hwN hwh hwU
      rcases P.C.trichotomy 10 (j := w) hw0 hwN with hF | hB | hG
      · exfalso
        -- 两个余下的 F 门 w < U 都在第 s 层：与区间首尾相接矛盾
        have hwR : w ∈ P.Rem := by
          unfold Rem; rw [Finset.mem_sdiff]
          exact ⟨hF, fun hRm => P.Cl_not_Rm hj hRm (by omega) (by omega)⟩
        have hUR : P.C.sp j ∈ P.Rem := by
          unfold Rem; rw [Finset.mem_sdiff]
          exact ⟨hUF, fun hRm => P.Cl_not_Rm hj hRm (by omega) (by omega)⟩
        have := P.h_le_h_sp_of_Rem hF hUR hwU
        have := ((P.mem_Rem).mp hUR).2.2
        unfold Chain.l at this
        have := P.C.h_mono 10 (P.C.sp_lt hU0 (by omega)).le
        omega
      · exact (P.Cl_not_B hj hB (by omega) (by omega)).elim
      · exact hG
    by_cases hv00 : v = 0
    · -- v = 0：第 s 层含 0，则 s = 0，与 s > 30 矛盾
      rw [hv00, P.C.h_zero] at hv; omega
    have hvG := classify v (by omega) hvN hv (by omega)
    have hU1G := classify (P.C.sp j - 1) (by omega) (by omega) hU1 (by omega)
    have := P.C.G_unique 10 hvG hU1G (by rw [hv, hU1])
    omega
  · left; exact heq

/-- 区间内点的层高：sp j < p < j 时 h p = h(sp j) + (p − sp j)，且 h(sp j) < h p ≤ h j。 -/
lemma Cl_h_inner (hj : P.Cl j) {p : ℕ} (h1 : P.C.sp j < p) (h2 : p ≤ j) :
    P.C.h 10 (P.C.sp j) < P.C.h 10 p ∧ P.C.h 10 p ≤ P.C.h 10 j ∧
      (p < j → P.C.h 10 p = P.C.h 10 (P.C.sp j) + (p - P.C.sp j)) := by
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  by_cases hpj : p = j
  · subst hpj; exact ⟨by omega, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · have e := P.Cl_hU hj (p - P.C.sp j) (by omega)
    rw [show P.C.sp j + (p - P.C.sp j) = p by omega] at e
    exact ⟨by omega, by omega, fun _ => e⟩

/-- 大父槽读取区间内的点。 -/
lemma Cl_reader_bp (hj : P.Cl j) {u : ℕ} (hu0 : 0 < u) (huN : u ≤ P.C.N)
    (h1 : P.C.sp j < P.C.bp u) (h2 : P.C.bp u ≤ j) :
    u = P.C.bp u + 1 ∨ (P.C.bp u = j - 1 ∧ u = j + 1) := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  have hbu := P.C.bp_lt u hu0 huN
  obtain ⟨hp1, hp2, hp3⟩ := P.Cl_h_inner hj h1 h2
  obtain ⟨hN1, ht1, ht2⟩ := P.Cl_top hj
  rcases P.C.trichotomy 10 (j := u) hu0 huN with hF | hB | hG
  · have hl := P.C.F_bp_layer (by norm_num) hF
    rcases P.Cl_F_near hj hF (by omega) (by omega) with h | ⟨_, hh⟩
    · left; subst h; rw [P.Cl_bp hj]; omega
    · omega
  · exfalso
    have hl := P.C.B_bp_layer hB
    have hmono := P.C.h_mono 10 hbu.le
    exact P.Cl_not_B hj hB (by omega) (by omega)
  · have hl := P.C.G_bp_layer hG
    by_cases hpj : P.C.bp u = j
    · left
      have := P.C.G_unique 10 hG ht2 (by rw [← hl, hpj, ht1])
      omega
    · have hp3' := hp3 (by omega)
      by_cases hpA : P.C.bp u = j - 1
      · right
        have := P.C.G_unique 10 hG ht2 (by rw [← hl, ht1, hp3']; omega)
        exact ⟨hpA, this⟩
      · left
        have hGm := P.Cl_G_mid hj (m := P.C.bp u - P.C.sp j + 1) (by omega) (by omega)
        have e := P.Cl_hU hj (P.C.bp u - P.C.sp j + 1) (by omega)
        have := P.C.G_unique 10 hG hGm (by rw [← hl, hp3', e]; ring)
        omega

/-- 小父槽读取区间内的点。 -/
lemma Cl_reader_sp (hj : P.Cl j) {u : ℕ} (hu0 : 0 < u) (huN : u ≤ P.C.N)
    (h1 : P.C.sp j < P.C.sp u) (h2 : P.C.sp u ≤ j) :
    (u = P.C.sp u + 1 ∧ u ∈ P.C.Gset 10) ∨ (P.C.sp u = j - 1 ∧ u = j + 1) ∨
      (P.C.sp u = j ∧ u ∈ P.Rem) := by
  obtain ⟨hj0, hjN⟩ := P.Cl_pos hj
  have hspan := P.Cl_span hj
  have hje := P.Cl_j_eq hj
  have hsu := P.C.sp_lt hu0 huN
  obtain ⟨hp1, hp2, hp3⟩ := P.Cl_h_inner hj h1 h2
  obtain ⟨hN1, ht1, ht2⟩ := P.Cl_top hj
  rcases P.C.trichotomy 10 (j := u) hu0 huN with hF | hB | hG
  · right; right
    have huR : u ∈ P.Rem := by
      unfold Rem; rw [Finset.mem_sdiff]
      exact ⟨hF, fun hRm => P.Cl_not_Rm_sp hj hRm (by omega) (by omega)⟩
    refine ⟨?_, huR⟩
    rcases lt_trichotomy u j with hlt | heq | hgt
    · exfalso
      have e1 := P.h_le_h_sp_of_Rem hF hj.1 hlt
      have e2 := P.C.h_mono 10 hsu.le
      omega
    · exfalso; subst heq; omega
    · have := P.le_sp_of_Rem (P.Cl_F hj) huR hgt; omega
  · exfalso
    have hl := P.C.B_sp_layer hB
    have hmono := P.C.h_mono 10 hsu.le
    exact P.Cl_not_B hj hB (by omega) (by omega)
  · have hl := P.C.G_sp_layer hG
    by_cases hpj : P.C.sp u = j
    · left
      have := P.C.G_unique 10 hG ht2 (by rw [← hl, hpj, ht1])
      exact ⟨by omega, hG⟩
    · have hp3' := hp3 (by omega)
      by_cases hpA : P.C.sp u = j - 1
      · right; left
        have := P.C.G_unique 10 hG ht2 (by rw [← hl, ht1, hp3']; omega)
        exact ⟨hpA, this⟩
      · left
        have hGm := P.Cl_G_mid hj (m := P.C.sp u - P.C.sp j + 1) (by omega) (by omega)
        have e := P.Cl_hU hj (P.C.sp u - P.C.sp j + 1) (by omega)
        have := P.C.G_unique 10 hG hGm (by rw [← hl, hp3', e]; ring)
        exact ⟨by omega, hG⟩

end Clean

end Scholz.Setting
