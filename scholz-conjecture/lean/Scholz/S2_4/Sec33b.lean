module

public import Scholz.S2_4.Sec33a

@[expose] public section

/-!
# 3.3（续）：普通位置与例外计数

* Wt_gate_pos：好位置 i 处 Wt(x_i, g_i, N) ≥ 1；
* Lf_gt、Rf_gt：已恢复的相互作用邻居使 Lf > 1 或 Rf > 1；
* StructOK p：入口读 (U, U)，且有后继时 ε = 2（结构上与左右都无相互作用）；
* Ord p := Cert p ∧ StructOK p；
* charge：Cert p 而结构上有相互作用时，物理邻居中有一个不是 Cert。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

lemma Iset_mono {p q : ℕ} (h : p ≤ q) : P.Iset p ⊆ P.Iset q := by
  intro t ht
  unfold Iset at ht ⊢
  rw [Finset.mem_image] at ht ⊢
  obtain ⟨m, hm, rfl⟩ := ht
  exact ⟨m, by rw [Finset.mem_range] at hm ⊢; omega, rfl⟩

lemma xI_mono {p q : ℕ} (h : p ≤ q) : ∀ t, P.xI p t ≤ P.xI q t := by
  classical
  intro t
  unfold xI ind
  by_cases h1 : t ∈ P.Iset p
  · rw [if_pos h1, if_pos (P.Iset_mono h h1)]
  · rw [if_neg h1]; exact Nat.zero_le _

lemma gate_mem_Iset {p q : ℕ} (hq : q < p) : P.gate q ∈ P.Iset p := by
  unfold Iset; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq)

lemma Cert_good {p : ℕ} (h : P.Cert p) : P.Good p := by
  obtain ⟨h19, -, hg⟩ := h
  have := (hg 19 (by norm_num)).1
  rwa [show p - 19 + 19 = p by omega] at this

/-- 好位置处 Wt(x_i, g_i, N) ≥ 1。 -/
lemma Wt_gate_pos {i : ℕ} (hG : P.Good i) :
    1 ≤ P.C.Wt (P.C.Fset 10) (P.xI i) (P.gate i) P.C.N := by
  classical
  obtain ⟨hi, hg, he, -⟩ := hG
  have hpos := P.cTR_pos hi hg
  have hRN := P.Cl_lt_N hg
  obtain ⟨hT1, hT2, hT3⟩ := P.Cl_top hg
  have hle := P.C.Wt_lastedge (P.C.Fset 10) (P.xI i) (P.gate i) P.C.N hRN le_rfl
  have hTmem : P.gate i + 1 ∈ Finset.Ioc (P.gate i) P.C.N := by rw [Finset.mem_Ioc]; omega
  have hTF : P.gate i + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hT3
  have eT : P.C.edge (P.C.Fset 10) (P.xI i) (P.gate i + 1) (P.gate i) = P.epsv (P.gate i) := by
    unfold edge wsp epsv; rw [if_neg hTF]; ring
  rw [← Finset.add_sum_erase _ _ hTmem, eT] at hle
  have hcR : P.cR i = ∑ u ∈ (Finset.Ioc (P.gate i) P.C.N).erase (P.gate i + 1),
      P.C.Wt (P.C.Fset 10) (P.xI i) u P.C.N * P.C.edge (P.C.Fset 10) (P.xI i) u (P.gate i) := rfl
  rw [← hcR] at hle
  have hcT : P.cT i = P.C.Wt (P.C.Fset 10) (P.xI i) (P.gate i + 1) P.C.N := rfl
  rw [← hcT] at hle
  rw [hle]
  rcases Nat.eq_zero_or_pos (P.cT i) with h | h
  · rw [h] at hpos ⊢; omega
  · have : 1 ≤ P.cT i * P.epsv (P.gate i) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    omega

/-- 已恢复的左邻有相互作用时 Lf > 1。 -/
lemma Lf_gt {i : ℕ} (hG : P.Good i)
    (hnon : P.C.sp (P.C.sp (P.gate i) + 1) ≠ P.C.sp (P.gate i))
    (hx : P.C.sp (P.gate i) ∈ P.Iset i) : 1 < P.Lf i := by
  classical
  obtain ⟨hi, hg, he, hent, hL, -⟩ := hG
  obtain ⟨-, hs⟩ := P.U1_par hg
  rcases hs with hs | ⟨hs, hUF⟩
  · exact absurd hs hnon
  have hspan := P.Cl_span hg
  have hje := P.Cl_j_eq hg
  have hjN := (P.Cl_pos hg).2
  have hG1 := P.Cl_G_mid hg (m := 1) le_rfl (by omega)
  have hnF : P.C.sp (P.gate i) + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG1
  obtain ⟨⟨hU0, hUN⟩, -⟩ := (P.C.mem_Fset).mp hUF
  have hUbp := P.U_bp hg hUF
  have hW1 : P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) + 1) =
      P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) +
        P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) := by
    rw [P.C.W_unfold _ _ (u := P.C.sp (P.gate i) + 1) (by omega) (by omega), if_neg hnF,
      hent, hs, one_mul]
  have hWU : P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) =
      P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) +
        P.xI i (P.C.sp (P.gate i)) * P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.C.sp (P.gate i))) := by
    rw [P.C.W_unfold _ _ (u := P.C.sp (P.gate i)) hU0 hUN, if_pos hUF, hUbp]
  have hWm := P.W_pos (P.xI i) (P.C.sp (P.gate i) - 1) (by omega)
  have hx1 : P.xI i (P.C.sp (P.gate i)) = 1 := by unfold xI ind; rw [if_pos hx]
  rw [hx1, one_mul] at hWU
  have hULpos := P.W_pos (P.xI i) (P.C.sp (P.C.sp (P.gate i)))
    (by have := P.C.sp_lt hU0 hUN; omega)
  have ha : (1 : ℝ) ≤ P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i) - 1) := by exact_mod_cast hWm
  have hb : (1 : ℝ) ≤ P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.C.sp (P.gate i))) := by
    exact_mod_cast hULpos
  unfold Lf
  rw [hW1, hWU]
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- 已恢复的右邻有相互作用（ε = 1）且 Wt ≥ 1 时 Rf > 1。 -/
lemma Rf_gt {i : ℕ} (hG : P.Good i) (hn : P.HasNext (P.gate i)) (h1 : P.epsv (P.gate i) = 1)
    (hx : P.nxt (P.gate i) ∈ P.Iset i)
    (hW : 1 ≤ P.C.Wt (P.C.Fset 10) (P.xI i) (P.nxt (P.gate i)) P.C.N) : 1 < P.Rf i := by
  classical
  obtain ⟨hi, hg, he, -⟩ := hG
  have hc := P.cR_eq hi hg
  have hx1 : P.xI i (P.nxt (P.gate i)) = 1 := by unfold xI ind; rw [if_pos hx]
  rw [if_pos hn, hx1, mul_one] at hc
  have hcR : (1 : ℝ) ≤ P.cR i := by rw [hc]; exact_mod_cast hW
  have hcT : (0 : ℝ) ≤ P.cT i := Nat.cast_nonneg _
  unfold Rf
  rw [h1]
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma Lf_ge_one {i : ℕ} (hG : P.Good i) : 1 ≤ P.Lf i := by
  rcases P.Lf_cases hG with h | ⟨-, h1, -⟩
  · rw [h]
  · have : (0 : ℝ) ≤ (1 / 2) ^ (P.C.l 10 (P.C.sp (P.gate i)) + 2) := by positivity
    linarith

lemma Rf_ge_one {i : ℕ} (hG : P.Good i) : 1 ≤ P.Rf i := by
  rcases P.Rf_cases hG with h | ⟨-, -, h1, -⟩
  · rw [h]
  · have : (0 : ℝ) ≤ (1 / 2) ^ (P.C.l 10 (P.nxt (P.gate i)) + 2) := by positivity
    linarith

/-- 结构上与左右都无相互作用。 -/
def StructOK (p : ℕ) : Prop :=
  P.C.sp (P.C.sp (P.gate p) + 1) = P.C.sp (P.gate p) ∧
    (P.HasNext (P.gate p) → P.epsv (P.gate p) = 2)

/-- 普通位置。 -/
def Ord (p : ℕ) : Prop := P.Cert p ∧ P.StructOK p

lemma prod_gt {i : ℕ} (hG : P.Good i) (h : 1 < P.Lf i ∨ 1 < P.Rf i) : 1 < P.Lf i * P.Rf i := by
  have h1 := P.Lf_ge_one hG
  have h2 := P.Rf_ge_one hG
  rcases h with h | h <;> nlinarith

/-- Cert 而结构上有相互作用：有一个物理邻居不是 Cert。 -/
theorem charge {p : ℕ} (hp : P.Cert p) (hS : ¬ P.StructOK p) :
    ∃ q, q < P.C.nF 10 ∧ ¬ P.Cert q ∧
      ((P.gate q = P.C.sp (P.gate p) ∧ P.Cl (P.gate p)) ∨
        (P.HasNext (P.gate p) ∧ P.gate q = P.nxt (P.gate p))) := by
  classical
  have hG := P.Cert_good hp
  have hG' := hG
  have h8 := (P.eight hp).1
  obtain ⟨hi, hg, he, hent, -, -⟩ := hG
  have hg0 := P.Cl_pos hg
  have hspg := P.C.sp_lt hg0.1 hg0.2
  unfold StructOK at hS
  by_cases hUU : P.C.sp (P.C.sp (P.gate p) + 1) = P.C.sp (P.gate p)
  · -- 右邻：HasNext 且 ε = 1
    have hS' : P.HasNext (P.gate p) ∧ P.epsv (P.gate p) ≠ 2 := by
      by_contra hc; push_neg at hc
      exact hS ⟨hUU, fun hn => hc hn⟩
    obtain ⟨hn, hε⟩ := hS'
    have he2 := P.epsv_le_two (P.gate p)
    have hε1 : P.epsv (P.gate p) = 1 := by omega
    obtain ⟨hRrem, hRsp⟩ := P.nxt_spec hn
    obtain ⟨q, hq, hgq⟩ := P.gate_surj ((P.mem_Rem).mp hRrem).1
    refine ⟨q, hq, ?_, Or.inr ⟨hn, hgq⟩⟩
    intro hcq
    have hGq := P.Cert_good hcq
    rcases lt_trichotomy q p with hlt | heq | hgt
    · have hW := P.Wt_gate_pos hGq
      have hW' := le_trans hW (P.C.Wt_mono (P.C.Fset 10) (P.xI_mono hlt.le) (P.gate q) P.C.N)
      rw [hgq] at hW'
      have hx : P.nxt (P.gate p) ∈ P.Iset p := by rw [← hgq]; exact P.gate_mem_Iset hlt
      have := P.prod_gt hG' (Or.inr (P.Rf_gt hG' hn hε1 hx hW'))
      linarith
    · subst heq
      have : P.C.sp (P.gate q) = P.gate q := by
        have h' := hRsp; rw [← hgq] at h'; exact h'
      have h0 := P.Cl_pos hGq.2.1
      have := P.C.sp_lt h0.1 h0.2
      omega
    · have h8q := (P.eight hcq).1
      have hspq : P.C.sp (P.gate q) = P.gate p := by rw [hgq]; exact hRsp
      have hnon : P.C.sp (P.C.sp (P.gate q) + 1) ≠ P.C.sp (P.gate q) := by
        rw [hspq]
        intro hc
        have hb : P.C.bp (P.gate p + 1) = P.gate p := by
          have h1 := P.C.sp_le_bp (P.gate p + 1) (by omega) (by have := P.Cl_lt_N hg; omega)
          have h2 := P.C.bp_lt (P.gate p + 1) (by omega) (by have := P.Cl_lt_N hg; omega)
          omega
        unfold epsv at hε1; rw [if_pos hb, if_pos hc] at hε1; omega
      have hx : P.C.sp (P.gate q) ∈ P.Iset q := by rw [hspq]; exact P.gate_mem_Iset hgt
      have := P.prod_gt hGq (Or.inl (P.Lf_gt hGq hnon hx))
      linarith
  · -- 左邻：入口读 (U, U−1)
    obtain ⟨-, hs⟩ := P.U1_par hg
    have hUF : P.C.sp (P.gate p) ∈ P.C.Fset 10 := by
      rcases hs with h | ⟨-, h⟩
      · exact absurd h hUU
      · exact h
    obtain ⟨q, hq, hgq⟩ := P.gate_surj hUF
    refine ⟨q, hq, ?_, Or.inl ⟨hgq, hg⟩⟩
    intro hcq
    have hGq := P.Cert_good hcq
    rcases lt_trichotomy q p with hlt | heq | hgt
    · have hx : P.C.sp (P.gate p) ∈ P.Iset p := by rw [← hgq]; exact P.gate_mem_Iset hlt
      have := P.prod_gt hG' (Or.inl (P.Lf_gt hG' hUU hx))
      linarith
    · subst heq; omega
    · have h8q := (P.eight hcq).1
      have hnq : P.HasNext (P.gate q) := ⟨P.gate p, hg.1, by rw [hgq]⟩
      have hnxt : P.nxt (P.gate q) = P.gate p := P.nxt_eq hg.1 (by rw [hgq])
      have hε1 : P.epsv (P.gate q) = 1 := by
        rw [hgq]; unfold epsv; rw [if_pos hent, if_neg hUU]
      have hW := P.Wt_gate_pos hG'
      have hW' := le_trans hW (P.C.Wt_mono (P.C.Fset 10) (P.xI_mono hgt.le) (P.gate p) P.C.N)
      rw [← hnxt] at hW'
      have hx : P.nxt (P.gate q) ∈ P.Iset q := by rw [hnxt]; exact P.gate_mem_Iset hgt
      have := P.prod_gt hGq (Or.inr (P.Rf_gt hGq hnq hε1 hx hW'))
      linarith

end Scholz.Setting
