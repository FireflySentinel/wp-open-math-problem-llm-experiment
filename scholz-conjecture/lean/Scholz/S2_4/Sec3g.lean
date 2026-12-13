module

public import Scholz.S2_4.Sec3d
public import Scholz.S2_4.Sec3f

@[expose] public section

/-!
# 恢复一个干净小槽时的精确公式

第 i 位的门 g = gate i 干净，x = 前 i 个小槽的指标权重，T = g + 1，A = g − 1，U = sp g。
* Y_i = (2 c_T + c_R) · W(A)，其中 c_T = Wt_T(N)，c_R = Σ_{u ≠ T} Wt_u(N) · e(u, g)；
* Y_{i+1} = Y_i + (ε c_T + c_R) · W(U)，ε = T 指向 g 的槽数；
* W(A) = 2^{l−1} · W(U + 1)。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- 前 i 个小槽的指标权重。 -/
noncomputable def xI (i : ℕ) : ℕ → ℕ := ind (P.Iset i)

/-- T = g + 1 指向 g 的槽数 ε。 -/
noncomputable def epsv (g : ℕ) : ℕ :=
  (if P.C.bp (g + 1) = g then 1 else 0) + (if P.C.sp (g + 1) = g then 1 else 0)

/-- c_T。 -/
noncomputable def cT (i : ℕ) : ℕ := P.C.Wt (P.C.Fset 10) (P.xI i) (P.gate i + 1) P.C.N

/-- c_R：除 T 外读 g 的门的贡献。 -/
noncomputable def cR (i : ℕ) : ℕ :=
  ∑ u ∈ (Finset.Ioc (P.gate i) P.C.N).erase (P.gate i + 1),
    P.C.Wt (P.C.Fset 10) (P.xI i) u P.C.N * P.C.edge (P.C.Fset 10) (P.xI i) u (P.gate i)

lemma xI_eq_zero_iff {i t : ℕ} : P.xI i t = 0 ↔ t ∉ P.Iset i := by
  classical
  unfold xI ind; split_ifs with h <;> simp [h]

lemma wsp_ne_zero {i u : ℕ} (hu : u ∈ P.C.Fset 10) (h : wsp (P.C.Fset 10) (P.xI i) u ≠ 0) :
    u ∈ P.Iset i := by
  classical
  unfold wsp at h; rw [if_pos hu] at h
  by_contra hc; exact h ((P.xI_eq_zero_iff).mpr hc)

section Q

variable {i : ℕ} (hi : i < P.C.nF 10) (hg : P.Cl (P.gate i))
include hi hg

/-- 倍增：W(U + m) = 2^{m−1} W(U + 1)（1 ≤ m ≤ l）。 -/
lemma W_double (x : ℕ → ℕ) :
    ∀ m, 1 ≤ m → m ≤ P.C.h 10 (P.gate i) - P.C.h 10 (P.C.sp (P.gate i)) →
      P.C.W (P.C.Fset 10) x (P.C.sp (P.gate i) + m) =
        2 ^ (m - 1) * P.C.W (P.C.Fset 10) x (P.C.sp (P.gate i) + 1) := by
  intro m hm1 hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hjN := (P.Cl_pos hg).2
      have hje := P.Cl_j_eq hg
      have hspan := P.Cl_span hg
      obtain ⟨e1, e2⟩ := P.Cl_double hg (m := k + 1) (by omega) hm
      have hG := P.Cl_G_mid hg (m := k + 1) (by omega) hm
      have hnF : P.C.sp (P.gate i) + (k + 1) ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hG
      rw [P.C.W_unfold _ x (by omega) (by omega), if_neg hnF, e1, e2,
        show P.C.sp (P.gate i) + (k + 1) - 1 = P.C.sp (P.gate i) + k by omega, ih (by omega) (by omega),
        show k + 1 - 1 = k by omega]
      have hp : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hp]; ring

lemma xI_g : P.xI i (P.gate i) = 0 := (P.xI_eq_zero_iff).mpr (P.gate_not_mem_Iset hi)

lemma l_le_of_Iset {t : ℕ} (ht : t ∈ P.Iset i) : P.C.l 10 t ≤ P.C.l 10 (P.gate i) :=
  P.l_le_of_mem hi (by rw [P.Iset_succ]; exact Finset.mem_insert_of_mem ht)

lemma h_gt_of_gt {u : ℕ} (hu : P.gate i < u) : P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 u := by
  obtain ⟨_, ht1, _⟩ := P.Cl_top hg
  have := P.C.h_mono 10 (show P.gate i + 1 ≤ u by omega)
  omega

/-- 区间上方除 T 外的点的跨界贡献 = e(u, g) · W(g)。 -/
lemma cross_eq {u : ℕ} (hu1 : P.gate i < u) (huN : u ≤ P.C.N) (huT : u ≠ P.gate i + 1) :
    P.C.cross (P.C.Fset 10) (P.xI i) (fun t => P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 t) u =
      P.C.edge (P.C.Fset 10) (P.xI i) u (P.gate i) * P.C.W (P.C.Fset 10) (P.xI i) (P.gate i) := by
  classical
  have hu0 : 0 < u := by omega
  have hhu := P.h_gt_of_gt hi hg hu1
  obtain ⟨hT1, hT2, hT3⟩ := P.Cl_top hg
  have hspan := P.Cl_span hg
  have hbl := P.C.bp_lt u hu0 huN
  have hsl := P.C.sp_lt hu0 huN
  -- 大父不跨界
  have hbUp : P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 (P.C.bp u) := by
    by_contra hc; rw [not_le] at hc
    rcases P.C.trichotomy 10 (j := u) hu0 huN with hF | hB | hG
    · have := P.C.F_bp_layer (by norm_num) hF; omega
    · have := P.C.B_bp_layer hB
      exact P.Cl_not_B hg hB (by omega) (by omega)
    · have hl := P.C.G_bp_layer hG
      have := P.C.G_unique 10 hG hT3 (by omega)
      exact huT this
  have hbg : P.C.bp u ≠ P.gate i := by intro h; rw [h] at hbUp; omega
  unfold cross edge
  rw [if_pos hbUp, if_neg hbg, zero_add, zero_add]
  by_cases hsUp : P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 (P.C.sp u)
  · have hsg : P.C.sp u ≠ P.gate i := by intro h; rw [h] at hsUp; omega
    rw [if_pos hsUp, if_neg hsg]; ring
  · rw [if_neg hsUp]
    rw [not_le] at hsUp
    by_cases hw : wsp (P.C.Fset 10) (P.xI i) u = 0
    · rw [hw]; ring
    · -- 只能是 sp u = g
      have hsg : P.C.sp u = P.gate i := by
        rcases P.C.trichotomy 10 (j := u) hu0 huN with hF | hB | hG
        · have huI := P.wsp_ne_zero hF hw
          have hl := P.l_le_of_Iset hi hg huI
          have hlg := P.Cl_span hg
          by_cases hRm : u ∈ P.Rm
          · exfalso
            have b1 : P.C.h 10 u ∈ P.Bd := by
              unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
              left; left; right; exact ⟨u, hRm, rfl⟩
            have b2 : P.C.h 10 (P.C.sp u) ∈ P.Bd := by
              unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
              left; right; exact ⟨u, hRm, rfl⟩
            have c1 := hg.2 _ b1
            have c2 := hg.2 _ b2
            have hgm := P.C.h_mono 10 (P.C.sp_lt (P.Cl_pos hg).1 (P.Cl_pos hg).2).le
            have hsm := P.C.h_mono 10 hsl.le
            unfold Chain.l at hl
            omega
          · have huR : u ∈ P.Rem := by unfold Rem; exact Finset.mem_sdiff.mpr ⟨hF, hRm⟩
            have := P.le_sp_of_Rem (P.Cl_F hg) huR hu1
            by_contra hne
            have := P.C.h_mono 10 (show P.gate i + 1 ≤ P.C.sp u by omega)
            omega
        · exfalso
          have := P.C.B_sp_layer hB
          exact P.Cl_not_B hg hB (by omega) (by omega)
        · exfalso
          have hl := P.C.G_sp_layer hG
          have := P.C.G_unique 10 hG hT3 (by omega)
          exact huT this
      rw [if_pos hsg, hsg]; ring

/-- 区间上方的点恰是 g 之后的点。 -/
lemma upset_eq (d : DecidablePred (fun t => P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 t)) :
    @Finset.filter ℕ (fun t => P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 t) d (Finset.range (P.C.N + 1)) =
      Finset.Ioc (P.gate i) P.C.N := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hu, hh⟩
    refine ⟨?_, by omega⟩
    by_contra hc; rw [not_lt] at hc
    have := P.C.h_mono 10 hc; omega
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, P.h_gt_of_gt hi hg h1⟩

lemma W_g_eq : P.C.W (P.C.Fset 10) (P.xI i) (P.gate i) =
    P.C.W (P.C.Fset 10) (P.xI i) (P.gate i - 1) := by
  obtain ⟨h0, hN⟩ := P.Cl_pos hg
  rw [P.C.W_unfold _ _ h0 hN, if_pos (P.Cl_F hg), P.xI_g hi hg, zero_mul, add_zero, P.Cl_bp hg]

/-- Y_i = (2 c_T + c_R) · W(A)。 -/
theorem Yi_eq : P.Yi i = (2 * P.cT i + P.cR i) *
    P.C.W (P.C.Fset 10) (P.xI i) (P.gate i - 1) := by
  classical
  obtain ⟨hT1, hT2, hT3⟩ := P.Cl_top hg
  obtain ⟨h0, hN⟩ := P.Cl_pos hg
  have hYW : P.Yi i = P.C.W (P.C.Fset 10) (P.xI i) P.C.N := by
    unfold Yi xI; exact P.C.Ycnt_eq_W 10 (P.Iset_sub i hi.le)
  have hHN : P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 P.C.N := by
    have := P.Cl_r hg; unfold Chain.H at this; omega
  have hcs := P.C.W_cutset (P.C.Fset 10) (P.xI i) (fun t => P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 t)
    (fun p u hp hpu => le_trans hp (P.C.h_mono 10 hpu)) (by simp [P.C.h_zero]) P.C.N le_rfl hHN
  rw [hYW, hcs, P.upset_eq hi hg _]
  have hTmem : P.gate i + 1 ∈ Finset.Ioc (P.gate i) P.C.N := by
    rw [Finset.mem_Ioc]; omega
  rw [← Finset.add_sum_erase _ _ hTmem]
  -- T 的跨界贡献
  have hcT : P.C.cross (P.C.Fset 10) (P.xI i) (fun t => P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 t)
      (P.gate i + 1) = 2 * P.C.W (P.C.Fset 10) (P.xI i) (P.gate i - 1) := by
    obtain ⟨hb, hs⟩ := P.Cl_top_par hg
    have hTF : P.gate i + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hT3
    have hwT : wsp (P.C.Fset 10) (P.xI i) (P.gate i + 1) = 1 := by unfold wsp; rw [if_neg hTF]
    have hWg := P.W_g_eq hi hg
    have hspan := P.Cl_span hg
    have hA : P.C.h 10 (P.gate i - 1) = P.C.h 10 (P.gate i) := by
      have hje := P.Cl_j_eq hg
      have := P.Cl_hU hg (P.C.h 10 (P.gate i) - P.C.h 10 (P.C.sp (P.gate i))) le_rfl
      rw [show P.C.sp (P.gate i) + (P.C.h 10 (P.gate i) - P.C.h 10 (P.C.sp (P.gate i))) =
        P.gate i - 1 by omega] at this
      omega
    unfold cross
    rw [hwT]
    rcases hb with hb | hb <;> rcases hs with hs | hs <;> rw [hb, hs] <;>
      simp only [hA, show ¬ (P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 (P.gate i)) by omega,
        if_false, hWg] <;> ring
  rw [hcT]
  have hrest : ∑ u ∈ (Finset.Ioc (P.gate i) P.C.N).erase (P.gate i + 1),
      P.C.Wt (P.C.Fset 10) (P.xI i) u P.C.N *
        P.C.cross (P.C.Fset 10) (P.xI i) (fun t => P.C.h 10 (P.gate i) + 1 ≤ P.C.h 10 t) u =
      P.cR i * P.C.W (P.C.Fset 10) (P.xI i) (P.gate i - 1) := by
    unfold cR
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_erase, Finset.mem_Ioc] at hu
    rw [P.cross_eq hi hg hu.2.1 hu.2.2 hu.1, P.W_g_eq hi hg]; ring
  rw [hrest]
  unfold cT; ring

/-- Y_{i+1} = Y_i + (ε c_T + c_R) · W(U)。 -/
theorem Yi_succ_eq : P.Yi (i + 1) = P.Yi i + (P.epsv (P.gate i) * P.cT i + P.cR i) *
    P.C.W (P.C.Fset 10) (P.xI i) (P.C.sp (P.gate i)) := by
  classical
  obtain ⟨hT1, hT2, hT3⟩ := P.Cl_top hg
  obtain ⟨h0, hN⟩ := P.Cl_pos hg
  have hYW : ∀ k, k ≤ P.C.nF 10 → P.Yi k = P.C.W (P.C.Fset 10) (P.xI k) P.C.N := by
    intro k hk; unfold Yi xI; exact P.C.Ycnt_eq_W 10 (P.Iset_sub k hk)
  rw [hYW (i + 1) (by omega), hYW i hi.le]
  have hinc := P.C.Wt_incr (P.C.Fset 10) (x := P.xI i) (x' := P.xI (i + 1)) (g := P.gate i)
    (P.Cl_F hg) h0 hN (P.xI_g hi hg)
    (by unfold xI ind; rw [P.Iset_succ]; simp)
    (by intro t ht; unfold xI ind; rw [P.Iset_succ]; simp [ht]) P.C.N
  rw [hinc]
  congr 1
  have hle := P.C.Wt_lastedge (P.C.Fset 10) (P.xI i) (P.gate i) P.C.N (P.Cl_lt_N hg) le_rfl
  rw [hle]
  have hTmem : P.gate i + 1 ∈ Finset.Ioc (P.gate i) P.C.N := by
    rw [Finset.mem_Ioc]; omega
  rw [← Finset.add_sum_erase _ _ hTmem]
  have hTF : P.gate i + 1 ∉ P.C.Fset 10 := fun h => P.C.F_not_G h hT3
  have hedge : P.C.edge (P.C.Fset 10) (P.xI i) (P.gate i + 1) (P.gate i) = P.epsv (P.gate i) := by
    unfold edge epsv wsp; rw [if_neg hTF]; ring
  rw [hedge]
  unfold cR cT; ring

end Q

end Scholz.Setting
