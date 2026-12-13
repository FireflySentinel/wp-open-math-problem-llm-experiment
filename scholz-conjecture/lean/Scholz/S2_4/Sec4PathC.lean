module

public import Scholz.S2_4.Sec4PathB
public import Scholz.S5_8.PathIface

@[expose] public section

/-!
# 第 4–8 节链上桥接终点：构造 `PathData LS.toTruncData S5.i0`

本文件将 `Sec4f`、`Sec6Chain`、`Sec4PathA`、`Sec4PathB` 的全部链上对象组装成
`S58.PathData LS.toTruncData S5.i0`，直接对接 `Scholz/S5_8/ToInput912.lean` 的
`TruncData.false_of_PathData`。
-/

namespace Scholz

open Finset Chain

namespace Setting.LongStr

variable {P : Setting} (LS : P.LongStr)

/-! ## 一、尺度不等式（`Rr..Gstar` 与 `B` 的增长） -/

lemma Bi_mono_le_Ai {s i : ℕ} (hs1 : 1 ≤ s) (hsi : s < i) (hir : i ≤ LS.r + 1) :
    LS.Bi s ≤ LS.Ai i := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show s ≤ k by omega) with rfl | hlt
    · exact LS.hBi_le_Ai s hs1 (by omega)
    · have h1 := ih (by omega) (by omega)
      have h2 : LS.Ai k ≤ LS.Bi k := by
        rw [LS.hBi_eq k (by omega) (by omega)]
        exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      have h3 := LS.hBi_le_Ai k (by omega) (by omega)
      omega

lemma two_pow_Gstar_mul_Ai_le_Bi {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    2 ^ LS.Gstar * LS.Ai j ≤ LS.Bi j := by
  rw [LS.hBi_eq j hj1 hjr]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (LS.hL_ge j hj1 hjr))

lemma two_pow_Gstar_mul_Bi_le_Bi_succ {j : ℕ} (hj1 : 1 ≤ j) (hjr : j < LS.r) :
    2 ^ LS.Gstar * LS.Bi j ≤ LS.Bi (j + 1) := by
  calc 2 ^ LS.Gstar * LS.Bi j
      ≤ 2 ^ LS.Gstar * LS.Ai (j + 1) := Nat.mul_le_mul_left _ (LS.hBi_le_Ai j hj1 hjr.le)
    _ ≤ LS.Bi (j + 1) := LS.two_pow_Gstar_mul_Ai_le_Bi (by omega) (by omega)

lemma hiDetBound_lt_R5 (hK : P.K = Scholz.K) :
    S58.hiDetBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) < (LS.Rs 5 : ℤ) := by
  obtain ⟨F, hF_eq⟩ : ∃ F, F = LS.F := ⟨_, rfl⟩
  obtain ⟨R1, hR1_eq⟩ : ∃ R1, R1 = LS.Rs 1 := ⟨_, rfl⟩
  obtain ⟨R3, hR3_eq⟩ : ∃ R3, R3 = LS.Rs 3 := ⟨_, rfl⟩
  obtain ⟨R4, hR4_eq⟩ : ∃ R4, R4 = LS.Rs 4 := ⟨_, rfl⟩
  obtain ⟨R5, hR5_eq⟩ : ∃ R5, R5 = LS.Rs 5 := ⟨_, rfl⟩
  have hF16 : 16 ≤ F := hF_eq ▸ LS.sixteen_le_F
  have hR3_16 : 16 ≤ R3 := hR3_eq ▸ LS.sixteen_le_Rs 3
  have hR4_16 : 16 ≤ R4 := hR4_eq ▸ LS.sixteen_le_Rs 4
  have hF_R3 : F ≤ R3 := by rw [hF_eq, hR3_eq, ← LS.Rs_zero]; exact LS.Rs_mono (by norm_num)
  have hR1_R3 : R1 < R3 := by rw [hR1_eq, hR3_eq]; exact LS.Rs_lt (by norm_num)
  have hR3_R4 : R3 < R4 := by rw [hR3_eq, hR4_eq]; exact LS.Rs_lt (by norm_num)
  have hcard : Fintype.card (Option LS.Sym) < F ^ 3 := hF_eq ▸ LS.card_Option_Sym_lt hK
  have hHc : LS.toTruncData.Hc (LS.Rs 3) < (R4 : ℤ) := by
    have hent : S58.entBound (LS.Rs 3) = (R3 : ℤ) := by
      unfold S58.entBound; rw [← hR3_eq]; exact max_eq_left (by omega)
    have hnat : (Fintype.card (Option LS.Sym)).factorial * R3 ^ (Fintype.card (Option LS.Sym)) < R4 := by
      rw [hR4_eq, LS.Rs_succ 3, ← hR3_eq]
      apply fact_mul_pow_lt_E hR3_16
      · have : F ^ 3 ≤ R3 ^ 4 := le_trans (Nat.pow_le_pow_left hF_R3 3) (Nat.pow_le_pow_right (by omega) (by norm_num))
        omega
      · exact le_trans (le_of_eq (pow_one R3).symm) (Nat.pow_le_pow_right (by omega) (by norm_num))
    unfold S58.TruncData.Hc
    change ((Fintype.card (Option LS.Sym)).factorial : ℤ) *
      S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym) < (R4 : ℤ)
    rw [hent]; exact_mod_cast hnat
  have h4R1 : 4 * R1 < R3 := by
    have h16 : 16 ≤ R1 := hR1_eq ▸ LS.sixteen_le_Rs 1
    have h1 : 4 * R1 < LS.Rs 2 := by
      rw [LS.Rs_succ 1, ← hR1_eq]
      have : 4 * R1 ≤ R1 ^ 2 := by nlinarith only [h16]
      exact lt_of_le_of_lt this (pow_lt_E h16
        (le_trans (le_of_eq (pow_one R1).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
        (two_le_pow9 h16))
    exact lt_of_lt_of_le h1 (by rw [hR3_eq]; exact LS.Rs_mono (by norm_num))
  have hmax_le : max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ))) ≤ (R4 : ℤ) := by
    rw [← hR3_eq, ← hR1_eq]
    exact max_le (by omega) (max_le (by omega) (by omega))
  have hcard_le_R4 : Fintype.card (Option LS.Sym) ≤ R4 := by
    have h1 : F ^ 3 < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero, ← hF_eq]
      exact lt_trans Nat.lt_two_pow_self (two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20)))
    have h2 : LS.Rs 1 ≤ R4 := by rw [hR4_eq]; exact LS.Rs_mono (by norm_num)
    omega
  have hmat_le : S58.hiMatBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) ≤ (R4 : ℤ) ^ 3 := by
    unfold S58.hiMatBound
    have hHc_nn : (0 : ℤ) ≤ LS.toTruncData.Hc (LS.Rs 3) := by linarith [LS.toTruncData.one_le_Hc (R := LS.Rs 3)]
    have hc_le : (Fintype.card (Option LS.Sym) : ℤ) ≤ (R4 : ℤ) := by exact_mod_cast hcard_le_R4
    have hmax_nn : (0 : ℤ) ≤ max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ))) := le_trans zero_le_one (le_max_left _ _)
    calc (Fintype.card (Option LS.Sym) : ℤ) * LS.toTruncData.Hc (LS.Rs 3) *
            max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ)))
        ≤ (R4 : ℤ) * (R4 : ℤ) * (R4 : ℤ) := by
          apply mul_le_mul _ hmax_le hmax_nn (by positivity)
          exact mul_le_mul hc_le hHc.le hHc_nn (by positivity)
      _ = (R4 : ℤ) ^ 3 := by ring
  have hmat_nn : (0 : ℤ) ≤ S58.hiMatBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) := by
    unfold S58.hiMatBound
    have h1 : (0 : ℤ) ≤ LS.toTruncData.Hc (LS.Rs 3) := by linarith [LS.toTruncData.one_le_Hc (R := LS.Rs 3)]
    have h2 : (0 : ℤ) ≤ max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ))) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hnat : (Fintype.card (Option LS.Sym)).factorial *
      (R4 ^ 3) ^ Fintype.card (Option LS.Sym) < R5 := by
    rw [hR5_eq, LS.Rs_succ 4, ← hR4_eq]
    apply fact_mul_pow_lt_E hR4_16
    · exact le_trans hcard_le_R4 (Nat.le_self_pow (by norm_num) R4)
    · exact Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold S58.hiDetBound
  have hpow := pow_le_pow_left₀ hmat_nn hmat_le (Fintype.card (Option LS.Sym))
  have hle : ((Fintype.card (Option LS.Sym)).factorial : ℤ) *
      (S58.hiMatBound LS.toTruncData (LS.Rs 3) (LS.Rs 1)) ^ Fintype.card (Option LS.Sym) ≤
      ((Fintype.card (Option LS.Sym)).factorial : ℤ) *
      ((R4 : ℤ) ^ 3) ^ Fintype.card (Option LS.Sym) :=
    mul_le_mul_of_nonneg_left hpow (Int.natCast_nonneg _)
  have hnatZ : ((Fintype.card (Option LS.Sym)).factorial : ℤ) *
      ((R4 : ℤ) ^ 3) ^ Fintype.card (Option LS.Sym) < (R5 : ℤ) := by exact_mod_cast hnat
  exact lt_of_le_of_lt hle (hR5_eq ▸ hnatZ)

lemma Rs_mul_lt_succ {a : ℕ} {x y : ℕ} (hx : x ≤ LS.Rs a) (hy : y ≤ LS.Rs a) :
    x * y < LS.Rs (a + 1) := by
  have h16 := LS.sixteen_le_Rs a
  have h1 : x * y ≤ (LS.Rs a) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hx hy
  rw [LS.Rs_succ a]
  exact lt_of_le_of_lt h1 (pow_lt_E h16
    (le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
    (two_le_pow9 h16))

lemma Rs_cube_lt_succ {a : ℕ} {x y z : ℕ} (hx : x ≤ LS.Rs a) (hy : y ≤ LS.Rs a) (hz : z ≤ LS.Rs a) :
    x * y * z < LS.Rs (a + 1) := by
  have h16 := LS.sixteen_le_Rs a
  have h1 : x * y * z ≤ (LS.Rs a) ^ 3 := by
    rw [show (LS.Rs a) ^ 3 = LS.Rs a * LS.Rs a * LS.Rs a by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
  rw [LS.Rs_succ a]
  exact lt_of_le_of_lt h1 (pow_lt_E h16
    (le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
    (three_le_pow9 h16))

/-! ## 二、`𝓛`-路径的 `AllMark`、必经标记与 `Lpath_far` -/

lemma Lfull_allMark (S5 : LS.Sec5Out) {p : List ℕ} (hp : p ∈ P.Skel P.C.N)
    (hno : P.passNonOrdF p ⊆ P.Iset (LS.endOf (S5.i0 - 1))) : LS.AllMark p := by
  classical
  let π : LS.Term := ⟨(⟨p, hp⟩, ∅), by simp⟩
  have hπ : π ∈ LS.toTruncData.pres (LS.toTruncData.t0 S5.i0) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by intro g hg; simp [π] at hg⟩
    change P.passNonOrdF p ⊆ P.Iset (LS.trPos (LS.enTr (S5.i0 - 1)))
    rw [show LS.trPos (LS.enTr (S5.i0 - 1)) = LS.endOf (S5.i0 - 1) by
      simp [enTr, show S5.i0 - 1 ≤ LS.r by have := S5.hi0r; omega, trPos]]
    exact hno
  intro j hj1 hjr
  have hI : j ∈ LS.toTruncData.I π := by
    by_cases hle : j ≤ S5.i0
    · exact S58.TruncData.t0_pass S5.H S5.Bd hπ j hj1 hle
    · apply LS.toTruncData.pass_later (LS.toTruncData.t0 S5.i0) π hπ j _ hjr
      rw [S58.TruncData.col_t0 S5.H]; have := S5.hi02; omega
  exact (Finset.mem_filter.mp hI).2

lemma LPath_extend_to_full {k₀ : ℕ} (o : LS.LPath k₀) :
    ∃ w_top w_bot : List ℕ,
      w_top ∈ P.SkelWalks P.C.N o.v.1 ∧
      w_bot ∈ P.SkelWalks o.u.1 0 ∧
      P.passNonOrdF w_top ⊆ P.Iset k₀ ∧
      P.passNonOrdF w_bot = ∅ ∧
      stitch w_top (stitch o.w w_bot) ∈ P.Skel P.C.N ∧
      P.passNonOrdF (stitch w_top (stitch o.w w_bot)) ⊆ P.Iset k₀ := by
  obtain ⟨w_top, hw_top, hno_top⟩ := P.exists_Lwalk_of_OnLFull o.2.2.1 o.2.1
  have huN := LS.KeyNodes_le_N o.u.2
  have huI := o.u_Lconn.1
  have hw_bot : P.bigSkel o.u.1 ∈ P.SkelWalks o.u.1 0 := by
    rw [← P.Skel_eq_SkelWalks_zero huN]; exact P.bigSkel_mem_Skel o.u.1 huN huI
  have hno_bot : P.passNonOrdF (P.bigSkel o.u.1) = ∅ := P.bigSkel_passNonOrdF o.u.1 huN huI
  have hst1 : stitch o.w (P.bigSkel o.u.1) ∈ P.SkelWalks o.v.1 0 :=
    P.stitch_mem_SkelWalks (LS.KeyNodes_le_N o.v.2) o.hw hw_bot
  have hst2 : stitch w_top (stitch o.w (P.bigSkel o.u.1)) ∈ P.SkelWalks P.C.N 0 :=
    P.stitch_mem_SkelWalks le_rfl hw_top hst1
  have hskel : stitch w_top (stitch o.w (P.bigSkel o.u.1)) ∈ P.Skel P.C.N := by
    rwa [P.Skel_eq_SkelWalks_zero le_rfl]
  obtain ⟨-, hl_top, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw_top
  obtain ⟨hh_o, hl_o, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  obtain ⟨hh_bot, -, -⟩ := (P.mem_SkelWalks_iff huN).mp hw_bot
  have hno_st : P.passNonOrdF (stitch w_top (stitch o.w (P.bigSkel o.u.1))) ⊆ P.Iset k₀ := by
    rw [P.passNonOrdF_stitch hl_top (stitch_head? hh_o), P.passNonOrdF_stitch hl_o hh_bot,
      hno_bot, Finset.union_empty]
    exact Finset.union_subset hno_top o.2.2.2.1
  exact ⟨w_top, P.bigSkel o.u.1, hw_top, hw_bot, hno_top, hno_bot, hskel, hno_st⟩

lemma LPath_disjoint_P_set (S5 : LS.Sec5Out) (o : LS.LPath (LS.endOf (S5.i0 - 1))) :
    Disjoint (P.passNonOrdF o.w) LS.P_set := by
  classical
  obtain ⟨w_top, w_bot, hw_top, hw_bot, -, -, hskel, hno_st⟩ := LS.LPath_extend_to_full o
  have hall := LS.Lfull_allMark S5 hskel hno_st
  obtain ⟨-, hl_top, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw_top
  obtain ⟨hh_o, hl_o, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  obtain ⟨hh_bot, -, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.u.2)).mp hw_bot
  rw [Finset.disjoint_right]
  intro g hgP hgo
  have hmem_full : g ∈ P.passNonOrdF (stitch w_top (stitch o.w w_bot)) := by
    rw [P.passNonOrdF_stitch hl_top (stitch_head? hh_o), P.passNonOrdF_stitch hl_o hh_bot]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ hgo)
  exact ((Finset.mem_filter.mp hgP).2 _ hskel hall).1 hmem_full

lemma LPath_mand_mk (S5 : LS.Sec5Out) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r)
    (o : LS.LPath (LS.endOf (S5.i0 - 1))) (h1 : o.u.1 ≤ LS.mkL j) (h2 : LS.mkR j ≤ o.v.1) :
    LS.mkL j ∈ o.w ∧ LS.mkR j ∈ o.w := by
  obtain ⟨w_top, w_bot, hw_top, hw_bot, -, -, hskel, hno_st⟩ := LS.LPath_extend_to_full o
  have hall := LS.Lfull_allMark S5 hskel hno_st
  have hmk_pass : LS.mkGate j ∈ P.passG (stitch w_top (stitch o.w w_bot)) := by
    have haM := LS.haIdx_mem j hj1 hjr
    have hbE := LS.hbIdx_eq j hj1 hjr
    have hlt := LS.haIdx_lt_bIdx j hj1 hjr
    exact (P.passG_const_of_str haM (k := LS.bIdx j - 1) (by omega) (by omega) hskel).mpr
      (hall j hj1 hjr)
  have hmkR_in : LS.mkR j ∈ stitch w_top (stitch o.w w_bot) := (Finset.mem_filter.mp hmk_pass).2
  obtain ⟨hh_top, hl_top, hc_top⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw_top
  obtain ⟨hh_o, hl_o, hc_o⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  obtain ⟨hh_bot, hl_bot, hc_bot⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.u.2)).mp hw_bot
  have hmkR_o : LS.mkR j ∈ o.w := by
    rw [mem_stitch_iff hl_top (stitch_head? hh_o), mem_stitch_iff hl_o hh_bot] at hmkR_in
    rcases hmkR_in with htop | ho | hbot
    · have hle := P.IsSkelChain_last_le hc_top hl_top _ htop
      have heq : LS.mkR j = o.v.1 := by omega
      rw [heq]; exact List.mem_of_head? hh_o
    · exact ho
    · have hle := P.IsSkelChain_head_ge hc_bot hh_bot _ hbot
      have := LS.mkL_lt_mkR hj1 hjr
      omega
  refine ⟨?_, hmkR_o⟩
  -- 因 mkL j < mkR j 且 o.u ≤ mkL j，mkR j 不是 o.w 的尾元素，故其后继恰为 sp (mkGate j) = mkL j
  have hmkL_lt := LS.mkL_lt_mkR hj1 hjr
  have hstep_next : ∀ w, P.IsSkelChain w → w.getLast? = some o.u.1 → LS.mkR j ∈ w → LS.mkL j ∈ w := by
    intro w
    induction w with
    | nil => intro _ _ hm; simp at hm
    | cons a t ih =>
      intro hc hl hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · cases t with
        | nil =>
          have : LS.mkR j = o.u.1 := by simpa using hl
          omega
        | cons b t' =>
          have hIsT : P.IsTop (LS.mkR j) := ⟨LS.mkGate j, LS.mkGate_OrdG hj1 hjr, rfl⟩
          have hb : b = LS.mkL j := by
            have := hc.1.2.2
            unfold mkR at hIsT this
            unfold mkL
            simp [hIsT, P.segOf_top (LS.mkGate_OrdG hj1 hjr)] at this
            exact this
          rw [hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · cases t with
        | nil => simp at hm'
        | cons b t' => exact List.mem_cons_of_mem _ (ih hc.2 (by simpa using hl) hm')
  exact hstep_next o.w hc_o hl_o hmkR_o

lemma LBadLayers_card_le {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r) (hK : P.K = Scholz.K) :
    (P.LBadLayers (LS.endOf (i0 - 1))).card ≤ LS.Rs 2 * LS.Ai i0 := by
  classical
  have hend : LS.endOf (i0 - 1) = LS.aIdx i0 := by
    unfold endOf; rw [if_neg (by omega)]; congr 1; omega
  have ha_nF : LS.aIdx i0 < P.C.nF 10 := ((P.mem_Starts).mp (LS.haIdx_mem i0 hi01 hi0r)).1
  have hl_Ai : P.C.l 10 (P.gate (LS.aIdx i0)) ≤ LS.Ai i0 := by
    rw [LS.hAi_eq i0 hi01 hi0r]; unfold wexp; have := P.epsv_le_two (P.gate (LS.aIdx i0)); omega
  have h1 : ((P.NonOrdF ∩ P.Iset (LS.endOf (i0 - 1))).biUnion
      (fun g => Ioc (P.C.h 10 (P.C.sp g)) (P.C.h 10 g))).card ≤ P.NonOrdF.card * LS.Ai i0 := by
    calc _ ≤ ∑ g ∈ P.NonOrdF ∩ P.Iset (LS.endOf (i0 - 1)),
            (Ioc (P.C.h 10 (P.C.sp g)) (P.C.h 10 g)).card := Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ P.NonOrdF ∩ P.Iset (LS.endOf (i0 - 1)), LS.Ai i0 := by
          apply Finset.sum_le_sum; intro g hg
          rw [Nat.card_Ioc]
          have hgI := (Finset.mem_inter.mp hg).2
          rw [hend] at hgI
          obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp hgI
          exact le_trans (P.gate_l_mono (Finset.mem_range.mp hqR).le ha_nF) hl_Ai
      _ = (P.NonOrdF ∩ P.Iset (LS.endOf (i0 - 1))).card * LS.Ai i0 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.NonOrdF.card * LS.Ai i0 := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)
  have h2 : ((P.C.Bset 10).biUnion (fun b => Ioc (P.C.h 10 (P.C.sp b)) (P.C.h 10 b))).card ≤
      22 * P.C.nB 10 := by
    calc _ ≤ ∑ b ∈ P.C.Bset 10, (Ioc (P.C.h 10 (P.C.sp b)) (P.C.h 10 b)).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ P.C.Bset 10, 22 := by
          apply Finset.sum_le_sum; intro b hb
          rw [Nat.card_Ioc]; have := P.C.B_sp_layer hb; omega
      _ = 22 * P.C.nB 10 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hSp := LS.card_Special_lt_F hK
  have hNO_le : P.NonOrdF.card ≤ P.Special.card :=
    Finset.card_le_card (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hB_le : P.C.nB 10 ≤ P.Special.card :=
    Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
  have hAi_pos := LS.hAi_pos i0 hi01 (by omega)
  have hF16 := LS.sixteen_le_F
  have hF_R2 : 23 * LS.F ≤ LS.Rs 2 := by
    have h1' : 23 * LS.F < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]
      have : 23 * LS.F ≤ LS.F ^ 3 := by
        have : 16 * LS.F ^ 2 ≤ LS.F ^ 3 := by
          rw [show LS.F ^ 3 = LS.F * LS.F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
        nlinarith only [hF16, this]
      exact lt_of_le_of_lt this (lt_trans Nat.lt_two_pow_self
        (two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))))
    have h2' : LS.Rs 1 ≤ LS.Rs 2 := LS.Rs_mono (by norm_num)
    omega
  have hu := Finset.card_union_le
    ((P.NonOrdF ∩ P.Iset (LS.endOf (i0 - 1))).biUnion (fun g => Ioc (P.C.h 10 (P.C.sp g)) (P.C.h 10 g)))
    ((P.C.Bset 10).biUnion (fun b => Ioc (P.C.h 10 (P.C.sp b)) (P.C.h 10 b)))
  change (P.LBadLayers (LS.endOf (i0 - 1))).card ≤ _
  unfold Setting.LBadLayers
  have htot : P.NonOrdF.card * LS.Ai i0 + 22 * P.C.nB 10 ≤ 23 * LS.F * LS.Ai i0 := by
    nlinarith only [hNO_le, hB_le, hSp, hAi_pos]
  exact le_trans (le_trans hu (Nat.add_le_add h1 h2)) (le_trans htot (Nat.mul_le_mul_right _ hF_R2))

lemma Exc_skip_iff {k₀ j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) (ξ : LS.Exc k₀) :
    (ξ.u.1 ≤ LS.mkL j ∧ LS.mkR j ≤ ξ.v.1) ↔
      ∃ g ∈ ξ.slots, P.C.sp g.1 ≤ LS.mkL j ∧ LS.mkR j ≤ g.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
    have hmkOrd := LS.mkGate_OrdG hj1 hjr
    have hw_big : 22 < P.wOf (LS.mkGate j) := by
      have h2w := LS.two_mul_wOf_mkGate hj1 hjr
      have hBi : 2 ^ LS.Gstar ≤ LS.Bi j :=
        le_trans (Nat.le_mul_of_pos_right _ (LS.hAi_pos j hj1 (by omega)))
          (LS.two_pow_Gstar_mul_Ai_le_Bi hj1 hjr)
      have hG16 : 16 ≤ LS.Gstar := le_trans LS.sixteen_le_F (by
        rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_mono (Nat.zero_le 20))
      have h216 : 2 ^ 16 ≤ 2 ^ LS.Gstar := Nat.pow_le_pow_right (by norm_num) hG16
      omega
    have hnotg : LS.mkGate j ∉ P.passGEdge ξ.w := by rw [ξ.passGEdge_empty]; simp
    obtain ⟨x, hx, hxt, hxs⟩ := P.jump_over_ord_walk hmkOrd hw_big ξ.w hc ξ.v.1 ξ.u.1
      hh hl ξ.2.1 h1 h2 hnotg
    have hxNO : x ∈ P.NonOrdF := P.passNonOrdF_sub_NonOrdF ξ.w hx
    exact ⟨⟨x, hxNO⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hxs, hxt.le⟩
  · rintro ⟨g, hg, h1, h2⟩
    obtain ⟨ha, hb⟩ := ξ.slots_in hg
    exact ⟨le_trans ha h1, le_trans h2 hb⟩

lemma Exc_slots_no_skip_not_P (S5 : LS.Sec5Out) (ξ : LS.Exc (LS.endOf (S5.i0 - 1)))
    (hnoskip : ∀ j, 1 ≤ j → j ≤ LS.r → ∀ g ∈ ξ.slots, ¬ (P.C.sp g.1 ≤ LS.mkL j ∧ LS.mkR j ≤ g.1)) :
    ∀ g ∈ ξ.slots, g.1 ∉ LS.P_set := by
  classical
  obtain ⟨w_top, hw_top, hno_top⟩ := P.exists_Lwalk_of_OnLFull ξ.2.2.1 ξ.2.1
  have huN := LS.KeyNodes_le_N ξ.u.2
  have huI := ξ.u_Lconn.1
  have hw_bot : P.bigSkel ξ.u.1 ∈ P.SkelWalks ξ.u.1 0 := by
    rw [← P.Skel_eq_SkelWalks_zero huN]; exact P.bigSkel_mem_Skel ξ.u.1 huN huI
  have hno_bot : P.passNonOrdF (P.bigSkel ξ.u.1) = ∅ := P.bigSkel_passNonOrdF ξ.u.1 huN huI
  set p := stitch w_top (stitch ξ.w (P.bigSkel ξ.u.1))
  have hp_walk : p ∈ P.SkelWalks P.C.N 0 :=
    P.stitch_mem_SkelWalks le_rfl hw_top (P.stitch_mem_SkelWalks (LS.KeyNodes_le_N ξ.v.2) ξ.hw hw_bot)
  have hp_skel : p ∈ P.Skel P.C.N := by rwa [P.Skel_eq_SkelWalks_zero le_rfl]
  obtain ⟨-, hl_top, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw_top
  obtain ⟨hh_ξ, hl_ξ, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  obtain ⟨hh_bot, -, -⟩ := (P.mem_SkelWalks_iff huN).mp hw_bot
  have hpass_p : P.passNonOrdF p = P.passNonOrdF w_top ∪ P.passNonOrdF ξ.w := by
    rw [P.passNonOrdF_stitch hl_top (stitch_head? hh_ξ), P.passNonOrdF_stitch hl_ξ hh_bot,
      hno_bot, Finset.union_empty]
  -- 证 AllMark p
  have hall : LS.AllMark p := by
    intro j hj1 hjr
    by_contra hmiss
    have hmkOrd := LS.mkGate_OrdG hj1 hjr
    have hmk_not : LS.mkGate j ∉ P.passG p := by
      intro hm
      have haM := LS.haIdx_mem j hj1 hjr
      have hbE := LS.hbIdx_eq j hj1 hjr
      have hlt := LS.haIdx_lt_bIdx j hj1 hjr
      exact hmiss ((P.passG_const_of_str haM (k := LS.bIdx j - 1) (by omega) (by omega) hp_skel).mp hm)
    have hw_big : 22 < P.wOf (LS.mkGate j) := by
      have h2w := LS.two_mul_wOf_mkGate hj1 hjr
      have hBi : 2 ^ LS.Gstar ≤ LS.Bi j :=
        le_trans (Nat.le_mul_of_pos_right _ (LS.hAi_pos j hj1 (by omega)))
          (LS.two_pow_Gstar_mul_Ai_le_Bi hj1 hjr)
      have hG16 : 16 ≤ LS.Gstar := le_trans LS.sixteen_le_F (by
        rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_mono (Nat.zero_le 20))
      have h216 : 2 ^ 16 ≤ 2 ^ LS.Gstar := Nat.pow_le_pow_right (by norm_num) hG16
      omega
    obtain ⟨x, hx, hxt, hxs⟩ := P.jump_over_ord_mem_passNonOrdF hmkOrd hw_big
      P.C.N le_rfl P.not_inner_N (P.top_le_N hmkOrd) p hp_skel hmk_not
    have hxNO : x ∈ P.NonOrdF := P.passNonOrdF_sub_NonOrdF p hx
    have hxP : x ∈ LS.P_set := LS.cross_mem_P_set hxNO hj1 hjr hxs hxt.le
    rw [hpass_p, Finset.mem_union] at hx
    rcases hx with htop | hξ
    · -- w_top 是 𝓛-子路径，不可能取 𝒫 中的门
      let o_top : LS.LPath (LS.endOf (S5.i0 - 1)) :=
        ⟨⟨ξ.v, ⟨P.C.N, LS.N_mem_KeyNodes⟩, ⟨w_top, hw_top⟩, ∅⟩,
          P.not_inner_N, OnLFull.top, hno_top, by simp⟩
      exact Finset.disjoint_left.mp (LS.LPath_disjoint_P_set S5 o_top) htop hxP
    · exact hnoskip j hj1 hjr ⟨x, hxNO⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩) ⟨hxs, hxt.le⟩
  intro g hg hgP
  have hmem : g.1 ∈ P.passNonOrdF p := by
    rw [hpass_p]; exact Finset.mem_union_right _ (Finset.mem_filter.mp hg).2
  exact ((Finset.mem_filter.mp hgP).2 p hp_skel hall).1 hmem

/-! ## 三、项的典范交替分解 `lp0`、`seg`、`shT` 与拼接手术 -/

section Decomp

variable (k₀ : ℕ)

/-- 下降分解 `decompDown k₀ w` 的完整类型化构造与全部不变量（强归纳于 `w.length`）。 -/
lemma decompDown_spec :
    ∀ n (v : LS.PNode) (w : List ℕ), w.length ≤ n →
      w ∈ P.SkelWalks v.1 0 → ¬ P.Inner v.1 → P.OnLFull k₀ v.1 →
      ∃ (segs : List (LS.LPath k₀ × LS.Exc k₀)) (o0 : LS.LPath k₀),
        segs.map (fun b => (b.1.w, b.2.w)) = (P.decompDown k₀ w).1 ∧
        o0.w = (P.decompDown k₀ w).2 ∧
        o0.S = ∅ ∧ (∀ b ∈ segs, b.1.S = ∅) ∧
        o0.u = ⟨0, LS.zero_mem_KeyNodes⟩ ∧
        (segs = [] → o0.v = v) ∧
        (∀ h : 0 < segs.length, (segs[0]'h).1.v = v) ∧
        (∀ b ∈ segs, b.1.u = b.2.v) ∧
        (∀ k (h : k + 1 < segs.length), (segs[k]'(by omega)).2.u = (segs[k + 1]'h).1.v) ∧
        ((segs.getLast?.map (fun b => b.2.u)).getD v = o0.v) ∧
        P.passNonOrdF w = P.passNonOrdF o0.w ∪ (segs.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ ∧
        P.passGEdge w = P.passGEdge o0.w ∪ (segs.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅ ∧
        LS.specHVec w = LS.specHVec o0.w + (segs.map (fun b => LS.specHVec b.1.w + LS.specHVec b.2.w)).sum ∧
        (∀ b ∈ segs, Disjoint (P.passGEdge b.1.w) (P.passGEdge o0.w)) ∧
        segs.Pairwise (fun b₁ b₂ => Disjoint (P.passGEdge b₁.1.w) (P.passGEdge b₂.1.w)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro v w hlen hw _ _
    obtain ⟨hh, -, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N v.2)).mp hw
    cases w with | nil => simp at hh | cons _ _ => simp at hlen
  | succ n ih =>
    intro v w hlen hw hvI hvL
    obtain ⟨hhw, hlw, hcw⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N v.2)).mp hw
    have hw_ne : w ≠ [] := by cases w <;> simp at hhw ⊢
    have hLspec := P.takeLPref_spec k₀ w hw_ne
    set p := P.takeLPref k₀ w with hp_def
    dsimp only at hLspec
    obtain ⟨hhL, hsubL, hdisj⟩ := hLspec
    rcases hdisj with ⟨hrest_nil, hwL_eq⟩ | ⟨a, b, t, hrest_eq, hlastL, hst_L, hnt_a, hno_a, hsp_a, hlen_r⟩
    · -- 纯 𝓛-路径
      have hdecomp : P.decompDown k₀ w = ([], w) := by
        rw [decompDown]; dsimp only; rw [← hp_def, hrest_nil, hwL_eq]
      have hsub' : P.passNonOrdF w ⊆ P.Iset k₀ := by rw [← hwL_eq]; exact hsubL
      let o0 : LS.LPath k₀ :=
        ⟨⟨⟨0, LS.zero_mem_KeyNodes⟩, v, ⟨w, hw⟩, ∅⟩, hvI, hvL, hsub', by simp⟩
      refine ⟨[], o0, ?_, ?_, rfl, by simp, rfl, fun _ => rfl, by simp, by simp, by simp, rfl,
        by simp [o0, LPath.w], by simp [o0, LPath.w], by simp [o0, LPath.w], by simp, List.Pairwise.nil⟩
      · rw [hdecomp]; rfl
      · rw [hdecomp]; rfl
    · -- 遇到外出段起点 a → b :: t
      have ha_in_w : a ∈ w := by
        rw [← hst_L, mem_stitch_iff hlastL (by rw [hrest_eq]; rfl)]
        exact Or.inr (by rw [hrest_eq]; exact List.mem_cons_self)
      have haN : a ≤ P.C.N := P.IsSkelChain_le_N hcw hhw (LS.KeyNodes_le_N v.2) a ha_in_w
      have haK : a ∈ LS.KeyNodes := LS.Special_sub_KeyNodes (P.NonOrdF_mem_Special (Finset.mem_sdiff.mp hno_a).1)
      let aN : LS.PNode := ⟨a, haK⟩
      -- 切分出 wL ∈ SkelWalks v a 与 rest ∈ SkelWalks a 0
      have htake_eq : takeTo a w = p.1 := by
        -- 因 p.1 严格下降且尾为 a，a 在 p.1 仅出现于末尾
        have hpw_w := P.IsSkelChain_pairwise_gt w hcw
        have hpw_L : p.1.Pairwise (· > ·) := by
          rw [← hst_L] at hpw_w
          exact (List.pairwise_append.mp hpw_w).1
        have hgo : ∀ l : List ℕ, l.Pairwise (· > ·) → l.getLast? = some a →
            ∀ r, takeTo a (l ++ r) = l := by
          intro l
          induction l with
          | nil => intro _ hl'; simp at hl'
          | cons x xs ihl =>
            intro hpw' hl' r
            cases xs with
            | nil =>
              have hxa : x = a := by simpa using hl'
              subst hxa; simp [takeTo]
            | cons y ys =>
              have hl'' : (y :: ys).getLast? = some a := by simpa using hl'
              have ha_in : a ∈ y :: ys := List.mem_of_getLast? hl''
              have hgt : a < x := (List.pairwise_cons.mp hpw').1 a ha_in
              have hne : x ≠ a := by omega
              simp only [List.cons_append, takeTo, if_neg hne]
              congr 1; exact ihl (List.pairwise_cons.mp hpw').2 hl'' r
        rw [← hst_L]; exact hgo p.1 hpw_L hlastL p.2.tail
      have hdrop_eq : dropTo a w = p.2 := by
        have hpw_w := P.IsSkelChain_pairwise_gt w hcw
        have hpw_L : p.1.Pairwise (· > ·) := by rw [← hst_L] at hpw_w; exact (List.pairwise_append.mp hpw_w).1
        have hgo : ∀ l : List ℕ, l.Pairwise (· > ·) → l.getLast? = some a →
            ∀ r, r.head? = some a → dropTo a (l ++ r.tail) = r := by
          intro l
          induction l with
          | nil => intro _ hl'; simp at hl'
          | cons x xs ihl =>
            intro hpw' hl' r hhr
            cases xs with
            | nil =>
              have hxa : x = a := by simpa using hl'
              subst hxa
              cases r with
              | nil => simp at hhr
              | cons a' r' =>
                simp only [List.head?_cons, Option.some.injEq] at hhr
                subst hhr; simp [dropTo]
            | cons y ys =>
              have hl'' : (y :: ys).getLast? = some a := by simpa using hl'
              have ha_in : a ∈ y :: ys := List.mem_of_getLast? hl''
              have hgt : a < x := (List.pairwise_cons.mp hpw').1 a ha_in
              have hne : x ≠ a := by omega
              simp only [List.cons_append, dropTo, if_neg hne]
              exact ihl (List.pairwise_cons.mp hpw').2 hl'' r hhr
        rw [← hst_L]; exact hgo p.1 hpw_L hlastL p.2 (by rw [hrest_eq]; rfl)
      obtain ⟨hwL_sk, hrest_sk, -⟩ := P.split_SkelWalks (LS.KeyNodes_le_N v.2) hw ha_in_w
      rw [htake_eq] at hwL_sk
      rw [hdrop_eq] at hrest_sk
      have haI : ¬ P.Inner a := P.IsSkelChain_not_inner hcw hhw hvI a ha_in_w
      have haL : P.OnLFull k₀ a := P.OnLFull_along_walk (LS.KeyNodes_le_N v.2) hwL_sk hvL hsubL a (List.mem_of_getLast? hlastL)
      -- 切出外出段 q = takeExcPref k₀ (a :: b :: t)
      have hl_rest : (a :: b :: t).getLast? = some 0 := by
        rw [← hrest_eq]; exact ((P.mem_SkelWalks_iff haN).mp hrest_sk).2.1
      have hEspec := P.takeExcPref_spec k₀ a b t 0 hl_rest (P.mem_BigWalk_OnLFull P.zero_mem_BigWalk)
      set q := P.takeExcPref k₀ (a :: b :: t) with hq_def
      dsimp only at hEspec
      obtain ⟨hhE, ⟨z, hlE, hhR, hLz⟩, hintE, hthE, hst_E, hlen_q⟩ := hEspec
      have hlen_lt : q.2.length < w.length := lt_of_lt_of_le hlen_q (by rw [← hrest_eq]; exact hlen_r)
      have hdecomp : P.decompDown k₀ w = ((p.1, q.1) :: (P.decompDown k₀ q.2).1, (P.decompDown k₀ q.2).2) := by
        conv_lhs => rw [decompDown]
        dsimp only
        rw [← hp_def, hrest_eq]
        dsimp only
        rw [← hq_def, dif_pos hlen_lt]
      -- z ∈ a :: b :: t，切分 rest = stitch q.1 q.2
      have hz_in_rest : z ∈ p.2 := by
        rw [hrest_eq, ← hst_E, mem_stitch_iff hlE hhR]; exact Or.inr (List.mem_of_head? hhR)
      obtain ⟨-, -, hcrest⟩ := (P.mem_SkelWalks_iff haN).mp hrest_sk
      have htake_E : takeTo z p.2 = q.1 := by
        have hpw_r := P.IsSkelChain_pairwise_gt p.2 hcrest
        have hpw_E : q.1.Pairwise (· > ·) := by
          rw [hrest_eq, ← hst_E] at hpw_r; exact (List.pairwise_append.mp hpw_r).1
        have hgo : ∀ l : List ℕ, l.Pairwise (· > ·) → l.getLast? = some z →
            ∀ r, takeTo z (l ++ r) = l := by
          intro l
          induction l with
          | nil => intro _ hl'; simp at hl'
          | cons x xs ihl =>
            intro hpw' hl' r
            cases xs with
            | nil =>
              have hxz : x = z := by simpa using hl'
              subst hxz; simp [takeTo]
            | cons y ys =>
              have hl'' : (y :: ys).getLast? = some z := by simpa using hl'
              have hgt : z < x := (List.pairwise_cons.mp hpw').1 z (List.mem_of_getLast? hl'')
              simp only [List.cons_append, takeTo, if_neg (show x ≠ z by omega)]
              congr 1; exact ihl (List.pairwise_cons.mp hpw').2 hl'' r
        rw [hrest_eq, ← hst_E]; exact hgo q.1 hpw_E hlE q.2.tail
      have hdrop_E : dropTo z p.2 = q.2 := by
        have hpw_r := P.IsSkelChain_pairwise_gt p.2 hcrest
        have hpw_E : q.1.Pairwise (· > ·) := by
          rw [hrest_eq, ← hst_E] at hpw_r; exact (List.pairwise_append.mp hpw_r).1
        have hgo : ∀ l : List ℕ, l.Pairwise (· > ·) → l.getLast? = some z →
            ∀ r, r.head? = some z → dropTo z (l ++ r.tail) = r := by
          intro l
          induction l with
          | nil => intro _ hl'; simp at hl'
          | cons x xs ihl =>
            intro hpw' hl' r hhr
            cases xs with
            | nil =>
              have hxz : x = z := by simpa using hl'
              subst hxz
              cases r with
              | nil => simp at hhr
              | cons z' r' =>
                simp only [List.head?_cons, Option.some.injEq] at hhr
                subst hhr; simp [dropTo]
            | cons y ys =>
              have hl'' : (y :: ys).getLast? = some z := by simpa using hl'
              have hgt : z < x := (List.pairwise_cons.mp hpw').1 z (List.mem_of_getLast? hl'')
              simp only [List.cons_append, dropTo, if_neg (show x ≠ z by omega)]
              exact ihl (List.pairwise_cons.mp hpw').2 hl'' r hhr
        rw [hrest_eq, ← hst_E]; exact hgo q.1 hpw_E hlE q.2 hhR
      obtain ⟨hq1_sk, hq2_sk, -⟩ := P.split_SkelWalks haN hrest_sk hz_in_rest
      rw [htake_E] at hq1_sk
      rw [hdrop_E] at hq2_sk
      have hq1_len : 2 ≤ q.1.length := by
        cases hq1 : q.1 with
        | nil => rw [hq1] at hhE; simp at hhE
        | cons x xs =>
          rw [hq1] at hthE
          cases xs with | nil => simp at hthE | cons _ _ => simp
      -- 证 z ∈ KeyNodes：取 q.1 的最后一步 y → z
      obtain ⟨-, -, hcq1⟩ := (P.mem_SkelWalks_iff haN).mp hq1_sk
      have hzK : z ∈ LS.KeyNodes := by
        have hstep_z : ∃ y ∈ q.1.dropLast, P.SkelStep y z := by
          generalize q.1 = l at hq1_len hlE hcq1
          induction l with
          | nil => simp at hq1_len
          | cons x xs ihl =>
            cases xs with
            | nil => simp at hq1_len
            | cons y ys =>
              cases ys with
              | nil =>
                have hyz : y = z := by simpa using hlE
                subst hyz; exact ⟨x, by simp, hcq1.1⟩
              | cons c cs =>
                obtain ⟨u', hu', hst'⟩ := ihl (by simp) (by simpa using hlE) hcq1.2
                exact ⟨u', by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hu', hst'⟩
        obtain ⟨y, hy, hst⟩ := hstep_z
        have hy_spec : ¬ P.IsTop y ∧ y ∈ P.Special := by
          cases hq1 : q.1 with
          | nil => rw [hq1] at hy; simp at hy
          | cons x xs =>
            rw [hq1] at hhE hq1_len hintE hy hcq1
            simp only [List.head?_cons, Option.some.injEq] at hhE
            have hxa : x = a := hhE
            cases xs with
            | nil => simp at hq1_len
            | cons y' ys =>
              rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hy
              rcases hy with rfl | hy'
              · rw [hxa]; exact ⟨hnt_a, P.NonOrdF_mem_Special (Finset.mem_sdiff.mp hno_a).1⟩
              · have hy_in : y ∈ x :: y' :: ys := List.mem_cons_of_mem _ (List.dropLast_subset _ hy')
                have hxN : x ≤ P.C.N := hxa ▸ haN
                have hxI : ¬ P.Inner x := hxa ▸ haI
                have h := P.not_OnLFull_mem_Special (P.IsSkelChain_le_N hcq1 rfl hxN y hy_in)
                  (P.IsSkelChain_not_inner hcq1 rfl hxI y hy_in) (hintE y hy')
                exact ⟨h.2, h.1⟩
        have hpar : z = P.C.bp y ∨ z = P.C.sp y := by have := hst.2.2; simp [hy_spec.1] at this; exact this
        rcases hpar with rfl | rfl
        · exact LS.bp_mem_KeyNodes hy_spec.2
        · exact LS.sp_mem_KeyNodes hy_spec.2
      let zN : LS.PNode := ⟨z, hzK⟩
      have hzI : ¬ P.Inner z := P.IsSkelChain_not_inner hcq1 hhE haI z (List.mem_of_getLast? hlE)
      -- 构造当前步的 LPath 与 Exc
      let oL : LS.LPath k₀ := ⟨⟨aN, v, ⟨p.1, hwL_sk⟩, ∅⟩, hvI, hvL, hsubL, by simp⟩
      let ξE : LS.Exc k₀ := ⟨⟨zN, aN, ⟨q.1, hq1_sk⟩⟩, haI, haL, hLz, hq1_len, hno_a, hsp_a ▸ hthE, hintE⟩
      -- 对 q.2 施用归纳假设
      obtain ⟨segs', o0, hmap', ho0w', ho0S', hsegsS', ho0u', hnil', hhead', hin', hnext', hlast',
        hno', hgE', hspec', hdisj0', hpw'⟩ := ih zN q.2 (by omega) hq2_sk hzI hLz
      refine ⟨(oL, ξE) :: segs', o0, ?_, ?_, ho0S', ?_, ho0u', by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdecomp, List.map_cons, hmap']; rfl
      · rw [hdecomp, ho0w']
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact rfl; exact hsegsS' x hx'
      · intro _; rfl
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact rfl; exact hin' x hx'
      · intro k hk
        cases k with
        | zero =>
          cases segs' with
          | nil => simp at hk
          | cons s' rest' => exact (hhead' (by simp)).symm
        | succ k' => exact hnext' k' (by simp at hk ⊢; omega)
      · cases hss : segs' with
        | nil =>
          rw [hss] at hnil'
          simp only [List.getLast?_singleton, Option.map_some, Option.getD_some]
          exact (hnil' rfl).symm
        | cons s' rest' =>
          rw [hss] at hlast'
          rw [List.getLast?_cons_cons]
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil s' rest')] at hlast' ⊢
          exact hlast'
      · -- passNonOrdF
        have hst_all : stitch p.1 (stitch q.1 q.2) = w := by rw [hst_E, ← hrest_eq, hst_L]
        have hoLw : oL.w = p.1 := rfl
        have hξEw : ξE.w = q.1 := rfl
        rw [← hst_all, P.passNonOrdF_stitch hlastL (stitch_head? hhE),
          P.passNonOrdF_stitch hlE hhR, hno']
        simp only [List.map_cons, List.foldr_cons, hoLw, hξEw]
        ext x; simp only [Finset.mem_union]
        constructor
        · rintro (h1 | h2 | h3 | h4)
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inl h3
          · exact Or.inr (Or.inr h4)
        · rintro (h3 | (h1 | h2) | h4)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inr h4))
      · -- passGEdge
        have hst_all : stitch p.1 (stitch q.1 q.2) = w := by rw [hst_E, ← hrest_eq, hst_L]
        have hoLw : oL.w = p.1 := rfl
        have hξEw : ξE.w = q.1 := rfl
        rw [← hst_all, P.passGEdge_stitch hlastL (stitch_head? hhE),
          P.passGEdge_stitch hlE hhR, ← hξEw, ξE.passGEdge_empty, Finset.empty_union, hgE']
        simp only [List.map_cons, List.foldr_cons, hoLw]
        ext x; simp only [Finset.mem_union]
        constructor
        · rintro (h1 | h2 | h3)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h3)
        · rintro (h2 | h1 | h3)
          · exact Or.inr (Or.inl h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h3)
      · -- specHVec
        have hst_all : stitch p.1 (stitch q.1 q.2) = w := by rw [hst_E, ← hrest_eq, hst_L]
        have hoLw : oL.w = p.1 := rfl
        have hξEw : ξE.w = q.1 := rfl
        rw [← hst_all, LS.specHVec_stitch hlastL (stitch_head? hhE),
          LS.specHVec_stitch hlE hhR, hspec']
        simp only [List.map_cons, List.sum_cons, hoLw, hξEw]
        abel
      · -- Disjoint (passGEdge b.1.w) (passGEdge o0.w)
        obtain ⟨-, -, hcwL⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N v.2)).mp hwL_sk
        obtain ⟨-, -, hcq2⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N zN.2)).mp hq2_sk
        have hdisj_all : Disjoint (P.passGEdge oL.w) (P.passGEdge q.2) := by
          have hst_E_chain : P.IsSkelChain (stitch q.1 q.2) := P.IsSkelChain_stitch hcq1 hcq2 hlE hhR
          have h1 := P.passGEdge_disjoint_of_chain hcwL hst_E_chain hlastL (stitch_head? hhE)
          have hξEw : ξE.w = q.1 := rfl
          rw [P.passGEdge_stitch hlE hhR, ← hξEw, ξE.passGEdge_empty, Finset.empty_union] at h1
          exact h1
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Finset.disjoint_of_subset_right (hgE' ▸ Finset.subset_union_left) hdisj_all
        · exact hdisj0' x hx'
      · -- Pairwise Disjoint
        obtain ⟨-, -, hcwL⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N v.2)).mp hwL_sk
        obtain ⟨-, -, hcq2⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N zN.2)).mp hq2_sk
        have hdisj_all : Disjoint (P.passGEdge oL.w) (P.passGEdge q.2) := by
          have hst_E_chain : P.IsSkelChain (stitch q.1 q.2) := P.IsSkelChain_stitch hcq1 hcq2 hlE hhR
          have h1 := P.passGEdge_disjoint_of_chain hcwL hst_E_chain hlastL (stitch_head? hhE)
          have hξEw : ξE.w = q.1 := rfl
          rw [P.passGEdge_stitch hlE hhR, ← hξEw, ξE.passGEdge_empty, Finset.empty_union] at h1
          exact h1
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hpw'⟩
        have hsub : P.passGEdge x.1.w ⊆ P.passGEdge q.2 := by
          rw [hgE']
          have hfold : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)), x ∈ l →
              P.passGEdge x.1.w ⊆ (l.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅ := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons a' l' ihl =>
              intro h; simp only [List.map_cons, List.foldr_cons]
              rcases List.mem_cons.mp h with rfl | h'
              · exact Finset.subset_union_left
              · exact (ihl h').trans Finset.subset_union_right
          exact (hfold segs' hx).trans Finset.subset_union_right
        exact Finset.disjoint_of_subset_right hsub hdisj_all

open Classical in
/-- 为 `LPath` 赋予短串集合 `S_lo.filter (· ∈ passGEdge o.w)`。 -/
noncomputable def LPath.withShort (o : LS.LPath k₀) (S_lo : Finset {g : ℕ // g ∈ LS.ShortOrdG})
    (hS : ∀ g ∈ S_lo, g.1 ∈ P.Iset k₀) : LS.LPath k₀ :=
  ⟨⟨o.u, o.v, ⟨o.w, o.hw⟩, S_lo.filter (fun g => g.1 ∈ P.passGEdge o.w)⟩,
    o.2.1, o.2.2.1, o.2.2.2.1, fun g hg =>
      ⟨(Finset.mem_filter.mp hg).2, hS g (Finset.mem_filter.mp hg).1⟩⟩

open Classical in
/-- 项 `π` 的规范分解：`(lp0 π, seg π, shT π)`。 -/
noncomputable def termDecomp (π : LS.Term) :
    LS.LPath k₀ × List (LS.Exc k₀ × LS.LPath k₀) × Multiset (LS.TrIdx × ℕ) :=
  let hspec := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  let segs := hspec.choose
  let o0 := hspec.choose_spec.choose
  let S_lo := π.1.2.filter (fun g => g.1 ∈ P.Iset k₀)
  let S_hi := π.1.2.filter (fun g => g.1 ∉ P.Iset k₀)
  have hSlo : ∀ g ∈ S_lo, g.1 ∈ P.Iset k₀ := fun g hg => (Finset.mem_filter.mp hg).2
  (o0.withShort LS k₀ S_lo hSlo,
    (segs.map (fun b => (b.2, b.1.withShort LS k₀ S_lo hSlo))).reverse,
    S_hi.val.map LS.shPair)

/-- 自下而上拼接 `o0` 与 `seg` 为一条骨架路径列表。 -/
def stitchUp (o0 : LS.LPath k₀) (seg : List (LS.Exc k₀ × LS.LPath k₀)) : List ℕ :=
  stitchDown (seg.reverse.map (fun b => (b.2.w, b.1.w))) o0.w

/-- 任意衔接合法的 `(o0, seg)` 拼成 `Skel P.C.N` 后，`decompDown` 精确还原自身。 -/
lemma stitchUp_spec (o0 : LS.LPath k₀) (seg : List (LS.Exc k₀ × LS.LPath k₀))
    (hsrc : o0.u = ⟨0, LS.zero_mem_KeyNodes⟩)
    (hhead : ∀ h : 0 < seg.length, (seg[0]'h).1.u = o0.v)
    (hin : ∀ b ∈ seg, b.1.v = b.2.u)
    (hnext : ∀ k (h : k + 1 < seg.length), (seg[k]'(by omega)).2.v = (seg[k + 1]'h).1.u)
    (hlast : (seg.getLast?.map (fun b => b.2.v)).getD o0.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩) :
    let p := LS.stitchUp k₀ o0 seg
    p ∈ P.Skel P.C.N ∧
    P.decompDown k₀ p = (seg.reverse.map (fun b => (b.2.w, b.1.w)), o0.w) ∧
    P.passNonOrdF p = P.passNonOrdF o0.w ∪
      (seg.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ ∧
    P.passG p = P.passGEdge o0.w ∪ (seg.map (fun b => P.passGEdge b.2.w)).foldr (· ∪ ·) ∅ ∧
    (∀ b ∈ seg, Disjoint (P.passGEdge b.2.w) (P.passGEdge o0.w)) ∧
    seg.Pairwise (fun b₁ b₂ => Disjoint (P.passGEdge b₁.2.w) (P.passGEdge b₂.2.w)) := by
  classical
  -- 先对自顶向下的列表 L = seg.reverse 证明核心归纳引理
  have hdown : ∀ (L : List (LS.Exc k₀ × LS.LPath k₀)) (v : LS.PNode),
      (L = [] → o0.v = v) →
      (∀ h : 0 < L.length, (L[0]'h).2.v = v) →
      (∀ b ∈ L, b.1.v = b.2.u) →
      (∀ k (h : k + 1 < L.length), (L[k]'(by omega)).1.u = (L[k + 1]'h).2.v) →
      ((L.getLast?.map (fun b => b.1.u)).getD v = o0.v) →
      let p := stitchDown (L.map (fun b => (b.2.w, b.1.w))) o0.w
      p ∈ P.SkelWalks v.1 0 ∧
      P.decompDown k₀ p = (L.map (fun b => (b.2.w, b.1.w)), o0.w) ∧
      P.passNonOrdF p = P.passNonOrdF o0.w ∪
        (L.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ ∧
      P.passGEdge p = P.passGEdge o0.w ∪ (L.map (fun b => P.passGEdge b.2.w)).foldr (· ∪ ·) ∅ ∧
      (∀ b ∈ L, Disjoint (P.passGEdge b.2.w) (P.passGEdge o0.w)) ∧
      L.Pairwise (fun b₁ b₂ => Disjoint (P.passGEdge b₁.2.w) (P.passGEdge b₂.2.w)) := by
    intro L
    induction L with
    | nil =>
      intro v hnil _ _ _ _
      have hw : o0.w ∈ P.SkelWalks v.1 0 := by
        have := o0.hw; rw [hsrc, hnil rfl] at this; exact this
      obtain ⟨hh, -, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N v.2)).mp hw
      have hne : o0.w ≠ [] := by intro heq; rw [heq] at hh; simp at hh
      refine ⟨hw, P.decompDown_pure k₀ hne o0.2.2.2.1, by simp [stitchDown], by simp [stitchDown],
        by simp, List.Pairwise.nil⟩
    | cons a rest ih =>
      intro v _ h0 hin' hnext' hlast'
      have hav : a.2.v = v := h0 (by simp)
      have ha_in : a.1.v = a.2.u := hin' a List.mem_cons_self
      have hrec := ih a.1.u
        (fun hr => by rw [hr] at hlast'; simpa using hlast'.symm)
        (fun h => (hnext' 0 (by simp at h ⊢; exact h)).symm)
        (fun b hb => hin' b (List.mem_cons_of_mem _ hb))
        (fun k hk => hnext' (k + 1) (by simp at hk ⊢; omega))
        (by
          cases hr : rest with
          | nil => rw [hr] at hlast'; simpa using hlast'
          | cons b rest' =>
            rw [hr, List.getLast?_cons_cons] at hlast'
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b rest')] at hlast' ⊢
            exact hlast')
      obtain ⟨hr_sk, hr_dec, hr_no, hr_gE, hr_disj0, hr_pw⟩ := hrec
      set restW := stitchDown (rest.map (fun b => (b.2.w, b.1.w))) o0.w
      have hL_sk : a.2.w ∈ P.SkelWalks v.1 a.1.v.1 := by
        have := a.2.hw; rw [hav, ← ha_in] at this; exact this
      have hstE_sk : stitch a.1.w restW ∈ P.SkelWalks a.1.v.1 0 :=
        P.stitch_mem_SkelWalks (LS.KeyNodes_le_N a.1.v.2) a.1.hw hr_sk
      have hp_sk : stitch a.2.w (stitch a.1.w restW) ∈ P.SkelWalks v.1 0 :=
        P.stitch_mem_SkelWalks (LS.KeyNodes_le_N v.2) hL_sk hstE_sk
      obtain ⟨hhL, hlL, hcL⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N v.2)).mp hL_sk
      obtain ⟨hhE, hlE, hcE⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N a.1.v.2)).mp a.1.hw
      obtain ⟨hhR, -, hcR⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N a.1.u.2)).mp hr_sk
      have hdec : P.decompDown k₀ (stitch a.2.w (stitch a.1.w restW)) =
          ((a.2.w, a.1.w) :: rest.map (fun b => (b.2.w, b.1.w)), o0.w) := by
        have hstep := P.decompDown_step k₀ hlL a.2.2.2.2.1 hhE a.1.2.2.2.2.2.2.1
          a.1.2.2.2.2.1 hlE hhR a.1.2.2.2.1 a.1.2.2.2.2.2.2.2
          (P.not_IsTop_of_NonOrdF (Finset.mem_sdiff.mp a.1.2.2.2.2.2.1).1)
          a.1.2.2.2.2.2.1 rfl
        rw [hstep, hr_dec]
      have hno : P.passNonOrdF (stitch a.2.w (stitch a.1.w restW)) =
          P.passNonOrdF o0.w ∪ ((a :: rest).map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ := by
        rw [P.passNonOrdF_stitch hlL (stitch_head? hhE), P.passNonOrdF_stitch hlE hhR, hr_no]
        simp only [List.map_cons, List.foldr_cons]
        ext x; simp only [Finset.mem_union]; tauto
      have hgE : P.passGEdge (stitch a.2.w (stitch a.1.w restW)) =
          P.passGEdge o0.w ∪ ((a :: rest).map (fun b => P.passGEdge b.2.w)).foldr (· ∪ ·) ∅ := by
        rw [P.passGEdge_stitch hlL (stitch_head? hhE), P.passGEdge_stitch hlE hhR,
          a.1.passGEdge_empty, Finset.empty_union, hr_gE]
        simp only [List.map_cons, List.foldr_cons]
        ext x; simp only [Finset.mem_union]; tauto
      have hdisj_all : Disjoint (P.passGEdge a.2.w) (P.passGEdge restW) := by
        have hstE_c := P.IsSkelChain_stitch hcE hcR hlE hhR
        have h1 := P.passGEdge_disjoint_of_chain hcL hstE_c hlL (stitch_head? hhE)
        rwa [P.passGEdge_stitch hlE hhR, a.1.passGEdge_empty, Finset.empty_union] at h1
      refine ⟨hp_sk, hdec, hno, hgE, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Finset.disjoint_of_subset_right (hr_gE ▸ Finset.subset_union_left) hdisj_all
        · exact hr_disj0 x hx'
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hr_pw⟩
        have hsub : P.passGEdge x.2.w ⊆ P.passGEdge restW := by
          rw [hr_gE]
          have hfold : ∀ (l : List (LS.Exc k₀ × LS.LPath k₀)), x ∈ l →
              P.passGEdge x.2.w ⊆ (l.map (fun b => P.passGEdge b.2.w)).foldr (· ∪ ·) ∅ := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons b' l' ihl =>
              intro h; simp only [List.map_cons, List.foldr_cons]
              rcases List.mem_cons.mp h with rfl | h'
              · exact Finset.subset_union_left
              · exact (ihl h').trans Finset.subset_union_right
          exact (hfold rest hx).trans Finset.subset_union_right
        exact Finset.disjoint_of_subset_right hsub hdisj_all
  -- 将 seg.reverse 代入 hdown
  have hrev_nil : seg.reverse = [] → o0.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩ := by
    intro h; have hs : seg = [] := List.reverse_eq_nil_iff.mp h
    rw [hs] at hlast; simpa using hlast
  have hrev_0 : ∀ h : 0 < seg.reverse.length, (seg.reverse[0]'h).2.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩ := by
    intro h
    have hne : seg ≠ [] := by intro hs; rw [hs] at h; simp at h
    have hget : seg.reverse[0]'h = seg.getLast hne := by
      simp [List.getElem_reverse, List.getLast_eq_getElem]
    rw [hget]
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simpa using hlast
  have hrev_in : ∀ b ∈ seg.reverse, b.1.v = b.2.u := fun b hb => hin b (List.mem_reverse.mp hb)
  have hrev_next : ∀ k (h : k + 1 < seg.reverse.length),
      (seg.reverse[k]'(by omega)).1.u = (seg.reverse[k + 1]'h).2.v := by
    intro k hk
    have hlen : seg.reverse.length = seg.length := List.length_reverse
    rw [List.getElem_reverse, List.getElem_reverse]
    have h1 := hnext (seg.length - 1 - (k + 1)) (by omega)
    have hidx : seg.length - 1 - (k + 1) + 1 = seg.length - 1 - k := by omega
    simpa [hidx] using h1.symm
  have hrev_last : (seg.reverse.getLast?.map (fun b => b.1.u)).getD ⟨P.C.N, LS.N_mem_KeyNodes⟩ = o0.v := by
    cases seg with
    | nil => simpa using hlast.symm
    | cons a t =>
      have hne : (a :: t).reverse ≠ [] := by simp
      rw [List.getLast?_eq_some_getLast hne]
      have hgl : (a :: t).reverse.getLast hne = a := by simp
      rw [hgl]
      exact hhead (by simp)
  obtain ⟨hp_sk, hp_dec, hp_no, hp_gE, hp_disj0, hp_pw⟩ :=
    hdown seg.reverse ⟨P.C.N, LS.N_mem_KeyNodes⟩ hrev_nil hrev_0 hrev_in hrev_next hrev_last
  have hfold_rev : ∀ (f : LS.Exc k₀ × LS.LPath k₀ → Finset ℕ) (l : List (LS.Exc k₀ × LS.LPath k₀)),
      (l.reverse.map f).foldr (· ∪ ·) ∅ = (l.map f).foldr (· ∪ ·) ∅ := by
    intro f l
    have hmem : ∀ (l' : List (LS.Exc k₀ × LS.LPath k₀)) x,
        x ∈ (l'.map f).foldr (· ∪ ·) ∅ ↔ ∃ b ∈ l', x ∈ f b := by
      intro l' x; induction l' with
      | nil => simp only [List.map_nil, List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false]
      | cons a t ihl =>
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons, ihl, exists_eq_or_imp]
    ext x; rw [hmem, hmem]; simp only [List.mem_reverse]
  have hl_p : (stitchDown (seg.reverse.map (fun b => (b.2.w, b.1.w))) o0.w).getLast? = some 0 :=
    ((P.mem_SkelWalks_iff le_rfl).mp hp_sk).2.1
  refine ⟨by rwa [P.Skel_eq_SkelWalks_zero le_rfl], hp_dec, ?_, ?_,
    fun b hb => hp_disj0 b (List.mem_reverse.mpr hb), ?_⟩
  · change P.passNonOrdF (stitchDown _ _) = _
    rw [hp_no, hfold_rev (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w) seg]
  · change P.passG (stitchDown _ _) = _
    rw [← P.passGEdge_eq_passG_of_last_zero hl_p, hp_gE, hfold_rev (fun b => P.passGEdge b.2.w) seg]
  · rw [← List.pairwise_reverse]
    exact hp_pw.imp (fun h => h.symm)

/-- 由拼接路径构造 `Term` 并证 `termDecomp` 精确还原 `(o0, seg, shT)`。 -/
lemma termDecomp_of_stitchUp (o0 : LS.LPath k₀) (seg : List (LS.Exc k₀ × LS.LPath k₀))
    (S_hi : Finset {g : ℕ // g ∈ LS.ShortOrdG})
    (hsrc : o0.u = ⟨0, LS.zero_mem_KeyNodes⟩)
    (hhead : ∀ h : 0 < seg.length, (seg[0]'h).1.u = o0.v)
    (hin : ∀ b ∈ seg, b.1.v = b.2.u)
    (hnext : ∀ k (h : k + 1 < seg.length), (seg[k]'(by omega)).2.v = (seg[k + 1]'h).1.u)
    (hlast : (seg.getLast?.map (fun b => b.2.v)).getD o0.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩)
    (hShi_hi : ∀ g ∈ S_hi, g.1 ∉ P.Iset k₀)
    (hShi_pass : ∀ g ∈ S_hi, g.1 ∈ P.passG (LS.stitchUp k₀ o0 seg)) :
    let p := LS.stitchUp k₀ o0 seg
    let S_all := o0.S ∪ (seg.map (fun b => b.2.S)).foldr (· ∪ ·) ∅ ∪ S_hi
    ∃ (hp : p ∈ P.Skel P.C.N) (hSp : ∀ g ∈ S_all, g.1 ∈ P.passG p),
      let π : LS.Term := ⟨(⟨p, hp⟩, S_all), hSp⟩
      LS.termDecomp k₀ π = (o0, seg, S_hi.val.map LS.shPair) := by
  classical
  obtain ⟨hp, hdec, -, hpassG, hdisj0, hpw⟩ := LS.stitchUp_spec k₀ o0 seg hsrc hhead hin hnext hlast
  set p := LS.stitchUp k₀ o0 seg
  set S_all := o0.S ∪ (seg.map (fun b => b.2.S)).foldr (· ∪ ·) ∅ ∪ S_hi
  have hmem_fold : ∀ (l : List (LS.Exc k₀ × LS.LPath k₀)) (g : {g // g ∈ LS.ShortOrdG}),
      g ∈ (l.map (fun b => b.2.S)).foldr (· ∪ ·) ∅ ↔ ∃ b ∈ l, g ∈ b.2.S := by
    intro l g; induction l with
    | nil => simp only [List.map_nil, List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false]
    | cons a t ihl =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons, ihl, exists_eq_or_imp]
  have hmem_foldG : ∀ (l : List (LS.Exc k₀ × LS.LPath k₀)) (x : ℕ),
      x ∈ (l.map (fun b => P.passGEdge b.2.w)).foldr (· ∪ ·) ∅ ↔ ∃ b ∈ l, x ∈ P.passGEdge b.2.w := by
    intro l x; induction l with
    | nil => simp only [List.map_nil, List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false]
    | cons a t ihl =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons, ihl, exists_eq_or_imp]
  have hSp : ∀ g ∈ S_all, g.1 ∈ P.passG p := by
    intro g hg
    rcases Finset.mem_union.mp hg with hlo | hhi
    · rw [hpassG]
      rcases Finset.mem_union.mp hlo with h0 | hseg
      · exact Finset.mem_union_left _ (o0.2.2.2.2 g h0).1
      · obtain ⟨b, hb, hgb⟩ := (hmem_fold seg g).mp hseg
        exact Finset.mem_union_right _ ((hmem_foldG seg g.1).mpr ⟨b, hb, (b.2.2.2.2.2 g hgb).1⟩)
    · exact hShi_pass g hhi
  refine ⟨hp, hSp, ?_⟩
  let π : LS.Term := ⟨(⟨p, hp⟩, S_all), hSp⟩
  have hSlo_eq : S_all.filter (fun g => g.1 ∈ P.Iset k₀) =
      o0.S ∪ (seg.map (fun b => b.2.S)).foldr (· ∪ ·) ∅ := by
    ext g; simp only [S_all, Finset.mem_filter, Finset.mem_union, hmem_fold]
    constructor
    · rintro ⟨(h0 | ⟨b, hb, hgb⟩) | hhi, hgI⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, hb, hgb⟩
      · exact absurd hgI (hShi_hi g hhi)
    · rintro (h0 | ⟨b, hb, hgb⟩)
      · exact ⟨Or.inl (Or.inl h0), (o0.2.2.2.2 g h0).2⟩
      · exact ⟨Or.inl (Or.inr ⟨b, hb, hgb⟩), (b.2.2.2.2.2 g hgb).2⟩
  have hShi_eq : S_all.filter (fun g => g.1 ∉ P.Iset k₀) = S_hi := by
    ext g; simp only [S_all, Finset.mem_filter, Finset.mem_union, hmem_fold]
    constructor
    · rintro ⟨(h0 | ⟨b, hb, hgb⟩) | hhi, hgI⟩
      · exact absurd (o0.2.2.2.2 g h0).2 hgI
      · exact absurd (b.2.2.2.2.2 g hgb).2 hgI
      · exact hhi
    · intro hhi; exact ⟨Or.inr hhi, hShi_hi g hhi⟩
  -- 展开 termDecomp π 并用 ext_walk 验证各分量
  unfold termDecomp
  dsimp only
  set hsp := LS.decompDown_spec k₀ p.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ p le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact hp) P.not_inner_N OnLFull.top
  set segs' := hsp.choose
  set o0' := hsp.choose_spec.choose
  have hmap' : segs'.map (fun b => (b.1.w, b.2.w)) = seg.reverse.map (fun b => (b.2.w, b.1.w)) :=
    hsp.choose_spec.choose_spec.1.trans (congrArg Prod.fst hdec)
  have ho0w' : o0'.w = o0.w := hsp.choose_spec.choose_spec.2.1.trans (congrArg Prod.snd hdec)
  have hfilt0 : (S_all.filter (fun g => g.1 ∈ P.Iset k₀)).filter (fun g => g.1 ∈ P.passGEdge o0'.w) = o0.S := by
    rw [hSlo_eq, ho0w']
    ext g; simp only [Finset.mem_filter, Finset.mem_union, hmem_fold]
    constructor
    · rintro ⟨h0 | ⟨b, hb, hgb⟩, hgE⟩
      · exact h0
      · exfalso
        exact Finset.disjoint_left.mp (hdisj0 b hb) (b.2.2.2.2.2 g hgb).1 hgE
    · intro h0; exact ⟨Or.inl h0, (o0.2.2.2.2 g h0).1⟩
  have hlp0_eq : o0'.withShort LS k₀ (S_all.filter (fun g => g.1 ∈ P.Iset k₀))
      (fun g hg => (Finset.mem_filter.mp hg).2) = o0 :=
    LPath.ext_walk ho0w' hfilt0
  have hseg_eq : (segs'.map (fun b => (b.2, b.1.withShort LS k₀ (S_all.filter (fun g => g.1 ∈ P.Iset k₀))
      (fun g hg => (Finset.mem_filter.mp hg).2)))).reverse = seg := by
    have hlen : segs'.length = seg.length := by
      have := congrArg List.length hmap'; simp at this; exact this
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    rw [List.getElem_reverse, List.getElem_map]
    simp only [List.length_map, hlen]
    have hget := congrArg (fun l => l[seg.length - 1 - k]?) hmap'
    have hidx : seg.length - 1 - k < segs'.length := by omega
    have hidx2 : seg.length - 1 - k < seg.reverse.length := by simp; omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx2,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
    have hrev_k : seg.reverse[seg.length - 1 - k]'hidx2 = seg[k]'hk2 := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [hrev_k] at hget
    apply Prod.ext
    · exact Exc.ext_walk hget.2
    · apply LPath.ext_walk (show ((segs'[seg.length - 1 - k]'hidx).1.withShort LS k₀
          (S_all.filter (fun g => g.1 ∈ P.Iset k₀)) (fun g hg => (Finset.mem_filter.mp hg).2)).w =
          (seg[k]'hk2).2.w from hget.1)
      change (S_all.filter (fun g => g.1 ∈ P.Iset k₀)).filter
        (fun g => g.1 ∈ P.passGEdge (segs'[seg.length - 1 - k]'hidx).1.w) = (seg[k]'hk2).2.S
      rw [hSlo_eq, hget.1]
      ext g; simp only [Finset.mem_filter, Finset.mem_union, hmem_fold]
      constructor
      · rintro ⟨h0 | ⟨b, hb, hgb⟩, hgE⟩
        · exfalso
          exact Finset.disjoint_left.mp (hdisj0 (seg[k]'hk2) (List.getElem_mem hk2)) hgE (o0.2.2.2.2 g h0).1
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          by_cases hjk : j = k
          · subst hjk; exact hgb
          · exfalso
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · exact Finset.disjoint_left.mp
                (List.pairwise_iff_getElem.mp hpw j k hj hk2 hlt) ((seg[j]'hj).2.2.2.2.2 g hgb).1 hgE
            · exact Finset.disjoint_left.mp
                (List.pairwise_iff_getElem.mp hpw k j hk2 hj hgt) hgE ((seg[j]'hj).2.2.2.2.2 g hgb).1
      · intro hgS
        exact ⟨Or.inr ⟨seg[k]'hk2, List.getElem_mem hk2, hgS⟩, ((seg[k]'hk2).2.2.2.2.2 g hgS).1⟩
  refine Prod.ext hlp0_eq (Prod.ext hseg_eq ?_)
  change (S_all.filter (fun g => g.1 ∉ P.Iset k₀)).val.map LS.shPair = _
  rw [hShi_eq]

/-- 高端短串普通门必经性：若 `o, o' : LPath k₀` 同端点且 `g ∈ ShortOrdG \ Iset k₀` 被 `o` 经过，则 `g` 也被 `o'` 经过。 -/
lemma high_ShortOrdG_preserved {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    {g : {g : ℕ // g ∈ LS.ShortOrdG}} (hhi : g.1 ∉ P.Iset (LS.endOf (i0 - 1)))
    {o o' : LS.LPath (LS.endOf (i0 - 1))} (hu : o'.u = o.u) (hv : o'.v = o.v)
    (hg : g.1 ∈ P.passGEdge o.w) : g.1 ∈ P.passGEdge o'.w := by
  obtain ⟨hqN, hqg, hqNL, hqOrd⟩ := LS.shIdx_spec g
  have hgOrd : P.OrdG g.1 := ⟨LS.shIdx g, hqN, hqg, hqOrd⟩
  -- 1. o'.u ≤ sp g ∧ topOf g ≤ o'.v
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  have htop_dl : P.topOf g.1 ∈ o.w.dropLast := (Finset.mem_filter.mp hg).2
  have htop_le : P.topOf g.1 ≤ o'.v.1 := by
    rw [hv]; exact P.IsSkelChain_head_ge hc hh _ (List.dropLast_subset _ htop_dl)
  have hsp_ge : o'.u.1 ≤ P.C.sp g.1 := by
    rw [hu]
    -- topOf g ∈ o.w.dropLast 故其后继 sp g 在 o.w 中
    have hsp_in : P.C.sp g.1 ∈ o.w := by
      have hgo : ∀ w, P.IsSkelChain w → P.topOf g.1 ∈ w.dropLast → P.C.sp g.1 ∈ w := by
        intro w; induction w with
        | nil => intro _ hm; simp at hm
        | cons a t ih =>
          intro hc' hm
          cases t with
          | nil => simp at hm
          | cons b t' =>
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hm
            rcases hm with rfl | hm'
            · have hT : P.IsTop (P.topOf g.1) := ⟨g.1, hgOrd, rfl⟩
              have hb : b = P.C.sp g.1 := by
                have := hc'.1.2.2; simp [hT, P.segOf_top hgOrd] at this; exact this
              rw [hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hc'.2 hm')
      exact hgo o.w hc htop_dl
    exact P.IsSkelChain_last_le hc hl _ hsp_in
  -- 2. wOf g > Ai i0 且 wOf g > 22
  have hend : LS.endOf (i0 - 1) = LS.aIdx i0 := by unfold endOf; rw [if_neg (by omega)]; congr 1; omega
  have hge_a : LS.aIdx i0 ≤ LS.shIdx g := by
    by_contra hlt; push Not at hlt
    exact hhi ((LS.sh_mem_Iset_iff g (LS.endOf_le_nF (by omega))).mpr (by omega))
  have hge_b : LS.bIdx i0 ≤ LS.shIdx g := by
    by_contra hlt; push Not at hlt
    exact ((LS.mem_NonLong).mp hqNL).2 i0 hi01 hi0r ⟨hge_a, hlt⟩
  have hmk_lt_q : LS.bIdx i0 - 1 < LS.shIdx g := by
    have := LS.haIdx_lt_bIdx i0 hi01 hi0r; omega
  have hl_ge : P.C.l 10 (LS.mkGate i0) ≤ P.C.l 10 g.1 := by
    rw [← hqg]; exact P.gate_l_mono hmk_lt_q.le hqN
  have h2w_mk := LS.two_mul_wOf_mkGate hi01 hi0r
  have hBi0 := LS.two_pow_Gstar_mul_Ai_le_Bi hi01 hi0r
  have hG16 : 16 ≤ LS.Gstar := le_trans LS.sixteen_le_F (by
    rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_mono (Nat.zero_le 20))
  have h216 : 2 ^ 16 ≤ 2 ^ LS.Gstar := Nat.pow_le_pow_right (by norm_num) hG16
  have hAi_pos := LS.hAi_pos i0 hi01 (by omega)
  have hw_gt_Ai : LS.Ai i0 < P.wOf g.1 ∧ 22 < P.wOf g.1 := by
    have h1 : P.wOf (LS.mkGate i0) ≤ P.C.l 10 (LS.mkGate i0) + 1 := by
      unfold wOf; have := P.OrdG_eps (LS.mkGate_OrdG hi01 hi0r); omega
    have h2 : P.C.l 10 g.1 ≤ P.wOf g.1 := by
      unfold wOf; have := P.OrdG_eps hgOrd; omega
    constructor <;> nlinarith only [h2w_mk, hBi0, h216, hAi_pos, hl_ge, h1, h2]
  -- 3. 若 g ∉ passGEdge o'.w，由 jump_over_ord_walk 得 x ∈ passNonOrdF o'.w ⊆ Iset k₀ 跨过 g，矛盾
  by_contra hnot
  obtain ⟨hh', hl', hc'⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o'.v.2)).mp o'.hw
  obtain ⟨x, hx, hxt, hxs⟩ := P.jump_over_ord_walk hgOrd hw_gt_Ai.2 o'.w hc' o'.v.1 o'.u.1
    hh' hl' o'.2.1 hsp_ge htop_le hnot
  have hxI : x ∈ P.Iset (LS.aIdx i0) := hend ▸ o'.2.2.2.1 hx
  obtain ⟨q', hq'R, rfl⟩ := Finset.mem_image.mp hxI
  have ha_nF : LS.aIdx i0 < P.C.nF 10 := ((P.mem_Starts).mp (LS.haIdx_mem i0 hi01 hi0r)).1
  have hl_x : P.C.l 10 (P.gate q') ≤ LS.Ai i0 := by
    have h1 := P.gate_l_mono (Finset.mem_range.mp hq'R).le ha_nF
    have h2 : P.C.l 10 (P.gate (LS.aIdx i0)) ≤ LS.Ai i0 := by
      rw [LS.hAi_eq i0 hi01 hi0r]; unfold wexp; have := P.epsv_le_two (P.gate (LS.aIdx i0)); omega
    exact le_trans h1 h2
  have hl_ge_w : P.wOf g.1 ≤ P.C.l 10 (P.gate q') := by
    have h1 := P.w_eq_h hgOrd
    have h2 := P.C.h_mono 10 hxt.le
    have h3 := P.C.h_mono 10 hxs
    unfold Chain.l; omega
  omega

end Decomp


end Setting.LongStr

end Scholz
