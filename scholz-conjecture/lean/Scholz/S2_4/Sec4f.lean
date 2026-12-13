module

public import Scholz.S2_4.Sec4e
public import Scholz.S5_8.Sec52b
public import Scholz.S5_8.Eq18Data
public import Scholz.S5_8.Vec18
public import Scholz.S5_8.Sec53b
public import Scholz.S5_8.Sec7d

@[expose] public section

/-!
# 第 4.2 节与第 5 节桥接：构造 `TruncData`、坐标与 `Vec18Out`、低高端分界 `i0`

* `BigWalk`、`NonBigG`、`Special`：大父脊柱及非纯倍增特殊节点，`|NonBigG| ≤ nB 10`，
  `|Special| ≤ 2^{304} K`。
* `passNonOrdF`、`wt_xI`、`Yi_eq_sum_wt`：恢复前 `k` 个 F 门后的骨架路径加权展开。
* `specH`、`height_telescope`：骨架路径上的精确层高伸缩恒等式。
* `LongStr.toTruncData`：从 `LongStr` 构造 `S58.TruncData`，满足 `(15)`、`pass_later` 及
  `TransferBounds (LS.Rs 3)`。
* `LongStr.exists_Sec5Out`：构造坐标 `C : Coords T.val (LS.Rs 3)`、`(17)`、`Vec18Out`、
  低高端分界 `i0`（证 `2 ≤ i0`）、`Low T C i0`、无常数项列的 `ColHyp C i0 i` 及列数界。
-/

namespace Scholz

open Finset

/-! ## 基础辅助引理 -/

lemma four_mul_expo_lt_c (x : PLab × LLab) : 4 * (alpha x.1 + beta x.2) < c := by
  have hT : 16 ≤ T := by
    rw [T_def]
    exact le_trans sixteen_le_D0 (D0_le_D (D0 + 20))
  have hm := one_le_m
  have h1 : alpha x.1 < T ^ (2 * m) :=
    Nat.pow_lt_pow_right (by omega) (by have := pIdx_le x.1; omega)
  have h2 : beta x.2 ≤ T ^ (2 * m) := beta_le x.2
  have h3 : 8 * T ^ (2 * m) < T ^ (2 * m + 1) := by
    rw [pow_succ, mul_comm (T ^ (2 * m)) T]
    exact Nat.mul_lt_mul_of_pos_right (show 8 < T by omega) (Nat.pow_pos (show 0 < T by omega))
  rw [c]
  omega

lemma two_le_pow9 {x : ℕ} (hx : 16 ≤ x) : 2 ≤ x ^ 9 :=
  le_trans (by omega) (Nat.le_self_pow (by norm_num) x)

lemma three_le_pow9 {x : ℕ} (hx : 16 ≤ x) : 3 ≤ x ^ 9 :=
  le_trans (by omega) (Nat.le_self_pow (by norm_num) x)

lemma two_pow_300_mul_K_lt_IncPairs : 2 ^ 300 * K < IncPairs.card := by
  have hq : 4 ≤ q := four_le_q
  have hq320 : 2 ^ 320 < q := by
    have hKpos : 0 < K := by
      unfold K m v; positivity
    -- 由 2^320 * K < q^10 与更简单的直接界 q > 2^(C^2) > 2^320
    have hC : 322 < C := by
      rw [C_def]
      calc 322 < 2 ^ 9 := by norm_num
        _ ≤ 2 ^ (10 ^ 6) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h1 : 320 < C ^ 2 := by nlinarith only [hC]
    exact lt_trans (Nat.pow_lt_pow_right (by norm_num) h1) q_gt
  have hK_le : K ≤ 3 * m := by
    unfold K m
    have hv1 : v * (q ^ 2 - 1) ≤ v * q ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hv2 : v * q ≤ v * q ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hq])
    omega
  have hm_pos : 0 < m := one_le_m
  have h3 : 2 ^ 300 * 3 < q := by
    have h4 : 2 ^ 300 * 3 < 2 ^ 320 := by
      have : 2 ^ 320 = 2 ^ 300 * 2 ^ 20 := by rw [← pow_add]
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.two_pow_pos _)
    exact lt_trans h4 hq320
  rw [card_IncPairs]
  have hq3 : q ≤ (q + 1) * q ^ 2 := by nlinarith only [hq]
  calc 2 ^ 300 * K ≤ 2 ^ 300 * (3 * m) := Nat.mul_le_mul_left _ hK_le
    _ = (2 ^ 300 * 3) * m := by ring
    _ < q * m := Nat.mul_lt_mul_of_pos_right h3 hm_pos
    _ = m * q := mul_comm _ _
    _ ≤ m * ((q + 1) * q ^ 2) := Nat.mul_le_mul_left _ hq3

lemma prod_one_add_pow2_neg (A : ℕ) (hA : 0 < A) (L : ℕ) :
    ∏ s ∈ Finset.range L, (1 + (2 : ℝ) ^ (-((2 ^ s * A : ℕ) : ℝ))) =
      (1 - (2 : ℝ) ^ (-((2 ^ L * A : ℕ) : ℝ))) / (1 - (2 : ℝ) ^ (-(A : ℝ))) := by
  have hden : (1 : ℝ) - (2 : ℝ) ^ (-(A : ℝ)) ≠ 0 := by
    have hlt : (2 : ℝ) ^ (-(A : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
        linarith)
    linarith
  induction L with
  | zero =>
    simp only [Finset.prod_range_zero, pow_zero, one_mul, div_self hden]
  | succ L ih =>
    rw [Finset.prod_range_succ, ih]
    rw [div_mul_eq_mul_div]
    congr 1
    have hsq : (2 : ℝ) ^ (-((2 ^ L * A : ℕ) : ℝ)) * (2 : ℝ) ^ (-((2 ^ L * A : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-((2 ^ (L + 1) * A : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      rw [pow_succ]
      ring
    linarith [hsq]

namespace Setting

open Chain

variable (P : Setting)

/-! ## 一、大父脊柱 `BigWalk`、漏掉的 G 门 `NonBigG` 与特殊节点集 `Special` -/

/-- 从 `u` 沿大父走到 `0` 的节点列表。 -/
def bigWalkList (u : ℕ) : List ℕ :=
  if h : 0 < u ∧ u ≤ P.C.N then
    have : P.C.bp u < u := P.C.bp_lt u h.1 h.2
    u :: bigWalkList (P.C.bp u)
  else [u]
termination_by u

lemma mem_bigWalkList_self (u : ℕ) : u ∈ P.bigWalkList u := by
  rw [bigWalkList]
  split_ifs <;> simp

lemma zero_mem_bigWalkList : ∀ u, u ≤ P.C.N → 0 ∈ P.bigWalkList u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    rw [bigWalkList]
    by_cases h0 : u = 0
    · subst h0; simp
    · have hcond : 0 < u ∧ u ≤ P.C.N := ⟨Nat.pos_of_ne_zero h0, huN⟩
      rw [dif_pos hcond]
      have hlt := P.C.bp_lt u hcond.1 hcond.2
      exact List.mem_cons_of_mem _ (ih _ hlt (by omega))

lemma bigWalkList_le : ∀ u, u ≤ P.C.N → ∀ v ∈ P.bigWalkList u, v ≤ P.C.N := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN v hv
    rw [bigWalkList] at hv
    by_cases h0 : 0 < u ∧ u ≤ P.C.N
    · rw [dif_pos h0] at hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact huN
      · have hlt := P.C.bp_lt u h0.1 h0.2
        exact ih _ hlt (by omega) v hv'
    · rw [dif_neg h0] at hv
      rcases List.mem_singleton.mp hv with rfl
      exact huN

lemma bp_mem_bigWalkList : ∀ u, u ≤ P.C.N → ∀ v ∈ P.bigWalkList u, 0 < v →
    P.C.bp v ∈ P.bigWalkList u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN v hv hv0
    rw [bigWalkList] at hv ⊢
    by_cases h0 : 0 < u ∧ u ≤ P.C.N
    · rw [dif_pos h0] at hv ⊢
      have hlt := P.C.bp_lt u h0.1 h0.2
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact List.mem_cons_of_mem _ (P.mem_bigWalkList_self _)
      · exact List.mem_cons_of_mem _ (ih _ hlt (by omega) v hv' hv0)
    · rw [dif_neg h0] at hv
      rcases List.mem_singleton.mp hv with rfl
      omega

/-- 大父脊柱节点集。 -/
def BigWalk : Finset ℕ := (P.bigWalkList P.C.N).toFinset

lemma N_mem_BigWalk : P.C.N ∈ P.BigWalk :=
  List.mem_toFinset.mpr (P.mem_bigWalkList_self P.C.N)

lemma zero_mem_BigWalk : 0 ∈ P.BigWalk :=
  List.mem_toFinset.mpr (P.zero_mem_bigWalkList P.C.N le_rfl)

lemma BigWalk_le {v : ℕ} (hv : v ∈ P.BigWalk) : v ≤ P.C.N :=
  P.bigWalkList_le P.C.N le_rfl v (List.mem_toFinset.mp hv)

lemma bp_mem_BigWalk {v : ℕ} (hv : v ∈ P.BigWalk) (hv0 : 0 < v) : P.C.bp v ∈ P.BigWalk :=
  List.mem_toFinset.mpr (P.bp_mem_bigWalkList P.C.N le_rfl v (List.mem_toFinset.mp hv) hv0)

/-- `Gset 10` 上的层高单射。 -/
lemma h_G_inj {g1 g2 : ℕ} (h1 : g1 ∈ P.C.Gset 10) (h2 : g2 ∈ P.C.Gset 10)
    (heq : P.C.h 10 g1 = P.C.h 10 g2) : g1 = g2 := by
  rcases lt_trichotomy g1 g2 with hlt | rfl | hgt
  · have hm := P.C.h_mono 10 (show g1 ≤ g2 - 1 by omega)
    have hg := P.C.h_of_mem_G h2
    omega
  · rfl
  · have hm := P.C.h_mono 10 (show g2 ≤ g1 - 1 by omega)
    have hg := P.C.h_of_mem_G h1
    omega

open Classical in
/-- 大父脊柱未经过的 G 门。 -/
noncomputable def NonBigG : Finset ℕ := P.C.Gset 10 \ P.BigWalk

lemma card_NonBigG_le : P.NonBigG.card ≤ P.C.nB 10 := by
  classical
  have hex : ∀ g ∈ P.NonBigG, ∃ u ∈ P.C.Bset 10, P.C.h 10 u = P.C.h 10 g := by
    intro g hg
    obtain ⟨hgG, hgNB⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨⟨hg0, hgN⟩, -, -⟩ := (P.C.mem_Gset).mp hgG
    have hk_pos : 1 ≤ P.C.h 10 g := by
      have := P.C.h_of_mem_G hgG; omega
    let S := P.BigWalk.filter (fun u => P.C.h 10 g ≤ P.C.h 10 u)
    have hSne : S.Nonempty := ⟨P.C.N, Finset.mem_filter.mpr ⟨P.N_mem_BigWalk, P.C.h_mono 10 hgN⟩⟩
    set u := S.min' hSne with hu_def
    have huS : u ∈ S := Finset.min'_mem S hSne
    obtain ⟨huBW, hu_ge⟩ := Finset.mem_filter.mp huS
    have huN : u ≤ P.C.N := P.BigWalk_le huBW
    have hu0 : 0 < u := by
      by_contra h0
      have hu_eq : u = 0 := by omega
      rw [hu_eq, P.C.h_zero] at hu_ge; omega
    have hbpBW : P.C.bp u ∈ P.BigWalk := P.bp_mem_BigWalk huBW hu0
    have hbp_lt : P.C.bp u < u := P.C.bp_lt u hu0 huN
    have hbp_not : P.C.bp u ∉ S := fun hm => by
      have := Finset.min'_le S _ hm; omega
    have hbp_lt_h : P.C.h 10 (P.C.bp u) < P.C.h 10 g := by
      by_contra hge; push Not at hge
      exact hbp_not (Finset.mem_filter.mpr ⟨hbpBW, hge⟩)
    have hstep := P.C.bp_layer_le 10 hu0 huN
    have hu_h : P.C.h 10 u = P.C.h 10 g := by omega
    refine ⟨u, ?_, hu_h⟩
    rcases P.mem_F_or_B_or_G (by omega) huN with hF | hB | hG
    · exfalso
      have := P.C.F_bp_layer (by norm_num : 1 ≤ 10) hF
      omega
    · exact hB
    · exfalso
      have heq := P.h_G_inj hG hgG hu_h
      rw [heq] at huBW
      exact hgNB huBW
  choose f hf using hex
  have hinj : Set.InjOn (fun g => if h : g ∈ P.NonBigG then f g h else 0) (P.NonBigG : Set ℕ) := by
    intro g1 hg1 g2 hg2 heq
    have h1 : g1 ∈ P.NonBigG := Finset.mem_coe.mp hg1
    have h2 : g2 ∈ P.NonBigG := Finset.mem_coe.mp hg2
    simp only [h1, h2, ↓reduceDIte] at heq
    have hh1 := (hf g1 h1).2
    have hh2 := (hf g2 h2).2
    rw [heq] at hh1
    exact P.h_G_inj (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 (hh1.symm.trans hh2)
  have hcard := Finset.card_le_card_of_injOn (fun g => if h : g ∈ P.NonBigG then f g h else 0)
    (fun g hg => by
      have hg' : g ∈ P.NonBigG := Finset.mem_coe.mp hg
      simp only [hg', ↓reduceDIte]
      exact Finset.mem_coe.mpr (hf g hg').1) hinj
  exact hcard

open Classical in
/-- 特殊节点集：分叉点、非普通 F 门、B 门、大父脊柱漏掉的 G 门。 -/
noncomputable def Special : Finset ℕ :=
  P.BranchSet ∪ P.NonOrdF ∪ P.C.Bset 10 ∪ P.NonBigG

lemma card_Special_le : P.Special.card ≤ 2 ^ 304 * P.K := by
  classical
  have h1 := P.card_BranchSet_le
  have h2 := P.card_NonOrdF_le
  have h3 : P.C.nB 10 ≤ 2 ^ 12 * P.K := by
    have h := P.nB_le' 10 le_rfl
    have hK := P.hK
    have hnat : P.C.nB 10 ≤ 2 ^ 6 * (P.K + 10 + 20) := by exact_mod_cast h
    omega
  have h4 := P.card_NonBigG_le
  have hKpos : 0 < P.K := lt_of_lt_of_le (by positivity) P.hK
  have hu : P.Special.card ≤ P.BranchSet.card + P.NonOrdF.card + P.C.nB 10 + P.NonBigG.card := by
    unfold Special Chain.nB
    have := Finset.card_union_le (P.BranchSet ∪ P.NonOrdF ∪ P.C.Bset 10) P.NonBigG
    have := Finset.card_union_le (P.BranchSet ∪ P.NonOrdF) (P.C.Bset 10)
    have := Finset.card_union_le P.BranchSet P.NonOrdF
    omega
  have hmul : ∀ a b, 2 ^ (a + b) * P.K = 2 ^ b * (2 ^ a * P.K) := fun a b => by rw [pow_add]; ring
  have h12 : 2 ^ 12 * P.K ≤ 2 ^ 300 * P.K :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num : 12 ≤ 300))
  have h302 : 2 ^ 302 * P.K = 4 * (2 ^ 300 * P.K) := by
    simpa [show (300 + 2 : ℕ) = 302 by norm_num] using hmul 300 2
  have h304 : 2 ^ 304 * P.K = 16 * (2 ^ 300 * P.K) := by
    simpa [show (300 + 4 : ℕ) = 304 by norm_num] using hmul 300 4
  omega

lemma F_bp_ne_sp {u : ℕ} (hF : u ∈ P.C.Fset 10) : P.C.bp u ≠ P.C.sp u := by
  obtain ⟨⟨h0, hN⟩, hg⟩ := (P.C.mem_Fset).mp hF
  have hge := (P.C.g_ge_iff h0 hN).mp hg
  have hsv := P.C.sv_pos h0 hN
  intro heq
  have hval : P.C.bv u = P.C.sv u := by unfold Chain.bv Chain.sv; rw [heq]
  have h2 : 2 ≤ 2 ^ 10 := by norm_num
  nlinarith only [hge, hsv, hval, h2]

lemma nonSpec_step {u : ℕ} (h0 : 0 < u) (hN : u ≤ P.C.N) (hI : ¬ P.Inner u) (hT : ¬ P.IsTop u)
    (hns : u ∉ P.Special) : u ∈ P.C.Gset 10 ∧ P.C.bp u = P.C.sp u := by
  have hnBr : u ∉ P.BranchSet := fun h => hns (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hnNO : u ∉ P.NonOrdF := fun h => hns (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hnB : u ∉ P.C.Bset 10 := fun h => hns (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hbp_eq : P.C.bp u = P.C.sp u := by
    by_contra hne
    exact hnBr ((P.mem_BranchSet).mpr ⟨by omega, hN, hI, hT, hne⟩)
  refine ⟨?_, hbp_eq⟩
  rcases P.mem_F_or_B_or_G (by omega) hN with hF | hB | hG
  · exfalso; exact P.F_bp_ne_sp hF hbp_eq
  · exact absurd hB hnB
  · exact hG

/-! ## 二、骨架路径的良构性、`wt_xI` 与精确层高伸缩 -/

open Classical in
/-- 骨架路径上选取的非普通 F 小槽集合。 -/
noncomputable def passNonOrdF : List ℕ → Finset ℕ
  | a :: b :: t =>
      (if ¬ P.IsTop a ∧ a ∈ P.NonOrdF ∧ b = P.C.sp a then {a} else ∅) ∪ passNonOrdF (b :: t)
  | _ => ∅

open Classical in
lemma passNonOrdF_cons_of_mem {u v : ℕ} {q : List ℕ} (hq : q ∈ P.Skel v) :
    P.passNonOrdF (u :: q) =
      (if ¬ P.IsTop u ∧ u ∈ P.NonOrdF ∧ v = P.C.sp u then {u} else ∅) ∪ P.passNonOrdF q := by
  obtain ⟨t, rfl⟩ := P.Skel_head v q hq
  rfl

lemma not_ord_of_F_not_top_not_inner {u : ℕ} (hF : u ∈ P.C.Fset 10) (hI : ¬ P.Inner u)
    (hT : ¬ P.IsTop u) : u ∈ P.NonOrdF := by
  refine (P.mem_NonOrdF).mpr ⟨hF, fun ho => ?_⟩
  rcases P.OrdG_eps ho with he | he
  · apply hI
    refine ⟨u, ho, P.sp_lt_g ho, ?_⟩
    simp [topOf, he]
  · apply hT
    refine ⟨u, ho, ?_⟩
    simp [topOf, he]

/-- `P.xI k` 下单条骨架路径的权重公式。 -/
theorem wt_xI (k : ℕ) : ∀ u, u ≤ P.C.N → ¬ P.Inner u → ∀ p ∈ P.Skel u,
    P.wt (P.xI k) p =
      if P.passNonOrdF p ⊆ P.Iset k then
        2 ^ P.dbl p *
          (∏ g ∈ P.passG p ∩ P.Iset k, (2 ^ P.wOf g + 1)) *
          (∏ g ∈ P.passG p \ P.Iset k, 2 ^ P.wOf g)
      else 0 := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      have hpass : P.passG [0] = ∅ := by
        unfold passG; rw [Finset.filter_eq_empty_iff]
        intro g hg
        have hg' := (P.mem_OrdGates).mp hg
        have := P.top_ge hg'; have := P.sp_lt_g hg'
        simp; omega
      simp [wt, passNonOrdF, dbl, hpass]
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hlt := P.segOf_lt ht
      obtain ⟨hg, htop⟩ := P.segOf_spec ht
      have hnot : P.segOf u ∉ P.passG q := by
        unfold passG; rw [Finset.mem_filter, htop]
        rintro ⟨-, hm⟩
        obtain ⟨t, rfl, hlt'⟩ := P.Skel_lt _ q hq
        rcases List.mem_cons.mp hm with h | h
        · omega
        · have := hlt' u h; omega
      have hpass : P.passG (u :: q) = insert (P.segOf u) (P.passG q) := by
        ext g; unfold passG
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hgm, h | h⟩
          · left; rw [← htop] at h; exact P.top_inj ((P.mem_OrdGates).mp hgm) hg h
          · right; exact ⟨hgm, h⟩
        · rintro (rfl | ⟨hgm, h⟩)
          · exact ⟨(P.mem_OrdGates).mpr hg, Or.inl htop⟩
          · exact ⟨hgm, Or.inr h⟩
      rw [P.wt_cons_of_mem hq, P.dbl_cons_of_mem hq, P.passNonOrdF_cons_of_mem hq,
        ih _ hlt (by omega) (P.not_inner_sp hg) q hq]
      simp only [ht, not_true_eq_false, false_and, ↓reduceIte, Finset.empty_union, zero_add,
        stepW, hpass]
      by_cases hsub : P.passNonOrdF q ⊆ P.Iset k
      · rw [if_pos hsub, if_pos hsub]
        by_cases hmem : P.segOf u ∈ P.Iset k
        · have hx1 : P.xI k (P.segOf u) = 1 := by simp [xI, ind, hmem]
          have h1 : insert (P.segOf u) (P.passG q) ∩ P.Iset k =
              insert (P.segOf u) (P.passG q ∩ P.Iset k) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxk⟩
              · left; rfl
              · right; exact ⟨hx, hxk⟩
            · rintro (rfl | ⟨hx, hxk⟩)
              · exact ⟨Or.inl rfl, hmem⟩
              · exact ⟨Or.inr hx, hxk⟩
          have h2 : insert (P.segOf u) (P.passG q) \ P.Iset k = P.passG q \ P.Iset k := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxk⟩
              · exact absurd hmem hxk
              · exact ⟨hx, hxk⟩
            · rintro ⟨hx, hxk⟩; exact ⟨Or.inr hx, hxk⟩
          rw [hx1, h1, h2, Finset.prod_insert (by simp [hnot])]
          ring
        · have hx0 : P.xI k (P.segOf u) = 0 := by simp [xI, ind, hmem]
          have h1 : insert (P.segOf u) (P.passG q) ∩ P.Iset k = P.passG q ∩ P.Iset k := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxk⟩
              · exact absurd hxk hmem
              · exact ⟨hx, hxk⟩
            · rintro ⟨hx, hxk⟩; exact ⟨Or.inr hx, hxk⟩
          have h2 : insert (P.segOf u) (P.passG q) \ P.Iset k =
              insert (P.segOf u) (P.passG q \ P.Iset k) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxk⟩
              · left; rfl
              · right; exact ⟨hx, hxk⟩
            · rintro (rfl | ⟨hx, hxk⟩)
              · exact ⟨Or.inl rfl, hmem⟩
              · exact ⟨Or.inr hx, hxk⟩
          rw [hx0, Nat.add_zero, h1, h2, Finset.prod_insert (by simp [hnot])]
          ring
      · rw [if_neg hsub, if_neg hsub, mul_zero]
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      rw [P.Skel_norm h0 ht huN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hpass : P.passG (u :: q) = P.passG q := by
        ext g; unfold passG
        simp only [Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hgm, h | h⟩
          · exact absurd ⟨g, (P.mem_OrdGates).mp hgm, h⟩ ht
          · exact ⟨hgm, h⟩
        · rintro ⟨hgm, h⟩; exact ⟨hgm, Or.inr h⟩
      rcases Finset.mem_union.mp hq with hq' | hq'
      · -- 大父步
        have hlt := P.C.bp_lt u hu0 huN
        rw [P.wt_cons_of_mem hq', P.dbl_cons_of_mem hq', P.passNonOrdF_cons_of_mem hq',
          ih _ hlt (by omega) hIb q hq', hpass]
        unfold stepW Chain.edge Chain.wsp
        rw [if_neg ht, if_pos rfl]
        by_cases hbs : P.C.sp u = P.C.bp u
        · have hnF : u ∉ P.C.Fset 10 := fun hF => P.F_bp_ne_sp hF hbs.symm
          have hnNO : u ∉ P.NonOrdF := fun h => hnF ((P.mem_NonOrdF).mp h).1
          simp only [ht, not_false_eq_true, hnNO, false_and, ↓reduceIte, Finset.empty_union,
            hbs, hnF, true_and]
          by_cases hsub : P.passNonOrdF q ⊆ P.Iset k
          · simp only [hsub, ↓reduceIte, pow_add]; ring
          · simp only [hsub, ↓reduceIte, mul_zero]
        · have hne' : P.C.bp u ≠ P.C.sp u := Ne.symm hbs
          simp only [ht, not_false_eq_true, hne', and_false, ↓reduceIte, Finset.empty_union,
            hbs, zero_add]
          by_cases hsub : P.passNonOrdF q ⊆ P.Iset k
          · simp only [hsub, ↓reduceIte]; ring
          · simp only [hsub, ↓reduceIte, mul_zero]
      · -- 小父步
        have hlt := P.C.sp_lt hu0 huN
        rw [P.wt_cons_of_mem hq', P.dbl_cons_of_mem hq', P.passNonOrdF_cons_of_mem hq',
          ih _ hlt (by omega) hIs q hq', hpass]
        unfold stepW Chain.edge Chain.wsp
        rw [if_neg ht]
        by_cases hF : u ∈ P.C.Fset 10
        · have hne := P.F_bp_ne_sp hF
          have hNO : u ∈ P.NonOrdF := P.not_ord_of_F_not_top_not_inner hF hI ht
          simp only [ht, not_false_eq_true, hNO, true_and, hne, false_and, ↓reduceIte,
            zero_add, hF, zero_add, Finset.singleton_union]
          by_cases huI : u ∈ P.Iset k
          · have hx1 : P.xI k u = 1 := by simp [xI, ind, huI]
            have hiff : insert u (P.passNonOrdF q) ⊆ P.Iset k ↔ P.passNonOrdF q ⊆ P.Iset k := by
              rw [Finset.insert_subset_iff]; exact ⟨fun h => h.2, fun h => ⟨huI, h⟩⟩
            by_cases hsub : P.passNonOrdF q ⊆ P.Iset k
            · have hsub' : insert u (P.passNonOrdF q) ⊆ P.Iset k := hiff.mpr hsub
              simp only [hx1, hsub, hsub', ↓reduceIte, mul_one, one_mul, zero_add]
            · have hsub' : ¬ insert u (P.passNonOrdF q) ⊆ P.Iset k := fun h => hsub (hiff.mp h)
              simp only [hx1, hsub, hsub', ↓reduceIte, mul_zero]
          · have hx0 : P.xI k u = 0 := by simp [xI, ind, huI]
            have hns : ¬ insert u (P.passNonOrdF q) ⊆ P.Iset k := by
              rw [Finset.insert_subset_iff]; exact fun h => huI h.1
            simp only [hx0, hns, ↓reduceIte, mul_zero, zero_mul, zero_add]
        · have hnNO : u ∉ P.NonOrdF := fun h => hF ((P.mem_NonOrdF).mp h).1
          simp only [ht, not_false_eq_true, hnNO, and_false, true_and, and_true, ↓reduceIte, hF]
          rw [Finset.empty_union]
          by_cases hbs : P.C.bp u = P.C.sp u
          · by_cases hsub : P.passNonOrdF q ⊆ P.Iset k
            · simp only [hbs, hsub, ↓reduceIte, pow_add]; ring
            · simp only [hbs, hsub, ↓reduceIte, mul_zero]
          · by_cases hsub : P.passNonOrdF q ⊆ P.Iset k
            · simp only [hbs, hsub, ↓reduceIte, zero_add]; ring
            · simp only [hbs, hsub, ↓reduceIte, mul_zero]

/-- `Yi k` 等于压缩图上骨架路径加权和。 -/
theorem Yi_eq_sum_wt {k : ℕ} (hk : k ≤ P.C.nF 10) :
    P.Yi k = ∑ p ∈ P.Skel P.C.N, P.wt (P.xI k) p := by
  classical
  rw [← P.skel_sum (P.xI k) P.C.N le_rfl P.not_inner_N]
  have hW := P.C.sum_weighted (P.C.Fset 10) (fun x hx => ((P.C.mem_Fset).mp hx).1.1)
    (P.xI k) P.C.N le_rfl
  rw [Chain.Φle_Fset_N] at hW
  rw [← hW]
  have hprod : ∀ S : Finset ℕ, ∏ i ∈ S, P.xI k i = if S ⊆ P.Iset k then 1 else 0 := by
    intro S
    by_cases hS : S ⊆ P.Iset k
    · rw [if_pos hS]
      apply Finset.prod_eq_one
      intro i hi; simp [xI, ind, hS hi]
    · rw [if_neg hS]
      obtain ⟨i, hiS, hiI⟩ := Finset.not_subset.mp hS
      exact Finset.prod_eq_zero hiS (by simp [xI, ind, hiI])
  simp_rw [hprod, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : (P.C.Fset 10).powerset.filter (fun S => S ⊆ P.Iset k) = (P.Iset k).powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (P.Iset_sub k hk), h⟩⟩
  rw [hfilt]
  rfl

open Classical in
/-- 特殊步的层高贡献和。 -/
noncomputable def specH : List ℕ → ℤ
  | a :: b :: t =>
      (if ¬ P.IsTop a ∧ a ∈ P.Special then
        ((P.C.h 10 a : ℤ) - P.C.h 10 b - (if P.C.bp a = b ∧ P.C.sp a = b then 1 else 0))
       else 0) + specH (b :: t)
  | _ => 0

open Classical in
lemma specH_cons_of_mem {u v : ℕ} {q : List ℕ} (hq : q ∈ P.Skel v) :
    P.specH (u :: q) =
      (if ¬ P.IsTop u ∧ u ∈ P.Special then
        ((P.C.h 10 u : ℤ) - P.C.h 10 v - (if P.C.bp u = v ∧ P.C.sp u = v then 1 else 0))
       else 0) + P.specH q := by
  obtain ⟨t, rfl⟩ := P.Skel_head v q hq
  rfl

/-- 骨架路径上的精确层高伸缩恒等式。 -/
theorem height_telescope : ∀ u, u ≤ P.C.N → ¬ P.Inner u → ∀ p ∈ P.Skel u,
    (P.C.h 10 u : ℤ) = (P.dbl p : ℤ) + (∑ g ∈ P.passG p, (P.wOf g : ℤ)) + P.specH p := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      have hpass : P.passG [0] = ∅ := by
        unfold passG; rw [Finset.filter_eq_empty_iff]
        intro g hg
        have hg' := (P.mem_OrdGates).mp hg
        have := P.top_ge hg'; have := P.sp_lt_g hg'
        simp; omega
      simp [Chain.h_zero, dbl, hpass, specH]
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hlt := P.segOf_lt ht
      obtain ⟨hg, htop⟩ := P.segOf_spec ht
      have hnot : P.segOf u ∉ P.passG q := by
        unfold passG; rw [Finset.mem_filter, htop]
        rintro ⟨-, hm⟩
        obtain ⟨t, rfl, hlt'⟩ := P.Skel_lt _ q hq
        rcases List.mem_cons.mp hm with h | h
        · omega
        · have := hlt' u h; omega
      have hpass : P.passG (u :: q) = insert (P.segOf u) (P.passG q) := by
        ext g; unfold passG
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hgm, h | h⟩
          · left; rw [← htop] at h; exact P.top_inj ((P.mem_OrdGates).mp hgm) hg h
          · right; exact ⟨hgm, h⟩
        · rintro (rfl | ⟨hgm, h⟩)
          · exact ⟨(P.mem_OrdGates).mpr hg, Or.inl htop⟩
          · exact ⟨hgm, Or.inr h⟩
      rw [P.dbl_cons_of_mem hq, P.specH_cons_of_mem hq, hpass, Finset.sum_insert hnot]
      simp only [ht, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      have hih := ih _ hlt (by omega) (P.not_inner_sp hg) q hq
      have hw := P.w_eq_h hg
      rw [htop] at hw
      have hm : P.C.h 10 (P.C.sp (P.segOf u)) ≤ P.C.h 10 u := P.C.h_mono 10 hlt.le
      have hwZ : (P.wOf (P.segOf u) : ℤ) = (P.C.h 10 u : ℤ) - P.C.h 10 (P.C.sp (P.segOf u)) := by
        omega
      linarith only [hih, hwZ]
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      rw [P.Skel_norm h0 ht huN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hpass : P.passG (u :: q) = P.passG q := by
        ext g; unfold passG
        simp only [Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ⟨hgm, h | h⟩
          · exact absurd ⟨g, (P.mem_OrdGates).mp hgm, h⟩ ht
          · exact ⟨hgm, h⟩
        · rintro ⟨hgm, h⟩; exact ⟨hgm, Or.inr h⟩
      have hstep : ∀ v, v = P.C.bp u ∨ v = P.C.sp u → v < u → ¬ P.Inner v → q ∈ P.Skel v →
          (P.C.h 10 u : ℤ) = (P.dbl (u :: q) : ℤ) + (∑ g ∈ P.passG (u :: q), (P.wOf g : ℤ)) +
            P.specH (u :: q) := by
        intro v hv hlt hIv hqv
        rw [P.dbl_cons_of_mem hqv, P.specH_cons_of_mem hqv, hpass]
        have hih := ih v hlt (by omega) hIv q hqv
        by_cases hsp : u ∈ P.Special
        · simp only [ht, not_false_eq_true, true_and, hsp, ↓reduceIte]
          by_cases hdbl : P.C.bp u = v ∧ P.C.sp u = v
          · simp only [hdbl, and_self, ↓reduceIte]; push_cast; linarith only [hih]
          · simp only [hdbl, ↓reduceIte]; push_cast; linarith only [hih]
        · obtain ⟨hG, hbp_sp⟩ := P.nonSpec_step hu0 huN hI ht hsp
          have hv_eq : v = P.C.bp u := by rcases hv with rfl | rfl <;> [rfl; exact hbp_sp.symm]
          have hdbl : P.C.bp u = v ∧ P.C.sp u = v := ⟨hv_eq.symm, hbp_sp ▸ hv_eq.symm⟩
          have hlay : (P.C.h 10 v : ℤ) + 1 = P.C.h 10 u := by
            exact_mod_cast (by rw [hv_eq]; exact P.C.G_bp_layer hG)
          simp only [ht, not_false_eq_true, true_and, hsp, ↓reduceIte, hdbl, and_self, zero_add]
          push_cast; linarith only [hih, hlay]
      rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hstep (P.C.bp u) (Or.inl rfl) (P.C.bp_lt u hu0 huN) hIb hq'
      · exact hstep (P.C.sp u) (Or.inr rfl) (P.C.sp_lt hu0 huN) hIs hq'

/-- 骨架路径上跳跃跨过普通段必然由非普通 F 门的小槽实现。 -/
lemma jump_over_ord_mem_passNonOrdF {g : ℕ} (hg : P.OrdG g) (hw_big : 22 < P.wOf g) :
    ∀ u, u ≤ P.C.N → ¬ P.Inner u → P.topOf g ≤ u →
    ∀ p ∈ P.Skel u, g ∉ P.passG p →
      ∃ x ∈ P.passNonOrdF p, P.topOf g < x ∧ P.C.sp x ≤ P.C.sp g := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI hge p hp hnotg
    have hsp_lt : P.C.sp g < g := P.sp_lt_g hg
    have htop_ge := P.top_ge hg
    have hu0 : u ≠ 0 := by omega
    have hu_gt : P.topOf g < u := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exfalso
        obtain ⟨t, rfl⟩ := P.Skel_head _ p hp
        exact hnotg (Finset.mem_filter.mpr ⟨(P.mem_OrdGates).mpr hg, List.mem_cons_self⟩)
      · exact hlt
    by_cases ht : P.IsTop u
    · rw [P.Skel_top hu0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hg', htop'⟩ := P.segOf_spec ht
      have hlt_u := P.segOf_lt ht
      have hgt_g : g < P.segOf u := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt'
        · rw [heq] at htop'; omega
        · have := P.seg_disjoint hg' hg hlt'
          have := P.top_ge hg'; have := P.sp_lt_g hg; omega
      have htop_le : P.topOf g ≤ P.C.sp (P.segOf u) := P.seg_disjoint hg hg' hgt_g
      have hnotg' : g ∉ P.passG q := fun hm => by
        apply hnotg
        obtain ⟨hgM, hmem⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hgM, List.mem_cons_of_mem _ hmem⟩
      obtain ⟨x, hx, h1, h2⟩ := ih _ hlt_u (by omega) (P.not_inner_sp hg') htop_le q hq hnotg'
      refine ⟨x, ?_, h1, h2⟩
      rw [P.passNonOrdF_cons_of_mem hq]
      exact Finset.mem_union_right _ hx
    · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu_pos huN hI ht
      rw [P.Skel_norm hu0 ht huN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hnotg' : g ∉ P.passG q := fun hm => by
        apply hnotg
        obtain ⟨hgM, hmem⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hgM, List.mem_cons_of_mem _ hmem⟩
      have hstep : ∀ v, (v = P.C.bp u ∨ v = P.C.sp u) → v < u → ¬ P.Inner v → q ∈ P.Skel v →
          ∃ x ∈ P.passNonOrdF (u :: q), P.topOf g < x ∧ P.C.sp x ≤ P.C.sp g := by
        intro v hv hlt_u hIv hqv
        by_cases hv_ge : P.topOf g ≤ v
        · obtain ⟨x, hx, h1, h2⟩ := ih v hlt_u (by omega) hIv hv_ge q hqv hnotg'
          refine ⟨x, ?_, h1, h2⟩
          rw [P.passNonOrdF_cons_of_mem hqv]
          exact Finset.mem_union_right _ hx
        · push Not at hv_ge
          have hv_le : v ≤ P.C.sp g := by
            by_contra hgt; push Not at hgt
            exact hIv ⟨g, hg, hgt, hv_ge⟩
          have hspan : P.wOf g ≤ P.C.h 10 u - P.C.h 10 v := by
            have h1 := P.w_eq_h hg
            have h2 := P.C.h_mono 10 hu_gt.le
            have h3 := P.C.h_mono 10 hv_le
            omega
          have hne_bp : v ≠ P.C.bp u := by
            intro hbp
            have := P.C.bp_layer_le 10 hu_pos huN
            rw [← hbp] at this; omega
          have hv_sp : v = P.C.sp u := by rcases hv with h | h; exact absurd h hne_bp; exact h
          have hF : u ∈ P.C.Fset 10 := by
            rcases P.mem_F_or_B_or_G (by omega) huN with hF | hB | hG
            · exact hF
            · exfalso
              have := P.C.B_sp_layer hB
              rw [← hv_sp] at this; omega
            · exfalso
              have := P.C.G_sp_layer hG
              rw [← hv_sp] at this; omega
          have hNO := P.not_ord_of_F_not_top_not_inner hF hI ht
          refine ⟨u, ?_, hu_gt, hv_sp ▸ hv_le⟩
          rw [P.passNonOrdF_cons_of_mem hqv]
          simp [ht, hNO, hv_sp]
      rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hstep (P.C.bp u) (Or.inl rfl) (P.C.bp_lt u hu_pos huN) hIb hq'
      · exact hstep (P.C.sp u) (Or.inr rfl) (P.C.sp_lt hu_pos huN) hIs hq'

/-! ## 三、从 `LongStr` 构造 `TruncData` -/

namespace LongStr

variable {P : Setting} (LS : P.LongStr)

/-- 转移 `i` 的终点恢复下标（`0 ≤ i ≤ r`）。 -/
noncomputable def endOf (i : ℕ) : ℕ := if i = LS.r then P.C.nF 10 else LS.aIdx (i + 1)

lemma endOf_le_nF {i : ℕ} (hi : i ≤ LS.r) : LS.endOf i ≤ P.C.nF 10 := by
  unfold endOf
  split_ifs with h
  · exact le_rfl
  · exact le_of_lt ((P.mem_Starts).mp (LS.haIdx_mem (i + 1) (by omega) (by omega))).1

lemma bIdx_le_endOf {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) : LS.bIdx i ≤ LS.endOf i := by
  unfold endOf
  split_ifs with h
  · rw [h]; exact LS.hbIdx_le_nF LS.r LS.hr_pos le_rfl
  · exact LS.hbIdx_le_next i hi1 (by omega)

lemma Rval_endOf {i : ℕ} (hi : i ≤ LS.r) : P.Rval (LS.endOf i) = (1 / 2 : ℝ) ^ (LS.Ai (i + 1)) := by
  unfold endOf
  split_ifs with h
  · rw [h, LS.hAi_top]; exact P.Rval_nF
  · exact LS.hRval_a (i + 1) (by omega) (by omega)

open Classical in
/-- 非长串的 F 位置。 -/
noncomputable def NonLong : Finset ℕ :=
  (Finset.range (P.C.nF 10)).filter
    (fun p => ∀ i, 1 ≤ i → i ≤ LS.r → ¬ (LS.aIdx i ≤ p ∧ p < LS.bIdx i))

lemma card_NonLong_lt : LS.NonLong.card < LS.F ^ 2 := LS.hnonlong_card

lemma mem_NonLong {p : ℕ} :
    p ∈ LS.NonLong ↔
      p < P.C.nF 10 ∧ ∀ i, 1 ≤ i → i ≤ LS.r → ¬ (LS.aIdx i ≤ p ∧ p < LS.bIdx i) := by
  simp only [NonLong, Finset.mem_filter, Finset.mem_range]

open Classical in
/-- 短串普通位置。 -/
noncomputable def ShortOrdPos : Finset ℕ := LS.NonLong.filter P.Ord

open Classical in
/-- 短串普通门集合。 -/
noncomputable def ShortOrdG : Finset ℕ := LS.ShortOrdPos.image P.gate

open Classical in
lemma card_ShortOrdG_lt : LS.ShortOrdG.card < LS.F ^ 2 :=
  lt_of_le_of_lt (le_trans Finset.card_image_le (Finset.card_filter_le _ _)) LS.card_NonLong_lt

lemma ShortOrdG_sub_OrdGates : LS.ShortOrdG ⊆ P.OrdGates := by
  classical
  intro g hg
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨hqNL, hqOrd⟩ := Finset.mem_filter.mp hq
  have hqN : q < P.C.nF 10 := ((LS.mem_NonLong).mp hqNL).1
  exact (P.mem_OrdGates).mpr ⟨q, hqN, rfl, hqOrd⟩

open Classical in
/-- 满足不切割长串且 `Rval k = (1/2)^U` 的全部整数截断下标 `k ≤ nF 10`。 -/
noncomputable def GoodTr : Finset ℕ :=
  (Finset.range (P.C.nF 10 + 1)).filter (fun k =>
    (∀ i, 1 ≤ i → i ≤ LS.r → k ≤ LS.aIdx i ∨ LS.bIdx i ≤ k) ∧
    (∃ U : ℕ, P.Rval k = (1 / 2 : ℝ) ^ U))

lemma mem_GoodTr {k : ℕ} :
    k ∈ LS.GoodTr ↔
      k ≤ P.C.nF 10 ∧
      (∀ i, 1 ≤ i → i ≤ LS.r → k ≤ LS.aIdx i ∨ LS.bIdx i ≤ k) ∧
      (∃ U : ℕ, P.Rval k = (1 / 2 : ℝ) ^ U) := by
  classical
  simp only [GoodTr, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

lemma card_GoodTr_lt : LS.GoodTr.card < 2 * LS.F ^ 2 := by
  classical
  have hsub : LS.GoodTr ⊆ LS.NonLong ∪ {P.C.nF 10} ∪ (Finset.Icc 1 LS.r).image LS.aIdx := by
    intro k hk
    obtain ⟨hkN, hno, -⟩ := (LS.mem_GoodTr).mp hk
    rcases eq_or_lt_of_le hkN with rfl | hlt
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    · by_cases ha : ∃ i, 1 ≤ i ∧ i ≤ LS.r ∧ k = LS.aIdx i
      · obtain ⟨i, hi1, hir, rfl⟩ := ha
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hir⟩, rfl⟩)
      · push Not at ha
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        refine (LS.mem_NonLong).mpr ⟨hlt, fun i hi1 hir ⟨h1, h2⟩ => ?_⟩
        rcases hno i hi1 hir with hle | hge
        · exact ha i hi1 hir (by omega)
        · omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (LS.NonLong ∪ {P.C.nF 10}) ((Finset.Icc 1 LS.r).image LS.aIdx)
  have h3 := Finset.card_union_le LS.NonLong {P.C.nF 10}
  rw [Finset.card_singleton] at h3
  have h4 : ((Finset.Icc 1 LS.r).image LS.aIdx).card ≤ LS.r := by
    calc _ ≤ (Finset.Icc 1 LS.r).card := Finset.card_image_le
      _ = LS.r := by simp
  have hNL := LS.card_NonLong_lt
  have hr : LS.r < LS.F := LS.hr_lt
  have hF16 := LS.sixteen_le_F
  nlinarith only [h1, h2, h3, h4, hNL, hr, hF16]

open Classical in
/-- 截断下标对应的整数宽度 `U`。 -/
noncomputable def trU (LS : P.LongStr) (k : ℕ) : ℕ :=
  if h : ∃ U : ℕ, P.Rval k = (1 / 2 : ℝ) ^ U then h.choose else 0

lemma Rval_trU {k : ℕ} (hk : k ∈ LS.GoodTr) : P.Rval k = (1 / 2 : ℝ) ^ (LS.trU k) := by
  classical
  have hex := ((LS.mem_GoodTr).mp hk).2.2
  simp only [trU, hex, ↓reduceDIte]
  exact hex.choose_spec

lemma trU_eq_of_Rval {k U : ℕ} (h : P.Rval k = (1 / 2 : ℝ) ^ U) : LS.trU k = U := by
  classical
  have hex : ∃ U' : ℕ, P.Rval k = (1 / 2 : ℝ) ^ U' := ⟨U, h⟩
  have hspec : P.Rval k = (1 / 2 : ℝ) ^ (LS.trU k) := by
    simp only [trU, hex, ↓reduceDIte]; exact hex.choose_spec
  have heq : (1 / 2 : ℝ) ^ (LS.trU k) = (1 / 2 : ℝ) ^ U := hspec.symm.trans h
  have hle1 := half_pow_le_iff.mp (le_of_eq heq)
  have hle2 := half_pow_le_iff.mp (le_of_eq heq.symm)
  omega

/-- 截断下标 `k` 所在的列（已完全恢复的长串个数）。 -/
def colOf (k : ℕ) : ℕ := ((Finset.Icc 1 LS.r).filter (fun j => LS.bIdx j ≤ k)).card

lemma colOf_le (k : ℕ) : LS.colOf k ≤ LS.r := by
  unfold colOf
  calc _ ≤ (Finset.Icc 1 LS.r).card := Finset.card_filter_le _ _
    _ = LS.r := by simp

lemma bIdx_le_iff_le_colOf {k j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    LS.bIdx j ≤ k ↔ j ≤ LS.colOf k := by
  have hb_mono : ∀ i i', 1 ≤ i → i ≤ i' → i' ≤ LS.r → LS.bIdx i ≤ LS.bIdx i' := by
    intro i i' hi1 hii' hi'r
    rcases eq_or_lt_of_le hii' with rfl | hlt
    · exact le_rfl
    · have h1 := LS.hbIdx_le_next i hi1 (by omega)
      have h2 : LS.aIdx (i + 1) ≤ LS.aIdx i' := by
        rcases eq_or_lt_of_le (show i + 1 ≤ i' by omega) with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (LS.haIdx_strict (i + 1) i' (by omega) hlt' hi'r)
      have h3 := P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem i' (by omega) hi'r)).1
      rw [← LS.hbIdx_eq i' (by omega) hi'r] at h3
      omega
  have hfilt : (Finset.Icc 1 LS.r).filter (fun i => LS.bIdx i ≤ k) =
      Finset.Icc 1 (LS.colOf k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hiI, hib⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hiI
      have hsub : Finset.Icc 1 i ⊆ (Finset.Icc 1 LS.r).filter (fun t => LS.bIdx t ≤ k) := by
        intro t ht
        obtain ⟨ht1, hti⟩ := Finset.mem_Icc.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, by omega⟩,
          le_trans (hb_mono t i ht1 hti hir) hib⟩
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      exact Finset.mem_Icc.mpr ⟨hi1, hcard⟩
    · simp [colOf]
  constructor
  · intro hbk
    have hmem : j ∈ (Finset.Icc 1 LS.r).filter (fun i => LS.bIdx i ≤ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjr⟩, hbk⟩
    rw [hfilt] at hmem
    exact (Finset.mem_Icc.mp hmem).2
  · intro hjc
    have hmem : j ∈ Finset.Icc 1 (LS.colOf k) := Finset.mem_Icc.mpr ⟨hj1, hjc⟩
    rw [← hfilt] at hmem
    exact (Finset.mem_filter.mp hmem).2

lemma colOf_bounds {k : ℕ} (hno : ∀ i, 1 ≤ i → i ≤ LS.r → k ≤ LS.aIdx i ∨ LS.bIdx i ≤ k)
    (hkN : k ≤ P.C.nF 10) :
    (1 ≤ LS.colOf k → LS.bIdx (LS.colOf k) ≤ k) ∧ k ≤ LS.endOf (LS.colOf k) := by
  have hc_le := LS.colOf_le k
  constructor
  · intro hc1
    exact (LS.bIdx_le_iff_le_colOf hc1 hc_le).mpr le_rfl
  · unfold endOf
    split_ifs with h
    · exact hkN
    · have hc1 : LS.colOf k + 1 ≤ LS.r := by omega
      have hnot : ¬ LS.bIdx (LS.colOf k + 1) ≤ k := by
        rw [LS.bIdx_le_iff_le_colOf (by omega) hc1]; omega
      rcases hno (LS.colOf k + 1) (by omega) hc1 with hle | hge
      · exact hle
      · exact absurd hge hnot

open Classical in
/-- 关键压缩图节点集合（涵盖全部特殊步及其父、标记端点、短串端点与 `0, N`）。 -/
noncomputable def KeyNodes : Finset ℕ :=
  {0, P.C.N} ∪
  P.Special ∪ P.Special.image P.C.bp ∪ P.Special.image P.C.sp ∪
  (Finset.Icc 1 LS.r).image (fun i => P.C.sp (P.gate (LS.bIdx i - 1))) ∪
  (Finset.Icc 1 LS.r).image (fun i => P.topOf (P.gate (LS.bIdx i - 1))) ∪
  LS.ShortOrdG.image P.C.sp ∪ LS.ShortOrdG.image P.topOf

lemma Special_sub_KeyNodes : P.Special ⊆ LS.KeyNodes := by
  intro x hx
  unfold KeyNodes
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hx))))))

lemma bp_mem_KeyNodes {x : ℕ} (hx : x ∈ P.Special) : P.C.bp x ∈ LS.KeyNodes := by
  unfold KeyNodes
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hx))))))

lemma sp_mem_KeyNodes {x : ℕ} (hx : x ∈ P.Special) : P.C.sp x ∈ LS.KeyNodes := by
  unfold KeyNodes
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))))

lemma zero_mem_KeyNodes : 0 ∈ LS.KeyNodes := by
  unfold KeyNodes
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp)))))))

lemma N_mem_KeyNodes : P.C.N ∈ LS.KeyNodes := by
  unfold KeyNodes
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp)))))))

lemma card_Special_lt_F (hK : P.K = Scholz.K) : 4 * P.Special.card < LS.F := by
  have h1 := P.card_Special_le
  have hKpos : 0 < P.K := lt_of_lt_of_le (by positivity) P.hK
  have h4 : 4 * (2 ^ 304 * P.K) ≤ 2 ^ 320 * P.K := by
    have hmul : 4 * (2 ^ 304 * P.K) = 2 ^ 306 * P.K := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← mul_assoc, ← pow_add]
    rw [hmul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num : 306 ≤ 320))
  have hlt : 2 ^ 320 * P.K < Scholz.D0 := by
    rw [hK]
    have hq10 := two_pow_320_mul_K_lt_q10
    have hd : Scholz.q ^ 10 < Scholz.D0 := by
      rw [Scholz.D0_def]
      exact lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
    exact lt_trans hq10 hd
  exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left 4 h1) h4) (lt_of_lt_of_le hlt LS.D0_le_F)

lemma card_KeyNodes_lt (hK : P.K = Scholz.K) : LS.KeyNodes.card < 4 * LS.F ^ 2 := by
  classical
  have hSp := LS.card_Special_lt_F hK
  have hr : LS.r < LS.F := LS.hr_lt
  have hSh := LS.card_ShortOrdG_lt
  have hF16 := LS.sixteen_le_F
  have hle : LS.KeyNodes.card ≤
      2 + 3 * P.Special.card + 2 * LS.r + 2 * LS.ShortOrdG.card := by
    unfold KeyNodes
    have h01 : ({0, P.C.N} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hbp : (P.Special.image P.C.bp).card ≤ P.Special.card := Finset.card_image_le
    have hsp : (P.Special.image P.C.sp).card ≤ P.Special.card := Finset.card_image_le
    have hm1 : ((Finset.Icc 1 LS.r).image (fun i => P.C.sp (P.gate (LS.bIdx i - 1)))).card ≤ LS.r := by
      calc _ ≤ (Finset.Icc 1 LS.r).card := Finset.card_image_le
        _ = LS.r := by simp
    have hm2 : ((Finset.Icc 1 LS.r).image (fun i => P.topOf (P.gate (LS.bIdx i - 1)))).card ≤ LS.r := by
      calc _ ≤ (Finset.Icc 1 LS.r).card := Finset.card_image_le
        _ = LS.r := by simp
    have hs1 : (LS.ShortOrdG.image P.C.sp).card ≤ LS.ShortOrdG.card := Finset.card_image_le
    have hs2 : (LS.ShortOrdG.image P.topOf).card ≤ LS.ShortOrdG.card := Finset.card_image_le
    have u1 := Finset.card_union_le ({0, P.C.N} ∪ P.Special ∪ P.Special.image P.C.bp ∪
      P.Special.image P.C.sp ∪ (Finset.Icc 1 LS.r).image (fun i => P.C.sp (P.gate (LS.bIdx i - 1))) ∪
      (Finset.Icc 1 LS.r).image (fun i => P.topOf (P.gate (LS.bIdx i - 1))) ∪
      LS.ShortOrdG.image P.C.sp) (LS.ShortOrdG.image P.topOf)
    have u2 := Finset.card_union_le ({0, P.C.N} ∪ P.Special ∪ P.Special.image P.C.bp ∪
      P.Special.image P.C.sp ∪ (Finset.Icc 1 LS.r).image (fun i => P.C.sp (P.gate (LS.bIdx i - 1))) ∪
      (Finset.Icc 1 LS.r).image (fun i => P.topOf (P.gate (LS.bIdx i - 1)))) (LS.ShortOrdG.image P.C.sp)
    have u3 := Finset.card_union_le ({0, P.C.N} ∪ P.Special ∪ P.Special.image P.C.bp ∪
      P.Special.image P.C.sp ∪ (Finset.Icc 1 LS.r).image (fun i => P.C.sp (P.gate (LS.bIdx i - 1))))
      ((Finset.Icc 1 LS.r).image (fun i => P.topOf (P.gate (LS.bIdx i - 1))))
    have u4 := Finset.card_union_le ({0, P.C.N} ∪ P.Special ∪ P.Special.image P.C.bp ∪
      P.Special.image P.C.sp) ((Finset.Icc 1 LS.r).image (fun i => P.C.sp (P.gate (LS.bIdx i - 1))))
    have u5 := Finset.card_union_le ({0, P.C.N} ∪ P.Special ∪ P.Special.image P.C.bp)
      (P.Special.image P.C.sp)
    have u6 := Finset.card_union_le ({0, P.C.N} ∪ P.Special) (P.Special.image P.C.bp)
    have u7 := Finset.card_union_le ({0, P.C.N} : Finset ℕ) P.Special
    omega
  nlinarith only [hle, hSp, hr, hSh, hF16]

/-- 第一份形式空间的符号类型。 -/
inductive Sym : Type
  | symA (i : Fin (LS.r + 1))
  | symB (i : Fin LS.r)
  | symU (k : {k // k ∈ LS.GoodTr})
  | symH (x : {x // x ∈ LS.KeyNodes})
  | symW (g : {g // g ∈ LS.ShortOrdG})
  | symNH
  deriving DecidableEq

/-- `Sym` 的等价到标准有限和，用于 `Fintype` 与基数计算。 -/
def symEquiv :
    LS.Sym ≃
      (Fin (LS.r + 1) ⊕ Fin LS.r) ⊕
      ({k // k ∈ LS.GoodTr} ⊕ {x // x ∈ LS.KeyNodes}) ⊕
      ({g // g ∈ LS.ShortOrdG} ⊕ Unit) where
  toFun
    | .symA i => Sum.inl (Sum.inl i)
    | .symB i => Sum.inl (Sum.inr i)
    | .symU k => Sum.inr (Sum.inl (Sum.inl k))
    | .symH x => Sum.inr (Sum.inl (Sum.inr x))
    | .symW g => Sum.inr (Sum.inr (Sum.inl g))
    | .symNH => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (Sum.inl i) => .symA i
    | Sum.inl (Sum.inr i) => .symB i
    | Sum.inr (Sum.inl (Sum.inl k)) => .symU k
    | Sum.inr (Sum.inl (Sum.inr x)) => .symH x
    | Sum.inr (Sum.inr (Sum.inl g)) => .symW g
    | Sum.inr (Sum.inr (Sum.inr ())) => .symNH
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (a | b) | (c | d) | (e | ⟨⟩) <;> rfl

noncomputable instance : Fintype LS.Sym := Fintype.ofEquiv _ LS.symEquiv.symm

lemma card_Option_Sym_lt (hK : P.K = Scholz.K) : Fintype.card (Option LS.Sym) < LS.F ^ 3 := by
  have h1 : Fintype.card LS.Sym =
      (LS.r + 1) + LS.r + LS.GoodTr.card + LS.KeyNodes.card + LS.ShortOrdG.card + 1 := by
    rw [Fintype.card_congr LS.symEquiv]
    simp [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    ring
  have hopt : Fintype.card (Option LS.Sym) = Fintype.card LS.Sym + 1 := Fintype.card_option
  have hr : LS.r < LS.F := LS.hr_lt
  have hGT := LS.card_GoodTr_lt
  have hKN := LS.card_KeyNodes_lt hK
  have hSh := LS.card_ShortOrdG_lt
  have hF16 := LS.sixteen_le_F
  have hF3 : 16 * LS.F ^ 2 ≤ LS.F ^ 3 := by
    rw [show LS.F ^ 3 = LS.F * LS.F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
  nlinarith only [h1, hopt, hr, hGT, hKN, hSh, hF16, hF3]

/-- 符号的实际整数取值。 -/
noncomputable def symVal : LS.Sym → ℤ
  | .symA i => (LS.Ai (i.1 + 1) : ℤ)
  | .symB i => (LS.Bi (i.1 + 1) : ℤ)
  | .symU k => (LS.trU k.1 : ℤ)
  | .symH x => (P.C.h 10 x.1 : ℤ)
  | .symW g => (P.wOf g.1 : ℤ)
  | .symNH => (P.n : ℤ) - (P.C.H 10 : ℤ)

/-- `A i` 的形式符号（`1 ≤ i ≤ r + 1`）。 -/
def ASym (i : ℕ) : LS.Sym :=
  if h : 1 ≤ i ∧ i ≤ LS.r + 1 then .symA ⟨i - 1, by omega⟩ else .symNH

/-- `B i` 的形式符号（`1 ≤ i ≤ r`）。 -/
def BSym (i : ℕ) : LS.Sym :=
  if h : 1 ≤ i ∧ i ≤ LS.r then .symB ⟨i - 1, by omega⟩ else .symNH

lemma symVal_ASym {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r + 1) :
    LS.symVal (LS.ASym i) = (LS.Ai i : ℤ) := by
  have hc : 1 ≤ i ∧ i ≤ LS.r + 1 := ⟨hi1, hir⟩
  simp only [ASym, dif_pos hc, symVal]
  congr 2; omega

lemma symVal_BSym {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) :
    LS.symVal (LS.BSym i) = (LS.Bi i : ℤ) := by
  have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩
  simp only [BSym, dif_pos hc, symVal]
  congr 2; omega

lemma BSym_inj {i j : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) (hj1 : 1 ≤ j) (hjr : j ≤ LS.r)
    (heq : LS.BSym i = LS.BSym j) : i = j := by
  have hc1 : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩
  have hc2 : 1 ≤ j ∧ j ≤ LS.r := ⟨hj1, hjr⟩
  simp only [BSym, dif_pos hc1, dif_pos hc2, Sym.symB.injEq, Fin.mk.injEq] at heq
  omega

/-- 截断索引类型：起点 `st i`、终点 `en i` 与一般整数截断 `mid k`。 -/
inductive TrIdx : Type
  | st (i : ℕ) (hi1 : 1 ≤ i) (hir : i ≤ LS.r)
  | en (i : ℕ) (hir : i ≤ LS.r)
  | mid (k : ℕ) (hk : k ∈ LS.GoodTr)
  deriving DecidableEq

def stTr (i : ℕ) : LS.TrIdx :=
  if h : 1 ≤ i ∧ i ≤ LS.r then .st i h.1 h.2 else .en 0 (Nat.zero_le _)

def enTr (i : ℕ) : LS.TrIdx :=
  if h : i ≤ LS.r then .en i h else .en LS.r le_rfl

/-- 截断对应的恢复位置 `k ≤ nF 10`。 -/
noncomputable def trPos : LS.TrIdx → ℕ
  | .st i _ _ => LS.bIdx i
  | .en i _ => LS.endOf i
  | .mid k _ => k

/-- 截断所在的列 `0 ≤ col ≤ r`。 -/
def trCol : LS.TrIdx → ℕ
  | .st i _ _ => i
  | .en i _ => i
  | .mid k _ => LS.colOf k

/-- 截断对应的宽度符号。 -/
def trSym : LS.TrIdx → LS.Sym
  | .st i _ _ => LS.BSym i
  | .en i _ => LS.ASym (i + 1)
  | .mid k hk => .symU ⟨k, hk⟩

lemma trPos_le_nF (t : LS.TrIdx) : LS.trPos t ≤ P.C.nF 10 := by
  cases t with
  | st i h1 hr => exact LS.hbIdx_le_nF i h1 hr
  | en i hr => exact LS.endOf_le_nF hr
  | mid k hk => exact ((LS.mem_GoodTr).mp hk).1

lemma trCol_le (t : LS.TrIdx) : LS.trCol t ≤ LS.r := by
  cases t with
  | st i _ hr => exact hr
  | en i hr => exact hr
  | mid k _ => exact LS.colOf_le k

lemma trPos_no_cut (t : LS.TrIdx) :
    ∀ j, 1 ≤ j → j ≤ LS.r → LS.trPos t ≤ LS.aIdx j ∨ LS.bIdx j ≤ LS.trPos t := by
  cases t with
  | st i hi1 hir =>
    intro j hj1 hjr
    dsimp only [trPos]
    rcases le_or_gt j i with hle | hgt
    · right
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have h1 := LS.hbIdx_le_next j hj1 (by omega)
        have h2 : LS.aIdx (j + 1) ≤ LS.aIdx i := by
          rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt (LS.haIdx_strict (j + 1) i (by omega) hlt' hir)
        have h3 := P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem i hi1 hir)).1
        rw [← LS.hbIdx_eq i hi1 hir] at h3
        omega
    · left
      have h1 := LS.hbIdx_le_next i hi1 (by omega)
      rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt'
      · exact h1
      · exact le_trans h1 (le_of_lt (LS.haIdx_strict (i + 1) j (by omega) hlt' hjr))
  | en i hir =>
    intro j hj1 hjr
    dsimp only [trPos]
    unfold endOf
    split_ifs with h
    · right; exact LS.hbIdx_le_nF j hj1 hjr
    · rcases le_or_gt j i with hle | hgt
      · right
        have h1 := LS.hbIdx_le_next j hj1 (by omega)
        rcases eq_or_lt_of_le (show j + 1 ≤ i + 1 by omega) with heq | hlt'
        · rw [← heq]; exact h1
        · exact le_trans h1 (le_of_lt (LS.haIdx_strict (j + 1) (i + 1) (by omega) hlt' (by omega)))
      · left
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt (LS.haIdx_strict (i + 1) j (by omega) hlt' hjr)
  | mid k hk => exact ((LS.mem_GoodTr).mp hk).2.1

lemma trPos_col_bounds (t : LS.TrIdx) :
    (1 ≤ LS.trCol t → LS.bIdx (LS.trCol t) ≤ LS.trPos t) ∧ LS.trPos t ≤ LS.endOf (LS.trCol t) := by
  cases t with
  | st i hi1 hir => exact ⟨fun _ => le_rfl, LS.bIdx_le_endOf hi1 hir⟩
  | en i hir =>
    exact ⟨fun hi1 => LS.bIdx_le_endOf hi1 hir, le_rfl⟩
  | mid k hk =>
    obtain ⟨hkN, hno, -⟩ := (LS.mem_GoodTr).mp hk
    exact LS.colOf_bounds hno hkN

lemma trPos_col_iff (t : LS.TrIdx) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    LS.bIdx j ≤ LS.trPos t ↔ j ≤ LS.trCol t := by
  have ⟨hlo, hhi⟩ := LS.trPos_col_bounds t
  have hno := LS.trPos_no_cut t
  have hlt_ab : ∀ i, 1 ≤ i → i ≤ LS.r → LS.aIdx i < LS.bIdx i := fun i h1 hr => by
    have := P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem i h1 hr)).1
    rwa [← LS.hbIdx_eq i h1 hr] at this
  constructor
  · intro hbj
    by_contra hgt; push Not at hgt
    have hle_end : LS.trPos t ≤ LS.endOf (LS.trCol t) := hhi
    have hcr : LS.trCol t < LS.r := by omega
    have hend : LS.endOf (LS.trCol t) = LS.aIdx (LS.trCol t + 1) := by
      unfold endOf; rw [if_neg (by omega)]
    rw [hend] at hle_end
    have haj : LS.aIdx (LS.trCol t + 1) ≤ LS.aIdx j := by
      rcases eq_or_lt_of_le (show LS.trCol t + 1 ≤ j by omega) with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt (LS.haIdx_strict (LS.trCol t + 1) j (by omega) hlt' hjr)
    have := hlt_ab j hj1 hjr
    omega
  · intro hjc
    have hc1 : 1 ≤ LS.trCol t := by omega
    have hc_le := LS.trCol_le t
    have hbc := hlo hc1
    rcases eq_or_lt_of_le hjc with rfl | hlt
    · exact hbc
    · have h1 := LS.hbIdx_le_next j hj1 (by omega)
      have h2 : LS.aIdx (j + 1) ≤ LS.aIdx (LS.trCol t) := by
        rcases eq_or_lt_of_le (show j + 1 ≤ LS.trCol t by omega) with heq | hlt'
        · rw [heq]
        · exact le_of_lt (LS.haIdx_strict (j + 1) (LS.trCol t) (by omega) hlt' hc_le)
      have h3 := hlt_ab (LS.trCol t) hc1 hc_le
      omega

lemma trPos_le_aIdx_of_col_lt (t : LS.TrIdx) {j : ℕ} (hgt : LS.trCol t < j) (hjr : j ≤ LS.r) :
    LS.trPos t ≤ LS.aIdx j := by
  have hj1 : 1 ≤ j := by omega
  rcases LS.trPos_no_cut t j hj1 hjr with hle | hge
  · exact hle
  · exfalso
    have := (LS.trPos_col_iff t hj1 hjr).mp hge
    omega

lemma Rval_trPos (t : LS.TrIdx) :
    P.Rval (LS.trPos t) = (1 / 2 : ℝ) ^ (LS.symVal (LS.trSym t)).toNat := by
  cases t with
  | st i hi1 hir =>
    dsimp only [trPos, trSym]
    rw [LS.symVal_BSym hi1 hir, Int.toNat_natCast]
    exact LS.hRval_b i hi1 hir
  | en i hir =>
    dsimp only [trPos, trSym]
    rw [LS.symVal_ASym (by omega) (by omega), Int.toNat_natCast]
    exact LS.Rval_endOf hir
  | mid k hk =>
    dsimp only [trPos, trSym, symVal]
    rw [Int.toNat_natCast]
    exact LS.Rval_trU hk

lemma symVal_trSym_nonneg (t : LS.TrIdx) : 0 ≤ LS.symVal (LS.trSym t) := by
  cases t with
  | st i hi1 hir => dsimp only [trSym]; rw [LS.symVal_BSym hi1 hir]; exact Int.natCast_nonneg _
  | en i hir => dsimp only [trSym]; rw [LS.symVal_ASym (by omega) (by omega)]; exact Int.natCast_nonneg _
  | mid k hk => dsimp only [trSym, symVal]; exact Int.natCast_nonneg _

/-- 项类型：骨架路径 `p ∈ Skel N` 配其所经过的短串普通门小项子集 `S`。 -/
abbrev Term : Type :=
  {π : {p : List ℕ // p ∈ P.Skel P.C.N} × Finset {g : ℕ // g ∈ LS.ShortOrdG} //
    ∀ g ∈ π.2, g.1 ∈ P.passG π.1.1}

open Classical in
/-- 骨架路径上特殊步的形式向量。 -/
noncomputable def specHVec : List ℕ → S58.ZV LS.Sym
  | a :: b :: t =>
      (if h : ¬ P.IsTop a ∧ a ∈ P.Special ∧ a ∈ LS.KeyNodes ∧ b ∈ LS.KeyNodes then
        (Pi.single (some (Sym.symH ⟨a, h.2.2.1⟩)) 1 : S58.ZV LS.Sym) -
        (Pi.single (some (Sym.symH ⟨b, h.2.2.2⟩)) 1 : S58.ZV LS.Sym) -
        (if P.C.bp a = b ∧ P.C.sp a = b then S58.oneZ else 0)
       else 0) + specHVec (b :: t)
  | _ => 0

open Classical in
lemma specHVec_cons_of_mem {u v : ℕ} {q : List ℕ} (hq : q ∈ P.Skel v) :
    LS.specHVec (u :: q) =
      (if h : ¬ P.IsTop u ∧ u ∈ P.Special ∧ u ∈ LS.KeyNodes ∧ v ∈ LS.KeyNodes then
        (Pi.single (some (Sym.symH ⟨u, h.2.2.1⟩)) 1 : S58.ZV LS.Sym) -
        (Pi.single (some (Sym.symH ⟨v, h.2.2.2⟩)) 1 : S58.ZV LS.Sym) -
        (if P.C.bp u = v ∧ P.C.sp u = v then S58.oneZ else 0)
       else 0) + LS.specHVec q := by
  obtain ⟨t, rfl⟩ := P.Skel_head v q hq
  rfl

lemma evZ_specHVec : ∀ u, u ≤ P.C.N → ¬ P.Inner u → ∀ p ∈ P.Skel u,
    S58.evZ LS.symVal (LS.specHVec p) = P.specH p := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI p hp
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      simp [specHVec, specH, S58.evZ]
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hlt := P.segOf_lt ht
      obtain ⟨hg, -⟩ := P.segOf_spec ht
      rw [LS.specHVec_cons_of_mem hq, P.specH_cons_of_mem hq]
      simp only [ht, not_true_eq_false, false_and, ↓reduceDIte, ↓reduceIte, zero_add]
      exact ih _ hlt (by omega) (P.not_inner_sp hg) q hq
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      obtain ⟨hIb, hIs⟩ := P.not_inner_parents hu0 huN hI ht
      rw [P.Skel_norm h0 ht huN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hstep : ∀ v, (v = P.C.bp u ∨ v = P.C.sp u) → v < u → ¬ P.Inner v → q ∈ P.Skel v →
          S58.evZ LS.symVal (LS.specHVec (u :: q)) = P.specH (u :: q) := by
        intro v hv hlt hIv hqv
        rw [LS.specHVec_cons_of_mem hqv, P.specH_cons_of_mem hqv, S58.evZ_add,
          ih v hlt (by omega) hIv q hqv]
        congr 1
        by_cases hsp : u ∈ P.Special
        · have huK : u ∈ LS.KeyNodes := LS.Special_sub_KeyNodes hsp
          have hvK : v ∈ LS.KeyNodes := by
            rcases hv with rfl | rfl
            · exact LS.bp_mem_KeyNodes hsp
            · exact LS.sp_mem_KeyNodes hsp
          have hc : ¬ P.IsTop u ∧ u ∈ P.Special ∧ u ∈ LS.KeyNodes ∧ v ∈ LS.KeyNodes :=
            ⟨ht, hsp, huK, hvK⟩
          have hc1 : ¬ P.IsTop u ∧ u ∈ P.Special := ⟨ht, hsp⟩
          simp only [hc, hc1, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte]
          rw [S58.evZ_sub, S58.evZ_sub, S58.evZ_single, S58.evZ_single]
          simp only [S58.valO, Option.elim_some, symVal]
          split_ifs
          · rw [S58.evZ_oneZ]
          · simp [S58.evZ]
        · simp only [ht, not_false_eq_true, hsp, false_and, and_false, ↓reduceDIte, ↓reduceIte,
            S58.evZ, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hstep (P.C.bp u) (Or.inl rfl) (P.C.bp_lt u hu0 huN) hIb hq'
      · exact hstep (P.C.sp u) (Or.inr rfl) (P.C.sp_lt hu0 huN) hIs hq'

lemma abs_specHVec_le : ∀ u, ∀ p ∈ P.Skel u, ∀ o : Option LS.Sym,
    |LS.specHVec p o| ≤ 2 * (p.toFinset ∩ P.Special).card := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro p hp o
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, Finset.mem_singleton] at hp; subst hp
      simp [specHVec]
    by_cases ht : P.IsTop u
    · rw [P.Skel_top h0 ht, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hlt := P.segOf_lt ht
      rw [LS.specHVec_cons_of_mem hq]
      simp only [ht, not_true_eq_false, false_and, ↓reduceDIte, zero_add]
      have hsub : q.toFinset ∩ P.Special ⊆ (u :: q).toFinset ∩ P.Special := by
        intro x hx
        obtain ⟨hxq, hxS⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hxq)), hxS⟩
      have hc := Finset.card_le_card hsub
      have hih := ih _ hlt q hq o
      omega
    by_cases hN : u ≤ P.C.N
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      rw [P.Skel_norm h0 ht hN, Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hstep : ∀ v, v < u → q ∈ P.Skel v →
          |LS.specHVec (u :: q) o| ≤ 2 * ((u :: q).toFinset ∩ P.Special).card := by
        intro v hlt hqv
        have hu_notin : u ∉ q := by
          obtain ⟨t, rfl, hlt'⟩ := P.Skel_lt v q hqv
          intro hm
          rcases List.mem_cons.mp hm with h | h
          · omega
          · have := hlt' u h; omega
        rw [LS.specHVec_cons_of_mem hqv, Pi.add_apply]
        have hih := ih v hlt q hqv o
        by_cases hsp : ¬ P.IsTop u ∧ u ∈ P.Special ∧ u ∈ LS.KeyNodes ∧ v ∈ LS.KeyNodes
        · rw [dif_pos hsp]
          let stepV : S58.ZV LS.Sym :=
            (Pi.single (some (Sym.symH ⟨u, hsp.2.2.1⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
            (Pi.single (some (Sym.symH ⟨v, hsp.2.2.2⟩)) 1 : S58.ZV LS.Sym) -
            (if P.C.bp u = v ∧ P.C.sp u = v then S58.oneZ else 0)
          have h1 : |stepV o| ≤ 2 := by
            simp only [stepV, Pi.sub_apply, Pi.single_apply, S58.oneZ]
            by_cases hon : o = none
            · subst hon; split_ifs <;> simp
            · split_ifs <;> simp [hon]
          have hcard : ((u :: q).toFinset ∩ P.Special).card = (q.toFinset ∩ P.Special).card + 1 := by
            have heq : (u :: q).toFinset ∩ P.Special = insert u (q.toFinset ∩ P.Special) := by
              ext x; simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hxS⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxS⟩
              · rintro (rfl | ⟨hx, hxS⟩); exact ⟨Or.inl rfl, hsp.2.1⟩; exact ⟨Or.inr hx, hxS⟩
            rw [heq, Finset.card_insert_of_notMem]
            simp [hu_notin]
          have htri := abs_add_le (stepV o) (LS.specHVec q o)
          change |stepV o + LS.specHVec q o| ≤ _
          omega
        · rw [dif_neg hsp, Pi.zero_apply, zero_add]
          have hsub : q.toFinset ∩ P.Special ⊆ (u :: q).toFinset ∩ P.Special := by
            intro x hx
            obtain ⟨hxq, hxS⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hxq)), hxS⟩
          have hc := Finset.card_le_card hsub
          omega
      rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hstep (P.C.bp u) (P.C.bp_lt u hu0 hN) hq'
      · exact hstep (P.C.sp u) (P.C.sp_lt hu0 hN) hq'
    · rw [Skel] at hp; simp [h0, ht, hN] at hp

open Classical in
/-- 项的形式指数向量 `d_π`。 -/
noncomputable def dVec (π : LS.Term) : S58.ZV LS.Sym :=
  (Pi.single (some Sym.symNH) 1 : S58.ZV LS.Sym) +
  LS.specHVec π.1.1.1 +
  ∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) 1 : S58.ZV LS.Sym)

lemma evZ_dVec (π : LS.Term) :
    S58.evZ LS.symVal (LS.dVec π) =
      (P.n : ℤ) - (P.dbl π.1.1.1 : ℤ) - (∑ g ∈ P.passG π.1.1.1, (P.wOf g : ℤ)) +
        ∑ g ∈ π.1.2, (P.wOf g.1 : ℤ) := by
  classical
  unfold dVec
  rw [S58.evZ_add, S58.evZ_add, S58.evZ_single, LS.evZ_specHVec P.C.N le_rfl P.not_inner_N π.1.1.1 π.1.1.2]
  have hsum : S58.evZ LS.symVal (∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) 1 : S58.ZV LS.Sym)) =
      ∑ g ∈ π.1.2, (P.wOf g.1 : ℤ) := by
    induction π.1.2 using Finset.induction_on with
    | empty => simp [S58.evZ]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, S58.evZ_add, S58.evZ_single, ih]
      rfl
  rw [hsum]
  have htel := P.height_telescope P.C.N le_rfl P.not_inner_N π.1.1.1 π.1.1.2
  have hHN : P.C.h 10 P.C.N = P.C.H 10 := rfl
  rw [hHN] at htel
  simp only [S58.valO, Option.elim_some, symVal]
  linarith only [htel]

lemma abs_dVec_le (hK : P.K = Scholz.K) (π : LS.Term) (o : Option LS.Sym) :
    |LS.dVec π o| ≤ (LS.F ^ 3 : ℕ) := by
  classical
  unfold dVec
  simp only [Pi.add_apply, Finset.sum_apply]
  have h1 : |(Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) o| ≤ 1 := by
    rw [Pi.single_apply]; split_ifs <;> simp
  have h2 : |LS.specHVec π.1.1.1 o| ≤ 2 * P.Special.card := by
    have ha := LS.abs_specHVec_le P.C.N π.1.1.1 π.1.1.2 o
    have hc : (π.1.1.1.toFinset ∩ P.Special).card ≤ P.Special.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have h3 : |∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) o| ≤
      LS.ShortOrdG.card := by
    calc |∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) o|
        ≤ ∑ g ∈ π.1.2, |(Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) o| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ π.1.2, (1 : ℤ) := Finset.sum_le_sum (fun g _ => by
          rw [Pi.single_apply]; split_ifs <;> simp)
      _ = (π.1.2.card : ℤ) := by simp
      _ ≤ (LS.ShortOrdG.card : ℤ) := by
          have : π.1.2.card ≤ Fintype.card {g : ℕ // g ∈ LS.ShortOrdG} := Finset.card_le_univ _
          rw [Fintype.card_coe] at this
          exact_mod_cast this
  have hSp := LS.card_Special_lt_F hK
  have hSh := LS.card_ShortOrdG_lt
  have hF16 := LS.sixteen_le_F
  have htri1 := abs_add_le
    (((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) o) + LS.specHVec π.1.1.1 o)
    (∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) o)
  have htri2 := abs_add_le ((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) o) (LS.specHVec π.1.1.1 o)
  have hF3 : 1 + 2 * P.Special.card + LS.ShortOrdG.card ≤ LS.F ^ 3 := by
    have hF3' : 16 * LS.F ^ 2 ≤ LS.F ^ 3 := by
      rw [show LS.F ^ 3 = LS.F * LS.F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
    nlinarith only [hSp, hSh, hF16, hF3']
  have hF3Z : (1 : ℤ) + 2 * P.Special.card + LS.ShortOrdG.card ≤ (LS.F ^ 3 : ℕ) := by
    exact_mod_cast hF3
  linarith only [htri1, htri2, h1, h2, h3, hF3Z]

open Classical in
/-- 项经过的长串集合。 -/
noncomputable def ITerm (π : LS.Term) : Finset ℕ :=
  (Finset.Icc 1 LS.r).filter (fun j => P.gate (LS.aIdx j) ∈ P.passG π.1.1.1)

lemma mem_ITerm_iff_gate {π : LS.Term} {j q : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r)
    (h1 : LS.aIdx j ≤ q) (h2 : q < LS.bIdx j) :
    j ∈ LS.ITerm π ↔ P.gate q ∈ P.passG π.1.1.1 := by
  classical
  simp only [ITerm, Finset.mem_filter, Finset.mem_Icc, hj1, hjr, true_and]
  have haSt := LS.haIdx_mem j hj1 hjr
  rw [LS.hbIdx_eq j hj1 hjr] at h2
  exact (P.passG_const_of_str haSt h1 h2 π.1.1.2).symm

open Classical in
/-- 截断 `t` 处存在的项。 -/
noncomputable def presTr (t : LS.TrIdx) : Finset LS.Term :=
  Finset.univ.filter (fun π : LS.Term =>
    P.passNonOrdF π.1.1.1 ⊆ P.Iset (LS.trPos t) ∧
    ∀ g ∈ π.1.2, g.1 ∈ P.Iset (LS.trPos t))

lemma presTr_mono_pos {t1 t2 : LS.TrIdx} (hle : LS.trPos t1 ≤ LS.trPos t2) :
    LS.presTr t1 ⊆ LS.presTr t2 := by
  classical
  intro π hπ
  obtain ⟨-, hNO, hS⟩ := Finset.mem_filter.mp hπ
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNO.trans (P.Iset_mono hle), fun g hg => ?_⟩
  exact P.Iset_mono hle (hS g hg)

/-- 截断 `t` 处存在的项必经过 `j > col t` 的长串。 -/
lemma pass_later_tr (t : LS.TrIdx) {π : LS.Term} (hπ : π ∈ LS.presTr t)
    {j : ℕ} (hgt : LS.trCol t < j) (hjr : j ≤ LS.r) : j ∈ LS.ITerm π := by
  classical
  have hj1 : 1 ≤ j := by omega
  have haSt := LS.haIdx_mem j hj1 hjr
  have hLj : LS.Gstar ≤ LS.L j := LS.hL_ge j hj1 hjr
  have hG16 : 16 ≤ LS.Gstar := le_trans LS.sixteen_le_F (by
    rw [← LS.Rs_20, ← LS.Rs_zero]; exact LS.Rs_mono (Nat.zero_le 20))
  have hLj_eq := LS.hL_eq j hj1 hjr
  have hb_eq := LS.hbIdx_eq j hj1 hjr
  set q := LS.bIdx j - 1
  have hq_ge : LS.aIdx j ≤ q := by omega
  have hq_lt : q < LS.bIdx j := by omega
  have hq_lt_end : q < P.strEnd (LS.aIdx j) := by omega
  have hq_ord : P.Ord q := P.ord_of_mem_str haSt hq_ge hq_lt_end
  have hq_nF : q < P.C.nF 10 := lt_of_lt_of_le hq_lt (LS.hbIdx_le_nF j hj1 hjr)
  have hg_ord : P.OrdG (P.gate q) := ⟨q, hq_nF, rfl, hq_ord⟩
  rw [LS.mem_ITerm_iff_gate hj1 hjr hq_ge hq_lt]
  -- 计算 wOf (gate q) = 2^(L j - 1) * Ai j
  have hw_q : P.wOf (P.gate q) = 2 ^ (LS.L j - 1) * LS.Ai j := by
    have h1 := P.wexp_of_str haSt hq_ge hq_lt_end
    rw [← LS.hAi_eq j hj1 hjr] at h1
    have hsub : q - LS.aIdx j = LS.L j - 1 := by omega
    rw [hsub] at h1
    exact h1
  have hAi_pos := LS.hAi_pos j hj1 (by omega)
  have hpow2 : 2 ^ 15 ≤ 2 ^ (LS.L j - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw_big : 22 < P.wOf (P.gate q) := by
    rw [hw_q]
    have h15 : 22 < 2 ^ 15 := by norm_num
    nlinarith only [hpow2, hAi_pos, h15]
  by_contra hnotg
  obtain ⟨x, hxNO, hx_gt, hx_sp⟩ := P.jump_over_ord_mem_passNonOrdF hg_ord hw_big
    P.C.N le_rfl P.not_inner_N (P.top_le_N hg_ord) π.1.1.1 π.1.1.2 hnotg
  have hxI : x ∈ P.Iset (LS.trPos t) := (Finset.mem_filter.mp hπ).2.1 hxNO
  obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp hxI
  have hp_lt : p < LS.trPos t := Finset.mem_range.mp hpR
  have hpos_le : LS.trPos t ≤ LS.aIdx j := LS.trPos_le_aIdx_of_col_lt t hgt hjr
  have ha_nF : LS.aIdx j < P.C.nF 10 := ((P.mem_Starts).mp haSt).1
  -- l(gate p) ≤ l(gate (aIdx j)) ≤ Ai j < wOf (gate q) ≤ l(gate p)
  have hl_mono := P.gate_l_mono (show p ≤ LS.aIdx j by omega) ha_nF
  have hl_Ai : P.C.l 10 (P.gate (LS.aIdx j)) ≤ LS.Ai j := by
    rw [LS.hAi_eq j hj1 hjr]
    unfold wexp
    have := P.epsv_le_two (P.gate (LS.aIdx j))
    omega
  have hl_ge : P.wOf (P.gate q) ≤ P.C.l 10 (P.gate p) := by
    have h1 := P.w_eq_h hg_ord
    have h2 := P.C.h_mono 10 hx_gt.le
    have h3 := P.C.h_mono 10 hx_sp
    unfold Chain.l
    omega
  have h2lt : LS.Ai j < P.wOf (P.gate q) := by
    rw [hw_q]
    have h2 : 2 ≤ 2 ^ 15 := by norm_num
    nlinarith only [hpow2, hAi_pos, h2]
  omega

/-- 单条骨架路径在截断 `t` 的 `(15)` 贡献展开。 -/
lemma wt_xI_div_eq (t : LS.TrIdx) (p : {p // p ∈ P.Skel P.C.N}) :
    (P.wt (P.xI (LS.trPos t)) p.1 : ℝ) / (2 : ℝ) ^ P.n =
      ∑ π ∈ (LS.presTr t).filter (fun π => π.1.1 = p),
        (2 : ℝ) ^ (-((S58.evZ LS.symVal (LS.dVec π) : ℤ) : ℝ)) *
          ∏ j ∈ (LS.ITerm π).filter (fun j => 1 ≤ j ∧ j ≤ LS.trCol t),
            (1 - (2 : ℝ) ^ (-((LS.symVal (LS.BSym j) : ℤ) : ℝ))) /
            (1 - (2 : ℝ) ^ (-((LS.symVal (LS.ASym j) : ℤ) : ℝ))) := by
  classical
  set k := LS.trPos t with hk_def
  set col := LS.trCol t with hcol_def
  have hkN : k ≤ P.C.nF 10 := LS.trPos_le_nF t
  have hcol_le : col ≤ LS.r := LS.trCol_le t
  rw [P.wt_xI k P.C.N le_rfl P.not_inner_N p.1 p.2]
  by_cases hNO : P.passNonOrdF p.1 ⊆ P.Iset k
  · rw [if_pos hNO]
    -- 拆分 passG p ∩ Iset k 为长串部分（j ∈ I p, 1 ≤ j ≤ col）与短串部分
    let LongG : ℕ → Finset ℕ := fun j => (Finset.Ico (LS.aIdx j) (LS.bIdx j)).image P.gate
    let Jpass := (Finset.Icc 1 col).filter (fun j => P.gate (LS.aIdx j) ∈ P.passG p.1)
    let ShPass : Finset {g : ℕ // g ∈ LS.ShortOrdG} :=
      Finset.univ.filter (fun g => g.1 ∈ P.passG p.1 ∧ g.1 ∈ P.Iset k)
    have hLong_disj : (Jpass : Set ℕ).PairwiseDisjoint LongG := by
      intro j1 hj1 j2 hj2 hne
      have hj1' := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj1)).1
      have hj2' := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj2)).1
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hg1
      obtain ⟨q2, hq2, hge⟩ := Finset.mem_image.mp hg2
      obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp hq1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.mp hq2
      have hq1N : q1 < P.C.nF 10 := lt_of_lt_of_le h1b (LS.hbIdx_le_nF j1 hj1'.1 (by omega))
      have hq2N : q2 < P.C.nF 10 := lt_of_lt_of_le h2b (LS.hbIdx_le_nF j2 hj2'.1 (by omega))
      have hqeq : q2 = q1 := P.gate_inj hq2N hq1N hge
      subst hqeq
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hstep := LS.hbIdx_le_next j1 hj1'.1 (by omega)
        have hle : LS.aIdx (j1 + 1) ≤ LS.aIdx j2 := by
          rcases eq_or_lt_of_le (show j1 + 1 ≤ j2 by omega) with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt (LS.haIdx_strict (j1 + 1) j2 (by omega) hlt' (by omega))
        omega
      · have hstep := LS.hbIdx_le_next j2 hj2'.1 (by omega)
        have hle : LS.aIdx (j2 + 1) ≤ LS.aIdx j1 := by
          rcases eq_or_lt_of_le (show j2 + 1 ≤ j1 by omega) with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt (LS.haIdx_strict (j2 + 1) j1 (by omega) hlt' (by omega))
        omega
    let ShImg : Finset ℕ := ShPass.image Subtype.val
    have hdisj_LS : Disjoint (Jpass.biUnion LongG) ShImg := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.mp hg1
      obtain ⟨hjI, -⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, hjc⟩ := Finset.mem_Icc.mp hjI
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hgj
      obtain ⟨hqa, hqb⟩ := Finset.mem_Ico.mp hq
      obtain ⟨g', -, hg'eq⟩ := Finset.mem_image.mp hg2
      have hg'S : P.gate q ∈ LS.ShortOrdG := hg'eq ▸ g'.2
      obtain ⟨q', hq'S, hq'eq⟩ := Finset.mem_image.mp hg'S
      obtain ⟨hq'NL, -⟩ := Finset.mem_filter.mp hq'S
      obtain ⟨hq'N, hq'not⟩ := (LS.mem_NonLong).mp hq'NL
      have hqN : q < P.C.nF 10 := lt_of_lt_of_le hqb (LS.hbIdx_le_nF j hj1 (by omega))
      have hqq : q' = q := P.gate_inj hq'N hqN hq'eq
      subst hqq
      exact hq'not j hj1 (by omega) ⟨hqa, hqb⟩
    have hsplit : P.passG p.1 ∩ P.Iset k = Jpass.biUnion LongG ∪ ShImg := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ⟨hgP, hgI⟩
        obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp hgI
        have hqk : q < k := Finset.mem_range.mp hqR
        have hqN : q < P.C.nF 10 := lt_of_lt_of_le hqk hkN
        have hgOrd : P.OrdG (P.gate q) := (P.mem_OrdGates).mp (Finset.mem_filter.mp hgP).1
        have hqOrd : P.Ord q := by
          obtain ⟨q', hq'N, hq'eq, hq'O⟩ := hgOrd
          have := P.gate_inj hq'N hqN hq'eq
          rwa [← this]
        by_cases hlg : ∃ j, 1 ≤ j ∧ j ≤ LS.r ∧ LS.aIdx j ≤ q ∧ q < LS.bIdx j
        · obtain ⟨j, hj1, hjr, hqa, hqb⟩ := hlg
          have hbj_le : LS.bIdx j ≤ k := by
            rcases LS.trPos_no_cut t j hj1 hjr with hle | hge
            · omega
            · exact hge
          have hjc : j ≤ col := (LS.trPos_col_iff t hj1 hjr).mp hbj_le
          have haSt := LS.haIdx_mem j hj1 hjr
          have hpass_a : P.gate (LS.aIdx j) ∈ P.passG p.1 := by
            have hqb' : q < P.strEnd (LS.aIdx j) := by rwa [← LS.hbIdx_eq j hj1 hjr]
            exact (P.passG_const_of_str haSt hqa hqb' p.2).mp hgP
          left
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjc⟩, hpass_a⟩,
            Finset.mem_image.mpr ⟨q, Finset.mem_Ico.mpr ⟨hqa, hqb⟩, rfl⟩⟩
        · push Not at hlg
          have hqNL : q ∈ LS.NonLong :=
            (LS.mem_NonLong).mpr ⟨hqN, fun j hj1 hjr ⟨h1, h2⟩ =>
              not_lt.mpr (hlg j hj1 hjr h1) h2⟩
          have hgSh : P.gate q ∈ LS.ShortOrdG :=
            Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqNL, hqOrd⟩, rfl⟩
          right
          refine Finset.mem_image.mpr ⟨⟨P.gate q, hgSh⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgP, hgI⟩
      · rintro (⟨j, hj, hgj⟩ | hgSh)
        · obtain ⟨hjI, hpass_a⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj1, hjc⟩ := Finset.mem_Icc.mp hjI
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hgj
          obtain ⟨hqa, hqb⟩ := Finset.mem_Ico.mp hq
          have haSt := LS.haIdx_mem j hj1 (by omega)
          have hbj_le : LS.bIdx j ≤ k := (LS.trPos_col_iff t hj1 (by omega)).mpr hjc
          have hqb' : q < P.strEnd (LS.aIdx j) := by rwa [← LS.hbIdx_eq j hj1 (by omega)]
          exact ⟨(P.passG_const_of_str haSt hqa hqb' p.2).mpr hpass_a,
            P.gate_mem_Iset (by omega)⟩
        · obtain ⟨g', hg'P, rfl⟩ := Finset.mem_image.mp hgSh
          exact (Finset.mem_filter.mp hg'P).2
    -- 把原乘积写成 2^(dbl + ∑ wOf) * ∏_{passG ∩ Iset k} (1 + 2^(-wOf))
    have hbase_prod :
        ((2 ^ P.dbl p.1 * (∏ g ∈ P.passG p.1 ∩ P.Iset k, (2 ^ P.wOf g + 1)) *
          (∏ g ∈ P.passG p.1 \ P.Iset k, 2 ^ P.wOf g) : ℕ) : ℝ) / (2 : ℝ) ^ P.n =
        (2 : ℝ) ^ (-(((P.n : ℤ) - (P.dbl p.1 : ℤ) - ∑ g ∈ P.passG p.1, (P.wOf g : ℤ) : ℤ) : ℝ)) *
          ∏ g ∈ P.passG p.1 ∩ P.Iset k, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) := by
      have hfactor : ∀ g ∈ P.passG p.1 ∩ P.Iset k,
          (2 : ℝ) ^ P.wOf g + 1 =
            (2 : ℝ) ^ P.wOf g * (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) := by
        intro g _
        rw [mul_add, mul_one, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num)]
        simp
      push_cast
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      have hcomb : (∏ g ∈ P.passG p.1 ∩ P.Iset k, (2 : ℝ) ^ P.wOf g) *
          (∏ g ∈ P.passG p.1 \ P.Iset k, (2 : ℝ) ^ P.wOf g) =
          (2 : ℝ) ^ (∑ g ∈ P.passG p.1, P.wOf g) := by
        have hdisj : Disjoint (P.passG p.1 ∩ P.Iset k) (P.passG p.1 \ P.Iset k) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hunion : (P.passG p.1 ∩ P.Iset k) ∪ (P.passG p.1 \ P.Iset k) = P.passG p.1 := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [← Finset.prod_union hdisj, hunion, Finset.prod_pow_eq_pow_sum]
      have hLHS : (2 : ℝ) ^ P.dbl p.1 *
          ((∏ g ∈ P.passG p.1 ∩ P.Iset k, (2 : ℝ) ^ P.wOf g) *
            ∏ g ∈ P.passG p.1 ∩ P.Iset k, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ)))) *
          (∏ g ∈ P.passG p.1 \ P.Iset k, (2 : ℝ) ^ P.wOf g) =
          ((2 : ℝ) ^ P.dbl p.1 * (2 : ℝ) ^ (∑ g ∈ P.passG p.1, P.wOf g)) *
            ∏ g ∈ P.passG p.1 ∩ P.Iset k, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) := by
        rw [← hcomb]; ring
      rw [hLHS, mul_div_right_comm]
      congr 1
      rw [← pow_add, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_sub (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hbase_prod, hsplit, Finset.prod_union hdisj_LS, Finset.prod_biUnion hLong_disj]
    -- 计算长串乘积
    have hLong_prod : ∀ j ∈ Jpass,
        ∏ g ∈ LongG j, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) =
          (1 - (2 : ℝ) ^ (-((LS.symVal (LS.BSym j) : ℤ) : ℝ))) /
          (1 - (2 : ℝ) ^ (-((LS.symVal (LS.ASym j) : ℤ) : ℝ))) := by
      intro j hj
      obtain ⟨hjI, -⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, hjc⟩ := Finset.mem_Icc.mp hjI
      have hjr : j ≤ LS.r := by omega
      rw [LS.symVal_BSym hj1 hjr, LS.symVal_ASym hj1 (by omega), LS.hBi_eq j hj1 hjr]
      have hbij : ∏ g ∈ LongG j, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) =
          ∏ s ∈ Finset.range (LS.L j), (1 + (2 : ℝ) ^ (-((2 ^ s * LS.Ai j : ℕ) : ℝ))) := by
        have hLj := LS.hL_eq j hj1 hjr
        have hbN := LS.hbIdx_le_nF j hj1 hjr
        have haSt := LS.haIdx_mem j hj1 hjr
        have hbe := LS.hbIdx_eq j hj1 hjr
        symm
        apply Finset.prod_nbij (fun s => P.gate (LS.aIdx j + s))
        · intro s hs
          have hsl : s < LS.L j := Finset.mem_range.mp hs
          exact Finset.mem_image.mpr ⟨LS.aIdx j + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
        · intro s1 hs1 s2 hs2 heq
          have h1 : s1 < LS.L j := Finset.mem_range.mp hs1
          have h2 : s2 < LS.L j := Finset.mem_range.mp hs2
          have := P.gate_inj (by omega) (by omega) heq
          omega
        · intro g hg
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
          obtain ⟨hqa, hqb⟩ := Finset.mem_Ico.mp hq
          exact ⟨q - LS.aIdx j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; congr 1; omega⟩
        · intro s hs
          have hsl : s < LS.L j := Finset.mem_range.mp hs
          have hw := P.wexp_of_str haSt (k := LS.aIdx j + s) (by omega) (by omega)
          rw [show LS.aIdx j + s - LS.aIdx j = s by omega, ← LS.hAi_eq j hj1 hjr] at hw
          have hw' : P.wOf (P.gate (LS.aIdx j + s)) = 2 ^ s * LS.Ai j := by
            simpa [wexp, wOf] using hw
          rw [hw']
      rw [hbij]
      exact prod_one_add_pow2_neg (LS.Ai j) (LS.hAi_pos j hj1 (by omega)) (LS.L j)
    rw [Finset.prod_congr rfl hLong_prod]
    -- 展开短串乘积 ∏_{g ∈ ShImg} (1 + 2^(-wOf g)) = ∑_{S ⊆ ShPass} 2^(-∑_{g ∈ S} wOf g)
    have hSh_prod : ∏ g ∈ ShImg, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) =
        ∑ S ∈ ShPass.powerset, (2 : ℝ) ^ (-(∑ g ∈ S, (P.wOf g.1 : ℝ))) := by
      have himg : ∏ g ∈ ShImg, (1 + (2 : ℝ) ^ (-(P.wOf g : ℝ))) =
          ∏ g ∈ ShPass, (1 + (2 : ℝ) ^ (-(P.wOf g.1 : ℝ))) :=
        Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)
      rw [himg, Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num)]
    rw [hSh_prod]
    -- 整理成 ∑_{S ∈ ShPass.powerset} ... 与 filter 求和的双射
    have hJeq : ∀ π : LS.Term, π.1.1 = p →
        (LS.ITerm π).filter (fun j => 1 ≤ j ∧ j ≤ col) = Jpass := by
      intro π hp
      ext j
      simp only [ITerm, Jpass, hp, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, -⟩, hpg⟩, -, h2⟩; exact ⟨⟨h1, h2⟩, hpg⟩
      · rintro ⟨⟨h1, h2⟩, hpg⟩; exact ⟨⟨⟨h1, by omega⟩, hpg⟩, h1, h2⟩
    let mkT : {S : Finset {g : ℕ // g ∈ LS.ShortOrdG} // S ∈ ShPass.powerset} → LS.Term :=
      fun S => ⟨(p, S.1), fun g hg => (Finset.mem_filter.mp ((Finset.mem_powerset.mp S.2) hg)).2.1⟩
    have hfilt_eq : (LS.presTr t).filter (fun π => π.1.1 = p) =
        ShPass.powerset.attach.image mkT := by
      ext ⟨⟨p', S⟩, hSpass⟩
      simp only [presTr, ShPass, mkT, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_powerset,
        Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, hS⟩, rfl⟩
        exact ⟨S, fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSpass g hg, hS g hg⟩, rfl, rfl⟩
      · rintro ⟨S', hS', rfl, rfl⟩
        exact ⟨⟨hNO, fun g hg => (Finset.mem_filter.mp (hS' hg)).2.2⟩, rfl⟩
    rw [hfilt_eq, Finset.sum_image (fun _ _ _ _ h => Subtype.ext ((Prod.mk.inj (congrArg Subtype.val h)).2))]
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_attach ShPass.powerset]
    apply Finset.sum_congr rfl
    intro S _
    rw [hJeq (mkT S) rfl]
    have hexp :
        (2 : ℝ) ^ (-(((P.n : ℤ) - (P.dbl p.1 : ℤ) - ∑ g ∈ P.passG p.1, (P.wOf g : ℤ) : ℤ) : ℝ)) *
          (2 : ℝ) ^ (-(∑ g ∈ S.1, (P.wOf g.1 : ℝ))) =
        (2 : ℝ) ^ (-((S58.evZ LS.symVal (LS.dVec (mkT S)) : ℤ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), LS.evZ_dVec (mkT S)]
      congr 1
      push_cast
      ring
    rw [← hexp]; ring
  · rw [if_neg hNO, Nat.cast_zero, zero_div]
    symm
    apply Finset.sum_eq_zero
    intro π hπ
    exfalso
    obtain ⟨hπP, hπp⟩ := Finset.mem_filter.mp hπ
    have h1 := (Finset.mem_filter.mp hπP).2.1
    rw [hπp] at h1
    exact hNO h1

/-- 由 `LongStr` 构造 `S58.TruncData`。 -/
noncomputable def toTruncData : S58.TruncData where
  σ := LS.Sym
  val := LS.symVal
  r := LS.r
  A := LS.ASym
  B := LS.BSym
  L := LS.L
  hBL := fun i hi1 hir => by
    rw [LS.symVal_BSym hi1 hir, LS.symVal_ASym hi1 (by omega), LS.hBi_eq i hi1 hir]
    push_cast; rfl
  Term := LS.Term
  d := LS.dVec
  I := LS.ITerm
  Tr := LS.TrIdx
  col := LS.trCol
  U := LS.trSym
  pres := LS.presTr
  st := LS.stTr
  en := LS.enTr
  col_le := LS.trCol_le
  col_st := fun i hi1 hir => by
    have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩
    simp [stTr, hc, trCol]
  U_st := fun i hi1 hir => by
    have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩
    simp [stTr, hc, trSym]
  col_en := fun i hir => by simp [enTr, hir, trCol]
  U_en := fun i hir => by simp [enTr, hir, trSym]
  pres_mono := fun t hc1 => by
    apply LS.presTr_mono_pos
    have hc_le := LS.trCol_le t
    have hcond : 1 ≤ LS.trCol t ∧ LS.trCol t ≤ LS.r := ⟨hc1, hc_le⟩
    simp only [stTr, hcond, ↓reduceDIte, trPos]
    exact (LS.trPos_col_bounds t).1 hc1
  pres_en := fun t => by
    apply LS.presTr_mono_pos
    have hc_le := LS.trCol_le t
    simp only [enTr, hc_le, ↓reduceDIte, trPos]
    exact (LS.trPos_col_bounds t).2
  pres_final := fun t => by
    apply LS.presTr_mono_pos
    simp only [enTr, le_rfl, ↓reduceDIte, trPos, endOf, ↓reduceIte]
    exact LS.trPos_le_nF t
  pass_later := fun t π hπ j hgt hjr => LS.pass_later_tr t hπ hgt hjr
  I_sub := fun π => Finset.filter_subset _ _
  A_pos := fun i hi1 hir => by
    rw [LS.symVal_ASym hi1 hir]
    exact_mod_cast LS.hAi_pos i hi1 hir
  eq15 := fun t => by
    classical
    have hkN := LS.trPos_le_nF t
    have hsum :
        ∑ π ∈ LS.presTr t, (2 : ℝ) ^ (-((S58.evZ LS.symVal (LS.dVec π) : ℤ) : ℝ)) *
          ∏ j ∈ (LS.ITerm π).filter (fun j => 1 ≤ j ∧ j ≤ LS.trCol t),
            (1 - (2 : ℝ) ^ (-((LS.symVal (LS.BSym j) : ℤ) : ℝ))) /
            (1 - (2 : ℝ) ^ (-((LS.symVal (LS.ASym j) : ℤ) : ℝ))) =
        ∑ p : {p // p ∈ P.Skel P.C.N},
          (P.wt (P.xI (LS.trPos t)) p.1 : ℝ) / (2 : ℝ) ^ P.n := by
      have hpart :
          ∑ π ∈ LS.presTr t, (2 : ℝ) ^ (-((S58.evZ LS.symVal (LS.dVec π) : ℤ) : ℝ)) *
            ∏ j ∈ (LS.ITerm π).filter (fun j => 1 ≤ j ∧ j ≤ LS.trCol t),
              (1 - (2 : ℝ) ^ (-((LS.symVal (LS.BSym j) : ℤ) : ℝ))) /
              (1 - (2 : ℝ) ^ (-((LS.symVal (LS.ASym j) : ℤ) : ℝ))) =
          ∑ p : {p // p ∈ P.Skel P.C.N},
            ∑ π ∈ (LS.presTr t).filter (fun π => π.1.1 = p),
              (2 : ℝ) ^ (-((S58.evZ LS.symVal (LS.dVec π) : ℤ) : ℝ)) *
                ∏ j ∈ (LS.ITerm π).filter (fun j => 1 ≤ j ∧ j ≤ LS.trCol t),
                  (1 - (2 : ℝ) ^ (-((LS.symVal (LS.BSym j) : ℤ) : ℝ))) /
                  (1 - (2 : ℝ) ^ (-((LS.symVal (LS.ASym j) : ℤ) : ℝ))) := by
        symm
        exact Finset.sum_fiberwise (LS.presTr t) (fun π => π.1.1) _
      rw [hpart]
      exact Finset.sum_congr rfl (fun p _ => (LS.wt_xI_div_eq t p).symm)
    rw [hsum, ← Finset.sum_div]
    have hYi : (∑ p : {p // p ∈ P.Skel P.C.N}, (P.wt (P.xI (LS.trPos t)) p.1 : ℝ)) =
        (P.Yi (LS.trPos t) : ℝ) := by
      rw [P.Yi_eq_sum_wt hkN, Nat.cast_sum]
      exact Finset.sum_coe_sort (P.Skel P.C.N) (fun p => (P.wt (P.xI (LS.trPos t)) p : ℝ))
    rw [hYi]
    have hR := LS.Rval_trPos t
    have hnn := LS.symVal_trSym_nonneg t
    have hR2 : (1 / 2 : ℝ) ^ (LS.symVal (LS.trSym t)).toNat =
        (2 : ℝ) ^ (-((LS.symVal (LS.trSym t) : ℤ) : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
      congr 1
      have : ((LS.symVal (LS.trSym t)).toNat : ℤ) = LS.symVal (LS.trSym t) :=
        Int.toNat_of_nonneg hnn
      have : ((LS.symVal (LS.trSym t)).toNat : ℝ) = (LS.symVal (LS.trSym t) : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hR2] at hR
    unfold Rval at hR
    linarith only [hR]

/-- `TransferBounds (LS.Rs 3)`。 -/
noncomputable def transferBounds (hK : P.K = Scholz.K) :
    LS.toTruncData.TransferBounds (LS.Rs 3) := by
  classical
  refine ⟨LS.F ^ 3, 2 ^ (2 * LS.F ^ 2), ?_, ?_, ?_⟩
  · intro π o
    exact LS.abs_dVec_le hK π o
  · intro t
    have hcard : (LS.presTr t).card ≤ Fintype.card LS.Term := Finset.card_le_univ _
    have hT : Fintype.card LS.Term ≤
        (P.Skel P.C.N).card * 2 ^ LS.ShortOrdG.card := by
      have h1 : Fintype.card LS.Term ≤
          Fintype.card ({p : List ℕ // p ∈ P.Skel P.C.N} × Finset {g : ℕ // g ∈ LS.ShortOrdG}) :=
        Fintype.card_subtype_le _
      simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_finset] using h1
    have hSk : (P.Skel P.C.N).card ≤ 2 ^ LS.F := by
      have h1 := P.card_Skel_N
      have h2 : 2 ^ 302 * P.K < LS.F := by
        have hSp := LS.card_Special_lt_F hK
        have hKpos : 0 < P.K := lt_of_lt_of_le (by positivity) P.hK
        have hle : 2 ^ 302 * P.K ≤ 2 ^ 320 * P.K :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
        have hlt : 2 ^ 320 * P.K < Scholz.D0 := by
          rw [hK]
          have hd : Scholz.q ^ 10 < Scholz.D0 := by
            rw [Scholz.D0_def]; exact lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
          exact lt_trans two_pow_320_mul_K_lt_q10 hd
        exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt LS.D0_le_F)
      exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2.le)
    have hSh := LS.card_ShortOrdG_lt
    have hF16 := LS.sixteen_le_F
    have hexp : LS.F + LS.ShortOrdG.card ≤ 2 * LS.F ^ 2 := by nlinarith only [hSh, hF16]
    calc (LS.presTr t).card ≤ Fintype.card LS.Term := hcard
      _ ≤ (P.Skel P.C.N).card * 2 ^ LS.ShortOrdG.card := hT
      _ ≤ 2 ^ LS.F * 2 ^ LS.ShortOrdG.card := Nat.mul_le_mul_right _ hSk
      _ = 2 ^ (LS.F + LS.ShortOrdG.card) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * LS.F ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  · change 2 * (LS.F ^ 3 + 2 + LS.r) +
      ((2 ^ (2 * LS.F ^ 2) + 2) * 2 ^ LS.r) * ((2 ^ (2 * LS.F ^ 2) + 2) * 2 ^ LS.r) ≤ LS.Rs 3
    obtain ⟨F, hF_eq⟩ : ∃ F, F = LS.F := ⟨_, rfl⟩
    obtain ⟨R1, hR1_eq⟩ : ∃ R1, R1 = LS.Rs 1 := ⟨_, rfl⟩
    obtain ⟨R3, hR3_eq⟩ : ∃ R3, R3 = LS.Rs 3 := ⟨_, rfl⟩
    have hF16 : 16 ≤ F := hF_eq ▸ LS.sixteen_le_F
    have hF3_ge : 16 * F ^ 2 ≤ F ^ 3 := by
      rw [show F ^ 3 = F * F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
    have hr : LS.r < F := hF_eq ▸ LS.hr_lt
    have h2F3_lt : 2 ^ (F ^ 3) < R1 := by
      rw [hR1_eq, LS.Rs_succ 0, LS.Rs_zero, ← hF_eq]
      exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
    have hR1_le_R3 : R1 ≤ R3 := by
      rw [hR1_eq, hR3_eq]; exact LS.Rs_mono (by norm_num)
    have hR1_2 : R1 ^ 2 < R3 := by
      have hR2 : R1 ^ 2 < LS.Rs 2 := by
        rw [LS.Rs_succ 1, ← hR1_eq]
        have h16 : 16 ≤ R1 := hR1_eq ▸ LS.sixteen_le_Rs 1
        exact pow_lt_E h16 (le_trans (le_of_eq (pow_one R1).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (two_le_pow9 h16)
      exact lt_of_lt_of_le hR2 (by rw [hR3_eq]; exact LS.Rs_mono (by norm_num))
    have hg_lt : (2 ^ (2 * F ^ 2) + 2) * 2 ^ LS.r < 2 ^ (F ^ 3) := by
      have h1 : 2 ^ (2 * F ^ 2) + 2 ≤ 2 ^ (2 * F ^ 2 + 1) := by
        have h2pow : 2 ≤ 2 ^ (2 * F ^ 2) := Nat.le_self_pow (by positivity) 2
        rw [pow_succ 2 (2 * F ^ 2)]; omega
      have h2 : 2 * F ^ 2 + 1 + LS.r < F ^ 3 := by nlinarith only [hF16, hF3_ge, hr]
      calc (2 ^ (2 * F ^ 2) + 2) * 2 ^ LS.r
          ≤ 2 ^ (2 * F ^ 2 + 1) * 2 ^ LS.r := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (2 * F ^ 2 + 1 + LS.r) := (pow_add 2 _ _).symm
        _ < 2 ^ (F ^ 3) := Nat.pow_lt_pow_right (by norm_num) h2
    have hlin : 2 * (F ^ 3 + 2 + LS.r) < R1 := by
      have : 2 * (F ^ 3 + 2 + LS.r) ≤ 2 ^ (F ^ 3) := by
        have h3 : 5 ≤ F ^ 3 := by nlinarith only [hF16, hF3_ge]
        have hle4 : 2 * (F ^ 3 + 2 + LS.r) ≤ 4 * F ^ 3 := by nlinarith only [hF16, hF3_ge, hr]
        have h4 : 4 * F ^ 3 < 2 ^ (F ^ 3) := by
          have : ∀ n ≥ 5, 4 * n < 2 ^ n := by
            intro n hn
            induction n with
            | zero => omega
            | succ k ih =>
              by_cases hk : k < 5
              · have : k = 4 := by omega
                subst this; norm_num
              · have := ih (by omega)
                rw [pow_succ]; omega
          exact this (F ^ 3) h3
        omega
      exact lt_of_le_of_lt this h2F3_lt
    have h16 : 16 ≤ R1 := hR1_eq ▸ LS.sixteen_le_Rs 1
    rw [← hF_eq, ← hR3_eq]
    set g := (2 ^ (2 * F ^ 2) + 2) * 2 ^ LS.r
    have hg1 : g + 1 ≤ R1 := by omega
    have hg2 : g * g + R1 ≤ R1 ^ 2 := by nlinarith only [hg1, h16]
    omega

/-! ## 四、第 5 节主输出：坐标、`(17)`、`(18)` 与低高端分界 `i0` -/

/-- 第 5 节的全部输出，供第 6–8 节直接使用。 -/
structure Sec5Out (LS : P.LongStr) where
  Bd : LS.toTruncData.TransferBounds (LS.Rs 3)
  C : S58.Coords LS.toTruncData.val (LS.Rs 3)
  hnone : none ∈ C.Bs
  hB : ∀ j, 1 ≤ j → j ≤ LS.r → some (LS.toTruncData.B j) ∈ C.Bs
  hgood : ∀ j, 1 ≤ j → j ≤ LS.r + 1 → LS.toTruncData.Good C j
  V : S58.Vec18Out (LS.toTruncData.expData C) LS.r
  i0 : ℕ
  hi02 : 2 ≤ i0
  hi0r : i0 ≤ LS.r
  H : LS.toTruncData.Low C i0
  hrc : ∀ e ∈ S58.Hset (LS.toTruncData.expData C) LS.r, e.1 < i0 ∧ i0 ≤ e.2
  hcol_nonOrd : ∀ i ∈ (S58.Hset (LS.toTruncData.expData C) LS.r).image Prod.snd,
    ∃ q, LS.bIdx i ≤ q ∧ q < LS.endOf i ∧ ¬ P.Ord q
  hcol_card : ((S58.Hset (LS.toTruncData.expData C) LS.r).image Prod.snd).card ≤ 2 ^ 300 * P.K
  hColHyp : ∀ i, i0 ≤ i → i ≤ LS.r → (0, i) ∉ S58.Hset (LS.toTruncData.expData C) LS.r →
    LS.toTruncData.ColHyp C i0 i

/-- 构造第 5 节的全部输出。 -/
theorem exists_Sec5Out (hn : P.n = Scholz.n) (hc : P.c = Scholz.c) (hK : P.K = Scholz.K) :
    Nonempty LS.Sec5Out := by
  classical
  set T := LS.toTruncData with hT_def
  have hTr : T.r = LS.r := rfl
  let Bd := LS.transferBounds hK
  -- 用不透明变量封装尺度，避免 tactic 展开塔式函数
  obtain ⟨F, hF_eq⟩ : ∃ F, F = LS.F := ⟨_, rfl⟩
  obtain ⟨Gstar, hGstar_eq⟩ : ∃ Gstar, Gstar = LS.Gstar := ⟨_, rfl⟩
  obtain ⟨R1, hR1_eq⟩ : ∃ R1, R1 = LS.Rs 1 := ⟨_, rfl⟩
  obtain ⟨R3, hR3_eq⟩ : ∃ R3, R3 = LS.Rs 3 := ⟨_, rfl⟩
  obtain ⟨R4, hR4_eq⟩ : ∃ R4, R4 = LS.Rs 4 := ⟨_, rfl⟩
  obtain ⟨R5, hR5_eq⟩ : ∃ R5, R5 = LS.Rs 5 := ⟨_, rfl⟩
  obtain ⟨R6, hR6_eq⟩ : ∃ R6, R6 = LS.Rs 6 := ⟨_, rfl⟩
  obtain ⟨R10, hR10_eq⟩ : ∃ R10, R10 = LS.Rs 10 := ⟨_, rfl⟩
  obtain ⟨R11, hR11_eq⟩ : ∃ R11, R11 = LS.Rs 11 := ⟨_, rfl⟩
  have hF16 : 16 ≤ F := hF_eq ▸ LS.sixteen_le_F
  have hF3_ge : 16 * F ^ 2 ≤ F ^ 3 := by
    rw [show F ^ 3 = F * F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
  have hR3_16 : 16 ≤ R3 := hR3_eq ▸ LS.sixteen_le_Rs 3
  have hR4_16 : 16 ≤ R4 := hR4_eq ▸ LS.sixteen_le_Rs 4
  have hR5_16 : 16 ≤ R5 := hR5_eq ▸ LS.sixteen_le_Rs 5
  have hR10_16 : 16 ≤ R10 := hR10_eq ▸ LS.sixteen_le_Rs 10
  have hF_le_R3 : F ≤ R3 := by rw [hF_eq, hR3_eq, ← LS.Rs_zero]; exact LS.Rs_mono (by norm_num)
  have hR1_lt_R3 : R1 < R3 := by rw [hR1_eq, hR3_eq]; exact LS.Rs_lt (by norm_num)
  have hR3_lt_R4 : R3 < R4 := by rw [hR3_eq, hR4_eq]; exact LS.Rs_lt (by norm_num)
  have hR4_lt_R5 : R4 < R5 := by rw [hR4_eq, hR5_eq]; exact LS.Rs_lt (by norm_num)
  have hR5_lt_R6 : R5 < R6 := by rw [hR5_eq, hR6_eq]; exact LS.Rs_lt (by norm_num)
  have hR6_lt_R10 : R6 < R10 := by rw [hR6_eq, hR10_eq]; exact LS.Rs_lt (by norm_num)
  have hR10_lt_R11 : R10 < R11 := by rw [hR10_eq, hR11_eq]; exact LS.Rs_lt (by norm_num)
  have hR11_lt_G : R11 < Gstar := by
    rw [hR11_eq, hGstar_eq, ← LS.Rs_20]; exact LS.Rs_lt (by norm_num)
  have hR5_lt_G : R5 < Gstar := lt_trans hR5_lt_R6 (lt_trans hR6_lt_R10 (lt_trans hR10_lt_R11 hR11_lt_G))
  have hr_lt : LS.r < F := hF_eq ▸ LS.hr_lt
  have hInc_lt_F : IncPairs.card < F := by
    rw [hF_eq]; exact lt_of_lt_of_le IncPairs_card_lt_D0 LS.D0_le_F
  have hm_lt_F : Scholz.m < F := by
    rw [hF_eq]; exact lt_of_lt_of_le m_lt_D0 LS.D0_le_F
  have hcard_Sym : Fintype.card (Option LS.Sym) < F ^ 3 := hF_eq ▸ LS.card_Option_Sym_lt hK
  -- 1. 高度界 Hc (Rs 3) < R4
  have hHc_lt_R4 : T.Hc (LS.Rs 3) < (R4 : ℤ) := by
    have hent : S58.entBound (LS.Rs 3) = (R3 : ℤ) := by
      unfold S58.entBound; rw [← hR3_eq]; exact max_eq_left (by omega)
    have hnat : (Fintype.card (Option LS.Sym)).factorial * R3 ^ (Fintype.card (Option LS.Sym)) < R4 := by
      rw [hR4_eq, LS.Rs_succ 3, ← hR3_eq]
      apply fact_mul_pow_lt_E hR3_16
      · have : F ^ 3 ≤ R3 ^ 4 := by
          calc F ^ 3 ≤ R3 ^ 3 := Nat.pow_le_pow_left hF_le_R3 3
            _ ≤ R3 ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · exact le_trans (le_of_eq (pow_one R3).symm) (Nat.pow_le_pow_right (by omega) (by norm_num))
    unfold S58.TruncData.Hc
    change ((Fintype.card (Option LS.Sym)).factorial : ℤ) *
      S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym) < (R4 : ℤ)
    rw [hent]
    exact_mod_cast hnat
  -- 2. 用 coords_of_scale_sep 构造坐标 C
  have hsep : ∀ j < LS.r,
      ((Fintype.card (Option LS.Sym)).factorial *
        S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym)) *
        ((LS.r : ℤ) + 1) * S58.prevVal (fun k => LS.symVal (LS.BSym (k + 1))) j <
      LS.symVal (LS.BSym (j + 1)) := by
    intro j hj
    have hR4F_lt_2G : R4 * F < 2 ^ Gstar := by
      have h1 : R4 * F ≤ R4 ^ 2 := by
        have hFR4 : F ≤ R4 := le_trans hF_le_R3 hR3_lt_R4.le
        nlinarith only [hFR4]
      have h2 : R4 ^ 2 < R5 := by
        rw [hR5_eq, LS.Rs_succ 4, ← hR4_eq]
        exact pow_lt_E hR4_16
          (le_trans (le_of_eq (pow_one R4).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (two_le_pow9 hR4_16)
      exact lt_trans (lt_of_le_of_lt h1 h2) (lt_trans hR5_lt_G Nat.lt_two_pow_self)
    have hHc_pos : (0 : ℤ) < (Fintype.card (Option LS.Sym)).factorial *
        S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym) := by
      have := T.one_le_Hc (R := LS.Rs 3)
      unfold S58.TruncData.Hc at this
      exact lt_of_lt_of_le zero_lt_one this
    have hprev_eq : S58.prevVal (fun k => LS.symVal (LS.BSym (k + 1))) j =
        if j = 0 then 1 else (LS.Bi j : ℤ) := by
      unfold S58.prevVal
      split_ifs with h0
      · rfl
      · dsimp only
        rw [show j - 1 + 1 = j by omega]
        exact LS.symVal_BSym (by omega) (by omega)
    rw [hprev_eq, LS.symVal_BSym (by omega) (by omega), LS.hBi_eq (j + 1) (by omega) (by omega)]
    have hLge : Gstar ≤ LS.L (j + 1) := hGstar_eq ▸ LS.hL_ge (j + 1) (by omega) (by omega)
    have h2G_le : 2 ^ Gstar ≤ 2 ^ LS.L (j + 1) := Nat.pow_le_pow_right (by norm_num) hLge
    have hH_le : (Fintype.card (Option LS.Sym)).factorial *
        S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym) < (R4 : ℤ) := hHc_lt_R4
    have hr1 : ((LS.r : ℤ) + 1) ≤ (F : ℤ) := by exact_mod_cast (show LS.r + 1 ≤ F by omega)
    have hprod_lt : ((Fintype.card (Option LS.Sym)).factorial *
        S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym)) * ((LS.r : ℤ) + 1) <
        ((2 ^ Gstar : ℕ) : ℤ) := by
      have h1 : ((Fintype.card (Option LS.Sym)).factorial *
          S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym)) * ((LS.r : ℤ) + 1) <
          (R4 : ℤ) * (F : ℤ) := by
        have hpos1 : (0 : ℤ) < (LS.r : ℤ) + 1 := by omega
        have hle1 : ((Fintype.card (Option LS.Sym)).factorial *
            S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym)) * ((LS.r : ℤ) + 1) ≤
            ((Fintype.card (Option LS.Sym)).factorial *
              S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym)) * (F : ℤ) :=
          mul_le_mul_of_nonneg_left hr1 hHc_pos.le
        have hlt2 : ((Fintype.card (Option LS.Sym)).factorial *
            S58.entBound (LS.Rs 3) ^ Fintype.card (Option LS.Sym)) * (F : ℤ) <
            (R4 : ℤ) * (F : ℤ) :=
          mul_lt_mul_of_pos_right hH_le (by exact_mod_cast (show 0 < F by omega))
        exact lt_of_le_of_lt hle1 hlt2
      exact lt_trans h1 (by exact_mod_cast hR4F_lt_2G)
    split_ifs with h0
    · rw [mul_one]
      have hApos : 1 ≤ LS.Ai (j + 1) := LS.hAi_pos (j + 1) (by omega) (by omega)
      have hnat : 2 ^ Gstar ≤ 2 ^ LS.L (j + 1) * LS.Ai (j + 1) :=
        le_trans h2G_le (Nat.le_mul_of_pos_right _ hApos)
      exact lt_of_lt_of_le hprod_lt (by exact_mod_cast hnat)
    · have hBj_pos : (0 : ℤ) < (LS.Bi j : ℤ) := by
        rw [LS.hBi_eq j (by omega) (by omega)]
        exact_mod_cast Nat.mul_pos (Nat.two_pow_pos _) (LS.hAi_pos j (by omega) (by omega))
      have hBj_le : LS.Bi j ≤ LS.Ai (j + 1) := LS.hBi_le_Ai j (by omega) (by omega)
      have h1 := mul_lt_mul_of_pos_right hprod_lt hBj_pos
      have h2 : ((2 ^ Gstar : ℕ) : ℤ) * (LS.Bi j : ℤ) ≤
          ((2 ^ LS.L (j + 1) * LS.Ai (j + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul h2G_le hBj_le
      exact lt_of_lt_of_le h1 h2
  obtain ⟨C, hnone, hB0⟩ := S58.coords_of_scale_sep LS.symVal (LS.Rs 3) LS.r
    (fun k => LS.BSym (k + 1))
    (fun a ha b hb heq => by
      simp only [Set.mem_Iio] at ha hb
      have := LS.BSym_inj (by omega) (by omega) (by omega) (by omega) heq
      omega)
    hsep
  have hB : ∀ j, 1 ≤ j → j ≤ LS.r → some (T.B j) ∈ C.Bs := by
    intro j hj1 hjr
    have := hB0 (j - 1) (by omega)
    simpa [T, toTruncData, show j - 1 + 1 = j by omega] using this
  have hBinj : ∀ p q, 1 ≤ p → p ≤ T.r → 1 ≤ q → q ≤ T.r → T.B p = T.B q → p = q :=
    fun p q hp1 hpr hq1 hqr h => LS.BSym_inj hp1 hpr hq1 hqr h
  -- 3. (17) 正性 `good_all`
  have hA1_lt_R1 : LS.Ai 1 < R1 := by
    rw [hR1_eq, LS.Rs_succ 0, LS.Rs_zero]; exact LS.hAi1_lt
  have hA1R : |T.val (T.A 1)| + 1 ≤ (LS.Rs 3 : ℤ) := by
    have hv : T.val (T.A 1) = (LS.Ai 1 : ℤ) := LS.symVal_ASym le_rfl (by omega)
    rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]
    have : LS.Ai 1 + 1 ≤ LS.Rs 3 := by rw [← hR3_eq]; omega
    exact_mod_cast this
  have hA1_pos : 0 < T.val (T.A 1) := T.A_pos 1 le_rfl (by omega)
  have hgood : ∀ j, 1 ≤ j → j ≤ T.r + 1 → T.Good C j :=
    T.good_all hnone hB Bd hA1R
  -- 4. 构造 CmpHyp 与 Vec18Out
  have hg_cond :
      3 ^ LS.r * |T.val (T.A 1)| * T.Hc (LS.Rs 3) ^ LS.r +
        T.Hc (LS.Rs 3) ^ LS.r * (1 + (IncPairs.card : ℤ)) < (2 : ℤ) ^ R5 := by
    have hHc_pos : (0 : ℤ) ≤ T.Hc (LS.Rs 3) := by linarith [T.one_le_Hc (R := LS.Rs 3)]
    have hA1_eq : |T.val (T.A 1)| = (LS.Ai 1 : ℤ) := by
      have hv : T.val (T.A 1) = (LS.Ai 1 : ℤ) := LS.symVal_ASym le_rfl (by omega)
      rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]
    have h1 : 3 ^ LS.r * LS.Ai 1 * R4 ^ LS.r + R4 ^ LS.r * (1 + IncPairs.card) < 2 ^ R5 := by
      have h3r : 3 ^ LS.r ≤ R4 ^ LS.r := Nat.pow_le_pow_left (by omega) _
      have hAi : LS.Ai 1 < R4 := lt_trans hA1_lt_R1 (lt_trans hR1_lt_R3 hR3_lt_R4)
      have hInc : 1 + IncPairs.card ≤ R4 := by
        have hFR4 : F ≤ R4 := le_trans hF_le_R3 hR3_lt_R4.le; omega
      have hprod : 3 ^ LS.r * LS.Ai 1 * R4 ^ LS.r + R4 ^ LS.r * (1 + IncPairs.card) ≤
          2 * R4 * R4 ^ (2 * LS.r) := by
        have hA : 3 ^ LS.r * LS.Ai 1 * R4 ^ LS.r ≤ R4 * R4 ^ (2 * LS.r) := by
          calc 3 ^ LS.r * LS.Ai 1 * R4 ^ LS.r
              ≤ R4 ^ LS.r * R4 * R4 ^ LS.r :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul h3r hAi.le)
            _ = R4 * (R4 ^ LS.r * R4 ^ LS.r) := by ring
            _ = R4 * R4 ^ (2 * LS.r) := by rw [← pow_add, two_mul]
        have hB' : R4 ^ LS.r * (1 + IncPairs.card) ≤ R4 * R4 ^ (2 * LS.r) := by
          have hr1 : R4 ^ LS.r ≤ R4 ^ (2 * LS.r) := Nat.pow_le_pow_right (by omega) (by omega)
          calc R4 ^ LS.r * (1 + IncPairs.card) ≤ R4 ^ (2 * LS.r) * R4 := Nat.mul_le_mul hr1 hInc
            _ = R4 * R4 ^ (2 * LS.r) := mul_comm _ _
        calc 3 ^ LS.r * LS.Ai 1 * R4 ^ LS.r + R4 ^ LS.r * (1 + IncPairs.card)
            ≤ R4 * R4 ^ (2 * LS.r) + R4 * R4 ^ (2 * LS.r) := Nat.add_le_add hA hB'
          _ = 2 * R4 * R4 ^ (2 * LS.r) := by ring
      have hle2 : 2 * R4 * R4 ^ (2 * LS.r) ≤ R4 ^ (2 * LS.r + 2) := by
        have : 2 * R4 ≤ R4 ^ 2 := by nlinarith only [hR4_16]
        calc 2 * R4 * R4 ^ (2 * LS.r) ≤ R4 ^ 2 * R4 ^ (2 * LS.r) := Nat.mul_le_mul_right _ this
          _ = R4 ^ (2 * LS.r + 2) := by rw [← pow_add, add_comm]
      have hltE : R4 ^ (2 * LS.r + 2) < R5 := by
        rw [hR5_eq, LS.Rs_succ 4, ← hR4_eq]
        have hFR4 : F ≤ R4 := le_trans hF_le_R3 hR3_lt_R4.le
        exact pow_lt_E hR4_16
          (le_trans (le_of_eq (pow_one R4).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (by
            have h1 : 2 * LS.r + 2 ≤ 2 * R4 + 2 := by omega
            have h2 : 2 * R4 + 2 ≤ R4 ^ 9 := by
              have : R4 ^ 2 ≤ R4 ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
              nlinarith only [hR4_16, this]
            omega)
      exact lt_trans (lt_of_le_of_lt (le_trans hprod hle2) hltE) Nat.lt_two_pow_self
    rw [hA1_eq]
    have hpow : T.Hc (LS.Rs 3) ^ LS.r ≤ (R4 : ℤ) ^ LS.r :=
      pow_le_pow_left₀ hHc_pos hHc_lt_R4.le _
    have h2 : 3 ^ LS.r * (LS.Ai 1 : ℤ) * T.Hc (LS.Rs 3) ^ LS.r +
        T.Hc (LS.Rs 3) ^ LS.r * (1 + (IncPairs.card : ℤ)) ≤
        3 ^ LS.r * (LS.Ai 1 : ℤ) * (R4 : ℤ) ^ LS.r +
        (R4 : ℤ) ^ LS.r * (1 + (IncPairs.card : ℤ)) := by
      have hAi_nn : (0 : ℤ) ≤ (LS.Ai 1 : ℤ) := Int.natCast_nonneg _
      have hInc_nn : (0 : ℤ) ≤ 1 + (IncPairs.card : ℤ) := add_nonneg zero_le_one (Int.natCast_nonneg _)
      have h3_nn : (0 : ℤ) ≤ 3 ^ LS.r * (LS.Ai 1 : ℤ) := mul_nonneg (pow_nonneg (by norm_num) _) hAi_nn
      exact add_le_add (mul_le_mul_of_nonneg_left hpow h3_nn) (mul_le_mul_of_nonneg_right hpow hInc_nn)
    have h1Z : (3 : ℤ) ^ LS.r * (LS.Ai 1 : ℤ) * (R4 : ℤ) ^ LS.r +
        (R4 : ℤ) ^ LS.r * (1 + (IncPairs.card : ℤ)) < (2 : ℤ) ^ R5 := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 h1Z
  have hspan_lt_R6 : (3 ^ T.r + IncPairs.card + 1) * R5 < R6 := by
    have h1 : 3 ^ LS.r + IncPairs.card + 1 ≤ R5 := by
      have h3r : 3 ^ LS.r < R1 := by
        have hlt : 3 ^ LS.r < 2 ^ (F ^ 3) := by
          calc 3 ^ LS.r ≤ 4 ^ LS.r := Nat.pow_le_pow_left (by norm_num) _
            _ = (2 ^ 2) ^ LS.r := by norm_num
            _ = 2 ^ (2 * LS.r) := (pow_mul 2 2 _).symm
            _ < 2 ^ (F ^ 3) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith only [hF16, hF3_ge, hr_lt])
        have h2F3 : 2 ^ (F ^ 3) < R1 := by
          rw [hR1_eq, LS.Rs_succ 0, LS.Rs_zero, ← hF_eq]
          exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
        exact lt_trans hlt h2F3
      have hR1_R5 : R1 < R5 := lt_trans hR1_lt_R3 (lt_trans hR3_lt_R4 hR4_lt_R5)
      have hF_R5 : F < R5 := lt_of_le_of_lt hF_le_R3 (lt_trans hR3_lt_R4 hR4_lt_R5)
      have h2R1 : 2 * R1 < R5 := by
        have h16 : 16 ≤ R1 := hR1_eq ▸ LS.sixteen_le_Rs 1
        have : 2 * R1 < LS.Rs 2 := by
          rw [LS.Rs_succ 1, ← hR1_eq]
          have : 2 * R1 < 2 ^ R1 := by
            have : ∀ k ≥ 4, 2 * k < 2 ^ k := by
              intro k hk
              induction k with
              | zero => omega
              | succ m ih =>
                by_cases hm : m < 4
                · have hm3 : m = 3 := by omega
                  subst hm3
                  norm_num
                · have := ih (by omega)
                  rw [pow_succ]
                  omega
            exact this R1 (by omega)
          exact lt_trans this (two_pow_lt_E (lt_of_lt_of_le (by nlinarith only [h16] : R1 < R1 ^ 2)
            (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 20))))
        exact lt_of_lt_of_le this (by rw [hR5_eq]; exact LS.Rs_mono (by norm_num))
      have hF_R1 : F < R1 := by rw [hF_eq, hR1_eq, ← LS.Rs_zero]; exact LS.Rs_lt (by norm_num)
      omega
    have h2 : R5 * R5 < R6 := by
      rw [hR6_eq, LS.Rs_succ 5, ← hR5_eq]
      rw [← pow_two]
      exact pow_lt_E hR5_16
        (le_trans (le_of_eq (pow_one R5).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
        (two_le_pow9 hR5_16)
    calc (3 ^ T.r + IncPairs.card + 1) * R5 ≤ R5 * R5 := Nat.mul_le_mul_right R5 h1
      _ < R6 := h2
  have hGbig : F ^ 3 + (3 ^ T.r + IncPairs.card + 1) * R5 < Gstar := by
    have hF3_R6 : F ^ 3 < R6 := by
      have : F ^ 3 < 2 ^ (F ^ 3) := Nat.lt_two_pow_self
      have h2F3 : 2 ^ (F ^ 3) < R1 := by
        rw [hR1_eq, LS.Rs_succ 0, LS.Rs_zero, ← hF_eq]
        exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
      exact lt_trans this (lt_trans h2F3 (lt_trans hR1_lt_R3 (lt_trans hR3_lt_R4 (lt_trans hR4_lt_R5 hR5_lt_R6))))
    have h2R6 : 2 * R6 < Gstar := by
      have h16 : 16 ≤ R6 := hR6_eq ▸ LS.sixteen_le_Rs 6
      have h1 : 2 * R6 < LS.Rs 7 := by
        rw [LS.Rs_succ 6, ← hR6_eq]
        have : 2 * R6 ≤ R6 ^ 2 := by nlinarith only [h16]
        exact lt_of_le_of_lt this (pow_lt_E h16
          (le_trans (le_of_eq (pow_one R6).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (two_le_pow9 h16))
      exact lt_of_lt_of_le h1 (by rw [hGstar_eq, ← LS.Rs_20]; exact LS.Rs_mono (by norm_num))
    omega
  have hcbig : 6 * F ^ 3 + 8 * ((3 ^ T.r + IncPairs.card + 1) * R5) < Scholz.c := by
    have hG_c : Gstar < Scholz.c := hGstar_eq ▸ LS.Gstar_lt_c
    have h10G : 10 * Gstar < Scholz.c := by
      have h16 : 16 ≤ Gstar := by
        rw [hGstar_eq, ← LS.Rs_20]; exact LS.sixteen_le_Rs 20
      have h1 : 10 * Gstar < Scholz.E Gstar := by
        have : 10 * Gstar ≤ Gstar ^ 2 := by nlinarith only [h16]
        exact lt_of_le_of_lt this (pow_lt_E h16
          (le_trans (le_of_eq (pow_one Gstar).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (two_le_pow9 h16))
      exact lt_trans h1 (lt_trans (hGstar_eq ▸ LS.E_Gstar_lt_T) T_lt_c)
    omega
  have hF3_hyp : |((T.expData C).u T.r : ℤ) - (Scholz.c : ℤ)| ≤ (F ^ 3 : ℕ) := by
    have hu_eq : (T.expData C).u T.r = ∑ i ∈ Finset.Icc 1 LS.r, LS.L i := by
      have hgen : ∀ k, (T.expData C).u k = ∑ i ∈ Finset.Icc 1 k, LS.L i := by
        intro k
        induction k with
        | zero => simp [S58.ExpData.u]
        | succ k ih =>
          rw [S58.ExpData.u_succ, ih, Finset.sum_Icc_succ_top (by omega)]
          rfl
      exact hgen LS.r
    rw [hu_eq, ← hc, hF_eq]
    exact LS.hsum_L
  have hyp := T.cmpHyp hnone hB hBinj hgood hA1_pos
    (n := Scholz.n) (c := Scholz.c) (Inc := IncPairs) (ex := fun x => alpha x.1 + beta x.2)
    (G := Gstar) (F3 := F ^ 3) (g := R5)
    (by change LS.symVal (LS.ASym (LS.r + 1)) = _; rw [LS.symVal_ASym (by omega) le_rfl, LS.hAi_top, hn])
    rfl
    (fun i hi1 hir => hGstar_eq ▸ LS.hL_ge i hi1 hir)
    hF3_hyp
    (fun x _ => four_mul_expo_lt_c x)
    hg_cond hGbig hcbig
  -- 5. 调用 vec18 得到 Vec18Out
  have hQb_lt_R11 : S58.Qb LS.r R10 < (R11 : ℤ) := by
    have hent : S58.entBound R10 = (R10 : ℤ) := by
      unfold S58.entBound; exact max_eq_left (by omega)
    have hcard2 : Fintype.card (Option (S58.Sym2 LS.r)) ≤ R10 ^ 4 := by
      have h2 : Fintype.card (Option (S58.Sym2 LS.r)) =
          1 + (Scholz.m + Scholz.m + (LS.r + 1) + (LS.r + 1) + 1) := by
        have hP : Fintype.card PLab = Scholz.m := card_PLab
        have hL : Fintype.card LLab = Scholz.m := by simp [LLab, card_Ln, Scholz.m]
        rw [Fintype.card_option]
        change (Fintype.card ((Fin (LS.r + 1) ⊕ Fin (LS.r + 1)) ⊕ ((PLab ⊕ LLab) ⊕ Fin 1))) + 1 = _
        simp only [Fintype.card_sum, Fintype.card_fin, hP, hL]
        ring
      have hF_R10 : F ≤ R10 := le_trans hF_le_R3 (le_trans hR3_lt_R4.le
        (le_trans hR4_lt_R5.le (le_trans hR5_lt_R6.le hR6_lt_R10.le)))
      have h1 : 1 + (Scholz.m + Scholz.m + (LS.r + 1) + (LS.r + 1) + 1) ≤ 5 * F := by
        omega
      have h3 : 5 * F ≤ R10 ^ 4 := by
        have : R10 ^ 2 ≤ R10 ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        nlinarith only [hF_R10, hR10_16, this]
      omega
    have hnat : (Fintype.card (Option (S58.Sym2 LS.r))).factorial *
        R10 ^ (Fintype.card (Option (S58.Sym2 LS.r))) < R11 := by
      rw [hR11_eq, LS.Rs_succ 10, ← hR10_eq]
      exact fact_mul_pow_lt_E hR10_16 hcard2
        (le_trans (le_of_eq (pow_one R10).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
    unfold S58.Qb
    rw [hent]
    exact_mod_cast hnat
  have hR10_ge : 5 + S58.ExpData.spanB LS.r IncPairs R5 ≤ R10 := by
    unfold S58.ExpData.spanB
    have hsp : (3 ^ LS.r + IncPairs.card + 1) * R5 < R6 := hspan_lt_R6
    have h7 : R6 < LS.Rs 7 := by rw [hR6_eq]; exact LS.Rs_lt (by norm_num)
    have h8 : LS.Rs 7 < LS.Rs 8 := LS.Rs_lt (by norm_num)
    have h9 : LS.Rs 8 < LS.Rs 9 := LS.Rs_lt (by norm_num)
    have h10 : LS.Rs 9 < R10 := by rw [hR10_eq]; exact LS.Rs_lt (by norm_num)
    omega
  have hT_sep : S58.Qb LS.r R10 * (((2 * Scholz.m + 1 : ℕ) : ℤ) + 1) < (Scholz.T : ℤ) := by
    have hQb_pos : (0 : ℤ) ≤ S58.Qb LS.r R10 := by
      unfold S58.Qb
      have h1 : (0 : ℤ) ≤ S58.entBound R10 := le_trans zero_le_one (le_max_right _ _)
      positivity
    have hnat : R11 * (2 * Scholz.m + 2) < Scholz.T := by
      have h1 : R11 * (2 * Scholz.m + 2) < LS.Rs 12 := by
        have hF_R11 : F ≤ R11 := le_trans hF_le_R3 (le_trans hR3_lt_R4.le
          (le_trans hR4_lt_R5.le (le_trans hR5_lt_R6.le (le_trans hR6_lt_R10.le hR10_lt_R11.le))))
        have h16 : 16 ≤ R11 := hR11_eq ▸ LS.sixteen_le_Rs 11
        have hle : R11 * (2 * Scholz.m + 2) ≤ R11 ^ 3 := by
          have : 2 * Scholz.m + 2 ≤ 2 * R11 := by omega
          have hR11_3 : 16 * R11 ^ 2 ≤ R11 ^ 3 := by
            rw [show R11 ^ 3 = R11 * R11 ^ 2 by ring]; exact Nat.mul_le_mul_right _ h16
          nlinarith only [h16, this, hR11_3]
        rw [LS.Rs_succ 11, ← hR11_eq]
        exact lt_of_le_of_lt hle (pow_lt_E h16
          (le_trans (le_of_eq (pow_one R11).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (three_le_pow9 h16))
      have h12 : LS.Rs 12 ≤ Gstar := by
        rw [hGstar_eq, ← LS.Rs_20]; exact LS.Rs_mono (by norm_num)
      exact lt_trans (lt_of_lt_of_le h1 h12) (hGstar_eq ▸ LS.Gstar_lt_T)
    have hstep : S58.Qb LS.r R10 * (((2 * Scholz.m + 1 : ℕ) : ℤ) + 1) ≤
        (R11 : ℤ) * ((2 * Scholz.m + 2 : ℕ) : ℤ) := by
      have hle : (((2 * Scholz.m + 1 : ℕ) : ℤ) + 1) = ((2 * Scholz.m + 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hle]
      exact mul_le_mul_of_nonneg_right hQb_lt_R11.le (Int.natCast_nonneg _)
    exact lt_of_le_of_lt hstep (by exact_mod_cast hnat)
  have hG_sep : 2 * S58.Qb LS.r R10 < (Gstar : ℤ) := by
    have h16 : 16 ≤ R11 := hR11_eq ▸ LS.sixteen_le_Rs 11
    have h2 : 2 * R11 < Gstar := by
      have h1 : 2 * R11 < LS.Rs 12 := by
        rw [LS.Rs_succ 11, ← hR11_eq]
        have : 2 * R11 ≤ R11 ^ 2 := by nlinarith only [h16]
        exact lt_of_le_of_lt this (pow_lt_E h16
          (le_trans (le_of_eq (pow_one R11).symm) (Nat.pow_le_pow_right (by omega) (by norm_num)))
          (two_le_pow9 h16))
      exact lt_of_lt_of_le h1 (by rw [hGstar_eq, ← LS.Rs_20]; exact LS.Rs_mono (by norm_num))
    have h2Z : 2 * (R11 : ℤ) < (Gstar : ℤ) := by exact_mod_cast h2
    linarith only [hQb_lt_R11, h2Z]
  obtain ⟨V⟩ := S58.vec18 (T.expData C) hyp rfl R10 hR10_ge hT_sep hG_sep
  -- 6. 每列在 Hset 中必有至少一个非普通 F 门，从而列数 ≤ 2^300 K
  have hcol_nonOrd : ∀ i ∈ (S58.Hset (T.expData C) LS.r).image Prod.snd,
      ∃ q, LS.bIdx i ≤ q ∧ q < LS.endOf i ∧ ¬ P.Ord q := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨he1, he2, hepos⟩ := S58.mem_Hset.mp he
    have hi1 : 1 ≤ e.2 := by omega
    by_contra hall
    push Not at hall
    -- [bIdx e.2, endOf e.2) 全为 Ord ⇒ Ai (e.2 + 1) = 2^d * Bi e.2
    have hR_step : ∀ d, d ≤ LS.endOf e.2 - LS.bIdx e.2 →
        P.Rval (LS.bIdx e.2 + d) = (1 / 2 : ℝ) ^ (2 ^ d * LS.Bi e.2) := by
      intro d
      induction d with
      | zero =>
        intro _; simp [LS.hRval_b e.2 hi1 he2]
      | succ d ih =>
        intro hd
        have hih := ih (by omega)
        have hq_ord : P.Ord (LS.bIdx e.2 + d) := hall (LS.bIdx e.2 + d) (by omega) (by omega)
        have hspec := P.Ord_spec hq_ord
        have hw1 := hspec.2.2.2.1
        have hw2 := hspec.2.2.2.2
        have hw_eq : P.wexp (LS.bIdx e.2 + d) = 2 ^ d * LS.Bi e.2 := by
          have heq : (1 / 2 : ℝ) ^ P.wexp (LS.bIdx e.2 + d) = (1 / 2 : ℝ) ^ (2 ^ d * LS.Bi e.2) :=
            hw1.symm.trans hih
          have h1 := half_pow_le_iff.mp (le_of_eq heq)
          have h2 := half_pow_le_iff.mp (le_of_eq heq.symm)
          omega
        rw [show LS.bIdx e.2 + (d + 1) = LS.bIdx e.2 + d + 1 by omega, hw2, hw_eq, ← pow_mul]
        congr 1; rw [pow_succ]; ring
    set d := LS.endOf e.2 - LS.bIdx e.2
    have hbe := LS.bIdx_le_endOf hi1 he2
    have hRend := hR_step d le_rfl
    rw [show LS.bIdx e.2 + d = LS.endOf e.2 by omega, LS.Rval_endOf he2] at hRend
    have hAi_eq : LS.Ai (e.2 + 1) = 2 ^ d * LS.Bi e.2 := by
      have h1 := half_pow_le_iff.mp (le_of_eq hRend)
      have h2 := half_pow_le_iff.mp (le_of_eq hRend.symm)
      omega
    -- d < F^2 ⇒ 2^d < R1 < R3 ⇒ A(e.2+1) - 2^d B(e.2) ∈ SRZ val (Rs 3)
    have hd_lt : d < F ^ 2 := by
      have hsub : Finset.Ico (LS.bIdx e.2) (LS.endOf e.2) ⊆ LS.NonLong := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
        have hqN : q < P.C.nF 10 := lt_of_lt_of_le hq2 (LS.endOf_le_nF he2)
        refine (LS.mem_NonLong).mpr ⟨hqN, fun j hj1 hjr ⟨hja, hjb⟩ => ?_⟩
        rcases le_or_gt j e.2 with hle | hgt
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · omega
          · have h1 := LS.hbIdx_le_next j hj1 (by omega)
            have h2 : LS.aIdx (j + 1) ≤ LS.aIdx e.2 := by
              rcases eq_or_lt_of_le (show j + 1 ≤ e.2 by omega) with heq | hlt'
              · rw [heq]
              · exact le_of_lt (LS.haIdx_strict (j + 1) e.2 (by omega) hlt' he2)
            have h3 := P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem e.2 hi1 he2)).1
            rw [← LS.hbIdx_eq e.2 hi1 he2] at h3
            omega
        · have hend : LS.endOf e.2 = LS.aIdx (e.2 + 1) := by
            unfold endOf; rw [if_neg (by omega)]
          rw [hend] at hq2
          have hle : LS.aIdx (e.2 + 1) ≤ LS.aIdx j := by
            rcases eq_or_lt_of_le (show e.2 + 1 ≤ j by omega) with heq | hlt'
            · rw [heq]
            · exact le_of_lt (LS.haIdx_strict (e.2 + 1) j (by omega) hlt' hjr)
          omega
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      have hNL := LS.card_NonLong_lt
      rw [← hF_eq] at hNL
      omega
    have h2d_le : (2 ^ d : ℤ) ≤ (LS.Rs 3 : ℤ) := by
      have h1 : 2 ^ d < 2 ^ (F ^ 3) :=
        Nat.pow_lt_pow_right (by norm_num) (by nlinarith only [hd_lt, hF16, hF3_ge])
      have h2 : 2 ^ (F ^ 3) < R1 := by
        rw [hR1_eq, LS.Rs_succ 0, LS.Rs_zero, ← hF_eq]
        exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
      have : 2 ^ d ≤ LS.Rs 3 := by rw [← hR3_eq]; omega
      exact_mod_cast this
    let v : S58.ZV LS.Sym := Pi.single (some (LS.ASym (e.2 + 1))) 1 -
      (2 ^ d : ℤ) • Pi.single (some (LS.BSym e.2)) 1
    have hv_mem : S58.toQ v ∈ S58.relSpace LS.symVal (LS.Rs 3) := by
      apply Submodule.subset_span
      refine ⟨v, ⟨?_, ?_⟩, rfl⟩
      · intro o
        have hne_AB : some (LS.ASym (e.2 + 1)) ≠ some (LS.BSym e.2) := by
          have hc1 : 1 ≤ e.2 + 1 ∧ e.2 + 1 ≤ LS.r + 1 := ⟨by omega, by omega⟩
          have hc2 : 1 ≤ e.2 ∧ e.2 ≤ LS.r := ⟨hi1, he2⟩
          unfold ASym BSym
          rw [dif_pos hc1, dif_pos hc2]
          simp
        simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases ho1 : o = some (LS.ASym (e.2 + 1))
        · subst ho1; simp [hne_AB]; rw [← hR3_eq]; omega
        · by_cases ho2 : o = some (LS.BSym e.2)
          · subst ho2
            simp [Ne.symm hne_AB, abs_of_nonneg (show (0 : ℤ) ≤ 2 ^ d by positivity)]
            exact h2d_le
          · simp [ho1, ho2]
      · simp only [v, S58.evZ_sub, S58.evZ_smul, S58.evZ_single, S58.valO, Option.elim_some]
        rw [LS.symVal_ASym (by omega) (by omega), LS.symVal_BSym hi1 he2, hAi_eq]
        push_cast; ring
    have hcz_zero : ∀ o ∈ C.Bs, o ≠ some (LS.BSym e.2) → C.cz (T.e (T.A (e.2 + 1))) o = 0 := by
      intro o ho hne
      have h0 : C.cz v o = 0 := by
        unfold S58.Coords.cz
        exact C.coord_rel hv_mem ho
      have hv_eq : C.cz v o = C.cz (Pi.single (some (LS.ASym (e.2 + 1))) 1) o -
          (2 ^ d : ℤ) * C.cz (Pi.single (some (LS.BSym e.2)) 1) o := by
        simp only [v, C.cz_sub, C.cz_smul]
      have hBe2 : some (LS.BSym e.2) ∈ C.Bs := hB e.2 hi1 he2
      rw [hv_eq, C.cz_unit hBe2 ho, if_neg (Ne.symm hne)] at h0
      change C.cz (Pi.single (some (LS.ASym (e.2 + 1))) 1) o = 0
      linarith
    -- 矛盾于 hepos : 0 < (T.expData C).h e.1 e.2
    rcases Nat.eq_zero_or_pos e.1 with h0 | hp1
    · rw [h0] at hepos
      have hhe := T.expData_h0 (C := C) hi1 he2
      rw [hhe] at hepos
      have hz := hcz_zero none hnone (by simp)
      change 0 < C.cz (T.e (T.A (e.2 + 1))) none at hepos
      rw [hz] at hepos; exact lt_irrefl 0 hepos
    · have hhe := T.expData_h (C := C) hp1 he1 he2
      rw [hhe] at hepos
      have hne : some (LS.BSym e.1) ≠ some (LS.BSym e.2) := fun h => by
        have := hBinj e.1 e.2 hp1 (by omega) hi1 (by omega) (Option.some_injective _ h)
        omega
      have hz := hcz_zero (some (LS.BSym e.1)) (hB e.1 hp1 (by omega)) hne
      change 0 < C.cz (T.e (T.A (e.2 + 1))) (some (LS.BSym e.1)) at hepos
      rw [hz] at hepos; exact lt_irrefl 0 hepos
  have hcol_card : ((S58.Hset (T.expData C) LS.r).image Prod.snd).card ≤ 2 ^ 300 * P.K := by
    choose fq hfq using hcol_nonOrd
    let S := (S58.Hset (T.expData C) LS.r).image Prod.snd
    have hinj : Set.InjOn (fun i => if h : i ∈ S then fq i h else 0) (S : Set ℕ) := by
      intro i1 hi1 i2 hi2 heq
      have h1 : i1 ∈ S := Finset.mem_coe.mp hi1
      have h2 : i2 ∈ S := Finset.mem_coe.mp hi2
      simp only [h1, h2, ↓reduceDIte] at heq
      obtain ⟨h1a, h1b, -⟩ := hfq i1 h1
      obtain ⟨h2a, h2b, -⟩ := hfq i2 h2
      obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp h2
      have hr1 := (S58.mem_Hset.mp he1).2.1
      have hr2 := (S58.mem_Hset.mp he2).2.1
      rw [heq] at h1a h1b
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hend : LS.endOf e1.2 = LS.aIdx (e1.2 + 1) := by unfold endOf; rw [if_neg (by omega)]
        rw [hend] at h1b
        have hle : LS.aIdx (e1.2 + 1) ≤ LS.aIdx e2.2 := by
          rcases eq_or_lt_of_le (show e1.2 + 1 ≤ e2.2 by omega) with heq' | hlt'
          · rw [heq']
          · exact le_of_lt (LS.haIdx_strict (e1.2 + 1) e2.2 (by omega) hlt' hr2)
        have hlt_ab := P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem e2.2 (by
          have := (S58.mem_Hset.mp he2).1; omega) hr2)).1
        rw [← LS.hbIdx_eq e2.2 (by have := (S58.mem_Hset.mp he2).1; omega) hr2] at hlt_ab
        omega
      · have hend : LS.endOf e2.2 = LS.aIdx (e2.2 + 1) := by unfold endOf; rw [if_neg (by omega)]
        rw [hend] at h2b
        have hle : LS.aIdx (e2.2 + 1) ≤ LS.aIdx e1.2 := by
          rcases eq_or_lt_of_le (show e2.2 + 1 ≤ e1.2 by omega) with heq' | hlt'
          · rw [heq']
          · exact le_of_lt (LS.haIdx_strict (e2.2 + 1) e1.2 (by omega) hlt' hr1)
        have hlt_ab := P.strEnd_gt ((P.mem_Starts).mp (LS.haIdx_mem e1.2 (by
          have := (S58.mem_Hset.mp he1).1; omega) hr1)).1
        rw [← LS.hbIdx_eq e1.2 (by have := (S58.mem_Hset.mp he1).1; omega) hr1] at hlt_ab
        omega
    have hmap : Set.MapsTo (fun i => if h : i ∈ S then fq i h else 0) (S : Set ℕ)
        (((Finset.range (P.C.nF 10)).filter (fun q => ¬ P.Ord q)) : Set ℕ) := by
      intro i hi
      have hi' : i ∈ S := Finset.mem_coe.mp hi
      simp only [hi', ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi'
      obtain ⟨-, hqb, hno⟩ := hfq e.2 hi'
      exact ⟨lt_of_lt_of_le hqb (LS.endOf_le_nF (S58.mem_Hset.mp he).2.1), hno⟩
    have hc1 := Finset.card_le_card_of_injOn _ hmap hinj
    rw [← P.card_NonOrdF_eq] at hc1
    exact le_trans hc1 P.card_NonOrdF_le
  -- 7. 定义 i0、证明 2 ≤ i0、Low T C i0 与 ColHyp
  have hHne : (S58.Hset (T.expData C) LS.r).Nonempty := by
    obtain ⟨x, hx⟩ := IncPairs_nonempty
    obtain ⟨e, he, -⟩ := V.h18b x hx
    exact ⟨e, he⟩
  have hCne : ((S58.Hset (T.expData C) LS.r).image Prod.snd).Nonempty := hHne.image _
  let i0 := ((S58.Hset (T.expData C) LS.r).image Prod.snd).min' hCne
  have hi0_mem : i0 ∈ (S58.Hset (T.expData C) LS.r).image Prod.snd := Finset.min'_mem _ hCne
  obtain ⟨e0, he0, hi0_eq⟩ := Finset.mem_image.mp hi0_mem
  have hi0_1 : 1 ≤ i0 := by
    have := S58.mem_Hset.mp he0; omega
  have hi0_r : i0 ≤ LS.r := by
    have := S58.mem_Hset.mp he0; omega
  have hrc : ∀ e ∈ S58.Hset (T.expData C) LS.r, e.1 < i0 ∧ i0 ≤ e.2 := by
    intro e he
    refine ⟨?_, Finset.min'_le _ e.2 (Finset.mem_image_of_mem _ he)⟩
    have := S58.Hset_row_lt_col (T.expData C) hyp e he e0 he0
    omega
  -- 证 2 ≤ i0：若 i0 = 1，则所有 e ∈ Hset 有 e.1 = 0，从而 IncPairs 单射进 Hset.image snd，矛盾
  have hi02 : 2 ≤ i0 := by
    by_contra hlt
    have hi0_eq1 : i0 = 1 := by omega
    have hpick : ∀ x ∈ IncPairs, ∃ i ∈ (S58.Hset (T.expData C) LS.r).image Prod.snd,
        V.vb i = Pi.single (S58.symA LS.r x.1) 1 + Pi.single (S58.symB LS.r x.2) 1 := by
      intro x hx
      obtain ⟨e, he, hsum⟩ := V.h18b x hx
      have he1_0 : e.1 = 0 := by have := (hrc e he).1; omega
      rw [he1_0, V.hu0, zero_add] at hsum
      exact ⟨e.2, Finset.mem_image_of_mem _ he, hsum⟩
    choose fi hfi using hpick
    have hinj : Set.InjOn (fun x => if h : x ∈ IncPairs then fi x h else 0)
        (IncPairs : Set (PLab × LLab)) := by
      intro x1 hx1 x2 hx2 heq
      have h1 : x1 ∈ IncPairs := Finset.mem_coe.mp hx1
      have h2 : x2 ∈ IncPairs := Finset.mem_coe.mp hx2
      simp only [h1, h2, ↓reduceDIte] at heq
      have hv1 := (hfi x1 h1).2
      have hv2 := (hfi x2 h2).2
      rw [heq] at hv1
      have hsum := hv1.symm.trans hv2
      have hx1a : x1.1 = x2.1 := by
        by_contra hne
        have hneA : S58.symA LS.r x1.1 ≠ S58.symA LS.r x2.1 := fun h => hne (S58.symA_injective LS.r h)
        have h3 : (Pi.single (S58.symA LS.r x1.1) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symA LS.r x1.1) +
            (Pi.single (S58.symB LS.r x1.2) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symA LS.r x1.1) =
            (Pi.single (S58.symA LS.r x2.1) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symA LS.r x1.1) +
            (Pi.single (S58.symB LS.r x2.2) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symA LS.r x1.1) :=
          congrFun hsum (S58.symA LS.r x1.1)
        simp [Pi.single_apply, hneA, S58.symA_ne_symB] at h3
      have hx1b : x1.2 = x2.2 := by
        by_contra hne
        have hneB : S58.symB LS.r x1.2 ≠ S58.symB LS.r x2.2 := fun h => hne (S58.symB_injective LS.r h)
        have hBA1 : S58.symB LS.r x1.2 ≠ S58.symA LS.r x1.1 := (S58.symA_ne_symB LS.r x1.1 x1.2).symm
        have hBA2 : S58.symB LS.r x1.2 ≠ S58.symA LS.r x2.1 := (S58.symA_ne_symB LS.r x2.1 x1.2).symm
        have h3 : (Pi.single (S58.symA LS.r x1.1) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symB LS.r x1.2) +
            (Pi.single (S58.symB LS.r x1.2) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symB LS.r x1.2) =
            (Pi.single (S58.symA LS.r x2.1) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symB LS.r x1.2) +
            (Pi.single (S58.symB LS.r x2.2) (1 : ℚ) : Option (S58.Sym2 LS.r) → ℚ) (S58.symB LS.r x1.2) :=
          congrFun hsum (S58.symB LS.r x1.2)
        simp [Pi.single_apply, hneB, hBA1, hBA2] at h3
      exact Prod.ext hx1a hx1b
    have hcard_le := Finset.card_le_card_of_injOn
      (fun x => if h : x ∈ IncPairs then fi x h else 0)
      (fun x hx => by
        have hx' : x ∈ IncPairs := Finset.mem_coe.mp hx
        simp only [hx', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hfi x hx').1) hinj
    have hlt_K : 2 ^ 300 * P.K < IncPairs.card := by
      rw [hK]; exact two_pow_300_mul_K_lt_IncPairs
    omega
  -- Low T C i0
  have hLow : T.Low C i0 := by
    refine ⟨hnone, hB, hBinj, hgood, hi0_1, hi0_r, ?_⟩
    intro j hj1 hjlt o ho hne
    have hGj := hgood (j + 1) (by omega) (by omega)
    by_cases hon : o = none
    · subst hon
      have hnn := hGj.2.1 none hnone
      by_contra hnz
      have hpos : 0 < C.cz (T.e (T.A (j + 1))) none := lt_of_le_of_ne hnn (Ne.symm hnz)
      have hmem : (0, j) ∈ S58.Hset (T.expData C) LS.r := by
        rw [S58.mem_Hset]
        dsimp only
        refine ⟨by omega, by omega, ?_⟩
        rw [T.expData_h0 (C := C) hj1 (by omega)]; exact hpos
      have := (hrc (0, j) hmem).2
      omega
    · by_cases hoP : o ∈ T.PosSet (j + 1)
      · obtain ⟨p, hp1, hp2, rfl⟩ := T.mem_PosSet.mp hoP
        have hp_lt : p < j := by
          rcases eq_or_lt_of_le hp2 with heq | hlt
          · have : p = j := by omega
            subst this; exact absurd rfl hne
          · omega
        have hnn := hGj.2.1 _ ho
        by_contra hnz
        have hpos : 0 < C.cz (T.e (T.A (j + 1))) (some (T.B p)) := lt_of_le_of_ne hnn (Ne.symm hnz)
        have hmem : (p, j) ∈ S58.Hset (T.expData C) LS.r := by
          rw [S58.mem_Hset]
          dsimp only
          refine ⟨hp_lt, by omega, ?_⟩
          rw [T.expData_h (C := C) hp1 hp_lt (by omega)]; exact hpos
        have := (hrc (p, j) hmem).2
        omega
      · exact hGj.1 o ho hon hoP
  -- ColHyp C i0 i
  have hColHyp : ∀ i, i0 ≤ i → i ≤ LS.r → (0, i) ∉ S58.Hset (T.expData C) LS.r →
      T.ColHyp C i0 i := by
    intro i hi0i hir h0not
    have hi1 : 1 ≤ i := by omega
    have hGi := hgood (i + 1) (by omega) (by omega)
    refine ⟨hi0i, hir, ?_, ?_⟩
    · have hnn := hGi.2.1 none hnone
      by_contra hnz
      have hpos : 0 < C.cz (T.e (T.A (i + 1))) none := lt_of_le_of_ne hnn (Ne.symm hnz)
      apply h0not
      rw [S58.mem_Hset]
      dsimp only
      refine ⟨by omega, hir, ?_⟩
      rw [T.expData_h0 (C := C) hi1 hir]; exact hpos
    · intro p hp0 hpi
      have hnn := hGi.2.1 _ (hB p (by omega) (by omega))
      by_contra hnz
      have hpos : 0 < C.cz (T.e (T.A (i + 1))) (some (T.B p)) := lt_of_le_of_ne hnn (Ne.symm hnz)
      have hmem : (p, i) ∈ S58.Hset (T.expData C) LS.r := by
        rw [S58.mem_Hset]
        dsimp only
        refine ⟨hpi, hir, ?_⟩
        rw [T.expData_h (C := C) (by omega) hpi hir]; exact hpos
      have := (hrc (p, i) hmem).1
      omega
  exact ⟨⟨Bd, C, hnone, hB, hgood, V, i0, hi02, hi0_r, hLow, hrc, hcol_nonOrd, hcol_card, hColHyp⟩⟩

end LongStr

end Setting

end Scholz
