module

public import Scholz.S2_4.Sec4PathA

@[expose] public section

/-!
# 第 4–8 节链上对象：`Sec4PathB`

在 `Sec4PathA` 的骨架子路径基础上，构造 `PathData` 所需的具体链上类型与性质：
* 节点 `Node`、门 `Gate`、门所在转移 `gateCol`、标记端点 `mkIn`/`mkOut`、外出段端点集 `Ends` 与 `ends_card`；
* 每次转移 `i` 中的极大连续非普通 F 段 `RunEnds i`、`nrun i`、`run i j` 与 `en_rel`；
* 高端短串普通门的小项归属 `shPair`（所属截断与 `2^k` 倍关系、`sh_run`/`sh_en`/`relSpace`）；
* `𝓛`-子路径类型 `LPath`（`Ω`）及其 `dl`、`dl_self`、`dl_coef`、`dl_val`、`concat`、`Lsrc`/`Lsnk`/`Lpath_far`/`Lfull`；
* 外出段类型 `Exc`（`Ξ`）及其 `dx`、`slots`、`last`、`excCol`、`intNodes`、`unique_of_no_Xh`、`dx_Δ`、`Δ_slots`、`endObs`。
-/

namespace Scholz

open Finset Chain

namespace Setting

variable {P : Setting}

lemma Special_pos_le_N (P : Setting) {x : ℕ} (hx : x ∈ P.Special) : 0 < x ∧ x ≤ P.C.N := by
  classical
  unfold Setting.Special at hx
  rcases Finset.mem_union.mp hx with hx | hNBG
  · rcases Finset.mem_union.mp hx with hx | hB
    · rcases Finset.mem_union.mp hx with hBr | hNO
      · have h := (P.mem_BranchSet).mp hBr; exact ⟨h.1, h.2.1⟩
      · exact ((P.C.mem_Fset).mp ((P.mem_NonOrdF).mp hNO).1).1
    · exact ((P.C.mem_Bset).mp hB).1
  · exact ((P.C.mem_Gset).mp (Finset.mem_sdiff.mp hNBG).1).1

lemma NonOrdF_mem_Special (P : Setting) {g : ℕ} (hg : g ∈ P.NonOrdF) : g ∈ P.Special :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg))

end Setting

namespace Setting.LongStr

variable {P : Setting} (LS : P.LongStr)

/-! ## 一、节点、门、标记端点与 `Ends` -/

/-- 压缩图节点类型：`LS.KeyNodes` 的子类型。 -/
abbrev PNode (LS : P.LongStr) : Type := {x : ℕ // x ∈ LS.KeyNodes}

/-- 非普通 F 门类型：`P.NonOrdF` 的子类型。 -/
abbrev PGate (P : Setting) : Type := {g : ℕ // g ∈ P.NonOrdF}

lemma KeyNodes_le_N {x : ℕ} (hx : x ∈ LS.KeyNodes) : x ≤ P.C.N := by
  classical
  unfold KeyNodes at hx
  rcases Finset.mem_union.mp hx with hx | hShT
  · rcases Finset.mem_union.mp hx with hx | hShS
    · rcases Finset.mem_union.mp hx with hx | hMkT
      · rcases Finset.mem_union.mp hx with hx | hMkS
        · rcases Finset.mem_union.mp hx with hx | hSpS
          · rcases Finset.mem_union.mp hx with hx | hSpB
            · rcases Finset.mem_union.mp hx with h0N | hSp
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h0N
                rcases h0N with rfl | rfl <;> omega
              · exact (P.Special_pos_le_N hSp).2
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hSpB
              obtain ⟨h0, hN⟩ := P.Special_pos_le_N hy
              exact le_trans (P.C.bp_lt y h0 hN).le hN
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hSpS
            obtain ⟨h0, hN⟩ := P.Special_pos_le_N hy
            exact le_trans (P.C.sp_lt h0 hN).le hN
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hMkS
          obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
          have hg := LS.mkGate_OrdG hi1 hir
          exact le_trans (P.sp_lt_g hg).le (le_trans (P.top_ge hg).1 (P.top_le_N hg))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hMkT
        obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
        exact P.top_le_N (LS.mkGate_OrdG hi1 hir)
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hShS
      have hg' := (P.mem_OrdGates).mp (LS.ShortOrdG_sub_OrdGates hg)
      exact le_trans (P.sp_lt_g hg').le (le_trans (P.top_ge hg').1 (P.top_le_N hg'))
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hShT
    exact P.top_le_N ((P.mem_OrdGates).mp (LS.ShortOrdG_sub_OrdGates hg))

lemma mkL_mem_KeyNodes {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : LS.mkL j ∈ LS.KeyNodes := by
  classical
  unfold KeyNodes mkL mkGate
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, rfl⟩))))

lemma mkR_mem_KeyNodes {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : LS.mkR j ∈ LS.KeyNodes := by
  classical
  unfold KeyNodes mkR mkGate
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, rfl⟩)))

/-- 标记 `j` 的入口节点（越界时退回标记 1 以保 `mkL < mkR` 恒成立）。 -/
noncomputable def mkInNode (j : ℕ) : LS.PNode :=
  if h : 1 ≤ j ∧ j ≤ LS.r then ⟨LS.mkL j, LS.mkL_mem_KeyNodes h.1 h.2⟩
  else ⟨LS.mkL 1, LS.mkL_mem_KeyNodes le_rfl LS.hr_pos⟩

/-- 标记 `j` 的出口节点。 -/
noncomputable def mkOutNode (j : ℕ) : LS.PNode :=
  if h : 1 ≤ j ∧ j ≤ LS.r then ⟨LS.mkR j, LS.mkR_mem_KeyNodes h.1 h.2⟩
  else ⟨LS.mkR 1, LS.mkR_mem_KeyNodes le_rfl LS.hr_pos⟩

lemma mkInNode_lt_mkOutNode (j : ℕ) : (LS.mkInNode j).1 < (LS.mkOutNode j).1 := by
  unfold mkInNode mkOutNode
  split_ifs with h
  · exact LS.mkL_lt_mkR h.1 h.2
  · exact LS.mkL_lt_mkR le_rfl LS.hr_pos

lemma mkInNode_val {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : (LS.mkInNode j).1 = LS.mkL j := by
  have hc : 1 ≤ j ∧ j ≤ LS.r := ⟨hj1, hjr⟩
  simp [mkInNode, hc]

lemma mkOutNode_val {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) : (LS.mkOutNode j).1 = LS.mkR j := by
  have hc : 1 ≤ j ∧ j ≤ LS.r := ⟨hj1, hjr⟩
  simp [mkOutNode, hc]

lemma not_in_mk_of_not_inner {u : ℕ} (hI : ¬ P.Inner u) (j : ℕ) :
    ¬ ((LS.mkInNode j).1 < u ∧ u < (LS.mkOutNode j).1) := by
  unfold mkInNode mkOutNode
  split_ifs with h
  · intro hbet; exact hI ⟨LS.mkGate j, LS.mkGate_OrdG h.1 h.2, hbet.1, hbet.2⟩
  · intro hbet; exact hI ⟨LS.mkGate 1, LS.mkGate_OrdG le_rfl LS.hr_pos, hbet.1, hbet.2⟩

/-- 门 `g ∈ NonOrdF` 在跨度排序中的唯一位置下标 `q < nF 10`。 -/
noncomputable def gateIdx (g : PGate P) : ℕ :=
  (P.gate_surj ((P.mem_NonOrdF).mp g.2).1).choose

lemma gateIdx_spec (g : PGate P) :
    gateIdx g < P.C.nF 10 ∧ P.gate (gateIdx g) = g.1 ∧ ¬ P.Ord (gateIdx g) := by
  have hs := (P.gate_surj ((P.mem_NonOrdF).mp g.2).1).choose_spec
  refine ⟨hs.1, hs.2, fun hord => ((P.mem_NonOrdF).mp g.2).2 ⟨gateIdx g, hs.1, hs.2, hord⟩⟩

lemma gateIdx_inj : Function.Injective (gateIdx (P := P)) := by
  intro g₁ g₂ heq
  apply Subtype.ext
  have h1 := (gateIdx_spec g₁).2.1
  have h2 := (gateIdx_spec g₂).2.1
  rw [← h1, ← h2, heq]

lemma gateIdx_mem_NonLong (g : PGate P) : gateIdx g ∈ LS.NonLong := by
  obtain ⟨hlt, -, hno⟩ := gateIdx_spec g
  refine (LS.mem_NonLong).mpr ⟨hlt, fun j hj1 hjr ⟨h1, h2⟩ => ?_⟩
  rw [LS.hbIdx_eq j hj1 hjr] at h2
  exact hno (P.ord_of_mem_str (LS.haIdx_mem j hj1 hjr) h1 h2)

/-- 非长串位置 `q ∈ NonLong` 不切割任何长串，并严格落在 `[bIdx (colOf q), endOf (colOf q))` 内。 -/
lemma NonLong_col_bounds {q : ℕ} (hq : q ∈ LS.NonLong) :
    (1 ≤ LS.colOf q → LS.bIdx (LS.colOf q) ≤ q) ∧ q < LS.endOf (LS.colOf q) := by
  obtain ⟨hqN, hnot⟩ := (LS.mem_NonLong).mp hq
  have hno : ∀ i, 1 ≤ i → i ≤ LS.r → q ≤ LS.aIdx i ∨ LS.bIdx i ≤ q := by
    intro i hi1 hir
    by_contra h; push Not at h
    exact hnot i hi1 hir ⟨h.1.le, h.2⟩
  obtain ⟨h1, h2⟩ := LS.colOf_bounds hno hqN.le
  refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
  intro heq
  unfold endOf at heq
  split_ifs at heq with hr
  · omega
  · have hlt := LS.haIdx_lt_bIdx (LS.colOf q + 1) (by omega) (by have := LS.colOf_le q; omega)
    exact hnot (LS.colOf q + 1) (by omega) (by have := LS.colOf_le q; omega) ⟨heq.ge, by omega⟩

/-- 非普通 F 门所属转移列号。 -/
noncomputable def gateColOf (g : PGate P) : ℕ := LS.colOf (gateIdx g)

lemma gateColOf_le (g : PGate P) : LS.gateColOf g ≤ LS.r := LS.colOf_le _

lemma gate_mem_Iset_iff {g : PGate P} {k : ℕ} (hk : k ≤ P.C.nF 10) :
    g.1 ∈ P.Iset k ↔ gateIdx g < k := by
  obtain ⟨hqN, hqg, -⟩ := gateIdx_spec g
  constructor
  · intro hm
    obtain ⟨p, hpR, hpeq⟩ := Finset.mem_image.mp hm
    have hp : p < k := Finset.mem_range.mp hpR
    have := P.gate_inj (lt_of_lt_of_le hp hk) hqN (hpeq.trans hqg.symm)
    omega
  · intro hlt
    exact Finset.mem_image.mpr ⟨gateIdx g, Finset.mem_range.mpr hlt, hqg⟩

lemma gate_mem_Iset_endOf_iff {g : PGate P} {i : ℕ} (hir : i ≤ LS.r) :
    g.1 ∈ P.Iset (LS.endOf i) ↔ LS.gateColOf g ≤ i := by
  rw [gate_mem_Iset_iff (LS.endOf_le_nF hir)]
  obtain ⟨h1, h2⟩ := LS.NonLong_col_bounds (LS.gateIdx_mem_NonLong g)
  change (1 ≤ LS.gateColOf g → LS.bIdx (LS.gateColOf g) ≤ gateIdx g) at h1
  change gateIdx g < LS.endOf (LS.gateColOf g) at h2
  have hcle := LS.gateColOf_le g
  constructor
  · intro hlt
    by_contra hgt; push Not at hgt
    have hi_lt : i < LS.r := by omega
    have hend : LS.endOf i = LS.aIdx (i + 1) := by unfold endOf; rw [if_neg (by omega)]
    rw [hend] at hlt
    have hle : LS.aIdx (i + 1) ≤ LS.aIdx (LS.gateColOf g) := by
      rcases eq_or_lt_of_le (show i + 1 ≤ LS.gateColOf g by omega) with he | hlt'
      · rw [he]
      · exact (LS.haIdx_strict (i + 1) (LS.gateColOf g) (by omega) hlt' hcle).le
    have hab := LS.haIdx_lt_bIdx (LS.gateColOf g) (by omega) hcle
    have hbg := h1 (by omega)
    omega
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h2
    · have hend : LS.endOf (LS.gateColOf g) = LS.aIdx (LS.gateColOf g + 1) := by
        unfold endOf; rw [if_neg (by omega)]
      rw [hend] at h2
      have ha_le : LS.aIdx (LS.gateColOf g + 1) ≤ LS.aIdx i := by
        rcases eq_or_lt_of_le (show LS.gateColOf g + 1 ≤ i by omega) with he | hlt'
        · rw [he]
        · exact (LS.haIdx_strict (LS.gateColOf g + 1) i (by omega) hlt' hir).le
      have hab := LS.haIdx_lt_bIdx i (by omega) hir
      have hbe := LS.bIdx_le_endOf (by omega) hir
      omega

lemma gate_not_mem_Iset_bIdx {g : PGate P} {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r)
    (hcol : LS.gateColOf g = i) : g.1 ∉ P.Iset (LS.bIdx i) := by
  rw [gate_mem_Iset_iff (LS.hbIdx_le_nF i hi1 hir)]
  have h1 := (LS.NonLong_col_bounds (LS.gateIdx_mem_NonLong g)).1
  rw [show LS.colOf (gateIdx g) = i from hcol] at h1
  have := h1 hi1; omega

open Classical in
/-- 外出段端点集合 `Ends`。 -/
noncomputable def EndsSet : Finset LS.PNode :=
  Finset.univ.filter (fun x : LS.PNode =>
    x.1 ∈ P.Special ∪ P.Special.image P.C.bp ∪ P.Special.image P.C.sp)

lemma card_EndsSet_lt (hK : P.K = Scholz.K) :
    ((LS.EndsSet).card : ℝ) < 2 ^ 340 * (Scholz.K : ℝ) := by
  classical
  have hcard1 : (LS.EndsSet).card ≤
      (P.Special ∪ P.Special.image P.C.bp ∪ P.Special.image P.C.sp).card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · intro x _ y _ h; exact Subtype.ext h
  have hcard2 : (P.Special ∪ P.Special.image P.C.bp ∪ P.Special.image P.C.sp).card ≤
      3 * P.Special.card := by
    have u1 := Finset.card_union_le (P.Special ∪ P.Special.image P.C.bp) (P.Special.image P.C.sp)
    have u2 := Finset.card_union_le P.Special (P.Special.image P.C.bp)
    have c1 : (P.Special.image P.C.bp).card ≤ P.Special.card := Finset.card_image_le
    have c2 : (P.Special.image P.C.sp).card ≤ P.Special.card := Finset.card_image_le
    omega
  have hSp := P.card_Special_le
  have hKpos : 0 < Scholz.K := by rw [← hK]; exact lt_of_lt_of_le (by positivity) P.hK
  have hnat : LS.EndsSet.card < 2 ^ 340 * Scholz.K := by
    rw [← hK]
    have h3 : 3 * 2 ^ 304 < 2 ^ 340 := by
      have : 2 ^ 340 = 2 ^ 304 * 2 ^ 36 := by rw [← pow_add]
      rw [this, mul_comm 3]
      exact Nat.mul_lt_mul_of_pos_left (by norm_num) (Nat.two_pow_pos 304)
    calc LS.EndsSet.card ≤ 3 * P.Special.card := le_trans hcard1 hcard2
      _ ≤ 3 * (2 ^ 304 * P.K) := Nat.mul_le_mul_left 3 hSp
      _ = (3 * 2 ^ 304) * P.K := by ring
      _ < 2 ^ 340 * P.K := Nat.mul_lt_mul_of_pos_right h3 (hK ▸ hKpos)
  exact_mod_cast hnat

/-! ## 二、每次转移中的极大连续非普通 F 段（第 7 节）与高端短串小项 -/

open Classical in
/-- 列 `i` 中的非普通 F 门个数 `dp i`。 -/
noncomputable def dpFun (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : PGate P => LS.gateColOf g = i)).card

lemma sum_dpFun_le (hK : P.K = Scholz.K) :
    ∑ i ∈ Icc 1 LS.r, LS.dpFun i ≤ 2 ^ 300 * Scholz.K := by
  classical
  have hbi : ∑ i ∈ Icc 1 LS.r, LS.dpFun i =
      ((Icc 1 LS.r).biUnion (fun i => Finset.univ.filter (fun g : PGate P => LS.gateColOf g = i))).card := by
    rw [Finset.card_biUnion (by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro g _ h1 h2; exact hij (h1.symm.trans h2))]
    rfl
  rw [hbi]
  calc _ ≤ (Finset.univ : Finset (PGate P)).card := Finset.card_le_univ _
    _ = P.NonOrdF.card := by simp [Fintype.card_coe]
    _ ≤ 2 ^ 300 * P.K := P.card_NonOrdF_le
    _ = 2 ^ 300 * Scholz.K := by rw [hK]

open Classical in
/-- 转移 `i`（`1 ≤ i ≤ r`）中极大连续非普通 F 段的终点位置集合。 -/
noncomputable def RunEnds (i : ℕ) : Finset ℕ :=
  if 1 ≤ i ∧ i ≤ LS.r then
    (Finset.Ioc (LS.bIdx i) (LS.endOf i)).filter (fun k =>
      ¬ P.Ord (k - 1) ∧ (k = LS.endOf i ∨ P.Ord k))
  else ∅

lemma mem_RunEnds {i k : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) :
    k ∈ LS.RunEnds i ↔
      LS.bIdx i < k ∧ k ≤ LS.endOf i ∧ ¬ P.Ord (k - 1) ∧ (k = LS.endOf i ∨ P.Ord k) := by
  classical
  have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩
  simp [RunEnds, hc, Finset.mem_Ioc, and_assoc]

lemma RunEnds_mem_GoodTr {i k : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) (hk : k ∈ LS.RunEnds i) :
    k ∈ LS.GoodTr := by
  obtain ⟨hb_lt, hk_le, -, hord⟩ := (LS.mem_RunEnds hi1 hir).mp hk
  refine (LS.mem_GoodTr).mpr ⟨le_trans hk_le (LS.endOf_le_nF hir), ?_, ?_⟩
  · intro j hj1 hjr
    rcases le_or_gt j i with hle | hgt
    · right
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have h1 := LS.hbIdx_le_next j hj1 (by omega)
        have h2 : LS.aIdx (j + 1) ≤ LS.aIdx i := by
          rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt'
          · exact le_rfl
          · exact (LS.haIdx_strict (j + 1) i (by omega) hlt' hir).le
        have h3 := LS.haIdx_lt_bIdx i hi1 hir
        omega
    · left
      have hend : LS.endOf i = LS.aIdx (i + 1) := by unfold endOf; rw [if_neg (by omega)]
      rw [hend] at hk_le
      have hle : LS.aIdx (i + 1) ≤ LS.aIdx j := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt'
        · exact le_rfl
        · exact (LS.haIdx_strict (i + 1) j (by omega) hlt' hjr).le
      omega
  · rcases hord with rfl | ho
    · exact ⟨LS.Ai (i + 1), LS.Rval_endOf hir⟩
    · exact ⟨P.wexp k, (P.Ord_spec ho).2.2.2.1⟩

lemma RunEnds_colOf {i k : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) (hk : k ∈ LS.RunEnds i) :
    LS.colOf k = i := by
  obtain ⟨hb_lt, hk_le, -, -⟩ := (LS.mem_RunEnds hi1 hir).mp hk
  have hge : i ≤ LS.colOf k := (LS.bIdx_le_iff_le_colOf hi1 hir).mp hb_lt.le
  have hle : LS.colOf k ≤ i := by
    by_contra hgt; push Not at hgt
    have hi_lt : i < LS.r := by have := LS.colOf_le k; omega
    have hbi1 : LS.bIdx (i + 1) ≤ k := (LS.bIdx_le_iff_le_colOf (by omega) (by omega)).mpr (by omega)
    have hend : LS.endOf i = LS.aIdx (i + 1) := by unfold endOf; rw [if_neg (by omega)]
    have hab := LS.haIdx_lt_bIdx (i + 1) (by omega) (by omega)
    omega
  omega

/-- 转移 `i` 中的段数 `nrun i`。 -/
noncomputable def nrunFun (i : ℕ) : ℕ := (LS.RunEnds i).card

lemma nrunFun_le_dpFun (i : ℕ) : LS.nrunFun i ≤ LS.dpFun i := by
  classical
  unfold nrunFun dpFun
  by_cases hc : 1 ≤ i ∧ i ≤ LS.r
  · have hmap : ∀ k ∈ LS.RunEnds i,
        P.gate (k - 1) ∈ P.NonOrdF ∧
        LS.colOf (k - 1) = i := by
      intro k hk
      obtain ⟨hb_lt, hk_le, hno, -⟩ := (LS.mem_RunEnds hc.1 hc.2).mp hk
      have hkm_lt : k - 1 < P.C.nF 10 := lt_of_lt_of_le (by omega) (LS.endOf_le_nF hc.2)
      refine ⟨(P.mem_NonOrdF).mpr ⟨P.gate_mem hkm_lt, fun hord => ?_⟩, ?_⟩
      · obtain ⟨q, hqN, hqeq, hqo⟩ := hord
        have := P.gate_inj hqN hkm_lt hqeq
        exact hno (this ▸ hqo)
      · have hge : i ≤ LS.colOf (k - 1) := (LS.bIdx_le_iff_le_colOf hc.1 hc.2).mp (by omega)
        have hle : LS.colOf (k - 1) ≤ i := by
          by_contra hgt; push Not at hgt
          have hi_lt : i < LS.r := by have := LS.colOf_le (k - 1); omega
          have hbi1 : LS.bIdx (i + 1) ≤ k - 1 :=
            (LS.bIdx_le_iff_le_colOf (by omega) (by omega)).mpr (by omega)
          have hend : LS.endOf i = LS.aIdx (i + 1) := by unfold endOf; rw [if_neg (by omega)]
          have hab := LS.haIdx_lt_bIdx (i + 1) (by omega) (by omega)
          omega
        omega
    -- 直接用 card_le_card_of_injOn 映射到 Finset.univ.filter
    rcases (LS.RunEnds i).eq_empty_or_nonempty with hem | ⟨k0, hk0⟩
    · rw [hem]; simp
    · let f' : ℕ → PGate P := fun k =>
        if h : k ∈ LS.RunEnds i then ⟨P.gate (k - 1), (hmap k h).1⟩
        else ⟨P.gate (k0 - 1), (hmap k0 hk0).1⟩
      apply Finset.card_le_card_of_injOn f'
      · intro k hk
        have hk' : k ∈ LS.RunEnds i := Finset.mem_coe.mp hk
        simp only [f', dif_pos hk', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := gateIdx_spec ⟨P.gate (k - 1), (hmap k hk').1⟩
        obtain ⟨hb_lt, hk_le, -, -⟩ := (LS.mem_RunEnds hc.1 hc.2).mp hk'
        have hkm_lt : k - 1 < P.C.nF 10 := lt_of_lt_of_le (by omega) (LS.endOf_le_nF hc.2)
        have hidx : gateIdx ⟨P.gate (k - 1), (hmap k hk').1⟩ = k - 1 :=
          P.gate_inj hspec.1 hkm_lt hspec.2.1
        unfold gateColOf; rw [hidx]; exact (hmap k hk').2
      · intro k1 hk1 k2 hk2 heq
        have h1 : k1 ∈ LS.RunEnds i := Finset.mem_coe.mp hk1
        have h2 : k2 ∈ LS.RunEnds i := Finset.mem_coe.mp hk2
        simp only [f', dif_pos h1, dif_pos h2, Subtype.mk.injEq] at heq
        obtain ⟨hb1, hk1_le, -, -⟩ := (LS.mem_RunEnds hc.1 hc.2).mp h1
        obtain ⟨hb2, hk2_le, -, -⟩ := (LS.mem_RunEnds hc.1 hc.2).mp h2
        have := P.gate_inj (lt_of_lt_of_le (by omega) (LS.endOf_le_nF hc.2))
          (lt_of_lt_of_le (by omega) (LS.endOf_le_nF hc.2)) heq
        omega
  · simp [RunEnds, hc]

/-- 转移 `i` 第 `j` 段的终点恢复下标。 -/
noncomputable def runPos (i j : ℕ) : ℕ :=
  if h : j < (LS.RunEnds i).card then ((LS.RunEnds i).orderEmbOfFin rfl ⟨j, h⟩ : ℕ) else 0

lemma runPos_mem {i j : ℕ} (hj : j < LS.nrunFun i) : LS.runPos i j ∈ LS.RunEnds i := by
  unfold runPos nrunFun at *
  rw [dif_pos hj]
  exact Finset.orderEmbOfFin_mem _ rfl _

lemma runPos_strictMono {i j j' : ℕ} (hjj : j < j') (hj' : j' < LS.nrunFun i) :
    LS.runPos i j < LS.runPos i j' := by
  have hj : j < (LS.RunEnds i).card := lt_trans hjj hj'
  unfold runPos nrunFun at *
  rw [dif_pos hj, dif_pos hj']
  exact ((LS.RunEnds i).orderEmbOfFin rfl).strictMono (by simpa using hjj)

lemma runPos_mono {i j j' : ℕ} (hjj : j ≤ j') (hj' : j' < LS.nrunFun i) :
    LS.runPos i j ≤ LS.runPos i j' := by
  rcases eq_or_lt_of_le hjj with rfl | hlt
  · exact le_rfl
  · exact (LS.runPos_strictMono hlt hj').le

lemma exists_runPos_eq {i k : ℕ} (hk : k ∈ LS.RunEnds i) :
    ∃ j < LS.nrunFun i, LS.runPos i j = k := by
  have hr : k ∈ Set.range ((LS.RunEnds i).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hk
  obtain ⟨⟨j, hj⟩, heq⟩ := hr
  exact ⟨j, hj, by unfold runPos; rw [dif_pos hj]; exact heq⟩

/-- 转移 `i` 第 `j` 段结束时的截断 `run i j : LS.TrIdx`。 -/
noncomputable def runTr (i j : ℕ) : LS.TrIdx :=
  if h : 1 ≤ i ∧ i ≤ LS.r ∧ j < LS.nrunFun i then
    if LS.runPos i j = LS.endOf i then LS.enTr i
    else .mid (LS.runPos i j) (LS.RunEnds_mem_GoodTr h.1 h.2.1 (LS.runPos_mem h.2.2))
  else LS.enTr 0

lemma trPos_runTr {i j : ℕ} (hj : j < LS.nrunFun i) :
    LS.trPos (LS.runTr i j) = LS.runPos i j := by
  have hi : 1 ≤ i ∧ i ≤ LS.r := by
    by_contra h; unfold nrunFun RunEnds at hj; rw [if_neg h] at hj; simp at hj
  have hc : 1 ≤ i ∧ i ≤ LS.r ∧ j < LS.nrunFun i := ⟨hi.1, hi.2, hj⟩
  unfold runTr
  rw [dif_pos hc]
  split_ifs with heq
  · simp [enTr, hi.2, trPos, heq]
  · rfl

lemma trCol_runTr {i j : ℕ} (hj : j < LS.nrunFun i) :
    LS.trCol (LS.runTr i j) = i := by
  have hi : 1 ≤ i ∧ i ≤ LS.r := by
    by_contra h; unfold nrunFun RunEnds at hj; rw [if_neg h] at hj; simp at hj
  have hc : 1 ≤ i ∧ i ≤ LS.r ∧ j < LS.nrunFun i := ⟨hi.1, hi.2, hj⟩
  unfold runTr
  rw [dif_pos hc]
  split_ifs with heq
  · simp [enTr, hi.2, trCol]
  · exact LS.RunEnds_colOf hi.1 hi.2 (LS.runPos_mem hj)

/-- 在一段连续普通位置 `[k₁, k₂)`（均位于非长串中）上，`Rval` 逐位平方。 -/
lemma Rval_ord_run {k₁ k₂ U₁ : ℕ} (hle : k₁ ≤ k₂)
    (hR1 : P.Rval k₁ = (1 / 2 : ℝ) ^ U₁)
    (hord : ∀ q, k₁ ≤ q → q < k₂ → P.Ord q) :
    P.Rval k₂ = (1 / 2 : ℝ) ^ (2 ^ (k₂ - k₁) * U₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simpa using hR1
  | succ d ih =>
    have hih := ih (fun q h1 h2 => hord q h1 (by omega))
    have ho : P.Ord (k₁ + d) := hord (k₁ + d) (by omega) (by omega)
    have hsp := P.Ord_spec ho
    have hw_eq : P.wexp (k₁ + d) = 2 ^ d * U₁ := by
      have heq : (1 / 2 : ℝ) ^ P.wexp (k₁ + d) = (1 / 2 : ℝ) ^ (2 ^ d * U₁) :=
        hsp.2.2.2.1.symm.trans hih
      have h1 := half_pow_le_iff.mp (le_of_eq heq)
      have h2 := half_pow_le_iff.mp (le_of_eq heq.symm)
      omega
    rw [← Nat.add_assoc, hsp.2.2.2.2, hw_eq, ← pow_mul]
    congr 1; rw [pow_succ]; ring

/-- 两个宽度呈 `2^d` 倍且 `d < F^2` 的符号之差落在 `relSpace LS.symVal (LS.Rs 3)` 中。 -/
lemma two_pow_sym_rel {s₁ s₂ : LS.Sym} {d : ℕ} (hd : d < LS.F ^ 2)
    (heq : LS.symVal s₁ = (2 ^ d : ℤ) * LS.symVal s₂) :
    S58.toQ ((Pi.single (some s₁) (1 : ℤ) : S58.ZV LS.Sym) -
      (2 ^ d : ℤ) • (Pi.single (some s₂) 1 : S58.ZV LS.Sym)) ∈
      S58.relSpace LS.symVal (LS.Rs 3) := by
  have hF16 := LS.sixteen_le_F
  have hF3 : 16 * LS.F ^ 2 ≤ LS.F ^ 3 := by
    rw [show LS.F ^ 3 = LS.F * LS.F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
  have h2d_le : 2 ^ d + 1 ≤ LS.Rs 3 := by
    have h1 : 2 ^ d < 2 ^ (LS.F ^ 3) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith only [hd, hF16, hF3])
    have h2 : 2 ^ (LS.F ^ 3) < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]
      exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
    have h3 : LS.Rs 1 ≤ LS.Rs 3 := LS.Rs_mono (by norm_num)
    omega
  apply Submodule.subset_span
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · intro o
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have h2d_leZ : (2 : ℤ) ^ d + 1 ≤ (LS.Rs 3 : ℤ) := by norm_cast
    have hpos : (1 : ℤ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    split_ifs
    · rw [mul_one, abs_of_nonpos (by omega)]; omega
    · simp; omega
    · rw [mul_one, zero_sub, abs_neg, abs_of_nonneg (by omega)]; omega
    · simp
  · rw [S58.evZ_sub, S58.evZ_smul, S58.evZ_single, S58.evZ_single]
    simp only [S58.valO, Option.elim_some]
    linarith

lemma Ico_sub_NonLong {i a b : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r)
    (ha : LS.bIdx i ≤ a) (hb : b ≤ LS.endOf i) :
    Finset.Ico a b ⊆ LS.NonLong := by
  intro q hq
  obtain ⟨hqa, hqb⟩ := Finset.mem_Ico.mp hq
  refine (LS.mem_NonLong).mpr ⟨lt_of_lt_of_le (lt_of_lt_of_le hqb hb) (LS.endOf_le_nF hir), ?_⟩
  intro j hj1 hjr ⟨h1, h2⟩
  rcases le_or_gt j i with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have h3 := LS.hbIdx_le_next j hj1 (by omega)
      have h4 : LS.aIdx (j + 1) ≤ LS.aIdx i := by
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hlt'
        · exact le_rfl
        · exact (LS.haIdx_strict (j + 1) i (by omega) hlt' hir).le
      have h5 := LS.haIdx_lt_bIdx i hi1 hir
      omega
  · have hend : LS.endOf i = LS.aIdx (i + 1) := by unfold endOf; rw [if_neg (by omega)]
    rw [hend] at hb
    have h4 : LS.aIdx (i + 1) ≤ LS.aIdx j := by
      rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt'
      · exact le_rfl
      · exact (LS.haIdx_strict (i + 1) j (by omega) hlt' hjr).le
    omega

/-- `en_rel`：转移 `i` 终点与最后一段结束处（或起点）之间只有普通段，`U` 差 `2^d` 倍。 -/
lemma en_rel_proof {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ LS.r) :
    ∃ k : ℕ, S58.toQ (LS.toTruncData.e (LS.toTruncData.U (LS.toTruncData.en i)) -
      (2 ^ k : ℤ) • LS.toTruncData.e (LS.toTruncData.U
        (if LS.nrunFun i = 0 then LS.toTruncData.st i else LS.runTr i (LS.nrunFun i - 1)))) ∈
      S58.relSpace LS.symVal (LS.Rs 3) := by
  classical
  set tlast : LS.TrIdx := if LS.nrunFun i = 0 then LS.stTr i else LS.runTr i (LS.nrunFun i - 1)
  have hpos_ge : LS.bIdx i ≤ LS.trPos tlast := by
    dsimp only [tlast]
    split_ifs with h0
    · have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩; simp [stTr, hc, trPos]
    · rw [LS.trPos_runTr (by omega)]
      exact ((LS.mem_RunEnds hi1 hir).mp (LS.runPos_mem (by omega))).1.le
  have hpos_le : LS.trPos tlast ≤ LS.endOf i := by
    dsimp only [tlast]
    split_ifs with h0
    · have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩; simp [stTr, hc, trPos]; exact LS.bIdx_le_endOf hi1 hir
    · rw [LS.trPos_runTr (by omega)]
      exact ((LS.mem_RunEnds hi1 hir).mp (LS.runPos_mem (by omega))).2.1
  have hall_ord : ∀ q, LS.trPos tlast ≤ q → q < LS.endOf i → P.Ord q := by
    by_contra hnot; push Not at hnot
    let S := (Finset.Ico (LS.trPos tlast) (LS.endOf i)).filter (fun q => ¬ P.Ord q)
    have hSne : S.Nonempty := by
      obtain ⟨q, h1, h2, h3⟩ := hnot
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩⟩
    set q0 := S.max' hSne
    have hq0S := Finset.max'_mem S hSne
    obtain ⟨hq0I, hq0_no⟩ := Finset.mem_filter.mp hq0S
    obtain ⟨hq0_ge, hq0_lt⟩ := Finset.mem_Ico.mp hq0I
    have hk_mem : q0 + 1 ∈ LS.RunEnds i := by
      refine (LS.mem_RunEnds hi1 hir).mpr ⟨by omega, by omega, by simpa using hq0_no, ?_⟩
      by_cases he : q0 + 1 = LS.endOf i
      · exact Or.inl he
      · right; by_contra hno1
        have hmem1 : q0 + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hno1⟩
        have := Finset.le_max' S (q0 + 1) hmem1; omega
    obtain ⟨j, hj, hjeq⟩ := LS.exists_runPos_eq hk_mem
    dsimp only [tlast] at hq0_ge
    split_ifs at hq0_ge with h0
    · omega
    · rw [LS.trPos_runTr (by omega)] at hq0_ge
      have hle := LS.runPos_mono (i := i) (show j ≤ LS.nrunFun i - 1 by omega) (by omega)
      omega
  set d := LS.endOf i - LS.trPos tlast
  have hd_lt : d < LS.F ^ 2 := by
    have hsub := LS.Ico_sub_NonLong hi1 hir hpos_ge le_rfl
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    exact lt_of_le_of_lt hc LS.card_NonLong_lt
  have hR_end := Rval_ord_run hpos_le (LS.Rval_trPos tlast) hall_ord
  have hRen := LS.Rval_trPos (LS.enTr i)
  have hpos_en : LS.trPos (LS.enTr i) = LS.endOf i := by simp [enTr, hir, trPos]
  rw [hpos_en] at hRen
  have hval_eq_nat : (LS.symVal (LS.trSym (LS.enTr i))).toNat =
      2 ^ d * (LS.symVal (LS.trSym tlast)).toNat := by
    have heq := hRen.symm.trans hR_end
    have h1 := half_pow_le_iff.mp (le_of_eq heq)
    have h2 := half_pow_le_iff.mp (le_of_eq heq.symm)
    exact le_antisymm h2 h1
  have hval_eq : LS.symVal (LS.trSym (LS.enTr i)) = (2 ^ d : ℤ) * LS.symVal (LS.trSym tlast) := by
    have hnn1 := LS.symVal_trSym_nonneg (LS.enTr i)
    have hnn2 := LS.symVal_trSym_nonneg tlast
    have hcast : ((LS.symVal (LS.trSym (LS.enTr i))).toNat : ℤ) =
        ((2 ^ d * (LS.symVal (LS.trSym tlast)).toNat : ℕ) : ℤ) := by exact_mod_cast hval_eq_nat
    rw [Int.toNat_of_nonneg hnn1, Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hnn2] at hcast
    simpa using hcast
  exact ⟨d, LS.two_pow_sym_rel hd_lt hval_eq⟩

/-! ### 高端短串普通门的小项映射 `shPair` -/

/-- 短串普通门 `g ∈ ShortOrdG` 的唯一位置下标 `q < nF 10`。 -/
noncomputable def shIdx (g : {g : ℕ // g ∈ LS.ShortOrdG}) : ℕ :=
  (P.gate_surj (P.OrdG_F ((P.mem_OrdGates).mp (LS.ShortOrdG_sub_OrdGates g.2)))).choose

lemma shIdx_spec (g : {g : ℕ // g ∈ LS.ShortOrdG}) :
    LS.shIdx g < P.C.nF 10 ∧ P.gate (LS.shIdx g) = g.1 ∧
    LS.shIdx g ∈ LS.NonLong ∧ P.Ord (LS.shIdx g) := by
  classical
  have hs := (P.gate_surj (P.OrdG_F ((P.mem_OrdGates).mp (LS.ShortOrdG_sub_OrdGates g.2)))).choose_spec
  obtain ⟨q', hq'S, hq'eq⟩ := Finset.mem_image.mp g.2
  obtain ⟨hq'NL, hq'O⟩ := Finset.mem_filter.mp hq'S
  have hq'N := ((LS.mem_NonLong).mp hq'NL).1
  have heq : q' = LS.shIdx g := P.gate_inj hq'N hs.1 (hq'eq.trans hs.2.symm)
  exact ⟨hs.1, hs.2, heq ▸ hq'NL, heq ▸ hq'O⟩

lemma sh_mem_Iset_iff (g : {g : ℕ // g ∈ LS.ShortOrdG}) {k : ℕ} (hk : k ≤ P.C.nF 10) :
    g.1 ∈ P.Iset k ↔ LS.shIdx g < k := by
  obtain ⟨hqN, hqg, -, -⟩ := LS.shIdx_spec g
  constructor
  · intro hm
    obtain ⟨p, hpR, hpeq⟩ := Finset.mem_image.mp hm
    have hp : p < k := Finset.mem_range.mp hpR
    have := P.gate_inj (lt_of_lt_of_le hp hk) hqN (hpeq.trans hqg.symm)
    omega
  · intro hlt
    exact Finset.mem_image.mpr ⟨LS.shIdx g, Finset.mem_range.mpr hlt, hqg⟩

open Classical in
/-- 高端短串普通门对应的小项 `(t', d)`（宽度 `2^d · U(t')`）。 -/
noncomputable def shPair (g : {g : ℕ // g ∈ LS.ShortOrdG}) : LS.TrIdx × ℕ :=
  let q := LS.shIdx g
  let i := LS.colOf q
  let prev := (LS.RunEnds i).filter (· ≤ q)
  if h : prev.Nonempty then
    let e := prev.max' h
    let j := (LS.exists_runPos_eq (Finset.mem_filter.mp (Finset.max'_mem prev h)).1).choose
    (LS.runTr i j, q - e)
  else
    (LS.stTr i, q - LS.bIdx i)

lemma shPair_spec {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (g : {g : ℕ // g ∈ LS.ShortOrdG}) (hhi : g.1 ∉ P.Iset (LS.endOf (i0 - 1))) :
    let (t', d) := LS.shPair g
    i0 ≤ LS.trCol t' ∧
    LS.trCol t' = LS.colOf (LS.shIdx g) ∧
    LS.trPos t' ≤ LS.shIdx g ∧
    (t' = LS.stTr (LS.colOf (LS.shIdx g)) ∨
      ∃ j' < LS.nrunFun (LS.colOf (LS.shIdx g)), t' = LS.runTr (LS.colOf (LS.shIdx g)) j') ∧
    S58.toQ (LS.toTruncData.e (Sym.symW g) -
      (2 ^ d : ℤ) • LS.toTruncData.e (LS.toTruncData.U t')) ∈
      S58.relSpace LS.toTruncData.val (LS.Rs 3) := by
  classical
  set q := LS.shIdx g
  set i := LS.colOf q
  obtain ⟨hqN, hqg, hqNL, hqOrd⟩ := LS.shIdx_spec g
  have hge_end : LS.endOf (i0 - 1) ≤ q := by
    by_contra hlt; push Not at hlt
    exact hhi ((LS.sh_mem_Iset_iff g (LS.endOf_le_nF (by omega))).mpr hlt)
  have hend_eq : LS.endOf (i0 - 1) = LS.aIdx i0 := by
    unfold endOf; rw [if_neg (by omega)]; congr 1; omega
  rw [hend_eq] at hge_end
  have hbi0_le : LS.bIdx i0 ≤ q := by
    by_contra hlt; push Not at hlt
    exact ((LS.mem_NonLong).mp hqNL).2 i0 hi01 hi0r ⟨hge_end, hlt⟩
  have hi0_le : i0 ≤ i := (LS.bIdx_le_iff_le_colOf hi01 hi0r).mp hbi0_le
  have hi1 : 1 ≤ i := by omega
  have hir : i ≤ LS.r := LS.colOf_le q
  obtain ⟨hbi_le, hq_lt_end⟩ := LS.NonLong_col_bounds hqNL
  change q < LS.endOf i at hq_lt_end
  have hbi_le' : LS.bIdx i ≤ q := hbi_le hi1
  let prev := (LS.RunEnds i).filter (· ≤ q)
  have hcore : ∀ (t' : LS.TrIdx), LS.trCol t' = i → LS.bIdx i ≤ LS.trPos t' →
      LS.trPos t' ≤ q → (∀ e ∈ LS.RunEnds i, e ≤ q → e ≤ LS.trPos t') →
      S58.toQ (LS.toTruncData.e (Sym.symW g) -
        (2 ^ (q - LS.trPos t') : ℤ) • LS.toTruncData.e (LS.toTruncData.U t')) ∈
        S58.relSpace LS.toTruncData.val (LS.Rs 3) := by
    intro t' _ hbt htq hmax
    have hall_ord : ∀ p, LS.trPos t' ≤ p → p < q → P.Ord p := by
      by_contra hnot; push Not at hnot
      let S := (Finset.Ico (LS.trPos t') q).filter (fun p => ¬ P.Ord p)
      have hSne : S.Nonempty := by
        obtain ⟨p, h1, h2, h3⟩ := hnot
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩⟩
      set p0 := S.max' hSne
      obtain ⟨hp0I, hp0_no⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      obtain ⟨hp0_ge, hp0_lt⟩ := Finset.mem_Ico.mp hp0I
      have hk_mem : p0 + 1 ∈ LS.RunEnds i := by
        refine (LS.mem_RunEnds hi1 hir).mpr ⟨by omega, by omega, by simpa using hp0_no, Or.inr ?_⟩
        by_cases he : p0 + 1 = q
        · rwa [he]
        · by_contra hno1
          have := Finset.le_max' S (p0 + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hno1⟩)
          omega
      have := hmax (p0 + 1) hk_mem (by omega)
      omega
    have hRq := Rval_ord_run htq (LS.Rval_trPos t') hall_ord
    have hRq' := (P.Ord_spec hqOrd).2.2.2.1
    have hw_nat : P.wOf g.1 = 2 ^ (q - LS.trPos t') * (LS.symVal (LS.trSym t')).toNat := by
      have heq := hRq'.symm.trans hRq
      have h1 := half_pow_le_iff.mp (le_of_eq heq)
      have h2 := half_pow_le_iff.mp (le_of_eq heq.symm)
      have hwg : P.wOf g.1 = P.wexp q := by rw [← hqg]; rfl
      rw [hwg]
      exact le_antisymm h2 h1
    have hval_eq : LS.symVal (Sym.symW g) =
        (2 ^ (q - LS.trPos t') : ℤ) * LS.symVal (LS.trSym t') := by
      have hnn := LS.symVal_trSym_nonneg t'
      change (P.wOf g.1 : ℤ) = _
      rw [hw_nat, Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hnn]
      simp
    have hd_lt : q - LS.trPos t' < LS.F ^ 2 := by
      have hsub := LS.Ico_sub_NonLong hi1 hir hbt hq_lt_end.le
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc
      exact lt_of_le_of_lt hc LS.card_NonLong_lt
    exact LS.two_pow_sym_rel hd_lt hval_eq
  unfold shPair
  dsimp only
  split_ifs with hne
  · dsimp only
    set e := prev.max' hne
    have he_mem : e ∈ LS.RunEnds i := (Finset.mem_filter.mp (Finset.max'_mem prev hne)).1
    have he_le : e ≤ q := (Finset.mem_filter.mp (Finset.max'_mem prev hne)).2
    have hex := LS.exists_runPos_eq he_mem
    set j := hex.choose
    have hj_lt : j < LS.nrunFun i := hex.choose_spec.1
    have hj_eq : LS.runPos i j = e := hex.choose_spec.2
    have hcol : LS.trCol (LS.runTr i j) = i := LS.trCol_runTr hj_lt
    have hpos : LS.trPos (LS.runTr i j) = e := (LS.trPos_runTr hj_lt).trans hj_eq
    refine ⟨by change i0 ≤ LS.trCol (LS.runTr i j); omega, hcol, hpos.symm ▸ he_le, Or.inr ⟨j, hj_lt, rfl⟩, ?_⟩
    have hc := hcore (LS.runTr i j) hcol (hpos.symm ▸ ((LS.mem_RunEnds hi1 hir).mp he_mem).1.le)
      (hpos.symm ▸ he_le) (fun e' he' hle' => hpos.symm ▸ Finset.le_max' prev e' (Finset.mem_filter.mpr ⟨he', hle'⟩))
    rwa [hpos] at hc
  · dsimp only
    have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩
    have hcol : LS.trCol (LS.stTr i) = i := by simp [stTr, hc, trCol]
    have hpos : LS.trPos (LS.stTr i) = LS.bIdx i := by simp [stTr, hc, trPos]
    refine ⟨by change i0 ≤ LS.trCol (LS.stTr i); omega, hcol, hpos.symm ▸ hbi_le', Or.inl rfl, ?_⟩
    have hc' := hcore (LS.stTr i) hcol hpos.ge (hpos.symm ▸ hbi_le') (fun e' he' hle' =>
      absurd ⟨e', Finset.mem_filter.mpr ⟨he', hle'⟩⟩ hne)
    rwa [hpos] at hc'

/-! ## 三、`𝓛`-子路径 `LPath`（`Ω`）与外出段 `Exc`（`Ξ`） -/

/-- `𝓛`-子路径的底层有限类型。 -/
abbrev LPathRaw (LS : P.LongStr) : Type :=
  Σ (u : LS.PNode) (v : LS.PNode),
    {w : List ℕ // w ∈ P.SkelWalks v.1 u.1} × Finset {g : ℕ // g ∈ LS.ShortOrdG}

/-- `𝓛`-子路径谓词。 -/
def IsLPath (k₀ : ℕ) (x : LS.LPathRaw) : Prop :=
  ¬ P.Inner x.2.1.1 ∧ P.OnLFull k₀ x.2.1.1 ∧
  P.passNonOrdF x.2.2.1.1 ⊆ P.Iset k₀ ∧
  ∀ g ∈ x.2.2.2, g.1 ∈ P.passGEdge x.2.2.1.1 ∧ g.1 ∈ P.Iset k₀

/-- `𝓛`-子路径类型 `Ω`。 -/
abbrev LPath (k₀ : ℕ) : Type := {x : LS.LPathRaw // LS.IsLPath k₀ x}

/-- 外出段的底层有限类型。 -/
abbrev ExcRaw (LS : P.LongStr) : Type :=
  Σ (u : LS.PNode) (v : LS.PNode), {w : List ℕ // w ∈ P.SkelWalks v.1 u.1}

/-- 外出段谓词。 -/
def IsExc (k₀ : ℕ) (x : LS.ExcRaw) : Prop :=
  ¬ P.Inner x.2.1.1 ∧ P.OnLFull k₀ x.2.1.1 ∧ P.OnLFull k₀ x.1.1 ∧
  2 ≤ x.2.2.1.length ∧
  x.2.1.1 ∈ P.NonOrdF \ P.Iset k₀ ∧
  x.2.2.1.tail.head? = some (P.C.sp x.2.1.1) ∧
  ∀ y ∈ x.2.2.1.tail.dropLast, ¬ P.OnLFull k₀ y

/-- 外出段类型 `Ξ`。 -/
abbrev Exc (k₀ : ℕ) : Type := {x : LS.ExcRaw // LS.IsExc k₀ x}

section LPathProps

variable {LS : P.LongStr} {k₀ : ℕ}

def LPath.u (o : LS.LPath k₀) : LS.PNode := o.1.1
def LPath.v (o : LS.LPath k₀) : LS.PNode := o.1.2.1
def LPath.w (o : LS.LPath k₀) : List ℕ := o.1.2.2.1.1
lemma LPath.hw (o : LS.LPath k₀) : o.w ∈ P.SkelWalks o.v.1 o.u.1 := o.1.2.2.1.2
def LPath.S (o : LS.LPath k₀) : Finset {g : ℕ // g ∈ LS.ShortOrdG} := o.1.2.2.2

lemma LPath.ext_walk {o₁ o₂ : LS.LPath k₀} (hw : o₁.w = o₂.w) (hS : o₁.S = o₂.S) : o₁ = o₂ := by
  have hv₁ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o₁.v.2)).mp o₁.hw
  have hv₂ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o₂.v.2)).mp o₂.hw
  have hu : o₁.u = o₂.u := Subtype.ext (Option.some.inj (hv₁.2.1.symm.trans (hw ▸ hv₂.2.1)))
  have hv : o₁.v = o₂.v := Subtype.ext (Option.some.inj (hv₁.1.symm.trans (hw ▸ hv₂.1)))
  rcases o₁ with ⟨⟨u₁, v₁, ⟨w₁, hw₁⟩, S₁⟩, h₁⟩
  rcases o₂ with ⟨⟨u₂, v₂, ⟨w₂, hw₂⟩, S₂⟩, h₂⟩
  change u₁ = u₂ at hu; change v₁ = v₂ at hv
  change w₁ = w₂ at hw; change S₁ = S₂ at hS
  subst hu; subst hv; subst hw; subst hS; rfl

lemma LPath.u_le_v (o : LS.LPath k₀) : o.u.1 ≤ o.v.1 :=
  P.SkelWalks_le (LS.KeyNodes_le_N o.v.2) o.hw

lemma LPath.u_Lconn (o : LS.LPath k₀) : ¬ P.Inner o.u.1 ∧ P.OnLFull k₀ o.u.1 := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  have hmem := List.mem_of_getLast? hl
  exact ⟨P.IsSkelChain_not_inner hc hh o.2.1 _ hmem,
    P.OnLFull_along_walk (LS.KeyNodes_le_N o.v.2) o.hw o.2.2.1 o.2.2.2.1 _ hmem⟩

open Classical in
/-- `𝓛`-子路径的归一化指数 `dl o`。 -/
noncomputable def LPath.dl (o : LS.LPath k₀) : S58.ZV LS.Sym :=
  LS.specHVec o.w + ∑ g ∈ o.S, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym)

lemma LPath.dl_self (o : LS.LPath k₀) (huv : o.u = o.v) : o.dl = 0 := by
  classical
  have hw_eq : o.w = [o.v.1] := by
    have hm := o.hw
    rw [huv, P.SkelWalks_self, Finset.mem_singleton] at hm
    exact hm
  have hS_empty : o.S = ∅ := by
    ext g; simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hm : g.1 ∈ P.passGEdge o.w := (o.2.2.2.2 g hg).1
    rw [hw_eq] at hm
    simp [passGEdge] at hm
  unfold LPath.dl
  rw [hw_eq, hS_empty]
  simp [specHVec]

lemma LPath.dl_coef (hK : P.K = Scholz.K) (o : LS.LPath k₀) (s : Option LS.Sym) :
    |o.dl s| ≤ (LS.Rs 1 : ℤ) := by
  classical
  obtain ⟨-, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  unfold LPath.dl
  simp only [Pi.add_apply, Finset.sum_apply]
  have h1 : |LS.specHVec o.w s| ≤ 2 * P.Special.card := by
    have := LS.abs_specHVec_chain o.w hc s
    have hle : (o.w.toFinset ∩ P.Special).card ≤ P.Special.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have h2 : |∑ g ∈ o.S, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) s| ≤
      LS.ShortOrdG.card := by
    calc _ ≤ ∑ g ∈ o.S, |(Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ o.S, (1 : ℤ) := Finset.sum_le_sum (fun _ _ => by rw [Pi.single_apply]; split_ifs <;> simp)
      _ = (o.S.card : ℤ) := by simp
      _ ≤ (LS.ShortOrdG.card : ℤ) := by
          have : o.S.card ≤ Fintype.card {g : ℕ // g ∈ LS.ShortOrdG} := Finset.card_le_univ _
          rw [Fintype.card_coe] at this; exact_mod_cast this
  have hSp := LS.card_Special_lt_F hK
  have hSh := LS.card_ShortOrdG_lt
  have hF16 := LS.sixteen_le_F
  have hF3 : 16 * LS.F ^ 2 ≤ LS.F ^ 3 := by
    rw [show LS.F ^ 3 = LS.F * LS.F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
  have hR1 : LS.F ^ 3 < LS.Rs 1 := by
    rw [LS.Rs_succ 0, LS.Rs_zero]
    exact lt_trans Nat.lt_two_pow_self (two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20)))
  have htri := abs_add_le (LS.specHVec o.w s)
    (∑ g ∈ o.S, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) s)
  have htot : 2 * P.Special.card + LS.ShortOrdG.card ≤ LS.Rs 1 := by nlinarith only [hSp, hSh, hF16, hF3, hR1]
  have htotZ : (2 : ℤ) * P.Special.card + LS.ShortOrdG.card ≤ (LS.Rs 1 : ℤ) := by exact_mod_cast htot
  linarith only [htri, h1, h2, htotZ]

lemma LPath.dl_val {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r) (hK : P.K = Scholz.K)
    (o : LS.LPath (LS.endOf (i0 - 1))) :
    |S58.evZ LS.symVal o.dl| ≤ (LS.Rs 2 : ℤ) * (LS.Ai i0 : ℤ) := by
  classical
  have hend : LS.endOf (i0 - 1) = LS.aIdx i0 := by
    unfold endOf; rw [if_neg (by omega)]; congr 1; omega
  have ha_nF : LS.aIdx i0 < P.C.nF 10 := ((P.mem_Starts).mp (LS.haIdx_mem i0 hi01 hi0r)).1
  have hl_Ai : P.C.l 10 (P.gate (LS.aIdx i0)) ≤ LS.Ai i0 := by
    rw [LS.hAi_eq i0 hi01 hi0r]; unfold wexp; have := P.epsv_le_two (P.gate (LS.aIdx i0)); omega
  have hIset_l : ∀ g ∈ P.Iset (LS.endOf (i0 - 1)), P.C.l 10 g ≤ LS.Ai i0 := by
    intro g hg
    rw [hend] at hg
    obtain ⟨q, hqR, rfl⟩ := Finset.mem_image.mp hg
    have hq : q < LS.aIdx i0 := Finset.mem_range.mp hqR
    exact le_trans (P.gate_l_mono hq.le ha_nF) hl_Ai
  obtain ⟨hh, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  unfold LPath.dl
  rw [S58.evZ_add, LS.evZ_specHVec_chain o.w hc o.v.1 hh o.2.1]
  have hsumW : S58.evZ LS.symVal (∑ g ∈ o.S, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym)) =
      ∑ g ∈ o.S, (P.wOf g.1 : ℤ) := by
    induction o.S using Finset.induction_on with
    | empty => simp [S58.evZ]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, S58.evZ_add, S58.evZ_single, ih]; rfl
  rw [hsumW]
  -- 1. 估计 |P.specH o.w| ≤ (Ai i0 + 23) * Special.card
  have hspec_bd : ∀ w, P.IsSkelChain w → ∀ v, w.head? = some v → ¬ P.Inner v →
      P.passNonOrdF w ⊆ P.Iset (LS.endOf (i0 - 1)) →
      |P.specH w| ≤ ((LS.Ai i0 : ℤ) + 23) * ((w.toFinset ∩ P.Special).card : ℤ) := by
    intro w
    induction w with
    | nil => intro _ _ hh'; simp at hh'
    | cons a t ih =>
      intro hc' v hh' hIv hsub
      simp only [List.head?_cons, Option.some.injEq] at hh'
      subst hh'
      cases t with
      | nil => simp [specH]; positivity
      | cons b t' =>
        have ha0 : 0 < a := hc'.1.1
        have haN : a ≤ P.C.N := hc'.1.2.1
        have hIb := P.SkelStep_not_inner hc'.1 hIv
        have hpw := P.IsSkelChain_pairwise_gt (a :: b :: t') hc'
        have ha_notin : a ∉ b :: t' := fun hm => lt_irrefl a ((List.pairwise_cons.mp hpw).1 a hm)
        simp only [passNonOrdF] at hsub
        have hsub1 : (if ¬ P.IsTop a ∧ a ∈ P.NonOrdF ∧ b = P.C.sp a then ({a} : Finset ℕ) else ∅) ⊆
            P.Iset (LS.endOf (i0 - 1)) := Finset.subset_union_left.trans hsub
        have hsub2 : P.passNonOrdF (b :: t') ⊆ P.Iset (LS.endOf (i0 - 1)) :=
          Finset.subset_union_right.trans hsub
        have hih := ih hc'.2 b rfl hIb hsub2
        simp only [specH]
        by_cases hsp : ¬ P.IsTop a ∧ a ∈ P.Special
        · rw [if_pos hsp]
          have hstep : b = P.C.bp a ∨ b = P.C.sp a := by
            have := hc'.1.2.2; simp [hsp.1] at this; exact this
          have hdiff : P.C.h 10 a - P.C.h 10 b ≤ LS.Ai i0 + 22 := by
            rcases hstep with rfl | rfl
            · have := P.C.bp_layer_le 10 ha0 haN; omega
            · rcases P.mem_F_or_B_or_G (by omega) haN with hF | hB | hG
              · have hNO := P.not_ord_of_F_not_top_not_inner hF hIv hsp.1
                rw [if_pos ⟨hsp.1, hNO, rfl⟩] at hsub1
                have := hIset_l a (hsub1 (Finset.mem_singleton_self a))
                unfold Chain.l at this; omega
              · have := P.C.B_sp_layer hB; omega
              · have := P.C.G_sp_layer hG; omega
          have hmono := P.C.h_mono 10 (P.SkelStep_lt hc'.1).le
          have hterm : |((P.C.h 10 a : ℤ) - (P.C.h 10 b : ℤ) -
              (if P.C.bp a = b ∧ P.C.sp a = b then 1 else 0))| ≤ (LS.Ai i0 : ℤ) + 23 := by
            split_ifs <;> rw [abs_le] <;> constructor <;> omega
          have hcard : ((a :: b :: t').toFinset ∩ P.Special).card =
              ((b :: t').toFinset ∩ P.Special).card + 1 := by
            have heq : (a :: b :: t').toFinset ∩ P.Special =
                insert a ((b :: t').toFinset ∩ P.Special) := by
              ext x; simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hxS⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxS⟩
              · rintro (rfl | ⟨hx, hxS⟩); exact ⟨Or.inl rfl, hsp.2⟩; exact ⟨Or.inr hx, hxS⟩
            rw [heq, Finset.card_insert_of_notMem (fun h =>
              ha_notin (List.mem_toFinset.mp (Finset.mem_inter.mp h).1))]
          rw [hcard, Nat.cast_add, Nat.cast_one]
          have htri := abs_add_le ((P.C.h 10 a : ℤ) - (P.C.h 10 b : ℤ) -
            (if P.C.bp a = b ∧ P.C.sp a = b then 1 else 0)) (P.specH (b :: t'))
          nlinarith only [htri, hterm, hih]
        · rw [if_neg hsp, zero_add]
          have hsubC : (b :: t').toFinset ∩ P.Special ⊆ (a :: b :: t').toFinset ∩ P.Special := by
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx1)), hx2⟩
          have hc_le : (((b :: t').toFinset ∩ P.Special).card : ℤ) ≤
              (((a :: b :: t').toFinset ∩ P.Special).card : ℤ) := by exact_mod_cast Finset.card_le_card hsubC
          nlinarith only [hih, hc_le]
  have h1 : |P.specH o.w| ≤ ((LS.Ai i0 : ℤ) + 23) * (P.Special.card : ℤ) := by
    have h0 := hspec_bd o.w hc o.v.1 hh o.2.1 o.2.2.2.1
    have hle : ((o.w.toFinset ∩ P.Special).card : ℤ) ≤ (P.Special.card : ℤ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    nlinarith only [h0, hle]
  -- 2. 估计 |∑_{g ∈ o.S} wOf g| ≤ (Ai i0 + 2) * ShortOrdG.card
  have h2 : |∑ g ∈ o.S, (P.wOf g.1 : ℤ)| ≤ ((LS.Ai i0 : ℤ) + 2) * (LS.ShortOrdG.card : ℤ) := by
    calc |∑ g ∈ o.S, (P.wOf g.1 : ℤ)|
        ≤ ∑ g ∈ o.S, |(P.wOf g.1 : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ o.S, ((LS.Ai i0 : ℤ) + 2) := by
          apply Finset.sum_le_sum; intro g hg
          rw [abs_of_nonneg (Int.natCast_nonneg _)]
          have hl := hIset_l g.1 (o.2.2.2.2 g hg).2
          unfold wOf; omega
      _ = ((LS.Ai i0 : ℤ) + 2) * (o.S.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ((LS.Ai i0 : ℤ) + 2) * (LS.ShortOrdG.card : ℤ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : o.S.card ≤ Fintype.card {g : ℕ // g ∈ LS.ShortOrdG} := Finset.card_le_univ _
          rw [Fintype.card_coe] at this; exact_mod_cast this
  have hAi_pos : 1 ≤ LS.Ai i0 := LS.hAi_pos i0 hi01 (by omega)
  have hSp := LS.card_Special_lt_F hK
  have hSh := LS.card_ShortOrdG_lt
  have hF16 := LS.sixteen_le_F
  have hF3 : 16 * LS.F ^ 2 ≤ LS.F ^ 3 := by
    rw [show LS.F ^ 3 = LS.F * LS.F ^ 2 by ring]; exact Nat.mul_le_mul_right _ hF16
  have hR2 : 24 * LS.F + 3 * LS.F ^ 2 ≤ LS.Rs 2 := by
    have hlt1 : 24 * LS.F + 3 * LS.F ^ 2 < 2 ^ (LS.F ^ 3) := by
      have : 24 * LS.F + 3 * LS.F ^ 2 < LS.F ^ 3 := by nlinarith only [hF16, hF3]
      exact lt_trans this Nat.lt_two_pow_self
    have hlt2 : 2 ^ (LS.F ^ 3) < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]
      exact two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20))
    have hle3 : LS.Rs 1 ≤ LS.Rs 2 := LS.Rs_mono (by norm_num)
    omega
  have htri := abs_add_le (P.specH o.w) (∑ g ∈ o.S, (P.wOf g.1 : ℤ))
  have h1' : |P.specH o.w| ≤ 24 * (LS.F : ℤ) * (LS.Ai i0 : ℤ) := by
    have hSpZ : (P.Special.card : ℤ) ≤ (LS.F : ℤ) := by exact_mod_cast (show P.Special.card ≤ LS.F by omega)
    have hA1Z : (1 : ℤ) ≤ (LS.Ai i0 : ℤ) := by exact_mod_cast hAi_pos
    nlinarith only [h1, hSpZ, hA1Z]
  have h2' : |∑ g ∈ o.S, (P.wOf g.1 : ℤ)| ≤ 3 * (LS.F : ℤ) ^ 2 * (LS.Ai i0 : ℤ) := by
    have hShZ : (LS.ShortOrdG.card : ℤ) ≤ (LS.F : ℤ) ^ 2 := by exact_mod_cast hSh.le
    have hA1Z : (1 : ℤ) ≤ (LS.Ai i0 : ℤ) := by exact_mod_cast hAi_pos
    nlinarith only [h2, hShZ, hA1Z]
  have hR2Z : 24 * (LS.F : ℤ) + 3 * (LS.F : ℤ) ^ 2 ≤ (LS.Rs 2 : ℤ) := by exact_mod_cast hR2
  have hA0 : (0 : ℤ) ≤ (LS.Ai i0 : ℤ) := Int.natCast_nonneg _
  nlinarith only [htri, h1', h2', hR2Z, hA0]

/-- `𝓛`-子路径的拼接：`o₁ : u → w` 与 `o₂ : w → v` 拼成 `u → v`。 -/
lemma LPath.concat_exists (o₁ o₂ : LS.LPath k₀) (h : o₁.v = o₂.u) :
    ∃ o : LS.LPath k₀, o.u = o₁.u ∧ o.v = o₂.v ∧ o.dl = o₁.dl + o₂.dl := by
  classical
  have hw₁' : o₁.w ∈ P.SkelWalks o₂.u.1 o₁.u.1 := h ▸ o₁.hw
  have hw_st : stitch o₂.w o₁.w ∈ P.SkelWalks o₂.v.1 o₁.u.1 :=
    P.stitch_mem_SkelWalks (LS.KeyNodes_le_N o₂.v.2) o₂.hw hw₁'
  obtain ⟨hh₂, hl₂, hc₂⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o₂.v.2)).mp o₂.hw
  obtain ⟨hh₁, hl₁, hc₁⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o₂.u.2)).mp hw₁'
  have hno : P.passNonOrdF (stitch o₂.w o₁.w) ⊆ P.Iset k₀ := by
    rw [P.passNonOrdF_stitch hl₂ hh₁]
    exact Finset.union_subset o₂.2.2.2.1 o₁.2.2.2.1
  have hS : ∀ g ∈ o₁.S ∪ o₂.S, g.1 ∈ P.passGEdge (stitch o₂.w o₁.w) ∧ g.1 ∈ P.Iset k₀ := by
    intro g hg
    rw [P.passGEdge_stitch hl₂ hh₁]
    rcases Finset.mem_union.mp hg with h1 | h2
    · exact ⟨Finset.mem_union_right _ (o₁.2.2.2.2 g h1).1, (o₁.2.2.2.2 g h1).2⟩
    · exact ⟨Finset.mem_union_left _ (o₂.2.2.2.2 g h2).1, (o₂.2.2.2.2 g h2).2⟩
  refine ⟨⟨⟨o₁.u, o₂.v, ⟨stitch o₂.w o₁.w, hw_st⟩, o₁.S ∪ o₂.S⟩,
    o₂.2.1, o₂.2.2.1, hno, hS⟩, rfl, rfl, ?_⟩
  have hdisj : Disjoint o₁.S o₂.S := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    exact Finset.disjoint_left.mp (P.passGEdge_disjoint_of_chain hc₂ hc₁ hl₂ hh₁)
      (o₂.2.2.2.2 g h2).1 (o₁.2.2.2.2 g h1).1
  unfold LPath.dl
  change LS.specHVec (stitch o₂.w o₁.w) + ∑ g ∈ o₁.S ∪ o₂.S, _ = _
  rw [LS.specHVec_stitch hl₂ hh₁, Finset.sum_union hdisj]
  abel

/-- 在必经节点 `z ∈ o.w` 处将 `𝓛`-子路径一分为二。 -/
lemma LPath.split_at (o : LS.LPath k₀) (z : LS.PNode) (hz : z.1 ∈ o.w) :
    ∃ o₁ o₂ : LS.LPath k₀, o₁.u = o.u ∧ o₁.v = z ∧ o₂.u = z ∧ o₂.v = o.v ∧
      o.dl = o₁.dl + o₂.dl := by
  classical
  obtain ⟨hw2, hw1, hst⟩ := P.split_SkelWalks (LS.KeyNodes_le_N o.v.2) o.hw hz
  have hl2 : (takeTo z.1 o.w).getLast? = some z.1 := takeTo_getLast? hz
  have hh1 : (dropTo z.1 o.w).head? = some z.1 := dropTo_head? hz
  obtain ⟨-, -, hc2⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp hw2
  obtain ⟨-, -, hc1⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N z.2)).mp hw1
  obtain ⟨hh, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N o.v.2)).mp o.hw
  have hzI : ¬ P.Inner z.1 := P.IsSkelChain_not_inner hc hh o.2.1 z.1 hz
  have hzL : P.OnLFull k₀ z.1 := P.OnLFull_along_walk (LS.KeyNodes_le_N o.v.2) o.hw o.2.2.1 o.2.2.2.1 z.1 hz
  have hno_st := P.passNonOrdF_stitch hl2 hh1
  rw [hst] at hno_st
  have hno2 : P.passNonOrdF (takeTo z.1 o.w) ⊆ P.Iset k₀ :=
    Finset.subset_union_left.trans (hno_st ▸ o.2.2.2.1)
  have hno1 : P.passNonOrdF (dropTo z.1 o.w) ⊆ P.Iset k₀ :=
    Finset.subset_union_right.trans (hno_st ▸ o.2.2.2.1)
  let S₁ := o.S.filter (fun g => g.1 ∈ P.passGEdge (dropTo z.1 o.w))
  let S₂ := o.S.filter (fun g => g.1 ∈ P.passGEdge (takeTo z.1 o.w))
  have hS1 : ∀ g ∈ S₁, g.1 ∈ P.passGEdge (dropTo z.1 o.w) ∧ g.1 ∈ P.Iset k₀ := fun g hg =>
    ⟨(Finset.mem_filter.mp hg).2, (o.2.2.2.2 g (Finset.mem_filter.mp hg).1).2⟩
  have hS2 : ∀ g ∈ S₂, g.1 ∈ P.passGEdge (takeTo z.1 o.w) ∧ g.1 ∈ P.Iset k₀ := fun g hg =>
    ⟨(Finset.mem_filter.mp hg).2, (o.2.2.2.2 g (Finset.mem_filter.mp hg).1).2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    exact Finset.disjoint_left.mp (P.passGEdge_disjoint_of_chain hc2 hc1 hl2 hh1)
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S₁ ∪ S₂ = o.S := by
    ext g
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro hg
      have hm : g.1 ∈ P.passGEdge o.w := (o.2.2.2.2 g hg).1
      rw [← hst, P.passGEdge_stitch hl2 hh1, Finset.mem_union] at hm
      rcases hm with h2 | h1
      · exact Or.inr ⟨hg, h2⟩
      · exact Or.inl ⟨hg, h1⟩
  refine ⟨⟨⟨o.u, z, ⟨dropTo z.1 o.w, hw1⟩, S₁⟩, hzI, hzL, hno1, hS1⟩,
    ⟨⟨z, o.v, ⟨takeTo z.1 o.w, hw2⟩, S₂⟩, o.2.1, o.2.2.1, hno2, hS2⟩, rfl, rfl, rfl, rfl, ?_⟩
  unfold LPath.dl
  change LS.specHVec o.w + ∑ g ∈ o.S, _ = (LS.specHVec (dropTo z.1 o.w) + ∑ g ∈ S₁, _) +
    (LS.specHVec (takeTo z.1 o.w) + ∑ g ∈ S₂, _)
  conv_lhs => rw [← hst]
  rw [LS.specHVec_stitch hl2 hh1, ← hunion, Finset.sum_union hdisj]
  abel

end LPathProps

section ExcProps

variable {LS : P.LongStr} {k₀ : ℕ}

def Exc.u (ξ : LS.Exc k₀) : LS.PNode := ξ.1.1
def Exc.v (ξ : LS.Exc k₀) : LS.PNode := ξ.1.2.1
def Exc.w (ξ : LS.Exc k₀) : List ℕ := ξ.1.2.2.1
lemma Exc.hw (ξ : LS.Exc k₀) : ξ.w ∈ P.SkelWalks ξ.v.1 ξ.u.1 := ξ.1.2.2.2

lemma Exc.ext_walk {ξ₁ ξ₂ : LS.Exc k₀} (hw : ξ₁.w = ξ₂.w) : ξ₁ = ξ₂ := by
  have hv₁ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ₁.v.2)).mp ξ₁.hw
  have hv₂ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ₂.v.2)).mp ξ₂.hw
  have hu : ξ₁.u = ξ₂.u := Subtype.ext (Option.some.inj (hv₁.2.1.symm.trans (hw ▸ hv₂.2.1)))
  have hv : ξ₁.v = ξ₂.v := Subtype.ext (Option.some.inj (hv₁.1.symm.trans (hw ▸ hv₂.1)))
  rcases ξ₁ with ⟨⟨u₁, v₁, ⟨w₁, hw₁⟩⟩, h₁⟩
  rcases ξ₂ with ⟨⟨u₂, v₂, ⟨w₂, hw₂⟩⟩, h₂⟩
  change u₁ = u₂ at hu; change v₁ = v₂ at hv; change w₁ = w₂ at hw
  subst hu; subst hv; subst hw; rfl

lemma Exc.u_lt_v (ξ : LS.Exc k₀) : ξ.u.1 < ξ.v.1 := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  cases hw : ξ.w with
  | nil => rw [hw] at hh; simp at hh
  | cons a t =>
    rw [hw] at hh hl hc
    have hlen : 2 ≤ ξ.w.length := ξ.2.2.2.2.1; rw [hw] at hlen
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hba := P.SkelStep_lt hc.1
      have hle : ξ.u.1 ≤ b := P.IsSkelChain_head_ge hc.2 rfl ξ.u.1 (List.mem_of_getLast? (by simpa using hl))
      omega

lemma Exc.u_Lconn (ξ : LS.Exc k₀) : ¬ P.Inner ξ.u.1 ∧ P.OnLFull k₀ ξ.u.1 := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  exact ⟨P.IsSkelChain_not_inner hc hh ξ.2.1 _ (List.mem_of_getLast? hl), ξ.2.2.2.1⟩

/-- 外出段每一步的出边点都非 `IsTop` 且属 `Special`（因首步为 `NonOrdF`，后续内部点不在 `OnLFull k₀`）。 -/
lemma Exc.dropLast_special (ξ : LS.Exc k₀) :
    ∀ x ∈ ξ.w.dropLast, ¬ P.IsTop x ∧ x ∈ P.Special := by
  obtain ⟨hh, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  cases hw : ξ.w with
  | nil => rw [hw] at hh; simp at hh
  | cons a t =>
    rw [hw] at hh hc
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hlen : 2 ≤ ξ.w.length := ξ.2.2.2.2.1; rw [hw] at hlen
    have hint : ∀ y ∈ ξ.w.tail.dropLast, ¬ P.OnLFull k₀ y := ξ.2.2.2.2.2.2.2; rw [hw] at hint
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      intro x hx
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hNO : ξ.v.1 ∈ P.NonOrdF := (Finset.mem_sdiff.mp ξ.2.2.2.2.2.1).1
        exact ⟨P.not_IsTop_of_NonOrdF hNO, P.NonOrdF_mem_Special hNO⟩
      · have hnotL : ¬ P.OnLFull k₀ x := hint x hx'
        have hx_in : x ∈ ξ.v.1 :: b :: t' := List.mem_cons_of_mem _ (List.dropLast_subset _ hx')
        have hxN := P.IsSkelChain_le_N hc rfl (LS.KeyNodes_le_N ξ.v.2) x hx_in
        have hxI := P.IsSkelChain_not_inner hc rfl ξ.2.1 x hx_in
        have ⟨hS, hnt⟩ := P.not_OnLFull_mem_Special hxN hxI hnotL
        exact ⟨hnt, hS⟩

/-- 外出段不经过任何普通段。 -/
lemma Exc.passGEdge_empty (ξ : LS.Exc k₀) : P.passGEdge ξ.w = ∅ := by
  classical
  ext g; simp only [passGEdge, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hg hm
  exact (ξ.dropLast_special _ hm).1 ⟨g, (P.mem_OrdGates).mp hg, rfl⟩

lemma Exc.u_mem_Ends (ξ : LS.Exc k₀) : ξ.u ∈ LS.EndsSet := by
  classical
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hspec := ξ.dropLast_special
  have hlen : 2 ≤ ξ.w.length := ξ.2.2.2.2.1
  -- 取最后一步 y → ξ.u.1
  have hlast_step : ∃ y ∈ ξ.w.dropLast, P.SkelStep y ξ.u.1 := by
    clear hspec
    generalize ξ.w = w at hlen hl hc
    induction w with
    | nil => simp at hlen
    | cons a t ih =>
      cases t with
      | nil => simp at hlen
      | cons b t' =>
        cases t' with
        | nil =>
          have hbu : b = ξ.u.1 := by simpa using hl
          subst hbu; exact ⟨a, by simp, hc.1⟩
        | cons c t'' =>
          obtain ⟨y, hy, hst⟩ := ih (by simp) (by simpa using hl) hc.2
          exact ⟨y, by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hy, hst⟩
  obtain ⟨y, hy, hst⟩ := hlast_step
  obtain ⟨hnt, hyS⟩ := hspec y hy
  have hpar : ξ.u.1 = P.C.bp y ∨ ξ.u.1 = P.C.sp y := by
    have := hst.2.2; simp [hnt] at this; exact this
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases hpar with heq | heq
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyS, heq.symm⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyS, heq.symm⟩)

lemma Exc.v_mem_Ends (ξ : LS.Exc k₀) : ξ.v ∈ LS.EndsSet := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (P.NonOrdF_mem_Special (Finset.mem_sdiff.mp ξ.2.2.2.2.2.1).1))

/-- 外出段的归一化指数 `dx ξ = specHVec ξ.w`。 -/
noncomputable def Exc.dx (ξ : LS.Exc k₀) : S58.ZV LS.Sym := LS.specHVec ξ.w

lemma Exc.dx_coef (hK : P.K = Scholz.K) (ξ : LS.Exc k₀) (s : Option LS.Sym) :
    |ξ.dx s| ≤ (LS.Rs 1 : ℤ) := by
  obtain ⟨-, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have h1 := LS.abs_specHVec_chain ξ.w hc s
  have h2 : (ξ.w.toFinset ∩ P.Special).card ≤ P.Special.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hSp := LS.card_Special_lt_F hK
  have hR1 : LS.F < LS.Rs 1 := by rw [← LS.Rs_zero]; exact LS.Rs_lt (by norm_num)
  have hnat : 2 * P.Special.card ≤ LS.Rs 1 := by omega
  have hZ : (2 : ℤ) * P.Special.card ≤ (LS.Rs 1 : ℤ) := by exact_mod_cast hnat
  unfold Exc.dx; omega

/-- 外出段末槽 `last ξ`。 -/
def Exc.lastGate (ξ : LS.Exc k₀) : PGate P :=
  ⟨ξ.v.1, (Finset.mem_sdiff.mp ξ.2.2.2.2.2.1).1⟩

open Classical in
/-- 外出段所取的全部非普通 F 小槽 `slots ξ`。 -/
noncomputable def Exc.slots (ξ : LS.Exc k₀) : Finset (PGate P) :=
  Finset.univ.filter (fun g : PGate P => g.1 ∈ P.passNonOrdF ξ.w)

lemma Exc.lastGate_mem_slots (ξ : LS.Exc k₀) : ξ.lastGate ∈ ξ.slots := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨hh, -, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hlen : 2 ≤ ξ.w.length := ξ.2.2.2.2.1
  have hth : ξ.w.tail.head? = some (P.C.sp ξ.v.1) := ξ.2.2.2.2.2.2.1
  cases hw : ξ.w with
  | nil => rw [hw] at hlen; simp at hlen
  | cons a t =>
    rw [hw] at hh hlen hth
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hth
      subst hth
      have hNO : ξ.v.1 ∈ P.NonOrdF := (Finset.mem_sdiff.mp ξ.2.2.2.2.2.1).1
      simp [passNonOrdF, P.not_IsTop_of_NonOrdF hNO, hNO, Exc.lastGate]

open Classical in
/-- 外出段最晚激活转移列 `excCol ξ`。 -/
noncomputable def Exc.excCol (ξ : LS.Exc k₀) : ℕ := ξ.slots.sup LS.gateColOf

lemma Exc.gateCol_last_le_excCol (ξ : LS.Exc k₀) :
    LS.gateColOf ξ.lastGate ≤ ξ.excCol :=
  Finset.le_sup (f := LS.gateColOf) ξ.lastGate_mem_slots

lemma Exc.excCol_le_r (ξ : LS.Exc k₀) : ξ.excCol ≤ LS.r :=
  Finset.sup_le (fun g _ => LS.gateColOf_le g)

lemma Exc.gateCol_last_ge {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (ξ : LS.Exc (LS.endOf (i0 - 1))) : i0 ≤ LS.gateColOf ξ.lastGate := by
  have hnotI : ξ.lastGate.1 ∉ P.Iset (LS.endOf (i0 - 1)) :=
    (Finset.mem_sdiff.mp ξ.2.2.2.2.2.1).2
  rw [LS.gate_mem_Iset_endOf_iff (by omega)] at hnotI
  omega

lemma Exc.slots_in (ξ : LS.Exc k₀) {g : PGate P} (hg : g ∈ ξ.slots) :
    ξ.u.1 ≤ P.C.sp g.1 ∧ g.1 ≤ ξ.v.1 := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hgP : g.1 ∈ P.passNonOrdF ξ.w := (Finset.mem_filter.mp hg).2
  exact ⟨P.IsSkelChain_last_le hc hl _ (P.passNonOrdF_sp_mem ξ.w g.1 hgP),
    P.IsSkelChain_head_ge hc hh _ (List.dropLast_subset _ (P.passNonOrdF_mem_dropLast ξ.w g.1 hgP))⟩

lemma Exc.slots_disj (ξ : LS.Exc k₀) {g₁ g₂ : PGate P} (h1 : g₁ ∈ ξ.slots) (h2 : g₂ ∈ ξ.slots)
    (hne : g₁ ≠ g₂) : g₁.1 ≤ P.C.sp g₂.1 ∨ g₂.1 ≤ P.C.sp g₁.1 := by
  obtain ⟨-, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hp1 := (Finset.mem_filter.mp h1).2
  have hp2 := (Finset.mem_filter.mp h2).2
  have hne' : g₁.1 ≠ g₂.1 := fun h => hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · left
    have hnot := P.passNonOrdF_skips_between_chain ξ.w hc g₂.1 hp2 g₁.1
      (List.dropLast_subset _ (P.passNonOrdF_mem_dropLast ξ.w g₁.1 hp1))
    omega
  · right
    have hnot := P.passNonOrdF_skips_between_chain ξ.w hc g₁.1 hp1 g₂.1
      (List.dropLast_subset _ (P.passNonOrdF_mem_dropLast ξ.w g₂.1 hp2))
    omega

lemma Exc.slots_D (ξ : LS.Exc k₀) {g : PGate P} (hg : g ∈ ξ.slots) (hne : g ≠ ξ.lastGate) :
    g.1 ∈ LS.D_set k₀ := by
  classical
  have hgP := (Finset.mem_filter.mp hg).2
  have hg_dl : g.1 ∈ ξ.w.dropLast := P.passNonOrdF_mem_dropLast ξ.w g.1 hgP
  have hne' : g.1 ≠ ξ.v.1 := fun h => hne (Subtype.ext h)
  obtain ⟨hh, -, -⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hlen : 2 ≤ ξ.w.length := ξ.2.2.2.2.1
  have hg_int : g.1 ∈ ξ.w.tail.dropLast := by
    cases hw : ξ.w with
    | nil => rw [hw] at hlen; simp at hlen
    | cons a t =>
      rw [hw] at hh hlen hg_dl
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases t with
      | nil => simp at hlen
      | cons b t' =>
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons] at hg_dl
        exact hg_dl.resolve_left hne'
  have hnotL : ¬ P.OnLFull k₀ g.1 := ξ.2.2.2.2.2.2.2 g.1 hg_int
  unfold D_set
  by_cases hP : g.1 ∈ LS.P_set
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hP)
  · have hFree : g.1 ∈ LS.Free := Finset.mem_sdiff.mpr ⟨((P.mem_NonOrdF).mp g.2).1, hP⟩
    by_cases hExc : g.1 ∈ LS.ExcFree
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hExc)
    · have hFR : g.1 ∈ LS.FreeRem := Finset.mem_sdiff.mpr ⟨hFree, hExc⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hFR, hnotL⟩)

open Classical in
/-- 末槽之前经过的内部节点集合 `intNodes ξ`。 -/
noncomputable def Exc.intNodes (ξ : LS.Exc k₀) : Finset LS.PNode :=
  Finset.univ.filter (fun x : LS.PNode => x.1 ∈ ξ.w.tail.dropLast)

lemma Exc.intNodes_ht (ξ : LS.Exc k₀) {x : LS.PNode} (hx : x ∈ ξ.intNodes) :
    (P.C.h 10 ξ.u.1 : ℤ) ≤ (P.C.h 10 x.1 : ℤ) ∧
    (P.C.h 10 x.1 : ℤ) ≤ (P.C.h 10 (P.C.sp ξ.lastGate.1) : ℤ) := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hx_mem : x.1 ∈ ξ.w.tail.dropLast := (Finset.mem_filter.mp hx).2
  have hlen : 2 ≤ ξ.w.length := ξ.2.2.2.2.1
  have hth : ξ.w.tail.head? = some (P.C.sp ξ.v.1) := ξ.2.2.2.2.2.2.1
  cases hw : ξ.w with
  | nil => rw [hw] at hlen; simp at hlen
  | cons a t =>
    rw [hw] at hh hl hc hlen hth hx_mem
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hth
      subst hth
      have hx_in : x.1 ∈ P.C.sp ξ.v.1 :: t' := List.dropLast_subset _ hx_mem
      have h1 : ξ.u.1 ≤ x.1 := P.IsSkelChain_last_le hc.2 (by simpa using hl) x.1 hx_in
      have h2 : x.1 ≤ P.C.sp ξ.v.1 := P.IsSkelChain_head_ge hc.2 rfl x.1 hx_in
      exact ⟨by exact_mod_cast P.C.h_mono 10 h1, by exact_mod_cast P.C.h_mono 10 h2⟩

/-- 10.2 节唯一性：无例外头且不取 `𝒫` 小槽的外出段完全由末槽唯一决定。 -/
lemma Exc.unique_of_no_Xh {ξ₁ ξ₂ : LS.Exc k₀}
    (hlast : ξ₁.lastGate = ξ₂.lastGate)
    (hnoP₁ : ∀ g ∈ ξ₁.slots, g.1 ∉ LS.P_set)
    (hnoP₂ : ∀ g ∈ ξ₂.slots, g.1 ∉ LS.P_set)
    (hdisj₁ : Disjoint ξ₁.intNodes (Finset.univ.filter (fun x : LS.PNode => x.1 ∈ LS.Xh_set k₀)))
    (hdisj₂ : Disjoint ξ₂.intNodes (Finset.univ.filter (fun x : LS.PNode => x.1 ∈ LS.Xh_set k₀))) :
    ξ₁ = ξ₂ := by
  classical
  have hv_eq : ξ₁.v.1 = ξ₂.v.1 := congrArg (fun g : PGate P => g.1) hlast
  -- 每个不在 Xh 的内部点必沿 bp 走唯一的一步
  have hdet : ∀ (ξ : LS.Exc k₀),
      (∀ g ∈ ξ.slots, g.1 ∉ LS.P_set) →
      Disjoint ξ.intNodes (Finset.univ.filter (fun x : LS.PNode => x.1 ∈ LS.Xh_set k₀)) →
      ∀ a b t, (∀ x ∈ a :: b :: t, x ∈ ξ.w) → a ∈ ξ.w.tail.dropLast →
        P.IsSkelChain (a :: b :: t) →
        P.passNonOrdF (a :: b :: t) ⊆ P.passNonOrdF ξ.w →
        b = P.C.bp a := by
    intro ξ hnoP hdisj a b t hmem ha_int hc_sub hno_sub
    have ha_notL : ¬ P.OnLFull k₀ a := ξ.2.2.2.2.2.2.2 a ha_int
    obtain ⟨hh, -, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
    have ha_in : a ∈ ξ.w := hmem a List.mem_cons_self
    have haN : a ≤ P.C.N := P.IsSkelChain_le_N hc hh (LS.KeyNodes_le_N ξ.v.2) a ha_in
    have haI : ¬ P.Inner a := P.IsSkelChain_not_inner hc hh ξ.2.1 a ha_in
    obtain ⟨haSp, ha_nt⟩ := P.not_OnLFull_mem_Special haN haI ha_notL
    have haK : a ∈ LS.KeyNodes := LS.Special_sub_KeyNodes haSp
    have ha_notXh : a ∉ LS.Xh_set k₀ := by
      intro hXh
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨a, haK⟩ : LS.PNode), ha_int⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨a, haK⟩ : LS.PNode), hXh⟩)
    have ha0 : 0 < a := hc_sub.1.1
    have hstep : b = P.C.bp a ∨ b = P.C.sp a := by
      have := hc_sub.1.2.2; simp [ha_nt] at this; exact this
    rcases P.mem_F_or_B_or_G (by omega) haN with hF | hB | hG
    · have hNO := P.not_ord_of_F_not_top_not_inner hF haI ha_nt
      have haP : a ∈ LS.P_set := by
        by_contra hnotP
        have haFree : a ∈ LS.Free := Finset.mem_sdiff.mpr ⟨hF, hnotP⟩
        by_cases haExc : a ∈ LS.ExcFree
        · exact ha_notXh (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ haExc)))
        · have haFR : a ∈ LS.FreeRem := Finset.mem_sdiff.mpr ⟨haFree, haExc⟩
          exact ha_notXh (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haFR, ha_notL⟩))))
      rcases hstep with rfl | rfl
      · rfl
      · exfalso
        have ha_slot : ⟨a, hNO⟩ ∈ ξ.slots := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_sub ?_⟩
          simp [passNonOrdF, ha_nt, hNO]
        exact hnoP ⟨a, hNO⟩ ha_slot haP
    · exfalso; exact ha_notXh (Finset.mem_union_left _ (Finset.mem_union_right _ hB))
    · exfalso
      have haBW : a ∈ P.BigWalk := by
        by_contra hnb
        exact ha_notXh (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hG, hnb⟩))
      exact ha_notL (P.mem_BigWalk_OnLFull haBW)
  -- 证 ξ₁.w.tail = ξ₂.w.tail（沿同一链从 sp v 出发直到首次命中 OnLFull k₀）
  have htail_eq : ∀ t₁ t₂ : List ℕ,
      (∀ x ∈ t₁, x ∈ ξ₁.w) → (∀ x ∈ t₂, x ∈ ξ₂.w) →
      (∀ x ∈ t₁.dropLast, x ∈ ξ₁.w.tail.dropLast) →
      (∀ x ∈ t₂.dropLast, x ∈ ξ₂.w.tail.dropLast) →
      P.IsSkelChain t₁ → P.IsSkelChain t₂ →
      P.passNonOrdF t₁ ⊆ P.passNonOrdF ξ₁.w → P.passNonOrdF t₂ ⊆ P.passNonOrdF ξ₂.w →
      t₁.head? = t₂.head? →
      (∃ u₁, t₁.getLast? = some u₁ ∧ P.OnLFull k₀ u₁) →
      (∃ u₂, t₂.getLast? = some u₂ ∧ P.OnLFull k₀ u₂) →
      t₁ = t₂ := by
    intro t₁
    induction t₁ with
    | nil =>
      intro t₂ _ _ _ _ _ _ _ _ hh _ ⟨u₂, hl₂, _⟩
      cases t₂ with | nil => rfl | cons _ _ => simp at hh
    | cons a₁ r₁ ih =>
      intro t₂ hm₁ hm₂ hd₁ hd₂ hc₁ hc₂ hno₁ hno₂ hh ⟨u₁, hl₁, hLu₁⟩ ⟨u₂, hl₂, hLu₂⟩
      cases t₂ with
      | nil => simp at hh
      | cons a₂ r₂ =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        cases r₁ with
        | nil =>
          have hau₁ : a₁ = u₁ := by simpa using hl₁
          subst hau₁
          cases r₂ with
          | nil => rfl
          | cons b₂ r₂' =>
            exfalso
            have ha_int : a₁ ∈ ξ₂.w.tail.dropLast := hd₂ a₁ (by simp)
            exact ξ₂.2.2.2.2.2.2.2 a₁ ha_int hLu₁
        | cons b₁ r₁' =>
          cases r₂ with
          | nil =>
            exfalso
            have hau₂ : a₁ = u₂ := by simpa using hl₂
            subst hau₂
            have ha_int : a₁ ∈ ξ₁.w.tail.dropLast := hd₁ a₁ (by simp)
            exact ξ₁.2.2.2.2.2.2.2 a₁ ha_int hLu₂
          | cons b₂ r₂' =>
            have hb₁ : b₁ = P.C.bp a₁ := hdet ξ₁ hnoP₁ hdisj₁ a₁ b₁ r₁' hm₁ (hd₁ a₁ (by simp)) hc₁ hno₁
            have hb₂ : b₂ = P.C.bp a₁ := hdet ξ₂ hnoP₂ hdisj₂ a₁ b₂ r₂' hm₂ (hd₂ a₁ (by simp)) hc₂ hno₂
            have hbeq : b₁ = b₂ := hb₁.trans hb₂.symm
            subst hbeq
            congr 1
            exact ih (b₁ :: r₂')
              (fun x hx => hm₁ x (List.mem_cons_of_mem _ hx))
              (fun x hx => hm₂ x (List.mem_cons_of_mem _ hx))
              (fun x hx => hd₁ x (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hx))
              (fun x hx => hd₂ x (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hx))
              hc₁.2 hc₂.2
              (Finset.subset_union_right.trans (by simpa [passNonOrdF] using hno₁))
              (Finset.subset_union_right.trans (by simpa [passNonOrdF] using hno₂))
              rfl ⟨u₁, by simpa using hl₁, hLu₁⟩ ⟨u₂, by simpa using hl₂, hLu₂⟩
  obtain ⟨hh₁, hl₁, hc₁⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ₁.v.2)).mp ξ₁.hw
  obtain ⟨hh₂, hl₂, hc₂⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ₂.v.2)).mp ξ₂.hw
  have hw_eq : ξ₁.w = ξ₂.w := by
    have hlen₁ : 2 ≤ ξ₁.w.length := ξ₁.2.2.2.2.1
    have hlen₂ : 2 ≤ ξ₂.w.length := ξ₂.2.2.2.2.1
    have hth₁ : ξ₁.w.tail.head? = some (P.C.sp ξ₁.v.1) := ξ₁.2.2.2.2.2.2.1
    have hth₂ : ξ₂.w.tail.head? = some (P.C.sp ξ₂.v.1) := ξ₂.2.2.2.2.2.2.1
    cases hw₁ : ξ₁.w with
    | nil => rw [hw₁] at hlen₁; simp at hlen₁
    | cons a₁ t₁ =>
      cases hw₂ : ξ₂.w with
      | nil => rw [hw₂] at hlen₂; simp at hlen₂
      | cons a₂ t₂ =>
        rw [hw₁] at hh₁ hl₁ hc₁ hlen₁ hth₁
        rw [hw₂] at hh₂ hl₂ hc₂ hlen₂ hth₂
        simp only [List.head?_cons, Option.some.injEq] at hh₁ hh₂
        have haeq : a₁ = a₂ := by omega
        subst haeq
        congr 1
        have ht₁_ne : t₁ ≠ [] := by cases t₁ <;> simp at hlen₁ ⊢
        have ht₂_ne : t₂ ≠ [] := by cases t₂ <;> simp at hlen₂ ⊢
        apply htail_eq t₁ t₂
        · intro x hx; rw [hw₁]; exact List.mem_cons_of_mem _ hx
        · intro x hx; rw [hw₂]; exact List.mem_cons_of_mem _ hx
        · intro x hx; rw [hw₁]; exact hx
        · intro x hx; rw [hw₂]; exact hx
        · exact P.IsSkelChain_tail hc₁
        · exact P.IsSkelChain_tail hc₂
        · rw [hw₁]; cases t₁ with | nil => exact absurd rfl ht₁_ne | cons _ _ => exact Finset.subset_union_right
        · rw [hw₂]; cases t₂ with | nil => exact absurd rfl ht₂_ne | cons _ _ => exact Finset.subset_union_right
        · rw [List.tail_cons] at hth₁ hth₂; rw [hth₁, hth₂, hv_eq]
        · exact ⟨ξ₁.u.1, by rwa [List.getLast?_cons_of_ne_nil ht₁_ne] at hl₁, ξ₁.2.2.2.1⟩
        · exact ⟨ξ₂.u.1, by rwa [List.getLast?_cons_of_ne_nil ht₂_ne] at hl₂, ξ₂.2.2.2.1⟩
  exact Exc.ext_walk hw_eq

lemma Exc.dx_Delta (ξ : LS.Exc k₀) :
    ∃ κ : ℤ, S58.toQ (ξ.dx -
      ((Pi.single (some (Sym.symH ξ.v)) (1 : ℤ) : S58.ZV LS.Sym) -
       (Pi.single (some (Sym.symH ξ.u)) 1 : S58.ZV LS.Sym)) - κ • S58.oneZ) ∈
      S58.relSpace LS.symVal (LS.Rs 3) := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  have hsp := LS.specHVec_all_special ξ.w hc ξ.v.1 ξ.u.1 ξ.v.2 ξ.u.2 hh hl ξ.dropLast_special
  refine ⟨-(P.dbl ξ.w : ℤ), ?_⟩
  have hz : ξ.dx - ((Pi.single (some (Sym.symH ξ.v)) (1 : ℤ) : S58.ZV LS.Sym) -
      (Pi.single (some (Sym.symH ξ.u)) 1 : S58.ZV LS.Sym)) - (-(P.dbl ξ.w : ℤ)) • S58.oneZ = 0 := by
    unfold Exc.dx; rw [hsp]; ext o; simp
  have hz' : S58.toQ (0 : S58.ZV LS.Sym) = 0 := by funext s; simp [S58.toQ]
  rw [hz, hz']
  exact (S58.relSpace LS.symVal (LS.Rs 3)).zero_mem

lemma Exc.Delta_slots (ξ : LS.Exc k₀) :
    ∃ κ : ℤ, S58.toQ (
      (Pi.single (some (Sym.symH ξ.v)) (1 : ℤ) : S58.ZV LS.Sym) -
      (Pi.single (some (Sym.symH ξ.u)) 1 : S58.ZV LS.Sym) -
      (∑ g ∈ ξ.slots,
        ((Pi.single (some (Sym.symH ⟨g.1, LS.Special_sub_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
         (Pi.single (some (Sym.symH ⟨P.C.sp g.1, LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) 1 : S58.ZV LS.Sym))) -
      κ • S58.oneZ) ∈ S58.relSpace LS.symVal (LS.Rs 3) := by
  classical
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff (LS.KeyNodes_le_N ξ.v.2)).mp ξ.hw
  obtain ⟨κ, hκ⟩ := LS.hZ_sub_slots_rel ξ.w hc ξ.v.1 ξ.u.1 ξ.v.2 ξ.u.2 hh hl ξ.2.1 ξ.dropLast_special
  refine ⟨κ, ?_⟩
  have hsum_eq :
      ∑ g ∈ ξ.slots,
        ((Pi.single (some (Sym.symH ⟨g.1, LS.Special_sub_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
         (Pi.single (some (Sym.symH ⟨P.C.sp g.1, LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) 1 : S58.ZV LS.Sym)) =
      ∑ g ∈ (P.passNonOrdF ξ.w).attach,
        ((Pi.single (some (Sym.symH ⟨g.1, LS.Special_sub_KeyNodes
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (P.passNonOrdF_sub_NonOrdF ξ.w g.2))))⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
         (Pi.single (some (Sym.symH ⟨P.C.sp g.1, LS.sp_mem_KeyNodes
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (P.passNonOrdF_sub_NonOrdF ξ.w g.2))))⟩)) 1 : S58.ZV LS.Sym)) := by
    apply Finset.sum_nbij (fun g : PGate P =>
      if h : g ∈ ξ.slots then (⟨g.1, (Finset.mem_filter.mp h).2⟩ : {x // x ∈ P.passNonOrdF ξ.w})
      else ⟨ξ.lastGate.1, (Finset.mem_filter.mp ξ.lastGate_mem_slots).2⟩)
    · intro _ _; exact Finset.mem_attach _ _
    · intro g₁ h1 g₂ h2 heq
      have h1' : g₁ ∈ ξ.slots := Finset.mem_coe.mp h1
      have h2' : g₂ ∈ ξ.slots := Finset.mem_coe.mp h2
      simp only [dif_pos h1', dif_pos h2', Subtype.mk.injEq] at heq
      exact Subtype.ext heq
    · intro x _
      let gx : PGate P := ⟨x.1, P.passNonOrdF_sub_NonOrdF ξ.w x.2⟩
      have hgx : gx ∈ ξ.slots := Finset.mem_filter.mpr ⟨Finset.mem_univ gx, x.2⟩
      refine ⟨gx, Finset.mem_coe.mpr hgx, ?_⟩
      simp only [dif_pos hgx]; rfl
    · intro g hg
      simp only [dif_pos hg]
  rwa [hsum_eq]

/-- 8.1 节末槽单独接回 `endObs`。 -/
lemma Exc.endObs_proof {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (ξ : LS.Exc (LS.endOf (i0 - 1))) (o : LS.LPath (LS.endOf (i0 - 1)))
    (hos : o.u = ξ.v) (hot : o.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩) :
    ∃ π'' ∈ LS.toTruncData.newTerms (LS.toTruncData.en (LS.gateColOf ξ.lastGate)), ∃ κ : ℤ,
      S58.toQ (LS.toTruncData.d π'' -
        (LS.toTruncData.e Sym.symNH +
          (LS.toTruncData.e (Sym.symH ξ.v) -
           LS.toTruncData.e (Sym.symH ⟨P.C.sp ξ.lastGate.1,
              LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special ξ.lastGate.2)⟩)) +
          @id (S58.ZV LS.toTruncData.σ) o.dl) - κ • S58.oneZ) ∈ S58.relSpace LS.toTruncData.val (LS.Rs 3) := by
  classical
  set g := ξ.lastGate
  set i := LS.gateColOf g
  have hi0_le : i0 ≤ i := ξ.gateCol_last_ge hi01 hi0r
  have hi1 : 1 ≤ i := by omega
  have hir : i ≤ LS.r := LS.gateColOf_le g
  have hgNO : g.1 ∈ P.NonOrdF := g.2
  have hgnt : ¬ P.IsTop g.1 := P.not_IsTop_of_NonOrdF hgNO
  obtain ⟨hg0, hgN⟩ := ((P.C.mem_Fset).mp ((P.mem_NonOrdF).mp hgNO).1).1
  have hsp_lt : P.C.sp g.1 < g.1 := P.C.sp_lt hg0 hgN
  have hsp_notI : ¬ P.Inner (P.C.sp g.1) := (P.not_inner_parents hg0 hgN ξ.2.1 hgnt).2
  have hbig_mem : P.bigSkel (P.C.sp g.1) ∈ P.SkelWalks (P.C.sp g.1) 0 := by
    rw [← P.Skel_eq_SkelWalks_zero (by omega)]
    exact P.bigSkel_mem_Skel _ (by omega) hsp_notI
  have hstep_mem : [g.1, P.C.sp g.1] ∈ P.SkelWalks g.1 (P.C.sp g.1) := by
    rw [P.mem_SkelWalks_iff hgN]
    exact ⟨rfl, rfl, ⟨⟨hg0, hgN, by simp [hgnt]⟩, trivial⟩⟩
  have how_mem : o.w ∈ P.SkelWalks P.C.N g.1 := by
    have := o.hw; rw [hos, hot] at this; exact this
  set w_bot := stitch [g.1, P.C.sp g.1] (P.bigSkel (P.C.sp g.1))
  have hw_bot : w_bot ∈ P.SkelWalks g.1 0 := P.stitch_mem_SkelWalks hgN hstep_mem hbig_mem
  set p'' := stitch o.w w_bot
  have hp''_walk : p'' ∈ P.SkelWalks P.C.N 0 := P.stitch_mem_SkelWalks le_rfl how_mem hw_bot
  have hp''_skel : p'' ∈ P.Skel P.C.N := by rwa [P.Skel_eq_SkelWalks_zero le_rfl]
  obtain ⟨-, hl_o, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp how_mem
  obtain ⟨hh_b, hl_b, -⟩ := (P.mem_SkelWalks_iff (by omega)).mp hbig_mem
  have hh_wb : w_bot.head? = some g.1 := stitch_head? rfl
  have hl_p'' : p''.getLast? = some 0 := (P.mem_SkelWalks_iff le_rfl).mp hp''_walk |>.2.1
  have hS_pass : ∀ s ∈ o.S, s.1 ∈ P.passG p'' := by
    intro s hs
    rw [← P.passGEdge_eq_passG_of_last_zero hl_p'', P.passGEdge_stitch hl_o hh_wb]
    exact Finset.mem_union_left _ (o.2.2.2.2 s hs).1
  let π'' : LS.Term := ⟨(⟨p'', hp''_skel⟩, o.S), hS_pass⟩
  have hpass_p'' : P.passNonOrdF p'' = P.passNonOrdF o.w ∪ {g.1} := by
    rw [P.passNonOrdF_stitch hl_o hh_wb, P.passNonOrdF_stitch rfl hh_b,
      P.bigSkel_passNonOrdF _ (by omega) hsp_notI, Finset.union_empty]
    simp [passNonOrdF, hgnt, hgNO]
  have hk0_le_end : LS.endOf (i0 - 1) ≤ LS.endOf i := by
    have h1 : LS.endOf (i0 - 1) = LS.aIdx i0 := by unfold endOf; rw [if_neg (by omega)]; congr 1; omega
    have h2 : LS.aIdx i0 ≤ LS.aIdx i := by
      rcases eq_or_lt_of_le hi0_le with heq | hlt
      · rw [heq]
      · exact (LS.haIdx_strict i0 i hi01 hlt hir).le
    have h3 := LS.haIdx_lt_bIdx i hi1 hir
    have h4 := LS.bIdx_le_endOf hi1 hir
    omega
  have hπ''_pres : π'' ∈ LS.presTr (LS.enTr i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · change P.passNonOrdF p'' ⊆ P.Iset (LS.trPos (LS.enTr i))
      rw [hpass_p'', show LS.trPos (LS.enTr i) = LS.endOf i by simp [enTr, hir, trPos]]
      refine Finset.union_subset (o.2.2.2.1.trans (P.Iset_mono hk0_le_end)) ?_
      rw [Finset.singleton_subset_iff, LS.gate_mem_Iset_endOf_iff hir]
    · intro s hs
      rw [show LS.trPos (LS.enTr i) = LS.endOf i by simp [enTr, hir, trPos]]
      exact P.Iset_mono hk0_le_end (o.2.2.2.2 s hs).2
  have hπ''_not_st : π'' ∉ LS.presTr (LS.stTr i) := by
    intro hm
    have hsub := (Finset.mem_filter.mp hm).2.1
    change P.passNonOrdF p'' ⊆ P.Iset (LS.trPos (LS.stTr i)) at hsub
    have hpos_st : LS.trPos (LS.stTr i) = LS.bIdx i := by
      have hc : 1 ≤ i ∧ i ≤ LS.r := ⟨hi1, hir⟩; simp [stTr, hc, trPos]
    rw [hpass_p'', hpos_st] at hsub
    exact LS.gate_not_mem_Iset_bIdx hi1 hir rfl (hsub (Finset.mem_union_right _ (Finset.mem_singleton_self g.1)))
  have hπ''_new : π'' ∈ LS.toTruncData.newTerms (LS.toTruncData.en i) := by
    unfold S58.TruncData.newTerms
    have hcol : LS.toTruncData.col (LS.toTruncData.en i) = i := LS.toTruncData.col_en i hir
    rw [hcol, if_neg (by omega)]
    exact Finset.mem_sdiff.mpr ⟨hπ''_pres, hπ''_not_st⟩
  -- 计算 T.d π'' - (dc + span g + dl o) = specHVec (bigSkel (sp g))
  obtain ⟨κ, hκ⟩ := LS.specHVec_bigSkel_rel (P.C.sp g.1) (by omega) hsp_notI
  refine ⟨π'', hπ''_new, κ, ?_⟩
  have hspec_eq : LS.specHVec p'' = LS.specHVec o.w +
      ((Pi.single (some (Sym.symH ξ.v)) (1 : ℤ) : S58.ZV LS.Sym) -
       (Pi.single (some (Sym.symH ⟨P.C.sp g.1,
          LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) 1 : S58.ZV LS.Sym)) +
      LS.specHVec (P.bigSkel (P.C.sp g.1)) := by
    rw [LS.specHVec_stitch hl_o hh_wb, LS.specHVec_stitch rfl hh_b]
    have hcond : ¬ P.IsTop g.1 ∧ g.1 ∈ P.Special ∧ g.1 ∈ LS.KeyNodes ∧ P.C.sp g.1 ∈ LS.KeyNodes :=
      ⟨hgnt, P.NonOrdF_mem_Special hgNO, ξ.v.2, LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩
    have hbp_ne : P.C.bp g.1 ≠ P.C.sp g.1 := P.Fset_bp_ne_sp ((P.mem_NonOrdF).mp hgNO).1
    have hstep_vec : LS.specHVec [g.1, P.C.sp g.1] =
        (Pi.single (some (Sym.symH ξ.v)) (1 : ℤ) : S58.ZV LS.Sym) -
        (Pi.single (some (Sym.symH ⟨P.C.sp g.1,
          LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) 1 : S58.ZV LS.Sym) := by
      simp only [specHVec, dif_pos hcond, hbp_ne, false_and, ↓reduceIte, sub_zero, add_zero]
      rfl
    rw [hstep_vec, add_assoc]
  have hdiff : LS.toTruncData.d π'' -
      (LS.toTruncData.e Sym.symNH +
        (LS.toTruncData.e (Sym.symH ξ.v) -
         LS.toTruncData.e (Sym.symH ⟨P.C.sp g.1,
            LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) +
        @id (S58.ZV LS.toTruncData.σ) o.dl) - κ • S58.oneZ =
      @id (S58.ZV LS.toTruncData.σ) (LS.specHVec (P.bigSkel (P.C.sp g.1)) - κ • S58.oneZ) := by
    have h1 : ∀ s : Option LS.Sym,
        ((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) + LS.specHVec p'' +
          ∑ g' ∈ o.S, (Pi.single (some (Sym.symW g')) 1 : S58.ZV LS.Sym) -
          ((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) +
            ((Pi.single (some (Sym.symH ξ.v)) (1 : ℤ) : S58.ZV LS.Sym) -
             (Pi.single (some (Sym.symH ⟨P.C.sp g.1,
                LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)) 1 : S58.ZV LS.Sym)) +
            o.dl) - κ • (S58.oneZ : S58.ZV LS.Sym)) s =
        (LS.specHVec (P.bigSkel (P.C.sp g.1)) - κ • (S58.oneZ : S58.ZV LS.Sym)) s := by
      intro s; unfold LPath.dl; rw [hspec_eq]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact funext h1
  rw [hdiff]
  exact hκ

end ExcProps

end Setting.LongStr

end Scholz
