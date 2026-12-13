module

public import GNW.TorusFiveDiscShape

@[expose] public section

/-!
# 端点、辐条与外环的位置关系

接 GNW/TorusFiveDiscShape.lean。端点 `term j`（`j < 2h+2`）所在中间行下标 `eIdx j`：左端点
（`j ≤ h+1`）沿行向左走到 `leftE j` 的上端，右端点向右走到 `rightE (2h+2-j)` 的上端。
本文件证明各部分（盘内点、辐条、外环）只在应有的地方相交，外环是链且无重复。
-/

open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

lemma rp_adj {a b : Rg.X} {o : ℕ} (ho : o < Rg.rlen a b) :
    Fr.adj (Rg.rp a b o) (Rg.rp a b (o + 1)) := by
  rw [RowGraph.rp_succ]
  have hd : Rg.dist a b ≠ 0 := by unfold RowGraph.rlen at ho; omega
  rcases lt_or_gt_of_ne hd with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, ← RowGraph.prv_eq_zpow]; exact Fr.adj_prv _
  · rw [Int.sign_eq_one_of_pos h, zpow_one]; exact Fr.adj_next _

lemma rpList_chain (a b : Rg.X) : (Rg.rpList a b).IsChain Fr.adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [RowGraph.rpList_getElem, RowGraph.rpList_getElem]
  rw [RowGraph.rpList_length] at hi
  exact Fr.rp_adj (by omega)

end CoverFrame

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

/-! ## 端点与辐条 -/

/-- 下面略过点的个数（0 或 1）。 -/
def bN : ℕ := if Sh.be then 1 else 0

/-- 上面略过点的个数（0 或 1）。 -/
def tN : ℕ := if Sh.te then 1 else 0

lemma bN_le : Sh.bN ≤ 1 := by unfold bN; split_ifs <;> omega

lemma tN_le : Sh.tN ≤ 1 := by unfold tN; split_ifs <;> omega

/-- 左边的端点数（含略过点）。 -/
def nL : ℕ := Sh.bN + Sh.h + Sh.tN

/-- 端点数。 -/
def nT : ℕ := Sh.nL + Sh.h

/-- 端点所在的中间行下标：左端点 `j` 在第 `j + 1 - bN` 个中间行，右端点 `j` 在第 `nT - j` 个。 -/
def eIdx (j : ℕ) : ℕ := if j < Sh.nL then j + 1 - Sh.bN else Sh.nT - j

/-- 第 `j` 个端点。 -/
noncomputable def term (j : ℕ) : Rg.X :=
  if j < Sh.nL then Sh.refL (Sh.mid (Sh.eIdx j)) else Sh.refR (Sh.mid (Sh.eIdx j))

/-- 辐条的终点（外环上的接头）。 -/
noncomputable def spEnd (j : ℕ) : Rg.X :=
  if j < Sh.nL then (Sh.leftE (Sh.eIdx j)).2 else (Sh.rightE (Sh.eIdx j)).2

/-- 第 `j` 条辐条的第 `o` 个点。 -/
noncomputable def sp (j o : ℕ) : Rg.X := Rg.rp (Sh.term j) (Sh.spEnd j) o

/-- 第 `j` 条辐条的步数。 -/
noncomputable def len (j : ℕ) : ℕ := Rg.rlen (Sh.term j) (Sh.spEnd j)

lemma eIdx_left {j : ℕ} (hj : j < Sh.nL) : Sh.eIdx j = j + 1 - Sh.bN ∧ Sh.eIdx j ≤ Sh.h + 1 := by
  have := Sh.bN_le; have := Sh.tN_le
  unfold eIdx; rw [if_pos hj]; unfold nL at hj; omega

lemma eIdx_right {j : ℕ} (hj1 : Sh.nL ≤ j) (hj2 : j < Sh.nT) :
    Sh.eIdx j = Sh.nT - j ∧ 1 ≤ Sh.eIdx j ∧ Sh.eIdx j ≤ Sh.h := by
  unfold eIdx; rw [if_neg (by omega)]; unfold nT at hj2 ⊢; omega

lemma row_term (j : ℕ) : Rg.row (Sh.term j) = Sh.mid (Sh.eIdx j) := by
  unfold term; split_ifs
  · exact Sh.row_refL _
  · exact Sh.row_refR _

lemma row_spEnd (j : ℕ) : Rg.row (Sh.spEnd j) = Sh.mid (Sh.eIdx j) := by
  unfold spEnd mid; split_ifs
  · exact (Sh.leftE_spec _).2.1
  · exact (Sh.rightE_spec _).2.1

lemma row_sp (j o : ℕ) : Rg.row (Sh.sp j o) = Sh.mid (Sh.eIdx j) := by
  unfold sp; rw [RowGraph.row_rp, row_term]

/-- 左端点辐条的位置：以左参照点为原点，第 `o` 个点在 `-o`，终点在 `-len`。 -/
lemma sp_left {j : ℕ} (hj : j < Sh.nL) :
    Sh.term j = Sh.refL (Sh.mid (Sh.eIdx j)) ∧
    (Sh.len j : ℤ) = Rg.dist (Sh.leftE (Sh.eIdx j)).2 (Sh.refL (Sh.mid (Sh.eIdx j))) ∧
    ∀ o, Rg.dist (Sh.refL (Sh.mid (Sh.eIdx j))) (Sh.sp j o) = -o := by
  set e := Sh.eIdx j
  have ht : Sh.term j = Sh.refL (Sh.mid e) := by unfold term; rw [if_pos hj]
  have he : Sh.spEnd j = (Sh.leftE e).2 := by unfold spEnd; rw [if_pos hj]
  have hr : Rg.row (Sh.leftE e).2 = Rg.row (Sh.refL (Sh.mid e)) := by
    rw [(Sh.leftE_spec e).2.1, Sh.row_refL]; rfl
  have hpos := Sh.hi_lt e
  have hneg : Rg.dist (Sh.refL (Sh.mid e)) (Sh.leftE e).2 < 0 := by
    rw [RowGraph.dist_antisymm hr]; omega
  refine ⟨ht, ?_, fun o => ?_⟩
  · unfold len; rw [ht, he]; unfold RowGraph.rlen; rw [RowGraph.dist_antisymm hr]; omega
  · unfold sp; rw [ht, he, RowGraph.dist_rp, Int.sign_eq_neg_one_of_neg hneg]; ring

/-- 右端点辐条的位置：以右参照点为原点，第 `o` 个点在 `o`。 -/
lemma sp_right {j : ℕ} (hj1 : Sh.nL ≤ j) :
    Sh.term j = Sh.refR (Sh.mid (Sh.eIdx j)) ∧
    (Sh.len j : ℤ) = Rg.dist (Sh.refR (Sh.mid (Sh.eIdx j))) (Sh.rightE (Sh.eIdx j)).2 ∧
    ∀ o, Rg.dist (Sh.refR (Sh.mid (Sh.eIdx j))) (Sh.sp j o) = o := by
  set e := Sh.eIdx j
  have ht : Sh.term j = Sh.refR (Sh.mid e) := by unfold term; rw [if_neg (by omega)]
  have he : Sh.spEnd j = (Sh.rightE e).2 := by unfold spEnd; rw [if_neg (by omega)]
  have hpos := Sh.refR_lt e
  refine ⟨ht, ?_, fun o => ?_⟩
  · unfold len; rw [ht, he]; unfold RowGraph.rlen; omega
  · unfold sp; rw [ht, he, RowGraph.dist_rp, Int.sign_eq_one_of_pos hpos]; ring

lemma len_pos (j : ℕ) : 1 ≤ Sh.len j := by
  by_cases hj : j < Sh.nL
  · have := (Sh.sp_left hj).2.1
    have := Sh.hi_lt (Sh.eIdx j)
    omega
  · have := (Sh.sp_right (j := j) (by omega)).2.1
    have := Sh.refR_lt (Sh.eIdx j)
    omega

lemma sp_zero (j : ℕ) : Sh.sp j 0 = Sh.term j := RowGraph.rp_zero _ _

lemma sp_len (j : ℕ) : Sh.sp j (Sh.len j) = Sh.spEnd j := by
  unfold sp len
  exact RowGraph.rp_rlen (by rw [row_term, row_spEnd])

lemma term_mem_R {j : ℕ} (hj : j < Sh.nT) : Sh.term j ∈ Sh.R := by
  have hh := Sh.hh
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  rw [Sh.hR]
  by_cases hl : j < Sh.nL
  · obtain ⟨he, hle⟩ := Sh.eIdx_left hl
    unfold term; rw [if_pos hl]
    unfold mid
    rcases Nat.eq_zero_or_pos (Sh.eIdx j) with h0 | h0
    · left
      rw [h0, show Sh.r₁ - 1 + ((0 : ℕ) : ℤ) = Sh.r₁ - 1 by simp, Sh.refL_eb]
      refine ⟨?_, rfl⟩
      unfold bN at he; split_ifs at he with hbe
      · exact hbe
      · omega
    · by_cases h2 : Sh.eIdx j ≤ Sh.h
      · right; right
        rw [Sh.refL_p (by omega) (by omega), Sh.hp _ (by omega) (by omega)]
        refine ⟨by omega, by omega, by rw [RowGraph.dist_self], ?_⟩
        exact (Sh.hpq _ (by omega) (by omega)).le
      · right; left
        rw [show Sh.r₁ - 1 + (Sh.eIdx j : ℤ) = Sh.r₁ + Sh.h by omega, Sh.refL_et]
        refine ⟨?_, rfl⟩
        have htN : 1 ≤ Sh.tN := by unfold nL at hl; omega
        unfold tN at htN
        split_ifs at htN with hte
        · exact hte
        · omega
  · obtain ⟨he, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    unfold term; rw [if_neg hl]
    right; right
    unfold mid
    rw [Sh.refR_q (by omega) (by omega), Sh.hq _ (by omega) (by omega)]
    exact ⟨by omega, by omega, (Sh.hpq _ (by omega) (by omega)).le, by rw [RowGraph.dist_self]⟩

/-- 盘内的点所在中间行的位置（以左参照点为原点）在 `0` 与右参照点之间。 -/
lemma R_pos {u : Rg.X} (hu : u ∈ Sh.R) {e : ℕ} (hr : Rg.row u = Sh.mid e) :
    e ≤ Sh.h + 1 ∧ 0 ≤ Rg.dist (Sh.refL (Sh.mid e)) u ∧
      Rg.dist (Sh.refL (Sh.mid e)) u ≤ Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  obtain ⟨e', he', hr', h1, h2⟩ := Sh.mem_R hu
  have : e' = e := by unfold mid at hr hr'; omega
  subst this
  have := RowGraph.dist_add (g := Sh.refL (Sh.mid e')) (h := u) (h' := Sh.refR (Sh.mid e'))
    (by rw [Sh.row_refL, hr]) (by rw [hr, Sh.row_refR])
  exact ⟨he', h1, by omega⟩

/-- 中间第 `1 … h` 行，右参照点严格在左参照点右边。 -/
lemma refL_lt_refR {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ Sh.h) :
    0 < Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  unfold mid
  rw [Sh.refL_p (by omega) (by omega), Sh.refR_q (by omega) (by omega)]
  exact Sh.hpq _ (by omega) (by omega)

/-! ## 辐条与盘内点、外环 -/

lemma sp_mem_R_iff {j o : ℕ} (hj : j < Sh.nT) : Sh.sp j o ∈ Sh.R ↔ o = 0 := by
  constructor
  · intro hR
    by_cases hl : j < Sh.nL
    · obtain ⟨-, -, hpos⟩ := Sh.sp_left hl
      have := (Sh.R_pos hR (row_sp _ _ _)).2.1
      rw [hpos] at this; omega
    · obtain ⟨-, -, hpos⟩ := Sh.sp_right (j := j) (by omega)
      have h3 := (Sh.R_pos hR (row_sp _ _ _)).2.2
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j)))
        (h := Sh.refR (Sh.mid (Sh.eIdx j))) (h' := Sh.sp j o)
        (by rw [Sh.row_refL, Sh.row_refR]) (by rw [Sh.row_refR, row_sp])
      rw [hpos] at this; omega
  · rintro rfl; rw [sp_zero]; exact Sh.term_mem_R hj

lemma spEnd_mem_ringL_aux {j : ℕ} (hj : j < Sh.nT) :
    ∃ k, k < 2 * Sh.h + 6 ∧ Sh.spEnd j ∈ Sh.piece k := by
  by_cases hl : j < Sh.nL
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    refine ⟨Sh.eIdx j, by omega, ?_⟩
    unfold spEnd piece; rw [if_pos hl, if_pos hle]
    rw [RowGraph.mem_rpList]; exact ⟨0, Nat.zero_le _, RowGraph.rp_zero _ _⟩
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    set e := Sh.eIdx j
    refine ⟨2 * Sh.h + 4 - e, by omega, ?_⟩
    unfold spEnd piece
    rw [if_neg hl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show 2 * Sh.h + 5 - (2 * Sh.h + 4 - e) = e + 1 by omega,
      show 2 * Sh.h + 4 - (2 * Sh.h + 4 - e) = e by omega, RowGraph.mem_rpList]
    refine ⟨_, le_refl _, RowGraph.rp_rlen ?_⟩
    rw [(Sh.rightE_spec _).1, (Sh.rightE_spec _).2.1]; push_cast; ring

lemma spEnd_mem_ringL {j : ℕ} (hj : j < Sh.nT) : Sh.spEnd j ∈ Sh.ringL := by
  obtain ⟨k, hk, hm⟩ := Sh.spEnd_mem_ringL_aux hj
  exact (mem_catUpTo Sh.piece).2 ⟨k, hk, hm⟩

lemma sp_mem_ringL_iff {j o : ℕ} (hj : j < Sh.nT) (ho : o ≤ Sh.len j) :
    Sh.sp j o ∈ Sh.ringL ↔ o = Sh.len j := by
  constructor
  · intro hx
    set e := Sh.eIdx j with hedef
    have hr : Rg.row (Sh.sp j o) = Sh.mid e := row_sp _ _ _
    by_cases hl : j < Sh.nL
    · obtain ⟨-, hlen, hpos⟩ := Sh.sp_left hl
      obtain ⟨-, hel⟩ := Sh.eIdx_left hl
      rw [← hedef] at hlen hpos hel
      have hrL := Sh.row_refL (Sh.mid e)
      rcases Sh.mem_ringL_mid hx hel hr with hd | hd
      · have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.sp j o)
          (h' := (Sh.leftE e).2) (by rw [hrL, hr]) (by rw [hr, (Sh.leftE_spec e).2.1]; rfl)
        have h2 := RowGraph.dist_antisymm (g := (Sh.leftE e).2) (h := Sh.refL (Sh.mid e))
          (by rw [(Sh.leftE_spec e).2.1, hrL]; rfl)
        rw [hpos] at this; omega
      · have h1 := Sh.refR_lt e
        have h2 := Sh.refL_refR e hel
        have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.refR (Sh.mid e))
          (h' := Sh.sp j o) (by rw [hrL, Sh.row_refR]) (by rw [Sh.row_refR, hr])
        have h3 := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2)
          (h' := Sh.sp j o) (by rw [Sh.row_refR, (Sh.rightE_spec e).2.1]; rfl)
          (by rw [(Sh.rightE_spec e).2.1, hr]; rfl)
        rw [hpos] at this; omega
    · obtain ⟨-, hlen, hpos⟩ := Sh.sp_right (j := j) (by omega)
      obtain ⟨-, he1, he2⟩ := Sh.eIdx_right (j := j) (by omega) hj
      rw [← hedef] at hlen hpos he1 he2
      have hel : e ≤ Sh.h + 1 := by omega
      have hrR := Sh.row_refR (Sh.mid e)
      rcases Sh.mem_ringL_mid hx hel hr with hd | hd
      · have h1 := Sh.hi_lt e
        have h2 := Sh.refL_refR e hel
        have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.refR (Sh.mid e))
          (h' := Sh.sp j o) (by rw [Sh.row_refL, hrR]) (by rw [hrR, hr])
        have h3 := RowGraph.dist_add (g := (Sh.leftE e).2) (h := Sh.sp j o)
          (h' := Sh.refL (Sh.mid e)) (by rw [(Sh.leftE_spec e).2.1, hr]; rfl)
          (by rw [hr, Sh.row_refL])
        have h4 := RowGraph.dist_antisymm (g := (Sh.leftE e).2) (h := Sh.sp j o)
          (by rw [(Sh.leftE_spec e).2.1, hr]; rfl)
        have h5 := RowGraph.dist_antisymm (g := Sh.refL (Sh.mid e)) (h := Sh.sp j o)
          (by rw [Sh.row_refL, hr])
        rw [hpos] at this; omega
      · have := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2)
          (h' := Sh.sp j o) (by rw [hrR, (Sh.rightE_spec e).2.1]; rfl)
          (by rw [(Sh.rightE_spec e).2.1, hr]; rfl)
        rw [hpos] at this; omega
  · rintro rfl; rw [sp_len]; exact Sh.spEnd_mem_ringL hj

/-- 辐条两两只在应有处相同。 -/
lemma sp_inj {j j' o o' : ℕ} (hj : j < Sh.nT) (hj' : j' < Sh.nT) (ho : o ≤ Sh.len j)
    (ho' : o' ≤ Sh.len j') (h : Sh.sp j o = Sh.sp j' o') : j = j' ∧ o = o' := by
  have hrow := congrArg Rg.row h
  rw [row_sp, row_sp] at hrow
  have he : Sh.eIdx j = Sh.eIdx j' := by unfold mid at hrow; omega
  have hjj : j = j' := by
    by_cases hl : j < Sh.nL <;> by_cases hl' : j' < Sh.nL
    · have h1 := Sh.eIdx_left hl; have h2 := Sh.eIdx_left hl'; have := Sh.bN_le; omega
    · exfalso
      obtain ⟨-, -, hpos⟩ := Sh.sp_left hl
      obtain ⟨-, -, hpos'⟩ := Sh.sp_right (j := j') (by omega)
      obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j') (by omega) hj'
      have hlt := Sh.refL_lt_refR h1 h2
      rw [← he] at hpos' hlt
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j))) (h := Sh.refR (Sh.mid (Sh.eIdx j)))
        (h' := Sh.sp j' o') (by rw [Sh.row_refL, Sh.row_refR])
        (by rw [Sh.row_refR, row_sp, he])
      rw [hpos' o', ← h, hpos o] at this
      omega
    · exfalso
      obtain ⟨-, -, hpos⟩ := Sh.sp_left hl'
      obtain ⟨-, -, hpos'⟩ := Sh.sp_right (j := j) (by omega)
      obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
      have hlt := Sh.refL_lt_refR h1 h2
      rw [he] at hpos' hlt
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j'))) (h := Sh.refR (Sh.mid (Sh.eIdx j')))
        (h' := Sh.sp j o) (by rw [Sh.row_refL, Sh.row_refR])
        (by rw [Sh.row_refR, row_sp, he])
      rw [hpos' o, h, hpos o'] at this
      omega
    · have h1 := Sh.eIdx_right (j := j) (by omega) hj
      have h2 := Sh.eIdx_right (j := j') (by omega) hj'
      omega
  subst hjj
  refine ⟨rfl, ?_⟩
  have hd : Rg.dist (Sh.term j) (Sh.spEnd j) ≠ 0 := by
    have := Sh.len_pos j; unfold len RowGraph.rlen at this; omega
  exact RowGraph.rp_inj hd h

lemma term_inj {j j' : ℕ} (hj : j < Sh.nT) (hj' : j' < Sh.nT) (h : Sh.term j = Sh.term j') :
    j = j' := by
  rw [← sp_zero, ← sp_zero] at h
  exact (Sh.sp_inj hj hj' (Nat.zero_le _) (Nat.zero_le _) h).1

/-! ## 外环：链、无重复 -/

/-- 段的行号。 -/
def pieceRow (k : ℕ) : ℤ :=
  if k ≤ Sh.h + 1 then Sh.mid k else if k = Sh.h + 2 then Sh.r₁ + Sh.h + 1
  else if k ≤ 2 * Sh.h + 4 then Sh.mid (2 * Sh.h + 4 - k) else Sh.r₁ - 2

lemma mem_piece_row {k : ℕ} (hk : k < 2 * Sh.h + 6) {x : Rg.X} (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.pieceRow k := by
  unfold pieceRow
  split_ifs with h1 h2 h3
  · exact (Sh.mem_piece_left h1 hx).1
  · subst h2; exact Sh.mem_piece_top hx
  · exact (Sh.mem_piece_right (by omega) h3 hx).1
  · have : k = 2 * Sh.h + 5 := by omega
    subst this; exact Sh.mem_piece_bot hx

lemma piece_nodup (k : ℕ) : (Sh.piece k).Nodup := by
  unfold piece; split_ifs <;> exact RowGraph.rpList_nodup _ _

lemma piece_disj {k k' : ℕ} (hkk : k < k') (hk' : k' < 2 * Sh.h + 6) :
    List.Disjoint (Sh.piece k) (Sh.piece k') := by
  intro x hx hx'
  have hr := (Sh.mem_piece_row (by omega) hx).symm.trans (Sh.mem_piece_row hk' hx')
  unfold pieceRow mid at hr
  -- 只有同一中间行的左段与右段可能同行
  by_cases h1 : k ≤ Sh.h + 1
  · rw [if_pos h1] at hr
    by_cases h1' : k' ≤ Sh.h + 1
    · rw [if_pos h1'] at hr; omega
    · rw [if_neg h1'] at hr
      by_cases h2' : k' = Sh.h + 2
      · rw [if_pos h2'] at hr; omega
      · rw [if_neg h2'] at hr
        by_cases h3' : k' ≤ 2 * Sh.h + 4
        · rw [if_pos h3'] at hr
          have hkk' : 2 * Sh.h + 4 - k' = k := by omega
          have hl := (Sh.mem_piece_left h1 hx)
          have hrt := (Sh.mem_piece_right (by omega) h3' hx')
          rw [hkk'] at hrt
          have hA := Sh.hi_lt k
          have hB := Sh.refR_lt k
          have hC := Sh.refL_refR k h1
          have hrx := hl.1
          have e1 := RowGraph.dist_add (g := x) (h := (Sh.leftE k).2) (h' := Sh.refL (Sh.mid k))
            (by rw [hrx, (Sh.leftE_spec k).2.1]; rfl) (by rw [(Sh.leftE_spec k).2.1, Sh.row_refL]; rfl)
          have e2 := RowGraph.dist_add (g := Sh.refL (Sh.mid k)) (h := Sh.refR (Sh.mid k))
            (h' := (Sh.rightE k).2) (by rw [Sh.row_refL, Sh.row_refR])
            (by rw [Sh.row_refR, (Sh.rightE_spec k).2.1]; rfl)
          have e3 := RowGraph.dist_add (g := x) (h := Sh.refL (Sh.mid k)) (h' := (Sh.rightE k).2)
            (by rw [hrx, Sh.row_refL]) (by rw [Sh.row_refL, (Sh.rightE_spec k).2.1]; rfl)
          have e4 := RowGraph.dist_antisymm (g := x) (h := (Sh.rightE k).2)
            (by rw [hrx, (Sh.rightE_spec k).2.1]; rfl)
          omega
        · rw [if_neg h3'] at hr; omega
  · rw [if_neg h1] at hr
    have hh := Sh.hh
    by_cases h2 : k = Sh.h + 2
    · rw [if_pos h2] at hr
      rw [if_neg (by omega), if_neg (by omega)] at hr
      split_ifs at hr <;> omega
    · rw [if_neg h2] at hr
      by_cases h3 : k ≤ 2 * Sh.h + 4
      · rw [if_pos h3] at hr
        rw [if_neg (by omega), if_neg (by omega)] at hr
        split_ifs at hr <;> omega
      · omega

lemma ringL_nodup : Sh.ringL.Nodup :=
  nodup_catUpTo Sh.piece (fun k _ => Sh.piece_nodup k) (fun _ _ h h' => Sh.piece_disj h h')

lemma piece_head (k : ℕ) : (Sh.piece k).head? = some (if k ≤ Sh.h + 1 then (Sh.leftE k).2
    else if k = Sh.h + 2 then (Sh.leftE (Sh.h + 2)).2
    else if k ≤ 2 * Sh.h + 4 then (Sh.rightE (2 * Sh.h + 5 - k)).1 else (Sh.rightE 0).1) := by
  unfold piece
  split_ifs <;> rw [List.head?_eq_some_head (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_head]

lemma piece_last (k : ℕ) : (Sh.piece k).getLast? = some (if k ≤ Sh.h + 1 then (Sh.leftE (k + 1)).1
    else if k = Sh.h + 2 then (Sh.rightE (Sh.h + 2)).2
    else if k ≤ 2 * Sh.h + 4 then (Sh.rightE (2 * Sh.h + 4 - k)).2 else (Sh.leftE 0).1) := by
  unfold piece
  split_ifs with h1 h2 h3
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).2.1, (Sh.leftE_spec _).1]; push_cast; ring
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).2.1, (Sh.rightE_spec _).2.1]
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.rightE_spec _).1, (Sh.rightE_spec _).2.1]
    have : 2 * Sh.h + 5 - k = (2 * Sh.h + 4 - k) + 1 := by omega
    rw [this]; push_cast; ring
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).1, (Sh.rightE_spec _).1]

lemma ringL_chain : Sh.ringL.IsChain Fr.adj := by
  apply isChain_catUpTo Sh.piece Sh.piece_ne_nil
  · intro k _
    unfold piece; split_ifs <;> exact Fr.rpList_chain _ _
  · intro k hk x hx y hy
    rw [Sh.piece_last] at hx
    rw [Sh.piece_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    by_cases h1 : k ≤ Sh.h
    · rw [if_pos (by omega), if_pos (by omega)]
      exact (Sh.leftE_spec (k + 1)).2.2.1
    · by_cases h2 : k = Sh.h + 1
      · subst h2
        rw [if_pos (le_refl _), if_neg (by omega), if_pos rfl]
        exact (Sh.leftE_spec _).2.2.1
      · by_cases h3 : k = Sh.h + 2
        · subst h3
          rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
            if_pos (by omega), show 2 * Sh.h + 5 - (Sh.h + 2 + 1) = Sh.h + 2 by omega]
          exact Fr.adj_symm _ _ (Sh.rightE_spec _).2.2.1
        · by_cases h4 : k ≤ 2 * Sh.h + 3
          · rw [if_neg (by omega), if_neg h3, if_pos (by omega), if_neg (by omega),
              if_neg (by omega), if_pos (by omega),
              show 2 * Sh.h + 5 - (k + 1) = 2 * Sh.h + 4 - k by omega]
            exact Fr.adj_symm _ _ (Sh.rightE_spec _).2.2.1
          · have : k = 2 * Sh.h + 4 := by omega
            subst this
            rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl _), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), Nat.sub_self]
            exact Fr.adj_symm _ _ (Sh.rightE_spec 0).2.2.1

lemma ringL_wrap : ∀ x ∈ Sh.ringL.getLast?, ∀ y ∈ Sh.ringL.head?, Fr.adj x y := by
  intro x hx y hy
  unfold ringL at hx hy
  rw [show 2 * Sh.h + 6 = (2 * Sh.h + 5) + 1 by ring, catUpTo_getLast? Sh.piece Sh.piece_ne_nil,
    Sh.piece_last] at hx
  rw [catUpTo_head? Sh.piece Sh.piece_ne_nil (by omega), Sh.piece_head] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hx
  rw [if_pos (by omega)] at hy
  subst hx hy
  exact (Sh.leftE_spec 0).2.2.1

lemma ringL_length : 2 * Sh.h + 6 ≤ Sh.ringL.length := by
  unfold ringL
  rw [catUpTo_length]
  calc 2 * Sh.h + 6 = ∑ _k ∈ Finset.range (2 * Sh.h + 6), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have := Sh.piece_ne_nil k
        rw [← List.length_pos_iff] at this; omega

end Shape

end GNW.Five
