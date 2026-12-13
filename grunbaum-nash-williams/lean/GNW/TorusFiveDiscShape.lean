module

public import GNW.TorusFiveDiscFar
public import GNW.TorusFiveDiscRing

@[expose] public section

/-!
# 盘的形状与外环、辐条（PROOF.md 5.5 的盘构造）

`Sh : Shape Fr`：普覆中第 `r₁ … r₁+h-1` 行各一段（从 `p i` 到 `q i`），下面一行可能有一个点 `eb`、上面一行
可能有一个点 `et`（由 `be`、`te` 标明）；`R` 恰是这些点，且在 `Fr.adj` 下连通。

本文件造外环与辐条（全在普覆中）：

* 中间各行（`r₁-1 … r₁+h`，下标 `e = 0 … h+1`）：左参照点 `refL`（`eb`、`p i`、`et`），右参照点 `refR`
  （`eb`、`q i`、`et`）。
* 左边一列行间边 `leftE k`（第 `r₁-2+k` 行到第 `r₁-1+k` 行），逐行取得足够靠左：每行的左段从上一条边的
  上端 `Hi` 向左到这条边的下端 `Lo`，`Hi` 严格在左参照点左边；右边一列 `rightE k` 对称。
* 外环 `ringL`：左边各行段自下而上，顶行向右，右边各行段自上而下，底行向左，共 `2h+6` 段。
* 端点（见 GNW/TorusFiveDiscSpoke.lean）：`eb`（若有）`, p r₁, …, p (r₁+h-1), et`（若有）`, q (r₁+h-1), …, q r₁`；
  辐条沿所在行走到外环。
-/

open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

/-- 每行取定的一个间隙。 -/
noncomputable def base (i : ℤ) : Rg.X := Classical.choose (Fr.exists_up i)

lemma row_base (i : ℤ) : Rg.row (Fr.base i) = i :=
  (Classical.choose_spec (Classical.choose_spec (Fr.exists_up i))).1

end CoverFrame

/-- 盘的形状（见文件说明）。 -/
structure Shape (Fr : CoverFrame Rg G) where
  r₁ : ℤ
  h : ℕ
  hh : 1 ≤ h
  p : ℤ → Rg.X
  q : ℤ → Rg.X
  eb : Rg.X
  et : Rg.X
  /-- 下（上）面的略过点是否存在；不存在时 `eb`（`et`）只作该行的参照点。 -/
  be : Bool
  te : Bool
  R : Finset Rg.X
  hp : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (p i) = i
  hq : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (q i) = i
  hpq : ∀ i, r₁ ≤ i → i < r₁ + h → 0 < Rg.dist (p i) (q i)
  heb : Rg.row eb = r₁ - 1
  het : Rg.row et = r₁ + h
  hR : ∀ u, u ∈ R ↔ (be = true ∧ u = eb) ∨ (te = true ∧ u = et) ∨ (r₁ ≤ Rg.row u ∧
    Rg.row u < r₁ + h ∧ 0 ≤ Rg.dist (p (Rg.row u)) u ∧ 0 ≤ Rg.dist u (q (Rg.row u)))
  conn : ∀ u ∈ R, ∀ w ∈ R, Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ Fr.adj a b) u w

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

/-! ## 参照点与行间边 -/

/-- 中间第 `e` 行（`e = 0 … h+1`）的行号。 -/
def mid (e : ℕ) : ℤ := Sh.r₁ - 1 + e

/-- 左参照点。 -/
noncomputable def refL (i : ℤ) : Rg.X :=
  if Sh.r₁ ≤ i ∧ i < Sh.r₁ + Sh.h then Sh.p i else if i = Sh.r₁ - 1 then Sh.eb
  else if i = Sh.r₁ + Sh.h then Sh.et else Fr.base i

lemma row_refL (i : ℤ) : Rg.row (Sh.refL i) = i := by
  unfold refL
  split_ifs with h1 h2 h3
  · exact Sh.hp i h1.1 h1.2
  · rw [Sh.heb, h2]
  · rw [Sh.het, h3]
  · exact Fr.row_base i

/-- 左边一列行间边：第 `k` 条连接第 `r₁-2+k` 行与第 `r₁-1+k` 行。 -/
noncomputable def leftE : ℕ → Rg.X × Rg.X
  | 0 => Classical.choose (Fr.exists_far_left (Sh.r₁ - 2) (Fr.base (Sh.r₁ - 2))
      (Sh.refL (Sh.r₁ - 1)))
  | k + 1 => Classical.choose (Fr.exists_far_left (Sh.r₁ - 1 + k) (leftE k).2
      (Sh.refL (Sh.r₁ + k)))

lemma leftE_zero : Sh.leftE 0 = Classical.choose (Fr.exists_far_left (Sh.r₁ - 2)
    (Fr.base (Sh.r₁ - 2)) (Sh.refL (Sh.r₁ - 1))) := by rw [leftE]

lemma leftE_succ (k : ℕ) : Sh.leftE (k + 1) = Classical.choose (Fr.exists_far_left
    (Sh.r₁ - 1 + k) (Sh.leftE k).2 (Sh.refL (Sh.r₁ + k))) := by rw [leftE]

lemma leftE_spec (k : ℕ) : Rg.row (Sh.leftE k).1 = Sh.r₁ - 2 + k ∧
    Rg.row (Sh.leftE k).2 = Sh.r₁ - 1 + k ∧ Fr.adj (Sh.leftE k).1 (Sh.leftE k).2 ∧
    0 < Rg.dist (Sh.leftE k).2 (Sh.refL (Sh.r₁ - 1 + k)) := by
  induction k with
  | zero =>
    have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 2) (Fr.base (Sh.r₁ - 2))
      (Sh.refL (Sh.r₁ - 1)))
    rw [leftE_zero]
    refine ⟨by rw [this.1]; simp, by rw [this.2.1]; ring, this.2.2.1, ?_⟩
    have h := this.2.2.2.2 (by rw [row_refL]; ring)
    simpa using h
  | succ k ih =>
    have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 1 + k) (Sh.leftE k).2
      (Sh.refL (Sh.r₁ + k)))
    rw [leftE_succ]
    refine ⟨?_, ?_, this.2.2.1, ?_⟩
    · rw [this.1]; push_cast; ring
    · rw [this.2.1]; push_cast; ring
    · have h := this.2.2.2.2 (by rw [row_refL]; ring)
      convert h using 3
      push_cast; ring

lemma leftE_lo (k : ℕ) : 0 ≤ Rg.dist (Sh.leftE (k + 1)).1 (Sh.leftE k).2 := by
  have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 1 + k) (Sh.leftE k).2
    (Sh.refL (Sh.r₁ + k)))
  rw [leftE_succ]
  exact this.2.2.2.1 (Sh.leftE_spec k).2.1

/-- 右参照点。顶行取左边一列最上一条边的上端。 -/
noncomputable def refR (i : ℤ) : Rg.X :=
  if Sh.r₁ ≤ i ∧ i < Sh.r₁ + Sh.h then Sh.q i else if i = Sh.r₁ - 1 then Sh.eb
  else if i = Sh.r₁ + Sh.h then Sh.et else if i = Sh.r₁ + Sh.h + 1 then (Sh.leftE (Sh.h + 2)).2
  else Fr.base i

lemma row_refR (i : ℤ) : Rg.row (Sh.refR i) = i := by
  unfold refR
  split_ifs with h1 h2 h3 h4
  · exact Sh.hq i h1.1 h1.2
  · rw [Sh.heb, h2]
  · rw [Sh.het, h3]
  · rw [(Sh.leftE_spec _).2.1, h4]; push_cast; ring
  · exact Fr.row_base i

/-- 右边一列行间边。 -/
noncomputable def rightE : ℕ → Rg.X × Rg.X
  | 0 => Classical.choose (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1 (Sh.refR (Sh.r₁ - 1)))
  | k + 1 => Classical.choose (Fr.exists_far_right (Sh.r₁ - 1 + k) (rightE k).2
      (Sh.refR (Sh.r₁ + k)))

lemma rightE_zero : Sh.rightE 0 = Classical.choose (Fr.exists_far_right (Sh.r₁ - 2)
    (Sh.leftE 0).1 (Sh.refR (Sh.r₁ - 1))) := by rw [rightE]

lemma rightE_succ (k : ℕ) : Sh.rightE (k + 1) = Classical.choose (Fr.exists_far_right
    (Sh.r₁ - 1 + k) (Sh.rightE k).2 (Sh.refR (Sh.r₁ + k))) := by rw [rightE]

lemma rightE_spec (k : ℕ) : Rg.row (Sh.rightE k).1 = Sh.r₁ - 2 + k ∧
    Rg.row (Sh.rightE k).2 = Sh.r₁ - 1 + k ∧ Fr.adj (Sh.rightE k).1 (Sh.rightE k).2 ∧
    0 < Rg.dist (Sh.refR (Sh.r₁ - 1 + k)) (Sh.rightE k).2 := by
  induction k with
  | zero =>
    have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1
      (Sh.refR (Sh.r₁ - 1)))
    rw [rightE_zero]
    refine ⟨by rw [this.1]; simp, by rw [this.2.1]; ring, this.2.2.1, ?_⟩
    have h := this.2.2.2.2 (by rw [row_refR]; ring)
    simpa using h
  | succ k ih =>
    have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 1 + k) (Sh.rightE k).2
      (Sh.refR (Sh.r₁ + k)))
    rw [rightE_succ]
    refine ⟨?_, ?_, this.2.2.1, ?_⟩
    · rw [this.1]; push_cast; ring
    · rw [this.2.1]; push_cast; ring
    · have h := this.2.2.2.2 (by rw [row_refR]; ring)
      convert h using 3
      push_cast; ring

lemma rightE_lo0 : 0 ≤ Rg.dist (Sh.leftE 0).1 (Sh.rightE 0).1 := by
  have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1
    (Sh.refR (Sh.r₁ - 1)))
  rw [rightE_zero]
  exact this.2.2.2.1 (by rw [(Sh.leftE_spec 0).1]; simp)

lemma rightE_lo (k : ℕ) : 0 ≤ Rg.dist (Sh.rightE k).2 (Sh.rightE (k + 1)).1 := by
  have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 1 + k) (Sh.rightE k).2
    (Sh.refR (Sh.r₁ + k)))
  rw [rightE_succ]
  exact this.2.2.2.1 (Sh.rightE_spec k).2.1

/-! ## 中间各行的次序 -/

lemma refL_eb : Sh.refL (Sh.r₁ - 1) = Sh.eb := by
  unfold refL; rw [if_neg (by omega), if_pos rfl]

lemma refR_eb : Sh.refR (Sh.r₁ - 1) = Sh.eb := by
  unfold refR; rw [if_neg (by omega), if_pos rfl]

lemma refL_et : Sh.refL (Sh.r₁ + Sh.h) = Sh.et := by
  unfold refL; rw [if_neg (by omega), if_neg (by have := Sh.hh; omega), if_pos rfl]

lemma refR_et : Sh.refR (Sh.r₁ + Sh.h) = Sh.et := by
  unfold refR; rw [if_neg (by omega), if_neg (by have := Sh.hh; omega), if_pos rfl]

lemma refL_p {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) : Sh.refL i = Sh.p i := by
  unfold refL; rw [if_pos ⟨h1, h2⟩]

lemma refR_q {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) : Sh.refR i = Sh.q i := by
  unfold refR; rw [if_pos ⟨h1, h2⟩]

lemma refL_refR (e : ℕ) (he : e ≤ Sh.h + 1) :
    0 ≤ Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  unfold mid
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [show Sh.r₁ - 1 + ((0 : ℕ) : ℤ) = Sh.r₁ - 1 by simp, refL_eb, refR_eb, RowGraph.dist_self]
  · by_cases hle : e ≤ Sh.h
    · rw [Sh.refL_p (by omega) (by omega), Sh.refR_q (by omega) (by omega)]
      exact (Sh.hpq _ (by omega) (by omega)).le
    · rw [show Sh.r₁ - 1 + (e : ℤ) = Sh.r₁ + Sh.h by omega, refL_et, refR_et, RowGraph.dist_self]

lemma mid_row_refL (e : ℕ) : Rg.row (Sh.refL (Sh.mid e)) = Sh.mid e := Sh.row_refL _

/-- 中间第 `e` 行的左段上端在左参照点严格左边。 -/
lemma hi_lt (e : ℕ) : 0 < Rg.dist (Sh.leftE e).2 (Sh.refL (Sh.mid e)) := (Sh.leftE_spec e).2.2.2

/-- 中间第 `e` 行的右段下端在右参照点严格右边。 -/
lemma refR_lt (e : ℕ) : 0 < Rg.dist (Sh.refR (Sh.mid e)) (Sh.rightE e).2 := (Sh.rightE_spec e).2.2.2

/-! ## 外环的各段 -/

/-- 外环的第 `k` 段（`k < 2h+6`）。 -/
noncomputable def piece (k : ℕ) : List Rg.X :=
  if k ≤ Sh.h + 1 then Rg.rpList (Sh.leftE k).2 (Sh.leftE (k + 1)).1
  else if k = Sh.h + 2 then Rg.rpList (Sh.leftE (Sh.h + 2)).2 (Sh.rightE (Sh.h + 2)).2
  else if k ≤ 2 * Sh.h + 4 then Rg.rpList (Sh.rightE (2 * Sh.h + 5 - k)).1
    (Sh.rightE (2 * Sh.h + 4 - k)).2
  else Rg.rpList (Sh.rightE 0).1 (Sh.leftE 0).1

/-- 外环。 -/
noncomputable def ringL : List Rg.X := catUpTo Sh.piece (2 * Sh.h + 6)

lemma piece_ne_nil (k : ℕ) : Sh.piece k ≠ [] := by
  unfold piece; split_ifs <;> exact RowGraph.rpList_ne_nil _ _

/-- 左段的点：在 `Hi` 处或其左。 -/
lemma mem_piece_left {k : ℕ} (hk : k ≤ Sh.h + 1) {x : Rg.X} (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.mid k ∧ 0 ≤ Rg.dist x (Sh.leftE k).2 := by
  unfold piece at hx
  rw [if_pos hk] at hx
  have hr : Rg.row (Sh.leftE k).2 = Rg.row (Sh.leftE (k + 1)).1 := by
    rw [(Sh.leftE_spec k).2.1, (Sh.leftE_spec (k + 1)).1]; push_cast; ring
  obtain ⟨hxr, hd⟩ := (RowGraph.mem_rp_iff hr x).1 ((RowGraph.mem_rpList _ _ x).1 hx)
  have hlo := Sh.leftE_lo k
  have hanti := RowGraph.dist_antisymm hr
  have hanti2 := RowGraph.dist_antisymm (g := (Sh.leftE k).2) (h := x) hxr.symm
  refine ⟨by rw [hxr, (Sh.leftE_spec k).2.1]; rfl, ?_⟩
  omega

/-- 右段的点：在 `Hi'` 处或其右。 -/
lemma mem_piece_right {k : ℕ} (hk1 : Sh.h + 3 ≤ k) (hk2 : k ≤ 2 * Sh.h + 4) {x : Rg.X}
    (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.mid (2 * Sh.h + 4 - k) ∧ 0 ≤ Rg.dist (Sh.rightE (2 * Sh.h + 4 - k)).2 x := by
  unfold piece at hx
  rw [if_neg (by omega), if_neg (by omega), if_pos hk2] at hx
  have he : 2 * Sh.h + 5 - k = (2 * Sh.h + 4 - k) + 1 := by omega
  rw [he] at hx
  set e := 2 * Sh.h + 4 - k
  have hr : Rg.row (Sh.rightE (e + 1)).1 = Rg.row (Sh.rightE e).2 := by
    rw [(Sh.rightE_spec e).2.1, (Sh.rightE_spec (e + 1)).1]; push_cast; ring
  obtain ⟨hxr, hd⟩ := (RowGraph.mem_rp_iff hr x).1 ((RowGraph.mem_rpList _ _ x).1 hx)
  have hlo := Sh.rightE_lo e
  have hanti := RowGraph.dist_antisymm hr
  have hsum := RowGraph.dist_add (g := (Sh.rightE e).2) (h := (Sh.rightE (e + 1)).1) (h' := x)
    hr.symm hxr.symm
  refine ⟨by rw [hxr, (Sh.rightE_spec (e + 1)).1]; unfold mid; push_cast; ring, ?_⟩
  omega

/-- 顶行、底行的段。 -/
lemma mem_piece_top {x : Rg.X} (hx : x ∈ Sh.piece (Sh.h + 2)) : Rg.row x = Sh.r₁ + Sh.h + 1 := by
  unfold piece at hx
  rw [if_neg (by omega), if_pos rfl] at hx
  obtain ⟨o, -, rfl⟩ := (RowGraph.mem_rpList _ _ x).1 hx
  rw [RowGraph.row_rp, (Sh.leftE_spec _).2.1]; push_cast; ring

lemma mem_piece_bot {x : Rg.X} (hx : x ∈ Sh.piece (2 * Sh.h + 5)) : Rg.row x = Sh.r₁ - 2 := by
  unfold piece at hx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hx
  obtain ⟨o, -, rfl⟩ := (RowGraph.mem_rpList _ _ x).1 hx
  rw [RowGraph.row_rp, (Sh.rightE_spec 0).1]; simp

/-- 外环在中间第 `e` 行的点：在左段（`Hi e` 处或其左）或右段（`Hi' e` 处或其右）。 -/
lemma mem_ringL_mid {x : Rg.X} (hx : x ∈ Sh.ringL) {e : ℕ} (he : e ≤ Sh.h + 1)
    (hr : Rg.row x = Sh.mid e) :
    0 ≤ Rg.dist x (Sh.leftE e).2 ∨ 0 ≤ Rg.dist (Sh.rightE e).2 x := by
  obtain ⟨k, hk, hxk⟩ := (mem_catUpTo Sh.piece).1 hx
  by_cases h1 : k ≤ Sh.h + 1
  · obtain ⟨hr', hd⟩ := Sh.mem_piece_left h1 hxk
    have : k = e := by unfold mid at hr hr'; omega
    subst this; exact Or.inl hd
  · by_cases h2 : k = Sh.h + 2
    · subst h2
      have := Sh.mem_piece_top hxk
      unfold mid at hr; omega
    · by_cases h3 : k ≤ 2 * Sh.h + 4
      · obtain ⟨hr', hd⟩ := Sh.mem_piece_right (by omega) h3 hxk
        have : 2 * Sh.h + 4 - k = e := by unfold mid at hr hr'; omega
        rw [this] at hd; exact Or.inr hd
      · have : k = 2 * Sh.h + 5 := by omega
        subst this
        have := Sh.mem_piece_bot hxk
        unfold mid at hr; omega

/-- 外环的点的行号在 `r₁-2 … r₁+h+1` 之间。 -/
lemma mem_ringL_row {x : Rg.X} (hx : x ∈ Sh.ringL) :
    Sh.r₁ - 2 ≤ Rg.row x ∧ Rg.row x ≤ Sh.r₁ + Sh.h + 1 := by
  obtain ⟨k, hk, hxk⟩ := (mem_catUpTo Sh.piece).1 hx
  by_cases h1 : k ≤ Sh.h + 1
  · have := (Sh.mem_piece_left h1 hxk).1; unfold mid at this; omega
  · by_cases h2 : k = Sh.h + 2
    · subst h2; have := Sh.mem_piece_top hxk; omega
    · by_cases h3 : k ≤ 2 * Sh.h + 4
      · have := (Sh.mem_piece_right (by omega) h3 hxk).1; unfold mid at this; omega
      · have : k = 2 * Sh.h + 5 := by omega
        subst this; have := Sh.mem_piece_bot hxk; omega

/-! ## 盘内的点 -/

/-- 盘内的点都在中间各行，且在左右参照点之间。 -/
lemma mem_R {u : Rg.X} (hu : u ∈ Sh.R) : ∃ e, e ≤ Sh.h + 1 ∧ Rg.row u = Sh.mid e ∧
    0 ≤ Rg.dist (Sh.refL (Sh.mid e)) u ∧ 0 ≤ Rg.dist u (Sh.refR (Sh.mid e)) := by
  have hh := Sh.hh
  rcases (Sh.hR u).1 hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨0, by omega, by rw [Sh.heb]; unfold mid; simp, ?_, ?_⟩
    · unfold refL mid
      rw [if_neg (by push_cast; omega), if_pos (by push_cast; ring), RowGraph.dist_self]
    · unfold refR mid
      rw [if_neg (by push_cast; omega), if_pos (by push_cast; ring), RowGraph.dist_self]
  · refine ⟨Sh.h + 1, le_refl _, by rw [Sh.het]; unfold mid; push_cast; ring, ?_, ?_⟩
    · unfold refL mid
      rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        RowGraph.dist_self]
    · unfold refR mid
      rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        RowGraph.dist_self]
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = Rg.row u - Sh.r₁ + 1 := ⟨(Rg.row u - Sh.r₁ + 1).toNat,
      Int.toNat_of_nonneg (by omega)⟩
    have hm : Sh.mid e = Rg.row u := by unfold mid; omega
    refine ⟨e, by omega, hm.symm, ?_, ?_⟩
    · unfold refL; rw [hm, if_pos ⟨h1, h2⟩]; exact h3
    · unfold refR; rw [hm, if_pos ⟨h1, h2⟩]; exact h4

lemma ringL_disj_R {x : Rg.X} (hx : x ∈ Sh.ringL) (hR : x ∈ Sh.R) : False := by
  obtain ⟨e, he, hr, h1, h2⟩ := Sh.mem_R hR
  have hrL := Sh.mid_row_refL e
  have hrR := Sh.row_refR (Sh.mid e)
  rcases Sh.mem_ringL_mid hx he hr with hd | hd
  · -- x 在 `Hi e` 处或其左，`Hi e` 严格在左参照点左边
    have hHi := Sh.hi_lt e
    have hrHi : Rg.row (Sh.leftE e).2 = Sh.mid e := (Sh.leftE_spec e).2.1
    have := RowGraph.dist_add (g := x) (h := (Sh.leftE e).2) (h' := Sh.refL (Sh.mid e))
      (hr.trans hrHi.symm) (hrHi.trans hrL.symm)
    have := RowGraph.dist_antisymm (g := Sh.refL (Sh.mid e)) (h := x) (hrL.trans hr.symm)
    omega
  · have hHi := Sh.refR_lt e
    have hrHi : Rg.row (Sh.rightE e).2 = Sh.mid e := (Sh.rightE_spec e).2.1
    have := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2) (h' := x)
      (hrR.trans hrHi.symm) (hrHi.trans hr.symm)
    have := RowGraph.dist_antisymm (g := x) (h := Sh.refR (Sh.mid e)) (hr.trans hrR.symm)
    omega

end Shape

end GNW.Five
