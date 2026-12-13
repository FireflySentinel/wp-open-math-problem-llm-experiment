module

public import GNW.TorusCylBasic
public import GNW.TorusCylArcHole
public import GNW.TorusCylArcGap
public import GNW.TorusCylArcSector

@[expose] public section

/-!
# 截弧的存在（PROOF.md 3.3 第二段）

接口由 br-gnw-lean-d 定下。`S`、`S'` 都是 `A` 的紧围线，`[cls S', cls S] ≠ 0`。把 `S'` 在圆柱
`Z = S.cut` 中按碰到 `S` 的地方（经过 `S` 的顶点，或经过 `S` 经过的面）断开；每一段（内部顶点、
内部经过的面都不碰 `S`）是 `Z` 中从洞到洞的弧。

做法：把 `S'` 的顶点与段所在的面排成周期序列（第 `2j` 个原子是第 `j` 个顶点，第 `2j+1` 个是第 `j`
段的面），碰到 `S` 的原子叫事件。每个事件有进洞、出洞（顶点事件看 `S'` 的进角、出角在 `Z` 中所在
的那一份的洞；面事件看 `S'` 的出角、进角在 `Z` 中所在的洞）。`Z` 中洞 `hIn` 的半边 `C` 平衡、类为
`curveCls S`（GNW/TorusCylArcHole.lean），交数公式给出 `S'.crossing C = [cls S, cls S'] ≠ 0`，而
`S'.crossing C` 按 `S'` 的顶点展开恰是各事件“出 − 进”之和，所以有相邻两个事件 `p < e`，
`p` 的出洞与 `e` 的进洞不同（GNW/TorusCylArcGap.lean）。这两个事件之间的一段就是截弧：
内部顶点用 `S'` 的角，端点落在 `S` 的顶点上时用该份的切口角。`A` 在各顶点处的扇区性质由 `A` 流量的
σ 势得到（GNW/TorusCylArcSector.lean）：紧围线在每个顶点处从低值走到高值。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

namespace CylArcAux

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-! ## 按 `ℕ` 编号的 `S'` -/

section Index

variable {n' : ℕ} (S' : M.VFCurve n')

/-- `S'` 的第 `j` 个进角（下标模 `n' + 1`）。 -/
def sIn (j : ℕ) : D := S'.inC (j : Fin (n' + 1))

/-- `S'` 的第 `j` 个出角（下标模 `n' + 1`）。 -/
def sOut (j : ℕ) : D := S'.outC (j : Fin (n' + 1))

lemma natCast_add_period (j : ℕ) : ((j + (n' + 1) : ℕ) : Fin (n' + 1)) = (j : Fin (n' + 1)) := by
  apply Fin.ext
  simp [Fin.val_natCast]

lemma sIn_add (j : ℕ) : sIn S' (j + (n' + 1)) = sIn S' j := by
  unfold sIn; rw [natCast_add_period]

lemma sOut_add (j : ℕ) : sOut S' (j + (n' + 1)) = sOut S' j := by
  unfold sOut; rw [natCast_add_period]

lemma vert_sOut (j : ℕ) : M.vert (sOut S' j) = M.vert (sIn S' j) := VFCurve.vert_outC S' _

lemma sameCycle_sIn_sOut (j : ℕ) : M.σ.SameCycle (sIn S' j) (sOut S' j) := S'.same_vertex _

lemma cornerFace_sOut (j : ℕ) : M.cornerFace (sOut S' j) = M.cornerFace (sIn S' (j + 1)) := by
  unfold sOut sIn
  rw [S'.same_face, Nat.cast_succ]

variable {S'}

lemma mod_eq_of_vert (hS' : S'.IsSimple) {j k : ℕ} (h : M.vert (sIn S' j) = M.vert (sIn S' k)) :
    j % (n' + 1) = k % (n' + 1) := by
  have h1 : (j : Fin (n' + 1)) = (k : Fin (n' + 1)) := hS'.1 h
  have := congrArg Fin.val h1
  simpa [Fin.val_natCast] using this

lemma mod_eq_of_face (hS' : S'.IsSimple) {j k : ℕ}
    (h : M.cornerFace (sOut S' j) = M.cornerFace (sOut S' k)) :
    j % (n' + 1) = k % (n' + 1) := by
  have h1 : (j : Fin (n' + 1)) = (k : Fin (n' + 1)) := hS'.2 h
  have := congrArg Fin.val h1
  simpa [Fin.val_natCast] using this

end Index

lemma eq_of_mod_eq {N j k : ℕ} (h : j % N = k % N) (hjk : j ≤ k) (hk : k < j + N) : j = k := by
  rcases Nat.eq_zero_or_pos (k - j) with h0 | hpos
  · omega
  · have h1 : (k - j) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have hd := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
    omega

lemma eq_add_of_mod_eq {N j k : ℕ} (h : j % N = k % N) (hjk : j < k) (hk : k ≤ j + N) :
    k = j + N := by
  have hpos : 0 < k - j := by omega
  have h1 : (k - j) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hd := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
  omega

lemma sum_range_two_mul (f : ℕ → ℤ) (N : ℕ) :
    ∑ t ∈ Finset.range (2 * N), f t = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-! ## `S` 的切口角与洞的指示 -/

section Hole

variable {n : ℕ} {S : M.VFCurve n}

lemma inSec_of_vert (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.inSec x = if x ∈ S.sector i then 1 else 0 := by
  unfold VFCurve.inSec
  by_cases h : x ∈ S.sector i
  · rw [if_pos ⟨i, h⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨i', hi'⟩
    have hv := VFCurve.mem_sector_vert hi'
    have hii : i' = i := hS.1 (hv.symm.trans hx)
    exact h (hii ▸ hi')

lemma inSec_of_not {x : D} (hx : ∀ i, M.vert x ≠ S.vertex i) : S.inSec x = 0 := by
  unfold VFCurve.inSec
  rw [if_neg]
  rintro ⟨i, hi⟩
  exact hx i (VFCurve.mem_sector_vert hi)

lemma holeInd_eq (x : D) : S.holeInd x = if S.cut.cornerFace x = S.hIn then 1 else 0 := by
  unfold VFCurve.holeInd
  rw [S.cut.cornerFace_eq]
  rfl

lemma holeInd_of_not {x : D} (hx : ∀ i, M.cornerFace x ≠ S.face i) : S.holeInd x = 0 := by
  unfold VFCurve.holeInd
  rw [if_neg]
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i h => hx i (by rw [M.cornerFace_eq]; exact h)
  exact (VFCurve.cut_face_ne_new_of_not_mem hz).1

lemma cut_cornerFace_inC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hIn :=
  VFCurve.cut_cornerFace_inC hS i 0

lemma cut_cornerFace_outC_eq_hOut (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hOut :=
  VFCurve.cut_cornerFace_outC hS i 0

lemma hIn_ne_hOut (hS : S.IsSimple) : S.hIn ≠ S.hOut :=
  VFCurve.cut_cornerFace_inC_ne_outC hS 0 0

lemma cut_cornerFace_hole (hS : S.IsSimple) {x : D} {i : Fin (n + 1)}
    (hx : M.cornerFace x = S.face i) :
    S.cut.cornerFace x = S.hIn ∨ S.cut.cornerFace x = S.hOut := by
  rw [S.cut.cornerFace_eq]
  exact VFCurve.cut_face_of_mem hS (z := M.α x) (by rw [← M.cornerFace_eq]; exact hx)

lemma holeInd_corner (hS : S.IsSimple) {x : D} {i : Fin (n + 1)}
    (hx : x = S.inC i ∨ x = S.outC i) : S.holeInd x = 1 - S.inSec x := by
  rw [holeInd_eq]
  rcases hx with rfl | rfl
  · rw [if_pos (cut_cornerFace_inC_eq_hIn hS i), inSec_of_vert hS (i := i) rfl,
      if_neg (VFCurve.inC_not_mem_sector i)]
    norm_num
  · rw [cut_cornerFace_outC_eq_hOut hS i, if_neg (hIn_ne_hOut hS).symm,
      inSec_of_vert hS (i := i) (VFCurve.vert_outC S i), if_pos (VFCurve.outC_mem_sector i)]
    norm_num

lemma cornerFace_corner {x : D} {i : Fin (n + 1)} (hx : x = S.inC i ∨ x = S.outC i) :
    ∃ i', M.cornerFace x = S.face i' := by
  rcases hx with rfl | rfl
  · exact ⟨i - 1, by unfold VFCurve.face; rw [S.same_face, sub_add_cancel]⟩
  · exact ⟨i, rfl⟩

lemma inSec_eq_of_cut_vert (hS : S.IsSimple) {x y : D} {i : Fin (n + 1)}
    (hx : M.vert x = S.vertex i) (h : S.cut.vert x = S.cut.vert y) : S.inSec x = S.inSec y := by
  have hy : M.vert y = S.vertex i := (VFCurve.vert_eq_of_cut_vert_eq h).symm.trans hx
  rw [inSec_of_vert hS hx, inSec_of_vert hS hy]
  have hiff : x ∈ S.sector i ↔ y ∈ S.sector i := by
    rw [← VFCurve.cut_vert_eq_outC_iff hS i x, ← VFCurve.cut_vert_eq_outC_iff hS i y, h]
  by_cases hs : x ∈ S.sector i
  · rw [if_pos hs, if_pos (hiff.1 hs)]
  · rw [if_neg hs, if_neg (fun h' => hs (hiff.2 h'))]

variable (S) in
open Classical in
/-- 切口角：`x` 在 `S` 的第 `i` 个顶点处时，`x` 所在那一份在洞里的角（扇区里为 `outC i`，否则为
`inC i`）。 -/
noncomputable def cc (x : D) : D :=
  if h : ∃ i, M.vert x = S.vertex i then
    (if x ∈ S.sector h.choose then S.outC h.choose else S.inC h.choose)
  else x

lemma cc_eq (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    cc S x = if x ∈ S.sector i then S.outC i else S.inC i := by
  unfold cc
  have h : ∃ i, M.vert x = S.vertex i := ⟨i, hx⟩
  rw [dif_pos h]
  have hc : h.choose = i := hS.1 (h.choose_spec.symm.trans hx)
  rw [hc]

lemma cc_corner (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    cc S x = S.inC i ∨ cc S x = S.outC i := by
  rw [cc_eq hS hx]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma vert_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    M.vert (cc S x) = S.vertex i := by
  rcases cc_corner hS hx with h | h <;> rw [h]
  · rfl
  · exact VFCurve.vert_outC S i

lemma cut_vert_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.cut.vert (cc S x) = S.cut.vert x := by
  rw [cc_eq hS hx]
  split_ifs with hs
  · exact ((VFCurve.cut_vert_eq_outC_iff hS i x).2 hs).symm
  · exact ((VFCurve.cut_vert_eq_inC_iff hS i x).2 ⟨hx, hs⟩).symm

lemma cut_cornerFace_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.cut.cornerFace (cc S x) = if x ∈ S.sector i then S.hOut else S.hIn := by
  rw [cc_eq hS hx]
  split_ifs
  · exact cut_cornerFace_outC_eq_hOut hS i
  · exact cut_cornerFace_inC_eq_hIn hS i

end Hole

/-! ## 事件 -/

section Events

variable {n n' : ℕ} (S : M.VFCurve n) (S' : M.VFCurve n')

/-- 第 `t` 个原子碰到 `S`：`t = 2j` 时 `S'` 的第 `j` 个顶点是 `S` 的顶点，`t = 2j + 1` 时 `S'` 第 `j`
段所在的面是 `S` 经过的面。 -/
def Ev (t : ℕ) : Prop :=
  (t % 2 = 0 ∧ ∃ i, M.vert (sIn S' (t / 2)) = S.vertex i) ∨
    (t % 2 = 1 ∧ ∃ i, M.cornerFace (sOut S' (t / 2)) = S.face i)

instance : DecidablePred (Ev S S') := fun t => by unfold Ev; infer_instance

/-- 事件的进洞（`1` 表示 `hIn`）。 -/
noncomputable def evIn (t : ℕ) : ℤ :=
  if t % 2 = 0 then 1 - S.inSec (sIn S' (t / 2)) else S.holeInd (sOut S' (t / 2))

/-- 事件的出洞（`1` 表示 `hIn`）。 -/
noncomputable def evOut (t : ℕ) : ℤ :=
  if t % 2 = 0 then 1 - S.inSec (sOut S' (t / 2)) else S.holeInd (sIn S' (t / 2 + 1))

lemma Ev_two_mul (j : ℕ) : Ev S S' (2 * j) ↔ ∃ i, M.vert (sIn S' j) = S.vertex i := by
  unfold Ev
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  rw [h1, h2]
  simp

lemma Ev_two_mul_add_one (j : ℕ) :
    Ev S S' (2 * j + 1) ↔ ∃ i, M.cornerFace (sOut S' j) = S.face i := by
  unfold Ev
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]
  simp

lemma evIn_two_mul (j : ℕ) : evIn S S' (2 * j) = 1 - S.inSec (sIn S' j) := by
  unfold evIn; rw [if_pos (by omega), show 2 * j / 2 = j by omega]

lemma evIn_two_mul_add_one (j : ℕ) : evIn S S' (2 * j + 1) = S.holeInd (sOut S' j) := by
  unfold evIn; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

lemma evOut_two_mul (j : ℕ) : evOut S S' (2 * j) = 1 - S.inSec (sOut S' j) := by
  unfold evOut; rw [if_pos (by omega), show 2 * j / 2 = j by omega]

lemma evOut_two_mul_add_one (j : ℕ) : evOut S S' (2 * j + 1) = S.holeInd (sIn S' (j + 1)) := by
  unfold evOut; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

lemma Ev_add (t : ℕ) : Ev S S' (t + 2 * (n' + 1)) ↔ Ev S S' t := by
  unfold Ev
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, sIn_add, sOut_add]

lemma evIn_add (t : ℕ) : evIn S S' (t + 2 * (n' + 1)) = evIn S S' t := by
  unfold evIn
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, sIn_add, sOut_add]

lemma evOut_add (t : ℕ) : evOut S S' (t + 2 * (n' + 1)) = evOut S S' t := by
  unfold evOut
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 + 1 = t / 2 + 1 + (n' + 1) := by omega
  have h3 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, h3, sIn_add, sOut_add]

/-- 交数按事件展开。 -/
theorem crossing_eq_sum (hS : S.IsSimple) :
    S'.crossing S.holeSet = ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (Ev S S'),
      (evOut S S' t - evIn S S' t) := by
  rw [VFCurve.crossing_holeSet hS S', Finset.sum_filter, sum_range_two_mul]
  have hL : ∑ j : Fin (n' + 1), ((S.holeInd (S'.inC j) + S.inSec (S'.inC j)) -
      (S.holeInd (S'.outC j) + S.inSec (S'.outC j))) =
      ∑ j ∈ Finset.range (n' + 1), ((S.holeInd (sIn S' j) + S.inSec (sIn S' j)) -
        (S.holeInd (sOut S' j) + S.inSec (sOut S' j))) := by
    rw [Finset.sum_range (fun j => (S.holeInd (sIn S' j) + S.inSec (sIn S' j)) -
        (S.holeInd (sOut S' j) + S.inSec (sOut S' j)))]
    simp only [sIn, sOut, Fin.cast_val_eq_self]
  rw [hL]
  have h1 : ∀ j, (if Ev S S' (2 * j) then evOut S S' (2 * j) - evIn S S' (2 * j) else 0) =
      S.inSec (sIn S' j) - S.inSec (sOut S' j) := by
    intro j
    rw [evOut_two_mul, evIn_two_mul]
    by_cases h : Ev S S' (2 * j)
    · rw [if_pos h]; ring
    · rw [if_neg h]
      have hn : ∀ i, M.vert (sIn S' j) ≠ S.vertex i := fun i hi => h ((Ev_two_mul S S' j).2 ⟨i, hi⟩)
      rw [inSec_of_not hn, inSec_of_not (by rw [vert_sOut]; exact hn)]
      ring
  have h2 : ∀ j, (if Ev S S' (2 * j + 1) then evOut S S' (2 * j + 1) - evIn S S' (2 * j + 1)
      else 0) = S.holeInd (sIn S' (j + 1)) - S.holeInd (sOut S' j) := by
    intro j
    rw [evOut_two_mul_add_one, evIn_two_mul_add_one]
    by_cases h : Ev S S' (2 * j + 1)
    · rw [if_pos h]
    · rw [if_neg h]
      have hn : ∀ i, M.cornerFace (sOut S' j) ≠ S.face i :=
        fun i hi => h ((Ev_two_mul_add_one S S' j).2 ⟨i, hi⟩)
      rw [holeInd_of_not hn, holeInd_of_not (by rw [← cornerFace_sOut]; exact hn)]
      ring
  simp only [h1, h2]
  have h3 : ∑ j ∈ Finset.range (n' + 1), (S.holeInd (sIn S' j) - S.holeInd (sIn S' (j + 1))) = 0 := by
    rw [Finset.sum_range_sub' (fun j => S.holeInd (sIn S' j))]
    have := sIn_add S' 0
    rw [zero_add] at this
    rw [this, sub_self]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Events

/-! ## 相邻两个换洞的事件 -/

variable {n n' : ℕ} (S : M.VFCurve n) (S' : M.VFCurve n')

/-- 相邻的两个事件 `p < e`（中间没有事件），`p` 的出洞与 `e` 的进洞不同。 -/
structure Gap where
  p : ℕ
  e : ℕ
  hp : Ev S S' p
  he : Ev S S' e
  hpe : p < e
  hle : e ≤ p + 2 * (n' + 1)
  hgap : ∀ s, p < s → s < e → ¬ Ev S S' s
  hne : evOut S S' p ≠ evIn S S' e

namespace Gap

variable {S S'} (G : Gap S S')

/-- 弧的第一个顶点在 `S'` 中的编号。 -/
def a : ℕ := (G.p + 1) / 2

/-- 弧的最后一个顶点在 `S'` 中的编号。 -/
def b : ℕ := G.e / 2

/-- 弧经过 `m + 1` 个顶点。 -/
def m : ℕ := G.b - G.a

lemma a_le_b : G.a ≤ G.b := by
  have := G.hpe; unfold a b; omega

lemma b_eq : G.b = G.a + G.m := by
  have := G.a_le_b; unfold m; omega

lemma m_le : G.m ≤ n' + 1 := by
  have := G.hpe; have := G.hle; unfold m a b; omega

lemma p_even (h : G.p % 2 = 0) : G.p = 2 * G.a := by
  unfold a; omega

lemma p_odd (h : G.p % 2 = 1) : G.p = 2 * (G.a - 1) + 1 ∧ 1 ≤ G.a := by
  unfold a; omega

lemma e_even (h : G.e % 2 = 0) : G.e = 2 * G.b := by
  unfold b; omega

lemma e_odd (h : G.e % 2 = 1) : G.e = 2 * G.b + 1 := by
  unfold b; omega

lemma not_both (h : G.m = 0) : ¬ (G.p % 2 = 0 ∧ G.e % 2 = 0) := by
  have := G.hpe; unfold m a b at h; omega

lemma m_eq_N (h : G.m = n' + 1) : G.p % 2 = 0 ∧ G.e % 2 = 0 := by
  have := G.hpe; have := G.hle; unfold m a b at h; omega

lemma nonS_vertex (k : ℕ) (hk : k ≤ G.m) (h0 : k ≠ 0 ∨ G.p % 2 = 1)
    (h1 : k ≠ G.m ∨ G.e % 2 = 1) : ∀ i, M.vert (sIn S' (G.a + k)) ≠ S.vertex i := by
  intro i hi
  have hpe := G.hpe
  have hb := G.b_eq
  refine G.hgap (2 * (G.a + k)) ?_ ?_ ((Ev_two_mul S S' _).2 ⟨i, hi⟩)
  · unfold a; omega
  · unfold b at hb; omega

lemma nonS_face (k : ℕ) (hk : k < G.m) : ∀ i, M.cornerFace (sOut S' (G.a + k)) ≠ S.face i := by
  intro i hi
  have hpe := G.hpe
  have hb := G.b_eq
  refine G.hgap (2 * (G.a + k) + 1) ?_ ?_ ((Ev_two_mul_add_one S S' _).2 ⟨i, hi⟩)
  · unfold a; omega
  · unfold b at hb; omega

lemma start_vertex (h : G.p % 2 = 0) : ∃ i, M.vert (sIn S' G.a) = S.vertex i := by
  have := G.hp
  rw [G.p_even h, Ev_two_mul] at this
  exact this

lemma end_vertex (h : G.e % 2 = 0) : ∃ i, M.vert (sIn S' G.b) = S.vertex i := by
  have := G.he
  rw [G.e_even h, Ev_two_mul] at this
  exact this

lemma start_face (h : G.p % 2 = 1) : ∃ i, M.cornerFace (sIn S' G.a) = S.face i := by
  obtain ⟨hp1, ha⟩ := G.p_odd h
  have := G.hp
  rw [hp1, Ev_two_mul_add_one, cornerFace_sOut, Nat.sub_add_cancel ha] at this
  exact this

lemma end_face (h : G.e % 2 = 1) : ∃ i, M.cornerFace (sOut S' G.b) = S.face i := by
  have := G.he
  rw [G.e_odd h, Ev_two_mul_add_one] at this
  exact this

lemma evOut_p_even (h : G.p % 2 = 0) : evOut S S' G.p = 1 - S.inSec (sOut S' G.a) := by
  rw [G.p_even h, evOut_two_mul]

lemma evOut_p_odd (h : G.p % 2 = 1) : evOut S S' G.p = S.holeInd (sIn S' G.a) := by
  obtain ⟨hp1, ha⟩ := G.p_odd h
  rw [hp1, evOut_two_mul_add_one, Nat.sub_add_cancel ha]

lemma evIn_e_even (h : G.e % 2 = 0) : evIn S S' G.e = 1 - S.inSec (sIn S' G.b) := by
  rw [G.e_even h, evIn_two_mul]

lemma evIn_e_odd (h : G.e % 2 = 1) : evIn S S' G.e = S.holeInd (sOut S' G.b) := by
  rw [G.e_odd h, evIn_two_mul_add_one]

/-- 起点在 `S` 的顶点上时，`S'` 的出角不是切口角。 -/
lemma start_not_corner (hS : S.IsSimple) (h : G.p % 2 = 0) (i : Fin (n + 1)) :
    sOut S' G.a ≠ S.inC i ∧ sOut S' G.a ≠ S.outC i := by
  have key : ∀ x, (x = S.inC i ∨ x = S.outC i) → x = sOut S' G.a → False := by
    intro x hx hxe
    obtain ⟨i', hi'⟩ := cornerFace_corner (S := S) hx
    rw [hxe] at hi'
    have hpa := G.p_even h
    have hev : Ev S S' (G.p + 1) := by
      rw [hpa, Ev_two_mul_add_one]; exact ⟨i', hi'⟩
    have he1 : G.e = G.p + 1 := by
      by_contra hne'
      exact G.hgap (G.p + 1) (by omega) (by have := G.hpe; omega) hev
    have hodd : G.e % 2 = 1 := by omega
    have hb : G.b = G.a := by unfold b; omega
    apply G.hne
    rw [G.evOut_p_even h, G.evIn_e_odd hodd, hb,
      holeInd_corner hS (by rw [← hxe]; exact hx)]
  exact ⟨fun h' => key _ (Or.inl rfl) h'.symm, fun h' => key _ (Or.inr rfl) h'.symm⟩

/-- 终点在 `S` 的顶点上时，`S'` 的进角不是切口角。 -/
lemma end_not_corner (hS : S.IsSimple) (h : G.e % 2 = 0) (i : Fin (n + 1)) :
    sIn S' G.b ≠ S.inC i ∧ sIn S' G.b ≠ S.outC i := by
  have key : ∀ x, (x = S.inC i ∨ x = S.outC i) → x = sIn S' G.b → False := by
    intro x hx hxe
    obtain ⟨i', hi'⟩ := cornerFace_corner (S := S) hx
    rw [hxe] at hi'
    have heb := G.e_even h
    have hb1 : 1 ≤ G.b := by have := G.hpe; omega
    have hev : Ev S S' (G.e - 1) := by
      rw [show G.e - 1 = 2 * (G.b - 1) + 1 by omega, Ev_two_mul_add_one, cornerFace_sOut,
        Nat.sub_add_cancel hb1]
      exact ⟨i', hi'⟩
    have hp1 : G.p = G.e - 1 := by
      by_contra hne'
      exact G.hgap (G.e - 1) (by have := G.hpe; omega) (by omega) hev
    have hodd : G.p % 2 = 1 := by omega
    have ha : G.a = G.b := by unfold a; omega
    apply G.hne
    rw [G.evOut_p_odd hodd, G.evIn_e_even h, ha, holeInd_corner hS (by rw [← hxe]; exact hx)]
  exact ⟨fun h' => key _ (Or.inl rfl) h'.symm, fun h' => key _ (Or.inr rfl) h'.symm⟩

/-! ### 弧的角 -/

/-- 弧在第 `k` 个顶点处的进角。 -/
noncomputable def aIn (k : ℕ) : D :=
  if k = 0 ∧ G.p % 2 = 0 then cc S (sOut S' (G.a + k)) else sIn S' (G.a + k)

/-- 弧在第 `k` 个顶点处的出角。 -/
noncomputable def aOut (k : ℕ) : D :=
  if k = G.m ∧ G.e % 2 = 0 then cc S (sIn S' (G.a + k)) else sOut S' (G.a + k)

/-- 弧的顶点的三种情形：不在 `S` 上（用 `S'` 的角）；起点在 `S` 的顶点上；终点在 `S` 的顶点上。 -/
lemma kind (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    (G.aIn k = sIn S' (G.a + k) ∧ G.aOut k = sOut S' (G.a + k) ∧
        ∀ i, M.vert (sIn S' (G.a + k)) ≠ S.vertex i) ∨
      (k = 0 ∧ G.p % 2 = 0 ∧ G.aIn k = cc S (sOut S' G.a) ∧ G.aOut k = sOut S' G.a ∧
        ∃ i, M.vert (sOut S' G.a) = S.vertex i) ∨
      (k = G.m ∧ G.e % 2 = 0 ∧ G.aIn k = sIn S' G.b ∧ G.aOut k = cc S (sIn S' G.b) ∧
        ∃ i, M.vert (sIn S' G.b) = S.vertex i) := by
  by_cases h0 : k = 0 ∧ G.p % 2 = 0
  · obtain ⟨rfl, hp0⟩ := h0
    right; left
    have hout : ¬ (0 = G.m ∧ G.e % 2 = 0) := fun h => G.not_both h.1.symm ⟨hp0, h.2⟩
    obtain ⟨i, hi⟩ := G.start_vertex hp0
    refine ⟨rfl, hp0, ?_, ?_, i, (vert_sOut S' _).trans hi⟩
    · unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    · unfold aOut; rw [if_neg hout, add_zero]
  · by_cases h1 : k = G.m ∧ G.e % 2 = 0
    · obtain ⟨hkm, he0⟩ := h1
      right; right
      refine ⟨hkm, he0, ?_, ?_, G.end_vertex he0⟩
      · unfold aIn; rw [if_neg h0, hkm, ← G.b_eq]
      · unfold aOut; rw [if_pos ⟨hkm, he0⟩, hkm, ← G.b_eq]
    · left
      refine ⟨by unfold aIn; rw [if_neg h0], by unfold aOut; rw [if_neg h1], ?_⟩
      exact G.nonS_vertex k hk (by omega) (by omega)

lemma aIn_of_ne (k : ℕ) (hk : k ≠ 0) : G.aIn k = sIn S' (G.a + k) := by
  unfold aIn; rw [if_neg (fun h => hk h.1)]

lemma aOut_of_ne (k : ℕ) (hk : k ≠ G.m) : G.aOut k = sOut S' (G.a + k) := by
  unfold aOut; rw [if_neg (fun h => hk h.1)]

lemma vert_aIn (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    M.vert (G.aIn k) = M.vert (sIn S' (G.a + k)) := by
  rcases G.kind hS k hk with ⟨h1, -, -⟩ | ⟨rfl, -, h1, -, i, hi⟩ | ⟨hkm, -, h1, -, -⟩
  · rw [h1]
  · rw [h1, vert_cc hS hi, ← hi, vert_sOut, add_zero]
  · rw [h1, hkm, ← G.b_eq]

/-! ### 两端的洞 -/

/-- 弧的起始面。 -/
noncomputable def bL : S.cut.Face := S.cut.cornerFace (G.aIn 0)

/-- 弧的终止面。 -/
noncomputable def bR : S.cut.Face := S.cut.cornerFace (G.aOut G.m)

lemma bL_hole (hS : S.IsSimple) :
    (G.bL = S.hIn ∨ G.bL = S.hOut) ∧ evOut S S' G.p = if G.bL = S.hIn then 1 else 0 := by
  unfold bL
  by_cases hp0 : G.p % 2 = 0
  · obtain ⟨i, hi⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i := (vert_sOut S' _).trans hi
    have h0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    rw [h0, cut_cornerFace_cc hS hx, G.evOut_p_even hp0, inSec_of_vert hS hx]
    by_cases hs : sOut S' G.a ∈ S.sector i
    · rw [if_pos hs, if_pos hs, if_neg (hIn_ne_hOut hS).symm]
      exact ⟨Or.inr rfl, by norm_num⟩
    · rw [if_neg hs, if_neg hs, if_pos rfl]
      exact ⟨Or.inl rfl, by norm_num⟩
  · have hp1 : G.p % 2 = 1 := by omega
    have h0 : G.aIn 0 = sIn S' G.a := by
      unfold aIn; rw [if_neg (fun h => hp0 h.2), add_zero]
    obtain ⟨i, hi⟩ := G.start_face hp1
    rw [h0, G.evOut_p_odd hp1, holeInd_eq]
    exact ⟨cut_cornerFace_hole hS hi, rfl⟩

lemma bR_hole (hS : S.IsSimple) :
    (G.bR = S.hIn ∨ G.bR = S.hOut) ∧ evIn S S' G.e = if G.bR = S.hIn then 1 else 0 := by
  unfold bR
  by_cases he0 : G.e % 2 = 0
  · obtain ⟨i, hi⟩ := G.end_vertex he0
    have h0 : G.aOut G.m = cc S (sIn S' G.b) := by
      unfold aOut; rw [if_pos ⟨rfl, he0⟩, ← G.b_eq]
    rw [h0, cut_cornerFace_cc hS hi, G.evIn_e_even he0, inSec_of_vert hS hi]
    by_cases hs : sIn S' G.b ∈ S.sector i
    · rw [if_pos hs, if_pos hs, if_neg (hIn_ne_hOut hS).symm]
      exact ⟨Or.inr rfl, by norm_num⟩
    · rw [if_neg hs, if_neg hs, if_pos rfl]
      exact ⟨Or.inl rfl, by norm_num⟩
  · have he1 : G.e % 2 = 1 := by omega
    have h0 : G.aOut G.m = sOut S' G.b := by
      unfold aOut; rw [if_neg (fun h => he0 h.2), ← G.b_eq]
    obtain ⟨i, hi⟩ := G.end_face he1
    rw [h0, G.evIn_e_odd he1, holeInd_eq]
    exact ⟨cut_cornerFace_hole hS hi, rfl⟩

lemma holes (hS : S.IsSimple) :
    (G.bL = S.hOut ∧ G.bR = S.hIn) ∨ (G.bL = S.hIn ∧ G.bR = S.hOut) := by
  obtain ⟨hL, hLv⟩ := G.bL_hole hS
  obtain ⟨hR, hRv⟩ := G.bR_hole hS
  have hne := G.hne
  rw [hLv, hRv] at hne
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · rw [hL, hR] at hne; exact absurd rfl hne
  · exact Or.inr ⟨hL, hR⟩
  · exact Or.inl ⟨hL, hR⟩
  · rw [hL, hR] at hne; exact absurd rfl hne

lemma bL_ne_bR (hS : S.IsSimple) : G.bL ≠ G.bR := by
  rcases G.holes hS with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rw [hL, hR]
  · exact (hIn_ne_hOut hS).symm
  · exact hIn_ne_hOut hS

/-! ### 弧 -/

lemma same_vertex (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    S.cut.σ.SameCycle (G.aIn k) (G.aOut k) := by
  rcases G.kind hS k hk with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, i, hi⟩ | ⟨-, -, h1, h2, i, hi⟩
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact (VFCurve.cut_vert_eq_iff_of_not h3 _).2 (vert_sOut S' _).symm
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact cut_vert_cc hS hi
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact (cut_vert_cc hS hi).symm

lemma ne' (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) : G.aIn k ≠ G.aOut k := by
  rcases G.kind hS k hk with ⟨h1, h2, -⟩ | ⟨-, hp0, h1, h2, i, hi⟩ | ⟨-, he0, h1, h2, i, hi⟩
  · rw [h1, h2]; exact S'.ne _
  · rw [h1, h2]
    have hnc := G.start_not_corner hS hp0 i
    rcases cc_corner hS hi with h | h <;> rw [h]
    · exact fun e => hnc.1 e.symm
    · exact fun e => hnc.2 e.symm
  · rw [h1, h2]
    have hnc := G.end_not_corner hS he0 i
    rcases cc_corner hS hi with h | h <;> rw [h]
    · exact hnc.1
    · exact hnc.2

lemma innerFace_eq (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) = S.cut.face (M.α (sOut S' (G.a + k))) := by
  rw [G.aOut_of_ne k (by omega), S.cut.cornerFace_eq]
  rfl

lemma nonS_face' (k : ℕ) (hk : k < G.m) : ∀ i, M.face (M.α (sOut S' (G.a + k))) ≠ S.face i :=
  fun i h => G.nonS_face k hk i (by rw [M.cornerFace_eq]; exact h)

lemma same_face (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) = S.cut.cornerFace (G.aIn (k + 1)) := by
  rw [G.innerFace_eq k hk, G.aIn_of_ne (k + 1) (by omega), S.cut.cornerFace_eq]
  refine (VFCurve.cut_face_eq_iff_of_not_mem (G.nonS_face' k hk) _).2 ?_
  show M.face (M.α (sOut S' (G.a + k))) = M.face (M.α (sIn S' (G.a + (k + 1))))
  rw [← M.cornerFace_eq, ← M.cornerFace_eq, cornerFace_sOut, ← add_assoc]

/-- 弧。 -/
noncomputable def arc (hS : S.IsSimple) : S.cut.VFArc G.bL G.bR G.m where
  inC k := G.aIn k.val
  outC k := G.aOut k.val
  same_vertex k := G.same_vertex hS k.val (Nat.lt_succ_iff.1 k.isLt)
  ne k := G.ne' hS k.val (Nat.lt_succ_iff.1 k.isLt)
  start := by simp only [Fin.val_zero]; rfl
  stop := rfl
  same_face k := G.same_face k.val k.isLt

@[simp] lemma arc_inC (hS : S.IsSimple) (k : Fin (G.m + 1)) : (G.arc hS).inC k = G.aIn k.val := rfl

@[simp] lemma arc_outC (hS : S.IsSimple) (k : Fin (G.m + 1)) : (G.arc hS).outC k = G.aOut k.val :=
  rfl

lemma vertex_inj (hS : S.IsSimple) (hS' : S'.IsSimple) :
    Injective fun k : Fin (G.m + 1) => S.cut.vert (G.aIn k.val) := by
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 ≤ G.m → S.cut.vert (G.aIn k1) ≠ S.cut.vert (G.aIn k2) := by
    intro k1 k2 h12 h2 heq
    have hM := VFCurve.vert_eq_of_cut_vert_eq heq
    rw [G.vert_aIn hS k1 (by omega), G.vert_aIn hS k2 h2] at hM
    have hm := G.m_le
    have hN := eq_add_of_mod_eq (mod_eq_of_vert hS' hM) (by omega) (by omega)
    have hk1 : k1 = 0 := by omega
    have hk2 : k2 = G.m := by omega
    have hmN : G.m = n' + 1 := by omega
    obtain ⟨hp0, he0⟩ := G.m_eq_N hmN
    subst hk1 hk2
    have hA0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    have hAm : G.aIn G.m = sIn S' G.a := by
      rw [G.aIn_of_ne _ (by omega), hmN, sIn_add]
    obtain ⟨i, hi⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i := (vert_sOut S' _).trans hi
    rw [hA0, hAm, cut_vert_cc hS hx] at heq
    have hsec := inSec_eq_of_cut_vert hS hx heq
    apply G.hne
    rw [G.evOut_p_even hp0, G.evIn_e_even he0, G.b_eq, hmN, sIn_add, hsec]
  intro k1 k2 h
  apply Fin.ext
  rcases lt_trichotomy k1.val k2.val with h' | h' | h'
  · exact absurd h (key _ _ h' (Nat.lt_succ_iff.1 k2.isLt))
  · exact h'
  · exact absurd h.symm (key _ _ h' (Nat.lt_succ_iff.1 k1.isLt))

lemma innerFace_inj (hS' : S'.IsSimple) :
    Injective fun k : Fin G.m => S.cut.cornerFace (G.aOut k.val) := by
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 < G.m →
      S.cut.cornerFace (G.aOut k1) ≠ S.cut.cornerFace (G.aOut k2) := by
    intro k1 k2 h12 h2 heq
    rw [G.innerFace_eq k1 (by omega), G.innerFace_eq k2 h2] at heq
    have hM := (VFCurve.cut_face_eq_iff_of_not_mem (G.nonS_face' k1 (by omega)) _).1 heq
    rw [← M.cornerFace_eq, ← M.cornerFace_eq] at hM
    have hm := G.m_le
    have := eq_of_mod_eq (mod_eq_of_face hS' hM) (by omega) (by omega)
    omega
  intro k1 k2 h
  apply Fin.ext
  rcases lt_trichotomy k1.val k2.val with h' | h' | h'
  · exact absurd h (key _ _ h' k2.isLt)
  · exact h'
  · exact absurd h.symm (key _ _ h' k1.isLt)

lemma innerFace_ne (hS : S.IsSimple) (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) ≠ G.bL ∧ S.cut.cornerFace (G.aOut k) ≠ G.bR := by
  rw [G.innerFace_eq k hk]
  have h := VFCurve.cut_face_ne_new_of_not_mem (S := S) (G.nonS_face' k hk)
  have hh : ∀ F : S.cut.Face, (F = S.hIn ∨ F = S.hOut) →
      S.cut.face (M.α (sOut S' (G.a + k))) ≠ F := by
    rintro F (rfl | rfl)
    · exact h.1
    · exact h.2
  exact ⟨hh _ (G.bL_hole hS).1, hh _ (G.bR_hole hS).1⟩

lemma isSimple (hS : S.IsSimple) (hS' : S'.IsSimple) : (G.arc hS).IsSimple :=
  ⟨G.vertex_inj hS hS', G.innerFace_inj hS', fun k => G.innerFace_ne hS k.val k.isLt,
    G.bL_ne_bR hS⟩

lemma inner' (k : ℕ) (hk0 : 0 < k) (hkm : k < G.m) :
    ∀ i, M.vert (G.aIn k) ≠ S.vertex i := by
  rw [G.aIn_of_ne k (by omega)]
  exact G.nonS_vertex k hkm.le (Or.inl (by omega)) (Or.inl (by omega))

lemma start' (hS : S.IsSimple) (i : Fin (n + 1)) (hi : M.vert (G.aIn 0) = S.vertex i) :
    G.aIn 0 = S.inC i ∨ G.aIn 0 = S.outC i ∨
      (G.m = 0 ∧ (G.aOut G.m = S.inC i ∨ G.aOut G.m = S.outC i)) := by
  by_cases hp0 : G.p % 2 = 0
  · obtain ⟨i', hi'⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i' := (vert_sOut S' _).trans hi'
    have h0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    rw [h0] at hi ⊢
    have hii : i' = i := hS.1 ((vert_cc hS hx).symm.trans hi)
    subst hii
    rcases cc_corner hS hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have h0 : G.aIn 0 = sIn S' G.a := by
      unfold aIn; rw [if_neg (fun h => hp0 h.2), add_zero]
    rw [h0] at hi
    by_cases hme : G.m = 0 ∧ G.e % 2 = 0
    · right; right
      refine ⟨hme.1, ?_⟩
      have hb : G.b = G.a := by rw [G.b_eq, hme.1, add_zero]
      have hm : G.aOut G.m = cc S (sIn S' G.b) := by
        unfold aOut; rw [if_pos ⟨rfl, hme.2⟩, ← G.b_eq]
      rw [hm, hb]
      exact cc_corner hS hi
    · exfalso
      have := G.nonS_vertex 0 (Nat.zero_le _) (Or.inr (by omega)) (by omega)
      rw [add_zero] at this
      exact this i hi

lemma stop' (hS : S.IsSimple) (i : Fin (n + 1)) (hi : M.vert (G.aOut G.m) = S.vertex i) :
    G.aOut G.m = S.inC i ∨ G.aOut G.m = S.outC i ∨
      (G.m = 0 ∧ (G.aIn 0 = S.inC i ∨ G.aIn 0 = S.outC i)) := by
  by_cases he0 : G.e % 2 = 0
  · obtain ⟨i', hi'⟩ := G.end_vertex he0
    have h0 : G.aOut G.m = cc S (sIn S' G.b) := by
      unfold aOut; rw [if_pos ⟨rfl, he0⟩, ← G.b_eq]
    rw [h0] at hi ⊢
    have hii : i' = i := hS.1 ((vert_cc hS hi').symm.trans hi)
    subst hii
    rcases cc_corner hS hi' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have h0 : G.aOut G.m = sOut S' G.b := by
      unfold aOut; rw [if_neg (fun h => he0 h.2), ← G.b_eq]
    rw [h0, vert_sOut] at hi
    by_cases hmp : G.m = 0 ∧ G.p % 2 = 0
    · right; right
      refine ⟨hmp.1, ?_⟩
      have hb : G.b = G.a := by rw [G.b_eq, hmp.1, add_zero]
      have hm : G.aIn 0 = cc S (sOut S' G.a) := by
        unfold aIn; rw [if_pos ⟨rfl, hmp.2⟩, add_zero]
      rw [hm]
      rw [hb] at hi
      exact cc_corner hS ((vert_sOut S' _).trans hi)
    · exfalso
      have := G.nonS_vertex G.m le_rfl (by omega) (Or.inr (by omega))
      rw [← G.b_eq] at this
      exact this i hi

/-- 截弧。 -/
noncomputable def toCylArc (hS : S.IsSimple) (hS' : S'.IsSimple) : CylArc S where
  m := G.m
  bL := G.bL
  bR := G.bR
  arc := G.arc hS
  simple := G.isSimple hS hS'
  holes := G.holes hS
  inner k hk0 hkm i := G.inner' k.val hk0 hkm i
  start i hi := G.start' hS i hi
  stop i hi := G.stop' hS i hi

/-! ### `A` 正向穿过弧 -/

variable {τ : M.TorusCoords} {A : Finset D}

/-- 在弧的第 `k` 个顶点处 `A` 的扇区性质。 -/
lemma apos_k (hτ : τ.IsGood) (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hS : S.IsSimple) {Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c))
    (k : ℕ) (hk : k ≤ G.m) :
    (∀ d ∈ A, S.cut.vert d = S.cut.vert (G.aIn k) →
        d ∈ S.cut.sectorOf (G.aIn k) (G.aOut k)) ∧
      (∀ e ∈ A, S.cut.vert (M.α e) = S.cut.vert (G.aIn k) →
        M.α e ∉ S.cut.sectorOf (G.aIn k) (G.aOut k)) ∧
      ((∀ i, M.vert (G.aIn k) ≠ S.vertex i) → ∃ d ∈ A, S.cut.vert d = S.cut.vert (G.aIn k)) := by
  -- 由 `Z` 中的同顶点推出 `M` 中的同顶点
  have hZM : ∀ {d x : D}, S.cut.vert d = S.cut.vert x → M.vert d = M.vert x :=
    fun h => VFCurve.vert_eq_of_cut_vert_eq h
  -- `S` 的 `inC` 那一份里没有 `A` 的出边
  have noA : ∀ i d, S.cut.vert d = S.cut.vert (S.inC i) → d ∉ A := by
    intro i d hv hdA
    obtain ⟨hdv, hds⟩ := (VFCurve.cut_vert_eq_inC_iff hS i d).1 hv
    exact hds ((TorusCoords.tight_local hτ hA S hSN i).2.1 d hdA hdv)
  have hQS : ∀ i, Q (S.outC i) - Q (S.inC i) = 1 :=
    fun i => TorusCoords.potential_tight hτ hA hQ S hSN i
  have hQS' : ∀ j, Q (sOut S' j) - Q (sIn S' j) = 1 :=
    fun j => TorusCoords.potential_tight hτ hA hQ S' hS'N (j : Fin (n' + 1))
  -- 在 `M` 的一个顶点处扇区上流量为 1：出边全在里面、入边反向全不在
  have one : ∀ {K : Finset D} {x : D}, (∀ d ∈ K, M.vert d = M.vert x) →
      ∑ d ∈ K, M.flow A d = 1 →
      (∀ d ∈ A, S.cut.vert d = S.cut.vert x → d ∈ K) ∧
        (∀ e ∈ A, S.cut.vert (M.α e) = S.cut.vert x → M.α e ∉ K) := by
    intro K x hK h1
    obtain ⟨h1A, h2A⟩ := hA.of_flow_sum_one hK h1
    exact ⟨fun d hd hv => h1A d hd (hZM hv), fun e he hv => h2A e he (hZM hv)⟩
  rcases G.kind hS k hk with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, i, hi⟩ | ⟨-, he0, h1, h2, i, hi⟩
  · -- 不在 `S` 上的顶点
    set j := G.a + k
    rw [h1, h2]
    have hKeq : S.cut.sectorOf (sIn S' j) (sOut S' j) = M.sectorOf (sIn S' j) (sOut S' j) :=
      VFCurve.cut_sectorOf_of_not h3 (vert_sOut S' j).symm
    have hsum : ∑ d ∈ M.sectorOf (sIn S' j) (sOut S' j), M.flow A d = 1 := by
      rw [sum_sectorOf_eq M hQ (sameCycle_sIn_sOut S' j), hQS']
    have hK : ∀ d ∈ M.sectorOf (sIn S' j) (sOut S' j), M.vert d = M.vert (sIn S' j) :=
      fun d hd => vert_of_mem_sectorOf M hd
    obtain ⟨o1, o2⟩ := one hK hsum
    rw [hKeq]
    refine ⟨o1, o2, fun _ => ?_⟩
    obtain ⟨d, hdA, hds⟩ := (TorusCoords.tight_local hτ hA S' hS'N (j : Fin (n' + 1))).1
    have hdv : M.vert d = M.vert (sIn S' j) := VFCurve.mem_sector_vert hds
    refine ⟨d, hdA, (VFCurve.cut_vert_eq_iff_of_not (by rw [hdv]; exact h3) _).2 hdv⟩
  · -- 起点在 `S` 的第 `i` 个顶点上
    set x := sOut S' G.a
    rw [h1, h2]
    have hvx : M.vert (sIn S' G.a) = M.vert x := (vert_sOut S' _).symm
    obtain ⟨-, hQx⟩ := hA.potential_top_bot hQ (x1 := sIn S' G.a) (y1 := x) (x2 := S.inC i)
      (y2 := S.outC i) (hvx.trans hi) hvx (hvx.trans (hi.trans (VFCurve.vert_outC S i).symm))
      (hQS' G.a) (hQS i)
    obtain ⟨hQx', -⟩ := hA.potential_top_bot hQ (x1 := sIn S' G.a) (y1 := x) (x2 := S.inC i)
      (y2 := S.outC i) (hvx.trans hi) hvx (hvx.trans (hi.trans (VFCurve.vert_outC S i).symm))
      (hQS' G.a) (hQS i)
    have hsc : ∀ y, M.vert y = S.vertex i → M.σ.SameCycle y x := fun y hy =>
      (M.vert_eq_iff _ _).1 (hy.trans hi.symm)
    by_cases hs : x ∈ S.sector i
    · rw [cc_eq hS hi, if_pos hs, VFCurve.cut_sectorOf_outC_left hS i hs]
      have hsum : ∑ d ∈ M.sectorOf (S.inC i) x, M.flow A d = 1 := by
        rw [sum_sectorOf_eq M hQ (hsc _ rfl), ← hQx', hQS' G.a]
      have hK : ∀ d ∈ M.sectorOf (S.inC i) x, M.vert d = M.vert (S.outC i) := fun d hd =>
        (vert_of_mem_sectorOf M hd).trans (VFCurve.vert_outC S i).symm
      obtain ⟨o1, o2⟩ := one hK hsum
      refine ⟨o1, o2, fun h => absurd (VFCurve.vert_outC S i) (h i)⟩
    · rw [cc_eq hS hi, if_neg hs]
      have hKeq := VFCurve.cut_sectorOf_inC_left hS i hi hs
      have hsum : ∑ d ∈ M.sectorOf (S.outC i) x, M.flow A d = 0 := by
        rw [sum_sectorOf_eq M hQ (hsc _ (VFCurve.vert_outC S i)), hQx, sub_self]
      have hKA : ∀ d ∈ M.sectorOf (S.outC i) x, d ∉ A := by
        intro d hd
        rw [← hKeq] at hd
        exact noA i d (vert_of_mem_sectorOf S.cut hd)
      refine ⟨fun d hdA hv => absurd hdA (noA i d hv), fun e he _ => ?_,
        fun h => absurd rfl (h i)⟩
      rw [hKeq]
      exact of_flow_sum_zero hKA hsum e he
  · -- 终点在 `S` 的第 `i` 个顶点上
    set y := sIn S' G.b
    rw [h1, h2]
    have hnc := G.end_not_corner hS he0 i
    have hvy : M.vert y = M.vert (sOut S' G.b) := (vert_sOut S' _).symm
    obtain ⟨hQy, -⟩ := hA.potential_top_bot hQ (x1 := y) (y1 := sOut S' G.b) (x2 := S.inC i)
      (y2 := S.outC i) hi hvy (hi.trans (VFCurve.vert_outC S i).symm) (hQS' G.b) (hQS i)
    have hsc : ∀ z, M.vert z = S.vertex i → M.σ.SameCycle y z := fun z hz =>
      (M.vert_eq_iff _ _).1 (hi.trans hz.symm)
    by_cases hs : y ∈ S.sector i
    · rw [cc_eq hS hi, if_pos hs, VFCurve.cut_sectorOf_outC_right hS i hs hnc.2]
      have hsum : ∑ d ∈ M.sectorOf y (S.outC i), M.flow A d = 1 := by
        rw [sum_sectorOf_eq M hQ (hsc _ (VFCurve.vert_outC S i)), hQy, hQS i]
      have hK : ∀ d ∈ M.sectorOf y (S.outC i), M.vert d = M.vert y := fun d hd =>
        vert_of_mem_sectorOf M hd
      obtain ⟨o1, o2⟩ := one hK hsum
      exact ⟨o1, o2, fun h => absurd hi (h i)⟩
    · rw [cc_eq hS hi, if_neg hs]
      have hKeq := VFCurve.cut_sectorOf_inC_right hS i hi hs hnc.1
      have hyv : S.cut.vert y = S.cut.vert (S.inC i) :=
        (VFCurve.cut_vert_eq_inC_iff hS i y).2 ⟨hi, hs⟩
      have hsum : ∑ d ∈ M.sectorOf y (S.inC i), M.flow A d = 0 := by
        rw [sum_sectorOf_eq M hQ (hsc _ rfl), hQy, sub_self]
      have hKA : ∀ d ∈ M.sectorOf y (S.inC i), d ∉ A := by
        intro d hd
        rw [← hKeq] at hd
        exact noA i d ((vert_of_mem_sectorOf S.cut hd).trans hyv)
      refine ⟨fun d hdA hv => absurd hdA (noA i d (hv.trans hyv)), fun e he _ => ?_,
        fun h => absurd hi (h i)⟩
      rw [hKeq]
      exact of_flow_sum_zero hKA hsum e he

lemma apos (hτ : τ.IsGood) (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hS : S.IsSimple) (hS' : S'.IsSimple) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) : (G.toCylArc hS hS').APos A := by
  refine ⟨fun k d hd hv => ?_, fun k e he hv => ?_, fun k hk => ?_⟩
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).1 d hd hv
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).2.1 e he hv
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).2.2 hk

end Gap

end CylArcAux

namespace TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- **截弧的存在**。 -/
theorem exists_cylArc (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : M.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ CA : CylArc S, CA.APos A := by
  obtain ⟨Q, hQ0⟩ := M.exists_sigmaPotential ((M.balanced_iff_balancedN A).1 hA.balanced)
  have hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c) := fun c => by
    rw [M.flow_eq_flowN]; exact hQ0 c
  have hsum : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) ≠ 0 := by
    rw [← CylArcAux.crossing_eq_sum S S' hS, hτ.1 n' S' S.holeSet (VFCurve.holeSet_balanced hS),
      VFCurve.cls_holeSet hS τ]
    intro h
    apply hcross
    have hanti : det (τ.curveCls S') (τ.curveCls S) = - det (τ.curveCls S) (τ.curveCls S') := by
      unfold det; ring
    rw [hanti, h, neg_zero]
  obtain ⟨p, e, hp, he, hpe, hle, hgap, hne⟩ := exists_gap (by omega) (CylArcAux.Ev S S')
    (CylArcAux.evIn S S') (CylArcAux.evOut S S') (CylArcAux.Ev_add S S')
    (CylArcAux.evIn_add S S') (CylArcAux.evOut_add S S') hsum
  let G : CylArcAux.Gap S S' := ⟨p, e, hp, he, hpe, hle, hgap, hne⟩
  exact ⟨G.toCylArc hS hS', G.apos hτ hA hSN hS'N hS hS' hQ⟩

end TorusCoords

end GNW.CMap
