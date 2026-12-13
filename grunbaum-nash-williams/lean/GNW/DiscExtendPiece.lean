module

public import GNW.DiscExtendSep
public import GNW.DiscExtendLocal

@[expose] public section

/-!
# 2.2：分段与局部区域

* 分点 `Split j`：`Q` 的两端，以及有一条接边不严格落在自己组的区间内部的点。相邻两个分点 `σ < nextSplit σ`
  之间是一段；非退化的组的区间恰是一段（`groupNoSplit`），其余的段是空档。
* 边界 `Bd`：已选点（含 `ω`）与分点处的 `Q` 点。段 `σ` 的种子 `Seed`：段内的 `Q` 点，以及区间覆盖这段的组的
  未选旧端。区域 `Reg σ`：在避开 `Bd` 的盘图中从种子可达的点；锚点 `Anc σ`：与区域相邻的已选点。
* 区域满足局部问题的条件 `setup`；不同段的区域不交 `reg_disjoint`。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')

/-- 分点。 -/
def Split (j : ℕ) : Prop :=
  j < E.Q.length ∧ (j = 0 ∨ j = E.Q.length - 1 ∨ ∃ w, E.AttEdge j w ∧ ¬ E.StrictIn P' w j)

/-- 下一个分点。 -/
noncomputable def nextSplit (σ : ℕ) : ℕ :=
  if h : ∃ j, σ < j ∧ E.Split P' j then Nat.find h else σ

/-- 边界：已选点与分点处的 `Q` 点。 -/
def Bd (x : V) : Prop := x ∈ P'.S ∨ ∃ j, E.Split P' j ∧ x = E.qi j

/-- 组 `w` 的区间覆盖段 `σ`：在 `σ` 及以前、在下一个分点及以后都有这组的接边。 -/
def GroupPiece (σ : ℕ) (w : V) : Prop :=
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k ≤ σ) ∧
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ E.nextSplit P' σ ≤ k)

/-- 段 `σ` 的种子。 -/
def Seed (σ : ℕ) (x : V) : Prop :=
  (∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ x = E.qi j) ∨
  (x ∉ P'.sel ∧ (∃ k, E.AttEdge k x) ∧ E.GroupPiece P' σ x)

/-- 段 `σ` 的区域。 -/
noncomputable def Reg (σ : ℕ) : Finset V :=
  E.D.Γ.verts.filter fun u => ¬ E.Bd P' u ∧
    ∃ s, E.Seed P' σ s ∧ E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s u

/-- 段 `σ` 的锚点：与区域相邻的已选点。 -/
noncomputable def Anc (σ : ℕ) : Finset V :=
  P'.sel.filter fun p => ∃ x ∈ E.Reg P' σ, E.D.Γ.adj x p

/-! ### 分点 -/

lemma split_zero : E.Split P' 0 :=
  ⟨by have := E.two_le_length; omega, Or.inl rfl⟩

lemma split_last : E.Split P' (E.Q.length - 1) :=
  ⟨by have := E.two_le_length; omega, Or.inr (Or.inl rfl)⟩

lemma nextSplit_spec {σ : ℕ} (hσ : σ < E.Q.length - 1) :
    σ < E.nextSplit P' σ ∧ E.Split P' (E.nextSplit P' σ) ∧
      ∀ j, σ < j → j < E.nextSplit P' σ → ¬ E.Split P' j := by
  have h : ∃ j, σ < j ∧ E.Split P' j := ⟨_, hσ, E.split_last P'⟩
  have e : E.nextSplit P' σ = Nat.find h := by unfold nextSplit; exact dif_pos h
  rw [e]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun j hj hjlt hs => Nat.find_min h hjlt ⟨hj, hs⟩⟩

lemma nextSplit_le {σ j : ℕ} (hσj : σ < j) (hj : E.Split P' j) : E.nextSplit P' σ ≤ j := by
  have h : ∃ j, σ < j ∧ E.Split P' j := ⟨j, hσj, hj⟩
  have e : E.nextSplit P' σ = Nat.find h := by unfold nextSplit; exact dif_pos h
  rw [e]
  exact Nat.find_min' h ⟨hσj, hj⟩

/-- 组的区间内部没有分点。 -/
lemma groupNoSplit {k1 k2 j : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hj : k1 < j ∧ j < k2) : ¬ E.Split P' j := by
  rintro ⟨-, h0 | hL | ⟨w, hw, hns⟩⟩
  · omega
  · have := h2.1; omega
  · apply hns
    have hgw : E.SameGroup P' w1 w :=
      E.contiguous P' h1 h2 hg hw (Or.inl (Or.inl hj.1)) (Or.inl (Or.inl hj.2))
    exact ⟨⟨k1, w1, h1, E.sameGroup_symm P' hgw, hj.1⟩,
      ⟨k2, w2, h2, E.sameGroup_trans P' (E.sameGroup_symm P' hgw) hg, hj.2⟩⟩

/-- 第一条接边处是分点。 -/
lemma split_of_first {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) : E.Split P' s1 := by
  refine ⟨hf.1.1, Or.inr (Or.inr ⟨w1, hf.1, ?_⟩)⟩
  rintro ⟨⟨k, w', hk, -, hlt⟩, -⟩
  exact hf.2.2 k w' hk (Nat.zero_le _) (Or.inl hlt)

/-- 最后一条接边处是分点。 -/
lemma split_of_last {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) : E.Split P' t1 := by
  refine ⟨hl.1.1, Or.inr (Or.inr ⟨w1, hl.1, ?_⟩)⟩
  rintro ⟨-, ⟨k, w', hk, -, hlt⟩⟩
  exact hl.2 k w' hk (Or.inl hlt)

/-- 一组的接边都在同一点处时，该点是分点。 -/
lemma split_of_degenerate {k : ℕ} {w : V} (h : E.AttEdge k w)
    (hdeg : ∀ k' w', E.AttEdge k' w' → E.SameGroup P' w w' → k' = k) : E.Split P' k := by
  refine ⟨h.1, Or.inr (Or.inr ⟨w, h, ?_⟩)⟩
  rintro ⟨⟨k', w', hk', hg', hlt⟩, -⟩
  have := hdeg k' w' hk' hg'
  omega

/-- 组的最小下标的接边处是分点。 -/
lemma pc_exists_min {k : ℕ} {w w0 : V} (h : E.AttEdge k w0) (hg : E.SameGroup P' w w0) :
    ∃ k1 w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1 ∧ k1 ≤ k ∧ E.Split P' k1 := by
  have hex : ∃ k1, ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1 := ⟨k, w0, h, hg⟩
  obtain ⟨w1, hw1, hg1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, w1, hw1, hg1, Nat.find_min' hex ⟨w0, h, hg⟩, hw1.1,
    Or.inr (Or.inr ⟨w1, hw1, ?_⟩)⟩
  rintro ⟨⟨k', w', hk', hg', hlt⟩, -⟩
  exact Nat.find_min hex hlt ⟨w', hk', E.sameGroup_trans P' hg1 hg'⟩

/-- 组的最大下标的接边处是分点。 -/
lemma pc_exists_max {k : ℕ} {w w0 : V} (h : E.AttEdge k w0) (hg : E.SameGroup P' w w0) :
    ∃ k2 w2, E.AttEdge k2 w2 ∧ E.SameGroup P' w w2 ∧ k ≤ k2 ∧ E.Split P' k2 := by
  have hkL : k ≤ E.Q.length := h.1.le
  obtain ⟨K, ⟨w2, hw2, hg2⟩, hKle, hKmax⟩ : ∃ K, (∃ w1, E.AttEdge K w1 ∧ E.SameGroup P' w w1) ∧
      k ≤ K ∧ ∀ k', K < k' → k' ≤ E.Q.length → ¬ ∃ w1, E.AttEdge k' w1 ∧ E.SameGroup P' w w1 :=
    ⟨Nat.findGreatest (fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) E.Q.length,
      Nat.findGreatest_spec (P := fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) hkL
        ⟨w0, h, hg⟩,
      Nat.le_findGreatest (P := fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) hkL
        ⟨w0, h, hg⟩,
      fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  refine ⟨K, w2, hw2, hg2, hKle, hw2.1, Or.inr (Or.inr ⟨w2, hw2, ?_⟩)⟩
  rintro ⟨-, ⟨k', w', hk', hg', hlt⟩⟩
  exact hKmax k' hlt hk'.1.le ⟨w', hk', E.sameGroup_trans P' hg2 hg'⟩

/-- `GroupPiece` 只依赖于组。 -/
lemma pc_groupPiece_congr {σ : ℕ} {w w' : V} (h : E.GroupPiece P' σ w)
    (hg : E.SameGroup P' w w') : E.GroupPiece P' σ w' := by
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  have hg' := E.sameGroup_symm P' hg
  exact ⟨⟨k1, w1, a1, E.sameGroup_trans P' hg' g1, l1⟩,
    ⟨k2, w2, a2, E.sameGroup_trans P' hg' g2, l2⟩⟩

/-- 段内点处的接边所在的组覆盖这段。 -/
lemma groupPiece_of_interior {σ j : ℕ} {w : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) (h : E.AttEdge j w) : E.GroupPiece P' σ w := by
  obtain ⟨-, -, hmin⟩ := E.nextSplit_spec P' hlt
  obtain ⟨k1, w1, a1, g1, le1, s1⟩ := E.pc_exists_min P' h (E.sameGroup_refl P' h.2.1)
  obtain ⟨k2, w2, a2, g2, le2, s2⟩ := E.pc_exists_max P' h (E.sameGroup_refl P' h.2.1)
  refine ⟨⟨k1, w1, a1, g1, ?_⟩, ⟨k2, w2, a2, g2, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    exact hmin k1 hc (by omega) s1
  · by_contra hc
    push_neg at hc
    exact hmin k2 (by omega) hc s2

/-- 覆盖同一段的组相同。 -/
lemma groupPiece_unique {σ : ℕ} {w w' : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (h' : E.GroupPiece P' σ w') : E.SameGroup P' w w' := by
  obtain ⟨hσ', -, -⟩ := E.nextSplit_spec P' hlt
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  obtain ⟨⟨k1', w1', a1', g1', l1'⟩, ⟨k2', w2', a2', g2', l2'⟩⟩ := h'
  rcases E.attLt_trichotomy a1 a1' with hlt1 | ⟨rfl, rfl⟩ | hlt1
  · have : E.SameGroup P' w1 w1' :=
      E.contiguous P' a1 a2 (E.sameGroup_trans P' (E.sameGroup_symm P' g1) g2) a1'
        (Or.inl hlt1) (Or.inl (Or.inl (by omega)))
    exact E.sameGroup_trans P' (E.sameGroup_trans P' g1 this) (E.sameGroup_symm P' g1')
  · exact E.sameGroup_trans P' g1 (E.sameGroup_symm P' g1')
  · have : E.SameGroup P' w1' w1 :=
      E.contiguous P' a1' a2' (E.sameGroup_trans P' (E.sameGroup_symm P' g1') g2') a1
        (Or.inl hlt1) (Or.inl (Or.inl (by omega)))
    exact E.sameGroup_trans P' g1
      (E.sameGroup_trans P' (E.sameGroup_symm P' this) (E.sameGroup_symm P' g1'))

/-- 覆盖段 `σ` 的组的接边都在这段的闭区间内。 -/
lemma attEdge_of_groupPiece {σ k : ℕ} {w w' : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (hk : E.AttEdge k w') (hg : E.SameGroup P' w w') :
    σ ≤ k ∧ k ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  constructor
  · by_contra hc
    push_neg at hc
    exact E.groupNoSplit P' hk a2 (E.sameGroup_trans P' (E.sameGroup_symm P' hg) g2)
      ⟨hc, by omega⟩ hσ
  · by_contra hc
    push_neg at hc
    exact E.groupNoSplit P' a1 hk (E.sameGroup_trans P' (E.sameGroup_symm P' g1) hg)
      ⟨by omega, hc⟩ hs'

/-- 区间至少跨两个点的组覆盖某一段。 -/
lemma exists_groupPiece {k1 k2 : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hk : k1 < k2) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.GroupPiece P' σ w1 := by
  obtain ⟨ka, wa, aa, ga, la, sa⟩ := E.pc_exists_min P' h1 (E.sameGroup_refl P' h1.2.1)
  obtain ⟨kb, wb, ab, gb, lb, sb⟩ := E.pc_exists_max P' h2 hg
  obtain ⟨σ, hσs, hσle, haσ⟩ : ∃ σ, E.Split P' σ ∧ σ ≤ k1 ∧ ka ≤ σ :=
    ⟨Nat.findGreatest (E.Split P') k1, Nat.findGreatest_spec (Nat.zero_le k1) (E.split_zero P'),
      Nat.findGreatest_le k1, Nat.le_findGreatest la sa⟩
  have hlt : σ < E.Q.length - 1 := by have := h2.1; omega
  exact ⟨σ, hσs, hlt, ⟨ka, wa, aa, ga, haσ⟩, ⟨kb, wb, ab, gb, E.nextSplit_le P' (by omega) sb⟩⟩

/-- 段内的点严格落在覆盖这段的组的区间内部。 -/
lemma strictIn_of_groupPiece {σ k0 : ℕ} {w : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (hk : σ < k0 ∧ k0 < E.nextSplit P' σ) : E.StrictIn P' w k0 := by
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  exact ⟨⟨k1, w1, a1, g1, by omega⟩, ⟨k2, w2, a2, g2, by omega⟩⟩

/-! ### 边界 -/

lemma pc_mem_S {x : V} : x ∈ P'.S ↔ x = E.D.ω ∨ x ∈ P'.sel := by
  rw [E.S_eq P', Finset.mem_insert]

lemma pc_bd_ω : E.Bd P' E.D.ω := Or.inl ((E.pc_mem_S P').2 (Or.inl rfl))

lemma pc_bd_sel {x : V} (h : x ∈ P'.sel) : E.Bd P' x := Or.inl ((E.pc_mem_S P').2 (Or.inr h))

lemma pc_bd_split {j : ℕ} (h : E.Split P' j) : E.Bd P' (E.qi j) := Or.inr ⟨j, h, rfl⟩

lemma pc_not_bd_Q {j : ℕ} (hj : j < E.Q.length) (hns : ¬ E.Split P' j) :
    ¬ E.Bd P' (E.qi j) := by
  rintro (h | ⟨j', hs, e⟩)
  · rcases (E.pc_mem_S P').1 h with e | e
    · exact E.qi_ne_ω hj e
    · exact E.Lset_not_Q (E.sel_sub_Lset P' e) (E.qi_mem hj)
  · rw [E.qi_inj hj hs.1 e] at hns
    exact hns hs

lemma pc_not_bd_L {x : V} (hx : x ∈ E.Lset) (hs : x ∉ P'.sel) : ¬ E.Bd P' x := by
  rintro (h | ⟨j, hj, rfl⟩)
  · rcases (E.pc_mem_S P').1 h with e | e
    · exact E.Lset_ne_ω hx e
    · exact hs e
  · exact E.Lset_not_Q hx (E.qi_mem hj.1)

lemma pc_mem_reg {σ : ℕ} {x : V} : x ∈ E.Reg P' σ ↔ x ∈ E.D.Γ.verts ∧ ¬ E.Bd P' x ∧
    ∃ s, E.Seed P' σ s ∧ E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s x := by
  unfold Reg
  exact Finset.mem_filter

lemma pc_mem_anc {σ : ℕ} {p : V} :
    p ∈ E.Anc P' σ ↔ p ∈ P'.sel ∧ ∃ x ∈ E.Reg P' σ, E.D.Γ.adj x p := by
  unfold Anc
  exact Finset.mem_filter

/-! ### 不跨过分点 -/

/-- 段内的 `Q` 点与 `qi j'` 相邻时 `σ ≤ j' ≤ σ'`（弦不跨过分点处的接边）。 -/
lemma pc_chord {σ j j' : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) (hj' : j' < E.Q.length)
    (ha : E.D.Γ.adj (E.qi j) (E.qi j')) : σ ≤ j' ∧ j' ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hσ
    · omega
    · omega
    · exact E.noStraddleChord ⟨hc, hj.1⟩ (by omega) (E.D.Γ.adj_symm ha) hw
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hs'
    · omega
    · omega
    · exact E.noStraddleChord ⟨hj.2, hc⟩ hj' ha hw

/-- 只接 `Q` 的部分碰到段内的 `Q` 点时，它碰到的 `Q` 点都在段的闭区间内。 -/
lemma pc_xbound {σ j0 j : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj0 : σ < j0 ∧ j0 < E.nextSplit P' σ) {y0 y : V} (hy0 : E.IsX y0) (hy : E.IsX y)
    (a0 : E.D.Γ.adj (E.qi j0) y0) (a : E.D.Γ.adj (E.qi j) y) (hj : j < E.Q.length)
    (hr : E.D.Γ.ReachIn {z | E.IsX z} y0 y) : σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hσ
    · omega
    · omega
    · exact E.noStraddleX ⟨hc, hj0.1⟩ (by omega) hy hy0 a a0 (E.D.Γ.reachIn_symm hr) hw
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hs'
    · omega
    · omega
    · exact E.noStraddleX ⟨hj0.2, hc⟩ hj hy0 hy a0 a hr hw

/-! ### 区域的不变量 -/

/-- 区域中的点满足的不变量。 -/
def PcInv (σ : ℕ) (u : V) : Prop :=
  (u ∈ E.Q → ∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ E.qi j = u) ∧
  (u ∈ E.Lset → u ∉ P'.sel ∧ E.GroupPiece P' σ u ∧ ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u) ∧
  (E.IsX u → ∃ y j, E.D.Γ.ReachIn {z | E.IsX z} u y ∧ σ < j ∧ j < E.nextSplit P' σ ∧
    E.D.Γ.adj (E.qi j) y)

lemma pc_inv_seed {σ : ℕ} (hlt : σ < E.Q.length - 1) {s : V} (hs : E.Seed P' σ s) :
    E.PcInv P' σ s := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
  · have hQ : E.qi j ∈ E.Q := E.qi_mem (by omega)
    exact ⟨fun _ => ⟨j, hj1, hj2, rfl⟩, fun hL => absurd hQ (E.Lset_not_Q hL),
      fun hX => absurd hQ hX.2.2.1⟩
  · exact ⟨fun hQ => absurd hQ (E.Lset_not_Q hk.2.1),
      fun _ => ⟨hsel, hgp, k, s, hk, E.self_mem_OComp P' hk.2.1 hsel⟩,
      fun hX => absurd hk.2.1 hX.2.2.2⟩

lemma pc_inv_step {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x y : V}
    (hx : E.PcInv P' σ x) (hxb : ¬ E.Bd P' x) (h : E.D.Γ.adj x y) (hy : ¬ E.Bd P' y) :
    E.PcInv P' σ y := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hxv : x ∈ E.D.Γ.verts := E.D.Γ.adj_mem h
  have hyv : y ∈ E.D.Γ.verts := E.D.Γ.adj_mem' h
  rcases E.vert_cases hxv with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') hxb
  · -- `x` 是段内的 `Q` 点
    obtain ⟨j, hj1, hj2, rfl⟩ := hx.1 hxQ
    rcases E.vert_cases hyv with rfl | hyQ | hyL | hyX
    · exact absurd (E.pc_bd_ω P') hy
    · obtain ⟨j', hj', rfl⟩ := E.mem_Q.1 hyQ
      have hb := E.pc_chord P' hσ hlt ⟨hj1, hj2⟩ hj' h
      have hne1 : j' ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j' ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j', by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
    · have ha : E.AttEdge j y := ⟨by omega, hyL, h⟩
      exact ⟨fun hQ => absurd hQ (E.Lset_not_Q hyL),
        fun _ => ⟨fun hs => hy (E.pc_bd_sel P' hs),
          E.groupPiece_of_interior P' hσ hlt ⟨hj1, hj2⟩ ha, j, y, ha,
          E.self_mem_OComp P' hyL (fun hs => hy (E.pc_bd_sel P' hs))⟩,
        fun hX => absurd hyL hX.2.2.2⟩
    · exact ⟨fun hQ => absurd hQ hyX.2.2.1, fun hL => absurd hL hyX.2.2.2,
        fun _ => ⟨y, j, E.D.Γ.reachIn_refl _ _, hj1, hj2, h⟩⟩
  · -- `x` 在旧图中
    obtain ⟨hxs, hgp, k0, y0, ha0, hy0⟩ := hx.2.1 hxL
    rcases E.Lset_adj hxL h with hyL | hyQ | rfl
    · have hys : y ∉ P'.sel := fun hs => hy (E.pc_bd_sel P' hs)
      have hyO : y ∈ E.OComp P' x := by
        rcases E.OComp_adj P' (E.self_mem_OComp P' hxL hxs) h with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hys
        · exact absurd h1 (E.Lset_not_Q hyL)
      have hgxy := E.sameGroup_of_OComp P' hxL hxs hyO
      refine ⟨fun hQ => absurd hQ (E.Lset_not_Q hyL),
        fun _ => ⟨hys, E.pc_groupPiece_congr P' hgp hgxy, k0, y0, ha0, ?_⟩,
        fun hX => absurd hyL hX.2.2.2⟩
      rw [E.OComp_eq P' hyO]
      exact hy0
    · obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hyQ
      have ha : E.AttEdge j x := ⟨hj, hxL, E.D.Γ.adj_symm h⟩
      have hb := E.attEdge_of_groupPiece P' hσ hlt hgp ha (E.sameGroup_refl P' hxL)
      have hne1 : j ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j, by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
    · exact absurd (E.pc_bd_ω P') hy
  · -- `x` 只接 `Q`
    obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := hx.2.2 hxX
    rcases E.IsX_adj hxX h with hyX | hyQ
    · refine ⟨fun hQ => absurd hQ hyX.2.2.1, fun hL => absurd hL hyX.2.2.2,
        fun _ => ⟨y0, j0, ?_, hj01, hj02, ha0⟩⟩
      exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm h) hyX hxX) hr0
    · obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hyQ
      have hy0X : E.IsX y0 := E.D.Γ.reachIn_mem_of_mem hr0 hxX
      have hb := E.pc_xbound P' hσ hlt ⟨hj01, hj02⟩ hy0X hxX ha0 (E.D.Γ.adj_symm h) hj
        (E.D.Γ.reachIn_symm hr0)
      have hne1 : j ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j, by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩

lemma pc_inv_reach {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {s u : V}
    (hs : E.Seed P' σ s) (h : E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s u) : E.PcInv P' σ u := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact E.pc_inv_seed P' hlt hs
  | tail _ hab ih => exact E.pc_inv_step P' hσ hlt ih hab.2.1 hab.1 hab.2.2

lemma pc_inv_of_reg {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) : E.PcInv P' σ x := by
  obtain ⟨-, -, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  exact E.pc_inv_reach P' hσ hlt hs hr

/-! ### 区域 -/

lemma mem_reg_verts {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∈ E.D.Γ.verts :=
  (Finset.mem_filter.1 hx).1

lemma reg_not_bd {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : ¬ E.Bd P' x :=
  (Finset.mem_filter.1 hx).2.1

lemma reg_not_S {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∉ P'.S := fun h =>
  E.reg_not_bd P' hx (Or.inl h)

/-- 区域在 `Bd` 外封闭：区域中的点的不在 `Bd` 中的邻点仍在区域中。 -/
lemma reg_step {σ : ℕ} {x y : V} (hx : x ∈ E.Reg P' σ) (h : E.D.Γ.adj x y) (hy : ¬ E.Bd P' y) :
    y ∈ E.Reg P' σ := by
  obtain ⟨-, hxb, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  exact (E.pc_mem_reg P').2 ⟨E.D.Γ.adj_mem' h, hy, s, hs,
    E.D.Γ.reachIn_trans hr (E.D.Γ.reachIn_of_adj h hxb hy)⟩

/-- 种子在区域中。 -/
lemma pc_seed_reg {σ : ℕ} (hlt : σ < E.Q.length - 1) {s : V} (hs : E.Seed P' σ s) :
    s ∈ E.Reg P' σ := by
  obtain ⟨-, hs', hmin⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  refine (E.pc_mem_reg P').2 ⟨?_, ?_, s, hs, E.D.Γ.reachIn_refl _ _⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨-, ⟨k, hk⟩, -⟩
    · exact E.qi_verts (by omega)
    · exact E.Lset_verts hk.2.1
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, -⟩
    · exact E.pc_not_bd_Q P' (by omega) (hmin j hj1 hj2)
    · exact E.pc_not_bd_L P' hk.2.1 hsel

/-- 区域中的点从某个种子在区域内可达。 -/
lemma pc_reach_reg {σ : ℕ} (hlt : σ < E.Q.length - 1) {x : V} (hx : x ∈ E.Reg P' σ) :
    ∃ s, E.Seed P' σ s ∧ s ∈ E.Reg P' σ ∧ E.D.Γ.ReachIn {z | z ∈ E.Reg P' σ} s x := by
  obtain ⟨-, -, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  have hsR := E.pc_seed_reg P' hlt hs
  refine ⟨s, hs, hsR, ?_⟩
  clear hx
  unfold PGraph.ReachIn at hr
  induction hr with
  | refl => exact E.D.Γ.reachIn_refl _ _
  | @tail b c _ hab ih =>
    have hb : b ∈ E.Reg P' σ := E.D.Γ.reachIn_mem_of_mem ih hsR
    exact E.D.Γ.reachIn_trans ih (E.D.Γ.reachIn_of_adj hab.1 hb (E.reg_step P' hb hab.1 hab.2.2))

/-- 区域中的 `Q` 点是段内的点。 -/
lemma reg_Q {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hxQ : x ∈ E.Q) :
    ∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ E.qi j = x :=
  (E.pc_inv_of_reg P' hσ hlt hx).1 hxQ

lemma Q_reg {σ j : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) : E.qi j ∈ E.Reg P' σ :=
  E.pc_seed_reg P' hlt (Or.inl ⟨j, hj.1, hj.2, rfl⟩)

/-- 区域中的旧图点：未选，所在组覆盖这段，所在旧遗漏分支与 `Q` 相邻。 -/
lemma reg_L {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hL : x ∈ E.Lset) :
    x ∉ P'.sel ∧ E.GroupPiece P' σ x ∧ ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' x :=
  (E.pc_inv_of_reg P' hσ hlt hx).2.1 hL

/-- 区域中只接 `Q` 的点所在的部分接在段的闭区间内。 -/
lemma reg_X {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hX : E.IsX x) {y : V} (hy : E.D.Γ.ReachIn {z | E.IsX z} x y)
    {j : ℕ} (hj : j < E.Q.length) (hadj : E.D.Γ.adj (E.qi j) y) :
    σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := (E.pc_inv_of_reg P' hσ hlt hx).2.2 hX
  have hy0X : E.IsX y0 := E.D.Γ.reachIn_mem_of_mem hr0 hX
  have hyX : E.IsX y := E.D.Γ.reachIn_mem_of_mem hy hX
  exact E.pc_xbound P' hσ hlt ⟨hj01, hj02⟩ hy0X hyX ha0 hadj hj
    (E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm hr0) hy)

lemma pc_reg_disjoint_lt {σ1 σ2 : ℕ} (h1 : E.Split P' σ1) (h2 : E.Split P' σ2)
    (hl1 : σ1 < E.Q.length - 1) (hl2 : σ2 < E.Q.length - 1) (h12 : σ1 < σ2) {x : V}
    (hx1 : x ∈ E.Reg P' σ1) (hx2 : x ∈ E.Reg P' σ2) : False := by
  obtain ⟨hσ1', hs1', -⟩ := E.nextSplit_spec P' hl1
  obtain ⟨hσ2', hs2', -⟩ := E.nextSplit_spec P' hl2
  have hL1 := hs1'.1
  have hL2 := hs2'.1
  have hle : E.nextSplit P' σ1 ≤ σ2 := E.nextSplit_le P' h12 h2
  rcases E.vert_cases (E.mem_reg_verts P' hx1) with rfl | hxQ | hxL | hxX
  · exact E.reg_not_bd P' hx1 (E.pc_bd_ω P')
  · obtain ⟨j1, a1, b1, e1⟩ := E.reg_Q P' h1 hl1 hx1 hxQ
    obtain ⟨j2, a2, b2, e2⟩ := E.reg_Q P' h2 hl2 hx2 hxQ
    have := E.qi_inj (by omega) (by omega) (e1.trans e2.symm)
    omega
  · obtain ⟨-, ⟨⟨ka, wa, aa, ga, la⟩, -⟩, -⟩ := E.reg_L P' h1 hl1 hx1 hxL
    obtain ⟨-, ⟨-, ⟨kb, wb, ab, gb, lb⟩⟩, -⟩ := E.reg_L P' h2 hl2 hx2 hxL
    exact E.groupNoSplit P' aa ab (E.sameGroup_trans P' (E.sameGroup_symm P' ga) gb)
      ⟨by omega, by omega⟩ h2
  · obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := (E.pc_inv_of_reg P' h1 hl1 hx1).2.2 hxX
    have := E.reg_X P' h2 hl2 hx2 hxX hr0 (by omega) ha0
    omega

/-- 不同段的区域不交。 -/
lemma reg_disjoint {σ1 σ2 : ℕ} (h1 : E.Split P' σ1) (h2 : E.Split P' σ2)
    (hl1 : σ1 < E.Q.length - 1) (hl2 : σ2 < E.Q.length - 1) (hne : σ1 ≠ σ2) {x : V}
    (hx1 : x ∈ E.Reg P' σ1) (hx2 : x ∈ E.Reg P' σ2) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact E.pc_reg_disjoint_lt P' h1 h2 hl1 hl2 h hx1 hx2
  · exact E.pc_reg_disjoint_lt P' h2 h1 hl2 hl1 h hx2 hx1

/-- 区域中的点不与 `ω` 相邻（端点都在 `Bd` 中）。 -/
lemma pc_reg_not_adj_ω {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : ¬ E.D.Γ.adj x E.D.ω := by
  intro h
  obtain ⟨i, rfl⟩ := E.adj_ω_iff.1 (E.D.Γ.adj_symm h)
  apply E.reg_not_bd P' hx
  have hi := i.isLt
  rcases (show (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with h1 | h1 | h1
  · have e : i = Fin.castLE (by omega) (⟨i, h1⟩ : Fin m) := Fin.ext rfl
    rw [e]
    exact E.pc_bd_sel P' (E.t_mem_sel P' _)
  · rw [show E.D.t i = E.qi 0 by rw [E.qi_zero]; exact congrArg E.D.t (Fin.ext h1)]
    exact E.pc_bd_split P' (E.split_zero P')
  · rw [show E.D.t i = E.qi (E.Q.length - 1) by
      rw [E.qi_last]; exact congrArg E.D.t (Fin.ext h1)]
    exact E.pc_bd_split P' (E.split_last P')

/-- 区域中的点与 `qi j` 相邻时 `σ ≤ j ≤ σ'`。 -/
lemma pc_reg_adj_qi {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) {j : ℕ} (hj : j < E.Q.length) (h : E.D.Γ.adj x (E.qi j)) :
    σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  rcases E.vert_cases (E.mem_reg_verts P' hx) with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') (E.reg_not_bd P' hx)
  · obtain ⟨j1, h1, h2, rfl⟩ := E.reg_Q P' hσ hlt hx hxQ
    exact E.pc_chord P' hσ hlt ⟨h1, h2⟩ hj h
  · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hx hxL
    exact E.attEdge_of_groupPiece P' hσ hlt hgp ⟨hj, hxL, E.D.Γ.adj_symm h⟩
      (E.sameGroup_refl P' hxL)
  · exact E.reg_X P' hσ hlt hx hxX (E.D.Γ.reachIn_refl _ x) hj (E.D.Γ.adj_symm h)

/-- 区域的邻点：区域、两端或锚点。 -/
lemma reg_closed {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x y : V}
    (hx : x ∈ E.Reg P' σ) (h : E.D.Γ.adj x y) :
    y ∈ E.Reg P' σ ∨ y = E.qi σ ∨ y = E.qi (E.nextSplit P' σ) ∨ y ∈ E.Anc P' σ := by
  by_cases hy : E.Bd P' y
  swap
  · exact Or.inl (E.reg_step P' hx h hy)
  obtain ⟨-, -, hmin⟩ := E.nextSplit_spec P' hlt
  rcases hy with hyS | ⟨j, hj, rfl⟩
  · rcases (E.pc_mem_S P').1 hyS with rfl | hysel
    · exact absurd h (E.pc_reg_not_adj_ω P' hx)
    · exact Or.inr (Or.inr (Or.inr ((E.pc_mem_anc P').2 ⟨hysel, x, hx, h⟩)))
  · have hb := E.pc_reg_adj_qi P' hσ hlt hx hj.1 h
    rcases (show j = σ ∨ j = E.nextSplit P' σ ∨ (σ < j ∧ j < E.nextSplit P' σ) by omega)
      with e | e | hin
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (Or.inl (by rw [e])))
    · exact absurd hj (hmin j hin.1 hin.2)

/-- 锚点是覆盖这段的组的锚点。 -/
lemma anc_groupPiece {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {p : V}
    (hp : p ∈ E.Anc P' σ) :
    ∃ k w, E.AttEdge k w ∧ E.GroupPiece P' σ w ∧ p ∈ E.anchors P' w := by
  obtain ⟨hp, x, hx, hxp⟩ := (E.pc_mem_anc P').1 hp
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hpL : p ∈ E.Lset := E.sel_sub_Lset P' hp
  rcases E.vert_cases (E.mem_reg_verts P' hx) with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') (E.reg_not_bd P' hx)
  · obtain ⟨j, hj1, hj2, rfl⟩ := E.reg_Q P' hσ hlt hx hxQ
    have ha : E.AttEdge j p := ⟨by omega, hpL, hxp⟩
    refine ⟨j, p, ha, E.groupPiece_of_interior P' hσ hlt ⟨hj1, hj2⟩ ha, ?_⟩
    rw [E.anchors_of_sel P' hp]
    exact Finset.mem_singleton_self _
  · obtain ⟨hxs, hgp, k, y, hk, hyO⟩ := E.reg_L P' hσ hlt hx hxL
    refine ⟨k, y, hk, E.pc_groupPiece_congr P' hgp (E.sameGroup_of_OComp P' hxL hxs hyO), ?_⟩
    rw [E.anchors_eq_of_mem P' hyO, E.mem_anchors P' hxL hxs]
    exact ⟨hp, x, E.self_mem_OComp P' hxL hxs, hxp⟩
  · rcases E.IsX_adj hxX hxp with h | h
    · exact absurd hpL h.2.2.2
    · exact absurd h (E.Lset_not_Q hpL)

/-- 锚点都在覆盖这段的（任一）组的锚点集中。 -/
lemma pc_anc_sub {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {w0 : V}
    (g0 : E.GroupPiece P' σ w0) : E.Anc P' σ ⊆ E.anchors P' w0 := by
  intro p hp
  obtain ⟨k, w, -, g, hpw⟩ := E.anc_groupPiece P' hσ hlt hp
  rw [E.sameGroup_anchors P' (E.groupPiece_unique P' hσ hlt g0 g)]
  exact hpw

lemma anc_card (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) : (E.Anc P' σ).card ≤ 2 := by
  rcases (E.Anc P' σ).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h]
    simp
  obtain ⟨k0, w0, a0, g0, -⟩ := E.anc_groupPiece P' hσ hlt hp0
  exact (Finset.card_le_card (E.pc_anc_sub P' hσ hlt g0)).trans (E.anchors_card_le_two P' hC a0)

/-- 两个锚点的段内部的点不能保留。 -/
lemma anc_two_not_keep {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : (E.Anc P' σ).card = 2) {k0 : ℕ} (hk : σ < k0 ∧ k0 < E.nextSplit P' σ) :
    ¬ E.KeepOK P' k0 := by
  obtain ⟨p0, hp0⟩ : (E.Anc P' σ).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨k1, w0, a0, g0, -⟩ := E.anc_groupPiece P' hσ hlt hp0
  have hcard : 2 ≤ (E.anchors P' w0).card := by
    have := Finset.card_le_card (E.pc_anc_sub P' hσ hlt g0)
    omega
  intro hK
  exact hK k1 w0 a0 ((E.twoAnchor_iff P' a0.2.1).2 hcard)
    (E.strictIn_of_groupPiece P' hσ hlt g0 hk)

/-- 段的闭区间内的 `Q` 点在区域或两端中。 -/
lemma pc_memT {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {k : ℕ} (h1 : σ ≤ k)
    (h2 : k ≤ E.nextSplit P' σ) :
    E.qi k ∈ E.Reg P' σ ∨ E.qi k = E.qi σ ∨ E.qi k = E.qi (E.nextSplit P' σ) := by
  rcases (show k = σ ∨ k = E.nextSplit P' σ ∨ (σ < k ∧ k < E.nextSplit P' σ) by omega)
    with e | e | h
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (by rw [e]))
  · exact Or.inl (E.Q_reg P' hσ hlt h)

/-- 沿 `Q` 走到 `qi σ'`。 -/
lemma pc_walk {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    ∀ d k, k + d = E.nextSplit P' σ → σ ≤ k →
      E.D.Γ.ReachIn {y | y ∈ E.Reg P' σ ∨ y = E.qi σ ∨ y = E.qi (E.nextSplit P' σ)}
        (E.qi k) (E.qi (E.nextSplit P' σ)) := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  intro d
  induction d with
  | zero =>
    intro k e _
    rw [Nat.add_zero] at e
    rw [e]
    exact E.D.Γ.reachIn_refl _ _
  | succ d ih =>
    intro k e hk
    exact E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj (E.qi_adj (by omega)) (E.pc_memT P' hσ hlt hk (by omega))
        (E.pc_memT P' hσ hlt (by omega) (by omega)))
      (ih (k + 1) (by omega) (by omega))

/-- 锚点经旧接线露在外面：从 `ω` 沿旧路走到锚点，不碰区域、别的锚点与 `Q`。 -/
lemma pc_exposed (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) {r : V} (hr : r ∈ E.Anc P' σ) :
    ∃ l, E.D.Γ.IsPathFT l E.D.ω r ∧
      ∀ x ∈ l, x ≠ r → x ∉ E.Reg P' σ ∧ x ∉ E.Anc P' σ ∧ x ∉ E.Q := by
  have hrsel : r ∈ P'.sel := ((E.pc_mem_anc P').1 hr).1
  obtain ⟨r', hrr', hr'⟩ : ∃ r', r ≠ r' ∧ ∀ x ∈ E.Anc P' σ, x ≠ r → x = r' := by
    by_cases hex : ∃ r' ∈ E.Anc P' σ, r' ≠ r
    · obtain ⟨r', hr'A, hr'r⟩ := hex
      refine ⟨r', Ne.symm hr'r, fun x hx hxr => ?_⟩
      by_contra hxr'
      have hsub : ({r, r', x} : Finset V) ⊆ E.Anc P' σ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with e | e | e <;> rw [e] <;> assumption
      have h3 : ({r, r', x} : Finset V).card = 3 :=
        Finset.card_eq_three.2 ⟨r, r', x, Ne.symm hr'r, Ne.symm hxr, Ne.symm hxr', rfl⟩
      have := Finset.card_le_card hsub
      have := E.anc_card P' hC hσ hlt
      omega
    · push_neg at hex
      exact ⟨E.D.ω, fun e => E.ω_not_mem_sel P' (e ▸ hrsel),
        fun x hx hxr => absurd (hex x hx) hxr⟩
  obtain ⟨i, l, hl, hlsel, hr'l⟩ := E.exists_route P' hrsel r' hrr'
  refine ⟨E.D.ω :: l.reverse,
    hl.reverse.cons (E.D.t_adj _)
      (fun h => E.ω_not_mem_sel P' (hlsel _ (List.mem_reverse.1 h))), ?_⟩
  intro x hx hxr
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨fun h => E.reg_not_bd P' h (E.pc_bd_ω P'),
      fun h => E.ω_not_mem_sel P' ((E.pc_mem_anc P').1 h).1, E.hQω⟩
  · have hxs := hlsel x (List.mem_reverse.1 hx)
    refine ⟨fun h => E.reg_not_bd P' h (E.pc_bd_sel P' hxs), fun h => ?_,
      fun h => E.Lset_not_Q (E.sel_sub_Lset P' hxs) h⟩
    have e := hr' x h hxr
    subst e
    exact hr'l (List.mem_reverse.1 hx)

/-- 区域满足局部问题的条件。 -/
lemma setup (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) :
    E.LocalSetup σ (E.nextSplit P' σ) (E.Reg P' σ) (E.Anc P' σ) := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  exact
  { lt := hσ'
    lt_len := hs'.1
    R_verts := fun x hx => E.mem_reg_verts P' hx
    ω_R := fun h => E.reg_not_bd P' h (E.pc_bd_ω P')
    R_Q := fun x hx hxQ => E.reg_Q P' hσ hlt hx hxQ
    Q_R := fun j h1 h2 => E.Q_reg P' hσ hlt ⟨h1, h2⟩
    ends_R := ⟨fun h => E.reg_not_bd P' h (E.pc_bd_split P' hσ),
      fun h => E.reg_not_bd P' h (E.pc_bd_split P' hs')⟩
    A_disj := fun x hx => by
      have hxs := ((E.pc_mem_anc P').1 hx).1
      exact ⟨fun h => E.reg_not_bd P' h (E.pc_bd_sel P' hxs),
        E.Lset_not_Q (E.sel_sub_Lset P' hxs), fun e => E.ω_not_mem_sel P' (e ▸ hxs)⟩
    A_card := E.anc_card P' hC hσ hlt
    A_adj := fun r hr => ((E.pc_mem_anc P').1 hr).2
    closed := fun x hx y h => E.reg_closed P' hσ hlt hx h
    conn := by
      intro x hx
      obtain ⟨s, hs, hsR, hr⟩ := E.pc_reach_reg P' hlt hx
      refine E.D.Γ.reachIn_trans
        (E.D.Γ.reachIn_symm (E.D.Γ.reachIn_mono (fun y hy => Or.inl hy) hr)) ?_
      rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨-, ⟨k, hk⟩, hgp⟩
      · exact E.pc_walk P' hσ hlt (E.nextSplit P' σ - j) j (by omega) hj1.le
      · obtain ⟨hb1, hb2⟩ :=
          E.attEdge_of_groupPiece P' hσ hlt hgp hk (E.sameGroup_refl P' hk.2.1)
        exact E.D.Γ.reachIn_trans
          (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm hk.2.2) (Or.inl hsR)
            (E.pc_memT P' hσ hlt hb1 hb2))
          (E.pc_walk P' hσ hlt (E.nextSplit P' σ - k) k (by omega) hb1)
    exposed := fun r hr => E.pc_exposed P' hC hσ hlt hr }

/-! ### 区域外的点 -/

/-- 不是分点的 `Q` 点在某段的区域中。 -/
lemma Q_mem_some_reg {j : ℕ} (hj : j < E.Q.length) (hns : ¬ E.Split P' j) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.qi j ∈ E.Reg P' σ := by
  obtain ⟨σ, hσs, hσle, hgr⟩ : ∃ σ, E.Split P' σ ∧ σ ≤ j ∧
      ∀ k, σ < k → k ≤ j → ¬ E.Split P' k :=
    ⟨Nat.findGreatest (E.Split P') j, Nat.findGreatest_spec (Nat.zero_le j) (E.split_zero P'),
      Nat.findGreatest_le j, fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  have hσj : σ < j := lt_of_le_of_ne hσle (fun e => hns (by rw [← e]; exact hσs))
  have hjL : j ≠ E.Q.length - 1 := fun e => hns (by rw [e]; exact E.split_last P')
  have hlt : σ < E.Q.length - 1 := by omega
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hj' : j < E.nextSplit P' σ := by
    by_contra hc
    push_neg at hc
    exact hgr _ hσ' hc hs'
  exact ⟨σ, hσs, hlt, E.Q_reg P' hσs hlt ⟨hσj, hj'⟩⟩

/-- 组的区间至少跨两个点时，组的未选旧端在某段的区域中。 -/
lemma attEnd_mem_some_reg {k1 k2 : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hk : k1 < k2) (hw : w1 ∉ P'.sel) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ w1 ∈ E.Reg P' σ := by
  obtain ⟨σ, hσ, hlt, hgp⟩ := E.exists_groupPiece P' h1 h2 hg hk
  exact ⟨σ, hσ, hlt, E.pc_seed_reg P' hlt (Or.inr ⟨hw, ⟨k1, h1⟩, hgp⟩)⟩

/-- 在 `Bd` 外与区域中的点相连的点在同一区域中。 -/
lemma reg_reach {σ : ℕ} {x y : V} (hx : x ∈ E.Reg P' σ)
    (h : E.D.Γ.ReachIn {z | ¬ E.Bd P' z} x y) : y ∈ E.Reg P' σ := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact E.reg_step P' ih hab.1 hab.2.2

/-! ### 起点侧、终点侧 -/

/-- 第一组之后的段：区域中的点都可从第一条接边之后的种子避开第一组到达。 -/
lemma reg_late {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hge : s1 ≤ σ) (hng : ¬ E.GroupPiece P' σ w1) {x : V}
    (hx : x ∈ E.Reg P' σ) :
    ∃ z, ((∃ j, s1 < j ∧ j < E.Q.length ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z)) ∧
      E.D.Γ.ReachIn {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
        ¬ E.SameGroup P' w1 y} z x := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hs1 := hf.1.1
  obtain ⟨s, hs, -, hr⟩ := E.pc_reach_reg P' hlt hx
  refine ⟨s, ?_, E.D.Γ.reachIn_mono ?_ hr⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
    · exact Or.inl ⟨j, by omega, by omega, rfl⟩
    · exact Or.inr ⟨k, hk, hsel,
        fun hg => hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))⟩
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j hj e => ?_, fun h => E.reg_not_bd P' hy (E.pc_bd_sel P' h),
      fun e => E.reg_not_bd P' hy (by rw [e]; exact E.pc_bd_ω P'), fun hg => ?_⟩
    · obtain ⟨j', hj'1, hj'2, e'⟩ := E.reg_Q P' hσ hlt hy (by rw [e]; exact E.qi_mem (by omega))
      have := E.qi_inj (by omega) (by omega) (e'.trans e)
      omega
    · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hy (E.sameGroup_mem_Lset P' hg).2
      exact hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))

/-- 最后一组之前的段。 -/
lemma reg_early {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hle : E.nextSplit P' σ ≤ t1) (hng : ¬ E.GroupPiece P' σ w1)
    {x : V} (hx : x ∈ E.Reg P' σ) :
    ∃ z, ((∃ j, j < t1 ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z)) ∧
      E.D.Γ.ReachIn {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
        y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y} z x := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  obtain ⟨s, hs, -, hr⟩ := E.pc_reach_reg P' hlt hx
  refine ⟨s, ?_, E.D.Γ.reachIn_mono ?_ hr⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨k, hk, hsel,
        fun hg => hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))⟩
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j hj hjL e => ?_, fun h => E.reg_not_bd P' hy (E.pc_bd_sel P' h),
      fun e => E.reg_not_bd P' hy (by rw [e]; exact E.pc_bd_ω P'), fun hg => ?_⟩
    · obtain ⟨j', hj'1, hj'2, e'⟩ := E.reg_Q P' hσ hlt hy (by rw [e]; exact E.qi_mem hjL)
      have := E.qi_inj (by omega) hjL (e'.trans e)
      omega
    · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hy (E.sameGroup_mem_Lset P' hg).2
      exact hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))

/-- 有锚点的段由某组覆盖，故在第一条接边之后（`s1 ≤ σ`）。 -/
lemma first_le_of_anc {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hA : (E.Anc P' σ).Nonempty) : s1 ≤ σ := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, ⟨⟨k1, w1', a1, -, l1⟩, -⟩, -⟩ := E.anc_groupPiece P' hσ hlt hp
  by_contra hc
  push_neg at hc
  exact hf.2.2 k1 w1' a1 (Nat.zero_le _) (Or.inl (by omega))

/-- 有锚点的段在最后一条接边之前（`nextSplit σ ≤ t1`）。 -/
lemma le_last_of_anc {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hA : (E.Anc P' σ).Nonempty) : E.nextSplit P' σ ≤ t1 := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, ⟨-, ⟨k2, w2, a2, -, l2⟩⟩, -⟩ := E.anc_groupPiece P' hσ hlt hp
  by_contra hc
  push_neg at hc
  exact hl.2 k2 w2 a2 (Or.inl (by omega))

end ExtData

end GNW
