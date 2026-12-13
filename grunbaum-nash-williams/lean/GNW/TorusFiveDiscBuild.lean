module

public import GNW.TorusFiveDiscSpoke

@[expose] public section

/-!
# 由形状造盘（PROOF.md 5.5「把这些行段连同段间图画入一个盘」）

`Sh : Shape Fr`。取普覆中的有限图：盘内点 `R` 之间的全部边、各辐条、外环
（GNW/TorusFiveDiscSpoke.lean）。由接口的平面性得到平面图 `Q`；外环与辐条满足 `RingHyp`，
故在 `Q` 或其镜像中相邻端点的辐条半边同面；再把辐条与外环缩成一点 `ω`（`OmegaHyp`），得到盘。

`Shape.exists_pdisc`：有盘 `D`，点集为 `R` 加 `ω`，`R` 内的相邻关系就是普覆中的相邻，端点依次为
`eb, p r₁, …, p (r₁+h-1), et, q (r₁+h-1), …, q r₁`（`Sh.term`）。
-/

open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

/-! ## 外环的点列 -/

lemma ringL_pos : 0 < Sh.ringL.length := by have := Sh.ringL_length; omega

/-- 外环的第 `i` 点（周期为外环长度）。 -/
noncomputable def rr (i : ℕ) : Rg.X := Sh.ringL[i % Sh.ringL.length]'(Nat.mod_lt _ Sh.ringL_pos)

lemma rr_mem (i : ℕ) : Sh.rr i ∈ Sh.ringL := List.getElem_mem _

lemma rr_mod (i : ℕ) : Sh.rr i = Sh.rr (i % Sh.ringL.length) := by
  unfold rr; simp only [Nat.mod_mod]

lemma rr_per (i : ℕ) : Sh.rr (i + Sh.ringL.length) = Sh.rr i := by
  unfold rr; simp only [Nat.add_mod_right]

lemma rr_eq_iff {i i' : ℕ} : Sh.rr i = Sh.rr i' ↔ i % Sh.ringL.length = i' % Sh.ringL.length := by
  unfold rr
  constructor
  · intro h; exact (List.Nodup.getElem_inj_iff Sh.ringL_nodup).1 h
  · intro h; simp only [h]

lemma rr_of_lt {i : ℕ} (hi : i < Sh.ringL.length) : Sh.rr i = Sh.ringL[i] := by
  unfold rr; simp only [Nat.mod_eq_of_lt hi]

lemma mem_ringL_iff (x : Rg.X) : x ∈ Sh.ringL ↔ ∃ i, Sh.rr i = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, Sh.rr_of_lt hi⟩
  · rintro ⟨i, rfl⟩; exact Sh.rr_mem i

lemma rr_adj (i : ℕ) : Fr.adj (Sh.rr i) (Sh.rr (i + 1)) := by
  have hpos := Sh.ringL_pos
  rw [Sh.rr_mod i, Sh.rr_mod (i + 1)]
  have hm := Nat.mod_lt i hpos
  by_cases h : i % Sh.ringL.length + 1 < Sh.ringL.length
  · have : (i + 1) % Sh.ringL.length = i % Sh.ringL.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < Sh.ringL.length by have := Sh.ringL_length; omega),
        Nat.mod_eq_of_lt h]
    rw [this, Sh.rr_of_lt hm, Sh.rr_of_lt h]
    exact (List.isChain_iff_getElem.1 Sh.ringL_chain) _ h
  · have h1 : i % Sh.ringL.length = Sh.ringL.length - 1 := by omega
    have h2 : (i + 1) % Sh.ringL.length = 0 := by
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (show 1 < Sh.ringL.length by
        have := Sh.ringL_length; omega)]
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [h1, h2, Sh.rr_of_lt (by omega), Sh.rr_of_lt hpos]
    apply Sh.ringL_wrap
    · rw [List.getLast?_eq_getElem?]; simp
    · rw [List.head?_eq_getElem?]; simp

/-! ## 接头的位置 -/

/-- 第 `j` 个端点的接头在外环中的位置。 -/
noncomputable def πr (j : ℕ) : ℕ :=
  if j < Sh.nL then (catUpTo Sh.piece (Sh.eIdx j)).length
  else (catUpTo Sh.piece (2 * Sh.h + 5 - Sh.eIdx j)).length - 1

lemma piece_len_pos (k : ℕ) : 1 ≤ (Sh.piece k).length := by
  have := Sh.piece_ne_nil k; rw [← List.length_pos_iff] at this; omega

lemma cat_len_lt {k k' : ℕ} (h : k < k') :
    (catUpTo Sh.piece k).length < (catUpTo Sh.piece k').length := by
  have h1 := (catUpTo_prefix Sh.piece (show k + 1 ≤ k' from h)).length_le
  rw [catUpTo_succ, List.length_append] at h1
  have := Sh.piece_len_pos k
  omega

lemma cat_len_le {k k' : ℕ} (h : k ≤ k') :
    (catUpTo Sh.piece k).length ≤ (catUpTo Sh.piece k').length :=
  (catUpTo_prefix Sh.piece h).length_le

lemma πr_lt {j : ℕ} (hj : j < Sh.nT) : Sh.πr j < Sh.ringL.length := by
  unfold πr ringL
  split_ifs with hl
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    exact Sh.cat_len_lt (by omega)
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    have := Sh.cat_len_le (show 2 * Sh.h + 5 - Sh.eIdx j ≤ 2 * Sh.h + 6 by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j by omega)
    omega

lemma πr_mono {j j' : ℕ} (hjj : j < j') (hj' : j' < Sh.nT) : Sh.πr j < Sh.πr j' := by
  unfold πr
  split_ifs with h1 h2 h2
  · have e1 := Sh.eIdx_left h1; have e2 := Sh.eIdx_left h2; have := Sh.bN_le
    exact Sh.cat_len_lt (by omega)
  · have e1 := Sh.eIdx_left h1
    have e2 := Sh.eIdx_right (j := j') (by omega) hj'
    have := Sh.cat_len_lt (show Sh.eIdx j < 2 * Sh.h + 4 - Sh.eIdx j' by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j' < 2 * Sh.h + 5 - Sh.eIdx j' by omega)
    omega
  · omega
  · have e1 := Sh.eIdx_right (j := j) (by omega) (by omega)
    have e2 := Sh.eIdx_right (j := j') (by omega) hj'
    have := Sh.cat_len_lt (show 2 * Sh.h + 5 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j' by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j by omega)
    omega

lemma rr_πr {j : ℕ} (hj : j < Sh.nT) : Sh.rr (Sh.πr j) = Sh.spEnd j := by
  rw [Sh.rr_of_lt (Sh.πr_lt hj)]
  by_cases hl : j < Sh.nL
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    have hidx : Sh.πr j = (catUpTo Sh.piece (Sh.eIdx j)).length + 0 := by
      unfold πr; rw [if_pos hl]; rfl
    simp only [ringL, hidx]
    rw [getElem_catUpTo Sh.piece (show Sh.eIdx j < 2 * Sh.h + 6 by omega) (Sh.piece_len_pos _)]
    have hh := Sh.piece_head (Sh.eIdx j)
    rw [if_pos hle, List.head?_eq_getElem?] at hh
    have := (List.getElem?_eq_some_iff.1 hh).2
    rw [this]; unfold spEnd; rw [if_pos hl]
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    set k := 2 * Sh.h + 4 - Sh.eIdx j with hk
    have hlen := Sh.piece_len_pos k
    have hidx : Sh.πr j = (catUpTo Sh.piece k).length + ((Sh.piece k).length - 1) := by
      unfold πr; rw [if_neg hl, show 2 * Sh.h + 5 - Sh.eIdx j = k + 1 by omega, catUpTo_succ,
        List.length_append]
      omega
    simp only [ringL, hidx]
    rw [getElem_catUpTo Sh.piece (show k < 2 * Sh.h + 6 by omega) (by omega)]
    have hl' := Sh.piece_last k
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      List.getLast?_eq_getElem?] at hl'
    have := (List.getElem?_eq_some_iff.1 hl').2
    rw [this]; unfold spEnd
    rw [if_neg hl, show 2 * Sh.h + 4 - k = Sh.eIdx j by omega]

/-! ## 有限图 -/

/-- 辐条的边。 -/
def spE (u w : Rg.X) : Prop :=
  ∃ j, j < Sh.nT ∧ ∃ o, o < Sh.len j ∧
    ((u = Sh.sp j o ∧ w = Sh.sp j (o + 1)) ∨ (w = Sh.sp j o ∧ u = Sh.sp j (o + 1)))

/-- 外环的边。 -/
def rgE (u w : Rg.X) : Prop :=
  ∃ i, (u = Sh.rr i ∧ w = Sh.rr (i + 1)) ∨ (w = Sh.rr i ∧ u = Sh.rr (i + 1))

/-- 有限图的边：盘内点之间的全部边、辐条、外环。 -/
def E (u w : Rg.X) : Prop := (u ∈ Sh.R ∧ w ∈ Sh.R ∧ Fr.adj u w) ∨ Sh.spE u w ∨ Sh.rgE u w

/-- 辐条的点。 -/
noncomputable def spokeSet : Finset Rg.X :=
  (Finset.range Sh.nT).biUnion fun j => (Finset.range (Sh.len j + 1)).image (Sh.sp j)

/-- 有限图的点。 -/
noncomputable def S : Finset Rg.X := Sh.R ∪ Sh.spokeSet ∪ Sh.ringL.toFinset

lemma sp_mem_S {j o : ℕ} (hj : j < Sh.nT) (ho : o ≤ Sh.len j) : Sh.sp j o ∈ Sh.S := by
  unfold S spokeSet
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact Or.inl (Or.inr ⟨j, hj, o, by omega, rfl⟩)

lemma rr_mem_S (i : ℕ) : Sh.rr i ∈ Sh.S := by
  unfold S; simp only [Finset.mem_union, List.mem_toFinset]; exact Or.inr (Sh.rr_mem i)

lemma R_sub_S {u : Rg.X} (hu : u ∈ Sh.R) : u ∈ Sh.S := by
  unfold S; simp only [Finset.mem_union]; exact Or.inl (Or.inl hu)

lemma E_symm {u w : Rg.X} (h : Sh.E u w) : Sh.E w u := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨j, hj, o, ho, h⟩ | ⟨i, h⟩
  · exact Or.inl ⟨h2, h1, Fr.adj_symm _ _ h3⟩
  · exact Or.inr (Or.inl ⟨j, hj, o, ho, h.symm⟩)
  · exact Or.inr (Or.inr ⟨i, h.symm⟩)

lemma E_adj {u w : Rg.X} (h : Sh.E u w) : Fr.adj u w := by
  rcases h with ⟨-, -, h3⟩ | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h3
  · exact Fr.rp_adj ho
  · exact Fr.adj_symm _ _ (Fr.rp_adj ho)
  · exact Sh.rr_adj i
  · exact Fr.adj_symm _ _ (Sh.rr_adj i)

lemma E_mem {u w : Rg.X} (h : Sh.E u w) : u ∈ Sh.S := by
  rcases h with ⟨h1, -, -⟩ | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Sh.R_sub_S h1
  · exact Sh.sp_mem_S hj ho.le
  · exact Sh.sp_mem_S hj ho
  · exact Sh.rr_mem_S i
  · exact Sh.rr_mem_S _

lemma E_R {u w : Rg.X} (hu : u ∈ Sh.R) (hw : w ∈ Sh.R) : Sh.E u w ↔ Fr.adj u w := by
  constructor
  · exact Sh.E_adj
  · intro h; exact Or.inl ⟨hu, hw, h⟩

lemma E_R_only {u w : Rg.X} (hu : u ∈ Sh.R) (hw : w ∈ Sh.R) (h : Sh.E u w) :
    u ∈ Sh.R ∧ w ∈ Sh.R ∧ Fr.adj u w := by
  rcases h with h | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · exact absurd ((Sh.sp_mem_R_iff hj).1 hw) (by omega)
  · exact absurd ((Sh.sp_mem_R_iff hj).1 hu) (by omega)
  · exact (Sh.ringL_disj_R (Sh.rr_mem i) hu).elim
  · exact (Sh.ringL_disj_R (Sh.rr_mem i) hw).elim

lemma rtg_E_symm {a b : Rg.X} (h : Relation.ReflTransGen Sh.E a b) :
    Relation.ReflTransGen Sh.E b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (Sh.E_symm hbc) ih

/-- 有限图连通：每点都连到端点 `term 0`。 -/
lemma reach_term0 {u : Rg.X} (hu : u ∈ Sh.S) : Relation.ReflTransGen Sh.E u (Sh.term 0) := by
  have h0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
  have hR : ∀ v ∈ Sh.R, Relation.ReflTransGen Sh.E v (Sh.term 0) := by
    intro v hv
    have hmono : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ Sh.R ∧ b ∈ Sh.R ∧ Fr.adj a b) a b →
        Relation.ReflTransGen Sh.E a b := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (Or.inl hab)
    exact hmono _ _ (Sh.conn v hv _ (Sh.term_mem_R h0))
  have hsp : ∀ j, j < Sh.nT → ∀ o, o ≤ Sh.len j → Relation.ReflTransGen Sh.E (Sh.sp j o) (Sh.term 0) := by
    intro j hj o ho
    induction o with
    | zero => rw [sp_zero]; exact hR _ (Sh.term_mem_R hj)
    | succ o ih =>
      exact Relation.ReflTransGen.head (Or.inr (Or.inl ⟨j, hj, o, by omega, Or.inr ⟨rfl, rfl⟩⟩))
        (ih (by omega))
  have hring : ∀ i, Relation.ReflTransGen Sh.E (Sh.rr 0) (Sh.rr i) := by
    intro i
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact ih.tail (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  have hring0 : Relation.ReflTransGen Sh.E (Sh.rr 0) (Sh.term 0) := by
    have := hring (Sh.πr 0)
    rw [Sh.rr_πr h0, ← sp_len] at this
    exact this.trans (hsp 0 h0 _ le_rfl)
  unfold S spokeSet at hu
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    List.mem_toFinset] at hu
  rcases hu with (hu | ⟨j, hj, o, ho, rfl⟩) | hu
  · exact hR u hu
  · exact hsp j hj o (by omega)
  · obtain ⟨i, rfl⟩ := (Sh.mem_ringL_iff u).1 hu
    exact (Sh.rtg_E_symm (hring i)).trans hring0

/-- 由接口的平面性得到的平面图。 -/
lemma exists_Q : ∃ Q : PGraph Rg.X, Q.verts = Sh.S ∧ ∀ u w, Q.adj u w ↔ Sh.E u w := by
  have h0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
  refine Fr.planar Sh.S Sh.E (fun u w h => Sh.E_adj h) (fun u w h => Sh.E_symm h)
    (fun u w h => Sh.E_mem h) (fun u hu w hw => ?_) ⟨Sh.sp 0 0, Sh.sp 0 1,
      Or.inr (Or.inl ⟨0, h0, 0, by have := Sh.len_pos 0; omega, Or.inl ⟨rfl, rfl⟩⟩)⟩
  exact (Sh.reach_term0 hu).trans (Sh.rtg_E_symm (Sh.reach_term0 hw))

end Shape

end GNW.Five
