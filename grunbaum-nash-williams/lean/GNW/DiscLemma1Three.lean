module

public import GNW.DiscLemma1Base
public import GNW.DiscLemma1Step
public import GNW.DiscLemma1ThreeTwo

@[expose] public section

/-!
# 引理 1：配对全是短弦、恰三块且不可剥的情形（PROOF.md 2.3）

全是短弦时块数就是叶数（`allShort_leaves`）；不可剥、端点数至少三时恰有三块。

* 三块都是略过点（`n = 3`）：选中点集只有 `ω` 与三个端点，`ω` 不是附着点，每个分支至多三个附着点；
  叶条件不出现（`three_self_l3`）。
* 否则有一块是相邻一对。旋转使这一对位于末尾 `(m, m+1)`，另两块占 `[0, k)` 与 `[k, m)`
  （`three_comb_l3`），配对是两块配对 `π'` 的 `extendLast`，用 `peel_ctrlLeaves` 剥去末尾一对；
  两块子盘用 `l3_blocks`（`GNW.DiscLemma1ThreeTwo`：删去 `ω` 到其余端点的边、只留 `ω b₁`、`ω a₂`，
  用 Ozeki 定理 2(I) 过外边 `ω b₁` 取 `a₁` 到 `b₂` 的 Tutte 路），它控制除两块之间第 `k-1` 段以外的
  每一段，其中包括朝叶的第 `m-1` 段与 `π'` 的叶段。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 旋转后第 `x` 个端点是原来的第 `i` 个。 -/
private lemma exists_rot_l3 {n : ℕ} (x i : Fin n) : ∃ k : Fin n, (finRotate n ^ (k : ℕ)) x = i := by
  have hn : 0 < n := Fin.pos x
  refine ⟨⟨(i.val + (n - x.val)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  simp only
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x.val i.val, Nat.add_assoc,
    Nat.add_sub_cancel' x.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma succ_last_l3 {m : ℕ} : Pairing.succ (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp

/-- 剥去末尾一对再接回，配对不变。 -/
lemma dropPair_extendLast_l3 {m : ℕ} (Q : Pairing (m + 2))
    (h : Q.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) : Q = (Q.dropPair h).extendLast := by
  have h' : Q.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h, Q.invol]
  apply Pairing.ext'
  intro i
  have hi := i.isLt
  apply Fin.ext
  simp only [Pairing.extendLast]
  split_ifs with h1 h2
  · rfl
  · rw [show i = ⟨m, by omega⟩ from Fin.ext h2, h]
  · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext (show (i : ℕ) = m + 1 by omega), h']

/-- 三块中有一对位于末尾 `(m, m+1)` 时，另两块占 `[0, k)` 与 `[k, m)`。 -/
lemma three_comb_l3 {m : ℕ} (hm : 1 ≤ m) (Q : Pairing (m + 2))
    (hQm : Q.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (hs : Q.AllShort) (hl : Q.leaves.card ≤ 3)
    (hnp : ∀ i, ¬ Q.Peelable i) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ k < m ∧ m ≤ k + 2 ∧ Q.v 0 = k - 1 ∧ Q.v k = m - 1 := by
  -- 短弦的值形式
  have hsv : ∀ x, x < m + 2 → Q.v x = x ∨ (Q.v x = x + 1 ∧ x + 1 < m + 2) ∨
      (Q.v x = 0 ∧ x + 1 = m + 2) ∨ Q.v x + 1 = x ∨ (Q.v x + 1 = m + 2 ∧ x = 0) := by
    intro x hx
    rw [Q.v_mk hx]
    rcases hs ⟨x, hx⟩ with h | h | h
    · have : (Q.π ⟨x, hx⟩ : ℕ) = x := by rw [h]
      omega
    · have := Pairing.val_succ_cases (⟨x, hx⟩ : Fin (m + 2))
      rw [← h] at this
      try dsimp only at this
      omega
    · have := Pairing.val_succ_cases (Q.π ⟨x, hx⟩)
      rw [h] at this
      try dsimp only at this
      omega
  have hvm : Q.v m = m + 1 := (Q.π_mk_eq_iff _ _).1 hQm
  have hvm1 : Q.v (m + 1) = m := by rw [← hvm, Q.v_v]
  -- 末尾一对不可剥：`π (m-1) ≠ 0`
  have hpp : Q.v (m - 1) ≠ 0 := by
    intro h
    apply hnp ⟨m, by omega⟩
    left
    have e1 : Pairing.succ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
      Pairing.succ_mk (by omega)
    have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
      Pairing.pred_mk (by omega) (by omega)
    refine ⟨by rw [e1]; exact hQm, ?_⟩
    rw [e2, e1, succ_last_l3]
    exact (Q.π_mk_eq_iff _ _).2 h
  -- 四个叶与叶数至多三矛盾
  have four : ∀ a b c, a < b → b < c → c < m → (Q.v a = a ∨ Q.v a = a + 1) →
      (Q.v b = b ∨ Q.v b = b + 1) → (Q.v c = c ∨ Q.v c = c + 1) → False := by
    intro a b c hab hbc hcm ha hb hc
    have hS : ({⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨m, by omega⟩} :
        Finset (Fin (m + 2))) ⊆ Q.leaves := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Q.mem_leaves_of_v _ ha
      · exact Q.mem_leaves_of_v _ hb
      · exact Q.mem_leaves_of_v _ hc
      · exact Q.mem_leaves_of_v _ (Or.inr hvm)
    have hcard := Finset.card_le_card hS
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)] at hcard
    omega
  have hv0v := Q.v_v 0
  have hv0 : Q.v 0 = 0 ∨ Q.v 0 = 1 := by
    rcases hsv 0 (by omega) with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr e.1
    · omega
    · omega
    · exfalso
      rw [show Q.v 0 = m + 1 by omega, hvm1] at hv0v
      omega
  rcases hv0 with hA | hB
  · -- 块一是略过点 `0`
    have hm2 : 2 ≤ m := by
      by_contra hc
      apply hpp
      rw [show m - 1 = 0 by omega]
      exact hA
    have hv1v := Q.v_v 1
    rcases hsv 1 (by omega) with e | e | e | e | e
    · -- 块二是略过点 `1`
      by_cases hm3 : m = 2
      · exact ⟨1, le_rfl, by omega, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv2v := Q.v_v 2
        refine four 0 1 2 (by omega) (by omega) (by omega) (Or.inl hA) (Or.inl e) ?_
        rcases hsv 2 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 2 = 1 by omega, e] at hv2v
          omega
        · omega
    · -- 块二是一对 `(1, 2)`
      have e2 : Q.v 1 = 2 := e.1
      have hv2 : Q.v 2 = 1 := by
        have := Q.v_v 1
        rw [e2] at this
        exact this
      have hm3 : m ≠ 2 := fun h => by subst h; omega
      by_cases hm4 : m = 3
      · exact ⟨1, le_rfl, by omega, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv3v := Q.v_v 3
        refine four 0 1 3 (by omega) (by omega) (by omega) (Or.inl hA) (Or.inr (by omega)) ?_
        rcases hsv 3 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 3 = 2 by omega, hv2] at hv3v
          omega
        · omega
    · omega
    · rw [show Q.v 1 = 0 by omega, hA] at hv1v
      omega
    · omega
  · -- 块一是一对 `(0, 1)`
    have hv1 : Q.v 1 = 0 := by
      rw [hB] at hv0v
      exact hv0v
    have hm1 : m ≠ 1 := fun h => by subst h; omega
    have hm2 : m ≠ 2 := fun h => hpp (by subst h; exact hv1)
    have hv2v := Q.v_v 2
    rcases hsv 2 (by omega) with e | e | e | e | e
    · -- 块二是略过点 `2`
      by_cases hm3 : m = 3
      · exact ⟨2, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv3v := Q.v_v 3
        refine four 0 2 3 (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl e) ?_
        rcases hsv 3 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 3 = 2 by omega, e] at hv3v
          omega
        · omega
    · -- 块二是一对 `(2, 3)`
      have e3 : Q.v 2 = 3 := e.1
      have hv3 : Q.v 3 = 2 := by
        have := Q.v_v 2
        rw [e3] at this
        exact this
      have hm3 : m ≠ 3 := fun h => by subst h; omega
      by_cases hm4 : m = 4
      · exact ⟨2, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv4v := Q.v_v 4
        refine four 0 2 4 (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) ?_
        rcases hsv 4 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 4 = 3 by omega, hv3] at hv4v
          omega
        · omega
    · omega
    · rw [show Q.v 2 = 1 by omega, hv1] at hv2v
      omega
    · omega

/-- 三块都是略过点（`n = 3`）。 -/
lemma three_self_l3 {n : ℕ} (hn : 3 ≤ n) (D : PDisc V n) (P : Pairing n) (hl : P.leaves.card ≤ 3)
    (hs : P.AllShort) (hpair : ¬ ∃ i, P.π i = Pairing.succ i) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have hfix : ∀ i, P.π i = i := by
    intro i
    rcases hs i with h | h | h
    · exact h
    · exact absurd ⟨i, h⟩ hpair
    · exfalso
      apply hpair
      refine ⟨P.π i, ?_⟩
      rw [P.invol]
      exact h.symm
  have hcard : n ≤ 3 := by
    have e : P.leaves = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      exact (P.mem_leaves_iff i).2 (Or.inl (hfix i))
    rw [e, Finset.card_univ, Fintype.card_fin] at hl
    exact hl
  refine ⟨L, ?_, ?_⟩
  · show ∀ u ∈ D.Γ.verts \ L.S, (D.Γ.att L.S u).card ≤ 3
    intro u _
    have hsub : D.Γ.att L.S u ⊆ L.sel := by
      intro p hp
      have hpS := D.Γ.att_subset L.S u hp
      rcases (L.mem_S).1 hpS with h | h
      · exact absurd (show D.ω ∈ D.Γ.att L.S u by rw [← h]; exact hp) (L.ω_not_mem_att u)
      · exact h
    have hsel : L.sel.card ≤ n := by
      unfold Linkage.sel
      calc _ ≤ ∑ i, ((L.path i).toFinset).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin n, 1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [L.path_fixed (hfix i)]
          simp
        _ = n := by simp
    exact (Finset.card_le_card hsub).trans (hsel.trans hcard)
  · intro i hi
    exfalso
    rw [hfix] at hi
    have h1 := congrArg Fin.val hi
    rw [val_finRotate_l3] at h1
    rcases Pairing.mod_succ_cases i.val n i.isLt with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- 全是短弦、不可剥（于是恰三块）的情形。 -/
theorem lemma1_three {n : ℕ} (hn : 3 ≤ n) (D : PDisc V n) (P : Pairing n) (hfree : D.NoFree)
    (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (hs : P.AllShort) (hnp : ∀ i, ¬ P.Peelable i)
    (L : D.Linkage P) : ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  by_cases hpair : ∃ i, P.π i = Pairing.succ i
  swap
  · exact three_self_l3 hn D P hl hs hpair L
  obtain ⟨i0, hi0⟩ := hpair
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k0, hk0⟩ := exists_rot_l3 (⟨m, by omega⟩ : Fin (m + 2)) i0
  apply lemma1_rotate D P k0
  -- 旋转后末尾 `(m, m+1)` 是一对
  have hQm : (P.rotate k0).π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
    rw [Pairing.rotate_π_eq_iff, hk0]
    have e1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) = finRotate (m + 2) ⟨m, by omega⟩ :=
      (Pairing.succ_mk (by omega)).symm
    rw [e1, Pairing.rot_comm, hk0]
    exact hi0
  have hQnc := P.rotate_noncrossing k0 hnc
  have hQl : (P.rotate k0).leaves.card ≤ 3 := by rw [Pairing.rotate_leaves_card]; exact hl
  have hQnp : ∀ i, ¬ (P.rotate k0).Peelable i := by
    intro i h
    rcases h with h | h
    · exact hnp _ (Or.inl ((P.rotate_pairPeel k0 i).1 h))
    · exact hnp _ (Or.inr ((P.rotate_selfPeel k0 i).1 h))
  have hQs := (P.rotate k0).allShort_of_not_peelable hQnc hQl hQnp
  obtain ⟨k, hk1, hk2, hkm, hmk, hv0, hvk⟩ :=
    three_comb_l3 (by omega) (P.rotate k0) hQm hQs hQl hQnp
  obtain ⟨π', hQe, h0', hk'⟩ : ∃ π' : Pairing m, P.rotate k0 = π'.extendLast ∧
      (π'.π ⟨0, by omega⟩ : ℕ) = k - 1 ∧ (π'.π ⟨k, hkm⟩ : ℕ) = m - 1 :=
    ⟨(P.rotate k0).dropPair hQm, dropPair_extendLast_l3 _ hQm,
      ((P.rotate k0).v_mk (by omega)).symm.trans hv0,
      ((P.rotate k0).v_mk (by omega)).symm.trans hvk⟩
  have L1 : (D.rotate k0).Linkage π'.extendLast := hQe ▸ L.rotate k0
  have hm0 : 0 < m := by omega
  have hk1m : k - 1 < m := by omega
  rw [hQe]
  refine peel_ctrlLeaves (by omega) (D.rotate k0) (noFree_rotate D k0 hfree) π' L1 ?_
  intro D' hD' L'
  obtain ⟨P', hT, hC⟩ := l3_blocks hk1 hk2 hkm hmk D' π' h0' hk' hD' L'
  refine ⟨P', hT, hC ⟨m - 1, by omega⟩ (show m - 1 ≠ k - 1 by omega), fun j hj hπ => hC j ?_⟩
  intro e
  have e0 : π'.π ⟨0, hm0⟩ = ⟨k - 1, hk1m⟩ := Fin.ext h0'
  have e1 : π'.π j = ⟨0, hm0⟩ := by
    rw [show j = ⟨k - 1, hk1m⟩ from Fin.ext e]
    have := π'.invol ⟨0, hm0⟩
    rw [e0] at this
    exact this
  rw [hπ] at e1
  have e2 := congrArg Fin.val e1
  rw [val_finRotate_l3, Nat.mod_eq_of_lt hj] at e2
  exact absurd e2 (show (j : ℕ) + 1 ≠ 0 by omega)

end PDisc

end GNW
