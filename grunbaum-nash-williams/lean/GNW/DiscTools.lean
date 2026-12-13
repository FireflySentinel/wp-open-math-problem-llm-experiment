module

public import GNW.DiscCycle
public import GNW.PlanarFaceDelete
public import GNW.PlanarGlue

@[expose] public section

/-!
# 盘的工具

* 圈的两侧 `PGraph.cycle_sides`、盘边段的分隔 `PDisc.seg_separate`、`PDisc.crossing` 在 `GNW.DiscCycle`。
* 子盘 `PDisc.sub`：保留含 `ω` 的顶点集 `W` 内的全部边，`W` 中的端点恰为前 `m` 个；
  原盘第 `i` 段上露出的保留点，在子盘中仍露出在相应的（合并后的）段上（`sub_seg_lt`、`sub_seg_ge`）。
  证明用 `GNW.PlanarFaceDelete` 的 `onFace_merged`、`merged_onFace`：子盘连通时，原图中经被删去的点和边
  连起来的面并成子图的一个面。
* 旋转 `PDisc.rotate`：把第 `k` 个端点改记为第 `0` 个。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

/-- 诱导旋转的刻画：`k` 是 `rot v` 下第一个落在 `K` 中的正步数。 -/
lemma subRot_eq_of (P : PGraph V) {K : V → V → Prop} {v u : V} {k : ℕ} (hk0 : 0 < k)
    (hk : K v ((P.rot v)^[k] u)) (hmin : ∀ k', 0 < k' → k' < k → ¬ K v ((P.rot v)^[k'] u)) :
    P.subRot K v u = (P.rot v)^[k] u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨k, hk0, hk⟩
  unfold subRot
  rw [dif_pos hex]
  have : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hk0, hk⟩
    · rcases Nat.lt_or_ge (Nat.find hex) k with hlt | hge
      · exact absurd (Nat.find_spec hex).2 (hmin _ (Nat.find_spec hex).1 hlt)
      · exact hge
  rw [this]

end PGraph

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n)

private lemma val_finRotate_dt {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

/-- 按自然数下标（模 `n`）取端点。 -/
def tN (hn : 0 < n) (j : ℕ) : V := D.t ⟨j % n, Nat.mod_lt _ hn⟩

lemma tN_val (hn : 0 < n) (i : Fin n) : D.tN hn i.val = D.t i := by
  unfold tN; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)

lemma tN_of_lt (hn : 0 < n) {j : ℕ} (hj : j < n) : D.tN hn j = D.t ⟨j, hj⟩ := D.tN_val hn ⟨j, hj⟩

lemma tN_eq_of_mod (hn : 0 < n) {i j : ℕ} (h : i % n = j % n) : D.tN hn i = D.tN hn j := by
  unfold tN; congr 1; exact Fin.ext h

lemma rot_tN (hn : 0 < n) (j : ℕ) : D.Γ.rot D.ω (D.tN hn j) = D.tN hn (j + 1) := by
  unfold tN
  rw [D.t_rot]
  congr 1
  apply Fin.ext
  rw [val_finRotate_dt]
  simp [Nat.mod_add_mod]

lemma rot_iterate_tN (hn : 0 < n) (j k : ℕ) :
    (D.Γ.rot D.ω)^[k] (D.tN hn j) = D.tN hn (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rot_tN, Nat.add_assoc]

/-- 子盘的边：两端都在 `W` 中的原边。 -/
noncomputable def subData (W : Finset V) (hW : W ⊆ D.Γ.verts) : D.Γ.SubData where
  W := W
  K := fun u v => D.Γ.adj u v ∧ u ∈ W ∧ v ∈ W
  K_symm := fun ⟨h, hu, hv⟩ => ⟨D.Γ.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := hW

/-- **子盘**：保留含 `ω` 的顶点集 `W` 及其内部的全部边；`W` 中的端点恰为前 `m` 个，次序不变。 -/
noncomputable def sub (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) : PDisc V m where
  Γ := D.Γ.restrict (D.subData W hW)
  ω := D.ω
  t j := D.t (Fin.castLE hmn j)
  ω_mem := hω
  t_adj j := ⟨D.t_adj _, hω, (ht _).2 j.2⟩
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h.1
    have him : (i : ℕ) < m := (ht i).1 (hi ▸ h.2.2)
    exact ⟨⟨i, him⟩, by rw [← hi]; rfl⟩
  t_inj a b h := by
    have := D.t_inj h
    exact Fin.castLE_injective hmn this
  t_rot := by
    intro j
    have hn : 0 < n := by omega
    show D.Γ.subRot (D.subData W hW).K D.ω (D.t (Fin.castLE hmn j)) =
      D.t (Fin.castLE hmn (finRotate m j))
    rw [← D.tN_val hn (Fin.castLE hmn j), ← D.tN_val hn (Fin.castLE hmn (finRotate m j))]
    simp only [Fin.val_castLE]
    have hK : ∀ i, i < n → ((D.subData W hW).K D.ω (D.tN hn i) ↔ i < m) := by
      intro i hi
      rw [D.tN_of_lt hn hi]
      exact ⟨fun h => (ht _).1 h.2.2, fun h => ⟨D.t_adj _, hω, (ht _).2 h⟩⟩
    rcases Nat.lt_or_ge (j.val + 1) m with h1 | h1
    · have hv : (finRotate m j).val = j.val + 1 := by
        rw [val_finRotate_dt]; exact Nat.mod_eq_of_lt h1
      rw [hv]
      have := PGraph.subRot_eq_of D.Γ (K := (D.subData W hW).K) (v := D.ω) (u := D.tN hn j)
        (k := 1) one_pos (by rw [D.rot_iterate_tN]; exact (hK _ (by omega)).2 h1)
        (fun k' h0 h1 => by omega)
      rw [this, D.rot_iterate_tN]
    · have hjm : j.val + 1 = m := by omega
      have hv : (finRotate m j).val = 0 := by rw [val_finRotate_dt, hjm, Nat.mod_self]
      rw [hv]
      have hlast : D.tN hn (j.val + (n - m + 1)) = D.tN hn 0 :=
        D.tN_eq_of_mod hn (by rw [show j.val + (n - m + 1) = n by omega, Nat.mod_self, Nat.zero_mod])
      have := PGraph.subRot_eq_of D.Γ (K := (D.subData W hW).K) (v := D.ω) (u := D.tN hn j)
        (k := n - m + 1) (by omega)
        (by rw [D.rot_iterate_tN, hlast]; exact (hK 0 hn).2 hm)
        (fun k' h0 h1 => by rw [D.rot_iterate_tN, hK _ (by omega)]; omega)
      rw [this, D.rot_iterate_tN, hlast]

/-- `W \ {ω}` 内的可达给出子盘中的可达。 -/
lemma sub_reach_of (W : Finset V) (hW : W ⊆ D.Γ.verts) {a b : V}
    (h : D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} a b) :
    (D.Γ.restrict (D.subData W hW)).ReachIn ↑W a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hab, ⟨haW, -⟩, ⟨hbW, -⟩⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨⟨hab, haW, hbW⟩, haW, hbW⟩

/-- 子盘中 `W` 的每个点都与 `ω` 连通（在 `hcon` 之下）。 -/
lemma sub_reach_ω (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) : (D.Γ.restrict (D.subData W hW)).ReachIn ↑W x D.ω := by
  by_cases hxω : x = D.ω
  · subst hxω; exact Relation.ReflTransGen.refl
  obtain ⟨i, him, hr⟩ := hcon x hx hxω
  have hr' := D.sub_reach_of W hW hr
  have hti : D.t i ∈ W := (ht i).2 him
  exact Relation.ReflTransGen.tail (PGraph.reachIn_symm _ hr')
    ⟨⟨D.Γ.adj_symm (D.t_adj i), hti, hω⟩, hti, hω⟩

/-- 子盘中 `W` 的点（除 `ω` 外）都有邻点。 -/
lemma sub_deg (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (hxω : x ≠ D.ω) : ∃ w, (D.subData W hW).K x w := by
  have h := PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx)
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, hc⟩
  · exact absurd h hxω
  · exact ⟨c, (D.subData W hW).K_symm hc.1⟩

/-- 子盘中第 `i` 段（`i + 1 < m`，两端都保留）上露出的点包含原盘第 `i` 段上露出的保留点。
需要 `W \ {ω}` 的每个点都在 `W \ {ω}` 内连到某个保留的端点（子盘连通）。 -/
lemma sub_seg_lt (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (i : Fin n) (hi : (i : ℕ) + 1 < m) (hxi : x ∈ D.seg i) :
    x ∈ (D.sub W hW hω hm hmn ht).seg ⟨i, by omega⟩ := by
  obtain ⟨hxω, hxf⟩ := hxi
  refine ⟨hxω, ?_⟩
  have hti : D.t (Fin.castLE hmn ⟨i, by omega⟩) = D.t i := congrArg D.t (Fin.ext rfl)
  show (D.Γ.restrict (D.subData W hW)).OnFace (D.t (Fin.castLE hmn ⟨i, by omega⟩)) D.ω x
  rw [hti]
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData W hW) h0 hxf
  have hiW : D.t i ∈ W := (ht i).2 (by omega)
  exact D.Γ.merged_onFace (D.subData W hW) h0 ⟨h0, hiW, hω⟩ PGraph.Merged.base hu hx
    (D.sub_deg W hW hω ht hcon hx hxω)
    (Relation.ReflTransGen.trans (D.sub_reach_ω W hW hω ht hcon hiW)
      (PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx)))

/-- 子盘中最后一段（从 `t (m-1)` 到 `t 0`）上露出的点包含原盘第 `i ≥ m - 1` 段上露出的保留点。 -/
lemma sub_seg_ge (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (i : Fin n) (hi : m ≤ (i : ℕ) + 1) (hxi : x ∈ D.seg i) :
    x ∈ (D.sub W hW hω hm hmn ht).seg ⟨m - 1, by omega⟩ := by
  have hn : 0 < n := by omega
  obtain ⟨hxω, hxf⟩ := hxi
  refine ⟨hxω, ?_⟩
  show (D.Γ.restrict (D.subData W hW)).OnFace (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) D.ω x
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  have hrot : D.Γ.rot D.ω (D.t i) = D.tN hn (i.val + 1) := by rw [← D.tN_val hn i, D.rot_tN]
  -- 绕 `ω` 走过被删去的端点
  have walk : ∀ d, i.val + 1 + d ≤ n →
      D.Γ.Merged (D.subData W hW) (D.t i) D.ω D.ω (D.tN hn (i.val + 1 + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, ← hrot]
      exact PGraph.Merged.step PGraph.Merged.base
    | succ d ih =>
      intro hd
      have hm1 := ih (by omega)
      have hnK : ¬ (D.subData W hW).K D.ω (D.tN hn (i.val + 1 + d)) := by
        rintro ⟨-, -, hW'⟩
        rw [D.tN_of_lt hn (by omega)] at hW'
        have := (ht _).1 hW'
        simp at this
        omega
      have := PGraph.Merged.step (PGraph.Merged.cross hm1 hnK)
      rw [D.rot_tN] at this
      exact this
  have hb : D.tN hn (i.val + 1 + (n - i.val - 1)) = D.t (Fin.castLE hmn ⟨0, hm⟩) := by
    rw [← D.tN_val hn]
    apply D.tN_eq_of_mod
    rw [show i.val + 1 + (n - i.val - 1) = n by omega]
    simp
  have h1 := walk (n - i.val - 1) (by omega)
  rw [hb] at h1
  have hbW : D.t (Fin.castLE hmn ⟨0, hm⟩) ∈ W := (ht _).2 (by simpa using hm)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData W hW) h0 hxf
  have hface := D.Γ.merged_onFace (D.subData W hW) h0 ⟨D.t_adj _, hω, hbW⟩ h1 hu hx
    (D.sub_deg W hW hω ht hcon hx hxω)
    (PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx))
  -- 子盘中 `(t (m-1), ω)` 的下一个半边是 `(ω, t 0)`
  have hrotm : (D.Γ.restrict (D.subData W hW)).rot D.ω (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) =
      D.t (Fin.castLE hmn ⟨0, hm⟩) := by
    have h := (D.sub W hW hω hm hmn ht).t_rot ⟨m - 1, by omega⟩
    have hf : finRotate m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
      apply Fin.ext
      rw [val_finRotate_dt]
      show (m - 1 + 1) % m = 0
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hf] at h
    exact h
  obtain ⟨k, hk⟩ := hface
  have hd1 : (D.Γ.restrict (D.subData W hW)).DartOnFace
      (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) D.ω D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) :=
    ⟨1, by rw [← hrotm]; rfl⟩
  have hd2 : (D.Γ.restrict (D.subData W hW)).DartOnFace D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) x
      ((D.Γ.restrict (D.subData W hW)).dartSeq D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) k).2 :=
    ⟨k, Prod.ext hk rfl⟩
  obtain ⟨N, hN⟩ := PGraph.dartOnFace_trans _ hd1 hd2
  exact ⟨N, congrArg Prod.fst hN⟩

/-- 旋转：新的第 `i` 个端点是原来的第 `i + k` 个。 -/
def rotate (k : Fin n) : PDisc V n where
  Γ := D.Γ
  ω := D.ω
  t i := D.t ((finRotate n ^ (k : ℕ)) i)
  ω_mem := D.ω_mem
  t_adj i := D.t_adj _
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h
    exact ⟨(finRotate n ^ (k : ℕ)).symm i, by simp [hi]⟩
  t_inj a b h := by
    have := D.t_inj h
    exact (finRotate n ^ (k : ℕ)).injective this
  t_rot i := by
    show D.Γ.rot D.ω (D.t ((finRotate n ^ (k : ℕ)) i)) = D.t ((finRotate n ^ (k : ℕ)) (finRotate n i))
    rw [D.t_rot]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']

lemma rotate_seg (k i : Fin n) : (D.rotate k).seg i = D.seg ((finRotate n ^ (k : ℕ)) i) := rfl

end PDisc

end GNW
