module

public import GNW.PlanarJordanFacts
public import GNW.PlanarGlue

@[expose] public section

/-!
# 面圈上分支的附着不交错、区间嵌套

`hC : P.IsFaceCycle u0 v0 n`，`c = P.faceSeq u0 v0`（`c 0, …, c (n-1)` 两两不同）。
`G - S` 的分支 `P.comp S u`；点 `x` "碰到"这个分支指 `x ∈ P.comp S u ∪ P.att S u`（在分支里或是它的附着点）。

* `exists_path_via_comp`：碰到同一分支的两点之间有路，路上除两端外都在分支里。
* `faceCycle_bridge_noCross`：两个不同分支在面圈上的碰点不交错（`i < j < k < l`，`c i, c k` 碰到一个，
  `c j, c l` 碰到另一个，则矛盾）。
* `faceCycle_bridge_nested`：两个不同分支各取两个碰点 `a ≤ b`、`a' ≤ b'`，则区间 `[a, b]`、`[a', b']`
  嵌套或只在端点相交；`segTouch_nested` 是取段 `[s, e]` 上最前、最后碰点的版本。
* `faceCycle_bridge_inside`：另一分支在 `(a, b)` 内有碰点，则它在面圈上的碰点全在 `[a, b]` 内。
* `faceCycle_bridge_enclosed`：从 `(a, b)` 内的一点 `c m` 出发、不碰分支内部也不碰 `c a`、`c b` 的路，
  到不了 `[a, b]` 之外的面圈上的点。

所有者：b 组 J2。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- 不在分支 `comp S u` 里的点所在的分支与它不交。 -/
lemma comp_disjoint_of_not_mem {S : Finset V} {u w : V} (hw : w ∉ P.comp S u) :
    Disjoint (P.comp S u) (P.comp S w) := by
  rcases P.comp_eq_or_disjoint S u w with h | h
  · by_cases hwS : w ∈ P.verts \ S
    · exact absurd (by rw [h]; exact P.mem_comp_self hwS) hw
    · rw [P.comp_eq_empty hwS]; exact Finset.disjoint_empty_right _
  · exact h

/-- 碰到分支的点：分支里有一点等于它或与它相邻。 -/
lemma exists_adj_of_mem_comp_union_att {S : Finset V} {u x : V}
    (hx : x ∈ P.comp S u ∪ P.att S u) : ∃ x' ∈ P.comp S u, x' = x ∨ P.adj x' x := by
  rcases Finset.mem_union.1 hx with h | h
  · exact ⟨x, h, Or.inl rfl⟩
  · obtain ⟨-, w, hw, hwx⟩ := P.mem_att.1 h
    exact ⟨w, hw, Or.inr hwx⟩

lemma mem_verts_of_mem_comp_union_att {S : Finset V} {u x : V}
    (hx : x ∈ P.comp S u ∪ P.att S u) : x ∈ P.verts := by
  obtain ⟨x', hx', h⟩ := P.exists_adj_of_mem_comp_union_att hx
  rcases h with rfl | h
  · exact P.mem_verts_of_mem_comp hx'
  · exact P.adj_mem' h

/-- 碰到分支的点若在另一分支里或是另一分支的附着点，两分支不能不交而它又在分支里。 -/
private lemma not_touch_of_mem_comp {S : Finset V} {a b x : V}
    (ht : x ∈ P.comp S a ∪ P.att S a) (hx : x ∈ P.comp S b)
    (hd : Disjoint (P.comp S a) (P.comp S b)) : False := by
  rcases Finset.mem_union.1 ht with h | h
  · exact Finset.disjoint_left.1 hd h hx
  · exact P.not_mem_of_mem_comp hx (P.att_subset S a h)

/-- 碰到同一分支的两点之间有路，路上除两端外的点都在分支里。 -/
theorem exists_path_via_comp {S : Finset V} {u x y : V} (hx : x ∈ P.comp S u ∪ P.att S u)
    (hy : y ∈ P.comp S u ∪ P.att S u) :
    ∃ l, P.IsPathFT l x y ∧ ∀ z ∈ l, z = x ∨ z = y ∨ z ∈ P.comp S u := by
  set A : Set V := ↑(P.comp S u) ∪ {x, y} with hA
  have hxA : x ∈ A := by simp [hA]
  have hyA : y ∈ A := by simp [hA]
  have hcA : ∀ z ∈ P.comp S u, z ∈ A := fun z hz => by simp [hA, hz]
  obtain ⟨x', hx', hxx'⟩ := P.exists_adj_of_mem_comp_union_att hx
  obtain ⟨y', hy', hyy'⟩ := P.exists_adj_of_mem_comp_union_att hy
  have h1 : P.ReachIn A x x' := by
    rcases hxx' with rfl | h
    · exact P.reachIn_refl A _
    · exact P.reachIn_of_adj (P.adj_symm h) hxA (hcA _ hx')
  have h2 : P.ReachIn A x' y' :=
    P.reachIn_mono (fun z hz => hcA z hz) (P.reachIn_of_mem_comp hx' hy')
  have h3 : P.ReachIn A y' y := by
    rcases hyy' with rfl | h
    · exact P.reachIn_refl A _
    · exact P.reachIn_of_adj h (hcA _ hy') hyA
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn
    (P.reachIn_trans (P.reachIn_trans h1 h2) h3) (P.mem_verts_of_mem_comp_union_att hx) hxA
  refine ⟨l, hl, fun z hz => ?_⟩
  have := hlA z hz
  simp only [hA, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at this
  tauto

/-- 不交错（两分支不交的形式）。 -/
lemma faceCycle_bridge_noCross_of_disjoint {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hd : Disjoint (P.comp S u) (P.comp S w)) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hi : P.faceSeq u0 v0 i ∈ P.comp S u ∪ P.att S u)
    (hk : P.faceSeq u0 v0 k ∈ P.comp S u ∪ P.att S u)
    (hj : P.faceSeq u0 v0 j ∈ P.comp S w ∪ P.att S w)
    (hl' : P.faceSeq u0 v0 l ∈ P.comp S w ∪ P.att S w) : False := by
  have hinj := hC.2.2.2
  obtain ⟨p, hp, hpz⟩ := P.exists_path_via_comp hi hk
  obtain ⟨q, hq, hqz⟩ := P.exists_path_via_comp hj hl'
  obtain ⟨z, hzp, hzq⟩ := P.faceCycle_noCross hC hij hjk hkl hl hp hq
  rcases hpz z hzp with rfl | rfl | hz1 <;> rcases hqz _ hzq with h2 | h2 | h2
  · have := hinj i j (by omega) (by omega) h2; omega
  · have := hinj i l (by omega) (by omega) h2; omega
  · exact P.not_touch_of_mem_comp hi h2 hd
  · have := hinj k j (by omega) (by omega) h2; omega
  · have := hinj k l (by omega) (by omega) h2; omega
  · exact P.not_touch_of_mem_comp hk h2 hd
  · exact P.not_touch_of_mem_comp hj (h2 ▸ hz1) hd.symm
  · exact P.not_touch_of_mem_comp hl' (h2 ▸ hz1) hd.symm
  · exact Finset.disjoint_left.1 hd hz1 h2

/-- (1) 面圈上两个不同分支的碰点不交错：`i < j < k < l < n`，`c i`、`c k` 碰到 `comp S u`，
`c j`、`c l` 碰到 `comp S w`，`w` 不在 `comp S u` 中，则矛盾。 -/
theorem faceCycle_bridge_noCross {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n)
    (hi : P.faceSeq u0 v0 i ∈ P.comp S u ∪ P.att S u)
    (hk : P.faceSeq u0 v0 k ∈ P.comp S u ∪ P.att S u)
    (hj : P.faceSeq u0 v0 j ∈ P.comp S w ∪ P.att S w)
    (hl' : P.faceSeq u0 v0 l ∈ P.comp S w ∪ P.att S w) : False :=
  P.faceCycle_bridge_noCross_of_disjoint hC S (P.comp_disjoint_of_not_mem hw) hij hjk hkl hl
    hi hk hj hl'

/-- (3) 区间嵌套：两个不同分支各有碰点 `c a, c b` 与 `c a', c b'`（用时取 `a ≤ b`、`a' ≤ b'`），
则 `[a, b]`、`[a', b']` 嵌套，或只在端点相交（一个的右端不超过另一个的左端）。 -/
theorem faceCycle_bridge_nested {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b a' b' : ℕ}
    (hbn : b < n) (hb'n : b' < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (ha' : P.faceSeq u0 v0 a' ∈ P.comp S w ∪ P.att S w)
    (hb' : P.faceSeq u0 v0 b' ∈ P.comp S w ∪ P.att S w) :
    (a ≤ a' ∧ b' ≤ b) ∨ (a' ≤ a ∧ b ≤ b') ∨ b ≤ a' ∨ b' ≤ a := by
  have hd := P.comp_disjoint_of_not_mem hw
  by_contra hcon
  rcases lt_trichotomy a a' with h1 | rfl | h1
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd h1 (by omega) (by omega) hb'n
      ha hb ha' hb'
  · omega
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd.symm h1 (by omega) (by omega) hbn
      ha' hb' ha hb

/-- 另一分支在 `(a, b)` 内有碰点 `c m`，则它在面圈上的碰点全在 `[a, b]` 内。 -/
theorem faceCycle_bridge_inside {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b m t : ℕ}
    (ham : a < m) (hmb : m < b) (hbn : b < n) (htn : t < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (hm : P.faceSeq u0 v0 m ∈ P.comp S w ∪ P.att S w)
    (ht : P.faceSeq u0 v0 t ∈ P.comp S w ∪ P.att S w) : a ≤ t ∧ t ≤ b := by
  have hd := P.comp_disjoint_of_not_mem hw
  by_contra hcon
  rcases Nat.lt_or_ge t a with h1 | h1
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd.symm h1 ham hmb hbn ht hm ha hb
  · have h2 : b < t := by omega
    exact P.faceCycle_bridge_noCross_of_disjoint hC S hd ham hmb h2 htn ha hb hm ht

/-- 被区间包住：`c a`、`c b`（`a < m < b < n`）碰到分支 `comp S u`；从 `c m` 出发、不碰分支内部、
不经 `c a`、`c b` 的路，到不了面圈上 `[a, b]` 之外的点 `c o`。 -/
theorem faceCycle_bridge_enclosed {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u : V} {a m b o : ℕ} (ham : a < m) (hmb : m < b) (hbn : b < n)
    (ho : o < a ∨ (b < o ∧ o < n))
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    {q : List V} (hq : P.IsPathFT q (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 o))
    (hqB : ∀ z ∈ q, z ∉ P.comp S u) (hqa : P.faceSeq u0 v0 a ∉ q)
    (hqb : P.faceSeq u0 v0 b ∉ q) : False := by
  obtain ⟨p, hp, hpz⟩ := P.exists_path_via_comp ha hb
  have hdisj : ∀ z, z ∈ p → z ∈ q → False := by
    intro z hzp hzq
    rcases hpz z hzp with rfl | rfl | h
    · exact hqa hzq
    · exact hqb hzq
    · exact hqB z hzq h
  rcases ho with ho | ⟨ho, hon⟩
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC ho ham hmb hbn hq.reverse hp
    exact hdisj z hz2 (List.mem_reverse.1 hz1)
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC ham hmb ho hon hp hq
    exact hdisj z hz1 hz2

/-! ## 段上的最前、最后碰点 -/

/-- 分支 `comp S u` 在面游走下标段 `[s, e]` 上碰到的下标。 -/
noncomputable def segTouch (u0 v0 : V) (S : Finset V) (u : V) (s e : ℕ) : Finset ℕ :=
  (Finset.Icc s e).filter (fun t => P.faceSeq u0 v0 t ∈ P.comp S u ∪ P.att S u)

lemma mem_segTouch {u0 v0 : V} {S : Finset V} {u : V} {s e t : ℕ} :
    t ∈ P.segTouch u0 v0 S u s e ↔
      s ≤ t ∧ t ≤ e ∧ P.faceSeq u0 v0 t ∈ P.comp S u ∪ P.att S u := by
  unfold segTouch
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- 段 `[s, e]`（`e < n`）上两个不同分支的区间 `[最前碰点, 最后碰点]` 嵌套或只在端点相交。 -/
theorem segTouch_nested {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {s e : ℕ} (he : e < n)
    (hB : (P.segTouch u0 v0 S u s e).Nonempty) (hD : (P.segTouch u0 v0 S w s e).Nonempty) :
    ((P.segTouch u0 v0 S u s e).min' hB ≤ (P.segTouch u0 v0 S w s e).min' hD ∧
        (P.segTouch u0 v0 S w s e).max' hD ≤ (P.segTouch u0 v0 S u s e).max' hB) ∨
      ((P.segTouch u0 v0 S w s e).min' hD ≤ (P.segTouch u0 v0 S u s e).min' hB ∧
        (P.segTouch u0 v0 S u s e).max' hB ≤ (P.segTouch u0 v0 S w s e).max' hD) ∨
      (P.segTouch u0 v0 S u s e).max' hB ≤ (P.segTouch u0 v0 S w s e).min' hD ∨
      (P.segTouch u0 v0 S w s e).max' hD ≤ (P.segTouch u0 v0 S u s e).min' hB := by
  have m1 := P.mem_segTouch.1 (Finset.min'_mem _ hB)
  have m2 := P.mem_segTouch.1 (Finset.max'_mem _ hB)
  have m3 := P.mem_segTouch.1 (Finset.min'_mem _ hD)
  have m4 := P.mem_segTouch.1 (Finset.max'_mem _ hD)
  exact P.faceCycle_bridge_nested hC S hw (by omega) (by omega) m1.2.2 m2.2.2 m3.2.2 m4.2.2

end PGraph

end GNW
