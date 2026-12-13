module

public import GNW.PlanarBasic
public import GNW.PlanarGlue
public import GNW.PlanarFaceDelete
public import GNW.PlanarJordanFacts

@[expose] public section

/-!
# Thomas–Yu 部分用到的一般事实

* 面圈 `IsFaceCycle u0 v0 n`：周期、单射、换起点；
* 外面游走一段组成的路 `segList`；
* 子图中沿保留下来的一段外面游走，面游走不变（`tyf_restrict_dartSeq_seg`）；
* `Merged` 半边绕被删点转一圈、沿被删的路往前走；
* 删点后的分支、附着点与原图的关系；附着点都在 `S'` 中时分支不变；
* 外圈上交错的两对点（`IsFaceCycle.sep`，由 `faceCycle_noCross` 得到）；
* 从附着点经分支走到附着点的路。

所有者：b 组 Y。
-/

open Classical

namespace GNW

/-- 圈 `l`（顶点表，首尾相接）经过边 `ab`：或是表中相邻两项，或是首尾那条边。 -/
def CycUses {V : Type*} (l : List V) (a b : V) : Prop :=
  UsesEdge l a b ∨ ∃ x y, l.head? = some x ∧ l.getLast? = some y ∧ s(x, y) = s(a, b)

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma dartSeq_add' (u v : V) (m k : ℕ) :
    P.dartSeq u v (m + k) = P.dartSeq (P.dartSeq u v m).1 (P.dartSeq u v m).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc]; show (_, _) = (_, _); rw [ih]

lemma adj_faceSeq' {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.faceSeq u v n) (P.faceSeq u v (n + 1)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)

/-! ## 面圈 -/

section FaceCycle

variable {P} {u0 v0 : V} {n : ℕ}

lemma tyf_faceSeq_shift (a t : ℕ) :
    P.faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.faceSeq u0 v0 (a + t) := by
  unfold faceSeq
  rw [P.dartSeq_add' u0 v0 a t]
  rfl

lemma dartSeq_shift' (a t : ℕ) :
    P.dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.dartSeq u0 v0 (a + t) := by
  rw [P.dartSeq_add' u0 v0 a t]
  rfl

variable (hC : P.IsFaceCycle u0 v0 n)
include hC

lemma IsFaceCycle.adj_seq (t : ℕ) : P.adj (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
  P.adj_faceSeq' hC.1 t

lemma IsFaceCycle.three_le : 3 ≤ n := hC.2.1

lemma IsFaceCycle.dartSeq_n_add (t : ℕ) : P.dartSeq u0 v0 (n + t) = P.dartSeq u0 v0 t := by
  rw [P.dartSeq_add', hC.2.2.1]

lemma IsFaceCycle.seq_add_n (t : ℕ) : P.faceSeq u0 v0 (t + n) = P.faceSeq u0 v0 t := by
  unfold faceSeq; rw [Nat.add_comm, hC.dartSeq_n_add]

lemma IsFaceCycle.seq_n : P.faceSeq u0 v0 n = P.faceSeq u0 v0 0 := by
  simpa using hC.seq_add_n 0

lemma IsFaceCycle.seq_mod (t : ℕ) : P.faceSeq u0 v0 (t % n) = P.faceSeq u0 v0 t := by
  conv_rhs => rw [← Nat.mod_add_div t n]
  induction t / n with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hC.seq_add_n, ih]

lemma IsFaceCycle.seq_inj {s t : ℕ} (hs : s < n) (ht : t < n)
    (h : P.faceSeq u0 v0 s = P.faceSeq u0 v0 t) : s = t :=
  hC.2.2.2 s t hs ht h

lemma IsFaceCycle.seq_mem (t : ℕ) : P.faceSeq u0 v0 t ∈ P.verts :=
  P.adj_mem (hC.adj_seq t)

lemma IsFaceCycle.seq_ne {s t : ℕ} (hs : s < n) (ht : t < n) (hst : s ≠ t) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 t := fun h => hst (hC.seq_inj hs ht h)

/-- 第 `n` 项与第 `0` 项相同，其余 `0 < s < n` 与第 `0` 项不同。 -/
lemma IsFaceCycle.seq_ne_zero {s : ℕ} (hs0 : 0 < s) (hs : s < n) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 0 := hC.seq_ne hs (by omega) (by omega)

lemma IsFaceCycle.onFace_iff (z : V) : P.OnFace u0 v0 z ↔ ∃ t, t < n ∧ P.faceSeq u0 v0 t = z := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t % n, Nat.mod_lt _ (by have := hC.three_le; omega), hC.seq_mod t⟩
  · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩

/-- 换起点：从第 `a` 个半边出发仍是长 `n` 的面圈。 -/
lemma IsFaceCycle.shift (a : ℕ) :
    P.IsFaceCycle (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n := by
  refine ⟨hC.adj_seq a, hC.three_le, ?_, ?_⟩
  · rw [dartSeq_shift', Nat.add_comm, P.dartSeq_add', hC.2.2.1]
    rfl
  · intro s t hs ht h
    rw [tyf_faceSeq_shift, tyf_faceSeq_shift] at h
    rw [← hC.seq_mod (a + s), ← hC.seq_mod (a + t)] at h
    have hn : 0 < n := by have := hC.three_le; omega
    have := hC.seq_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
    -- `(a + s) % n = (a + t) % n` 且 `s, t < n` 推出 `s = t`
    have h1 : (a + s) % n = (a + t) % n := this
    have h2 : s % n = t % n := by
      have := Nat.ModEq.add_left_cancel' a h1
      exact this
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2

/-- 相差不足一圈的两项不同。 -/
lemma IsFaceCycle.seq_ne_of_lt_add {s t : ℕ} (hst : s < t) (hts : t < s + n) :
    P.faceSeq u0 v0 s ≠ P.faceSeq u0 v0 t := by
  intro h
  have hn : 0 < n := by have := hC.three_le; omega
  rw [← hC.seq_mod s, ← hC.seq_mod t] at h
  have h1 := hC.seq_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
  have h2 : n ∣ t - s := (Nat.modEq_iff_dvd' hst.le).1 h1
  have h3 := Nat.le_of_dvd (by omega) h2
  omega

end FaceCycle

/-! ## 外面游走的一段 -/

/-- 外面游走第 `a` 到第 `b` 项（含两端）组成的顶点表。 -/
def segList (u0 v0 : V) (a b : ℕ) : List V :=
  (List.range (b + 1 - a)).map (fun t => P.faceSeq u0 v0 (a + t))

lemma mem_segList {u0 v0 : V} {a b : ℕ} {z : V} :
    z ∈ P.segList u0 v0 a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ P.faceSeq u0 v0 t = z := by
  unfold segList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩

lemma segList_cons {u0 v0 : V} {a b : ℕ} (hab : a ≤ b) :
    P.segList u0 v0 a b = P.faceSeq u0 v0 a :: P.segList u0 v0 (a + 1) b := by
  unfold segList
  rw [show b + 1 - a = (b + 1 - (a + 1)) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply]
  congr 1; omega

lemma segList_self {u0 v0 : V} (a : ℕ) : P.segList u0 v0 a a = [P.faceSeq u0 v0 a] := by
  unfold segList; simp

lemma segList_length {u0 v0 : V} (a b : ℕ) : (P.segList u0 v0 a b).length = b + 1 - a := by
  unfold segList; simp

section SegPath

variable {P} {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
include hC

/-- 不足一圈的一段外面游走是路。 -/
lemma segList_isPathFT {a b : ℕ} (hab : a ≤ b) (hb : b < a + n) :
    P.IsPathFT (P.segList u0 v0 a b) (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 b) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero, P.segList_self]
    exact isPathFT_singleton (hC.seq_mem a)
  | succ k ih =>
    have h := ih (a := a + 1) (by omega)
    rw [show a + 1 + k = a + (k + 1) by omega] at h
    rw [P.segList_cons (show a ≤ a + (k + 1) by omega)]
    refine h.cons (hC.adj_seq a) ?_
    intro hmem
    obtain ⟨t, h1, h2, ht⟩ := P.mem_segList.1 hmem
    exact hC.seq_ne_of_lt_add (s := a) (t := t) (by omega) (by omega) ht.symm

/-- 段内相邻两项的边被这段经过。 -/
lemma segList_usesEdge {a b m : ℕ} (ham : a ≤ m) (hmb : m < b) :
    UsesEdge (P.segList u0 v0 a b) (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = a + k := ⟨m - a, by omega⟩
  clear ham
  induction k generalizing a with
  | zero =>
    simp only [Nat.add_zero] at hmb ⊢
    rw [P.segList_cons (show a ≤ b by omega), P.segList_cons (show a + 1 ≤ b by omega)]
    left
    exact ⟨[], P.segList u0 v0 (a + 1 + 1) b, rfl⟩
  | succ k ih =>
    have h := ih (a := a + 1) (by omega)
    rw [show a + 1 + k = a + (k + 1) by omega] at h
    rw [P.segList_cons (show a ≤ b by omega)]
    exact h.mono (List.suffix_cons _ _).isInfix

end SegPath

/-- 面游走一步（定义展开）。 -/
lemma dartSeq_succ_tyf (u v : V) (k : ℕ) :
    P.dartSeq u v (k + 1) = ((P.dartSeq u v k).2, P.rot (P.dartSeq u v k).2 (P.dartSeq u v k).1) :=
  rfl

/-- 原旋转下一个邻点的边保留时，诱导旋转就取它。 -/
lemma subRot_eq_rot_tyf (K : V → V → Prop) {x y : V} (h : K x (P.rot x y)) :
    P.subRot K x y = P.rot x y := by
  have hex : ∃ k, 0 < k ∧ K x ((P.rot x)^[k] y) := ⟨1, Nat.one_pos, h⟩
  have h1 : Nat.find hex = 1 := by
    have hle : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨Nat.one_pos, h⟩
    have hpos := (Nat.find_spec hex).1
    omega
  unfold subRot
  rw [dif_pos hex, h1]
  rfl

/-! ## 子图中保留下来的一段外面游走 -/

/-- 外面游走第 `a` 到 `b` 项之间的边都保留在子图中，则子图从半边 `(c a, c (a+1))` 出发的面游走
在这一段上与原图相同。 -/
lemma tyf_restrict_dartSeq_seg (D : P.SubData) (u v : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u v m) (P.faceSeq u v (m + 1))) :
    ∀ t, a + t < b → (P.restrict D).dartSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) t =
      (P.faceSeq u v (a + t), P.faceSeq u v (a + t + 1)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [dartSeq_succ_tyf, ih (by omega)]
    have hk : D.K (P.faceSeq u v (a + t + 1))
        (P.rot (P.faceSeq u v (a + t + 1)) (P.faceSeq u v (a + t))) :=
      hK (a + t + 1) (by omega) (by omega)
    show (P.faceSeq u v (a + t + 1),
      P.subRot D.K (P.faceSeq u v (a + t + 1)) (P.faceSeq u v (a + t))) = _
    rw [P.subRot_eq_rot_tyf D.K hk]
    rfl

lemma tyf_restrict_faceSeq_seg (D : P.SubData) (u v : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u v m) (P.faceSeq u v (m + 1))) :
    ∀ t, a + t ≤ b → (P.restrict D).faceSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) t =
      P.faceSeq u v (a + t) := by
  intro t ht
  cases t with
  | zero => rfl
  | succ s =>
    show ((P.restrict D).dartSeq (P.faceSeq u v a) (P.faceSeq u v (a + 1)) s).2 = _
    rw [P.tyf_restrict_dartSeq_seg D u v hK s (by omega)]
    rfl

/-! ## `Merged` 半边的传播 -/

/-- 进入被删点 `w` 的 `Merged` 半边，可以绕 `w` 转到 `w` 的每条边上。 -/
lemma tyf_merged_around (D : P.SubData) {u0 v0 a w z : V} (hm : P.Merged D u0 v0 a w)
    (hw : w ∉ D.W) (h0 : P.adj u0 v0) (hz : P.adj w z) : P.Merged D u0 v0 w z := by
  have haw : P.adj w a := P.adj_symm (P.merged_adj D h0 hm)
  have key : ∀ k, P.Merged D u0 v0 w ((P.rot w)^[k + 1] a) := by
    intro k
    induction k with
    | zero => exact Merged.step hm
    | succ k ih =>
      have hnK : ¬ D.K w ((P.rot w)^[k + 1] a) := fun hK => hw (D.K_mem hK)
      rw [Function.iterate_succ_apply']
      exact Merged.step (Merged.cross ih hnK)
  obtain ⟨m, hm'⟩ := P.rot_orbit haw hz
  obtain ⟨p, hp, hpa⟩ := P.rot_period haw
  have := key (m + p - 1)
  rwa [show m + p - 1 + 1 = m + p by omega, Function.iterate_add_apply, hpa, hm'] at this

/-- 沿一条路往前：路的头是 `Merged` 半边之头，路上除最后一点外都被删去，则最后一点也是
某个 `Merged` 半边之头。 -/
lemma tyf_merged_along (D : P.SubData) {u0 v0 : V} (h0 : P.adj u0 v0) :
    ∀ (L : List V) (a x : V), P.Merged D u0 v0 a x → (x :: L).IsChain P.adj →
      (∀ z ∈ (x :: L).dropLast, z ∉ D.W) → ∀ y, (x :: L).getLast? = some y →
        ∃ b, P.Merged D u0 v0 b y := by
  intro L
  induction L with
  | nil =>
    intro a x hm _ _ y hy
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hy
    exact ⟨a, hm⟩
  | cons c L ih =>
    intro a x hm hc hW y hy
    rw [List.isChain_cons_cons] at hc
    have hxW : x ∉ D.W := hW x (by rw [List.dropLast_cons₂]; exact List.mem_cons.2 (Or.inl rfl))
    have hm' := P.tyf_merged_around D hm hxW h0 hc.1
    refine ih x c hm' hc.2 ?_ y ?_
    · intro z hz
      apply hW z
      rw [List.dropLast_cons₂]
      exact List.mem_cons_of_mem _ hz
    · rw [List.getLast?_cons_cons] at hy; exact hy

/-! ## 删点后的分支与附着点 -/

lemma tyf_deleteVerts_comp (Z S : Finset V) (u : V) :
    (P.deleteVerts Z).comp S u = P.comp (Z ∪ S) u := by
  have hv : (P.deleteVerts Z).verts \ S = P.verts \ (Z ∪ S) := by
    ext x; simp only [deleteVerts_verts, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hA : (↑((P.deleteVerts Z).verts \ S) : Set V) \ ↑Z = ↑(P.verts \ (Z ∪ S)) := by
    rw [hv]; ext x
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union]; tauto
  ext w
  rw [mem_comp, mem_comp, deleteVerts_reachIn, hA, hv]

lemma tyf_deleteVerts_att (Z S : Finset V) (u : V) :
    (P.deleteVerts Z).att S u = P.att (Z ∪ S) u \ Z := by
  ext p
  simp only [mem_att, Finset.mem_sdiff, tyf_deleteVerts_comp, deleteVerts_adj, Finset.mem_union]
  constructor
  · rintro ⟨hpS, w, hw, hwp, hwZ, hpZ⟩
    exact ⟨⟨Or.inr hpS, w, hw, hwp⟩, hpZ⟩
  · rintro ⟨⟨hpZS, w, hw, hwp⟩, hpZ⟩
    have hwZ : w ∉ Z := fun h => P.not_mem_of_mem_comp hw (Finset.mem_union_left _ h)
    exact ⟨hpZS.resolve_left hpZ, w, hw, hwp, hwZ, hpZ⟩

/-- 分支的附着点都在 `S'` 中、`S'` 与分支不交时，对 `S'` 的分支与附着点不变。 -/
lemma tyf_comp_att_eq_of_att_subset {S S' : Finset V} {u : V} (hu : u ∈ P.verts \ S)
    (hatt : P.att S u ⊆ S') (hdisj : ∀ z ∈ S', z ∉ P.comp S u) :
    P.comp S' u = P.comp S u ∧ P.att S' u = P.att S u := by
  have hcomp : P.comp S' u = P.comp S u := by
    apply Finset.Subset.antisymm
    · intro w hw
      have hsub : (↑(P.verts \ S') : Set V) ⊆ ↑(P.verts \ P.att S u) := by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_sdiff] at hz ⊢
        exact ⟨hz.1, fun h => hz.2 (hatt h)⟩
      exact P.mem_comp_of_reachIn_compl_att hu (P.reachIn_mono hsub (P.mem_comp.1 hw).2)
    · intro w hw
      have hsub : (↑(P.comp S u) : Set V) ⊆ ↑(P.verts \ S') := by
        intro z hz
        exact Finset.mem_sdiff.2 ⟨P.mem_verts_of_mem_comp hz, fun h => hdisj z h hz⟩
      exact P.mem_comp.2 ⟨hsub hw, P.reachIn_mono hsub (P.reachIn_comp (P.mem_comp.1 hw).2)⟩
  refine ⟨hcomp, ?_⟩
  ext p
  rw [mem_att, mem_att, hcomp]
  constructor
  · rintro ⟨hpS', w, hw, hwp⟩
    rcases P.mem_comp_or_att_of_adj hw hwp with h | h
    · exact absurd h (hdisj p hpS')
    · exact P.mem_att.1 h
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨hatt (P.mem_att.2 ⟨hpS, w, hw, hwp⟩), w, hw, hwp⟩

/-! ## 从附着点经分支的路 -/

/-- 分支的两个不同附着点之间有一条路，中间的点都在分支内。 -/
lemma tyf_exists_path_att_att {S : Finset V} {w a b : V} (ha : a ∈ P.att S w) (hb : b ∈ P.att S w)
    (hab : a ≠ b) :
    ∃ q, P.IsPathFT q a b ∧ ∀ z ∈ q, z = a ∨ z = b ∨ z ∈ P.comp S w := by
  obtain ⟨haS, x, hx, hxa⟩ := P.mem_att.1 ha
  obtain ⟨hbS, y, hy, hyb⟩ := P.mem_att.1 hb
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx hy)
    (P.mem_verts_of_mem_comp hx) hx
  have hal : a ∉ l := fun h => P.not_mem_comp_of_mem haS (hlA a h)
  have hbl : b ∉ a :: l := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hab h.symm
    · exact P.not_mem_comp_of_mem hbS (hlA b h)
  refine ⟨(a :: l) ++ [b], (hl.cons (P.adj_symm hxa) hal).concat hyb hbl, ?_⟩
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hlA z hz))
  · rw [List.mem_singleton.1 hz]; exact Or.inr (Or.inl rfl)

/-- 从附着点经分支走到分支中一点的路。 -/
lemma tyf_exists_path_att_mem {S : Finset V} {w a x : V} (ha : a ∈ P.att S w)
    (hx : x ∈ P.comp S w) :
    ∃ q, P.IsPathFT q a x ∧ ∀ z ∈ q, z = a ∨ z ∈ P.comp S w := by
  obtain ⟨haS, y, hy, hya⟩ := P.mem_att.1 ha
  obtain ⟨l, hl, hlA⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hy hx)
    (P.mem_verts_of_mem_comp hy) hy
  have hal : a ∉ l := fun h => P.not_mem_comp_of_mem haS (hlA a h)
  refine ⟨a :: l, hl.cons (P.adj_symm hya) hal, ?_⟩
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact Or.inl rfl
  · exact Or.inr (hlA z hz)

/-! ## 外圈上的交错 -/

/-- 外圈上 `l < m < r`，`m'` 在 `[l, r]` 之外：`c l` 到 `c r` 的路与 `c m` 到 `c m'` 的路相交。 -/
lemma IsFaceCycle.sep {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {l m r m' : ℕ}
    (hlm : l < m) (hmr : m < r) (hr : r < n) (hm' : m' < n) (hout : m' < l ∨ r < m')
    {p q : List V} (hp : P.IsPathFT p (P.faceSeq u0 v0 l) (P.faceSeq u0 v0 r))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 m')) : ∃ z, z ∈ p ∧ z ∈ q := by
  rcases hout with h | h
  · obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross hC h hlm hmr hr hq.reverse hp
    exact ⟨z, hz2, List.mem_reverse.1 hz1⟩
  · exact P.faceCycle_noCross hC hlm hmr h hm' hp hq

/-! ## 路的拼接 -/

/-- 用一条边接起两条不交的路。 -/
lemma tyf_isPathFT_append_edge {l₁ l₂ : List V} {x a b y : V} (h₁ : P.IsPathFT l₁ x a)
    (h₂ : P.IsPathFT l₂ b y) (hab : P.adj a b) (hdisj : ∀ z, z ∈ l₁ → z ∉ l₂) :
    P.IsPathFT (l₁ ++ l₂) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  have hb : b ∉ l₁ := fun h => hdisj b h (List.mem_cons.2 (Or.inl rfl))
  have h₁' := h₁.concat hab hb
  have hd : ∀ z, z ∈ l₁ ++ [b] → z ∈ b :: t → z = b := by
    intro z hz1 hz2
    rcases List.mem_append.1 hz1 with hz | hz
    · exact absurd hz2 (hdisj z hz)
    · exact List.mem_singleton.1 hz
  have := P.isPathFT_append h₁' h₂ hd
  rw [List.tail_cons, List.append_assoc, List.singleton_append] at this
  exact this

end PGraph

end GNW
