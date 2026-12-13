module

public import GNW.PlanarBridgeCross

@[expose] public section

/-!
# 面圈弧上的平行拱：至多一个通到弧外

`hC : P.IsFaceCycle u0 v0 n`，`c = P.faceSeq u0 v0`，`a < b < n`，弧 `c a, …, c b`。

* `faceCycle_theta`：两条 `c a` 到 `c b` 的路 `p1 = c a :: v1 :: L1 ++ [c b]`、`p2 = c a :: v2 :: L2 ++ [c b]`，
  内部互不相交、也不碰弧。若 `p1` 内部某点避开 `p2` 与弧能走到面圈上某点 `c o1`，`p2` 内部某点
  避开 `p1` 与弧也能走到面圈上某点 `c o2`，则矛盾（走到的点自然不在弧上，下标不必另加条件）。
  证明：取 `p1` 与弧围成的圈的两侧函数 `s`（`P.jordan`）。不在圈上的点处 `s` 取常值，沿不碰圈的路不变；
  面圈上弧外的点在外侧（与外面半边同值）。在 `c a` 处从 `c (a+1)` 起转，`s` 在 `p1` 的第二点 `v1`
  之前取反面，所以 `p2` 的第二点 `v2` 在外侧当且仅当它在旋转中排在 `v1` 之后。两路对调再用一次，矛盾。
* `faceCycle_parallel_bridges`：`G - S` 的两个不同分支都以 `c a`、`c b` 为附着点（弧全在 `S` 中），
  则不能两个都避开对方与弧通到面圈上的点。

所有者：b 组 J2。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

private lemma bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private lemma bool_ne_not (x : Bool) : x ≠ !x := by
  cases x <;> decide

/-- 链上的点都在 `A` 中时，链首可在 `A` 内走到链上任一点。 -/
lemma reachIn_of_mem_isChain {A : Set V} :
    ∀ (l : List V) (x : V), (x :: l).IsChain P.adj → (∀ z ∈ x :: l, z ∈ A) →
      ∀ z ∈ x :: l, P.ReachIn A x z
  | [], x, _, _, z, hz => by rw [List.mem_singleton.1 hz]; exact P.reachIn_refl A x
  | b :: t, x, hc, hA, z, hz => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hz with rfl | hz
    · exact P.reachIn_refl A _
    · exact Relation.ReflTransGen.head ⟨hc.1, hA x (by simp), hA b (by simp)⟩
        (reachIn_of_mem_isChain t b hc.2 (fun w hw => hA w (List.mem_cons_of_mem _ hw)) z hz)

/-- 半个论证：`p1` 与弧围成的圈。`p2` 的第二点 `v2` 避开 `p1` 与弧能走到面圈上的点时，
在 `c a` 处从 `c (a+1)` 起的旋转中，`v2` 不排在 `v1` 之前。 -/
private lemma theta_half {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {a b : ℕ}
    (hab : a < b) (hbn : b < n) {v1 v2 : V} {L1 : List V}
    (h1 : P.IsPath (P.faceSeq u0 v0 a :: v1 :: (L1 ++ [P.faceSeq u0 v0 b])))
    (h1A : ∀ z ∈ v1 :: L1, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (hv2n : v2 ∉ v1 :: L1) (hv2arc : ∀ t, a ≤ t → t ≤ b → v2 ≠ P.faceSeq u0 v0 t)
    (hadj2 : P.adj (P.faceSeq u0 v0 a) v2) {o : ℕ}
    (hq : P.ReachIn {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} v2
      (P.faceSeq u0 v0 o))
    (hex1 : ∃ m, (P.rot (P.faceSeq u0 v0 a))^[m] (P.faceSeq u0 v0 (a + 1)) = v1)
    (hex2 : ∃ m, (P.rot (P.faceSeq u0 v0 a))^[m] (P.faceSeq u0 v0 (a + 1)) = v2) :
    ¬ Nat.find hex2 < Nat.find hex1 := by
  classical
  intro hlt
  obtain ⟨hadj0, -, -, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ m, P.adj (c m) (c (m + 1)) := P.adj_faceSeq hadj0
  -- 路 `p1` 的游走
  have hch1 := h1.2.1
  have hnd1 := h1.2.2.1
  have hv1 : P.adj (c a) v1 := (List.isChain_cons_cons.1 hch1).1
  have hch1' : (v1 :: (L1 ++ [c b])).IsChain P.adj := (List.isChain_cons_cons.1 hch1).2
  have hlast : (v1 :: (L1 ++ [c b])).getLast (List.cons_ne_nil _ _) = c b := by simp
  let W1 : P.toSG.Walk (c a) (c b) := SimpleGraph.Walk.cons (P.toSG_adj hv1)
    ((P.listWalk v1 (L1 ++ [c b]) hch1').copy rfl hlast)
  have hW1supp : W1.support = c a :: v1 :: (L1 ++ [c b]) := by
    simp only [W1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      P.support_listWalk]
  have hW1 : W1.IsPath := by rw [SimpleGraph.Walk.isPath_def, hW1supp]; exact hnd1
  have hW1e : ∀ y, s(c a, y) ∈ W1.edges ↔ y = v1 := by
    intro y
    simp only [W1, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Sym2.congr_right.1 h
      · exfalso
        have := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h
        rw [P.support_listWalk] at this
        exact (List.nodup_cons.1 hnd1).1 this
    · rintro rfl; exact Or.inl rfl
  -- 弧的游走
  have hba : a + (b - a) = b := by omega
  let WA : P.toSG.Walk (c a) (c b) := (P.seqWalk c hcadj a (b - a)).copy rfl (congrArg c hba)
  have hWA : WA.IsPath := by
    simp only [WA, SimpleGraph.Walk.isPath_copy]
    exact P.isPath_seqWalk c hcadj a (b - a) (fun s t hs ht e => by
      have := hinj (a + s) (a + t) (by omega) (by omega) e; omega)
  have memA : ∀ x, x ∈ WA.support ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ x = c t := by
    intro x
    simp only [WA, SimpleGraph.Walk.support_copy, P.mem_support_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  have edgeA : ∀ e, e ∈ WA.edges ↔ ∃ t, a ≤ t ∧ t < b ∧ e = s(c t, c (t + 1)) := by
    intro e
    simp only [WA, SimpleGraph.Walk.edges_copy, P.mem_edges_seqWalk]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨a + t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      exact ⟨t - a, by omega, by rw [Nat.add_sub_cancel' h1]⟩
  -- 偶度边集（圈 `p1` ∪ 弧）与两侧函数
  let E : V → V → Prop := fun x y => ¬ (s(x, y) ∈ W1.edges ↔ s(x, y) ∈ WA.edges)
  obtain ⟨s, hface, hflip⟩ := P.jordan E
    (fun {x y} h => by simp only [E] at h ⊢; rwa [Sym2.eq_swap (a := y)])
    (fun {x y} h => by
      simp only [E] at h
      by_cases hA : s(x, y) ∈ W1.edges
      · exact W1.adj_of_mem_edges hA
      · have hB : s(x, y) ∈ WA.edges := by
          by_contra hB; exact h (iff_of_false hA hB)
        exact WA.adj_of_mem_edges hB)
    (fun v => by convert P.even_xor W1 WA hW1.isTrail hWA.isTrail v)
  have hσ : ∀ m, s (c m) (c (m + 1)) = s u0 v0 := fun m => side_dartSeq hface hadj0 m
  -- 不在圈上的点没有 `E` 的边
  have hfree : ∀ x, x ∉ v1 :: L1 → (∀ t, a ≤ t → t ≤ b → x ≠ c t) → ∀ y, ¬ E x y := by
    intro x hx1 hxA y hE
    simp only [E] at hE
    by_cases hA : s(x, y) ∈ W1.edges
    · have := W1.fst_mem_support_of_mem_edges hA
      rw [hW1supp] at this
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h
      · exact hxA a le_rfl hab.le h
      · exact hx1 (by rw [h]; exact List.mem_cons_self)
      · exact hx1 (List.mem_cons_of_mem _ h)
      · exact hxA b hab.le le_rfl h
    · have hB : s(x, y) ∈ WA.edges := by
        by_contra hB; exact hE (iff_of_false hA hB)
      obtain ⟨t, h1', h2', e⟩ := (memA x).1 (WA.fst_mem_support_of_mem_edges hB)
      exact hxA t h1' h2' e
  -- `c a` 处的 `E` 边：恰为 `c (a+1)` 与 `v1`
  have hy1 : P.adj (c a) (c (a + 1)) := hcadj a
  have hv1y1 : v1 ≠ c (a + 1) := h1A v1 List.mem_cons_self (a + 1) (by omega) (by omega)
  have hEa : ∀ y, E (c a) y ↔ y = c (a + 1) ∨ y = v1 := by
    intro y
    have hAy : s(c a, y) ∈ WA.edges ↔ y = c (a + 1) := by
      rw [edgeA]
      constructor
      · rintro ⟨t, ht1, ht2, e⟩
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have := hinj a t (by omega) (by omega) e1; subst this; exact e2
        · have := hinj a (t + 1) (by omega) (by omega) e1; omega
      · rintro rfl; exact ⟨a, le_rfl, hab, rfl⟩
    simp only [E, hW1e, hAy]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      exact h ⟨fun h' => absurd h' hc.2, fun h' => absurd h' hc.1⟩
    · rintro (rfl | rfl)
      · intro h; exact hv1y1 (h.2 rfl).symm
      · intro h; exact hv1y1 (h.1 rfl)
  -- 旋转：`c (a+1)` 之后、`v1` 之前的邻点处没有 `E` 边
  have hm1spec : (P.rot (c a))^[Nat.find hex1] (c (a + 1)) = v1 := Nat.find_spec hex1
  have hm2spec : (P.rot (c a))^[Nat.find hex2] (c (a + 1)) = v2 := Nat.find_spec hex2
  have hmid : ∀ m', 0 < m' → m' < Nat.find hex1 →
      ¬ E (c a) ((P.rot (c a))^[m'] (c (a + 1))) := by
    intro m' hpos hlt' hE
    rcases (hEa _).1 hE with h | h
    · have e1 := hm1spec
      rw [show Nat.find hex1 = (Nat.find hex1 - m') + m' by omega, Function.iterate_add_apply,
        h] at e1
      exact Nat.find_min hex1 (show Nat.find hex1 - m' < Nat.find hex1 by omega) e1
    · exact Nat.find_min hex1 hlt' h
  have hv2y1 : v2 ≠ c (a + 1) := hv2arc (a + 1) (by omega) (by omega)
  obtain ⟨m2', hm2'⟩ : ∃ k, Nat.find hex2 = k + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex2) with h | h
    · rw [h] at hm2spec; exact absurd hm2spec.symm hv2y1
    · exact ⟨Nat.find hex2 - 1, by omega⟩
  -- `s (c a) v2` 取外侧的反面
  have hsv2 : s (c a) v2 = !(s u0 v0) := by
    have hy1' : P.adj (c a) (P.rot (c a) (c (a + 1))) := P.rot_adj hy1
    have harc := side_arc hface hflip hy1' m2' (fun m' hm' => by
      have := hmid (m' + 1) (by omega) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e : (P.rot (c a))^[m2'] (P.rot (c a) (c (a + 1))) = v2 := by
      rw [← hm2spec, hm2', Function.iterate_succ_apply]
    rw [e] at harc
    rw [harc, hface (P.adj_symm hy1)]
    have hf := (hflip hy1).2 ((hEa _).2 (Or.inl rfl))
    rw [hσ a] at hf
    exact bool_eq_not_of_ne (Ne.symm hf)
  -- 沿不碰圈的路，`s` 保持外侧的值
  have hv2A : v2 ∈ {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ c t} := ⟨hv2n, hv2arc⟩
  have hoA := P.reachIn_mem_of_mem hq hv2A
  have hgood : ∀ x, P.ReachIn {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ c t} (c o) x →
      ∀ w, P.adj x w → s x w = s u0 v0 := by
    intro x hx
    unfold ReachIn at hx
    induction hx with
    | refl =>
      intro w hw
      rw [side_const hface hflip (hcadj o) hw (fun w' _ => hfree _ hoA.1 hoA.2 w')]
      exact hσ o
    | @tail x' x'' _ hst ih =>
      intro w hw
      obtain ⟨hxy, hx'A, hx''A⟩ := hst
      have e1 : s x'' x' = s u0 v0 := by
        rw [side_symm_of_not hflip hxy (hfree _ hx'A.1 hx'A.2 _)]; exact ih x'' hxy
      rw [side_const hface hflip (P.adj_symm hxy) hw (fun w' _ => hfree _ hx''A.1 hx''A.2 w')]
      exact e1
  have e1 : s v2 (c a) = s u0 v0 := hgood v2 (P.reachIn_symm hq) (c a) (P.adj_symm hadj2)
  have e2 : s (c a) v2 = s v2 (c a) :=
    side_symm_of_not hflip (P.adj_symm hadj2) (hfree _ hv2A.1 hv2A.2 _)
  rw [e2, e1] at hsv2
  exact bool_ne_not _ hsv2

/-- Θ 形：弧 `c a … c b` 上的两条拱 `p1`、`p2`（内部互不相交、不碰弧），不能都从内部避开对方与弧
通到面圈上的点。 -/
theorem faceCycle_theta {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {a b : ℕ}
    (hab : a < b) (hbn : b < n) {v1 v2 : V} {L1 L2 : List V}
    (h1 : P.IsPath (P.faceSeq u0 v0 a :: v1 :: (L1 ++ [P.faceSeq u0 v0 b])))
    (h2 : P.IsPath (P.faceSeq u0 v0 a :: v2 :: (L2 ++ [P.faceSeq u0 v0 b])))
    (h1A : ∀ z ∈ v1 :: L1, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (h2A : ∀ z ∈ v2 :: L2, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t)
    (h12 : ∀ z ∈ v1 :: L1, z ∉ v2 :: L2) {o1 o2 : ℕ}
    (hq1 : ∃ z ∈ v1 :: L1, P.ReachIn
      {z | z ∉ v2 :: L2 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o1))
    (hq2 : ∃ z ∈ v2 :: L2, P.ReachIn
      {z | z ∉ v1 :: L1 ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o2)) :
    False := by
  have hy1 : P.adj (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) := P.adj_faceSeq hC.1 a
  have hv1 : P.adj (P.faceSeq u0 v0 a) v1 := (List.isChain_cons_cons.1 h1.2.1).1
  have hv2 : P.adj (P.faceSeq u0 v0 a) v2 := (List.isChain_cons_cons.1 h2.2.1).1
  have hex1 := P.rot_orbit hy1 hv1
  have hex2 := P.rot_orbit hy1 hv2
  -- 内部的链：从第二点走到内部任一点
  have hreach : ∀ {v : V} {L L' : List V},
      P.IsPath (P.faceSeq u0 v0 a :: v :: (L ++ [P.faceSeq u0 v0 b])) →
      (∀ z ∈ v :: L, ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t) → (∀ z ∈ v :: L, z ∉ L') →
      ∀ {o : ℕ}, (∃ z ∈ v :: L, P.ReachIn
        {z | z ∉ L' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} z (P.faceSeq u0 v0 o)) →
      P.ReachIn {z | z ∉ L' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} v
        (P.faceSeq u0 v0 o) := by
    intro v L L' hp hA hdisj o ⟨z, hz, hr⟩
    have hch : (v :: L).IsChain P.adj := by
      have := (List.isChain_cons_cons.1 hp.2.1).2
      exact this.infix ⟨[], [P.faceSeq u0 v0 b], by simp⟩
    refine P.reachIn_trans (P.reachIn_of_mem_isChain L v hch ?_ z hz) hr
    intro w hw
    exact ⟨hdisj w hw, hA w hw⟩
  have hv2n : v2 ∉ v1 :: L1 := fun h => h12 v2 h List.mem_cons_self
  have hv1n : v1 ∉ v2 :: L2 := h12 v1 List.mem_cons_self
  have r1 := P.theta_half hC hab hbn h1 h1A hv2n (h2A v2 List.mem_cons_self) hv2
    (hreach h2 h2A (fun z hz h => h12 z h hz) hq2) hex1 hex2
  have r2 := P.theta_half hC hab hbn h2 h2A hv1n (h1A v1 List.mem_cons_self) hv1
    (hreach h1 h1A h12 hq1) hex2 hex1
  have hne : Nat.find hex1 ≠ Nat.find hex2 := by
    intro e
    have h' := Nat.find_spec hex1
    rw [e, Nat.find_spec hex2] at h'
    exact hv1n (by rw [← h']; exact List.mem_cons_self)
  omega

/-- 平行分支：`G - S` 的两个不同分支都以 `c a`、`c b`（`a < b < n`）为附着点，弧 `c a … c b` 全在 `S` 中。
则不能两个分支都从各自分支里的一点出发、避开对方分支与弧，走到面圈上的点。 -/
theorem faceCycle_parallel_bridges {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b : ℕ} (hab : a < b) (hbn : b < n)
    (harc : ∀ t, a ≤ t → t ≤ b → P.faceSeq u0 v0 t ∈ S)
    (hua : P.faceSeq u0 v0 a ∈ P.att S u) (hub : P.faceSeq u0 v0 b ∈ P.att S u)
    (hwa : P.faceSeq u0 v0 a ∈ P.att S w) (hwb : P.faceSeq u0 v0 b ∈ P.att S w)
    {du dw : V} (hdu : du ∈ P.comp S u) (hdw : dw ∈ P.comp S w) {o1 o2 : ℕ}
    (hq1 : P.ReachIn {z | z ∉ P.comp S w ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} du
      (P.faceSeq u0 v0 o1))
    (hq2 : P.ReachIn {z | z ∉ P.comp S u ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t} dw
      (P.faceSeq u0 v0 o2)) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hinj := hC.2.2.2
  have hcab : P.faceSeq u0 v0 a ≠ P.faceSeq u0 v0 b := fun e => by
    have := hinj a b (by omega) hbn e; omega
  -- 一个分支给出一条拱
  have arch : ∀ {r : V}, P.faceSeq u0 v0 a ∈ P.att S r → P.faceSeq u0 v0 b ∈ P.att S r →
      ∃ v L, P.IsPath (P.faceSeq u0 v0 a :: v :: (L ++ [P.faceSeq u0 v0 b])) ∧
        ∀ z ∈ v :: L, z ∈ P.comp S r := by
    intro r hra hrb
    obtain ⟨-, x, hx, hxa⟩ := P.mem_att.1 hra
    obtain ⟨-, y, hy, hyb⟩ := P.mem_att.1 hrb
    obtain ⟨L, hL, hLc⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx hy)
      (P.mem_verts_of_mem_comp hx) hx
    have hbL : P.faceSeq u0 v0 b ∉ L := fun h =>
      P.not_mem_of_mem_comp (hLc _ h) (harc b hab.le le_rfl)
    have haL : P.faceSeq u0 v0 a ∉ L ++ [P.faceSeq u0 v0 b] := by
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => P.not_mem_of_mem_comp (hLc _ h) (harc a le_rfl hab.le), hcab⟩
    have hp := (hL.concat hyb hbL).cons (P.adj_symm hxa) haL
    obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 hL.2.1
    exact ⟨x, L', hp.1, hLc⟩
  have hnotarc : ∀ {r z : V}, z ∈ P.comp S r → ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq u0 v0 t := by
    intro r z hz t h1 h2 e
    exact P.not_mem_of_mem_comp hz (by rw [e]; exact harc t h1 h2)
  obtain ⟨v1, L1, hp1, hc1⟩ := arch hua hub
  obtain ⟨v2, L2, hp2, hc2⟩ := arch hwa hwb
  refine P.faceCycle_theta (o1 := o1) (o2 := o2) hC hab hbn hp1 hp2 (fun z hz => hnotarc (hc1 z hz))
    (fun z hz => hnotarc (hc2 z hz))
    (fun z hz hz2 => Finset.disjoint_left.1 hd (hc1 z hz) (hc2 z hz2)) ?_ ?_
  · refine ⟨v1, List.mem_cons_self, P.reachIn_trans ?_ (P.reachIn_mono ?_ hq1)⟩
    · refine P.reachIn_mono ?_ (P.reachIn_of_mem_comp (hc1 v1 List.mem_cons_self) hdu)
      intro z hz
      exact ⟨fun h => Finset.disjoint_left.1 hd hz (hc2 z h), hnotarc hz⟩
    · intro z hz
      exact ⟨fun h => hz.1 (hc2 z h), hz.2⟩
  · refine ⟨v2, List.mem_cons_self, P.reachIn_trans ?_ (P.reachIn_mono ?_ hq2)⟩
    · refine P.reachIn_mono ?_ (P.reachIn_of_mem_comp (hc2 v2 List.mem_cons_self) hdw)
      intro z hz
      exact ⟨fun h => Finset.disjoint_left.1 hd (hc1 z h) hz, hnotarc hz⟩
    · intro z hz
      exact ⟨fun h => hz.1 (hc1 z h), hz.2⟩

end PGraph

end GNW
