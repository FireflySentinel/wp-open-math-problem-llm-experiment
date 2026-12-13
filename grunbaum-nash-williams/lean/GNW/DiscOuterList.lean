module

public import GNW.DiscCycle
public import GNW.PlanarGlue

@[expose] public section

/-!
# 外边界路的辅助引理（二）：路上的相邻三项、换段、可达

供 `GNW.DiscOuter` 使用。

* `Tri Q ω p v n`：`p, v, n` 是 `ω, Q, ω` 中相邻的三项（`v` 是 `Q` 的第 `j` 点，
  `p` 是前一点或 `ω`，`n` 是后一点或 `ω`）。下标用 `getD … ω`。
* `splice Q P i j`：把 `Q` 在第 `i` 点与第 `j` 点之间的部分换成 `P`。
* 可达：首次碰到点集、按可达性限制集合、沿可达传递一个在相邻点间保持的性质。
-/

open Classical

namespace GNW

namespace OuterP

variable {V : Type*}

/-- `p, v, n` 是 `ω, Q, ω` 中相邻的三项。 -/
def Tri (Q : List V) (ω p v n : V) : Prop :=
  ∃ j < Q.length, (ω :: Q).getD j ω = p ∧ Q.getD j ω = v ∧ Q.getD (j + 1) ω = n

/-- 把 `Q` 在第 `i` 点与第 `j` 点之间（不含两端）的部分换成 `P`。 -/
def splice (Q P : List V) (i j : ℕ) : List V := Q.take (i + 1) ++ P ++ Q.drop j

section list

variable {Q P : List V} {ω : V}

private lemma gd {l : List V} {n : ℕ} {d : V} (hn : n < l.length) : l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

private lemma gd_none {l : List V} {n : ℕ} {d : V} (hn : l.length ≤ n) : l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Option.getD_none]

lemma tri_index {j : ℕ} (hj : j < Q.length) :
    Tri Q ω ((ω :: Q).getD j ω) (Q.getD j ω) (Q.getD (j + 1) ω) :=
  ⟨j, hj, rfl, rfl, rfl⟩

lemma getD_mem {j : ℕ} (hj : j < Q.length) : Q.getD j ω ∈ Q := by
  rw [gd hj]; exact List.getElem_mem hj

lemma tri_mem {p v n : V} (h : Tri Q ω p v n) : v ∈ Q := by
  obtain ⟨j, hj, -, rfl, -⟩ := h
  exact getD_mem hj

lemma exists_index_of_mem {v : V} (h : v ∈ Q) : ∃ j < Q.length, Q.getD j ω = v := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, hj, gd hj⟩

lemma index_inj (hQ : Q.Nodup) {j j' : ℕ} (hj : j < Q.length) (hj' : j' < Q.length)
    (h : Q.getD j ω = Q.getD j' ω) : j = j' := by
  rw [gd hj, gd hj'] at h
  exact hQ.getElem_inj_iff.1 h

lemma splice_length {i j : ℕ} (hij : i < j) (hj : j ≤ Q.length) :
    (splice Q P i j).length = i + 1 + P.length + (Q.length - j) := by
  simp only [splice, List.length_append, List.length_take, List.length_drop]
  omega

/-- 新表前段（第 `m ≤ i` 点）与 `Q` 相同。 -/
private lemma splice_getD_le {i j m : ℕ} {d : V} (hm : m ≤ i) (hmQ : m < Q.length) :
    (splice Q P i j).getD m d = Q.getD m d := by
  rw [splice, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

/-- 新表后段：第 `i + 1 + |P| + (m - j)` 点是 `Q` 的第 `m` 点（`m ≥ j`）。 -/
private lemma splice_getD_ge {i j m : ℕ} {d : V} (hi : i < Q.length) (hm : j ≤ m) :
    (splice Q P i j).getD (i + 1 + P.length + (m - j)) d = Q.getD m d := by
  have hL : (Q.take (i + 1) ++ P).length = i + 1 + P.length := by
    simp only [List.length_append, List.length_take]; omega
  have e : i + 1 + P.length + (m - j) = (Q.take (i + 1) ++ P).length + (m - j) := by rw [hL]
  rw [e, splice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_drop,
    Nat.add_sub_of_le hm]

/-- 新表中段：第 `i + 1 + k` 点是 `P` 的第 `k` 点。 -/
private lemma splice_getD_mid {i j k : ℕ} {d : V} (hi : i < Q.length) (hk : k < P.length) :
    (splice Q P i j).getD (i + 1 + k) d = P.getD k d := by
  have hT : (Q.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
  have e : i + 1 + k = (Q.take (i + 1)).length + k := by rw [hT]
  rw [e, splice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

lemma mem_splice {i j : ℕ} {z : V} (h : z ∈ splice Q P i j) : z ∈ Q ∨ z ∈ P := by
  simp only [splice, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (List.mem_of_mem_take h)
  · exact Or.inr h
  · exact Or.inl (List.mem_of_mem_drop h)

lemma mem_splice_of_le {i j l : ℕ} (hl : l ≤ i) (hlQ : l < Q.length) :
    Q.getD l ω ∈ splice Q P i j := by
  rw [gd hlQ]
  have h : Q[l] ∈ Q.take (i + 1) := by
    rw [List.mem_iff_getElem?]
    exact ⟨l, by rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlQ]⟩
  exact List.mem_append_left _ (List.mem_append_left _ h)

lemma mem_splice_of_ge {i j l : ℕ} (hl : j ≤ l) (hlQ : l < Q.length) :
    Q.getD l ω ∈ splice Q P i j := by
  rw [gd hlQ]
  have h : Q[l] ∈ Q.drop j := by
    rw [List.mem_iff_getElem?]
    exact ⟨l - j, by rw [List.getElem?_drop, Nat.add_sub_of_le hl, List.getElem?_eq_getElem hlQ]⟩
  exact List.mem_append_right _ h

lemma mem_splice_of_mem {i j : ℕ} {z : V} (hz : z ∈ P) : z ∈ splice Q P i j :=
  List.mem_append_left _ (List.mem_append_right _ hz)

/-- 被换掉的点不在新路上。 -/
lemma not_mem_splice (hQ : Q.Nodup) (hP : ∀ z ∈ P, z ∉ Q) {i j l : ℕ} (hl1 : i < l)
    (hl2 : l < j) (hj : j < Q.length) : Q.getD l ω ∉ splice Q P i j := by
  have hlQ : l < Q.length := by omega
  rw [gd hlQ]
  intro hmem
  simp only [splice, List.mem_append] at hmem
  rcases hmem with (h1 | h1) | h1
  · obtain ⟨m, hm, he⟩ := List.getElem_of_mem h1
    rw [List.getElem_take] at he
    have := hQ.getElem_inj_iff.1 he
    simp only [List.length_take] at hm
    omega
  · exact hP _ h1 (List.getElem_mem _)
  · obtain ⟨m, hm, he⟩ := List.getElem_of_mem h1
    rw [List.getElem_drop] at he
    have := hQ.getElem_inj_iff.1 he
    omega

lemma splice_tri_lt {i j l : ℕ} (hij : i < j) (hj : j < Q.length) (hl : l < i) :
    Tri (splice Q P i j) ω ((ω :: Q).getD l ω) (Q.getD l ω) (Q.getD (l + 1) ω) := by
  refine ⟨l, by rw [splice_length hij hj.le]; omega, ?_, splice_getD_le (by omega) (by omega),
    splice_getD_le (by omega) (by omega)⟩
  cases l with
  | zero => rw [List.getD_cons_zero, List.getD_cons_zero]
  | succ l =>
    rw [List.getD_cons_succ, List.getD_cons_succ, splice_getD_le (by omega) (by omega)]

lemma splice_tri_gt {i j l : ℕ} (hij : i < j) (hj : j < Q.length) (hl : j < l)
    (hlQ : l < Q.length) :
    Tri (splice Q P i j) ω ((ω :: Q).getD l ω) (Q.getD l ω) (Q.getD (l + 1) ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i + 1 + P.length + (l - j), by rw [splice_length hij hj.le]; omega, ?_,
    splice_getD_ge hi hl.le, ?_⟩
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have e : i + 1 + P.length + (l' + 1 - j) = (i + 1 + P.length + (l' - j)) + 1 := by omega
    rw [e, List.getD_cons_succ, List.getD_cons_succ, splice_getD_ge hi (by omega)]
  · have e : i + 1 + P.length + (l - j) + 1 = i + 1 + P.length + (l + 1 - j) := by omega
    rw [e, splice_getD_ge hi (by omega)]

lemma splice_tri_i {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    Tri (splice Q P i j) ω ((ω :: Q).getD i ω) (Q.getD i ω) ((P ++ [Q.getD j ω]).getD 0 ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i, by rw [splice_length hij hj.le]; omega, ?_, splice_getD_le le_rfl hi, ?_⟩
  · cases i with
    | zero => rw [List.getD_cons_zero, List.getD_cons_zero]
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, splice_getD_le (by omega) (by omega)]
  · cases P with
    | nil =>
      have h := splice_getD_ge (P := []) (j := j) (m := j) (d := ω) hi le_rfl
      rw [List.length_nil, Nat.sub_self, Nat.add_zero, Nat.add_zero] at h
      rw [h, List.nil_append, List.getD_cons_zero]
    | cons p P =>
      have h := splice_getD_mid (P := p :: P) (j := j) (k := 0) (d := ω) hi
        (by simp only [List.length_cons]; omega)
      rw [Nat.add_zero] at h
      rw [h, List.cons_append, List.getD_cons_zero, List.getD_cons_zero]

lemma splice_tri_j {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    Tri (splice Q P i j) ω (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) (Q.getD j ω)
      (Q.getD (j + 1) ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i + 1 + P.length + (j - j), by rw [splice_length hij hj.le]; omega, ?_,
    splice_getD_ge hi le_rfl, ?_⟩
  · have e : i + 1 + P.length + (j - j) = (i + P.length) + 1 := by omega
    rw [e, List.getD_cons_succ]
    obtain rfl | ⟨P', p, rfl⟩ : P = [] ∨ ∃ P' p, P = P' ++ [p] := by
      rcases List.eq_nil_or_concat P with h | ⟨P', p, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨P', p, by rw [h, List.concat_eq_append]⟩
    · rw [List.length_nil, Nat.add_zero, splice_getD_le le_rfl hi, List.getLast_singleton]
    · have h := splice_getD_mid (P := P' ++ [p]) (j := j) (k := P'.length) (d := ω) hi
        (by simp only [List.length_append, List.length_singleton]; omega)
      have e2 : i + (P' ++ [p]).length = i + 1 + P'.length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [e2, h]
      show _ = ((Q.getD i ω :: P') ++ [p]).getLast (by simp)
      rw [List.getLast_concat]
      all_goals simp
  · have e : i + 1 + P.length + (j - j) + 1 = i + 1 + P.length + (j + 1 - j) := by omega
    rw [e, splice_getD_ge hi (by omega)]

end list

section graph

variable (G : PGraph V) {Q P : List V} {ω a b : V}

lemma getD_zero_of_pathFT (hQ : G.IsPathFT Q a b) : Q.getD 0 ω = a := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hQ.2.1
  exact List.getD_cons_zero

lemma getD_last_of_pathFT (hQ : G.IsPathFT Q a b) : Q.getD (Q.length - 1) ω = b := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hQ.2.2, Option.getD_some]

lemma adj_getD_succ (hQ : G.IsPath Q) {l : ℕ} (hl : l + 1 < Q.length) :
    G.adj (Q.getD l ω) (Q.getD (l + 1) ω) := by
  rw [gd (by omega), gd hl]
  exact List.isChain_iff_getElem.1 hQ.2.1 l hl

/-- 相邻三项的基本性质。 -/
lemma tri_props (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) {p v n : V} (h : Tri Q ω p v n) :
    G.adj v p ∧ G.adj v n ∧ p ≠ n ∧ v ≠ ω ∧ (p = ω ∨ p ∈ Q) ∧ (n = ω ∨ n ∈ Q) := by
  obtain ⟨j, hj, rfl, rfl, rfl⟩ := h
  have h2 := hQ.two_le_length hab
  have hv : Q.getD j ω ∈ Q := getD_mem hj
  have hvω : Q.getD j ω ≠ ω := fun e => hQω (e ▸ hv)
  have hp : G.adj (Q.getD j ω) ((ω :: Q).getD j ω) ∧
      ((ω :: Q).getD j ω = ω ∨ (ω :: Q).getD j ω ∈ Q) := by
    cases j with
    | zero =>
      rw [List.getD_cons_zero, getD_zero_of_pathFT G hQ]
      exact ⟨G.adj_symm hωa, Or.inl rfl⟩
    | succ j =>
      rw [List.getD_cons_succ]
      exact ⟨G.adj_symm (adj_getD_succ G hQ.1 hj), Or.inr (getD_mem (by omega))⟩
  have hn : G.adj (Q.getD j ω) (Q.getD (j + 1) ω) ∧
      (Q.getD (j + 1) ω = ω ∨ Q.getD (j + 1) ω ∈ Q) := by
    by_cases hj1 : j + 1 < Q.length
    · exact ⟨adj_getD_succ G hQ.1 hj1, Or.inr (getD_mem hj1)⟩
    · have e : j = Q.length - 1 := by omega
      rw [gd_none (l := Q) (n := j + 1) (by omega)]
      refine ⟨?_, Or.inl rfl⟩
      rw [e, getD_last_of_pathFT G hQ]
      exact G.adj_symm hωb
  refine ⟨hp.1, hn.1, ?_, hvω, hp.2, hn.2⟩
  cases j with
  | zero =>
    rw [List.getD_cons_zero]
    intro e
    exact hQω (by rw [e]; exact getD_mem (by omega))
  | succ j =>
    rw [List.getD_cons_succ]
    intro e
    by_cases hj1 : j + 1 + 1 < Q.length
    · have := index_inj hQ.1.nodup (by omega) hj1 e
      omega
    · rw [gd_none (l := Q) (n := j + 1 + 1) (by omega)] at e
      exact hQω (by rw [← e]; exact getD_mem (by omega))

/-- 换段后仍是从 `a` 到 `b` 的简单路。 -/
lemma splice_isPathFT (hQ : G.IsPathFT Q a b) {i j : ℕ} (hij : i < j) (hj : j < Q.length)
    (hP : ∀ z ∈ P, z ∈ G.verts ∧ z ∉ Q) (hPnd : P.Nodup)
    (hch : ((Q.getD i ω) :: (P ++ [Q.getD j ω])).IsChain G.adj) :
    G.IsPathFT (splice Q P i j) a b := by
  have hi : i < Q.length := by omega
  have hQnd := hQ.1.nodup
  have htake : Q.take (i + 1) = Q.take i ++ [Q.getD i ω] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, gd hi]; rfl
  have hdrop : Q.drop j = Q.getD j ω :: Q.drop (j + 1) := by
    rw [gd hj]; exact List.drop_eq_getElem_cons hj
  have hsub : List.Sublist (Q.take (i + 1) ++ Q.drop j) Q := by
    have h1 : List.Sublist (Q.drop j) (Q.drop (i + 1)) := by
      have e : Q.drop j = (Q.drop (i + 1)).drop (j - (i + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [e]; exact List.drop_sublist _ _
    have h2 := h1.append_left (Q.take (i + 1))
    rwa [List.take_append_drop] at h2
  have hTD := hQnd.sublist hsub
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [splice_length hij hj.le, List.length_nil] at this
    omega
  · have e : splice Q P i j =
        Q.take i ++ [Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1)) := by
      rw [splice, htake, hdrop]; simp
    have c1 : (Q.take i ++ [Q.getD i ω]).IsChain G.adj := by
      rw [← htake]; exact hQ.1.isChain.infix (List.take_prefix _ _).isInfix
    have c3 : ((Q.getD i ω :: P) ++ [Q.getD j ω]).IsChain G.adj := by
      rw [List.cons_append]; exact hch
    have c4 : ([Q.getD j ω] ++ Q.drop (j + 1)).IsChain G.adj := by
      rw [List.singleton_append, ← hdrop]
      exact hQ.1.isChain.infix (List.drop_suffix _ _).isInfix
    have e2 : [Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1)) =
        (Q.getD i ω :: P) ++ [Q.getD j ω] ++ Q.drop (j + 1) := by simp
    have c2 : ([Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1))).IsChain G.adj := by
      rw [e2]; exact c3.append_overlap c4 (List.cons_ne_nil _ _)
    rw [e]; exact c1.append_overlap c2 (List.cons_ne_nil _ _)
  · obtain ⟨hT, hD, hTDd⟩ := List.nodup_append.1 hTD
    rw [splice, List.nodup_append, List.nodup_append]
    refine ⟨⟨hT, hPnd, ?_⟩, hD, ?_⟩
    · intro x hx y hy e
      subst e
      exact (hP x hy).2 (List.mem_of_mem_take hx)
    · intro x hx y hy e
      subst e
      rcases List.mem_append.1 hx with hx | hx
      · exact hTDd x hx x hy rfl
      · exact (hP x hx).2 (List.mem_of_mem_drop hy)
  · intro z hz
    rcases mem_splice hz with hz | hz
    · exact hQ.mem_verts hz
    · exact (hP z hz).1
  · simp [splice, List.head?_take, hQ.2.1]
  · simp [splice, List.getLast?_drop, hQ.2.2, Nat.not_le.2 hj]

/-- 首次碰到 `B`：从 `x ∉ B` 出发在 `A` 中可达 `y`，则要么全程避开 `B`，
要么先避开 `B` 走到某点 `z`，再经一条边进入 `B ∩ A`。 -/
lemma reachIn_firstHit {A B : Set V} {x y : V} (h : G.ReachIn A x y) (hx : x ∉ B) :
    G.ReachIn {z | z ∈ A ∧ z ∉ B} x y ∨
      ∃ z w, G.ReachIn {z | z ∈ A ∧ z ∉ B} x z ∧ z ∉ B ∧ G.adj z w ∧ w ∈ A ∧ w ∈ B := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    rcases ih with ih | ih
    · have hc : c ∉ B := by
        by_cases hxc : x = c
        · exact hxc ▸ hx
        · exact (show c ∈ A ∧ c ∉ B from (G.reachIn_mem_right ih hxc).1).2
      by_cases hd : d ∈ B
      · exact Or.inr ⟨c, d, ih, hc, hcd.1, hcd.2.2, hd⟩
      · exact Or.inl (Relation.ReflTransGen.tail ih ⟨hcd.1, ⟨hcd.2.1, hc⟩, ⟨hcd.2.2, hd⟩⟩)
    · exact Or.inr ih

set_option linter.unusedVariables false in
/-- 沿途的点都在 `B` 中时，`A` 中的可达也是 `B` 中的可达。 -/
lemma reachIn_restrict {A B : Set V} {x y : V} (h : G.ReachIn A x y) (hx : x ∈ B)
    (hB : ∀ z ∈ A, G.ReachIn A x z → z ∈ B) : G.ReachIn B x y := by
  unfold PGraph.ReachIn at h hB ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hxc hcd ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨hcd.1, hB c hcd.2.1 hxc, hB d hcd.2.2 (Relation.ReflTransGen.tail hxc hcd)⟩

/-- 在 `A` 中相邻两点间保持的性质沿 `A` 中的可达保持。 -/
lemma iff_of_reachIn {A : Set V} (s : V → Prop)
    (hs : ∀ u w, G.adj u w → u ∈ A → w ∈ A → (s u ↔ s w)) {x y : V} (h : G.ReachIn A x y) :
    s x ↔ s y := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Iff.rfl
  | @tail c d _ hcd ih => exact ih.trans (hs c d hcd.1 hcd.2.1 hcd.2.2)

end graph

end OuterP

end GNW
