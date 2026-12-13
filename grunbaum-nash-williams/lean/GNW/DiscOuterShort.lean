module

public import GNW.DiscOuterSides

@[expose] public section

/-!
# 外边界路的辅助引理（四）：抄近路使内部严格变小

\`Q\` 是从 \`a\` 到 \`b\` 的简单路，\`s\` 是圈 \`ω + Q\` 的侧函数。把 \`Q\` 在第 \`i\`、第 \`j\` 点之间的部分
换成 \`P\`（\`P\` 的点都在朝面一侧的内部），新路 \`Q'\` 的侧函数为 \`s'\`。若在第 \`i\` 点或第 \`j\` 点处
新接上的邻点在朝面的那段弧中（\`P\` 非空时两处都自动成立），则
\`2 · |inSet Q'| + |Q'| < 2 · |inSet Q| + |Q|\`。

证明要点：被换掉的 \`Q\` 的内段落在 \`Q'\` 的 \`s'\` 一侧（从有弧条件的一端看，再沿这段传递）；
两端点处 \`Q'\` 朝面的弧含于 \`Q\` 朝面的弧（缺弧条件的一端用前一句排除反向情形）；
于是 \`inSet Q' ⊆ inSet Q \\ P\`：对 \`inSet Q'\` 中的点，沿 \`Free\` 给出的路首次碰到 \`Q ∪ P\` 处比较两侧。
-/

open Classical

namespace GNW

namespace OuterP

variable {V : Type*} {G : PGraph V} {ω a b : V}

/-- 沿 \`Q\` 的一段传递一个在相邻两点间保持的性质。 -/
private lemma shortcut_seg {Q : List V} {t : V → Prop} {i j : ℕ}
    (hstep : ∀ l, i < l → l + 1 < j → (t (Q.getD l ω) ↔ t (Q.getD (l + 1) ω))) :
    ∀ l, i < l → l < j → (t (Q.getD l ω) ↔ t (Q.getD (i + 1) ω)) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ m ih =>
    intro h1 h2
    rcases Nat.lt_or_ge i m with hm | hm
    · exact (hstep m hm h2).symm.trans (ih hm (by omega))
    · have hmi : m = i := by omega
      subst hmi
      exact Iff.rfl

/-- **抄近路**。 -/
theorem shortcut (hfree : Free G ω) (hrot : G.rot ω a = b) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) {Q P : List V} {i j : ℕ} {s s' : V → Prop}
    (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hs : IsSide G ω a b Q s)
    (hij : i < j) (hj : j < Q.length)
    (hQ' : G.IsPathFT (splice Q P i j) a b) (hQ'ω : ω ∉ splice Q P i j)
    (hs' : IsSide G ω a b (splice Q P i j) s')
    (hP : ∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z) (hPnd : P.Nodup)
    (hne : P ≠ [] ∨ i + 2 ≤ j)
    (harc : G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
        ((P ++ [Q.getD j ω]).getD 0 ω) ∨
      G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
        (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))) :
    2 * (inSet G ω (splice Q P i j) s').card + (splice Q P i j).length <
      2 * (inSet G ω Q s).card + Q.length := by
  have hnd : Q.Nodup := hQ.1.2.2.1
  have hPQ : ∀ z ∈ P, z ∉ Q := fun z hz => (hP z hz).2.2.1
  have hi : i < Q.length := by omega
  have hqω : ∀ l, l < Q.length → Q.getD l ω ≠ ω := by
    intro l hl h
    have hm := getD_mem (ω := ω) hl
    rw [h] at hm
    exact hQω hm
  have hin : ∀ l, i < l → l < j → Q.getD l ω ∉ splice Q P i j :=
    fun l h1 h2 => not_mem_splice hnd hPQ h1 h2 hj
  have hpvj : (ω :: Q).getD j ω = Q.getD (j - 1) ω := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp
  -- 相邻三项的性质
  have ti := tri_props G hQ hQω hωa hωb hab (tri_index (ω := ω) hi)
  have tj := tri_props G hQ hQω hωa hωb hab (tri_index (ω := ω) hj)
  have ti' := tri_props G hQ' hQ'ω hωa hωb hab (splice_tri_i (P := P) (ω := ω) hij hj)
  have tj' := tri_props G hQ' hQ'ω hωa hωb hab (splice_tri_j (P := P) (ω := ω) hij hj)
  -- 第 1 步：被换掉的内段在 s' 一侧
  have step1 : i + 2 ≤ j → ∀ l, i < l → l < j → s' (Q.getD l ω) := by
    intro hij2
    have hseg := shortcut_seg (Q := Q) (ω := ω) (t := s') (i := i) (j := j) (fun l h1 h2 =>
      hs'.adj_iff _ _ (adj_getD_succ G hQ.1 (by omega)) (hin l h1 (by omega))
        (hqω l (by omega)) (hin (l + 1) (by omega) h2) (hqω (l + 1) (by omega)))
    have hseed : s' (Q.getD (i + 1) ω) := by
      rcases harc with h | h
      · have h' := inArc_rotl ti.2.1 ti.1 (Ne.symm ti.2.2.1) h
        exact (hs'.arc _ _ _ (splice_tri_i hij hj) _ ti.2.1 (hin (i + 1) (by omega) (by omega))
          (hqω (i + 1) (by omega))).1 h'
      · have h' := inArc_rotr tj.2.1 tj.1 (Ne.symm tj.2.2.1) h
        have hpQ' : (ω :: Q).getD j ω ∉ splice Q P i j := by
          rw [hpvj]; exact hin (j - 1) (by omega) (by omega)
        have hpω : (ω :: Q).getD j ω ≠ ω := by
          rw [hpvj]; exact hqω (j - 1) (by omega)
        have := (hs'.arc _ _ _ (splice_tri_j hij hj) _ tj.1 hpQ' hpω).1 h'
        rw [hpvj] at this
        exact (hseg (j - 1) (by omega) (by omega)).1 this
    intro l h1 h2
    exact (hseg l h1 h2).2 hseed
  -- P 非空时两端的弧条件都成立
  have hki_mem : P ≠ [] → (P ++ [Q.getD j ω]).getD 0 ω ∈ P := by
    intro hPne
    obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil hPne
    simp
  have hkj_mem : P ≠ [] → ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) ∈ P := by
    intro hPne
    rw [List.getLast_cons hPne]
    exact List.getLast_mem _
  have harc_i : P ≠ [] → G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
      ((P ++ [Q.getD j ω]).getD 0 ω) := by
    intro hPne
    have hk := hP _ (hki_mem hPne)
    exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hi) ti'.2.1 hk.2.2.1 hk.2.1 hk.2.2.2
  have harc_j : P ≠ [] → G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
      (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) := by
    intro hPne
    have hk := hP _ (hkj_mem hPne)
    exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hj) tj'.1 hk.2.2.1 hk.2.1 hk.2.2.2
  -- 第 2 步：端点处 Q' 朝面的弧含于 Q 朝面的弧
  have step2i : ∀ w, G.InArc (Q.getD i ω) ((P ++ [Q.getD j ω]).getD 0 ω) ((ω :: Q).getD i ω) w →
      G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω) w := by
    intro w hw
    by_cases hk : G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
        ((P ++ [Q.getD j ω]).getD 0 ω)
    · exact inArc_sub_right ti.2.1 ti.1 (Ne.symm ti.2.2.1) hk hw
    · exfalso
      have hP0 : P = [] := by
        by_contra hPne
        exact hk (harc_i hPne)
      have hij2 : i + 2 ≤ j := by
        rcases hne with h | h
        · exact absurd hP0 h
        · exact h
      have hki : (P ++ [Q.getD j ω]).getD 0 ω = Q.getD j ω := by
        subst hP0; simp
      have hwy : (P ++ [Q.getD j ω]).getD 0 ω ≠ Q.getD (i + 1) ω := by
        rw [hki]
        intro h
        have := index_inj hnd hj (by omega) h
        omega
      rcases inArc_dich ti.1 ti.2.1 ti'.2.1 ti.2.2.1 (Ne.symm ti'.2.2.1) hwy with h1 | h1
      · have h2 := inArc_rotr ti.1 ti.2.1 ti.2.2.1 h1
        have h3 := (hs'.arc _ _ _ (splice_tri_i hij hj) _ ti.2.1 (hin (i + 1) (by omega)
          (by omega)) (hqω (i + 1) (by omega))).2 h2
        exact h3 (step1 hij2 (i + 1) (by omega) (by omega))
      · exact hk h1
  have step2j : ∀ w, G.InArc (Q.getD j ω) (Q.getD (j + 1) ω)
      (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) w →
      G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω) w := by
    intro w hw
    by_cases hk : G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
        (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))
    · exact inArc_sub_left tj.2.1 tj.1 (Ne.symm tj.2.2.1) hk hw
    · exfalso
      have hP0 : P = [] := by
        by_contra hPne
        exact hk (harc_j hPne)
      have hij2 : i + 2 ≤ j := by
        rcases hne with h | h
        · exact absurd hP0 h
        · exact h
      have hkj : ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) = Q.getD i ω := by
        subst hP0; simp
      have hwx : ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) ≠ (ω :: Q).getD j ω := by
        rw [hkj, hpvj]
        intro h
        have := index_inj hnd hi (by omega) h
        omega
      rcases inArc_dich tj.1 tj.2.1 tj'.1 tj.2.2.1 hwx tj'.2.2.1 with h1 | h1
      · have h2 := inArc_rotl tj.1 tj.2.1 tj.2.2.1 h1
        have hpQ' : (ω :: Q).getD j ω ∉ splice Q P i j := by
          rw [hpvj]; exact hin (j - 1) (by omega) (by omega)
        have hpω : (ω :: Q).getD j ω ≠ ω := by
          rw [hpvj]; exact hqω (j - 1) (by omega)
        have h3 := (hs'.arc _ _ _ (splice_tri_j hij hj) _ tj.1 hpQ' hpω).2 h2
        rw [hpvj] at h3
        exact h3 (step1 hij2 (j - 1) (by omega) (by omega))
      · exact hk h1
  -- 第 3 步：inSet Q' s' ⊆ inSet Q s，且与 P 不交
  have ha' : a ∈ splice Q P i j := List.mem_of_mem_head? hQ'.2.1
  have hb' : b ∈ splice Q P i j := List.mem_of_getLast? hQ'.2.2
  have step3 : ∀ x ∈ inSet G ω (splice Q P i j) s', x ∈ inSet G ω Q s ∧ x ∉ P := by
    intro x hx
    rw [mem_inSet] at hx
    obtain ⟨hxv, hxω, hxQ', hxs'⟩ := hx
    have hxP : x ∉ P := fun h => hxQ' (mem_splice_of_mem h)
    have hxQ : x ∉ Q := by
      intro h
      obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) h
      rcases Nat.lt_or_ge i l with h1 | h1
      · rcases Nat.lt_or_ge l j with h2 | h2
        · exact hxs' (step1 (by omega) l h1 h2)
        · exact hxQ' (mem_splice_of_ge h2 hl)
      · exact hxQ' (mem_splice_of_le h1 hl)
    refine ⟨(mem_inSet G ω).2 ⟨hxv, hxω, hxQ, ?_⟩, hxP⟩
    intro hsx
    obtain ⟨w, hωw, hwx⟩ := hfree x hxv hxω
    have hxw := G.reachIn_symm hwx
    have hxB : x ∉ {z | z ∈ Q ∨ z ∈ P} := fun h => h.elim hxQ hxP
    have hA'Q : ∀ z ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}},
        z ∉ Q ∧ z ≠ ω := by
      intro z hz
      exact ⟨fun h => hz.2 (Or.inl h), hz.1.2⟩
    have hA'Q' : ∀ z ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}},
        z ∉ splice Q P i j ∧ z ≠ ω := by
      intro z hz
      refine ⟨fun h => hz.2 (mem_splice h), hz.1.2⟩
    have hxA' : x ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}} :=
      ⟨⟨hxv, hxω⟩, hxB⟩
    rcases reachIn_firstHit G hxw hxB with h | ⟨y, z, hxy, hyB, hyz, hzA, hzB⟩
    · have hwA' := G.reachIn_mem_of_mem h hxA'
      have hws' := hs'.omega_nbr hωa hωb hab hrot ha' hb' hωw (hA'Q' w hwA').1
      exact hxs' ((hs'.iff_of_reachIn hA'Q' h).2 hws')
    · have hyA' := G.reachIn_mem_of_mem hxy hxA'
      have hsy : s y := (hs.iff_of_reachIn hA'Q hxy).1 hsx
      have hns'y : ¬ s' y := fun h => hxs' ((hs'.iff_of_reachIn hA'Q' hxy).2 h)
      have hyQ : y ∉ Q := (hA'Q y hyA').1
      have hyω : y ≠ ω := (hA'Q y hyA').2
      have hyQ' : y ∉ splice Q P i j := (hA'Q' y hyA').1
      have hcmp : ∀ l (p' n' : V), l < Q.length → Tri (splice Q P i j) ω p' (Q.getD l ω) n' →
          G.adj (Q.getD l ω) y →
          (∀ w, G.InArc (Q.getD l ω) n' p' w →
            G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w) → ¬ s y :=
        fun l p' n' hl ht hadj hsub =>
          (hs.arc _ _ _ (tri_index hl) y hadj hyQ hyω).2
            (hsub y (hs'.inArc_of_not hQ' hQ'ω hωa hωb hab ht hadj hyQ' hyω hns'y))
      rcases hzB with hzQ | hzP
      · obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
        have hadj : G.adj (Q.getD l ω) y := G.adj_symm hyz
        rcases lt_trichotomy l i with h1 | h1 | h1
        · exact hcmp l _ _ hl (splice_tri_lt hij hj h1) hadj (fun _ h => h) hsy
        · subst h1
          exact hcmp l _ _ hl (splice_tri_i hij hj) hadj step2i hsy
        · rcases lt_trichotomy l j with h2 | h2 | h2
          · have hzQ' := not_mem_splice (ω := ω) hnd hPQ h1 h2 hj
            have hiff := hs'.adj_iff y _ hyz hyQ' hyω hzQ' hzA.2
            exact hns'y (hiff.2 (step1 (by omega) l h1 h2))
          · subst h2
            exact hcmp l _ _ hl (splice_tri_j hij hj) hadj step2j hsy
          · exact hcmp l _ _ hl (splice_tri_gt hij hj h2 hl) hadj (fun _ h => h) hsy
      · have hz := hP z hzP
        exact hz.2.2.2 ((hs.adj_iff y z hyz hyQ hyω hz.2.2.1 hz.2.1).1 hsy)
  -- 第 4 步：计数
  have hsub : inSet G ω (splice Q P i j) s' ⊆ inSet G ω Q s \ P.toFinset := by
    intro x hx
    obtain ⟨h1, h2⟩ := step3 x hx
    exact Finset.mem_sdiff.2 ⟨h1, by simpa using h2⟩
  have hPsub : P.toFinset ⊆ inSet G ω Q s := by
    intro z hz
    rw [List.mem_toFinset] at hz
    exact (mem_inSet G ω).2 (hP z hz)
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hPsub, List.toFinset_card_of_nodup hPnd] at hc1
  have hc2 := Finset.card_le_card hPsub
  rw [List.toFinset_card_of_nodup hPnd] at hc2
  rw [splice_length hij hj.le]
  have hpos : 0 < P.length ∨ i + 2 ≤ j := by
    rcases hne with h | h
    · exact Or.inl (List.length_pos_iff.2 h)
    · exact Or.inr h
  omega

end OuterP

end GNW
