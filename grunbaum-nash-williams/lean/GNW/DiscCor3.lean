module

public import GNW.DiscL2Top
public import GNW.DiscExtendBasic

@[expose] public section

/-!
# 推论 3（PROOF.md 2.4）

无略过点的强形式 `Cor3S V K s e`：平行列 `p_1, …, p_K, q_K, …, q_1` 中第 `s` 到第 `e` 对改成折返，
两套见证在段外相同，则新配对有 Tutte 接线，控制最外段（`q_1, p_1` 之间，第 `2K-1` 段）与最内段
（`p_K, q_K` 之间，第 `K-1` 段），且没有遗漏分支同时露在这两段上。

归纳：`s ≥ 2` 时剥去最外一对（旋转一位后用 `outerPath`，两套见证都限制到旧盘），对旧盘归纳，
用 2.2 加回，最内段由 `ExtData.ctrl_far` 保持（隔开的理由是旧盘中没有共同露出，`sep_of_noCommon`）；
`s = 1`、`e < K` 时旋转 `K` 位把内外对调；`s = 1`、`e = K` 就是引理 2。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-! ## 一般工具 -/

/-- 两段上没有共同露出的遗漏分支。 -/
def NoCommon {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (a b : Fin n) : Prop :=
  ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg a) →
    (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg b) → False

section relabel

variable {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i))

lemma Linkage.relabel_noCommon (a b : Fin n) :
    NoCommon (L.relabel hΓ hω e ht hP) a b ↔ NoCommon L (e a) (e b) := by
  unfold NoCommon
  rw [L.relabel_S hΓ hω e ht hP, seg_relabel hΓ hω e ht, seg_relabel hΓ hω e ht, hΓ]

end relabel

/-- 同一盘上配对的 `π` 相同时，接线照搬。 -/
noncomputable def Linkage.congrP {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : D.Linkage P' :=
  L.relabel rfl rfl (Equiv.refl _) (fun _ => rfl) (fun i => by simpa using h i)

lemma Linkage.congrP_path {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (i : Fin n) : (L.congrP h).path i = L.path i := rfl

lemma Linkage.congrP_S {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : (L.congrP h).S = L.S :=
  L.relabel_S rfl rfl (Equiv.refl _) (fun _ => rfl) _

lemma Linkage.congrP_isTutte {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : (L.congrP h).IsTutte ↔ L.IsTutte :=
  L.relabel_isTutte rfl rfl (Equiv.refl _) (fun _ => rfl) _

lemma Linkage.congrP_ctrl {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (c : Fin n) : (L.congrP h).Ctrl c ↔ L.Ctrl c :=
  L.relabel_ctrl rfl rfl (Equiv.refl _) (fun _ => rfl) _ c

lemma Linkage.congrP_noCommon {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (a b : Fin n) : NoCommon (L.congrP h) a b ↔ NoCommon L a b :=
  L.relabel_noCommon rfl rfl (Equiv.refl _) (fun _ => rfl) _ a b

/-- 一条接线路把它两端之间的段与其余段隔开，所以没有共同露出。 -/
lemma noCommon_of_path {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (i : Fin n)
    {a c : Fin n} (hac : a < c) (hpath : D.Γ.IsPathFT (L.path i) (D.t a) (D.t c))
    {j j' : Fin n} (hj : a ≤ j ∧ j < c) (hj' : c ≤ j' ∨ j' < a) : NoCommon L j j' := by
  intro u hu ⟨w, hw, hwj⟩ ⟨w', hw', hwj'⟩
  have hwS := D.Γ.not_mem_of_mem_comp hw
  have hw'S := D.Γ.not_mem_of_mem_comp hw'
  have hnot : ∀ z, z ∉ L.S → z ∉ L.path i := fun z hz hzi =>
    hz (Finset.mem_insert_of_mem (L.mem_sel_of_mem hzi))
  refine seg_separate D hac hpath (L.avoid i) hj hj' hwj hwj' (hnot w hwS) (hnot w' hw'S) ?_
  have hr := D.Γ.reachIn_of_mem_comp hw hw'
  refine PGraph.reachIn_mono _ ?_ hr
  intro z hz
  have hzS := D.Γ.not_mem_of_mem_comp hz
  refine ⟨D.Γ.mem_verts_of_mem_comp hz, fun h => hzS ?_, hnot z hzS⟩
  rw [h]; exact Finset.mem_insert_self _ _

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 在第一次满足 `p` 的位置切开。 -/
lemma c3_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := c3_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy

/-- 沿链传递的性质。 -/
lemma c3_chain_prop (G : PGraph V) (p q : V → Prop)
    (hstep : ∀ a b, p a → q a → q b → G.adj a b → p b) :
    ∀ (l : List V) (x : V), (x :: l).IsChain G.adj → p x → (∀ z ∈ x :: l, q z) →
      ∀ z ∈ x :: l, p z
  | [], x, _, hx, _, z, hz => by
    rw [List.mem_singleton.1 hz]; exact hx
  | b :: t, x, hc, hx, hq, z, hz => by
    rw [List.isChain_cons_cons] at hc
    have hb : p b := hstep x b hx (hq x (by simp)) (hq b (by simp)) hc.1
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact c3_chain_prop G p q hstep t b hc.2 hb (fun w hw => hq w (List.mem_cons_of_mem _ hw)) z hz

/-- `ExtData.ctrl_far` 所需的隔开：旧盘中朝 `Q` 一段与第 `c` 段没有共同露出，且有一条旧盘中的路
（例如直连见证）跨过第 `c` 段，则第 `c` 段上未选的点不能绕开旧路走到 `Q`。 -/
lemma sep_of_noCommon {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π') (c : Fin m)
    (hc : (c : ℕ) + 1 < m) (hNC : NoCommon P' ⟨m - 1, by have := E.hm; omega⟩ c)
    {a b : Fin m} (hac : a ≤ c) (hcb : c < b) {R : List V}
    (hR : E.old.Γ.IsPathFT R (E.old.t a) (E.old.t b)) (hRω : E.D.ω ∉ R) :
    ∀ x ∈ E.D.seg (Fin.castLE (by omega) c), x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨m, by omega⟩) := by
  intro x hx hxs hr
  have hR' : E.D.Γ.IsPathFT R (E.D.t (Fin.castLE (by omega) a)) (E.D.t (Fin.castLE (by omega) b)) :=
    PGraph.IsPathFT.of_restrict hR
  have hRL : ∀ y ∈ R, y ∈ E.Lset := by
    intro y hy
    have hW : y ∈ E.W := hR.mem_verts hy
    rcases Finset.mem_insert.1 hW with h | h
    · exact absurd (h ▸ hy) hRω
    · exact h
  have hsepR : ∀ y ∈ E.D.seg ⟨m, by omega⟩, x ∉ R → y ∉ R → ¬ E.D.ReachOff {z | z ∈ R} x y := by
    intro y hy hxR hyR
    refine seg_separate E.D (a := Fin.castLE (by omega) a) (c := Fin.castLE (by omega) b)
      (Fin.mk_lt_mk.2 (lt_of_le_of_lt hac hcb)) hR' hRω (j := Fin.castLE (by omega) c)
      (j' := ⟨m, by omega⟩) ⟨Fin.mk_le_mk.2 hac, Fin.mk_lt_mk.2 hcb⟩
      (Or.inl (Fin.mk_le_mk.2 (Nat.le_of_lt b.isLt))) hx hy hxR hyR
  have hxv : x ∈ E.D.Γ.verts := by
    obtain ⟨-, k, rfl⟩ := hx
    exact E.D.Γ.adj_mem (E.D.Γ.dartSeq_adj (E.D.Γ.adj_symm (E.D.t_adj _)) k)
  have hxω : x ≠ E.D.ω := hx.1
  obtain ⟨l, hl, hlA⟩ := E.D.Γ.exists_isPathFT_of_reachIn hr hxv ⟨hxv, hxω, hxs⟩
  have htm : E.D.t ⟨m, by omega⟩ ∈ E.Q := E.hQ.first_mem
  obtain ⟨l1, y, l2, hsplit, hyQ, hl1⟩ :=
    c3_first_split (fun z => z ∈ E.Q) l ⟨_, hl.last_mem, htm⟩
  rw [hsplit] at hl hlA
  have hpre := hl.split.1
  have hyseg : y ∈ E.D.seg ⟨m, by omega⟩ := (E.mem_seg_m).2 hyQ
  have hq : ∀ z ∈ l1, z ∉ E.Q ∧ z ≠ E.D.ω :=
    fun z hz => ⟨hl1 z hz, (hlA z (List.mem_append_left _ hz)).2.1⟩
  cases l1 with
  | nil =>
    -- `x` 本身在 `Q` 上
    have hyx : y = x := by have := hpre.2.1; simpa using this
    rw [hyx] at hyQ hyseg
    exact hsepR x hyseg (fun h => E.Lset_not_Q (hRL x h) hyQ) (fun h => E.Lset_not_Q (hRL x h) hyQ)
      (PGraph.reachIn_refl _ _ _)
  | cons x0 l1' =>
    have hx0 : x0 = x := by have := hpre.2.1; simpa using this
    subst hx0
    have hch : (x0 :: l1').IsChain E.D.Γ.adj :=
      hpre.1.isChain.infix (List.prefix_append _ _).isInfix
    by_cases hxL : x0 ∈ E.Lset
    · have hallL : ∀ z ∈ x0 :: l1', z ∈ E.Lset := by
        refine c3_chain_prop E.D.Γ (fun z => z ∈ E.Lset) (fun z => z ∉ E.Q ∧ z ≠ E.D.ω) ?_ l1' x0
          hch hxL hq
        intro u v hu _ hv huv
        rcases E.Lset_adj hu huv with h | h | h
        · exact h
        · exact absurd h hv.1
        · exact absurd h hv.2
      obtain ⟨zl, hzl⟩ : ∃ zl, (x0 :: l1').getLast? = some zl :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have hzlm : zl ∈ x0 :: l1' := List.mem_of_getLast? hzl
      have hadj : E.D.Γ.adj zl y := by
        have := hpre.1.isChain
        obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.1 hzl
        rw [hs] at this
        exact (List.isChain_append.1 this).2.2 zl (by simp) y (by simp)
      obtain ⟨k, hk, hky⟩ := (E.mem_Q).1 hyQ
      have hzseg : zl ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
        E.mem_old_seg_of_adj (hallL zl hzlm) hk (hky ▸ E.D.Γ.adj_symm hadj)
      have hxold : x0 ∈ E.old.seg c :=
        E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
          E.bx_hcon (Finset.mem_insert_of_mem hxL) (Fin.castLE (by omega) c) (by simpa using hc) hx
      have hxS : x0 ∈ E.old.Γ.verts \ P'.S := (E.bx_W_sdiff_S P').2 ⟨hxL, hxs⟩
      have hzcomp : zl ∈ E.old.Γ.comp P'.S x0 := by
        rw [E.mem_old_comp P' hxL hxs]
        refine ⟨hallL zl hzlm, fun h => (hlA zl (List.mem_append_left _ hzlm)).2.2 h, ?_⟩
        have hpath : E.D.Γ.IsPathFT (x0 :: l1') x0 zl :=
          ⟨hpre.1.infix (List.prefix_append _ _).isInfix (by simp), rfl, hzl⟩
        exact hpath.reachIn (fun z hz => ⟨hallL z hz,
          fun h => (hlA z (List.mem_append_left _ hz)).2.2 h⟩)
      exact hNC x0 hxS ⟨zl, hzcomp, hzseg⟩ ⟨x0, E.old.Γ.mem_comp_self hxS, hxold⟩
    · have hnotL : ∀ z ∈ x0 :: l1', z ∉ E.Lset := by
        refine c3_chain_prop E.D.Γ (fun z => z ∉ E.Lset) (fun z => z ∉ E.Q ∧ z ≠ E.D.ω) ?_ l1' x0
          hch hxL hq
        intro u v hu hu' _ huv hvL
        rcases E.Lset_adj hvL (E.D.Γ.adj_symm huv) with h | h | h
        · exact hu h
        · exact hu'.1 h
        · exact hu'.2 h
      have hyR : y ∉ R := fun h => E.Lset_not_Q (hRL y h) hyQ
      refine hsepR y hyseg (fun h => hnotL x0 (by simp) (hRL x0 h)) hyR ?_
      refine hpre.reachIn ?_
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact ⟨(hlA z (List.mem_append_left _ hz)).1, (hlA z (List.mem_append_left _ hz)).2.1,
          fun h => hnotL z hz (hRL z h)⟩
      · rw [List.mem_singleton.1 hz]
        exact ⟨hl.mem_verts (by simp), fun h => E.hQω (h ▸ hyQ), hyR⟩

end PDisc

end GNW
