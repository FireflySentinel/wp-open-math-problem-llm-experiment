module

public import GNW.DiscLemma1Aux
public import GNW.PlanarOzeki

@[expose] public section

/-!
# 引理 1：去掉游离分支、旋转、至多两个端点（PROOF.md 2.3）

* `lemma1At_of_free`：没有端点的游离分支附着数为零，只需对 `NoFree` 的盘证明。
* `lemma1_rotate`：旋转端点编号。
* `lemma1Free_le_two`：至多两个端点；只有一对端点时用 Ozeki 定理 2(I)（`ozeki_I0`）在 `Γ - ω` 中
  取全外面受控的路。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 可达路上的点都在 `B` 中时，可达限制到 `B` 内。 -/
private lemma reachIn_shrink_aux {G : PGraph V} {A B : Set V} {a b : V} (h : G.ReachIn A a b)
    (hB : ∀ y, G.ReachIn A a y → y ∈ A → y ∈ B) : G.ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih
      ⟨hadj, hB b hab hb, hB c (Relation.ReflTransGen.tail hab ⟨hadj, hb, hc⟩) hc⟩

/-- 可达路上的点都在 `W` 中时，可达搬到子盘的图上。 -/
private lemma reachIn_sub_aux {n : ℕ} (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts)
    {A B : Set V} {a b : V} (h : D.Γ.ReachIn A a b)
    (hA : ∀ y, D.Γ.ReachIn A a y → y ∈ A → y ∈ W ∧ y ∈ B) :
    (D.Γ.restrict (D.subData W hW)).ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    have h1 := hA b hab hb
    have h2 := hA c (Relation.ReflTransGen.tail hab ⟨hadj, hb, hc⟩) hc
    exact Relation.ReflTransGen.tail ih ⟨⟨hadj, h1.1, h2.1⟩, h1.2, h2.2⟩

/-- 去掉游离分支。 -/
theorem lemma1At_of_free {n : ℕ} (h : Lemma1AtFree V n) : Lemma1At V n := by
  intro D P hnc hl L
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    refine ⟨L, ?_, fun i => i.elim0⟩
    intro u _
    have hS : L.S = {D.ω} := by
      show insert D.ω (Finset.univ.biUnion fun i => (L.path i).toFinset) = {D.ω}
      simp
    calc (D.Γ.att L.S u).card ≤ L.S.card := Finset.card_le_card (D.Γ.att_subset _ _)
      _ = 1 := by rw [hS]; rfl
      _ ≤ 3 := by norm_num
  -- 保留与某个端点相连的点
  let W : Finset V :=
    insert D.ω (D.Γ.verts.filter fun x => x ≠ D.ω ∧ ∃ i, D.ReachOff ∅ (D.t i) x)
  have hW : W ⊆ D.Γ.verts := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact D.ω_mem
    · exact (Finset.mem_filter.1 hx).1
  have hωW : D.ω ∈ W := Finset.mem_insert_self _ _
  have htω : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have htv : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have hgood : ∀ i y, D.ReachOff ∅ (D.t i) y → y ∈ W := by
    intro i y hy
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter]
    by_cases hiy : D.t i = y
    · subst hiy
      exact ⟨htv i, htω i, i, Relation.ReflTransGen.refl⟩
    · obtain ⟨hyA, hyv⟩ := D.Γ.reachIn_mem_right hy hiy
      exact ⟨hyv, hyA.2.1, i, hy⟩
  have hWgood : ∀ x ∈ W, x ≠ D.ω → ∃ i, D.ReachOff ∅ (D.t i) x := by
    intro x hx hxω
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact absurd rfl hxω
    · exact (Finset.mem_filter.1 hx).2.2
  have htW : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < n := fun i =>
    ⟨fun _ => i.isLt, fun _ => hgood i _ Relation.ReflTransGen.refl⟩
  have hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < n ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hWgood x hx hxω
    exact ⟨i, i.isLt, reachIn_shrink_aux hi fun y hy hyA => ⟨hgood i y hy, hyA.2.1⟩⟩
  let D0 : PDisc V n := D.sub W hW hωW hn le_rfl htW
  have hI : D0.Γ.InducedIn D.Γ := D.sub_inducedIn W hW hωW hn le_rfl htW
  have hfree0 : D0.NoFree := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hWgood x hx hxω
    refine ⟨i, ?_⟩
    show (D.Γ.restrict (D.subData W hW)).ReachIn {z | z ∈ W ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)}
      (D.t i) x
    exact reachIn_sub_aux D W hW hi fun y hy hyA =>
      ⟨hgood i y hy, hgood i y hy, hyA.2.1, hyA.2.2⟩
  -- 接线的点都在 `W` 中
  have hpathW : ∀ i, ∀ x ∈ L.path i, x ∈ D0.Γ.verts := by
    intro i x hx
    obtain ⟨l₁, l₂, hl₁, h1, -⟩ := (L.isPath i).exists_split hx
    apply hgood i x
    apply h1.reachIn
    intro z hz
    have hz' : z ∈ L.path i := by
      rw [hl₁, List.mem_append, List.mem_cons]
      rw [List.mem_append, List.mem_singleton] at hz
      tauto
    exact ⟨(L.isPath i).mem_verts hz', fun e => L.avoid i (e ▸ hz'), by simp⟩
  let L0 : D0.Linkage P := L.restrictTo rfl (fun i => rfl) hI hpathW
  obtain ⟨L0', hT0, hC0⟩ := h D0 P hfree0 hnc hl L0
  let L1 : D.Linkage P := L0'.transfer rfl (fun i => rfl) hI
  have hS1 : L1.S = L0'.S := Linkage.transfer_S (D₂ := D) L0' rfl (fun i => rfl) hI
  have hSW : ∀ s ∈ L0'.S, s ∈ W := fun s hs => L0'.S_verts hs
  have hωS : D.ω ∈ L0'.S := L0'.ω_mem_S
  have htS : ∀ i, D.t i ∈ L0'.S := fun i => L0'.t_mem_S i
  have hsubA : ↑(D.Γ.verts \ L0'.S) ⊆ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} := by
    intro z hz
    obtain ⟨hzv, hzS⟩ := Finset.mem_sdiff.1 hz
    exact ⟨hzv, fun e => hzS (e ▸ hωS), by simp⟩
  -- 不游离的点的分支在 `W` 中
  have hcompW : ∀ u ∈ W, ∀ w ∈ D.Γ.comp L0'.S u, w ∈ W := by
    intro u huW w hw
    obtain ⟨-, hr⟩ := (D.Γ.mem_comp).1 hw
    have hu := D.Γ.mem_of_mem_comp hw
    have huω : u ≠ D.ω := fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hωS)
    obtain ⟨i, hi⟩ := hWgood u huW huω
    exact hgood i w (D.Γ.reachIn_trans hi (D.Γ.reachIn_mono hsubA hr))
  -- 游离点的分支没有附着点
  have hfreeatt : ∀ u ∈ D.Γ.verts \ L0'.S, u ∉ W → D.Γ.att L0'.S u = ∅ := by
    intro u hu huW
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := (D.Γ.mem_att).1 hp
    obtain ⟨hwv, hr⟩ := (D.Γ.mem_comp).1 hw
    obtain ⟨hwv', hwS⟩ := Finset.mem_sdiff.1 hwv
    have hwω : w ≠ D.ω := fun e => hwS (e ▸ hωS)
    by_cases hpω : p = D.ω
    · subst hpω
      obtain ⟨j, hj⟩ := D.t_all w (D.Γ.adj_symm hwp)
      exact hwS (hj ▸ htS j)
    · obtain ⟨i, hi⟩ := hWgood p (hSW p hpS) hpω
      have hpw : D.ReachOff ∅ (D.t i) w :=
        Relation.ReflTransGen.tail hi
          ⟨D.Γ.adj_symm hwp, ⟨D.Γ.adj_mem' hwp, hpω, by simp⟩, ⟨hwv', hwω, by simp⟩⟩
      exact huW (hgood i u (D.Γ.reachIn_trans hpw
        (D.Γ.reachIn_mono hsubA (D.Γ.reachIn_symm hr))))
  have hceq : ∀ u ∈ W, D0.Γ.comp L0'.S u = D.Γ.comp L0'.S u ∧
      D0.Γ.att L0'.S u = D.Γ.att L0'.S u := by
    intro u huW
    obtain ⟨h1, h2⟩ := hI.comp_att_eq (S := L0'.S) huW (hcompW u huW)
    refine ⟨h1, ?_⟩
    rw [h2]
    apply Finset.filter_true_of_mem
    intro p hp
    exact hSW p (D.Γ.att_subset _ _ hp)
  refine ⟨L1, ?_, ?_⟩
  · show D.Γ.IsTutte L1.S
    rw [hS1]
    intro u hu
    by_cases huW : u ∈ W
    · rw [← (hceq u huW).2]
      exact hT0 u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
    · rw [hfreeatt u hu huW]
      simp
  · intro i hi
    show D.Γ.Controls L1.S (D.seg i)
    rw [hS1]
    rintro u hu ⟨w, hw, hws⟩
    by_cases huW : u ∈ W
    · rw [← (hceq u huW).2]
      apply hC0 i hi u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
      refine ⟨w, by rw [(hceq u huW).1]; exact hw, ?_⟩
      have hwW := hcompW u huW w hw
      rcases Nat.lt_or_ge (i.val + 1) n with h1 | h1
      · exact D.sub_seg_lt W hW hωW hn le_rfl htW hcon hwW i h1 hws
      · have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
        have := D.sub_seg_ge W hW hωW hn le_rfl htW hcon hwW i h1 hws
        rw [hi']
        exact this
    · rw [hfreeatt u hu huW]
      simp

lemma noFree_rotate {n : ℕ} (D : PDisc V n) (k : Fin n) (h : D.NoFree) : (D.rotate k).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi⟩ := h x hx hxω
  refine ⟨(finRotate n ^ (k : ℕ)).symm i, ?_⟩
  show D.ReachOff ∅ (D.t ((finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm i))) x
  rw [Equiv.apply_symm_apply]
  exact hi

/-- 旋转端点编号。 -/
theorem lemma1_rotate {n : ℕ} (D : PDisc V n) (P : Pairing n) (k : Fin n)
    (h : ∃ L' : (D.rotate k).Linkage (P.rotate k), L'.IsTutte ∧ L'.CtrlLeaves) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  obtain ⟨L', hT, hC⟩ := h
  have hπ : ∀ i, (P.rotate k).π ((finRotate n ^ (k : ℕ)).symm i) =
      (finRotate n ^ (k : ℕ)).symm (P.π i) := by
    intro i
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
  have ht : ∀ i, (D.rotate k).t ((finRotate n ^ (k : ℕ)).symm i) = D.t i := by
    intro i
    show D.t ((finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm i)) = D.t i
    rw [Equiv.apply_symm_apply]
  let L : D.Linkage P :=
    { path := fun i => L'.path ((finRotate n ^ (k : ℕ)).symm i)
      isPath := fun i => by
        have h := L'.isPath ((finRotate n ^ (k : ℕ)).symm i)
        rw [hπ, ht, ht] at h
        exact h
      symm := fun i => by
        show L'.path ((finRotate n ^ (k : ℕ)).symm (P.π i)) =
          (L'.path ((finRotate n ^ (k : ℕ)).symm i)).reverse
        rw [← hπ]
        exact L'.symm _
      avoid := fun i => L'.avoid _
      disj := fun i j h1 h2 => by
        apply L'.disj
        · intro h
          exact h1 ((finRotate n ^ (k : ℕ)).symm.injective h)
        · intro h
          rw [hπ] at h
          exact h2 ((finRotate n ^ (k : ℕ)).symm.injective h) }
  have hS : L.S = L'.S := by
    show insert D.ω (Finset.univ.biUnion fun i =>
        (L'.path ((finRotate n ^ (k : ℕ)).symm i)).toFinset) =
      insert D.ω (Finset.univ.biUnion fun i => (L'.path i).toFinset)
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(finRotate n ^ (k : ℕ)) i, by rwa [Equiv.symm_apply_apply]⟩
  refine ⟨L, ?_, ?_⟩
  · show D.Γ.IsTutte L.S
    rw [hS]
    exact hT
  · intro i hi
    show D.Γ.Controls L.S (D.seg i)
    rw [hS]
    have hc : (D.rotate k).Γ.Controls L'.S ((D.rotate k).seg ((finRotate n ^ (k : ℕ)).symm i)) :=
      hC _ (by
        rw [Pairing.rotate_π_eq_iff, Equiv.apply_symm_apply, Pairing.rot_comm,
          Equiv.apply_symm_apply]
        exact hi)
    rw [rotate_seg, Equiv.apply_symm_apply] at hc
    exact hc

/-- 至多两个端点。 -/
theorem lemma1Free_le_two {n : ℕ} (hn : n ≤ 2) : Lemma1AtFree V n := by
  intro D P hfree hnc hl L
  by_cases hid : ∀ i, P.π i = i
  · -- 全是略过点：选中的盘点只有端点
    have hcard : ∀ u, (D.Γ.att L.S u).card ≤ 2 := by
      intro u
      have hsub : D.Γ.att L.S u ⊆ Finset.univ.image D.t := by
        intro p hp
        have hpS := D.Γ.att_subset _ _ hp
        rcases L.mem_S.1 hpS with rfl | hps
        · exact absurd hp (L.ω_not_mem_att u)
        · obtain ⟨i, hi⟩ := L.mem_sel.1 hps
          rw [L.path_fixed (hid i), List.mem_singleton] at hi
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
      calc (D.Γ.att L.S u).card ≤ (Finset.univ.image D.t).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ ≤ 2 := hn
    refine ⟨L, ?_, ?_⟩
    · intro u _
      exact (hcard u).trans (by norm_num)
    · intro i _ u _ _
      exact hcard u
  -- 一对端点
  simp only [not_forall] at hid
  obtain ⟨i0, hi0⟩ := hid
  have hn2 : n = 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exfalso
      apply hi0
      apply Fin.ext
      have := (P.π i0).isLt
      have := i0.isLt
      omega
    · omega
  subst hn2
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hπ0 : P.π 0 = 1 := by
    rcases h2 (P.π 0) with h | h
    · exfalso
      have h1 : P.π 1 = 1 := by
        rcases h2 (P.π 1) with h' | h'
        · have := P.invol 1
          rw [h', h] at this
          exact absurd this (by decide)
        · exact h'
      rcases h2 i0 with rfl | rfl
      · exact hi0 h
      · exact hi0 h1
    · exact h
  have hπ1 : P.π 1 = 0 := by
    have := P.invol 0
    rw [hπ0] at this
    exact this
  have ht01 : D.t 0 ≠ D.t 1 := fun h => absurd (D.t_inj h) (by decide)
  have hp0 : D.Γ.IsPathFT (L.path 0) (D.t 0) (D.t 1) := by
    have := L.isPath 0
    rw [hπ0] at this
    exact this
  -- `t 0` 有 `ω` 以外的邻点
  have hdeg0 : ∃ w, D.Γ.adj (D.t 0) w ∧ w ≠ D.ω := by
    have hr : D.Γ.ReachIn {z | z ≠ D.ω} (D.t 1) (D.t 0) :=
      D.Γ.reachIn_symm (hp0.reachIn fun z hz => (show z ≠ D.ω from
        fun e => L.avoid 0 (e ▸ hz)))
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr ht01.symm
    exact ⟨w, D.Γ.adj_symm hw, hwA⟩
  have hp0i : D.inner.IsPathFT (L.path 0) (D.t 0) (D.t 1) :=
    (D.Γ.deleteVerts_isPathFT_iff {D.ω}).2
      ⟨hp0, fun z hz h => L.avoid 0 (by rw [Finset.mem_singleton] at h; exact h ▸ hz)⟩
  have hreach : D.inner.ReachIn ↑D.inner.verts (D.t 0) (D.t 1) :=
    hp0i.reachIn fun z hz => hp0i.mem_verts hz
  have hr0 := D.seg_onFace_inner 0 hdeg0 (D.t_mem_seg 0) hdeg0 (D.inner.reachIn_refl _ _)
  -- 终点 `t 1` 也在这个外面上（它在第 0 段上）
  have hdeg1 : ∃ w, D.Γ.adj (D.t 1) w ∧ w ≠ D.ω := by
    have hr : D.Γ.ReachIn {z | z ≠ D.ω} (D.t 0) (D.t 1) :=
      hp0.reachIn fun z hz => (show z ≠ D.ω from fun e => L.avoid 0 (e ▸ hz))
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr ht01
    exact ⟨w, D.Γ.adj_symm hw, hwA⟩
  have hseg1 : D.t 1 ∈ D.seg 0 := by
    have h := D.t_succ_mem_seg 0
    have e : finRotate 2 0 = 1 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rwa [e] at h
  have hyf : D.inner.OnFace (D.t 0) (D.Γ.rot (D.t 0) D.ω) (D.t 1) :=
    (D.seg_onFace_inner 0 hdeg0 hseg1 hdeg1 hreach).2
  obtain ⟨l, hl, hlT, hlC⟩ := D.inner.ozeki_I0 hr0.1 hr0.2 hp0i.last_mem_verts hyf ht01 hreach
  obtain ⟨hlΓ, hlω⟩ := (D.Γ.deleteVerts_isPathFT_iff {D.ω}).1 hl
  have hlω' : D.ω ∉ l := fun h => hlω _ h (Finset.mem_singleton_self _)
  have hall : ∀ i j : Fin 2, j = i ∨ j = P.π i := by
    intro i j
    rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;>
      simp only [hπ0, hπ1] <;> decide
  let L' : D.Linkage P :=
    { path := ![l, l.reverse]
      isPath := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · show D.Γ.IsPathFT l (D.t 0) (D.t (P.π 0))
          rw [hπ0]
          exact hlΓ
        · show D.Γ.IsPathFT l.reverse (D.t 1) (D.t (P.π 1))
          rw [hπ1]
          exact hlΓ.reverse
      symm := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · show ![l, l.reverse] (P.π 0) = l.reverse
          rw [hπ0]
          rfl
        · show ![l, l.reverse] (P.π 1) = l.reverse.reverse
          rw [hπ1, List.reverse_reverse]
          rfl
      avoid := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact hlω'
        · show D.ω ∉ l.reverse
          rw [List.mem_reverse]
          exact hlω'
      disj := by
        intro i j h1 h2'
        exfalso
        rcases hall i j with h | h
        · exact h1 h
        · exact h2' h }
  have hS : L'.S = insert D.ω l.toFinset := by
    show insert D.ω (Finset.univ.biUnion fun i => (![l, l.reverse] i).toFinset) = _
    congr 1
    ext x
    simp [Fin.exists_fin_two]
  have htS : ∀ i, D.t i ∈ insert D.ω l.toFinset := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hl.first_mem)
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hl.last_mem)
  have hωin : D.ω ∉ D.inner.verts := fun h => (D.mem_inner_verts.1 h).2 rfl
  have hkey : ∀ u, D.Γ.comp (insert D.ω l.toFinset) u = D.inner.comp l.toFinset u ∧
      D.Γ.att (insert D.ω l.toFinset) u = D.inner.att l.toFinset u := by
    intro u
    obtain ⟨h1, h2⟩ := D.comp_att_inner (Finset.mem_insert_self _ _) htS u
    obtain ⟨h3, h4⟩ := D.inner.comp_att_insert_of_not_mem (S := l.toFinset) hωin u
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hA0 : {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ⊆ (↑D.inner.verts : Set V) := by
    intro z hz
    exact D.mem_inner_verts.2 ⟨hz.1, hz.2.1⟩
  refine ⟨L', ?_, ?_⟩
  · show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    rw [(hkey u).2]
    obtain ⟨huv, huS⟩ := Finset.mem_sdiff.1 hu
    apply hlT u
    refine Finset.mem_sdiff.2 ⟨D.mem_inner_verts.2 ⟨huv, ?_⟩,
      fun h => huS (Finset.mem_insert_of_mem h)⟩
    rintro rfl
    exact huS (Finset.mem_insert_self _ _)
  · intro i _
    show D.Γ.Controls L'.S (D.seg i)
    rw [hS]
    rintro u hu ⟨w, hw, hws⟩
    rw [(hkey u).2]
    have hw' : w ∈ D.inner.comp l.toFinset u := by rw [← (hkey u).1]; exact hw
    have hu' : u ∈ D.inner.verts \ l.toFinset := D.inner.mem_of_mem_comp hw'
    apply hlC u hu' ⟨w, hw', ?_⟩
    have hwv : w ∈ D.Γ.verts \ insert D.ω l.toFinset := D.Γ.comp_subset _ _ hw
    obtain ⟨hwv1, hwS⟩ := Finset.mem_sdiff.1 hwv
    have hwω : w ≠ D.ω := fun e => hwS (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := hfree w hwv1 hwω
    have hj' : D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} (D.t j) w := hj
    have htj : D.t j ≠ w := fun e => hwS (e ▸ htS j)
    obtain ⟨w', hw'w, hw'A, -⟩ := PGraph.reachIn_last_adj hj' htj
    have hjw : D.inner.ReachIn ↑D.inner.verts (D.t j) w :=
      D.inner.reachIn_mono hA0 (D.inner_inducedIn.reachIn_of hj' hA0)
    have h0j : D.inner.ReachIn ↑D.inner.verts (D.t 0) (D.t j) := by
      rcases h2 j with rfl | rfl
      · exact D.inner.reachIn_refl _ _
      · exact hreach
    exact (D.seg_onFace_inner 0 hdeg0 hws ⟨w', D.Γ.adj_symm hw'w, hw'A.2.1⟩
      (D.inner.reachIn_trans h0j hjw)).2

end PDisc

end GNW
