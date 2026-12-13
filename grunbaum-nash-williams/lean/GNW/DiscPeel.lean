module

public import GNW.DiscPeelAux

@[expose] public section

/-!
# 剥去一个叶再加回（PROOF.md 2.3 的归纳一步，也用于推论 3）

叶 `(m, m+1)` 的其余部分构成子盘 `D'`（`m` 个端点），原接线限制到它上面；
`D'` 的任何 Tutte 接线若控制朝叶一侧的最后一段，就能加回一条叶路，得到 `D` 的 Tutte 接线，
并控制叶段；`D'` 中其他受控且与叶隔开的段在 `D` 中仍受控。

证明：叶路 `Wp` 给出简单外边界路 `Q` 与悬挂部分 `Pd`（`outerPath`）；`D'` 取去掉 `Pd` 后的旧盘
`E.old`。加回用 `ExtData.extend`，再把 `Pd` 挂回（`HangsOn`）。其他段：不在 `Pd` 中、不能避开旧路
走到 `t m` 的点都在旧图中，其分支整个在旧图中，附着点都在旧路上，且在旧盘中也是附着点。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*}

/-- 沿可达链每一点都在 `B` 中时，可达在 `B` 内。 -/
lemma peel_reachIn_of_forall {G : PGraph V} {A B : Set V} {u v : V} (h : G.ReachIn A u v)
    (hB : ∀ w, G.ReachIn A u w → w ∈ B) : G.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    exact Relation.ReflTransGen.tail ih ⟨hbc.1, hB b hab, hB c (hab.tail hbc)⟩

/-- 路的起点到路上任一点，在包含路的点集内可达。 -/
lemma peel_reach_prefix {G : PGraph V} {l : List V} {x y z : V} (h : G.IsPathFT l x y)
    (hz : z ∈ l) {B : Set V} (hB : ∀ w ∈ l, w ∈ B) : G.ReachIn B x z := by
  obtain ⟨l₁, l₂, hl, h1, -⟩ := h.exists_split hz
  refine h1.reachIn fun w hw => hB w ?_
  rw [hl]
  simp only [List.mem_append, List.mem_cons] at hw ⊢
  tauto

end PGraph

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

lemma peel_mem_Lset {x : V} : x ∈ E.Lset ↔ x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ E.Q ∧
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x := by
  unfold Lset; rw [Finset.mem_filter]

lemma peel_mem_W {x : V} : x ∈ E.W ↔ x = E.D.ω ∨ x ∈ E.Lset := by
  unfold W; exact Finset.mem_insert

lemma peel_Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (E.peel_mem_Lset.1 hx).1

lemma peel_Lset_ne {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (E.peel_mem_Lset.1 hx).2.1

lemma peel_Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (E.peel_mem_Lset.1 hx).2.2.1

/-- 旧图对“避开 `Q` 与 `ω` 的相邻”封闭。 -/
lemma peel_Lset_adj {x y : V} (hx : x ∈ E.Lset) (h : E.D.Γ.adj x y) (hyω : y ≠ E.D.ω)
    (hyQ : y ∉ E.Q) : y ∈ E.Lset := by
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := E.peel_mem_Lset.1 hx
  exact E.peel_mem_Lset.2 ⟨E.D.Γ.adj_mem' h, hyω, hyQ, i, hi,
    Relation.ReflTransGen.tail hr ⟨h, ⟨hxv, hxω, hxQ⟩, ⟨E.D.Γ.adj_mem' h, hyω, hyQ⟩⟩⟩

lemma peel_t_mem_Lset (i : Fin (m + 2)) (hi : (i : ℕ) < m) : E.D.t i ∈ E.Lset :=
  (E.peel_mem_W.1 ((E.t_mem_W i).2 hi)).resolve_left (E.D.Γ.adj_ne (E.D.t_adj i)).symm

/-- 旧盘的每个点都在旧盘内（避开 `ω`）连到某个保留的端点（`sub_seg_lt` 等所需的 `hcon`）。 -/
lemma peel_hcon : ∀ x ∈ E.W, x ≠ E.D.ω → ∃ i : Fin (m + 2), (i : ℕ) < m ∧
    E.D.Γ.ReachIn {z | z ∈ E.W ∧ z ≠ E.D.ω} (E.D.t i) x := by
  intro x hx hxω
  have hxL : x ∈ E.Lset := (E.peel_mem_W.1 hx).resolve_left hxω
  obtain ⟨-, -, -, i, hi, hr⟩ := E.peel_mem_Lset.1 hxL
  refine ⟨i, hi, PGraph.peel_reachIn_of_forall hr fun w hw => ?_⟩
  have hti : E.D.t i ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}} :=
    ⟨E.D.Γ.adj_mem' (E.D.t_adj i), (E.D.Γ.adj_ne (E.D.t_adj i)).symm, E.hQt i hi⟩
  have hwA := E.D.Γ.reachIn_mem_of_mem hw hti
  exact ⟨E.peel_mem_W.2 (Or.inr (E.peel_mem_Lset.2 ⟨hwA.1, hwA.2.1, hwA.2.2, i, hi, hw⟩)),
    hwA.2.1⟩

/-- 旧接线的点都在旧图中。 -/
lemma peel_sel_Lset {π' : Pairing m} (P' : E.old.Linkage π') {x : V} (hx : x ∈ P'.sel) :
    x ∈ E.Lset := by
  have h1 : x ∈ E.W := P'.sel_verts hx
  have h2 : x ≠ E.D.ω := by
    rintro rfl
    exact P'.ω_not_mem_sel hx
  exact (E.peel_mem_W.1 h1).resolve_left h2

lemma peel_old_inducedIn : E.old.Γ.InducedIn E.D.Γ :=
  E.D.sub_inducedIn E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W

/-- 旧盘没有游离分支。 -/
lemma peel_old_noFree : E.old.NoFree := by
  intro x hx hxω
  obtain ⟨i, hi, hr⟩ := E.peel_hcon x hx hxω
  refine ⟨⟨i, hi⟩, ?_⟩
  have ht : E.old.t ⟨i, hi⟩ = E.D.t i := congrArg E.D.t (Fin.ext rfl)
  rw [ht]
  have h2 := E.peel_old_inducedIn.reachIn_of hr (fun z hz => hz.1)
  refine E.old.Γ.reachIn_mono ?_ h2
  intro z hz
  exact ⟨hz.1, hz.2, fun h => h⟩

end ExtData

namespace PDisc

variable {V : Type*}

private lemma peel_extendLast_lt {m : ℕ} (P : Pairing m) (i : Fin m) :
    P.extendLast.π (Fin.castLE (by omega) i) = Fin.castLE (by omega) (P.π i) := by
  have hi : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
  show (if h : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m then
      Fin.castLE (by omega) (P.π ⟨_, h⟩)
    else if ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) = m then
      (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
  simp only [hi, ↓reduceDIte]
  rfl

private lemma peel_extendLast_m {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  show (if h : m < m then Fin.castLE (by omega) (P.π ⟨m, h⟩)
    else if m = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
  simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]

private lemma peel_extendLast_val {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    ((P.extendLast.π i : Fin (m + 2)) : ℕ) < m := by
  have e : i = Fin.castLE (by omega) (⟨i, hi⟩ : Fin m) := Fin.ext rfl
  rw [e, peel_extendLast_lt]
  simp

/-- **剥叶一步**。 -/
theorem peel {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) (π' : Pairing m)
    (L0 : D.Linkage π'.extendLast) :
    ∃ (D' : PDisc V m) (L0' : D'.Linkage π'),
      D'.NoFree ∧ D'.ω = D.ω ∧ (∀ i : Fin m, D'.t i = D.t (Fin.castLE (by omega) i)) ∧
      D'.Γ.verts ⊆ D.Γ.verts ∧ (∀ u v, D'.Γ.adj u v → D.Γ.adj u v) ∧
      ∀ P' : D'.Linkage π', P'.IsTutte → P'.Ctrl ⟨m - 1, by omega⟩ →
        ∃ L : D.Linkage π'.extendLast, L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
          (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
          (∀ j : Fin m, (j : ℕ) + 1 < m → P'.Ctrl j →
            (∀ x ∈ D.seg (Fin.castLE (by omega) j), x ∉ P'.sel →
              ¬ D.ReachOff {z | z ∈ P'.sel} x (D.t ⟨m, by omega⟩)) →
            L.Ctrl (Fin.castLE (by omega) j)) := by
  /- 1. 叶路与简单外边界路 -/
  have hW : D.Γ.IsPathFT (L0.path ⟨m, by omega⟩) (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩) := by
    have h := L0.isPath ⟨m, by omega⟩
    rwa [peel_extendLast_m] at h
  have hmi : ∀ i : Fin (m + 2), (i : ℕ) < m →
      (⟨m, by omega⟩ : Fin (m + 2)) ≠ i ∧ (⟨m, by omega⟩ : Fin (m + 2)) ≠ π'.extendLast.π i := by
    intro i hi
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : m = (i : ℕ) := congrArg Fin.val h
      omega
    · have h1 : m = ((π'.extendLast.π i : Fin (m + 2)) : ℕ) := congrArg Fin.val h
      have h2 := peel_extendLast_val π' i hi
      omega
  have hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ L0.path ⟨m, by omega⟩ := fun i hi =>
    L0.not_mem_of_mem (hmi i hi).1 (hmi i hi).2 (L0.t_mem_path i)
  obtain ⟨Pd, E, hEΓ, hEω, hEt, hPd, hPdt, hroot, hside, -, hsegQ⟩ :=
    outerPath hm D hfree hW (L0.avoid _) hWt
  /- 去掉悬挂部分的盘 `E.D` 与 `D` 的关系 -/
  have hEv : ∀ x, x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
    intro x; rw [hEΓ]; exact Finset.mem_sdiff
  have hEa : ∀ u v, E.D.Γ.adj u v ↔ D.Γ.adj u v ∧ u ∉ Pd ∧ v ∉ Pd := by
    intro u v; rw [hEΓ]
    show D.Γ.adj u v ∧ u ∈ D.Γ.verts \ Pd ∧ v ∈ D.Γ.verts \ Pd ↔ _
    constructor
    · rintro ⟨h, hu, hv⟩; exact ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
    · rintro ⟨h, hu, hv⟩
      exact ⟨h, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' h, hv⟩⟩
  have hEind : E.D.Γ.InducedIn D.Γ := by
    refine ⟨fun x hx => ((hEv x).1 hx).1, fun u v => ?_⟩
    rw [hEa, hEv, hEv]
    constructor
    · rintro ⟨h, hu, hv⟩; exact ⟨h, ⟨D.Γ.adj_mem h, hu⟩, ⟨D.Γ.adj_mem' h, hv⟩⟩
    · rintro ⟨h, ⟨-, hu⟩, ⟨-, hv⟩⟩; exact ⟨h, hu, hv⟩
  have hQv : ∀ q ∈ E.Q, q ∈ D.Γ.verts ∧ q ≠ D.ω ∧ q ∉ Pd := by
    intro q hq
    have h := (hEv q).1 (E.hQ.mem_verts hq)
    exact ⟨h.1, fun h' => E.hQω (by rw [hEω, ← h']; exact hq), h.2⟩
  have hLv : ∀ x ∈ E.Lset, x ∈ D.Γ.verts ∧ x ∉ Pd := fun x hx =>
    (hEv x).1 (E.peel_Lset_verts hx)
  have hLadj : ∀ x ∈ E.Lset, ∀ y, D.Γ.adj x y → y ≠ D.ω → y ∉ E.Q → y ∉ Pd → y ∈ E.Lset := by
    intro x hx y hxy hyω hyQ hyP
    exact E.peel_Lset_adj hx ((hEa x y).2 ⟨hxy, (hLv x hx).2, hyP⟩) (by rw [hEω]; exact hyω) hyQ
  /- 2. 旧路都在旧图中 -/
  have hold : ∀ i : Fin m, ∀ x ∈ L0.path (Fin.castLE (by omega) i), x ∈ E.Lset := by
    intro i
    have hiim : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
    have hA0 : ∀ y ∈ L0.path (Fin.castLE (by omega) i),
        y ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ L0.path ⟨m, by omega⟩}} := by
      intro y hy
      refine ⟨(L0.isPath _).mem_verts hy, fun h => L0.avoid _ (h ▸ hy), ?_⟩
      exact L0.not_mem_of_mem (hmi _ hiim).1 (hmi _ hiim).2 hy
    have hnQP : ∀ y ∈ L0.path (Fin.castLE (by omega) i), y ∉ E.Q ∧ y ∉ Pd := by
      intro y hy
      have hr : D.ReachOff {z | z ∈ L0.path ⟨m, by omega⟩} (D.t (Fin.castLE (by omega) i)) y :=
        PGraph.peel_reach_prefix (L0.isPath _) hy hA0
      have hyW : y ∉ L0.path ⟨m, by omega⟩ := (hA0 y hy).2.2
      refine ⟨fun hq => ?_, fun hp => ?_⟩
      · rcases hside y (Or.inl hq) with h | h
        · exact hyW h
        · exact h _ hiim hr
      · rcases hside y (Or.inr hp) with h | h
        · exact hyW h
        · exact h _ hiim hr
    intro x hx
    have hr : D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}
        (D.t (Fin.castLE (by omega) i)) x :=
      PGraph.peel_reach_prefix (L0.isPath _) hx fun y hy =>
        ⟨(hEv y).2 ⟨(L0.isPath _).mem_verts hy, (hnQP y hy).2⟩,
          by rw [hEω]; exact fun h => L0.avoid _ (h ▸ hy), (hnQP y hy).1⟩
    have hr' := hEind.reachIn_of hr (fun z hz => hz.1)
    rw [← hEt] at hr'
    exact E.peel_mem_Lset.2 ⟨(hEv x).2 ⟨(L0.isPath _).mem_verts hx, (hnQP x hx).2⟩,
      by rw [hEω]; exact fun h => L0.avoid _ (h ▸ hx), (hnQP x hx).1, _, hiim, hr'⟩
  /- 子盘 `D' := E.old` 与限制下来的接线 -/
  have hOI : E.old.Γ.InducedIn E.D.Γ := E.peel_old_inducedIn
  have hOD : E.old.Γ.InducedIn D.Γ := hOI.trans hEind
  have hot : ∀ i : Fin m, E.old.t i = D.t (Fin.castLE (by omega) i) := by
    intro i; show E.D.t _ = _; rw [hEt]
  let L0' : E.old.Linkage π' :=
    { path := fun i => L0.path (Fin.castLE (by omega) i)
      isPath := fun i => by
        rw [hot, hot]
        have h := L0.isPath (Fin.castLE (by omega) i)
        rw [peel_extendLast_lt] at h
        exact hOD.isPathFT_of h fun z hz => E.peel_mem_W.2 (Or.inr (hold i z hz))
      symm := fun i => by
        have h := L0.symm (Fin.castLE (by omega) i)
        rw [peel_extendLast_lt] at h
        exact h
      avoid := fun i => by
        show E.D.ω ∉ _
        rw [hEω]; exact L0.avoid _
      disj := fun i j hji hjπ => by
        refine L0.disj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ?_ ?_
        · exact fun h => hji (Fin.castLE_injective _ h)
        · rw [peel_extendLast_lt]; exact fun h => hjπ (Fin.castLE_injective _ h) }
  refine ⟨E.old, L0', E.peel_old_noFree, hEω, hot, fun x hx => hOD.1 hx,
    fun u v h => hOD.adj h, ?_⟩
  /- 3. 加回叶路 -/
  intro P' hT hC
  obtain ⟨L, hLold, hLnew, hLT, hLC, -, -, -⟩ := E.extend P' hT hC none
    (fun k0 hk0 => by simp at hk0) False False (fun h => h.elim) (fun h => h.elim)
    (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  let L' : D.Linkage π'.extendLast := L.transfer hEω (fun i => by rw [hEt]) hEind
  have hL'S : L'.S = L.S := Linkage.transfer_S L hEω _ hEind
  /- 悬挂部分 -/
  obtain ⟨rt, hrt⟩ : ∃ rt : V → V, ∀ y ∈ Pd, rt y ∈ E.Q ∧ ∀ y', D.ReachOff {z | z ∈ E.Q} y y' →
      y' ∈ Pd ∧ ∀ z, D.Γ.adj y' z → z ∈ Pd ∨ z = rt y := by
    refine ⟨fun y => if h : y ∈ Pd then Classical.choose (hroot y h) else y, fun y hy => ?_⟩
    dsimp only
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hroot y hy)
  have hhang : D.Γ.HangsOn (↑Pd : Set V) rt := by
    intro y hy
    obtain ⟨hq, hP⟩ := hrt y hy
    refine ⟨fun h => (hPd _ h).2.2 hq, fun y' hr z hz => (hP y' ?_).2 z hz⟩
    refine D.Γ.reachIn_mono ?_ hr
    intro w hw
    exact ⟨(hPd w hw).1, (hPd w hw).2.1, (hPd w hw).2.2⟩
  have hHv : ∀ x ∈ D.Γ.verts, x ∈ E.D.Γ.verts ↔ x ∉ (↑Pd : Set V) := fun x hx =>
    ⟨fun h => ((hEv x).1 h).2, fun h => (hEv x).2 ⟨hx, h⟩⟩
  have hSPd : ∀ s ∈ L.S, s ∉ (↑Pd : Set V) := fun s hs => ((hEv s).1 (L.S_verts hs)).2
  have hQsegE : ∀ q ∈ E.Q, q ∈ E.D.seg ⟨m, by omega⟩ := by
    intro q hq
    refine ⟨fun h => E.hQω (h ▸ hq), ?_⟩
    obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (List.mem_reverse.2 hq)
    refine ⟨k + 2, ?_⟩
    rw [E.facial.1 k (by simpa using hk), List.getD_eq_getElem _ _ hk]
    exact hkq
  refine ⟨L', ?_, ?_, fun i => hLold i, ?_⟩
  · show D.Γ.IsTutte L'.S
    rw [hL'S]
    exact hhang.isTutte hEind hHv hSPd hLT
  · show D.Γ.Controls L'.S (D.seg ⟨m, by omega⟩)
    rw [hL'S]
    refine hhang.controls hEind hHv hSPd hLC ?_ ?_
    · intro y hy hyP
      rcases hsegQ y hy with h | h
      · exact Or.inl (hQsegE y h)
      · exact absurd h hyP
    · intro y _ hyP
      exact Or.inl (hQsegE _ (hrt y hyP).1)
  /- 4. 其他受控段 -/
  intro j hj hCj hsep
  show D.Γ.Controls L'.S (D.seg (Fin.castLE (by omega) j))
  rw [hL'S, PGraph.controls_iff]
  intro x hxseg hxS
  have hselL : ∀ p ∈ P'.sel, p ∈ E.Lset := fun p hp => E.peel_sel_Lset P' hp
  have hselS : ∀ p ∈ P'.sel, p ∈ L.S := by
    intro p hp
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hp
    exact L.mem_S.2 (Or.inr (L.mem_sel.2 ⟨Fin.castLE (by omega) i, by rw [hLold i]; exact hi⟩))
  have hSdesc : ∀ s ∈ L.S, s = D.ω ∨ s ∈ P'.sel ∨ s ∈ L.path ⟨m, by omega⟩ := by
    intro s hs
    rcases L.mem_S.1 hs with h | h
    · exact Or.inl (h.trans hEω)
    obtain ⟨i, hi⟩ := L.mem_sel.1 h
    by_cases him : (i : ℕ) < m
    · right; left
      have e : i = Fin.castLE (by omega) (⟨i, him⟩ : Fin m) := Fin.ext rfl
      rw [e, hLold] at hi
      exact P'.mem_sel.2 ⟨_, hi⟩
    · right; right
      by_cases him' : (i : ℕ) = m
      · have e : i = ⟨m, by omega⟩ := Fin.ext him'
        rw [e] at hi; exact hi
      · have e : i = ⟨m + 1, by omega⟩ := by
          apply Fin.ext; show (i : ℕ) = m + 1; have := i.isLt; omega
        rw [e] at hi
        have h2 := L.symm ⟨m, by omega⟩
        rw [peel_extendLast_m] at h2
        rw [h2] at hi
        exact List.mem_reverse.1 hi
  have hselQ : ∀ p ∈ P'.sel, p ∉ E.Q := fun p hp => E.peel_Lset_not_Q (hselL p hp)
  have htm : D.t ⟨m, by omega⟩ ∈ E.Q := by rw [← hEt]; exact E.hQ.first_mem
  have hQR : ∀ q ∈ E.Q, D.ReachOff {z | z ∈ P'.sel} q (D.t ⟨m, by omega⟩) := by
    intro q hq
    have h1 := hEind.isPathFT E.hQ
    rw [hEt] at h1
    exact D.Γ.reachIn_symm (PGraph.peel_reach_prefix h1 hq fun y hy =>
      ⟨(hQv y hy).1, (hQv y hy).2.1, fun h => hselQ y h hy⟩)
  have hA'tm : D.t ⟨m, by omega⟩ ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    ⟨(hQv _ htm).1, (hQv _ htm).2.1, fun h => hselQ _ h htm⟩
  have hRmem : ∀ y, D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) →
      y ∈ D.Γ.verts ∧ y ≠ D.ω ∧ y ∉ P'.sel := fun y hy =>
    D.Γ.reachIn_mem_of_mem (D.Γ.reachIn_symm hy) hA'tm
  have hRadj : ∀ y z, D.Γ.adj y z → z ≠ D.ω → z ∉ P'.sel →
      D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) →
      D.ReachOff {z | z ∈ P'.sel} z (D.t ⟨m, by omega⟩) := by
    intro y z hyz hzω hzs hy
    exact D.Γ.reachIn_trans (D.Γ.reachIn_of_adj (D.Γ.adj_symm hyz)
      (show z ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} from
        ⟨D.Γ.adj_mem' hyz, hzω, hzs⟩) (hRmem y hy)) hy
  have hxv : x ∈ D.Γ.verts := (Finset.mem_sdiff.1 hxS).1
  have hxnS : x ∉ L.S := (Finset.mem_sdiff.1 hxS).2
  have hxR : ¬ D.ReachOff {z | z ∈ P'.sel} x (D.t ⟨m, by omega⟩) :=
    hsep x hxseg (fun h => hxnS (hselS x h))
  have hωS : D.ω ∈ L.S := by rw [← hEω]; exact L.ω_mem_S
  have hCA : ∀ w ∈ D.Γ.comp L.S x, D.ReachOff {z | z ∈ P'.sel} x w := by
    intro w hw
    refine D.Γ.reachIn_mono ?_ (D.Γ.mem_comp.1 hw).2
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
    exact ⟨hz1, fun h => hz2 (h ▸ hωS), fun h => hz2 (hselS z h)⟩
  have hCR : ∀ w ∈ D.Γ.comp L.S x, ¬ D.ReachOff {z | z ∈ P'.sel} w (D.t ⟨m, by omega⟩) :=
    fun w hw h => hxR (D.Γ.reachIn_trans (hCA w hw) h)
  by_cases hxPd : x ∈ Pd
  · -- 悬挂点：分支或只附着于根，或含根（根在 `Q` 上，能走到 `t m`，不可能）
    rcases hhang.att_of_mem hSPd (show x ∈ (↑Pd : Set V) from hxPd) with h | h
    · exact (Finset.card_le_card h).trans (by simp)
    · exact absurd (hQR _ (hrt x hxPd).1) (hCR _ h)
  /- `x` 在旧图中 -/
  have hxL : x ∈ E.Lset := by
    obtain ⟨i, hi⟩ := hfree x hxv (fun h => hxnS (h ▸ hωS))
    have key : ∀ y, D.ReachOff ∅ (D.t i) y →
        D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) ∨ y ∈ E.Lset ∨ y ∈ Pd := by
      intro y hy
      unfold PDisc.ReachOff PGraph.ReachIn at hy
      induction hy with
      | refl =>
        by_cases him : (i : ℕ) < m
        · exact Or.inr (Or.inl (by rw [← hEt]; exact E.peel_t_mem_Lset i him))
        · left
          apply hQR
          have hi2 := i.isLt
          rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
          · have e' : i = ⟨m, by omega⟩ := Fin.ext e
            rw [e', ← hEt]; exact E.hQ.first_mem
          · have e' : i = ⟨m + 1, by omega⟩ := Fin.ext e
            rw [e', ← hEt]; exact E.hQ.last_mem
      | @tail b c _ hbc ih =>
        obtain ⟨hbcadj, -, hc⟩ := hbc
        have hcω : c ≠ D.ω := hc.2.1
        rcases ih with hb | hb | hb
        · by_cases hcs : c ∈ P'.sel
          · exact Or.inr (Or.inl (hselL c hcs))
          · exact Or.inl (hRadj b c hbcadj hcω hcs hb)
        · by_cases hcQ : c ∈ E.Q
          · exact Or.inl (hQR c hcQ)
          by_cases hcP : c ∈ Pd
          · exact Or.inr (Or.inr hcP)
          exact Or.inr (Or.inl (hLadj b hb c hbcadj hcω hcQ hcP))
        · by_cases hcP : c ∈ Pd
          · exact Or.inr (Or.inr hcP)
          rcases ((hrt b hb).2 b (D.Γ.reachIn_refl _ _)).2 c hbcadj with h | h
          · exact absurd h hcP
          · left; rw [h]; exact hQR _ (hrt b hb).1
    rcases key x hi with h | h | h
    · exact absurd h hxR
    · exact h
    · exact absurd h hxPd
  /- `x` 的分支整个在旧图中 -/
  have hCL : ∀ w, D.Γ.ReachIn ↑(D.Γ.verts \ L.S) x w → w ∈ E.Lset := by
    intro w hr
    unfold PGraph.ReachIn at hr
    induction hr with
    | refl => exact hxL
    | @tail b c hb hbc ih =>
      have hcC : c ∈ D.Γ.comp L.S x :=
        D.Γ.mem_comp.2 ⟨hbc.2.2, Relation.ReflTransGen.tail hb hbc⟩
      obtain ⟨-, hcS⟩ := Finset.mem_sdiff.1 hbc.2.2
      have hcω : c ≠ D.ω := fun h => hcS (h ▸ hωS)
      have hcQ : c ∉ E.Q := fun h => hCR c hcC (hQR c h)
      have hcP : c ∉ Pd := by
        intro hcP
        rcases ((hrt c hcP).2 c (D.Γ.reachIn_refl _ _)).2 b (D.Γ.adj_symm hbc.1) with h | h
        · exact (hLv b ih).2 h
        · exact E.peel_Lset_not_Q ih (by rw [h]; exact (hrt c hcP).1)
      exact hLadj b ih c hbc.1 hcω hcQ hcP
  have hxW : x ∈ E.W := E.peel_mem_W.2 (Or.inr hxL)
  have hP'S : ∀ z, z ∈ P'.S ↔ z = E.D.ω ∨ z ∈ P'.sel := fun z => P'.mem_S
  have hxP'S : x ∉ P'.S := by
    intro h
    rcases (hP'S x).1 h with h | h
    · exact E.peel_Lset_ne hxL h
    · exact hxnS (hselS x h)
  /- 附着点都在旧路上，且在旧盘中也是附着点 -/
  have hatt : D.Γ.att L.S x ⊆ E.old.Γ.att P'.S x := by
    intro p hp
    obtain ⟨hpS, w, hwC, hwp⟩ := D.Γ.mem_att.1 hp
    have hwL : w ∈ E.Lset := hCL w (D.Γ.mem_comp.1 hwC).2
    have hwA : w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ P'.sel := by
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 (D.Γ.comp_subset _ _ hwC)
      exact ⟨hw1, fun h => hw2 (h ▸ hωS), fun h => hw2 (hselS w h)⟩
    have hpsel : p ∈ P'.sel := by
      rcases hSdesc p hpS with h | h | h
      · exfalso
        apply L'.ω_not_mem_att x
        rw [hL'S, ← h]; exact hp
      · exact h
      · by_contra hpn
        apply hCR w hwC
        have hpv : p ∈ E.D.Γ.verts := (L.isPath ⟨m, by omega⟩).mem_verts h
        have hpω : p ≠ D.ω := by rw [← hEω]; exact fun e => L.avoid _ (e ▸ h)
        have hRp : D.ReachOff {z | z ∈ P'.sel} p (D.t ⟨m, by omega⟩) := by
          by_cases hpQ : p ∈ E.Q
          · exact hQR p hpQ
          rcases hLnew p h with hq | hnL | ⟨-, w', hw', q, hq, hw'q⟩
          · exact absurd hq hpQ
          · exact absurd (hLadj w hwL p hwp hpω hpQ ((hEv p).1 hpv).2) hnL
          · have hr := hOD.reachIn (E.old.Γ.mem_comp.1 hw').2
            have hr' : D.ReachOff {z | z ∈ P'.sel} p w' := by
              refine D.Γ.reachIn_mono ?_ hr
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
              exact ⟨hOD.1 hz1, fun e => hz2 ((hP'S z).2 (Or.inl (e.trans hEω.symm))),
                fun e => hz2 ((hP'S z).2 (Or.inr e))⟩
            have hw'A : w' ∈ D.Γ.verts ∧ w' ≠ D.ω ∧ w' ∉ P'.sel :=
              D.Γ.reachIn_mem_of_mem hr'
                (show p ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} from
                  ⟨((hEv p).1 hpv).1, hpω, hpn⟩)
            exact D.Γ.reachIn_trans hr'
              (hRadj q w' (D.Γ.adj_symm (hEind.adj hw'q)) hw'A.2.1 hw'A.2.2 (hQR q hq))
        exact hRadj p w (D.Γ.adj_symm hwp) hwA.2.1 hwA.2.2 hRp
    have hpL := hselL p hpsel
    refine E.old.Γ.mem_att.2 ⟨(hP'S p).2 (Or.inr hpsel), w, ?_, ?_⟩
    · have hCW : ∀ z ∈ D.Γ.comp L.S x, z ∈ E.old.Γ.verts \ P'.S := by
        intro z hz
        have hzL := hCL z (D.Γ.mem_comp.1 hz).2
        refine Finset.mem_sdiff.2 ⟨E.peel_mem_W.2 (Or.inr hzL), fun h => ?_⟩
        rcases (hP'S z).1 h with h | h
        · exact E.peel_Lset_ne hzL h
        · exact (D.Γ.not_mem_of_mem_comp hz) (hselS z h)
      refine E.old.Γ.mem_comp.2 ⟨hCW w hwC, ?_⟩
      have h1 := D.Γ.reachIn_comp (D.Γ.mem_comp.1 hwC).2
      have h2 := hOD.reachIn_of h1 (fun z hz => (Finset.mem_sdiff.1 (hCW z hz)).1)
      exact E.old.Γ.reachIn_mono (fun z hz => hCW z hz) h2
    · exact (hOI.2 w p).2 ⟨(hEa w p).2 ⟨hwp, (hLv w hwL).2, (hLv p hpL).2⟩,
        E.peel_mem_W.2 (Or.inr hwL), E.peel_mem_W.2 (Or.inr hpL)⟩
  /- `x` 在旧盘的第 `j` 段上露出 -/
  have hxsegE : x ∈ E.D.seg (Fin.castLE (by omega) j) := by
    obtain ⟨hxω, hxf⟩ := hxseg
    have hjm : ((Fin.castLE (by omega) j : Fin (m + 2)) : ℕ) < m := j.isLt
    obtain ⟨w0, hw0⟩ := E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hxW
      (E.peel_Lset_ne hxL)
    have hxdeg : ∃ w, E.D.Γ.adj x w := ⟨w0, hw0.1⟩
    have hconn : E.D.Γ.ReachIn ↑E.D.Γ.verts (E.D.t (Fin.castLE (by omega) j)) x := by
      have h1 := E.D.Γ.reachIn_of_restrict _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W
        E.peel_hcon ((E.t_mem_W (Fin.castLE (by omega) j)).2 hjm))
      have h2 := E.D.Γ.reachIn_of_restrict _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W
        E.peel_hcon hxW)
      exact E.D.Γ.reachIn_mono (fun z hz => E.W_sub hz)
        (E.D.Γ.reachIn_trans h1 (E.D.Γ.reachIn_symm h2))
    refine ⟨by rw [hEω]; exact hxω, ?_⟩
    show E.D.Γ.OnFace (E.D.t (Fin.castLE (by omega) j)) E.D.ω x
    rw [hEΓ] at hconn hxdeg ⊢
    rw [hEt] at hconn ⊢
    rw [hEω]
    have h0 : D.Γ.adj (D.t (Fin.castLE (by omega) j)) D.ω := D.Γ.adj_symm (D.t_adj _)
    have hωP : D.ω ∉ Pd := fun h => (hPd _ h).2.1 rfl
    obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hxf
    exact D.Γ.merged_onFace _ h0
      ⟨h0, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h0, hPdt _⟩, Finset.mem_sdiff.2 ⟨D.ω_mem, hωP⟩⟩
      PGraph.Merged.base hu (Finset.mem_sdiff.2 ⟨hxv, hxPd⟩) hxdeg hconn
  have hxold : x ∈ E.old.seg j :=
    E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
      E.peel_hcon hxW (Fin.castLE (by omega) j) hj hxsegE
  exact (Finset.card_le_card hatt).trans
    ((E.old.Γ.controls_iff.1 hCj) x hxold (Finset.mem_sdiff.2 ⟨hxW, hxP'S⟩))

end PDisc

end GNW
