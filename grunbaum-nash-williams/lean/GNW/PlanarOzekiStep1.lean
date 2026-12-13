module

public import GNW.PlanarOzekiExpose
public import GNW.PlanarOzekiGen

@[expose] public section

/-!
# Ozeki 定理 2 (I) 的 2 连通情形：第一步与 Claim 3

外圈是半边 `(u0, v0)` 所在的长 `n` 的面圈，`c t = faceSeq u0 v0 t`。约定 `x = c 0`，
`S = C[x, u1] = c 0 .. c j`（`P.outerSeg u0 v0 j`），`u2 = c (j+1)`（`j + 1 < n`）。

* `ozeki_step1`：`y` 在 `G − S` 中 `u2` 所在的分支 `K` 里（`y ≠ u2`）时，取 `H`（`K` 的诱导子图）、
  `w = c tw`（`j+1 ≤ tw < n`，`H` 中有经过它的 `u2`–`y` 路，且 `tw` 最大），用 Ozeki (I)（经过外面一点的
  版本，`OzekiGProp`）在 `H` 中取经过 `w` 的 `C_H`-Tutte 路 `T`。结果放在结构 `OzStep1` 里：
  (T1) `G − (S ∪ T)` 的分支在 `T` 上至多 3 个附着点；(T2) 在 `S` 上有附着点或含外面上一点的分支，
  在 `T` 上至多 2 个附着点（Claim 3 第一句）。
* `OzStep1.claim3_far`：含 `c t'`（`tw < t' < n`）的分支在 `T` 上至多 1 个附着点（`tw` 的最大性）。
* `OzStep1.claim3`：在 `S` 上有附着点、且含 `C[u2, x)` 上一点 `c t'`（`j+1 ≤ t' < n`）的分支，
  在 `T` 上至多 1 个附着点（Claim 3 第二句；`t' < tw` 的情形由外圈不交叉排除，`claim3_near`）。

所有者：b 组 O（O1）。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 路的替换 -/

/-- 路 `T` 上两点 `p ≠ q` 之间换成另一条路 `M`（`M` 与 `T` 只交于 `p`、`q`）。 -/
lemma splice {T M : List V} {a b p q : V} (hT : P.IsPathFT T a b) (hp : p ∈ T) (hq : q ∈ T)
    (hpq : p ≠ q) (hM : P.IsPathFT M p q) (hMT : ∀ v ∈ M, v ∈ T → v = p ∨ v = q) :
    ∃ T', P.IsPathFT T' a b ∧ (∀ v ∈ M, v ∈ T') ∧ ∀ v ∈ T', v ∈ T ∨ v ∈ M := by
  have key : ∀ {T : List V} {a b : V} (A B : List V), P.IsPathFT T a b → T = A ++ p :: B →
      q ∈ B → (∀ v ∈ M, v ∈ T → v = p ∨ v = q) →
      ∃ T', P.IsPathFT T' a b ∧ (∀ v ∈ M, v ∈ T') ∧ ∀ v ∈ T', v ∈ T ∨ v ∈ M := by
    intro T a b A B hT hTe hqB hMT
    obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hqB
    subst hTe
    have h1 : P.IsPathFT (A ++ [p]) a p := hT.split.1
    have hT2 := hT.split.2
    have h3 : P.IsPathFT (q :: B2) q b := by
      have e : p :: (B1 ++ q :: B2) = (p :: B1) ++ q :: B2 := rfl
      rw [e] at hT2; exact hT2.split.2
    have hnd := hT.isPath.nodup
    have hd1 := List.disjoint_of_nodup_append hnd
    have hnd2 := (List.nodup_append.1 hnd).2.1
    have hpB : p ∉ B1 ++ q :: B2 := (List.nodup_cons.1 hnd2).1
    have hqA : q ∉ A := fun h => hd1 h (List.mem_cons_of_mem _ hqB)
    have hAM := P.isPathFT_append h1 hM (by
      intro v hv1 hv2
      rcases hMT v hv2 (by
        rcases List.mem_append.1 hv1 with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self) with h | h
      · exact h
      · exfalso; subst h
        rcases List.mem_append.1 hv1 with h | h
        · exact hqA h
        · exact hpq (List.mem_singleton.1 h).symm)
    have hfin := P.isPathFT_append hAM h3 (by
      intro v hv1 hv2
      have hvT : v ∈ A ++ p :: (B1 ++ q :: B2) := by
        rcases List.mem_cons.1 hv2 with h | h
        · rw [h]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hqB)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      rcases List.mem_append.1 hv1 with h | h
      · exfalso
        rcases List.mem_append.1 h with h | h
        · exact hd1 h (by
            rcases List.mem_cons.1 hv2 with h' | h'
            · rw [h']; exact List.mem_cons_of_mem _ hqB
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h')))
        · rw [List.mem_singleton.1 h] at hv2
          exact hpB (List.mem_append_right _ hv2)
      · rcases hMT v (List.mem_of_mem_tail h) hvT with h' | h'
        · exfalso; rw [h'] at hv2; exact hpB (List.mem_append_right _ hv2)
        · exact h')
    refine ⟨_, hfin, ?_, ?_⟩
    · intro v hv
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hM.2.1
      rw [ht] at hv
      rcases List.mem_cons.1 hv with h | h
      · rw [h]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton_self _)))
      · rw [ht]; exact List.mem_append_left _ (List.mem_append_right _ h)
    · intro v hv
      rcases List.mem_append.1 hv with h | h
      · rcases List.mem_append.1 h with h | h
        · left
          rcases List.mem_append.1 h with h | h
          · exact List.mem_append_left _ h
          · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
        · right; exact List.mem_of_mem_tail h
      · left
        exact List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  obtain ⟨A, B, hTe⟩ := List.append_of_mem hp
  have hqAB : q ∈ A ∨ q ∈ B := by
    rw [hTe] at hq
    rcases List.mem_append.1 hq with h | h
    · exact Or.inl h
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hpq
      · exact Or.inr h
  rcases hqAB with hqA | hqB
  · have hTr : T.reverse = B.reverse ++ p :: A.reverse := by rw [hTe]; simp
    obtain ⟨T', hT', hM', hT'T⟩ := key B.reverse A.reverse hT.reverse hTr
      (List.mem_reverse.2 hqA) (fun v hv hvT => hMT v hv (List.mem_reverse.1 hvT))
    refine ⟨T'.reverse, hT'.reverse, fun v hv => List.mem_reverse.2 (hM' v hv), ?_⟩
    intro v hv
    rcases hT'T v (List.mem_reverse.1 hv) with h | h
    · exact Or.inl (List.mem_reverse.1 h)
    · exact Or.inr h
  · exact key A B hT hTe hqB hMT

/-! ## 外圈 `C[u2, x)` 在 `u2` 所在的分支里 -/

section Arc

variable {P} {u0 v0 : V} {n : ℕ}

lemma faceSeq_not_mem_outerSeg (hC : P.IsFaceCycle u0 v0 n) {j t : ℕ} (hjt : j < t)
    (htn : t < n) : P.faceSeq u0 v0 t ∉ P.outerSeg u0 v0 j := by
  intro h
  obtain ⟨i, hi, he⟩ := P.mem_outerSeg.1 h
  have := faceCycle_win hC (s := i) (t := t) (by omega) (by omega) he
  omega

lemma faceSeq_mem_verts (hC : P.IsFaceCycle u0 v0 n) (t : ℕ) : P.faceSeq u0 v0 t ∈ P.verts :=
  P.adj_mem (P.adj_faceSeq hC.1 t)

lemma faceSeq_mem_compSeg (hC : P.IsFaceCycle u0 v0 n) {j t : ℕ} (hjt : j < t) (htn : t < n) :
    P.faceSeq u0 v0 t ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : t = j
    · subst ht
      exact P.mem_comp_self (Finset.mem_sdiff.2 ⟨faceSeq_mem_verts hC _,
        faceSeq_not_mem_outerSeg hC (by omega) htn⟩)
    · exact P.mem_comp_of_adj (ih (by omega) (by omega)) (P.adj_faceSeq hC.1 t)
        (faceSeq_not_mem_outerSeg hC (by omega) htn)

end Arc

/-! ## 第一步的数据 -/

/-- Ozeki 第一步的结果（见文件说明）。`S = P.outerSeg u0 v0 j`，`K = P.comp S (c (j+1))`。 -/
structure OzStep1 where
  u0 : V
  v0 : V
  n : ℕ
  j : ℕ
  tw : ℕ
  y : V
  T : List V
  hC : P.IsFaceCycle u0 v0 n
  hjn : j + 1 < n
  hT : P.IsPathFT T (P.faceSeq u0 v0 (j + 1)) y
  hTK : ∀ z ∈ T, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))
  hw : P.faceSeq u0 v0 tw ∈ T
  htw1 : j + 1 ≤ tw
  htwn : tw < n
  /-- `tw` 最大：`H` 中没有经过 `c t'`（`tw < t' < n`）的 `u2`–`y` 路。 -/
  hmax : ∀ t', tw < t' → t' < n → ¬ ∃ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y ∧
    (∀ z ∈ l, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))) ∧ P.faceSeq u0 v0 t' ∈ l
  /-- (T1)。 -/
  hT1 : ∀ w ∈ P.verts \ (P.outerSeg u0 v0 j ∪ T.toFinset),
    (P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w \ P.outerSeg u0 v0 j).card ≤ 3
  /-- (T2)（Claim 3 第一句）。 -/
  hT2 : ∀ w ∈ P.verts \ (P.outerSeg u0 v0 j ∪ T.toFinset),
    ((∃ p ∈ P.outerSeg u0 v0 j, p ∈ P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w) ∨
      ∃ z ∈ P.comp (P.outerSeg u0 v0 j ∪ T.toFinset) w, P.OnFace u0 v0 z) →
    (P.att (P.outerSeg u0 v0 j ∪ T.toFinset) w \ P.outerSeg u0 v0 j).card ≤ 2
  /-- `|T| ≥ 3`，或 `T = u2 y` 且 `u2y` 是 `H` 的割边（`K` 中 `u2` 到 `y` 的路都经过边 `u2y`）。 -/
  hlen : 3 ≤ T.length ∨ (T = [P.faceSeq u0 v0 (j + 1), y] ∧
    ∀ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y →
      (∀ z ∈ l, z ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))) →
      UsesEdge l (P.faceSeq u0 v0 (j + 1)) y)
  hyu : y ≠ P.faceSeq u0 v0 (j + 1)
  /-- `y` 在外圈上：`y = c ty`，`j + 1 < ty < n`。 -/
  ty : ℕ
  hty : j + 1 < ty ∧ ty < n
  hyc : P.faceSeq u0 v0 ty = y

/-! ## 删去一条边 -/

/-- 删去边 `ab` 的子图数据（与 `deleteEdge` 相同）。 -/
noncomputable def delEdgeData (a b : V) : P.SubData where
  W := P.verts
  K := fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  K_symm := fun ⟨h, hn⟩ => ⟨P.adj_symm h, fun h' => hn (by tauto)⟩
  K_adj := fun h => h.1
  K_mem := fun h => P.adj_mem h.1
  W_sub := subset_rfl

lemma delEdgeData_eq (a b : V) : P.restrict (P.delEdgeData a b) = P.deleteEdge a b := rfl

/-- `a`、`b` 都在 `S` 中时，删去边 `ab` 不改变 `G − S` 的分支与附着点。 -/
lemma delEdge_comp_att {a b : V} (hab : P.adj a b) {S : Finset V} (ha : a ∈ S) (hb : b ∈ S)
    {u : V} (hu : u ∈ P.verts \ S) :
    P.comp S u = (P.restrict (P.delEdgeData a b)).comp S u ∧
      P.att S u = (P.restrict (P.delEdgeData a b)).att S u := by
  have hX : ({a, b} : Finset V) ⊆ (P.delEdgeData a b).W := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact P.adj_mem hab
    · rw [Finset.mem_singleton.1 hz]; exact P.adj_mem' hab
  have hbd : ∀ {a' b'}, P.adj a' b' → a' ∈ (P.delEdgeData a b).W → a' ∉ ({a, b} : Finset V) →
      (P.delEdgeData a b).K a' b' := by
    intro a' b' h _ ha'
    refine ⟨h, ?_⟩
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact ha' (Finset.mem_insert_self _ _)
    · exact ha' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hXS : ({a, b} : Finset V) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.1 hz]; exact hb
  obtain ⟨h1, h2⟩ := P.comp_att_restrict (P.delEdgeData a b) {a, b} hX hbd hXS hu
  have hc : ∀ z ∈ (P.restrict (P.delEdgeData a b)).verts, z ∈ S ∩ (P.delEdgeData a b).W ↔ z ∈ S := by
    intro z hz; rw [Finset.mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  rw [(P.restrict _).comp_congr hc] at h1
  rw [(P.restrict _).att_congr hc] at h2
  exact ⟨h1, h2⟩

/-- 连通图中 `pq` 不是割边（有不经边 `pq` 的 `p`–`q` 路）时，删去 `pq` 后仍连通，
外面上的点仍在同一个面上，于是可在 `G − pq` 中用 (I) 取至少 3 点的 Tutte 路。 -/
theorem tutte_avoid_edge {a0 b0 p q : V} (hab0 : P.adj a0 b0)
    (hconn : ∀ z ∈ P.verts, P.ReachIn ↑P.verts p z) (hp : P.OnFace a0 b0 p) (hq : q ∈ P.verts)
    (hqf : P.OnFace a0 b0 q)
    (hpq : P.adj p q) {l : List V} (hl : P.IsPathFT l p q) (hlu : ¬ UsesEdge l p q)
    (hG : OzekiGProp (P.restrict (P.delEdgeData p q))) :
    ∃ T, P.IsPathFT T p q ∧ 3 ≤ T.length ∧ P.IsTutte T.toFinset ∧
      P.Controls T.toFinset {z | P.OnFace a0 b0 z} := by
  have hl' : (P.restrict (P.delEdgeData p q)).IsPathFT l p q := by
    rw [delEdgeData_eq, deleteEdge_isPathFT_iff]; exact ⟨hl, hlu⟩
  have hrpq : (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts p q :=
    hl'.reachIn (fun z hz => hl.mem_verts hz)
  -- 删边后仍连通
  have hconn' : ∀ z ∈ P.verts, (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts p z := by
    intro z hz
    have h := hconn z hz
    unfold ReachIn at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpb hbc ih =>
      have ih' := ih (P.reachIn_mem_of_mem hpb (hl.first_mem_verts))
      by_cases hK : (P.delEdgeData p q).K b c
      · exact Relation.ReflTransGen.tail ih' ⟨hK, hbc.2.1, hbc.2.2⟩
      · have hbc' : (b = p ∧ c = q) ∨ (b = q ∧ c = p) := by
          by_contra hn; exact hK ⟨hbc.1, hn⟩
        rcases hbc' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hrpq
        · exact Relation.ReflTransGen.refl
  have hpv : p ∈ P.verts := P.adj_mem hpq
  have hnbr : ∀ z ∈ P.verts, ∃ w, (P.delEdgeData p q).K z w := by
    intro z hz
    have : ∃ t, z ≠ t ∧ (P.restrict (P.delEdgeData p q)).ReachIn ↑P.verts z t := by
      by_cases hzp : z = p
      · subst hzp; exact ⟨q, P.adj_ne hpq, hrpq⟩
      · exact ⟨p, hzp, (P.restrict _).reachIn_symm (hconn' z hz)⟩
    obtain ⟨t, hne, hr⟩ := this
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc.1⟩
  obtain ⟨u, hu⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hp
  obtain ⟨p1, hK, hM⟩ := P.exists_kept_merged _ hab0 hu (hnbr p hpv)
  obtain ⟨T, hT, -, hTt, hTc⟩ := hG.apply OzReq.none (u0 := p) (v0 := p1) (x := p) (y := q) hK
    ⟨0, rfl⟩ hq (by
      obtain ⟨u', hu'⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hqf
      exact P.merged_onFace _ hab0 hK hM hu' hq (hnbr q hq) (hconn' q hq))
    (P.adj_ne hpq) trivial ⟨l, hl', trivial⟩
  have hT' : P.IsPathFT T p q ∧ ¬ UsesEdge T p q := by
    rw [delEdgeData_eq, deleteEdge_isPathFT_iff] at hT; exact hT
  have hpT : p ∈ T.toFinset := List.mem_toFinset.2 hT'.1.first_mem
  have hqT : q ∈ T.toFinset := List.mem_toFinset.2 hT'.1.last_mem
  refine ⟨T, hT'.1, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hT'.1.2.1
    rcases t with _ | ⟨b, t⟩
    · exfalso; have := hT'.1.2.2; rw [ht] at this; simp at this; exact P.adj_ne hpq this
    · rcases t with _ | ⟨c, t⟩
      · exfalso
        have hb := hT'.1.2.2; rw [ht] at hb; simp at hb
        apply hT'.2; rw [ht, hb]; exact Or.inl (List.infix_refl _)
      · rw [ht]; simp
  · intro u hu
    rw [(P.delEdge_comp_att hpq hpT hqT hu).2]
    exact hTt u hu
  · intro u hu ⟨w, hw, hwC⟩
    obtain ⟨hc, ha⟩ := P.delEdge_comp_att hpq hpT hqT hu
    rw [ha]
    rw [hc] at hw
    have hwv : w ∈ P.verts := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset _ u hw)).1
    obtain ⟨u', hu'⟩ := P.onFace_merged (P.delEdgeData p q) hab0 hwC
    exact hTc u hu ⟨w, hw, P.merged_onFace _ hab0 hK hM hu' hwv (hnbr w hwv) (hconn' w hwv)⟩

/-- 把 `C`-Tutte 路改成至少 3 点，除非 `pq` 是割边（要求经过的点 `w` 在原路上，原路只有 `p`、`q` 时
`w ∈ {p, q}`，新路仍经过它）。 -/
theorem tutte_three_or_cut {a0 b0 p q w : V} (hab0 : P.adj a0 b0)
    (hconn : ∀ z ∈ P.verts, P.ReachIn ↑P.verts p z) (hp : P.OnFace a0 b0 p)
    (hqf : P.OnFace a0 b0 q)
    (hG : OzekiGProp (P.restrict (P.delEdgeData p q))) {T0 : List V}
    (hT0 : P.IsPathFT T0 p q) (hpq : p ≠ q) (hw : w ∈ T0) (hT0t : P.IsTutte T0.toFinset)
    (hT0c : P.Controls T0.toFinset {z | P.OnFace a0 b0 z}) :
    ∃ T, P.IsPathFT T p q ∧ w ∈ T ∧ P.IsTutte T.toFinset ∧
      P.Controls T.toFinset {z | P.OnFace a0 b0 z} ∧
      (3 ≤ T.length ∨ (T = [p, q] ∧ ∀ l, P.IsPathFT l p q → UsesEdge l p q)) := by
  by_cases h3 : 3 ≤ T0.length
  · exact ⟨T0, hT0, hw, hT0t, hT0c, Or.inl h3⟩
  have hT0e : T0 = [p, q] := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hT0.2.1
    rcases t with _ | ⟨b, t⟩
    · exfalso; have := hT0.2.2; rw [ht] at this; simp at this; exact hpq this
    · rcases t with _ | ⟨c, t⟩
      · have hb := hT0.2.2; rw [ht] at hb; simp at hb; rw [ht, hb]
      · exfalso; rw [ht] at h3; simp at h3
  by_cases hcut : ∀ l, P.IsPathFT l p q → UsesEdge l p q
  · exact ⟨T0, hT0, hw, hT0t, hT0c, Or.inr ⟨hT0e, hcut⟩⟩
  push_neg at hcut
  obtain ⟨l, hl, hlu⟩ := hcut
  have hpq' : P.adj p q := by
    have := hT0.1.isChain; rw [hT0e] at this; exact List.isChain_pair.1 this
  obtain ⟨T, hT, hT3, hTt, hTc⟩ := P.tutte_avoid_edge hab0 hconn hp (P.adj_mem' hpq') hqf hpq' hl hlu hG
  refine ⟨T, hT, ?_, hTt, hTc, Or.inl hT3⟩
  rw [hT0e] at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact hT.first_mem
  · rw [List.mem_singleton.1 hw]; exact hT.last_mem

/-! ## `G − (S ∪ T)` 与 `H − T` -/

section Sdiff

variable {P} {Z : Finset V} {u : V}

/-- `w ∈ K \ T`：`G − (Z ∪ T)` 中 `w` 的分支在 `T` 上的附着点就是 `H − T` 中的附着点。 -/
lemma att_union_sdiff {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V} (hw : w ∈ P.comp Z u)
    (hwT : w ∉ T) :
    P.att (Z ∪ T) w \ Z =
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w := by
  ext p
  rw [Finset.mem_sdiff, att_union_iff hT hw hwT]
  constructor
  · rintro ⟨h | h, hpZ⟩
    · exact absurd h.1 hpZ
    · exact h
  · intro h
    refine ⟨Or.inr h, fun hpZ => ?_⟩
    exact P.not_mem_comp_of_mem hpZ (hT ((P.restrict _).att_subset T w h))

end Sdiff

/-- Ozeki 第一步：取 `H`、`w`、`T_H`。`hG` 是对点数更少的图的 (I) 一般形式（由 `ozekiG_of_IH` 得到）。 -/
theorem ozeki_step1 (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {j : ℕ} (hjn : j + 1 < n) {y : V}
    (hy : y ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
    (hyu : y ≠ P.faceSeq u0 v0 (j + 1)) (hyf : P.OnFace u0 v0 y) :
    ∃ X : P.OzStep1, X.u0 = u0 ∧ X.v0 = v0 ∧ X.n = n ∧ X.j = j ∧ X.y = y := by
  have h0 : P.adj u0 v0 := hC.1
  have hu2K : P.faceSeq u0 v0 (j + 1) ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) :=
    faceSeq_mem_compSeg hC (by omega) hjn
  have hZ : ∀ p ∈ P.outerSeg u0 v0 j, P.OnFace u0 v0 p := P.outerSeg_onFace
  have hcard : 2 ≤ (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))).card := by
    have hsub : ({P.faceSeq u0 v0 (j + 1), y} : Finset V) ⊆
        P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hu2K
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hyu)] at this
    exact this
  have hcardH : (P.restrict (P.indData (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
      (P.comp_subset_verts _ _))).verts.card < P.verts.card := by
    show (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1))).card < P.verts.card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (P.comp_subset_verts _ _)]
    refine ⟨P.faceSeq u0 v0 0, faceSeq_mem_verts hC 0, ?_⟩
    exact P.not_mem_comp_of_mem (P.mem_outerSeg.2 ⟨0, Nat.zero_le _, rfl⟩)
  -- `H` 的外面
  obtain ⟨a, b, hab, hM⟩ := compGraph_base h0 hZ hcard
    ⟨_, hu2K, Or.inl ⟨j + 1, rfl⟩⟩
  have hface := compGraph_face h0 hZ hcard hab hM
  -- `w` 的选取
  set K := P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) with hKdef
  let Good : ℕ → Prop := fun t => ∃ l, P.IsPathFT l (P.faceSeq u0 v0 (j + 1)) y ∧
    (∀ z ∈ l, z ∈ K) ∧ P.faceSeq u0 v0 t ∈ l
  have hgood0 : Good (j + 1) := by
    obtain ⟨l, hl, hlK⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hu2K hy)
      (P.mem_verts_of_mem_comp hu2K) hu2K
    exact ⟨l, hl, hlK, hl.first_mem⟩
  have hFne : ((Finset.Ico (j + 1) n).filter Good).Nonempty :=
    ⟨j + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hjn⟩, hgood0⟩⟩
  set tw := ((Finset.Ico (j + 1) n).filter Good).max' hFne with htwdef
  have htwF := Finset.max'_mem _ hFne
  rw [← htwdef, Finset.mem_filter, Finset.mem_Ico] at htwF
  obtain ⟨⟨htw1, htwn⟩, l0, hl0, hl0K, hwl0⟩ := htwF
  have hmax : ∀ t', tw < t' → t' < n → ¬ Good t' := by
    intro t' h1 h2 hg
    have : t' ≤ tw := Finset.le_max' _ t' (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h2⟩, hg⟩)
    omega
  have hwK : P.faceSeq u0 v0 tw ∈ K := hl0K _ hwl0
  -- `H` 中经过 `w` 的 `C_H`-Tutte 路
  obtain ⟨T0, hT0H, hT0w, hT0t, hT0c⟩ := (hG _ hcardH).apply (OzReq.vert (P.faceSeq u0 v0 tw))
    (u0 := a) (v0 := b) (x := P.faceSeq u0 v0 (j + 1)) (y := y) hab
    (hface.1 _ hu2K (Or.inl ⟨j + 1, rfl⟩)) hy (hface.1 _ hy (Or.inl hyf)) (Ne.symm hyu)
    (hface.1 _ hwK (Or.inl ⟨tw, rfl⟩))
    ⟨l0, (P.ind_isPathFT_iff _ _).2 ⟨hl0, hl0K⟩, hwl0⟩
  -- `|T| ≥ 3`，或 `u2y` 是 `H` 的割边
  obtain ⟨T, hTH, hTw, hTt, hTc, hlenH⟩ :=
    (P.restrict (P.indData (P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)))
      (P.comp_subset_verts _ _))).tutte_three_or_cut hab
      (fun z hz => compGraph_reachIn hu2K hz) (hface.1 _ hu2K (Or.inl ⟨j + 1, rfl⟩))
      (hface.1 _ hy (Or.inl hyf)) (hG _ hcardH) hT0H (Ne.symm hyu) hT0w hT0t hT0c
  obtain ⟨hT, hTK⟩ := (P.ind_isPathFT_iff _ _).1 hTH
  have hTK' : T.toFinset ⊆ K := fun z hz => hTK z (List.mem_toFinset.1 hz)
  -- `y = c ty`，`j + 1 < ty < n`
  obtain ⟨ty, hty, hyc⟩ := faceCycle_idx hC hyf
  refine ⟨⟨u0, v0, n, j, tw, y, T, hC, hjn, hT, hTK, hTw, htw1, htwn, hmax, ?_, ?_, ?_, hyu,
    ty, ⟨?_, hty⟩, hyc⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro w hw
    have hwS := (Finset.mem_sdiff.1 hw).2
    rw [Finset.mem_union, not_or] at hwS
    by_cases hwK' : w ∈ K
    · rw [att_union_sdiff hTK' hwK' hwS.2]
      exact hTt w (Finset.mem_sdiff.2 ⟨hwK', hwS.2⟩)
    · have := att_union_subset_of_not_mem hTK' hwK'
      rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
  · intro w hw hB
    have hwS := (Finset.mem_sdiff.1 hw).2
    rw [Finset.mem_union, not_or] at hwS
    by_cases hwK' : w ∈ K
    · rw [att_union_sdiff hTK' hwK' hwS.2]
      exact claim3_first h0 hZ hcard hab hM hTK' hTc hwK' hwS.2 hB
    · have := att_union_subset_of_not_mem hTK' hwK'
      rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp
  · rcases hlenH with h | ⟨he, hcut⟩
    · exact Or.inl h
    · exact Or.inr ⟨he, fun l hl hlK => hcut l ((P.ind_isPathFT_iff _ _).2 ⟨hl, hlK⟩)⟩
  · rcases Nat.lt_or_ge (j + 1) ty with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact P.not_mem_of_mem_comp hy (P.mem_outerSeg.2 ⟨ty, by omega, hyc⟩)
      · exact hyu (by rw [← hyc, h])

/-- 从 `a ∉ Z` 出发、不碰 `Z` 的路上的点都在 `G − Z` 中 `a` 的分支里。 -/
lemma path_mem_comp {l : List V} {a b : V} {Z : Finset V} (hl : P.IsPathFT l a b)
    (hZ : ∀ z ∈ l, z ∉ Z) : ∀ z ∈ l, z ∈ P.comp Z a := by
  intro z hz
  obtain ⟨l₁, l₂, rfl, h1, -⟩ := hl.exists_split hz
  refine P.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hl.mem_verts hz, hZ z hz⟩, h1.reachIn ?_⟩
  intro v hv
  have hv' : v ∈ l₁ ++ z :: l₂ := by
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hl.mem_verts hv', hZ v hv'⟩)

/-- 经过边 `ab` 的 `a`–`b` 简单路就是 `[a, b]`。 -/
lemma eq_pair_of_usesEdge {l : List V} {a b : V} (hl : P.IsPathFT l a b) (hab : a ≠ b)
    (hu : UsesEdge l a b) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  have hnd := List.nodup_cons.1 hl.isPath.nodup
  rcases hu with ⟨s, r, h⟩ | ⟨s, r, h⟩
  · rcases s with _ | ⟨c, s⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rcases r with _ | ⟨d, r⟩
      · rfl
      · exfalso
        have hl2 := hl.2.2
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl2
        have hb : b ∈ d :: r := List.mem_of_getLast? hl2
        exact (List.nodup_cons.1 hnd.2).1 hb
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hnd.1 (by simp)
  · rcases s with _ | ⟨c, s⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm hab
    · exfalso
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hnd.1 (by simp)

namespace OzStep1

variable {P} (X : P.OzStep1)

/-- 外圈第 `t` 个点。 -/
def c (t : ℕ) : V := P.faceSeq X.u0 X.v0 t

/-- `S = c 0 .. c j`。 -/
noncomputable def S : Finset V := P.outerSeg X.u0 X.v0 X.j

/-- `K`：`G − S` 中 `u2` 所在的分支。 -/
noncomputable def K : Finset V := P.comp X.S (X.c (X.j + 1))

/-- `R = S ∪ T`。 -/
noncomputable def R : Finset V := X.S ∪ X.T.toFinset

lemma T_sub_K : X.T.toFinset ⊆ X.K := fun z hz => X.hTK z (List.mem_toFinset.1 hz)

lemma c_mem_K {t : ℕ} (h1 : X.j < t) (h2 : t < X.n) : X.c t ∈ X.K :=
  faceSeq_mem_compSeg X.hC h1 h2

lemma not_mem_S_of_mem_K {z : V} (hz : z ∈ X.K) : z ∉ X.S := P.not_mem_of_mem_comp hz

/-- 分支 `G − R` 中 `w`（`∈ K`）的点都在 `K \ T` 里。 -/
lemma comp_sub_K {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T) {z : V} (hz : z ∈ P.comp X.R w) :
    z ∈ X.K ∧ z ∉ X.T := by
  have hwT' : w ∉ X.T.toFinset := by rwa [List.mem_toFinset]
  unfold R at hz
  rw [comp_union_eq (u := X.c (X.j + 1)) (Z := X.S) hwK hwT'] at hz
  have := (P.restrict _).comp_subset _ w hz
  rw [restrict_verts, indData_W, Finset.mem_sdiff, List.mem_toFinset] at this
  exact this

/-! ### 与 GNW/PlanarOzekiStep1G.lean 的写法对应 -/

lemma hTS : ∀ z ∈ X.T, z ∉ P.outerSeg X.u0 X.v0 X.j :=
  fun z hz => P.not_mem_of_mem_comp (X.hTK z hz)

lemma htw : X.j + 1 ≤ X.tw ∧ X.tw < X.n := ⟨X.htw1, X.htwn⟩

lemma hwT : P.faceSeq X.u0 X.v0 X.tw ∈ X.T := X.hw

lemma hyf : P.OnFace X.u0 X.v0 X.y := ⟨X.ty, X.hyc⟩

/-- (T2) 的另一种写法：分支与 `S` 相邻、或含外圈上的 `c t`（`j+1 < t < n`）。 -/
lemma hT2G : ∀ w ∈ P.verts \ (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset),
    (∃ z ∈ P.comp (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset) w,
      (∃ s ∈ P.outerSeg X.u0 X.v0 X.j, P.adj z s) ∨
      (∃ t, X.j + 1 < t ∧ t < X.n ∧ z = P.faceSeq X.u0 X.v0 t)) →
    (P.att (P.outerSeg X.u0 X.v0 X.j ∪ X.T.toFinset) w \ P.outerSeg X.u0 X.v0 X.j).card ≤ 2 := by
  rintro w hw ⟨z, hz, h⟩
  apply X.hT2 w hw
  rcases h with ⟨s, hs, hzs⟩ | ⟨t, -, -, rfl⟩
  · exact Or.inl ⟨s, hs, P.mem_att.2 ⟨Finset.mem_union_left _ hs, z, hz, hzs⟩⟩
  · exact Or.inr ⟨_, hz, ⟨t, rfl⟩⟩

/-- (T3)（`w` 的取法）：`G − S` 中没有从 `u2` 到 `y`、经过 `c t`（`tw < t < n`）的路。 -/
lemma hT3 : ∀ t, X.tw < t → t < X.n → ∀ l, P.IsPathFT l (P.faceSeq X.u0 X.v0 (X.j + 1)) X.y →
    (∀ z ∈ l, z ∉ P.outerSeg X.u0 X.v0 X.j) → P.faceSeq X.u0 X.v0 t ∉ l := by
  intro t h1 h2 l hl hlS hct
  exact X.hmax t h1 h2 ⟨l, hl, P.path_mem_comp hl hlS, hct⟩

/-- `|T| ≥ 3`，或 `G − S` 中从 `u2` 到 `y` 的路只有边 `u2 y`。 -/
lemma hlenG : 3 ≤ X.T.length ∨ ∀ l, P.IsPathFT l (P.faceSeq X.u0 X.v0 (X.j + 1)) X.y →
    (∀ z ∈ l, z ∉ P.outerSeg X.u0 X.v0 X.j) → l = [P.faceSeq X.u0 X.v0 (X.j + 1), X.y] := by
  rcases X.hlen with h | ⟨-, hcut⟩
  · exact Or.inl h
  · right
    intro l hl hlS
    exact P.eq_pair_of_usesEdge hl (Ne.symm X.hyu) (hcut l hl (P.path_mem_comp hl hlS))

/-- Claim 3（`tw` 的最大性）：`G − R` 中含 `c t'`（`tw < t' < n`）的分支（在 `K` 中）在 `T` 上
至多 1 个附着点。 -/
theorem claim3_far {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T) {t' : ℕ} (ht1 : X.tw < t')
    (ht2 : t' < X.n) (hct : X.c t' ∈ P.comp X.R w) : (P.att X.R w \ X.S).card ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.1 hlt
  -- 附着点在 `T` 上
  have hattT : ∀ z ∈ P.att X.R w \ X.S, z ∈ X.T ∧ ∃ d ∈ P.comp X.R w, P.adj d z := by
    intro z hz
    obtain ⟨hzR, hzS⟩ := Finset.mem_sdiff.1 hz
    obtain ⟨hzR', d, hd, hdz⟩ := P.mem_att.1 hzR
    unfold R at hzR'
    rcases Finset.mem_union.1 hzR' with h | h
    · exact absurd h hzS
    · exact ⟨List.mem_toFinset.1 h, d, hd, hdz⟩
  -- `s1`：`[tw, t']` 中最后一个落在 `T` 上的下标
  have hFne : ((Finset.Icc X.tw t').filter (fun s => X.c s ∈ X.T)).Nonempty :=
    ⟨X.tw, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, ht1.le⟩, X.hw⟩⟩
  set s1 := ((Finset.Icc X.tw t').filter (fun s => X.c s ∈ X.T)).max' hFne with hs1def
  have hs1F := Finset.max'_mem _ hFne
  rw [← hs1def, Finset.mem_filter, Finset.mem_Icc] at hs1F
  obtain ⟨⟨hs1a, hs1b⟩, hs1T⟩ := hs1F
  have hs1max : ∀ s, s1 < s → s ≤ t' → X.c s ∉ X.T := by
    intro s h1 h2 hs
    have : s ≤ s1 := Finset.le_max' _ s (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, hs⟩)
    omega
  have hctT : X.c t' ∉ X.T := (X.comp_sub_K hwK hwT hct).2
  have hs1t : s1 < t' := by
    rcases Nat.lt_or_eq_of_le hs1b with h | h
    · exact h
    · exfalso; rw [h] at hs1T; exact hctT hs1T
  -- `c r`（`s1 < r ≤ t'`）都在分支里
  have hE : ∀ r, s1 < r → r ≤ t' → X.c r ∈ P.comp X.R w := by
    intro r h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, r = t' - d := ⟨t' - r, by omega⟩
    induction d with
    | zero => simpa using hct
    | succ d ih =>
      have hd' : X.c (t' - d) ∈ P.comp X.R w := ih (by omega) (by omega)
      have hrS : X.c (t' - (d + 1)) ∉ X.S :=
        faceSeq_not_mem_outerSeg X.hC (by have := X.htw1; omega) (by omega)
      have hrT : X.c (t' - (d + 1)) ∉ X.T := hs1max _ h1 h2
      have hadj : P.adj (X.c (t' - d)) (X.c (t' - (d + 1))) := by
        have := P.adj_faceSeq X.hC.1 (t' - (d + 1))
        rw [show t' - (d + 1) + 1 = t' - d by omega] at this
        exact P.adj_symm this
      refine P.mem_comp_of_adj hd' hadj ?_
      unfold R; rw [Finset.mem_union, not_or, List.mem_toFinset]; exact ⟨hrS, hrT⟩
  -- 取一个不等于 `c s1` 的附着点 `z`
  obtain ⟨z, hz, hzs⟩ : ∃ z ∈ P.att X.R w \ X.S, z ≠ X.c s1 := by
    by_cases h : z1 = X.c s1
    · exact ⟨z2, hz2, fun h' => hz12 (h.trans h'.symm)⟩
    · exact ⟨z1, hz1, h⟩
  obtain ⟨hzT, d, hd, hdz⟩ := hattT z hz
  -- 分支内从 `d` 到 `c t'` 的路，在第一次碰到 `c (s1+1) .. c t'` 处截断
  obtain ⟨L, hL, hLD⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hd hct)
    (P.mem_verts_of_mem_comp hd) hd
  obtain ⟨L₁, v, L₂, hLe, ⟨r, hr1, hr2, hrv⟩, hL₁⟩ := list_exists_first
    (fun v => ∃ r, s1 < r ∧ r ≤ t' ∧ X.c r = v) L ⟨_, hL.last_mem, t', hs1t, le_rfl, rfl⟩
  rw [hLe] at hL
  have hQ := hL.split.1.reverse
  rw [← hrv] at hQ
  -- 外圈一段 `c s1 .. c r`
  have hA := faceCycle_arc_path X.hC (p := s1) (k := r - s1) (by have := X.htwn; omega)
  rw [show s1 + (r - s1) = r by omega] at hA
  have hAQ := P.isPathFT_append hA hQ (by
    intro v hv1 hv2
    obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 hv1
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hv2
    rcases hv2 with hv2 | hv2
    · exfalso
      by_cases hq : q = s1
      · subst hq
        have := (X.comp_sub_K hwK hwT (hLD _ (by rw [hLe]; exact List.mem_append_left _ hv2))).2
        exact this hs1T
      · exact hL₁ _ hv2 ⟨q, by omega, by omega, rfl⟩
    · exact hv2)
  have hzM : z ∉ seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail := by
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 h
      by_cases hq : q = s1
      · subst hq; exact hzs rfl
      · exact hs1max q (by omega) (by omega) hzT
    · have h' := List.mem_reverse.1 (List.mem_of_mem_tail h)
      have hzD : z ∈ P.comp X.R w := by
        rcases List.mem_append.1 h' with h' | h'
        · exact hLD _ (by rw [hLe]; exact List.mem_append_left _ h')
        · rw [List.mem_singleton.1 h']; exact hE r hr1 hr2
      exact (X.comp_sub_K hwK hwT hzD).2 hzT
  have hdl : (seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail).getLast? = some d := hAQ.2.2
  have hM := hAQ.concat hdz hzM
  -- `M` 的点：`c s1`、`z` 在 `T` 上，其余在分支里
  have hMT : ∀ v ∈ seqArc (P.faceSeq X.u0 X.v0) s1 (r - s1) ++
      ((L₁ ++ [P.faceSeq X.u0 X.v0 r]).reverse).tail ++ [z],
      (v ∈ X.T → v = X.c s1 ∨ v = z) ∧ v ∈ X.K := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨q, hq1, hq2, rfl⟩ := (mem_seqArc _).1 h
        by_cases hq : q = s1
        · subst hq; exact ⟨fun _ => Or.inl rfl, X.hTK _ hs1T⟩
        · have hqD := hE q (by omega) (by omega)
          exact ⟨fun hT => absurd hT (X.comp_sub_K hwK hwT hqD).2, (X.comp_sub_K hwK hwT hqD).1⟩
      · have h' := List.mem_reverse.1 (List.mem_of_mem_tail h)
        have hvD : v ∈ P.comp X.R w := by
          rcases List.mem_append.1 h' with h' | h'
          · exact hLD _ (by rw [hLe]; exact List.mem_append_left _ h')
          · rw [List.mem_singleton.1 h']; exact hE r hr1 hr2
        exact ⟨fun hT => absurd hT (X.comp_sub_K hwK hwT hvD).2, (X.comp_sub_K hwK hwT hvD).1⟩
    · rw [List.mem_singleton.1 h]; exact ⟨fun _ => Or.inr rfl, X.hTK _ hzT⟩
  obtain ⟨T', hT', hMT', hT'T⟩ := P.splice X.hT hs1T hzT (Ne.symm hzs) hM
    (fun v hv _ => (hMT v hv).1 ‹_›)
  apply X.hmax r (by omega) (by have := X.htwn; omega)
  refine ⟨T', hT', ?_, hMT' _ ?_⟩
  · intro v hv
    rcases hT'T v hv with h | h
    · exact X.hTK v h
    · exact (hMT v h).2
  · apply List.mem_append_left
    apply List.mem_append_left
    exact (mem_seqArc _).2 ⟨r, by omega, by omega, rfl⟩

/-- 外圈不交叉：在 `S` 上有附着点的分支（在 `K` 中）不含 `c t'`（`j+1 < t' < tw`）。 -/
theorem claim3_near {w : V} (hwK : w ∈ X.K) (hwT : w ∉ X.T)
    (hS : ∃ p ∈ X.S, p ∈ P.att X.R w) {t' : ℕ} (ht1 : X.j + 1 < t') (ht2 : t' < X.tw) :
    X.c t' ∉ P.comp X.R w := by
  intro hct
  obtain ⟨p, hpS, hp⟩ := hS
  obtain ⟨-, d, hd, hdp⟩ := P.mem_att.1 hp
  obtain ⟨s, hs, rfl⟩ := P.mem_outerSeg.1 hpS
  obtain ⟨L, hL, hLD⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hd hct)
    (P.mem_verts_of_mem_comp hd) hd
  have hpL : P.faceSeq X.u0 X.v0 s ∉ L := fun h =>
    X.not_mem_S_of_mem_K (X.comp_sub_K hwK hwT (hLD _ h)).1 hpS
  have hq := hL.cons (P.adj_symm hdp) hpL
  obtain ⟨A, B, hTe, hpre, -⟩ := X.hT.exists_split X.hw
  obtain ⟨z, hz1, hz2⟩ := P.faceCycle_noCross X.hC (i := s) (j := X.j + 1) (k := t') (l := X.tw)
    (by omega) ht1 ht2 X.htwn hq hpre
  have hzT : z ∈ X.T := by
    rw [hTe]
    rcases List.mem_append.1 hz2 with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  rcases List.mem_cons.1 hz1 with h | h
  · rw [h] at hzT
    exact X.not_mem_S_of_mem_K (X.hTK _ hzT) hpS
  · exact (X.comp_sub_K hwK hwT (hLD _ h)).2 hzT

/-- Claim 3 第二句：在 `S` 上有附着点、且含 `C[u2, x)` 上一点 `c t'`（`j+1 ≤ t' < n`）的分支，
在 `T` 上至多 1 个附着点。 -/
theorem claim3 {w : V} (hw : w ∈ P.verts \ X.R)
    (hS : ∃ p ∈ X.S, p ∈ P.att X.R w) {t' : ℕ} (ht1 : X.j + 1 ≤ t') (ht2 : t' < X.n)
    (hct : X.c t' ∈ P.comp X.R w) : (P.att X.R w \ X.S).card ≤ 1 := by
  have hwR := (Finset.mem_sdiff.1 hw).2
  unfold R at hwR
  rw [Finset.mem_union, not_or, List.mem_toFinset] at hwR
  by_cases hwK : w ∈ X.K
  · by_cases h : X.tw < t'
    · exact X.claim3_far hwK hwR.2 h ht2 hct
    · exfalso
      have hctT := (X.comp_sub_K hwK hwR.2 hct).2
      rcases Nat.lt_or_eq_of_le ht1 with h1 | h1
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h2 | h2
        · exact X.claim3_near hwK hwR.2 hS h1 h2 hct
        · rw [h2] at hctT; exact hctT X.hw
      · rw [← h1] at hctT
        exact hctT X.hT.first_mem
  · have := att_union_subset_of_not_mem (Z := X.S) (u := X.c (X.j + 1)) X.T_sub_K hwK
    unfold R
    rw [Finset.sdiff_eq_empty_iff_subset.2 this]; simp

end OzStep1

end PGraph

end GNW
