module

public import GNW.DiscLemma1Aux

@[expose] public section

/-!
# 引理 1 的归纳一步（PROOF.md 2.3）

* `peel_ctrlLeaves`：`peel` 加上叶段控制的传递（叶段与末尾的叶被已选路隔开，用 `seg_separate`）。
* `lemma1_pairPeel_last`：末尾一对 `(m, m+1)` 是叶且其邻区度二（`π (m-1) = 0`），用 `peel` 剥叶归纳。
* `lemma1_selfPeel_last`：末尾是略过点 `m`，`π (m-1) = 0`，去掉该点（及只挂在它上面的部分）归纳。

去掉略过点用的子盘：`skipR` 是在避开 `ω` 与 `t m` 的盘图中连到前 `m` 个端点的点，`skipW = insert ω skipR`，
`skipDisc` 是它们张成的子盘（`m` 个端点）。`skip_seg`：`skipR` 中与 `t m` 相邻的点露在子盘的最后一段上。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-! ## 小工具 -/

private lemma eL_val_lt {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) < m) :
    (P.extendLast.π i : ℕ) = (P.π ⟨i, h⟩ : ℕ) := by
  have e : P.extendLast.π i = Fin.castLE (by omega) (P.π ⟨i, h⟩) := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_pos h]
  exact congrArg Fin.val e

private lemma eL_val_m {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) = m) :
    (P.extendLast.π i : ℕ) = m + 1 := by
  have e : P.extendLast.π i = ⟨m + 1, by omega⟩ := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_neg (show ¬ (i : ℕ) < m by omega), if_pos h]
  exact congrArg Fin.val e

private lemma eL_val_m1 {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) = m + 1) :
    (P.extendLast.π i : ℕ) = m := by
  have e : P.extendLast.π i = ⟨m, by omega⟩ := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_neg (show ¬ (i : ℕ) < m by omega), if_neg (show ¬ (i : ℕ) = m by omega)]
  exact congrArg Fin.val e

private lemma stepT_ne_ω {n : ℕ} (D : PDisc V n) (i : Fin n) : D.t i ≠ D.ω := fun h =>
  D.Γ.adj_irrefl D.ω (by have := D.t_adj i; rw [h] at this; exact this)

private lemma stepMem_sel {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {i : Fin n}
    {x : V} (h : x ∈ L.path i) : x ∈ L.sel := by
  simp only [Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨i, h⟩

/-! ## 剥叶 -/

/-- 剥叶后在子盘上取接线：只要剥叶得到的任何没有游离分支的子盘 `D'`（带 `π'` 的接线）上都有 Tutte 接线，
控制朝叶的一段 `m - 1` 与 `π'` 的每个叶段（`j + 1 < m`），`D` 上就有 `π'.extendLast` 的 Tutte 接线控制全部叶段。 -/
theorem peel_ctrlLeaves {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree)
    (π' : Pairing m) (L0 : D.Linkage π'.extendLast)
    (H : ∀ (D' : PDisc V m), D'.NoFree → D'.Linkage π' →
      ∃ P' : D'.Linkage π', P'.IsTutte ∧ P'.Ctrl ⟨m - 1, by omega⟩ ∧
        ∀ j : Fin m, (j : ℕ) + 1 < m → π'.π j = finRotate m j → P'.Ctrl j) :
    ∃ L : D.Linkage π'.extendLast, L.IsTutte ∧ L.CtrlLeaves := by
  obtain ⟨D', L0', hfree', -, -, -, -, htr⟩ := peel hm D hfree π' L0
  obtain ⟨P', hT, hC, hleaf⟩ := H D' hfree' L0'
  obtain ⟨L, hLT, hLC, hpath, hctrl⟩ := htr P' hT hC
  refine ⟨L, hLT, ?_⟩
  intro i hi
  have hiv : (π'.extendLast.π i : ℕ) = ((i : ℕ) + 1) % (m + 2) := by
    rw [hi, Pairing.val_finRotate]
  rcases Nat.lt_or_ge (i : ℕ) m with him | him
  · rw [eL_val_lt π' i him] at hiv
    have hlt := (π'.π ⟨i, him⟩).isLt
    rw [Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 2 by omega)] at hiv
    have hi1 : (i : ℕ) + 1 < m := by omega
    have hjr : π'.π ⟨i, him⟩ = finRotate m ⟨i, him⟩ := by
      apply Fin.ext
      rw [Pairing.val_finRotate, hiv]
      exact (Nat.mod_eq_of_lt hi1).symm
    have hci : (Fin.castLE (by omega) (⟨i, him⟩ : Fin m) : Fin (m + 2)) = i := Fin.ext rfl
    rw [← hci]
    refine hctrl ⟨i, him⟩ hi1 (hleaf _ hi1 hjr) ?_
    intro x hx hxs hr
    rw [hci] at hx
    have hp : L.path i = P'.path ⟨i, him⟩ := by rw [← hpath ⟨i, him⟩, hci]
    have hpi : π'.extendLast.π i = ⟨(i : ℕ) + 1, by omega⟩ := by
      apply Fin.ext
      rw [eL_val_lt π' i him]
      exact hiv
    have hP : D.Γ.IsPathFT (L.path i) (D.t i) (D.t ⟨(i : ℕ) + 1, by omega⟩) := by
      have h := L.isPath i
      rw [hpi] at h
      exact h
    have hmP : D.t ⟨m, by omega⟩ ∉ L.path i := by
      intro h
      have hm' := (L.isPath ⟨m, by omega⟩).first_mem
      have hne1 : i ≠ ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega
      have hne2 : i ≠ π'.extendLast.π ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val e
        rw [eL_val_m π' _ rfl] at this
        omega
      exact L.disj ⟨m, by omega⟩ i hne1 hne2 hm' h
    have hxP : x ∉ L.path i := by
      rw [hp]
      exact fun h => hxs (stepMem_sel P' h)
    have hr' : D.ReachOff {z | z ∈ L.path i} x (D.t ⟨m, by omega⟩) := by
      unfold ReachOff at hr ⊢
      refine D.Γ.reachIn_mono ?_ hr
      intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      refine ⟨hz.1, hz.2.1, fun hzP => hz.2.2 ?_⟩
      rw [hp] at hzP
      exact stepMem_sel P' hzP
    have hac : i < (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 2)) := by
      rw [Fin.lt_iff_val_lt_val]
      show (i : ℕ) < (i : ℕ) + 1
      omega
    exact D.seg_separate hac hP (L.avoid i) ⟨le_refl i, hac⟩
      (Or.inl (by rw [Fin.le_iff_val_le_val]; show (i : ℕ) + 1 ≤ m; omega))
      hx (D.t_mem_seg _) hxP hmP hr'
  · rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · have : i = ⟨m, by omega⟩ := Fin.ext e
      rw [this]
      exact hLC
    · exfalso
      rw [eL_val_m1 π' i e, e, show m + 1 + 1 = m + 2 by omega, Nat.mod_self] at hiv
      omega

/-- 剥叶一步：末尾一对 `(m, m+1)` 配对，`π (m-1) = 0`。 -/
theorem lemma1_pairPeel_last {m : ℕ} (hm : 1 ≤ m) (ih : Lemma1At V m) (D : PDisc V (m + 2))
    (P : Pairing (m + 2)) (h1 : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (h2 : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) (hfree : D.NoFree) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have e : (P.dropPair h1).extendLast = P := by
    apply Pairing.ext'
    intro i
    apply Fin.ext
    rcases Nat.lt_or_ge (i : ℕ) m with him | him
    · rw [eL_val_lt _ i him]
      exact Pairing.dropPair_π P h1 ⟨i, him⟩
    · rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with he | he
      · have hi : i = ⟨m, by omega⟩ := Fin.ext he
        rw [eL_val_m _ i he, hi, h1]
      · have hi : i = ⟨m + 1, by omega⟩ := Fin.ext he
        have h1' : P.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h1, P.invol]
        rw [eL_val_m1 _ i he, hi, h1']
  have H : ∀ (D' : PDisc V m), D'.NoFree → D'.Linkage (P.dropPair h1) →
      ∃ P' : D'.Linkage (P.dropPair h1), P'.IsTutte ∧ P'.Ctrl ⟨m - 1, by omega⟩ ∧
        ∀ j : Fin m, (j : ℕ) + 1 < m → (P.dropPair h1).π j = finRotate m j → P'.Ctrl j := by
    intro D' _ L'
    have hl' : (P.dropPair h1).leaves.card ≤ 3 := by
      rcases Nat.lt_or_ge m 4 with h4 | h4
      · exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
      · exact le_trans (Pairing.dropPair_leaves (by omega) P h1 h2).1 hl
    obtain ⟨P', hT, hCL⟩ := ih D' (P.dropPair h1) (Pairing.dropPair_noncrossing P h1 hnc) hl' L'
    refine ⟨P', hT, hCL _ ?_, fun j _ hj => hCL j hj⟩
    apply Fin.ext
    rw [Pairing.dropPair_π, Pairing.val_finRotate]
    show (P.π ⟨m - 1, by omega⟩ : ℕ) = (m - 1 + 1) % m
    rw [h2, Nat.sub_add_cancel hm, Nat.mod_self]
  have key := peel_ctrlLeaves hm D hfree (P.dropPair h1) (by rw [e]; exact L) H
  rw [e] at key
  exact key

/-! ## 去掉末尾略过点：子盘 -/

section Skip

variable {m : ℕ} (D : PDisc V (m + 1))

/-- 避开 `ω` 与末尾端点 `t m` 的盘点。 -/
def skipA : Set V := {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ≠ D.t (Fin.last m)}

lemma mem_skipA {z : V} : z ∈ D.skipA ↔ z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ≠ D.t (Fin.last m) :=
  Iff.rfl

/-- 在 `skipA` 内连到前 `m` 个端点之一的点。 -/
noncomputable def skipR : Finset V :=
  D.Γ.verts.filter fun x => x ≠ D.ω ∧ x ≠ D.t (Fin.last m) ∧
    ∃ i : Fin (m + 1), (i : ℕ) < m ∧ D.Γ.ReachIn D.skipA (D.t i) x

/-- 子盘的点集：`ω` 与 `skipR`。 -/
noncomputable def skipW : Finset V := insert D.ω D.skipR

lemma mem_skipR {x : V} : x ∈ D.skipR ↔ x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ≠ D.t (Fin.last m) ∧
    ∃ i : Fin (m + 1), (i : ℕ) < m ∧ D.Γ.ReachIn D.skipA (D.t i) x := by
  unfold skipR
  rw [Finset.mem_filter]

lemma skipR_of_adj {x y : V} (hx : x ∈ D.skipR) (hxy : D.Γ.adj x y) (hyω : y ≠ D.ω)
    (hys : y ≠ D.t (Fin.last m)) : y ∈ D.skipR := by
  obtain ⟨hxv, hxω, hxs, i, hi, hr⟩ := D.mem_skipR.1 hx
  have hyv : y ∈ D.Γ.verts := D.Γ.adj_mem' hxy
  exact D.mem_skipR.2 ⟨hyv, hyω, hys, i, hi, Relation.ReflTransGen.tail hr
    ⟨hxy, D.mem_skipA.2 ⟨hxv, hxω, hxs⟩, D.mem_skipA.2 ⟨hyv, hyω, hys⟩⟩⟩

lemma t_mem_skipR (i : Fin (m + 1)) (hi : (i : ℕ) < m) : D.t i ∈ D.skipR := by
  refine D.mem_skipR.2 ⟨D.Γ.adj_mem' (D.t_adj i), stepT_ne_ω D i, fun h => ?_, i, hi,
    Relation.ReflTransGen.refl⟩
  have := congrArg Fin.val (D.t_inj h)
  rw [Fin.val_last] at this
  omega

lemma skipR_of_adj_ω {x : V} (hxs : x ≠ D.t (Fin.last m)) (hxω : D.Γ.adj x D.ω) :
    x ∈ D.skipR := by
  obtain ⟨i, rfl⟩ := D.t_all x (D.Γ.adj_symm hxω)
  refine D.t_mem_skipR i ?_
  have hi := i.isLt
  by_contra h
  exact hxs (congrArg D.t (Fin.ext (by rw [Fin.val_last]; omega)))

lemma skipW_sub : D.skipW ⊆ D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with h | h
  · rw [h]; exact D.ω_mem
  · exact (D.mem_skipR.1 h).1

lemma ω_mem_skipW : D.ω ∈ D.skipW := Finset.mem_insert_self _ _

lemma skipW_t (i : Fin (m + 1)) : D.t i ∈ D.skipW ↔ (i : ℕ) < m := by
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd h (stepT_ne_ω D i)
    · have hs := (D.mem_skipR.1 h).2.2.1
      have hi := i.isLt
      by_contra hc
      exact hs (congrArg D.t (Fin.ext (by rw [Fin.val_last]; omega)))
  · intro hi
    exact Finset.mem_insert_of_mem (D.t_mem_skipR i hi)

lemma last_not_mem_skipW : D.t (Fin.last m) ∉ D.skipW := fun h => by
  have := (D.skipW_t (Fin.last m)).1 h
  rw [Fin.val_last] at this
  omega

/-- `skipW \ {ω}` 的点在 `skipW \ {ω}` 内连到前 `m` 个端点之一（子盘连通）。 -/
lemma skipR_hcon : ∀ x ∈ D.skipW, x ≠ D.ω → ∃ i : Fin (m + 1), (i : ℕ) < m ∧
    D.Γ.ReachIn {z | z ∈ D.skipW ∧ z ≠ D.ω} (D.t i) x := by
  intro x hx hxω
  have hxR : x ∈ D.skipR := by
    rcases Finset.mem_insert.1 hx with h | h
    · exact absurd h hxω
    · exact h
  obtain ⟨-, -, -, i, hi, hr⟩ := D.mem_skipR.1 hxR
  refine ⟨i, hi, ?_⟩
  clear hx hxω hxR
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hbc0, hb, hc⟩ := hbc
    have hb' := D.mem_skipA.1 hb
    have hc' := D.mem_skipA.1 hc
    have hbR : b ∈ D.skipR := D.mem_skipR.2 ⟨hb'.1, hb'.2.1, hb'.2.2, i, hi, hab⟩
    have hcR : c ∈ D.skipR := D.mem_skipR.2 ⟨hc'.1, hc'.2.1, hc'.2.2, i, hi,
      Relation.ReflTransGen.tail hab ⟨hbc0, hb, hc⟩⟩
    exact Relation.ReflTransGen.tail ih
      ⟨hbc0, ⟨Finset.mem_insert_of_mem hbR, hb'.2.1⟩, ⟨Finset.mem_insert_of_mem hcR, hc'.2.1⟩⟩

/-- 去掉末尾略过点后的子盘（`m` 个端点）。 -/
noncomputable def skipDisc (hm : 0 < m) : PDisc V m :=
  D.sub D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t

lemma skipDisc_verts (hm : 0 < m) : (D.skipDisc hm).Γ.verts = D.skipW := rfl

lemma skipDisc_ω (hm : 0 < m) : (D.skipDisc hm).ω = D.ω := rfl

lemma skipDisc_t (hm : 0 < m) (j : Fin m) :
    (D.skipDisc hm).t j = D.t (Fin.castLE (Nat.le_succ m) j) := rfl

lemma skipDisc_inducedIn (hm : 0 < m) : (D.skipDisc hm).Γ.InducedIn D.Γ :=
  D.sub_inducedIn D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t

lemma mem_skipDisc_of_mem (hm : 0 < m) {x : V} (h : x ∈ D.skipR) :
    x ∈ (D.skipDisc hm).Γ.verts := by
  show x ∈ insert D.ω D.skipR
  exact Finset.mem_insert_of_mem h

/-- `skipR` 中点的分支（删去含 `ω`、`t m` 的集合）都在 `skipR` 中。 -/
lemma skip_comp_in {S : Finset V} (hωS : D.ω ∈ S) (hsS : D.t (Fin.last m) ∈ S) {u : V}
    (hu : u ∈ D.skipR) : ∀ w ∈ D.Γ.comp S u, w ∈ D.skipR := by
  intro w hw
  have hr := (D.Γ.mem_comp.1 hw).2
  clear hw
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    have hc := Finset.mem_sdiff.1 (Finset.mem_coe.1 hbc.2.2)
    exact D.skipR_of_adj ih hbc.1 (fun e => hc.2 (by rw [e]; exact hωS))
      (fun e => hc.2 (by rw [e]; exact hsS))

/-- 不在 `skipR` 中的点的分支都不在 `skipR` 中。 -/
lemma skip_comp_out {S : Finset V} (hωS : D.ω ∈ S) (hsS : D.t (Fin.last m) ∈ S) {u : V}
    (hu : u ∉ D.skipR) : ∀ w ∈ D.Γ.comp S u, w ∉ D.skipR := by
  intro w hw
  have hr := (D.Γ.mem_comp.1 hw).2
  clear hw
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    intro hcR
    have hb := Finset.mem_sdiff.1 (Finset.mem_coe.1 hbc.2.1)
    exact ih (D.skipR_of_adj hcR (D.Γ.adj_symm hbc.1) (fun e => hb.2 (by rw [e]; exact hωS))
      (fun e => hb.2 (by rw [e]; exact hsS)))

/-- 不在 `skipR` 中的点的分支只附着于 `t m`。 -/
lemma skip_att_out {T : Finset V} (hTW : T ⊆ D.skipW) (hωT : D.ω ∈ T) {u : V}
    (hu : u ∉ D.skipR) : D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆ {D.t (Fin.last m)} := by
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
  have hwR := D.skip_comp_out (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _) hu w hw
  have hwS := (Finset.mem_sdiff.1 (D.Γ.comp_subset _ u hw)).2
  have hwω : w ≠ D.ω := fun e => hwS (by rw [e]; exact Finset.mem_insert_of_mem hωT)
  have hws : w ≠ D.t (Fin.last m) := fun e => hwS (by rw [e]; exact Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.1 hpS with h | h
  · exact Finset.mem_singleton.2 h
  · exfalso
    rcases Finset.mem_insert.1 (hTW h) with h' | h'
    · rw [h'] at hwp
      exact hwR (D.skipR_of_adj_ω hws hwp)
    · exact hwR (D.skipR_of_adj h' (D.Γ.adj_symm hwp) hwω hws)

/-- `skipR` 中点的分支与子盘中相同；`D` 中附着点除 `t m` 外都是子盘中的附着点。 -/
lemma skip_comp_att_in (hm : 0 < m) {T : Finset V} (hTW : T ⊆ D.skipW) (hωT : D.ω ∈ T) {u : V}
    (hu : u ∈ D.skipR) :
    (D.skipDisc hm).Γ.comp T u = D.Γ.comp (insert (D.t (Fin.last m)) T) u ∧
    D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆
      insert (D.t (Fin.last m)) ((D.skipDisc hm).Γ.att T u) ∧
    (D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) T) u →
      D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆ (D.skipDisc hm).Γ.att T u) := by
  have hind := D.skipDisc_inducedIn hm
  have huW : u ∈ (D.skipDisc hm).Γ.verts := D.mem_skipDisc_of_mem hm hu
  have hcomp : ∀ w ∈ D.Γ.comp (insert (D.t (Fin.last m)) T) u, w ∈ (D.skipDisc hm).Γ.verts :=
    fun w hw => D.mem_skipDisc_of_mem hm
      (D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _) hu w hw)
  obtain ⟨hc1, ha1⟩ := hind.comp_att_eq huW hcomp
  have hsW : D.t (Fin.last m) ∉ (D.skipDisc hm).Γ.verts := D.last_not_mem_skipW
  obtain ⟨hc2, ha2⟩ := (D.skipDisc hm).Γ.comp_att_insert_of_not_mem hsW u
  have key : ∀ p ∈ D.Γ.att (insert (D.t (Fin.last m)) T) u, p ≠ D.t (Fin.last m) →
      p ∈ (D.skipDisc hm).Γ.att T u := by
    intro p hp hps
    rw [← ha2, ha1]
    refine Finset.mem_filter.2 ⟨hp, ?_⟩
    rcases Finset.mem_insert.1 (D.Γ.mem_att.1 hp).1 with h | h
    · exact absurd h hps
    · exact hTW h
  refine ⟨hc2.symm.trans hc1, ?_, ?_⟩
  · intro p hp
    by_cases hps : p = D.t (Fin.last m)
    · rw [hps]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (key p hp hps)
  · intro hs p hp
    exact key p hp (fun e => hs (by rw [e] at hp; exact hp))

/-- `skipR` 中与 `t m` 相邻的点露在子盘的最后一段（第 `m - 1` 段）上：
`t m` 处的边都被删去，原图中 `(t (m-1), ω)` 所在的面经 `ω`、`t m` 并入子盘的这个面。 -/
lemma skip_seg (hm : 0 < m) {w : V} (hw : w ∈ D.skipR) (hadj : D.Γ.adj w (D.t (Fin.last m))) :
    w ∈ (D.skipDisc hm).seg ⟨m - 1, by omega⟩ := by
  obtain ⟨-, hwω, -, -⟩ := D.mem_skipR.1 hw
  have hwW : w ∈ D.skipW := Finset.mem_insert_of_mem hw
  have hhm : m - 1 < m + 1 := by omega
  have h0 : D.Γ.adj (D.t ⟨m - 1, hhm⟩) D.ω := D.Γ.adj_symm (D.t_adj _)
  have haW : D.t ⟨m - 1, hhm⟩ ∈ D.skipW := (D.skipW_t _).2 (by show m - 1 < m; omega)
  have hab : (D.subData D.skipW D.skipW_sub).K (D.t ⟨m - 1, hhm⟩) D.ω :=
    ⟨h0, haW, D.ω_mem_skipW⟩
  have hrot : D.Γ.rot D.ω (D.t ⟨m - 1, hhm⟩) = D.t (Fin.last m) := by
    rw [D.t_rot]
    congr 1
    apply Fin.ext
    rw [Pairing.val_finRotate, Fin.val_last]
    show (m - 1 + 1) % (m + 1) = m
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mod_eq_of_lt (show m < m + 1 by omega)]
  have hbase : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t ⟨m - 1, hhm⟩) D.ω := PGraph.Merged.base
  have hM1 : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω D.ω
      (D.t (Fin.last m)) := by
    have := PGraph.Merged.step hbase
    rw [hrot] at this
    exact this
  have hnK : ∀ z, ¬ (D.subData D.skipW D.skipW_sub).K (D.t (Fin.last m)) z :=
    fun z h => D.last_not_mem_skipW h.2.1
  have hMs : ∀ k : ℕ, D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t (Fin.last m)) ((D.Γ.rot (D.t (Fin.last m)))^[k + 1] D.ω) := by
    intro k
    induction k with
    | zero => exact PGraph.Merged.step hM1
    | succ k ih =>
      have h2 := PGraph.Merged.step (PGraph.Merged.cross ih (hnK _))
      rw [Function.iterate_succ_apply']
      exact h2
  have hsω : D.Γ.adj (D.t (Fin.last m)) D.ω := D.Γ.adj_symm (D.t_adj _)
  obtain ⟨n, hn⟩ := D.Γ.rot_orbit hsω (D.Γ.adj_symm hadj)
  have hMw : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t (Fin.last m)) w := by
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at hn
      exact absurd hn.symm hwω
    | succ k => rw [← hn]; exact hMs k
  have hcon := D.skipR_hcon
  have hxdeg := D.sub_deg D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon hwW hwω
  have hconn := Relation.ReflTransGen.trans
    (D.sub_reach_ω D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon haW)
    (PGraph.reachIn_symm _ (D.sub_reach_ω D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon hwW))
  have hface := D.Γ.merged_onFace (D.subData D.skipW D.skipW_sub) h0 hab hbase hMw
    hwW hxdeg hconn
  exact ⟨hwω, hface⟩

end Skip

/-- 去掉略过点一步：末尾 `m` 是略过点，`π (m-1) = 0`。 -/
theorem lemma1_selfPeel_last {m : ℕ} (hm : 2 ≤ m) (ih : Lemma1At V m) (D : PDisc V (m + 1))
    (P : Pairing (m + 1)) (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (h2 : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) (hfree : D.NoFree) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have hm0 : 0 < m := by omega
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  have hind := D.skipDisc_inducedIn hm0
  -- `L` 的前 `m` 条路在 `skipR` 中
  have hLR : ∀ i : Fin (m + 1), (i : ℕ) < m → ∀ z ∈ L.path i, z ∈ D.skipR := by
    intro i hi z hz
    have hP := L.isPath i
    have hsm : D.t (Fin.last m) ∈ L.path (Fin.last m) := (L.isPath (Fin.last m)).first_mem
    have hne1 : Fin.last m ≠ i := fun e => by
      have := congrArg Fin.val e
      rw [Fin.val_last] at this
      omega
    have hne2 : Fin.last m ≠ P.π i := fun e => by
      have h3 := congrArg P.π e
      rw [h1', P.invol] at h3
      exact hne1 h3
    have hsnot : ∀ y ∈ L.path i, y ≠ D.t (Fin.last m) := fun y hy hys =>
      L.disj i (Fin.last m) hne1 hne2 hy (by rw [hys]; exact hsm)
    obtain ⟨l1, l2, hsplit, hpre, -⟩ := hP.exists_split hz
    have hsub : ∀ y ∈ l1 ++ [z], y ∈ L.path i := by
      intro y hy
      rw [hsplit]
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · rw [List.mem_singleton] at hy
        rw [hy]
        simp
    have hA : ∀ y ∈ l1 ++ [z], y ∈ D.skipA := fun y hy =>
      D.mem_skipA.2 ⟨hP.mem_verts (hsub y hy),
        fun e => L.avoid i (by rw [← e]; exact hsub y hy), hsnot y (hsub y hy)⟩
    exact D.mem_skipR.2 ⟨hP.mem_verts hz, fun e => L.avoid i (by rw [← e]; exact hz),
      hsnot z hz, i, hi, hpre.reachIn hA⟩
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  -- `L` 限制到子盘上
  have L0 : (D.skipDisc hm0).Linkage (P.dropSelf h1) :=
    { path := fun j => L.path ⟨j, by omega⟩
      isPath := fun j => by
        refine hind.isPathFT_of ?_
          (fun z hz => D.mem_skipDisc_of_mem hm0 (hLR ⟨j, by omega⟩ j.isLt z hz))
        have h := L.isPath ⟨j, by omega⟩
        have e : P.π ⟨j, by omega⟩ = Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π j) :=
          Fin.ext (hπv j).symm
        rw [e] at h
        exact h
      symm := fun j => by
        have e : (⟨((P.dropSelf h1).π j : ℕ), by omega⟩ : Fin (m + 1)) = P.π ⟨j, by omega⟩ :=
          Fin.ext (hπv j)
        show L.path ⟨((P.dropSelf h1).π j : ℕ), by omega⟩ = (L.path ⟨j, by omega⟩).reverse
        rw [e]
        exact L.symm _
      avoid := fun j => L.avoid _
      disj := fun i j hji hjπ => L.disj ⟨i, by omega⟩ ⟨j, by omega⟩
        (fun e => hji (Fin.ext (Fin.mk.inj e)))
        (fun e => hjπ (Fin.ext (by
          have h3 : (j : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := congrArg Fin.val e
          rw [hπv]
          exact h3))) }
  obtain ⟨P'', hT, hCL⟩ := ih (D.skipDisc hm0) (P.dropSelf h1)
    (Pairing.dropSelf_noncrossing P h1 hnc)
    (le_trans (Pairing.dropSelf_leaves (by omega) P h1 h2).1 hl) L0
  have hPS : ∀ j, ∀ z ∈ P''.path j, z ∈ P''.S := fun j z hz => by
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset]
    exact Or.inr ⟨j, hz⟩
  have hTW : P''.S ⊆ D.skipW := by
    intro x hx
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] at hx
    rcases hx with hx | ⟨j, hj⟩
    · rw [hx]; exact D.ω_mem_skipW
    · exact (P''.isPath j).mem_verts hj
  have hωT : D.ω ∈ P''.S := by
    show D.ω ∈ insert D.ω P''.sel
    exact Finset.mem_insert_self _ _
  have hsT : D.t (Fin.last m) ∉ P''.S := fun h => D.last_not_mem_skipW (hTW h)
  -- 新接线：前 `m` 条用 `P''` 的路，第 `m` 条是单点 `[t m]`
  obtain ⟨L', hL'⟩ : ∃ L' : D.Linkage P, ∀ i, L'.path i =
      if h : (i : ℕ) < m then P''.path ⟨i, h⟩ else [D.t (Fin.last m)] := by
    refine ⟨{ path := fun i => if h : (i : ℕ) < m then P''.path ⟨i, h⟩ else [D.t (Fin.last m)]
              isPath := ?_, symm := ?_, avoid := ?_, disj := ?_ }, fun _ => rfl⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        have h := hind.isPathFT (P''.isPath ⟨i, hi⟩)
        have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, hi⟩) = P.π i :=
          Fin.ext (hπv ⟨i, hi⟩)
        rw [show (D.skipDisc hm0).t ((P.dropSelf h1).π ⟨i, hi⟩) = D.t (P.π i)
          from congrArg D.t e] at h
        exact h
      · rw [dif_neg hi]
        have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        exact PGraph.isPathFT_singleton (D.Γ.adj_mem' (D.t_adj _))
    · intro i
      by_cases hi : (i : ℕ) < m
      · have hπi : ((P.π i : Fin (m + 1)) : ℕ) < m := by
          have h3 := ((P.dropSelf h1).π ⟨i, hi⟩).isLt
          rw [hπv] at h3
          exact h3
        rw [dif_pos hi, dif_pos hπi]
        have e : (⟨(P.π i : ℕ), hπi⟩ : Fin m) = (P.dropSelf h1).π ⟨i, hi⟩ :=
          Fin.ext (hπv ⟨i, hi⟩).symm
        rw [e]
        exact P''.symm _
      · have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        simp
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        exact P''.avoid _
      · rw [dif_neg hi]
        simp only [List.mem_singleton]
        exact (stepT_ne_ω D _).symm
    · intro i j hji hjπ
      have hil := i.isLt
      have hjl := j.isLt
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj]
        refine P''.disj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hji (Fin.ext (Fin.mk.inj e)))
          (fun e => hjπ (Fin.ext ?_))
        have h3 := congrArg Fin.val e
        change (j : ℕ) = ((P.dropSelf h1).π ⟨i, hi⟩ : ℕ) at h3
        rw [hπv] at h3
        exact h3
      · rw [dif_pos hi, dif_neg hj]
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((P''.isPath _).mem_verts hx)
      · rw [dif_neg hi, dif_pos hj]
        intro x hx' hx
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((P''.isPath _).mem_verts hx)
      · exfalso
        exact hji (Fin.ext (by omega))
  have hS : L'.S = insert (D.t (Fin.last m)) P''.S := by
    ext x
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset, hL', skipDisc_ω]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inr (Or.inl h)
      · by_cases him : (i : ℕ) < m
        · rw [dif_pos him] at hi
          exact Or.inr (Or.inr ⟨_, hi⟩)
        · rw [dif_neg him, List.mem_singleton] at hi
          exact Or.inl hi
    · rintro (h | h | ⟨j, hj⟩)
      · refine Or.inr ⟨Fin.last m, ?_⟩
        rw [dif_neg (show ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m by simp), h]
        exact List.mem_singleton_self _
      · exact Or.inl h
      · refine Or.inr ⟨⟨j, by omega⟩, ?_⟩
        rw [dif_pos j.isLt]
        exact hj
  have hlast : (P.dropSelf h1).π ⟨m - 1, by omega⟩ = finRotate m ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    rw [hπv, Pairing.val_finRotate]
    show (P.π ⟨m - 1, by omega⟩ : ℕ) = (m - 1 + 1) % m
    rw [h2, Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mod_self]
  have hC1 := hCL _ hlast
  refine ⟨L', ?_, ?_⟩
  · -- Tutte
    show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    have hu' := Finset.mem_sdiff.1 hu
    by_cases huR : u ∈ D.skipR
    · obtain ⟨hc, hsub, hsub'⟩ := D.skip_comp_att_in hm0 hTW hωT huR
      have huT : u ∈ (D.skipDisc hm0).Γ.verts \ P''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm0 huR,
          fun h => hu'.2 (Finset.mem_insert_of_mem h)⟩
      by_cases hsa : D.t (Fin.last m) ∈ D.Γ.att (insert (D.t (Fin.last m)) P''.S) u
      · obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          huR w hw
        have h2' : ((D.skipDisc hm0).Γ.att P''.S u).card ≤ 2 :=
          hC1 u huT ⟨w, by rw [hc]; exact hw, D.skip_seg hm0 hwR hws⟩
        calc (D.Γ.att (insert (D.t (Fin.last m)) P''.S) u).card
            ≤ (insert (D.t (Fin.last m)) ((D.skipDisc hm0).Γ.att P''.S u)).card :=
              Finset.card_le_card hsub
          _ ≤ ((D.skipDisc hm0).Γ.att P''.S u).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by omega
      · exact le_trans (Finset.card_le_card (hsub' hsa)) (hT u huT)
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT huR)) (by simp)
  · -- 叶段受控
    intro i hi
    have hPi : (P.π i : ℕ) = ((i : ℕ) + 1) % (m + 1) := by rw [hi, Pairing.val_finRotate]
    have hlt := i.isLt
    have hi1 : (i : ℕ) + 1 < m := by
      by_contra hcon
      rcases (show (i : ℕ) = m - 1 ∨ (i : ℕ) = m by omega) with e | e
      · have h0 : (P.π i : ℕ) = 0 := by
          have : i = ⟨m - 1, by omega⟩ := Fin.ext e
          rw [this, h2]
        rw [h0, e, Nat.sub_add_cancel (show 1 ≤ m by omega),
          Nat.mod_eq_of_lt (show m < m + 1 by omega)] at hPi
        omega
      · have h0 : (P.π i : ℕ) = m := by
          have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; exact e)
          rw [this, h1', Fin.val_last]
        rw [h0, e, Nat.mod_self] at hPi
        omega
    have hPi' : (P.π i : ℕ) = (i : ℕ) + 1 := by
      rw [hPi, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 1 by omega)]
    have hjleaf : (P.dropSelf h1).π ⟨i, by omega⟩ = finRotate m ⟨i, by omega⟩ := by
      apply Fin.ext
      rw [hπv, Pairing.val_finRotate]
      show (P.π i : ℕ) = ((i : ℕ) + 1) % m
      rw [hPi', Nat.mod_eq_of_lt hi1]
    have hCj := hCL _ hjleaf
    show D.Γ.Controls L'.S (D.seg i)
    rw [hS, PGraph.controls_iff]
    intro x hx hxS
    have hxS' := Finset.mem_sdiff.1 hxS
    by_cases hxR : x ∈ D.skipR
    · obtain ⟨-, -, hsub'⟩ := D.skip_comp_att_in hm0 hTW hωT hxR
      have hxT : x ∈ (D.skipDisc hm0).Γ.verts \ P''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm0 hxR,
          fun h => hxS'.2 (Finset.mem_insert_of_mem h)⟩
      have hxseg : x ∈ (D.skipDisc hm0).seg ⟨i, by omega⟩ :=
        D.sub_seg_lt D.skipW D.skipW_sub D.ω_mem_skipW hm0 (Nat.le_succ m) D.skipW_t
          D.skipR_hcon (Finset.mem_insert_of_mem hxR) i hi1 hx
      have hsa : D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) P''.S) x := by
        intro hsa
        obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hpath : D.Γ.IsPathFT (P''.path ⟨i, by omega⟩) (D.t i)
            (D.t ⟨(i : ℕ) + 1, by omega⟩) := by
          have h := hind.isPathFT (P''.isPath ⟨i, by omega⟩)
          have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, by omega⟩) =
              (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) := by
            apply Fin.ext
            show ((P.dropSelf h1).π ⟨i, by omega⟩ : ℕ) = (i : ℕ) + 1
            rw [hπv]
            exact hPi'
          rw [show (D.skipDisc hm0).t ((P.dropSelf h1).π ⟨i, by omega⟩) =
            D.t ⟨(i : ℕ) + 1, by omega⟩ from congrArg D.t e] at h
          exact h
        have hxP : x ∉ P''.path ⟨i, by omega⟩ :=
          fun h => hxS'.2 (Finset.mem_insert_of_mem (hPS _ _ h))
        have hsP : D.t (Fin.last m) ∉ P''.path ⟨i, by omega⟩ := fun h => hsT (hPS _ _ h)
        have hr : D.ReachOff {z | z ∈ P''.path ⟨i, by omega⟩} x (D.t (Fin.last m)) := by
          have hxw := (D.Γ.mem_comp.1 hw).2
          have hw' := Finset.mem_sdiff.1 (D.Γ.mem_comp.1 hw).1
          unfold ReachOff
          refine Relation.ReflTransGen.tail (D.Γ.reachIn_mono ?_ hxw) ⟨hws, ?_, ?_⟩
          · intro z hz
            have hz' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hz)
            simp only [Set.mem_setOf_eq]
            exact ⟨hz'.1, fun e => hz'.2 (by rw [e]; exact Finset.mem_insert_of_mem hωT),
              fun h => hz'.2 (Finset.mem_insert_of_mem (hPS _ _ h))⟩
          · simp only [Set.mem_setOf_eq]
            exact ⟨hw'.1, fun e => hw'.2 (by rw [e]; exact Finset.mem_insert_of_mem hωT),
              fun h => hw'.2 (Finset.mem_insert_of_mem (hPS _ _ h))⟩
          · simp only [Set.mem_setOf_eq]
            exact ⟨D.Γ.adj_mem' hws, stepT_ne_ω D _, hsP⟩
        have hac : i < (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) := by
          rw [Fin.lt_iff_val_lt_val]
          show (i : ℕ) < (i : ℕ) + 1
          omega
        exact D.seg_separate hac hpath (P''.avoid _) ⟨le_refl i, hac⟩
          (Or.inl (by rw [Fin.le_iff_val_le_val]; show (i : ℕ) + 1 ≤ m; omega))
          hx (D.t_mem_seg _) hxP hsP hr
      calc (D.Γ.att (insert (D.t (Fin.last m)) P''.S) x).card
          ≤ ((D.skipDisc hm0).Γ.att P''.S x).card := Finset.card_le_card (hsub' hsa)
        _ ≤ 2 := (PGraph.controls_iff _).1 hCj x hxseg hxT
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT hxR)) (by simp)

end PDisc

end GNW
