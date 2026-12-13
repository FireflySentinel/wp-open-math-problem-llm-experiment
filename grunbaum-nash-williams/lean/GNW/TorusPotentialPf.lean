module

public import GNW.TorusDigraph

@[expose] public section

/-!
# 有向图 `D` 上没有负圈时的势（`exists_arcPotential` 的证明）

从节点 `x` 出发的途径：弧的列表，每条弧满足 `IsArc A`，首弧起点为 `x`，相邻弧首尾相接。
(i) 每条从 `x` 出发的途径，都有一条起点两两不同、权不更大的从 `x` 出发的途径
（在首弧处与后面第一次回到首弧起点的位置之间是一条节点两两不同的闭途径，权非负，删去）。
(ii) 起点两两不同的途径长度不超过节点数，权有下界；`P x` 取从 `x` 出发的途径的权的下确界。
-/

open Equiv Function

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 从节点出发的途径。 -/
private def potWalk (M : CMap D) (A : Finset D) : M.Node → List M.Arc → Prop
  | _, [] => True
  | x, a :: W => a.src = x ∧ M.IsArc A a ∧ potWalk M A a.tgt W

private lemma potWalk_split {A : Finset D} (b : M.Arc) (V : List M.Arc) :
    ∀ (U : List M.Arc) (y : M.Node), potWalk M A y (U ++ b :: V) →
      U.map Arc.src ++ [b.src] = y :: U.map Arc.tgt ∧ (∀ u ∈ U, M.IsArc A u) ∧
        potWalk M A b.src (b :: V) := by
  intro U
  induction U with
  | nil =>
    intro y h
    simp only [List.nil_append, potWalk] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1
    exact ⟨rfl, by simp, rfl, h2, h3⟩
  | cons u U ih =>
    intro y h
    simp only [List.cons_append, potWalk] at h
    obtain ⟨rfl, hu, h'⟩ := h
    obtain ⟨hc, hU, hb⟩ := ih u.tgt h'
    refine ⟨?_, ?_, hb⟩
    · simp only [List.map_cons, List.cons_append, hc]
    · intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hu
      · exact hU c hc'

private lemma potWalk_reduce {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∀ (W : List M.Arc) (x : M.Node), potWalk M A x W →
      ∃ W', potWalk M A x W' ∧ (W'.map Arc.src).Nodup ∧ (W'.map w).sum ≤ (W.map w).sum := by
  intro W
  induction W with
  | nil => intro x _; exact ⟨[], trivial, List.nodup_nil, le_rfl⟩
  | cons a W ih =>
    intro x h
    simp only [potWalk] at h
    obtain ⟨rfl, ha, hW⟩ := h
    obtain ⟨W₁, h₁, hnd, hle⟩ := ih a.tgt hW
    by_cases hmem : a.src ∈ W₁.map Arc.src
    · obtain ⟨b, hb, hba⟩ := List.mem_map.1 hmem
      obtain ⟨U, V, rfl⟩ := List.append_of_mem hb
      obtain ⟨hchain, hU, hbV⟩ := potWalk_split b V U a.tgt h₁
      have hnd' : (U.map Arc.src ++ b.src :: V.map Arc.src).Nodup := by
        simpa only [List.map_append, List.map_cons] using hnd
      have hbU : b.src ∉ U.map Arc.src := by
        intro hin
        have h2 := (List.nodup_cons.1 (List.nodup_middle.1 hnd')).1
        exact h2 (List.mem_append_left _ hin)
      have hrot : (a :: U).rotate 1 = U ++ [a] := by
        simp
      have hsimple : M.IsSimpleClosedWalk A (a :: U) :=
        { ne_nil := List.cons_ne_nil _ _
          arc := by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact ha
            · exact hU c hc
          chain := by
            rw [hrot, List.map_append]
            show a.tgt :: U.map Arc.tgt = U.map Arc.src ++ [a.src]
            rw [← hba, hchain]
          nodup := by
            rw [List.map_cons]
            refine List.nodup_cons.2 ⟨?_, hnd'.sublist (List.sublist_append_left _ _)⟩
            rw [← hba]
            exact hbU }
      have h0 := hw _ hsimple
      refine ⟨b :: V, ?_, ?_, ?_⟩
      · rw [← hba]
        exact hbV
      · rw [List.map_cons]
        exact hnd'.sublist (List.sublist_append_right _ _)
      · simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at h0 hle ⊢
        linarith
    · refine ⟨a :: W₁, ⟨rfl, ha, h₁⟩, ?_, ?_⟩
      · rw [List.map_cons]
        exact List.nodup_cons.2 ⟨hmem, hnd⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith

omit [Fintype D] [DecidableEq D] in
private lemma potWalk_sum_ge (w : M.Arc → ℤ) (B : ℤ) (hB : ∀ a, -B ≤ w a) :
    ∀ W : List M.Arc, -((W.length : ℤ) * B) ≤ (W.map w).sum
  | [] => by simp
  | a :: W => by
      have h1 := potWalk_sum_ge w B hB W
      have h2 := hB a
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      linarith

/-- 弧只有有限多个。 -/
@[reducible] private noncomputable def potArcFintype (M : CMap D) : Fintype M.Arc :=
  Fintype.ofEquiv (M.Node × Option D × M.Node)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun a => (a.src, a.lab, a.tgt)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- 从 `x` 出发的途径的权。 -/
private def potWalkSet (M : CMap D) (A : Finset D) (w : M.Arc → ℤ) (x : M.Node) : Set ℤ :=
  {s | ∃ W, potWalk M A x W ∧ (W.map w).sum = s}

/-- 每个节点两两不同的有向闭途径权和非负，则有势 `P`：每条弧 `P src ≤ P tgt + w`。 -/
theorem exists_arcPotential_pf {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a := by
  classical
  let _inst : Fintype M.Arc := potArcFintype M
  obtain ⟨B, hB, hB0⟩ : ∃ B : ℤ, (∀ a, -B ≤ w a) ∧ 0 ≤ B := by
    refine ⟨∑ a : M.Arc, |w a|, fun a => ?_, Finset.sum_nonneg (fun a _ => abs_nonneg (w a))⟩
    have h1 : |w a| ≤ ∑ a : M.Arc, |w a| :=
      Finset.single_le_sum (f := fun a => |w a|) (fun a _ => abs_nonneg (w a))
        (Finset.mem_univ a)
    have h2 := neg_abs_le (w a)
    linarith
  have hne : ∀ x, (potWalkSet M A w x).Nonempty := fun x => ⟨0, [], trivial, rfl⟩
  have hbdd : ∀ x, BddBelow (potWalkSet M A w x) := by
    intro x
    refine ⟨-((Fintype.card M.Node : ℤ) * B), ?_⟩
    rintro s ⟨W, hW, rfl⟩
    obtain ⟨W', -, hnd, hle⟩ := potWalk_reduce w hw W x hW
    have hlen : W'.length ≤ Fintype.card M.Node := by
      simpa using hnd.length_le_card
    have h1 := potWalk_sum_ge w B hB W'
    have h2 : (W'.length : ℤ) * B ≤ (Fintype.card M.Node : ℤ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hB0
    linarith
  refine ⟨fun x => sInf (potWalkSet M A w x), fun a ha => ?_⟩
  have hm := Int.csInf_mem (hne a.tgt) (hbdd a.tgt)
  obtain ⟨W, hW, hWs⟩ := hm
  have hmem : w a + (W.map w).sum ∈ potWalkSet M A w a.src :=
    ⟨a :: W, ⟨rfl, ha, hW⟩, by simp⟩
  have h := csInf_le (hbdd a.src) hmem
  show sInf (potWalkSet M A w a.src) ≤ sInf (potWalkSet M A w a.tgt) + w a
  linarith

end GNW.CMap
