module

public import GNW.PlanarGlue

@[expose] public section

/-!
# 顶点表上的路：邻点计数（盘接线的两种表示互换用）

`PathList.nbr l v`：`v` 在顶点表 `l` 中的邻点（满足 `UsesEdge l v w` 的 `w`）。
无重复的表中，`v` 的邻点个数是 2 减去 `v` 作为首项、末项的次数（`card_nbr`）。
`UsesEdge` 的交换、反转、成员等在 GNW/PlanarGlue.lean。
-/

open Classical

namespace GNW

namespace PathList

variable {V : Type*}

/-- `v` 在顶点表 `l` 中的邻点。 -/
noncomputable def nbr (l : List V) (v : V) : Finset V := l.toFinset.filter fun w => UsesEdge l v w

theorem mem_nbr {l : List V} {v w : V} : w ∈ nbr l v ↔ UsesEdge l v w := by
  unfold nbr
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_right, h⟩⟩

theorem usesEdge_rel {R : V → V → Prop} {l : List V} (hl : l.IsChain R) {v w : V}
    (h : UsesEdge l v w) : R v w ∨ R w v := by
  rcases h with h | h
  · exact Or.inl (List.isChain_pair.1 (hl.infix h))
  · exact Or.inr (List.isChain_pair.1 (hl.infix h))

theorem not_usesEdge_singleton {a v w : V} : ¬ UsesEdge [a] v w := by
  rintro (h | h) <;> simpa using h.length_le

theorem infix_pair_cons_cons {a b x y : V} {l : List V} :
    [x, y] <:+: a :: b :: l ↔ (x = a ∧ y = b) ∨ [x, y] <:+: b :: l := by
  rw [List.infix_cons_iff]
  simp [List.cons_prefix_cons]

theorem usesEdge_cons_cons {a b v w : V} {l : List V} :
    UsesEdge (a :: b :: l) v w ↔ (v = a ∧ w = b) ∨ (v = b ∧ w = a) ∨ UsesEdge (b :: l) v w := by
  unfold UsesEdge
  rw [infix_pair_cons_cons, infix_pair_cons_cons]
  tauto

/-- 无重复的表中邻点个数：2 减去 `v` 作为首项、末项的次数。 -/
theorem card_nbr : ∀ {l : List V}, l.Nodup → ∀ {v : V}, v ∈ l →
    (nbr l v).card =
      (if l.head? = some v then 0 else 1) + (if l.getLast? = some v then 0 else 1)
  | [], _, v, hv => by simp at hv
  | [a], _, v, hv => by
    rw [List.mem_singleton] at hv
    subst hv
    have : nbr [v] v = ∅ := by
      ext w
      rw [mem_nbr]
      simp only [Finset.notMem_empty, iff_false]
      exact not_usesEdge_singleton
    simp [this]
  | a :: b :: l, hnd, v, hv => by
    have ha : a ∉ b :: l := (List.nodup_cons.1 hnd).1
    have hnd' : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
    have hlast : (a :: b :: l).getLast? = (b :: l).getLast? := List.getLast?_cons_cons
    by_cases hva : v = a
    · subst hva
      have : nbr (v :: b :: l) v = {b} := by
        ext w
        rw [mem_nbr, Finset.mem_singleton, usesEdge_cons_cons]
        constructor
        · rintro (⟨-, h⟩ | ⟨h1, -⟩ | h)
          · exact h
          · exact absurd (h1 ▸ (by simp : b ∈ b :: l)) ha
          · exact absurd h.mem_left ha
        · rintro rfl
          exact Or.inl ⟨rfl, rfl⟩
      rw [this, Finset.card_singleton, hlast]
      have hl2 : (b :: l).getLast? ≠ some v := fun h => ha (List.mem_of_getLast? h)
      simp [hl2]
    · have hv' : v ∈ b :: l := (List.mem_cons.1 hv).resolve_left hva
      have ih := card_nbr hnd' hv'
      have hav : ¬ (a :: b :: l).head? = some v := by
        simp only [List.head?_cons, Option.some.injEq]
        exact Ne.symm hva
      by_cases hvb : v = b
      · subst hvb
        have : nbr (a :: v :: l) v = insert a (nbr (v :: l) v) := by
          ext w
          rw [Finset.mem_insert, mem_nbr, mem_nbr, usesEdge_cons_cons]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩ | h)
            · exact absurd h hva
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
            · exact Or.inr (Or.inr h)
        have han : a ∉ nbr (v :: l) v := fun h => ha (mem_nbr.1 h).mem_right
        rw [this, Finset.card_insert_of_notMem han, ih, hlast, if_neg hav]
        simp only [List.head?_cons, if_true]
        omega
      · have : nbr (a :: b :: l) v = nbr (b :: l) v := by
          ext w
          rw [mem_nbr, mem_nbr, usesEdge_cons_cons]
          constructor
          · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
            · exact absurd h hva
            · exact absurd h hvb
            · exact h
          · intro h
            exact Or.inr (Or.inr h)
        have hbv : ¬ (b :: l).head? = some v := by
          simp only [List.head?_cons, Option.some.injEq]
          exact Ne.symm hvb
        rw [this, ih, hlast, if_neg hav, if_neg hbv]

theorem eq_singleton {l : List V} (hl : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l = [x] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1
  cases t with
  | nil => rfl
  | cons b t =>
    exfalso
    rw [List.getLast?_cons_cons] at h2
    exact (List.nodup_cons.1 hl).1 (List.mem_of_getLast? h2)

/-- 链的首项可达链上每一点。 -/
theorem reach_of_mem {R : V → V → Prop} : ∀ {l : List V}, l.IsChain R → ∀ {x y : V},
    l.head? = some x → y ∈ l → Relation.ReflTransGen R x y
  | [], _, _, _, hx, _ => by simp at hx
  | [a], _, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    rw [List.mem_singleton] at hy
    subst hx hy
    exact Relation.ReflTransGen.refl
  | a :: b :: l, hl, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hl.1 (reach_of_mem hl.2 rfl hy)

/-- 对称关系的链上有一点落在对该关系封闭的集合 `A` 中，则整条链都在 `A` 中。 -/
theorem mem_of_closed {R : V → V → Prop} (hR : ∀ {a b}, R a b → R b a) {A : Set V}
    (hA : ∀ {a b}, a ∈ A → R a b → b ∈ A) : ∀ {l : List V}, l.IsChain R → ∀ {x : V},
    x ∈ l → x ∈ A → ∀ y ∈ l, y ∈ A
  | [], _, _, hx, _, _, _ => by simp at hx
  | [a], _, x, hx, hxA, y, hy => by
    rw [List.mem_singleton] at hx hy
    rw [hy, ← hx]
    exact hxA
  | a :: b :: l, hl, x, hx, hxA, y, hy => by
    rw [List.isChain_cons_cons] at hl
    have hb : b ∈ A := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hA hxA hl.1
      · exact mem_of_closed hR hA hl.2 hx hxA b (by simp)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hA hb (hR hl.1)
    · exact mem_of_closed hR hA hl.2 (by simp) hb y hy

end PathList

end GNW
