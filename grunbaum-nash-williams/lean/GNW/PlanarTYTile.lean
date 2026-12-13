module

public import GNW.PlanarTYGroup

@[expose] public section

/-!
# Thomas–Yu (2.6) 的证明：沿 `S` 拼接各组的路

`tile m`（`m` 是分点）：从 `c_m` 到 `c_i` 的路。`m > i` 时，若 `m` 有组，先走该组的路
（反向，从 `c_m` 到 `c_{nxt m}`，去掉末点），否则先走 `c_m`；再接 `tile (nxt m)`。
所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

/-- 分点 `m` 的组上取定的路（不是有组的分点时取 `[c_m]`）。 -/
noncomputable def pathOf (m : ℕ) : List V :=
  if h : X.IsCut m ∧ X.i < m ∧ (X.grp m).Nonempty ∧ X.GrpOK then
    Classical.choose (h.2.2.2 m h.1 h.2.1 h.2.2.1)
  else [X.c m]

lemma pathOf_spec {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hJ : X.GrpOK) : X.GrpPathSpec (X.nxt m) m (X.pathOf m) := by
  unfold pathOf
  rw [dif_pos ⟨hm, him, hg, hJ⟩]
  exact Classical.choose_spec (hJ m hm him hg)

/-- 从 `c_m` 到 `c_i` 的拼接路。 -/
noncomputable def tile (m : ℕ) : List V :=
  if h : X.i < m then
    (if (X.grp m).Nonempty then (X.pathOf m).reverse.dropLast else [X.c m]) ++ tile (X.nxt m)
  else [X.c X.i]
termination_by m
decreasing_by exact X.nxt_lt (by omega)

/-- 表的小引理：`l₁` 以 `v` 结尾、`l₂` 以 `v` 开头时，`l₁.dropLast ++ l₂ = l₁ ++ l₂.tail`。 -/
lemma tile_dropLast_append {α : Type*} {l₁ l₂ : List α} {v : α} (h₁ : l₁.getLast? = some v)
    (h₂ : l₂.head? = some v) : l₁.dropLast ++ l₂ = l₁ ++ l₂.tail := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂
  simp

lemma tile_lt {m : ℕ} (h : X.i < m) :
    X.tile m = (if (X.grp m).Nonempty then (X.pathOf m).reverse.dropLast else [X.c m]) ++
      X.tile (X.nxt m) := by
  rw [tile, dif_pos h]

lemma tile_not_lt {m : ℕ} (h : ¬ X.i < m) : X.tile m = [X.c X.i] := by
  rw [tile, dif_neg h]

/-- 组路上的点或在 `c_{nxt m}..c_m` 上，或在组的分支中。 -/
lemma tile_pathOf_mem (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {z : V} (hz : z ∈ X.pathOf m) :
    (∃ t, X.nxt m ≤ t ∧ t ≤ m ∧ X.c t = z) ∨ z ∈ X.GComp (X.nxt m) m := by
  have hs := X.pathOf_spec hm him hg hJ
  have hW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
  rcases X.mem_Wg.1 hW with h | h | h
  · exact Or.inl (X.mem_arc.1 h)
  · exact Or.inr h
  · exact absurd hz (hs.2.1 z h)

/-- `tile_spec` 第二条形式的点：或是 `c_t`（`i ≤ t ≤ a`），或在某组 `(nxt m', m')`（`m' ≤ a`）的分支中。 -/
lemma tile_below_cases (hJ : X.GrpOK) {a : ℕ} {x : V}
    (h : (∃ y, X.IsCut y ∧ y ≤ a ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ a ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m')) :
    (∃ t, X.i ≤ t ∧ t ≤ a ∧ X.c t = x) ∨ (∃ m', m' ≤ a ∧ x ∈ X.GComp (X.nxt m') m') := by
  rcases h with ⟨y, hy, hya, rfl⟩ | ⟨m', hm', him', hm'a, hg, hx⟩
  · exact Or.inl ⟨y, hy.1, hya, rfl⟩
  · rcases X.tile_pathOf_mem hJ hm' him' hg hx with ⟨t, h1, h2, h3⟩ | h
    · exact Or.inl ⟨t, le_trans (X.nxt_cut hm' him').2 h1, le_trans h2 hm'a, h3⟩
    · exact Or.inr ⟨m', hm'a, h⟩

/-- `S` 上的点不在任何组的分支中。 -/
lemma tile_c_not_GComp {t a m : ℕ} (h1 : X.i ≤ t) (h2 : t ≤ X.j) : X.c t ∉ X.GComp a m := by
  intro h
  have hR : X.c t ∈ X.R := X.mem_R.2 (Or.inl (X.c_mem_S h1 h2))
  exact (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).2 hR

/-- `m' ≤ a` 时组 `[a, m]` 与组 `[a', m']` 的分支不交。 -/
lemma tile_GComp_disj {a m a' m' : ℕ} (h : m' ≤ a) {z : V} (hz : z ∈ X.GComp a m)
    (hz' : z ∈ X.GComp a' m') : False := by
  obtain ⟨-, hsub, hne, hna, -⟩ := X.mem_GComp.1 hz
  obtain ⟨-, hsub', -, -, -⟩ := X.mem_GComp.1 hz'
  have hs : X.SAtt z ⊆ {a} := by
    intro p hp
    have h1 := Finset.mem_Icc.1 (hsub hp)
    have h2 := Finset.mem_Icc.1 (hsub' hp)
    rw [Finset.mem_singleton]; omega
  rcases Finset.subset_singleton_iff.1 hs with h0 | h0
  · exact hne.ne_empty h0
  · exact hna h0

/-- `tile` 的性质：是路；点或是分点，或在某组的路上；`S` 的每个下标或是分点（在路上，
其组的路也整个在路上），或严格在某组内部（该组的路整个在路上）。 -/
theorem tile_spec (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) :
    P.IsPathFT (X.tile m) (X.c m) (X.c X.i) ∧
    (∀ x ∈ X.tile m, (∃ y, X.IsCut y ∧ y ≤ m ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m')) ∧
    (∀ y, X.i ≤ y → y ≤ m →
      (X.IsCut y ∧ X.c y ∈ X.tile m ∧
        (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile m)) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ X.nxt m' < y ∧ y < m' ∧
        ∀ z ∈ X.pathOf m', z ∈ X.tile m)) := by
  revert hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases him : X.i < m
  swap
  · -- `m = i`：`tile m = [c_i]`
    have hmi : m = X.i := le_antisymm (not_lt.1 him) hm.1
    subst hmi
    rw [X.tile_not_lt him]
    refine ⟨isPathFT_singleton (X.c_mem_verts _), ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact Or.inl ⟨X.i, hm, le_rfl, hx⟩
    · intro y h1 h2
      have hy : y = X.i := le_antisymm h2 h1
      subst hy
      exact Or.inl ⟨hm, List.mem_singleton_self _, fun h => absurd h (lt_irrefl _)⟩
  -- `i < m`
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) him
  obtain ⟨ha, hia⟩ := X.nxt_cut hm him
  have ham : X.nxt m < m := X.nxt_lt hm0
  have hmj : m ≤ X.j := hm.2.1
  obtain ⟨P1, P2, P3⟩ := ih (X.nxt m) ham ha
  have hsuf : ∀ z ∈ X.tile (X.nxt m), z ∈ X.tile m := fun z hz => by
    rw [X.tile_lt him]; exact List.mem_append_right _ hz
  have lift2 : ∀ x ∈ X.tile (X.nxt m), (∃ y, X.IsCut y ∧ y ≤ m ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m') := by
    intro x hx
    rcases P2 x hx with ⟨y, h1, h2, h3⟩ | ⟨m', h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨y, h1, by omega, h3⟩
    · exact Or.inr ⟨m', h1, h2, by omega, h4, h5⟩
  have lift3 : ∀ y, X.i ≤ y → y ≤ X.nxt m →
      (X.IsCut y ∧ X.c y ∈ X.tile m ∧
        (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile m)) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ X.nxt m' < y ∧ y < m' ∧
        ∀ z ∈ X.pathOf m', z ∈ X.tile m) := by
    intro y hy1 hya
    rcases P3 y hy1 hya with ⟨h1, h2, h3⟩ | ⟨m', h1, h2, h3, h4, h5, h6, h7⟩
    · exact Or.inl ⟨h1, hsuf _ h2, fun h h' z hz => hsuf _ (h3 h h' z hz)⟩
    · exact Or.inr ⟨m', h1, h2, by omega, h4, h5, h6, fun z hz => hsuf _ (h7 z hz)⟩
  by_cases hg : (X.grp m).Nonempty
  · -- 有组：先走组路（反向、去掉末点 `c_{nxt m}`），再接 `tile (nxt m)`
    have hs := X.pathOf_spec hm him hg hJ
    have hp : P.IsPathFT (X.pathOf m) (X.c (X.nxt m)) (X.c m) := IsPathFT.of_restrict hs.1
    have htm : X.tile m = (X.pathOf m).reverse.dropLast ++ X.tile (X.nxt m) := by
      rw [X.tile_lt him, if_pos hg]
    have hdisj : ∀ z, z ∈ (X.pathOf m).reverse → z ∈ X.tile (X.nxt m) → z = X.c (X.nxt m) := by
      intro z hz1 hz2
      rw [List.mem_reverse] at hz1
      rcases X.tile_below_cases hJ (P2 z hz2) with ⟨t, ht1, ht2, rfl⟩ | ⟨m', hm'a, hz'⟩
      · rcases X.tile_pathOf_mem hJ hm him hg hz1 with ⟨s, hs1, hs2, hst⟩ | hG
        · have hst' := (X.c_eq_iff (by omega) (by omega)).1 hst
          have htn : t = X.nxt m := by omega
          rw [htn]
        · exact absurd hG (X.tile_c_not_GComp ht1 (by omega))
      · rcases X.tile_pathOf_mem hJ hm him hg hz1 with ⟨s, hs1, hs2, rfl⟩ | hG
        · exact absurd hz' (X.tile_c_not_GComp (by omega) (by omega))
        · exact (X.tile_GComp_disj hm'a hG hz').elim
    have hpath : P.IsPathFT (X.tile m) (X.c m) (X.c X.i) := by
      rw [htm, tile_dropLast_append hp.reverse.getLast? P1.head?]
      exact P.isPathFT_append hp.reverse P1 hdisj
    have hpsub : ∀ z ∈ X.pathOf m, z ∈ X.tile m := by
      intro z hz
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hp.reverse.getLast?
      have hz' : z ∈ ys ++ [X.c (X.nxt m)] := by rw [← hys]; exact List.mem_reverse.2 hz
      rcases List.mem_append.1 hz' with h | h
      · rw [htm, hys, List.dropLast_concat]; exact List.mem_append_left _ h
      · rw [List.mem_singleton] at h; rw [h]; exact hsuf _ P1.first_mem
    refine ⟨hpath, ?_, ?_⟩
    · intro x hx
      rw [htm] at hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inr ⟨m, hm, him, le_rfl, hg,
          List.mem_reverse.1 ((List.dropLast_sublist _).subset h)⟩
      · exact lift2 x h
    · intro y hy1 hy2
      by_cases hya : y ≤ X.nxt m
      · exact lift3 y hy1 hya
      · by_cases hym : y < m
        · exact Or.inr ⟨m, hm, him, le_rfl, hg, by omega, hym, hpsub⟩
        · have hy : y = m := by omega
          rw [hy]
          exact Or.inl ⟨hm, hpath.first_mem, fun _ _ => hpsub⟩
  · -- 无组：`nxt m = m - 1`，先走 `c_m`
    have hnm : X.nxt m = m - 1 := X.nxt_eq_pred hg
    have htm : X.tile m = X.c m :: X.tile (X.nxt m) := by
      rw [X.tile_lt him, if_neg hg, List.singleton_append]
    have hnot : X.c m ∉ X.tile (X.nxt m) := by
      intro h
      rcases X.tile_below_cases hJ (P2 _ h) with ⟨t, ht1, ht2, ht⟩ | ⟨m', hm'a, hz'⟩
      · have := (X.c_eq_iff (by omega) hmj).1 ht
        omega
      · exact X.tile_c_not_GComp hm.1 hmj hz'
    have hadj : P.adj (X.c m) (X.c (X.nxt m)) := by
      have h := X.c_adj (X.nxt m)
      rw [show X.nxt m + 1 = m by omega] at h
      exact P.adj_symm h
    have hpath : P.IsPathFT (X.tile m) (X.c m) (X.c X.i) := by
      rw [htm]; exact P1.cons hadj hnot
    refine ⟨hpath, ?_, ?_⟩
    · intro x hx
      rw [htm, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl ⟨m, hm, le_rfl, rfl⟩
      · exact lift2 x h
    · intro y hy1 hy2
      by_cases hya : y ≤ X.nxt m
      · exact lift3 y hy1 hya
      · have hy : y = m := by omega
        rw [hy]
        exact Or.inl ⟨hm, hpath.first_mem, fun _ h => absurd h hg⟩

end TYSet

end PGraph

end GNW
