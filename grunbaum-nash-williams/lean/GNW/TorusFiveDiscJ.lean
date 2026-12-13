module

public import GNW.TorusFiveDiscFar

@[expose] public section

/-!
# PROOF.md 5.5 前两段：`J` 的形状

`J = Jset gs ge = {g | gs ⇝ g ⇝ ge}`（`J₊`：`gs = P`、`ge = Q`；`J₋`：`gs = P₋`、`ge = Q₋`）。

* `Jset_rows`：`J` 占的行是连续的（弧不跳行，每个成员都在 `gs` 到 `ge` 的途径上）。
* `Jset_between`：同一行中夹在两个成员之间的间隙也是成员（同行可向右走）。
* `Jset_finite`：`J` 与它的非零平移不交时，`J` 有限（投影到 `G` 是单射）。
* `Jset_touch`：内点 `z`（`z⁻`、`z⁺` 都是成员）的邻点 `w` 满足 `gs ⇝ w⁺`、`w⁻ ⇝ ge`；
  `Jset_touch_row`：这样的 `w` 若所在行有成员，就在该行成员段的两端之间（含端点）；
  `Jset_touch_unique`：所在行没有成员时，同一行至多一个这样的 `w`。
-/

open Classical

namespace GNW.Five

open GNW

universe u

namespace RowGraph

variable {Rg : RowGraph.{u}}

/-- `J`：从 `gs` 可达、又能到 `ge` 的间隙。 -/
def Jset (Rg : RowGraph.{u}) (gs ge : Rg.X) : Set Rg.X := {g | Rg.Reach gs g ∧ Rg.Reach g ge}

variable {gs ge : Rg.X}

lemma mem_Jset {g : Rg.X} : g ∈ Rg.Jset gs ge ↔ Rg.Reach gs g ∧ Rg.Reach g ge := Iff.rfl

lemma gs_mem_Jset (h : Rg.Reach gs ge) : gs ∈ Rg.Jset gs ge := ⟨Rew.reach_refl _, h⟩

/-- 同一行中夹在两个成员之间的间隙也是成员。 -/
lemma Jset_between {a b g : Rg.X} (ha : a ∈ Rg.Jset gs ge) (hb : b ∈ Rg.Jset gs ge)
    (hag : Rg.row a = Rg.row g) (hgb : Rg.row g = Rg.row b)
    (h1 : 0 ≤ Rg.dist a g) (h2 : 0 ≤ Rg.dist g b) : g ∈ Rg.Jset gs ge :=
  ⟨Rew.reach_trans ha.1 (reach_of_dist hag h1), Rew.reach_trans (reach_of_dist hgb h2) hb.2⟩

/-- 途径上的点都是成员。 -/
lemma Jset_of_reach {a b x : Rg.X} (ha : a ∈ Rg.Jset gs ge) (hb : b ∈ Rg.Jset gs ge)
    (hax : Rg.Reach a x) (hxb : Rg.Reach x b) : x ∈ Rg.Jset gs ge :=
  ⟨Rew.reach_trans ha.1 hax, Rew.reach_trans hxb hb.2⟩

/-- 途径向上越过第 `i`、`i+1` 行之间：有一条从第 `i` 行到第 `i+1` 行的弧。 -/
lemma reach_cross_up {a b : Rg.X} (h : Rg.Reach a b) {i : ℤ} (h1 : Rg.row a ≤ i)
    (h2 : i < Rg.row b) :
    ∃ x y, Rg.Reach a x ∧ Rg.arc x y ∧ Rg.Reach y b ∧ Rg.row x = i ∧ Rg.row y = i + 1 := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => omega
  | @tail c d hac hcd ih =>
    by_cases hc : i < Rg.row c
    · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := ih hc
      exact ⟨x, y, hx, hxy, Rew.reach_trans hy (Rew.reach_arc hcd), hrx, hry⟩
    · have := Rg.arc_row _ _ hcd
      exact ⟨c, d, hac, hcd, Rew.reach_refl _, by omega, by omega⟩

/-- 途径向下越过第 `i+1`、`i` 行之间：有一条从第 `i+1` 行到第 `i` 行的弧。 -/
lemma reach_cross_down {a b : Rg.X} (h : Rg.Reach a b) {i : ℤ} (h1 : i < Rg.row a)
    (h2 : Rg.row b ≤ i) :
    ∃ x y, Rg.Reach a x ∧ Rg.arc x y ∧ Rg.Reach y b ∧ Rg.row x = i + 1 ∧ Rg.row y = i := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => omega
  | @tail c d hac hcd ih =>
    by_cases hc : Rg.row c ≤ i
    · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := ih hc
      exact ⟨x, y, hx, hxy, Rew.reach_trans hy (Rew.reach_arc hcd), hrx, hry⟩
    · have := Rg.arc_row _ _ hcd
      exact ⟨c, d, hac, hcd, Rew.reach_refl _, by omega, by omega⟩

/-- **`J` 占的行是连续的**。 -/
lemma Jset_rows {g g' : Rg.X} (hg : g ∈ Rg.Jset gs ge) (hg' : g' ∈ Rg.Jset gs ge) {r : ℤ}
    (h1 : Rg.row g ≤ r) (h2 : r ≤ Rg.row g') : ∃ x ∈ Rg.Jset gs ge, Rg.row x = r := by
  have hs : gs ∈ Rg.Jset gs ge := ⟨Rew.reach_refl _, Rew.reach_trans hg.1 hg.2⟩
  rcases le_total (Rg.row gs) r with h | h
  · obtain ⟨x, hx1, hx2, hx⟩ := Rew.reach_cross hg'.1 r h h2
    exact ⟨x, Jset_of_reach hs hg' hx1 hx2, hx⟩
  · -- `r` 在 `row g` 与 `row gs` 之间：沿 `gs ⇝ g` 向下
    by_cases hr : Rg.row g = r
    · exact ⟨g, hg, hr⟩
    · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := reach_cross_down hg.1 (i := r - 1)
        (by omega) (by omega)
      exact ⟨x, Jset_of_reach hs hg hx (Rew.reach_trans (Rew.reach_arc hxy) hy), by omega⟩

/-- 越过相邻两行的成员弧：第 `i`、`i+1` 行都有成员时，有一条连接这两行的、两端都是成员的弧。 -/
lemma Jset_cross {g g' : Rg.X} (hg : g ∈ Rg.Jset gs ge) (hg' : g' ∈ Rg.Jset gs ge) {i : ℤ}
    (h1 : Rg.row g = i) (h2 : Rg.row g' = i + 1) :
    ∃ x y, x ∈ Rg.Jset gs ge ∧ y ∈ Rg.Jset gs ge ∧ Rg.arc x y ∧
      ((Rg.row x = i ∧ Rg.row y = i + 1) ∨ (Rg.row x = i + 1 ∧ Rg.row y = i)) := by
  have hs : gs ∈ Rg.Jset gs ge := ⟨Rew.reach_refl _, Rew.reach_trans hg.1 hg.2⟩
  rcases le_or_gt (Rg.row gs) i with h | h
  · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := reach_cross_up hg'.1 h (by omega)
    exact ⟨x, y, Jset_of_reach hs hg' hx (Rew.reach_trans (Rew.reach_arc hxy) hy),
      Jset_of_reach hs hg' (Rew.reach_trans hx (Rew.reach_arc hxy)) hy, hxy, Or.inl ⟨hrx, hry⟩⟩
  · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := reach_cross_down hg.1 (i := i) h (by omega)
    exact ⟨x, y, Jset_of_reach hs hg hx (Rew.reach_trans (Rew.reach_arc hxy) hy),
      Jset_of_reach hs hg (Rew.reach_trans hx (Rew.reach_arc hxy)) hy, hxy, Or.inr ⟨hrx, hry⟩⟩

/-! ## 内点的邻点 -/

/-- 内点的邻点 `w`：`gs ⇝ w`（`w⁺`），`w⁻ ⇝ ge`。 -/
def JTouch (Rg : RowGraph.{u}) (gs ge w : Rg.X) : Prop := Rg.Reach gs w ∧ Rg.Reach (Rg.prv w) ge

/-- 这样的 `w` 若所在行有成员 `x`，则 `w` 在该行成员段的两端之间：要么 `w⁺` 是成员，要么 `w⁻` 是成员。 -/
lemma Jset_touch_row {w x : Rg.X} (hw : Rg.JTouch gs ge w) (hx : x ∈ Rg.Jset gs ge)
    (hr : Rg.row x = Rg.row w) : w ∈ Rg.Jset gs ge ∨ Rg.prv w ∈ Rg.Jset gs ge := by
  rcases le_or_gt 0 (Rg.dist w x) with h | h
  · exact Or.inl ⟨hw.1, Rew.reach_trans (reach_of_dist hr.symm h) hx.2⟩
  · right
    have hr' : Rg.row x = Rg.row (Rg.prv w) := by rw [row_prv]; exact hr
    have hd : Rg.dist x (Rg.prv w) = Rg.dist x w - 1 := by
      rw [dist_add hr (row_prv w).symm, dist_prv]; ring
    have hanti := dist_antisymm hr
    exact ⟨Rew.reach_trans hx.1 (reach_of_dist hr' (by omega)), hw.2⟩

/-- 所在行没有成员时，同一行至多一个这样的 `w`。 -/
lemma Jset_touch_unique {w w' : Rg.X} (hw : Rg.JTouch gs ge w) (hw' : Rg.JTouch gs ge w')
    (hr : Rg.row w = Rg.row w') (hno : ∀ x ∈ Rg.Jset gs ge, Rg.row x ≠ Rg.row w) : w = w' := by
  by_contra hne
  have hd : Rg.dist w w' ≠ 0 := fun h => hne (eq_of_dist hr h)
  rcases lt_or_gt_of_ne hd with h | h
  · -- `w'` 在 `w` 左边：`w'` 是成员
    have hr' : Rg.row w' = Rg.row (Rg.prv w) := by rw [row_prv]; exact hr.symm
    have hd' : Rg.dist w' (Rg.prv w) = -Rg.dist w w' - 1 := by
      rw [dist_add hr.symm (row_prv w).symm, dist_prv, dist_antisymm hr]; ring
    exact hno w' ⟨hw'.1, Rew.reach_trans (reach_of_dist hr' (by omega)) hw.2⟩ hr.symm
  · have hr' : Rg.row w = Rg.row (Rg.prv w') := by rw [row_prv]; exact hr
    have hd' : Rg.dist w (Rg.prv w') = Rg.dist w w' - 1 := by
      rw [dist_add hr (row_prv w').symm, dist_prv]; ring
    exact hno w ⟨hw.1, Rew.reach_trans (reach_of_dist hr' (by omega)) hw'.2⟩ rfl

/-! ## 各行的成员段 -/

/-- 有成员的一行里最左的成员。 -/
lemma Jset_exists_first (hfin : (Rg.Jset gs ge).Finite) {i : ℤ}
    (hi : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i) :
    ∃ a ∈ Rg.Jset gs ge, Rg.row a = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist a g := by
  obtain ⟨x, hx, hxr⟩ := hi
  have hne : (hfin.toFinset.filter (fun g => Rg.row g = i)).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hxr⟩⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image _ (fun g => Rg.dist x g) hne
  obtain ⟨ha, har⟩ := Finset.mem_filter.1 haS
  refine ⟨a, hfin.mem_toFinset.1 ha, har, fun g hg hgr => ?_⟩
  have h1 := hmin g (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hg, hgr⟩)
  have h2 := dist_add (g := x) (h := a) (h' := g) (hxr.trans har.symm) (har.trans hgr.symm)
  omega

/-- 有成员的一行里最右的成员。 -/
lemma Jset_exists_last (hfin : (Rg.Jset gs ge).Finite) {i : ℤ}
    (hi : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i) :
    ∃ b ∈ Rg.Jset gs ge, Rg.row b = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist g b := by
  obtain ⟨x, hx, hxr⟩ := hi
  have hne : (hfin.toFinset.filter (fun g => Rg.row g = i)).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hxr⟩⟩
  obtain ⟨b, hbS, hmax⟩ := Finset.exists_max_image _ (fun g => Rg.dist x g) hne
  obtain ⟨hb, hbr⟩ := Finset.mem_filter.1 hbS
  refine ⟨b, hfin.mem_toFinset.1 hb, hbr, fun g hg hgr => ?_⟩
  have h1 := hmax g (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hg, hgr⟩)
  have h2 := dist_add (g := x) (h := g) (h' := b) (hxr.trans hgr.symm) (hgr.trans hbr.symm)
  omega

/-- `J` 的行段（PROOF.md 5.5：第 `r₁ … r₁+h-1` 行，第 `i` 行的成员是 `p i` 到 `q i` 之间的行边，
`q i` 是该行最右成员的下一个）。 -/
structure JRows (Rg : RowGraph.{u}) (gs ge : Rg.X) where
  r₁ : ℤ
  h : ℕ
  hh : 1 ≤ h
  p : ℤ → Rg.X
  q : ℤ → Rg.X
  hp : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (p i) = i
  hq : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (q i) = i
  hpq : ∀ i, r₁ ≤ i → i < r₁ + h → 0 < Rg.dist (p i) (q i)
  mem : ∀ g, g ∈ Rg.Jset gs ge ↔ (r₁ ≤ Rg.row g ∧ Rg.row g < r₁ + h ∧
    0 ≤ Rg.dist (p (Rg.row g)) g ∧ 0 < Rg.dist g (q (Rg.row g)))

/-- **`J` 的行段存在**（行连续、每行是连续区间）。 -/
theorem exists_JRows (hse : Rg.Reach gs ge) (hfin : (Rg.Jset gs ge).Finite) :
    Nonempty (Rg.JRows gs ge) := by
  have hs := gs_mem_Jset hse
  have hne : hfin.toFinset.Nonempty := ⟨gs, hfin.mem_toFinset.2 hs⟩
  obtain ⟨lo, hlo, hlom⟩ := hfin.toFinset.exists_min_image Rg.row hne
  obtain ⟨hi, hhi, hhim⟩ := hfin.toFinset.exists_max_image Rg.row hne
  rw [Set.Finite.mem_toFinset] at hlo hhi
  have hrow : ∀ g ∈ Rg.Jset gs ge, Rg.row lo ≤ Rg.row g ∧ Rg.row g ≤ Rg.row hi := fun g hg =>
    ⟨hlom g (hfin.mem_toFinset.2 hg), hhim g (hfin.mem_toFinset.2 hg)⟩
  have hlohi := hrow lo hlo
  have hP : ∀ i, ∃ a, (∃ x ∈ Rg.Jset gs ge, Rg.row x = i) →
      a ∈ Rg.Jset gs ge ∧ Rg.row a = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist a g := by
    intro i
    by_cases hi' : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i
    · obtain ⟨a, ha⟩ := Jset_exists_first hfin hi'
      exact ⟨a, fun _ => ha⟩
    · exact ⟨gs, fun h => absurd h hi'⟩
  have hL : ∀ i, ∃ b, (∃ x ∈ Rg.Jset gs ge, Rg.row x = i) →
      b ∈ Rg.Jset gs ge ∧ Rg.row b = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist g b := by
    intro i
    by_cases hi' : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i
    · obtain ⟨b, hb⟩ := Jset_exists_last hfin hi'
      exact ⟨b, fun _ => hb⟩
    · exact ⟨gs, fun h => absurd h hi'⟩
  choose P hP using hP
  choose L hL using hL
  have hH : (((Rg.row hi - Rg.row lo + 1).toNat : ℕ) : ℤ) = Rg.row hi - Rg.row lo + 1 :=
    Int.toNat_of_nonneg (by omega)
  have hocc : ∀ i, Rg.row lo ≤ i → i < Rg.row lo + ((Rg.row hi - Rg.row lo + 1).toNat : ℕ) →
      ∃ x ∈ Rg.Jset gs ge, Rg.row x = i := fun i h1 h2 => Jset_rows hlo hhi h1 (by omega)
  have hPL : ∀ i, (∃ x ∈ Rg.Jset gs ge, Rg.row x = i) → 0 < Rg.dist (P i) (Rg.next (L i)) := by
    intro i hi'
    obtain ⟨hPm, hPr, hPf⟩ := hP i hi'
    obtain ⟨hLm, hLr, -⟩ := hL i hi'
    have h1 := hPf (L i) hLm hLr
    have h2 := dist_add (g := P i) (h := L i) (h' := Rg.next (L i)) (hPr.trans hLr.symm)
      (Rg.row_next _).symm
    rw [dist_next] at h2
    omega
  refine ⟨⟨Rg.row lo, (Rg.row hi - Rg.row lo + 1).toNat, (by omega), P, (fun i => Rg.next (L i)),
    (fun i h1 h2 => (hP i (hocc i h1 h2)).2.1),
    (fun i h1 h2 => by rw [Rg.row_next]; exact (hL i (hocc i h1 h2)).2.1),
    (fun i h1 h2 => hPL i (hocc i h1 h2)), (fun g => ?_)⟩⟩
  constructor
  · intro hg
    have hgo : ∃ x ∈ Rg.Jset gs ge, Rg.row x = Rg.row g := ⟨g, hg, rfl⟩
    obtain ⟨-, hPr, hPf⟩ := hP _ hgo
    obtain ⟨-, hLr, hLf⟩ := hL _ hgo
    have h1 := hPf g hg rfl
    have h2 := hLf g hg rfl
    have h3 := dist_add (g := g) (h := L (Rg.row g)) (h' := Rg.next (L (Rg.row g))) hLr.symm
      (Rg.row_next _).symm
    rw [dist_next] at h3
    have := hrow g hg
    exact ⟨this.1, by omega, h1, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hgo := hocc _ h1 h2
    obtain ⟨hPm, hPr, -⟩ := hP _ hgo
    obtain ⟨hLm, hLr, -⟩ := hL _ hgo
    have h5 := dist_add (g := g) (h := L (Rg.row g)) (h' := Rg.next (L (Rg.row g))) hLr.symm
      (Rg.row_next _).symm
    rw [dist_next] at h5
    exact Jset_between hPm hLm hPr hLr.symm h3 (by omega)

namespace JRows

variable (JR : Rg.JRows gs ge)

/-- 行段上的点（含两端）。 -/
def Seg (u : Rg.X) : Prop :=
  JR.r₁ ≤ Rg.row u ∧ Rg.row u < JR.r₁ + JR.h ∧
    0 ≤ Rg.dist (JR.p (Rg.row u)) u ∧ 0 ≤ Rg.dist u (JR.q (Rg.row u))

/-- 行段的内点。 -/
def Inner (u : Rg.X) : Prop :=
  JR.r₁ ≤ Rg.row u ∧ Rg.row u < JR.r₁ + JR.h ∧
    0 < Rg.dist (JR.p (Rg.row u)) u ∧ 0 < Rg.dist u (JR.q (Rg.row u))

lemma p_mem {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) : JR.p i ∈ Rg.Jset gs ge := by
  rw [JR.mem, JR.hp i h1 h2, dist_self]
  exact ⟨h1, h2, le_rfl, JR.hpq i h1 h2⟩

lemma seg_p {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) : JR.Seg (JR.p i) := by
  have := JR.hpq i h1 h2
  refine ⟨by rw [JR.hp i h1 h2]; exact h1, by rw [JR.hp i h1 h2]; exact h2, ?_, ?_⟩ <;>
    rw [JR.hp i h1 h2]
  · rw [dist_self]
  · omega

lemma seg_q {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) : JR.Seg (JR.q i) := by
  have := JR.hpq i h1 h2
  refine ⟨by rw [JR.hq i h1 h2]; exact h1, by rw [JR.hq i h1 h2]; exact h2, ?_, ?_⟩ <;>
    rw [JR.hq i h1 h2]
  · omega
  · rw [dist_self]

/-- 成员（作为顶点 `g`，即 `g⁺`）在行段上。 -/
lemma seg_of_mem {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) : JR.Seg g := by
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem g).1 hg
  exact ⟨h1, h2, h3, h4.le⟩

/-- 成员的下一个顶点（`g` 的头点）在行段上。 -/
lemma seg_next_of_mem {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) : JR.Seg (Rg.next g) := by
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem g).1 hg
  have hr := JR.hp _ h1 h2
  have hq := JR.hq _ h1 h2
  have e1 := dist_add (g := JR.p (Rg.row g)) (h := g) (h' := Rg.next g) hr (Rg.row_next g).symm
  have e2 := dist_add (g := g) (h := Rg.next g) (h' := JR.q (Rg.row g)) (Rg.row_next g).symm
    ((Rg.row_next g).trans hq.symm)
  rw [dist_next] at e1 e2
  unfold Seg
  rw [Rg.row_next]
  exact ⟨h1, h2, by omega, by omega⟩

/-- 内点的两个间隙 `z⁺ = z`、`z⁻ = prv z` 都是成员。 -/
lemma inner_mem {z : Rg.X} (hz : JR.Inner z) :
    z ∈ Rg.Jset gs ge ∧ Rg.prv z ∈ Rg.Jset gs ge := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hr := JR.hp _ h1 h2
  refine ⟨(JR.mem z).2 ⟨h1, h2, h3.le, h4⟩, (JR.mem _).2 ?_⟩
  have hpr := row_prv z
  have hq := JR.hq _ h1 h2
  have e1 := dist_add (g := JR.p (Rg.row z)) (h := z) (h' := Rg.prv z) hr hpr.symm
  have e2 := dist_add (g := Rg.prv z) (h := z) (h' := JR.q (Rg.row z)) hpr hq.symm
  have e3 := dist_antisymm (g := z) (h := Rg.prv z) hpr.symm
  rw [dist_prv] at e1 e3
  rw [hpr]
  exact ⟨h1, h2, by omega, by omega⟩

/-- 所在行有成员的 `JTouch` 点在行段上。 -/
lemma seg_of_touch {w : Rg.X} (hw : Rg.JTouch gs ge w) (h1 : JR.r₁ ≤ Rg.row w)
    (h2 : Rg.row w < JR.r₁ + JR.h) : JR.Seg w := by
  rcases Jset_touch_row hw (JR.p_mem h1 h2) (JR.hp _ h1 h2) with h | h
  · exact JR.seg_of_mem h
  · have := JR.seg_next_of_mem h
    rwa [next_prv] at this

/-- 第 `r₁ - 1`、`r₁ + h` 行没有成员。 -/
lemma not_mem_out {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) :
    Rg.row g ≠ JR.r₁ - 1 ∧ Rg.row g ≠ JR.r₁ + JR.h := by
  obtain ⟨h1, h2, -, -⟩ := (JR.mem g).1 hg
  omega

/-- `g` 是成员而 `gs` 到不了 `g⁻`：`g` 是所在行最左的成员，`p (row g) = g`。 -/
lemma p_eq {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) (hno : ¬ Rg.Reach gs (Rg.prv g)) :
    JR.p (Rg.row g) = g := by
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem g).1 hg
  by_contra hne
  have hpr := JR.hp _ h1 h2
  have hd : Rg.dist (JR.p (Rg.row g)) g ≠ 0 := fun h => hne (eq_of_dist hpr h)
  apply hno
  have hgp := row_prv g
  have hq := JR.hq _ h1 h2
  have e1 := dist_add (g := JR.p (Rg.row g)) (h := g) (h' := Rg.prv g) hpr hgp.symm
  have e2 := dist_add (g := Rg.prv g) (h := g) (h' := JR.q (Rg.row g)) hgp hq.symm
  have e3 := dist_antisymm (g := g) (h := Rg.prv g) hgp.symm
  rw [dist_prv] at e1 e3
  have hm : Rg.prv g ∈ Rg.Jset gs ge := by
    rw [JR.mem, hgp]
    exact ⟨h1, h2, by omega, by omega⟩
  exact hm.1

/-- `g⁻` 是成员而 `g` 到不了 `ge`：`g⁻` 是所在行最右的成员，`q (row g) = g`。 -/
lemma q_eq {g : Rg.X} (hg : Rg.prv g ∈ Rg.Jset gs ge) (hno : ¬ Rg.Reach g ge) :
    JR.q (Rg.row g) = g := by
  have hgp := row_prv g
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hg
  rw [hgp] at h1 h2 h3 h4
  by_contra hne
  have hq := JR.hq _ h1 h2
  have hpr := JR.hp _ h1 h2
  have hd : Rg.dist g (JR.q (Rg.row g)) ≠ 0 := fun h => hne (eq_of_dist hq.symm h).symm
  apply hno
  have e1 := dist_add (g := Rg.prv g) (h := g) (h' := JR.q (Rg.row g)) hgp hq.symm
  have e2 := dist_add (g := JR.p (Rg.row g)) (h := Rg.prv g) (h' := g) (hpr.trans hgp.symm) hgp
  have e3 := dist_antisymm (g := g) (h := Rg.prv g) hgp.symm
  rw [dist_prv] at e3
  have hm : g ∈ Rg.Jset gs ge := (JR.mem g).2 ⟨h1, h2, by omega, by omega⟩
  exact hm.2

/-- 第 `i` 行有成员，则 `r₁ ≤ i < r₁ + h`。 -/
lemma row_mem {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) :
    JR.r₁ ≤ Rg.row g ∧ Rg.row g < JR.r₁ + JR.h := by
  obtain ⟨h1, h2, -, -⟩ := (JR.mem g).1 hg
  exact ⟨h1, h2⟩

end JRows

end RowGraph

namespace CoverFrame

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
variable {gs ge : Rg.X}

/-- 内点（`z⁻`、`z⁺` 都是成员）的邻点满足 `JTouch`。 -/
lemma Jset_touch {z w : Rg.X} (hz : z ∈ Rg.Jset gs ge) (hz' : Rg.prv z ∈ Rg.Jset gs ge)
    (h : Fr.adj z w) : Rg.JTouch gs ge w := by
  have h1 := ((Fr.adj_iff z w).1 h).2
  have h2 := ((Fr.adj_iff w z).1 (Fr.adj_symm _ _ h)).2
  exact ⟨Rew.reach_trans hz'.1 (Rew.reach_arc h1), Rew.reach_trans (Rew.reach_arc h2) hz.2⟩

include Fr in
/-- **`J` 有限**：`J` 与它的非零平移不交，`G` 的顶点有限。 -/
lemma Jset_finite [Finite V0]
    (hdisj : ∀ w : ℤ × ℤ, w ≠ 0 → ∀ g ∈ Rg.Jset gs ge, Rg.add g w ∉ Rg.Jset gs ge) :
    (Rg.Jset gs ge).Finite := by
  refine Set.Finite.of_finite_image (f := Fr.proj) (Set.toFinite _) ?_
  intro g hg g' hg' h
  obtain ⟨w, rfl⟩ := Fr.proj_eq g g' h
  by_contra hne
  have hw : w ≠ 0 := by
    rintro rfl
    exact hne (Rg.add_zero g).symm
  exact hdisj w hw g hg hg'

end CoverFrame


namespace RowGraph.JRows

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
  {gs ge : Rg.X} (JR : Rg.JRows gs ge)

/-! ## 行段的连通性 -/


/-- 相邻两行之间有一条两端都在行段上的边。 -/
lemma exists_cross {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i + 1 < JR.r₁ + JR.h) :
    ∃ a b, JR.Seg a ∧ JR.Seg b ∧ Rg.row a = i ∧ Rg.row b = i + 1 ∧ Fr.adj a b := by
  obtain ⟨x, y, hx, hy, hxy, hr⟩ := Jset_cross (JR.p_mem h1 (by omega))
    (JR.p_mem (i := i + 1) (by omega) h2) (JR.hp i h1 (by omega)) (JR.hp (i + 1) (by omega) h2)
  have hadj : Fr.adj (Rg.next x) y := by
    rw [Fr.adj_iff, prv_next]
    refine ⟨fun e => ?_, hxy⟩
    have := congrArg Rg.row e
    rw [Rg.row_next] at this
    omega
  rcases hr with ⟨hrx, hry⟩ | ⟨hrx, hry⟩
  · exact ⟨Rg.next x, y, JR.seg_next_of_mem hx, JR.seg_of_mem hy, by rw [Rg.row_next, hrx], hry,
      hadj⟩
  · exact ⟨y, Rg.next x, JR.seg_of_mem hy, JR.seg_next_of_mem hx, hry, by rw [Rg.row_next, hrx],
      Fr.adj_symm _ _ hadj⟩

/-- 行段内的相邻关系。 -/
def SAdj (x y : Rg.X) : Prop :=
  JR.Seg x ∧ JR.Seg y ∧ Fr.adj x y

lemma sadj_symm {x y : Rg.X} (h : JR.SAdj Fr x y) : JR.SAdj Fr y x :=
  ⟨h.2.1, h.1, Fr.adj_symm _ _ h.2.2⟩

lemma rtg_symm {x y : Rg.X} (h : Relation.ReflTransGen (JR.SAdj Fr) x y) :
    Relation.ReflTransGen (JR.SAdj Fr) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (JR.sadj_symm Fr hbc) ih

/-- 行段上的点与所在行的 `p` 在行段内连通。 -/
lemma conn_p {a : Rg.X} (ha : JR.Seg a) :
    Relation.ReflTransGen (JR.SAdj Fr) (JR.p (Rg.row a)) a := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  set r := Rg.row a with hr
  have hpr := JR.hp r h1 h2
  have hqr := JR.hq r h1 h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h3
  have key : ∀ k : ℕ, k ≤ n → JR.Seg ((Rg.next ^ (k : ℤ)) (JR.p r)) ∧
      Relation.ReflTransGen (JR.SAdj Fr) (JR.p r) ((Rg.next ^ (k : ℤ)) (JR.p r)) := by
    intro k hk
    have hseg : ∀ k : ℕ, k ≤ n → JR.Seg ((Rg.next ^ (k : ℤ)) (JR.p r)) := by
      intro k hk
      have hrow : Rg.row ((Rg.next ^ (k : ℤ)) (JR.p r)) = r := by
        rw [row_zpow', hpr]
      have e1 := dist_zpow (JR.p r) (k : ℤ)
      have e2 := dist_add (g := JR.p r) (h := (Rg.next ^ (k : ℤ)) (JR.p r))
        (h' := JR.q r) (hpr.trans hrow.symm) (hrow.trans hqr.symm)
      have e3 := dist_add (g := JR.p r) (h := a) (h' := JR.q r) (hpr.trans hr) (hr.symm.trans hqr.symm)
      unfold Seg
      rw [hrow]
      exact ⟨h1, h2, by omega, by omega⟩
    refine ⟨hseg k hk, ?_⟩
    induction k with
    | zero => simp only [Nat.cast_zero, zpow_zero, Equiv.Perm.one_apply]; exact .refl
    | succ k ih =>
      refine (ih (by omega)).tail ⟨hseg k (by omega), hseg (k + 1) hk, ?_⟩
      have : (Rg.next ^ ((k + 1 : ℕ) : ℤ)) (JR.p r) = Rg.next ((Rg.next ^ (k : ℤ)) (JR.p r)) := by
        rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by push_cast; ring, zpow_add_apply,
          ← next_eq_zpow]
      rw [this]
      exact Fr.adj_next _
  have ha : (Rg.next ^ (n : ℤ)) (JR.p r) = a := by
    rw [← hn]; exact dist_spec (hpr.trans hr)
  rw [← ha]
  exact (key n le_rfl).2

/-- **行段连通**。 -/
lemma conn {a b : Rg.X} (ha : JR.Seg a) (hb : JR.Seg b) :
    Relation.ReflTransGen (JR.SAdj Fr) a b := by
  have hsymm := fun {x y : Rg.X} (h : Relation.ReflTransGen (JR.SAdj Fr) x y) => JR.rtg_symm Fr h
  -- 每行的 `p` 与第 `r₁` 行的 `p` 连通
  have hrows : ∀ k : ℕ, (k : ℤ) < JR.h →
      Relation.ReflTransGen (JR.SAdj Fr) (JR.p JR.r₁) (JR.p (JR.r₁ + k)) := by
    intro k hk
    induction k with
    | zero =>
      rw [show JR.r₁ + ((0 : ℕ) : ℤ) = JR.r₁ by simp]
    | succ k ih =>
      obtain ⟨x, y, hx, hy, hxr, hyr, hxy⟩ := JR.exists_cross Fr (i := JR.r₁ + k)
        (by omega) (by push_cast at hk; omega)
      have h1 := JR.conn_p Fr hx
      have h2 := JR.conn_p Fr hy
      rw [hxr] at h1
      rw [hyr] at h2
      refine ((ih (by omega)).trans h1).trans (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨hx, hy, hxy⟩) ?_)
      have := hsymm h2
      convert this using 2
      push_cast; ring
  have hto : ∀ c, JR.Seg c → Relation.ReflTransGen (JR.SAdj Fr) (JR.p JR.r₁) c := by
    intro c hc
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Rg.row c - JR.r₁ by have := hc.1; omega)
    have := hrows k (by have := hc.2.1; omega)
    rw [show JR.r₁ + (k : ℤ) = Rg.row c by omega] at this
    exact this.trans (JR.conn_p Fr hc)
  exact (hsymm (hto a ha)).trans (hto b hb)

/-- **内点的邻点**：在行段上，或在第 `r₁ - 1` / `r₁ + h` 行且满足 `JTouch`。 -/
lemma inner_adj {z w : Rg.X} (hz : JR.Inner z) (h : Fr.adj z w) :
    JR.Seg w ∨ (Rg.row w = JR.r₁ - 1 ∧ Rg.JTouch gs ge w) ∨
      (Rg.row w = JR.r₁ + JR.h ∧ Rg.JTouch gs ge w) := by
  obtain ⟨hz1, hz2⟩ := JR.inner_mem hz
  have ht := Fr.Jset_touch hz1 hz2 h
  have hr := Fr.adj_row h
  obtain ⟨h1, h2, -, -⟩ := hz
  by_cases hw1 : JR.r₁ ≤ Rg.row w
  · by_cases hw2 : Rg.row w < JR.r₁ + JR.h
    · exact Or.inl (JR.seg_of_touch ht hw1 hw2)
    · exact Or.inr (Or.inr ⟨by omega, ht⟩)
  · exact Or.inr (Or.inl ⟨by omega, ht⟩)

/-- 第 `r₁ - 1` 行至多一个 `JTouch` 点。 -/
lemma touch_unique_bot {w w' : Rg.X} (hw : Rg.JTouch gs ge w)
    (hw' : Rg.JTouch gs ge w') (hr : Rg.row w = JR.r₁ - 1) (hr' : Rg.row w' = JR.r₁ - 1) :
    w = w' :=
  Jset_touch_unique hw hw' (hr.trans hr'.symm) fun x hx e =>
    (JR.not_mem_out hx).1 (e.trans hr)

/-- 第 `r₁ + h` 行至多一个 `JTouch` 点。 -/
lemma touch_unique_top {w w' : Rg.X} (hw : Rg.JTouch gs ge w)
    (hw' : Rg.JTouch gs ge w') (hr : Rg.row w = JR.r₁ + JR.h) (hr' : Rg.row w' = JR.r₁ + JR.h) :
    w = w' :=
  Jset_touch_unique hw hw' (hr.trans hr'.symm) fun x hx e =>
    (JR.not_mem_out hx).2 (e.trans hr)

end RowGraph.JRows

end GNW.Five
