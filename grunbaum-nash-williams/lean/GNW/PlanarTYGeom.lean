module

public import GNW.PlanarTYSetup

@[expose] public section

/-!
# Thomas–Yu (2.6) 的证明：外圈上的分隔论证

本文件的几何事实都由外圈上的不交叉（`IsFaceCycle.sep`，即 `faceCycle_noCross`）得到：
`p < m < q ≤ j` 时，从 `c_p` 到 `c_q` 的路与从 `c_m` 到 `c_{j+1}`（或到 `c_0`）的路必相交。
`c_{j+1}`、`c_0` 是 `T` 的两端，所以从 `c_m` 经一个分支走到 `T` 再沿 `T` 走到一端的路，
与另一分支内连接 `c_p`、`c_q` 的路不交，从而得到矛盾。所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

/-! ## 不交叉的两种形式 -/

/-- `p < m < q ≤ j`：`c_p`–`c_q` 路与 `c_m`–`c_{j+1}` 路相交。 -/
lemma cross_end {p m q : ℕ} (hpm : p < m) (hmq : m < q) (hq : q ≤ X.j) {l₁ l₂ : List V}
    (h₁ : P.IsPathFT l₁ (X.c p) (X.c q)) (h₂ : P.IsPathFT l₂ (X.c m) (X.c (X.j + 1))) :
    ∃ z, z ∈ l₁ ∧ z ∈ l₂ :=
  IsFaceCycle.sep P X.hC hpm hmq (by have := X.j_lt_n; omega) X.hjn (Or.inr (by omega)) h₁ h₂

/-- `0 < p < m < q ≤ j`：`c_p`–`c_q` 路与 `c_m`–`c_0` 路相交。 -/
lemma cross_start {p m q : ℕ} (hp : 0 < p) (hpm : p < m) (hmq : m < q) (hq : q ≤ X.j)
    {l₁ l₂ : List V} (h₁ : P.IsPathFT l₁ (X.c p) (X.c q))
    (h₂ : P.IsPathFT l₂ (X.c m) (X.c 0)) : ∃ z, z ∈ l₁ ∧ z ∈ l₂ :=
  IsFaceCycle.sep P X.hC hpm hmq (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega)
    (Or.inl hp) h₁ h₂

/-! ## 分点 -/

lemma cut_i : X.IsCut X.i := by
  refine ⟨le_rfl, X.hij, ?_⟩
  intro w _ p hp q _ h
  have := (X.mem_SAtt.1 hp).1; omega

lemma cut_j : X.IsCut X.j := by
  refine ⟨X.hij, le_rfl, ?_⟩
  intro w _ p _ q hq h
  have := (X.mem_SAtt.1 hq).2.1; omega

/-- 有组时，有一个分支同时附着于 `c_{nxt m}` 与 `c_m`。 -/
lemma spanning {m : ℕ} (hg : (X.grp m).Nonempty) :
    ∃ w ∈ P.verts \ X.R, X.nxt m ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  have h := X.mem_grp.1 ((X.grp m).min'_mem hg)
  rw [X.nxt_eq_min hg]
  exact h.2.2

lemma nxt_mem_grp {m : ℕ} (hg : (X.grp m).Nonempty) : X.nxt m ∈ X.grp m := by
  rw [X.nxt_eq_min hg]; exact (X.grp m).min'_mem hg

lemma nxt_le_of_mem_grp {m a : ℕ} (ha : a ∈ X.grp m) : X.nxt m ≤ a := by
  rw [X.nxt_eq_min ⟨a, ha⟩]; exact (X.grp m).min'_le a ha

/-- 两个分点之间若有某分支的 `S` 附着点，则该分支在 `S` 上的附着点都在这两个分点之间。 -/
lemma SAtt_sub_of_between {a m : ℕ} (ha : X.IsCut a) (hm : X.IsCut m) {w : V}
    (hw : w ∈ P.verts \ X.R) {y : ℕ} (hy : y ∈ X.SAtt w) (hay : a < y) (hym : y < m) :
    X.SAtt w ⊆ Finset.Icc a m := by
  intro q hq
  rw [Finset.mem_Icc]
  constructor
  · by_contra h
    exact ha.2.2 w hw q hq y hy ⟨by omega, hay⟩
  · by_contra h
    exact hm.2.2 w hw y hy q hq ⟨hym, by omega⟩

/-- 组内部没有分点。 -/
lemma not_cut_inside {m : ℕ} (hg : (X.grp m).Nonempty) {y : ℕ} (h1 : X.nxt m < y)
    (h2 : y < m) : ¬ X.IsCut y := by
  intro hy
  obtain ⟨w, hw, ha, hm⟩ := X.spanning hg
  exact hy.2.2 w hw _ ha _ hm ⟨h1, h2⟩

/-- 分点 `m1 < m2` 且 `m2` 有组时，`m1 ≤ nxt m2`。 -/
lemma cut_le_nxt {m1 m2 : ℕ} (h1 : X.IsCut m1) (hg : (X.grp m2).Nonempty) (h12 : m1 < m2) :
    m1 ≤ X.nxt m2 := by
  by_contra h
  exact X.not_cut_inside hg (by omega) h12 h1

/-! ## 辅助：用可达集合表述的不交叉、分支与 `T` 上的可达 -/

/-- `IsFaceCycle.sep` 的可达集合形式：`A` 中 `c_l` 可达 `c_r`，`B` 中 `c_m` 可达 `c_{m'}`，
下标交错时 `A`、`B` 有公共点。 -/
lemma geo_sep {l m r m' : ℕ} (hlm : l < m) (hmr : m < r) (hr : r < X.n) (hm' : m' < X.n)
    (hout : m' < l ∨ r < m') {A B : Set V} (hA : P.ReachIn A (X.c l) (X.c r)) (hlA : X.c l ∈ A)
    (hB : P.ReachIn B (X.c m) (X.c m')) (hmB : X.c m ∈ B) : ∃ z, z ∈ A ∧ z ∈ B := by
  obtain ⟨p, hp, hpA⟩ := P.exists_isPathFT_of_reachIn hA (X.c_mem_verts l) hlA
  obtain ⟨q, hq, hqB⟩ := P.exists_isPathFT_of_reachIn hB (X.c_mem_verts m) hmB
  obtain ⟨z, hz1, hz2⟩ := IsFaceCycle.sep P X.hC hlm hmr hr hm' hout hp hq
  exact ⟨z, hpA z hz1, hqB z hz2⟩

/-- 分支的两个附着点经分支可达。 -/
lemma geo_reach_att {w p q : V} (hp : p ∈ P.att X.R w) (hq : q ∈ P.att X.R w) :
    P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} p q := by
  obtain ⟨-, z1, hz1, hz1p⟩ := P.mem_att.1 hp
  obtain ⟨-, z2, hz2, hz2q⟩ := P.mem_att.1 hq
  have h1 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} p z1 :=
    P.reachIn_of_adj (P.adj_symm hz1p) (Or.inr (Or.inl rfl)) (Or.inl hz1)
  have h2 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} z1 z2 :=
    P.reachIn_mono (fun z hz => Or.inl hz) (P.reachIn_of_mem_comp hz1 hz2)
  have h3 : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = p ∨ z = q} z2 q :=
    P.reachIn_of_adj hz2q (Or.inl hz2) (Or.inr (Or.inr rfl))
  exact P.reachIn_trans (P.reachIn_trans h1 h2) h3

/-- `T` 上一点沿 `T` 可达 `c_{j+1}`。 -/
lemma geo_reach_T_end {t : V} (ht : t ∈ X.T) : P.ReachIn {z | z ∈ X.T} t (X.c (X.j + 1)) := by
  obtain ⟨l₁, l₂, hl, -, h₂⟩ := X.hT.exists_split ht
  exact h₂.reachIn (fun z hz => by
    rw [Set.mem_setOf_eq, hl]; exact List.mem_append_right _ hz)

/-- 路上两个不同点 `a`、`b`：按先后切出不交的前段（到先出现者）与后段（从后出现者起）。 -/
lemma geo_path_two_split {l : List V} {x y a b : V} (h : P.IsPathFT l x y) (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) :
    (∃ L₁ L₂, P.IsPathFT L₁ x a ∧ P.IsPathFT L₂ b y ∧ (∀ z ∈ L₁, z ∈ l) ∧ (∀ z ∈ L₂, z ∈ l) ∧
      ∀ z ∈ L₁, z ∉ L₂) ∨
    (∃ L₁ L₂, P.IsPathFT L₁ x b ∧ P.IsPathFT L₂ a y ∧ (∀ z ∈ L₁, z ∈ l) ∧ (∀ z ∈ L₂, z ∈ l) ∧
      ∀ z ∈ L₁, z ∉ L₂) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h.exists_split ha
  rcases List.mem_append.1 hb with hb1 | hb2
  · -- `b` 在 `a` 之前
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb1
    have h' : P.IsPathFT (m₁ ++ b :: (m₂ ++ a :: l₂)) x y := by
      have := h; rwa [List.append_assoc, List.cons_append] at this
    have hnd : ((m₁ ++ [b]) ++ (m₂ ++ a :: l₂)).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact h'.1.nodup
    right
    refine ⟨m₁ ++ [b], a :: l₂, h'.split.1, h₂, ?_, ?_, ?_⟩
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz1 hz2
      exact (List.nodup_append.1 hnd).2.2 z hz1 z (List.mem_append_right _ hz2) rfl
  · rcases List.mem_cons.1 hb2 with hba | hb2
    · exact absurd hba.symm hab
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb2
    have h₂' : P.IsPathFT ((a :: m₁) ++ b :: m₂) a y := h₂
    have hnd : ((l₁ ++ [a]) ++ (m₁ ++ b :: m₂)).Nodup := by
      rw [List.append_assoc, List.singleton_append]; exact h.1.nodup
    left
    refine ⟨l₁ ++ [a], b :: m₂, h₁, h₂'.split.2, ?_, ?_, ?_⟩
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    · intro z hz1 hz2
      exact (List.nodup_append.1 hnd).2.2 z hz1 z (List.mem_append_right _ hz2) rfl

lemma S_not_comp {z w : V} (hz : z ∈ X.S) : z ∉ P.comp X.R w :=
  P.not_mem_comp_of_mem (X.mem_R.2 (Or.inl hz))

lemma T_not_comp {z w : V} (hz : z ∈ X.T) : z ∉ P.comp X.R w :=
  P.not_mem_comp_of_mem (X.mem_R.2 (Or.inr hz))

lemma comp_ne_c {w z : V} {s : ℕ} (hz : z ∈ P.comp X.R w) (hs1 : X.i ≤ s) (hs2 : s ≤ X.j) :
    z ≠ X.c s := by
  rintro rfl; exact X.S_not_comp (X.c_mem_S hs1 hs2) hz

lemma c_not_T {s : ℕ} (hs1 : X.i ≤ s) (hs2 : s ≤ X.j) : X.c s ∉ X.T :=
  fun h => X.T_not_S h (X.c_mem_S hs1 hs2)

/-- 两个分支的 `S` 附着下标交错 `x₁ < y₁ < x₂ < y₂` 时，它们是同一个分支。 -/
lemma comp_eq_of_interleave {w₁ w₂ : V} {x₁ y₁ x₂ y₂ : ℕ} (h1 : x₁ < y₁) (h2 : y₁ < x₂)
    (h3 : x₂ < y₂) (hx₁ : x₁ ∈ X.SAtt w₁) (hx₂ : x₂ ∈ X.SAtt w₁) (hy₁ : y₁ ∈ X.SAtt w₂)
    (hy₂ : y₂ ∈ X.SAtt w₂) : P.comp X.R w₁ = P.comp X.R w₂ := by
  rcases P.comp_eq_or_disjoint X.R w₁ w₂ with h | hd
  · exact h
  exfalso
  have hx₁' := X.mem_SAtt.1 hx₁
  have hx₂' := X.mem_SAtt.1 hx₂
  have hy₁' := X.mem_SAtt.1 hy₁
  have hy₂' := X.mem_SAtt.1 hy₂
  have hjn := X.j_lt_n
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep h1 h2 (by omega) (by omega) (Or.inr h3)
    (X.geo_reach_att hx₁'.2.2 hx₂'.2.2) (Or.inr (Or.inl rfl))
    (X.geo_reach_att hy₁'.2.2 hy₂'.2.2) (Or.inr (Or.inl rfl))
  simp only [Set.mem_setOf_eq] at hzA hzB
  rcases hzA with hz | rfl | rfl
  · rcases hzB with hz' | rfl | rfl
    · exact Finset.disjoint_left.1 hd hz hz'
    · exact X.comp_ne_c hz hy₁'.1 hy₁'.2.1 rfl
    · exact X.comp_ne_c hz hy₂'.1 hy₂'.2.1 rfl
  · rcases hzB with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hx₁'.1 hx₁'.2.1 rfl
    · have := (X.c_eq_iff hx₁'.2.1 hy₁'.2.1).1 hz'; omega
    · have := (X.c_eq_iff hx₁'.2.1 hy₂'.2.1).1 hz'; omega
  · rcases hzB with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hx₂'.1 hx₂'.2.1 rfl
    · have := (X.c_eq_iff hx₂'.2.1 hy₁'.2.1).1 hz'; omega
    · have := (X.c_eq_iff hx₂'.2.1 hy₂'.2.1).1 hz'; omega

/-- 下一个分点仍是分点。 -/
theorem nxt_cut {m : ℕ} (hm : X.IsCut m) (him : X.i < m) :
    X.IsCut (X.nxt m) ∧ X.i ≤ X.nxt m := by
  have hmj := hm.2.1
  by_cases hg : (X.grp m).Nonempty
  · have ha := X.mem_grp.1 (X.nxt_mem_grp hg)
    refine ⟨⟨ha.1, by omega, ?_⟩, ha.1⟩
    intro w hw p hp q hq hpq
    obtain ⟨hpa, haq⟩ := hpq
    rcases lt_trichotomy q m with hqm | hqm | hqm
    · obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
      have hc := X.comp_eq_of_interleave hpa haq hqm hp hq ha0 hm0
      have hS : X.SAtt w = X.SAtt w0 := by
        apply X.SAtt_eq_of_mem_comp; rw [← hc]; exact P.mem_comp_self hw
      have hmw : m ∈ X.SAtt w := by rw [hS]; exact hm0
      have hp' : p ∈ X.grp m := X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hmw⟩
      have := X.nxt_le_of_mem_grp hp'; omega
    · subst hqm
      have hp' : p ∈ X.grp q := X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hq⟩
      have := X.nxt_le_of_mem_grp hp'; omega
    · exact hm.2.2 w hw p hp q hq ⟨by omega, hqm⟩
  · rw [X.nxt_eq_pred hg]
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    intro w hw p hp q hq hpq
    obtain ⟨hpa, haq⟩ := hpq
    rcases Nat.lt_or_ge m q with hqm | hqm
    · exact hm.2.2 w hw p hp q hq ⟨by omega, hqm⟩
    · have hqm' : q = m := by omega
      subst hqm'
      exact hg ⟨p, X.mem_grp.2 ⟨(X.mem_SAtt.1 hp).1, by omega, w, hw, hp, hq⟩⟩

/-- 附着于 `S` 的分支不含外圈上 `c_t`（`j + 1 < t < n`）。 -/
theorem far_not_mem {w : V} (hw : w ∈ P.verts \ X.R) (hS : (X.SAtt w).Nonempty) {t : ℕ}
    (ht1 : X.j + 1 < t) (ht2 : t < X.n) : X.c t ∉ P.comp X.R w := by
  intro hct
  obtain ⟨y, hy⟩ := hS
  have hy' := X.mem_SAtt.1 hy
  obtain ⟨-, z0, hz0, hz0y⟩ := P.mem_att.1 hy'.2.2
  have hB : P.ReachIn {z | z ∈ P.comp X.R w ∨ z = X.c y} (X.c y) (X.c t) :=
    P.reachIn_trans (P.reachIn_of_adj (P.adj_symm hz0y) (Or.inr rfl) (Or.inl hz0))
      (P.reachIn_mono (fun z hz => Or.inl hz) (P.reachIn_of_mem_comp hz0 hct))
  have hA : P.ReachIn {z | z ∈ X.T} (X.c 0) (X.c (X.j + 1)) := X.hT.reachIn (fun z hz => hz)
  have hi := X.hi
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep (l := 0) (m := y) (r := X.j + 1) (m' := t)
    (by omega) (by omega) X.hjn ht2 (Or.inr ht1) hA X.hT.first_mem hB (Or.inr rfl)
  simp only [Set.mem_setOf_eq] at hzA hzB
  rcases hzB with hz | rfl
  · exact X.T_not_comp hzA hz
  · exact X.c_not_T hy'.1 hy'.2.1 hzA

/-- 组内 `TAtt` 非空的分支同时附着于 `c_a` 与 `c_m`（`a = nxt m`）。 -/
lemma att_both {m : ℕ} (hg : (X.grp m).Nonempty) {w : V}
    (hw : w ∈ X.GComp (X.nxt m) m) {t : V} (ht : t ∈ X.TAtt w) :
    X.nxt m ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  obtain ⟨hwR, hsub, hne, hna, hnm⟩ := X.mem_GComp.1 hw
  obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
  rcases P.comp_eq_or_disjoint X.R w w0 with hc | hd
  · have hS : X.SAtt w = X.SAtt w0 := by
      apply X.SAtt_eq_of_mem_comp; rw [← hc]; exact P.mem_comp_self hwR
    rw [hS]; exact ⟨ha0, hm0⟩
  have key : ∀ y ∈ X.SAtt w, y = X.nxt m ∨ y = m := by
    intro y hy
    have hy1 := Finset.mem_Icc.1 (hsub hy)
    by_contra hyy
    have hay : X.nxt m < y := lt_of_le_of_ne hy1.1 (fun h => hyy (Or.inl h.symm))
    have hym : y < m := lt_of_le_of_ne hy1.2 (fun h => hyy (Or.inr h))
    have hy' := X.mem_SAtt.1 hy
    have ha0' := X.mem_SAtt.1 ha0
    have hm0' := X.mem_SAtt.1 hm0
    have ht' := X.mem_TAtt.1 ht
    have htT := X.TAtt_mem_T ht
    have hjn := X.hjn
    have hB : P.ReachIn {z | (z ∈ P.comp X.R w ∨ z = X.c y ∨ z = t) ∨ z ∈ X.T}
        (X.c y) (X.c (X.j + 1)) :=
      P.reachIn_trans (P.reachIn_mono (fun z hz => Or.inl hz) (X.geo_reach_att hy'.2.2 ht'.1))
        (P.reachIn_mono (fun z hz => Or.inr hz) (X.geo_reach_T_end htT))
    obtain ⟨z, hzA, hzB⟩ := X.geo_sep hay hym (by omega) hjn (Or.inr (by omega))
      (X.geo_reach_att ha0'.2.2 hm0'.2.2) (Or.inr (Or.inl rfl)) hB
      (Or.inl (Or.inr (Or.inl rfl)))
    simp only [Set.mem_setOf_eq] at hzA hzB
    have hzB' : z ∈ P.comp X.R w ∨ z = X.c y ∨ z ∈ X.T := by
      rcases hzB with (h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [h]; exact htT))
      · exact Or.inr (Or.inr h)
    rcases hzA with hz | rfl | rfl
    · rcases hzB' with hz' | rfl | hz'
      · exact Finset.disjoint_left.1 hd hz' hz
      · exact X.comp_ne_c hz hy'.1 hy'.2.1 rfl
      · exact X.T_not_comp hz' hz
    · rcases hzB' with hz' | hz' | hz'
      · exact X.comp_ne_c hz' ha0'.1 ha0'.2.1 rfl
      · have := (X.c_eq_iff ha0'.2.1 hy'.2.1).1 hz'; omega
      · exact X.c_not_T ha0'.1 ha0'.2.1 hz'
    · rcases hzB' with hz' | hz' | hz'
      · exact X.comp_ne_c hz' hm0'.1 hm0'.2.1 rfl
      · have := (X.c_eq_iff hm0'.2.1 hy'.2.1).1 hz'; omega
      · exact X.c_not_T hm0'.1 hm0'.2.1 hz'
  constructor
  · by_contra ha
    refine hnm ((hne.subset_singleton_iff).1 fun y hy => ?_)
    rcases key y hy with h | h
    · exact absurd (h ▸ hy) ha
    · rw [h]; exact Finset.mem_singleton_self _
  · by_contra hm'
    refine hna ((hne.subset_singleton_iff).1 fun y hy => ?_)
    rcases key y hy with h | h
    · rw [h]; exact Finset.mem_singleton_self _
    · exact absurd (h ▸ hy) hm'

/-- 两个不交的分支：`w` 附着于 `c_m` 与 `T` 前段末点 `t`，`w'` 附着于 `c_a` 与 `T` 后段首点
`t'`（`a < m`），不可能。 -/
lemma no_cross_T {w w' : V} (hd : Disjoint (P.comp X.R w) (P.comp X.R w')) {a m : ℕ}
    (ha : a ∈ X.SAtt w') (hm : m ∈ X.SAtt w) (ham : a < m)
    {t t' : V} (ht : t ∈ P.att X.R w) (ht' : t' ∈ P.att X.R w')
    {L₁ L₂ : List V} (h₁ : P.IsPathFT L₁ (X.c 0) t) (h₂ : P.IsPathFT L₂ t' (X.c (X.j + 1)))
    (hL₁ : ∀ z ∈ L₁, z ∈ X.T) (hL₂ : ∀ z ∈ L₂, z ∈ X.T) (hL : ∀ z ∈ L₁, z ∉ L₂) : False := by
  have ha' := X.mem_SAtt.1 ha
  have hm' := X.mem_SAtt.1 hm
  have hi := X.hi
  have hjn := X.hjn
  have hA : P.ReachIn {z | z ∈ L₁ ∨ (z ∈ P.comp X.R w ∨ z = t ∨ z = X.c m)} (X.c 0) (X.c m) :=
    P.reachIn_trans (h₁.reachIn (fun z hz => Or.inl hz))
      (P.reachIn_mono (fun z hz => Or.inr hz) (X.geo_reach_att ht hm'.2.2))
  have hB : P.ReachIn {z | (z ∈ P.comp X.R w' ∨ z = X.c a ∨ z = t') ∨ z ∈ L₂}
      (X.c a) (X.c (X.j + 1)) :=
    P.reachIn_trans (P.reachIn_mono (fun z hz => Or.inl hz) (X.geo_reach_att ha'.2.2 ht'))
      (h₂.reachIn (fun z hz => Or.inr hz))
  obtain ⟨z, hzA, hzB⟩ := X.geo_sep (l := 0) (m := a) (r := m) (m' := X.j + 1)
    (by omega) ham (by omega) hjn (Or.inr (by omega)) hA (Or.inl h₁.first_mem) hB
    (Or.inl (Or.inr (Or.inl rfl)))
  simp only [Set.mem_setOf_eq] at hzA hzB
  have hzA' : z ∈ L₁ ∨ z ∈ P.comp X.R w ∨ z = X.c m := by
    rcases hzA with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (by rw [h]; exact h₁.last_mem)
    · exact Or.inr (Or.inr h)
  have hzB' : z ∈ P.comp X.R w' ∨ z = X.c a ∨ z ∈ L₂ := by
    rcases hzB with (h | h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [h]; exact h₂.first_mem))
    · exact Or.inr (Or.inr h)
  rcases hzA' with hz | hz | rfl
  · rcases hzB' with hz' | rfl | hz'
    · exact X.T_not_comp (hL₁ z hz) hz'
    · exact X.c_not_T ha'.1 ha'.2.1 (hL₁ _ hz)
    · exact hL z hz hz'
  · rcases hzB' with hz' | rfl | hz'
    · exact Finset.disjoint_left.1 hd hz hz'
    · exact X.comp_ne_c hz ha'.1 ha'.2.1 rfl
    · exact X.T_not_comp (hL₂ z hz') hz
  · rcases hzB' with hz' | hz' | hz'
    · exact X.comp_ne_c hz' hm'.1 hm'.2.1 rfl
    · have := (X.c_eq_iff hm'.2.1 ha'.2.1).1 hz'; omega
    · exact X.c_not_T hm'.1 hm'.2.1 (hL₂ _ hz')

/-- 组内两个分支的 `T` 附着点：或相同，或两分支相同。 -/
lemma TAtt_eq_or_comp_eq {m : ℕ} (hg : (X.grp m).Nonempty)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ X.GComp (X.nxt m) m) (hw₂ : w₂ ∈ X.GComp (X.nxt m) m)
    {t₁ t₂ : V} (ht₁ : t₁ ∈ X.TAtt w₁) (ht₂ : t₂ ∈ X.TAtt w₂) :
    t₁ = t₂ ∨ P.comp X.R w₁ = P.comp X.R w₂ := by
  by_cases h12 : t₁ = t₂
  · exact Or.inl h12
  right
  rcases P.comp_eq_or_disjoint X.R w₁ w₂ with hc | hd
  · exact hc
  exfalso
  obtain ⟨ha₁, hm₁⟩ := X.att_both hg hw₁ ht₁
  obtain ⟨ha₂, hm₂⟩ := X.att_both hg hw₂ ht₂
  have ham : X.nxt m < m := (X.mem_grp.1 (X.nxt_mem_grp hg)).2.1
  rcases geo_path_two_split X.hT (X.TAtt_mem_T ht₁) (X.TAtt_mem_T ht₂) h12 with
    ⟨L₁, L₂, h₁, h₂, hL₁, hL₂, hL⟩ | ⟨L₁, L₂, h₁, h₂, hL₁, hL₂, hL⟩
  · exact X.no_cross_T hd ha₂ hm₁ ham (X.mem_TAtt.1 ht₁).1 (X.mem_TAtt.1 ht₂).1 h₁ h₂
      hL₁ hL₂ hL
  · exact X.no_cross_T hd.symm ha₁ hm₂ ham (X.mem_TAtt.1 ht₂).1 (X.mem_TAtt.1 ht₁).1 h₁ h₂
      hL₁ hL₂ hL

/-- 组的 `U` 至多两点。 -/
theorem U_card {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty) :
    (X.U (X.nxt m) m).card ≤ 2 := by
  rcases (X.U (X.nxt m) m).eq_empty_or_nonempty with h | ⟨t₁, ht₁⟩
  · rw [h]; simp
  obtain ⟨w₁, hw₁, ht₁'⟩ := X.mem_U.1 ht₁
  have hsub : X.U (X.nxt m) m ⊆ X.TAtt w₁ := by
    intro z hz
    obtain ⟨w₂, hw₂, hz'⟩ := X.mem_U.1 hz
    rcases X.TAtt_eq_or_comp_eq hg hw₁ hw₂ ht₁' hz' with h | h
    · rw [← h]; exact ht₁'
    · have : X.TAtt w₂ = X.TAtt w₁ := by
        apply X.TAtt_eq_of_mem_comp; rw [h]; exact P.mem_comp_self (X.mem_GComp.1 hw₂).1
      rw [← this]; exact hz'
  refine (Finset.card_le_card hsub).trans ?_
  obtain ⟨hw₁R, -, ⟨y, hy⟩, -, -⟩ := X.mem_GComp.1 hw₁
  have hy' := X.mem_SAtt.1 hy
  obtain ⟨-, z, hz, hzy⟩ := P.mem_att.1 hy'.2.2
  exact X.hT2 w₁ hw₁R ⟨z, hz, Or.inl ⟨X.c y, X.c_mem_S hy'.1 hy'.2.1, hzy⟩⟩

/-- 组的区域除去两端与 `U` 外，在原图中的邻点都还在区域内。 -/
theorem Wg_closed {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {x : V} (hx : x ∈ X.Wg (X.nxt m) m)
    (hxX : x ∉ insert (X.c (X.nxt m)) (insert (X.c m) (X.U (X.nxt m) m))) {y : V}
    (hxy : P.adj x y) : y ∈ X.Wg (X.nxt m) m := by
  have hxa : x ≠ X.c (X.nxt m) := fun h => hxX (by rw [h]; simp)
  have hxm : x ≠ X.c m := fun h => hxX (by rw [h]; simp)
  have hxU : x ∉ X.U (X.nxt m) m := fun h => hxX (by simp [h])
  obtain ⟨hacut, hia⟩ := X.nxt_cut hm him
  have ham : X.nxt m < m := (X.mem_grp.1 (X.nxt_mem_grp hg)).2.1
  have hmj := hm.2.1
  have hjn := X.hjn
  rcases X.mem_Wg.1 hx with hxarc | hxG | hxU'
  · -- `x = c_z`，`a < z < m`
    obtain ⟨z, hz1, hz2, rfl⟩ := X.mem_arc.1 hxarc
    have hza : X.nxt m < z := lt_of_le_of_ne hz1 (fun h => hxa (by rw [h]))
    have hzm : z < m := lt_of_le_of_ne hz2 (fun h => hxm (by rw [h]))
    obtain ⟨w0, hw0, ha0, hm0⟩ := X.spanning hg
    have ha0' := X.mem_SAtt.1 ha0
    have hm0' := X.mem_SAtt.1 hm0
    have hA := X.geo_reach_att ha0'.2.2 hm0'.2.2
    by_cases hyR : y ∈ X.R
    · rcases X.mem_R.1 hyR with hyS | hyT
      · obtain ⟨q, hq1, hq2, rfl⟩ := X.mem_S.1 hyS
        -- 弦 `[c_z, c_q]` 与 `c_a → w0 → c_m` 不能交错
        have chord : q < X.nxt m ∨ m < q → False := by
          intro hout
          have hB : P.ReachIn {v | v = X.c z ∨ v = X.c q} (X.c z) (X.c q) :=
            P.reachIn_of_adj hxy (Or.inl rfl) (Or.inr rfl)
          obtain ⟨v, hvA, hvB⟩ := X.geo_sep hza hzm (by omega) (by omega) hout hA
            (Or.inr (Or.inl rfl)) hB (Or.inl rfl)
          simp only [Set.mem_setOf_eq] at hvA hvB
          rcases hvB with rfl | rfl
          · rcases hvA with hv | hv | hv
            · exact X.comp_ne_c hv (by omega) (by omega) rfl
            · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
            · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
          · rcases hvA with hv | hv | hv
            · exact X.comp_ne_c hv hq1 hq2 rfl
            · have := (X.c_eq_iff hq2 (by omega)).1 hv; omega
            · have := (X.c_eq_iff hq2 (by omega)).1 hv; omega
        rcases Nat.lt_or_ge q (X.nxt m) with hqa | hqa
        · exact absurd (Or.inl hqa) chord
        rcases Nat.lt_or_ge m q with hqm | hqm
        · exact absurd (Or.inr hqm) chord
        exact X.mem_Wg.2 (Or.inl (X.c_mem_arc hqa hqm))
      · -- `y ∈ T`：`c_z → y → T → c_{j+1}` 与 `c_a → w0 → c_m` 交错
        exfalso
        have hB : P.ReachIn {v | v = X.c z ∨ v ∈ X.T} (X.c z) (X.c (X.j + 1)) :=
          P.reachIn_trans (P.reachIn_of_adj hxy (Or.inl rfl) (Or.inr hyT))
            (P.reachIn_mono (fun v hv => Or.inr hv) (X.geo_reach_T_end hyT))
        obtain ⟨v, hvA, hvB⟩ := X.geo_sep hza hzm (by omega) hjn (Or.inr (by omega)) hA
          (Or.inr (Or.inl rfl)) hB (Or.inl rfl)
        simp only [Set.mem_setOf_eq] at hvA hvB
        rcases hvB with rfl | hvT
        · rcases hvA with hv | hv | hv
          · exact X.comp_ne_c hv (by omega) (by omega) rfl
          · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
          · have := (X.c_eq_iff (by omega) (by omega)).1 hv; omega
        · rcases hvA with hv | rfl | rfl
          · exact X.T_not_comp hvT hv
          · exact X.c_not_T (by omega) (by omega) hvT
          · exact X.c_not_T (by omega) (by omega) hvT
    · -- `y ∉ R`：`y` 的分支附着于 `c_z`，由分点得它在组内
      have hyV : y ∈ P.verts \ X.R := Finset.mem_sdiff.2 ⟨P.adj_mem' hxy, hyR⟩
      have hzS : z ∈ X.SAtt y := X.mem_SAtt.2 ⟨by omega, by omega,
        P.mem_att_of_adj (P.mem_comp_self hyV) (P.adj_symm hxy)
          (X.mem_R.2 (Or.inl (X.c_mem_S (by omega) (by omega))))⟩
      have hsub := X.SAtt_sub_of_between hacut hm hyV hzS hza hzm
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨hyV, hsub, ⟨z, hzS⟩, ?_, ?_⟩)))
      · intro h; rw [h] at hzS; have := Finset.mem_singleton.1 hzS; omega
      · intro h; rw [h] at hzS; have := Finset.mem_singleton.1 hzS; omega
  · obtain ⟨hxV, hsub, hne, hna, hnm⟩ := X.mem_GComp.1 hxG
    by_cases hyR : y ∈ X.R
    · rcases X.mem_R.1 hyR with hyS | hyT
      · obtain ⟨q, hq1, hq2, rfl⟩ := X.mem_S.1 hyS
        have hq : q ∈ X.SAtt x :=
          X.mem_SAtt.2 ⟨hq1, hq2, P.mem_att_of_adj (P.mem_comp_self hxV) hxy hyR⟩
        have := Finset.mem_Icc.1 (hsub hq)
        exact X.mem_Wg.2 (Or.inl (X.c_mem_arc this.1 this.2))
      · have hyS : y ∉ X.S := X.T_not_S hyT
        have : y ∈ X.TAtt x :=
          X.mem_TAtt.2 ⟨P.mem_att_of_adj (P.mem_comp_self hxV) hxy hyR, hyS⟩
        exact X.mem_Wg.2 (Or.inr (Or.inr (X.mem_U.2 ⟨x, hxG, this⟩)))
    · have hyc : y ∈ P.comp X.R x := P.mem_comp_of_adj (P.mem_comp_self hxV) hxy hyR
      have hS := X.SAtt_eq_of_mem_comp hyc
      have hyV : y ∈ P.verts \ X.R := P.comp_subset _ _ hyc
      refine X.mem_Wg.2 (Or.inr (Or.inl ?_))
      rw [X.mem_GComp, hS]
      exact ⟨hyV, hsub, hne, hna, hnm⟩
  · exact absurd hxU' hxU

end TYSet

end PGraph

end GNW
