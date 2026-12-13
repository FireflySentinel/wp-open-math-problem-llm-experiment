module

public import GNW.DiscPeelAux
public import GNW.PlanarOzeki

@[expose] public section

/-!
# 引理 1 三块情形的子盘：两块配对（PROOF.md 2.3）

子盘 `D` 有 `m` 个端点，配对 `π'` 是两块：块一占 `[0, k)`（`a₁ = t 0`、`b₁ = t (k-1)`），
块二占 `[k, m)`（`a₂ = t k`、`b₂ = t (m-1)`），每块是相邻一对或一个略过点。

删去 `ω` 与除 `b₁`、`a₂` 以外端点之间的边，得图 `G'`（`l3Data`，顶点不变）。在 `G'` 中，从半边 `(a₂, ω)`
出发绕 `ω` 依次跨过被删去的边，经过除 `(b₁, ω)` 以外各端点处的半边 `(t j, ω)`，最后到 `(ω, b₁)`
（`l3_chain`、`l3_last`、`l3_seg`），所以除第 `k-1` 段以外各段露出的点都在 `G'` 中 `(a₂, ω)` 所在的面上。

用 Ozeki 定理 2(I) 在 `G'` 中取 `a₁` 到 `b₂`、过边 `ω b₁` 的 Tutte 路；`ω` 在 `G'` 中只与 `b₁`、`a₂` 相邻，
路在 `ω` 处切成两段；若次序是 `a₂` 在前，两段交错（或在略过点处共点），与 `crossing` 矛盾；所以两段给出
两块的接线（`l3Link`），选中点集就是路的点。删去的边两端都已选中，分支与附着点不变（`comp_att_restrict`）。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

lemma val_finRotate_l3 {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

/-- `x < 2m` 时 `x % m` 的值。 -/
lemma l3_mod_two {x m : ℕ} (h : x < 2 * m) : (x % m = x ∧ x < m) ∨ (x % m = x - m ∧ m ≤ x) := by
  by_cases hx : x < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt hx, hx⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma l3_tN_inj {m : ℕ} (D : PDisc V m) (hm : 0 < m) {i j : ℕ} (h : D.tN hm i = D.tN hm j) :
    i % m = j % m := by
  unfold tN at h
  exact congrArg Fin.val (D.t_inj h)

lemma l3_t_ne_ω {m : ℕ} (D : PDisc V m) (i : Fin m) : D.t i ≠ D.ω :=
  (D.Γ.adj_ne (D.t_adj i)).symm

/-- 删去 `ω` 与除 `b₁`、`a₂` 以外端点之间的边（顶点不变）。 -/
noncomputable def l3Data {m : ℕ} (D : PDisc V m) (b₁ a₂ : V) : D.Γ.SubData where
  W := D.Γ.verts
  K u v := D.Γ.adj u v ∧ (u = D.ω → v = b₁ ∨ v = a₂) ∧ (v = D.ω → u = b₁ ∨ u = a₂)
  K_symm := fun h => ⟨D.Γ.adj_symm h.1, h.2.2, h.2.1⟩
  K_adj := fun h => h.1
  K_mem := fun h => D.Γ.adj_mem h.1
  W_sub := subset_rfl

lemma l3_adj {m : ℕ} (D : PDisc V m) {b₁ a₂ u v : V}
    (h : (D.Γ.restrict (D.l3Data b₁ a₂)).adj u v) :
    D.Γ.adj u v ∧ (u = D.ω → v = b₁ ∨ v = a₂) ∧ (v = D.ω → u = b₁ ∨ u = a₂) := h

/-- 不经过 `ω` 的路在 `G'` 中仍是路。 -/
lemma l3_path {m : ℕ} (D : PDisc V m) {b₁ a₂ : V} {l : List V} {x y : V}
    (h : D.Γ.IsPathFT l x y) (hω : D.ω ∉ l) :
    (D.Γ.restrict (D.l3Data b₁ a₂)).IsPathFT l x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨h.1, fun z hz => h.mem_verts hz, fun a b hab => ?_⟩,
    h.2.1, h.2.2⟩
  have ha : a ∈ l := hab.subset (by simp)
  have hb : b ∈ l := hab.subset (by simp)
  exact ⟨h.1.adj_of_usesEdge (Or.inl hab), fun e => absurd (e ▸ ha) hω, fun e => absurd (e ▸ hb) hω⟩

/-- 避开 `ω` 的可达在 `G'` 中仍可达。 -/
lemma l3_reach {m : ℕ} (D : PDisc V m) {b₁ a₂ : V} {A : Set V} {x y : V}
    (h : D.Γ.ReachIn A x y) (hA : ∀ z ∈ A, z ≠ D.ω) :
    (D.Γ.restrict (D.l3Data b₁ a₂)).ReachIn ↑D.Γ.verts x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih
      ⟨⟨hadj, fun e => absurd e (hA _ hb), fun e => absurd e (hA _ hc)⟩,
        D.Γ.adj_mem hadj, D.Γ.adj_mem' hadj⟩

/-- 从 `(a₂, ω)` 出发绕 `ω` 跨过被删去的边：经过 `(t (k+d), ω)`，`d ≤ m - 2`。 -/
lemma l3_chain {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    ∀ d, d + 2 ≤ m → D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω
      (D.tN hm (k + d)) D.ω := by
  intro d
  induction d with
  | zero => intro _; exact PGraph.Merged.base
  | succ d ih =>
    intro hd
    have h1 := PGraph.Merged.step (ih (by omega))
    rw [D.rot_tN] at h1
    have hne : ¬ (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)).K D.ω (D.tN hm (k + d + 1)) := by
      intro hK
      have hK' : D.Γ.adj D.ω (D.tN hm (k + d + 1)) ∧
          (D.ω = D.ω → D.tN hm (k + d + 1) = D.tN hm (k - 1) ∨ D.tN hm (k + d + 1) = D.tN hm k) ∧
          (D.tN hm (k + d + 1) = D.ω → D.ω = D.tN hm (k - 1) ∨ D.ω = D.tN hm k) := hK
      rcases hK'.2.1 rfl with e | e
      · have h2 := l3_tN_inj D hm e
        rw [Nat.mod_eq_of_lt (show k - 1 < m by omega)] at h2
        rcases l3_mod_two (x := k + d + 1) (m := m) (by omega) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rw [e1] at h2 <;> omega
      · have h2 := l3_tN_inj D hm e
        rw [Nat.mod_eq_of_lt hkm] at h2
        rcases l3_mod_two (x := k + d + 1) (m := m) (by omega) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rw [e1] at h2 <;> omega
    exact PGraph.Merged.cross h1 hne

/-- 最后到达 `(ω, b₁)`。 -/
lemma l3_last {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω D.ω (D.tN hm (k - 1)) := by
  have h1 := PGraph.Merged.step (l3_chain D hm hk1 hkm (m - 2) (by omega))
  rw [D.rot_tN, D.tN_eq_of_mod hm (show (k + (m - 2) + 1) % m = (k - 1) % m by
    rw [show k + (m - 2) + 1 = (k - 1) + m by omega, Nat.add_mod_right])] at h1
  exact h1

/-- 除第 `k-1` 段以外，各段的半边 `(t j, ω)` 都在合并面中。 -/
lemma l3_seg {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (j : Fin m) (hj : (j : ℕ) ≠ k - 1) :
    D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω (D.t j) D.ω := by
  have hj' := j.isLt
  rw [← D.tN_val hm j]
  by_cases hkj : k ≤ (j : ℕ)
  · have h := l3_chain D hm hk1 hkm ((j : ℕ) - k) (by omega)
    rwa [show k + ((j : ℕ) - k) = (j : ℕ) by omega] at h
  · have h := l3_chain D hm hk1 hkm ((j : ℕ) + m - k) (by omega)
    rwa [D.tN_eq_of_mod hm (show (k + ((j : ℕ) + m - k)) % m = (j : ℕ) % m by
      rw [show k + ((j : ℕ) + m - k) = (j : ℕ) + m by omega, Nat.add_mod_right])] at h

/-! ## 两块配对的接线 -/

/-- 两块配对的路：块一 `[0, k)` 用 `p`（及其反向），块二 `[k, m)` 用 `q`（及其反向）。 -/
def l3Path (k : ℕ) (p q : List V) (i : ℕ) : List V :=
  if i < k then (if i = 0 then p else p.reverse) else (if i = k then q else q.reverse)

lemma mem_l3Path {k : ℕ} {p q : List V} {i : ℕ} {x : V} (h : x ∈ l3Path k p q i) :
    (i < k ∧ x ∈ p) ∨ (¬ i < k ∧ x ∈ q) := by
  unfold l3Path at h
  by_cases h1 : i < k
  · rw [if_pos h1] at h
    left
    refine ⟨h1, ?_⟩
    split_ifs at h
    · exact h
    · exact List.mem_reverse.1 h
  · rw [if_neg h1] at h
    right
    refine ⟨h1, ?_⟩
    split_ifs at h
    · exact h
    · exact List.mem_reverse.1 h

/-- 两块配对在各端点的值。 -/
lemma l3_π_cases {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1) (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1)
    (i : Fin m) :
    ((i : ℕ) = 0 ∧ (π'.π i : ℕ) = k - 1) ∨ ((i : ℕ) = k - 1 ∧ (π'.π i : ℕ) = 0) ∨
      ((i : ℕ) = k ∧ (π'.π i : ℕ) = m - 1) ∨ ((i : ℕ) = m - 1 ∧ (π'.π i : ℕ) = k) := by
  have hm0 : 0 < m := by omega
  have hk1m : k - 1 < m := by omega
  have hm1 : m - 1 < m := by omega
  have e0 : π'.π ⟨0, hm0⟩ = ⟨k - 1, hk1m⟩ := Fin.ext h0
  have ek : π'.π ⟨k, hkm⟩ = ⟨m - 1, hm1⟩ := Fin.ext hk
  have hi := i.isLt
  rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = k - 1 ∨ (i : ℕ) = k ∨ (i : ℕ) = m - 1 by omega) with
    e | e | e | e
  · obtain rfl : i = ⟨0, hm0⟩ := Fin.ext e
    exact Or.inl ⟨rfl, h0⟩
  · obtain rfl : i = ⟨k - 1, hk1m⟩ := Fin.ext e
    have := π'.invol ⟨0, hm0⟩
    rw [e0] at this
    exact Or.inr (Or.inl ⟨rfl, congrArg Fin.val this⟩)
  · obtain rfl : i = ⟨k, hkm⟩ := Fin.ext e
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))
  · obtain rfl : i = ⟨m - 1, hm1⟩ := Fin.ext e
    have := π'.invol ⟨k, hkm⟩
    rw [ek] at this
    exact Or.inr (Or.inr (Or.inr ⟨rfl, congrArg Fin.val this⟩))

/-- 两块配对的接线：块一用路 `p`（从 `t 0` 到 `t (k-1)`），块二用路 `q`（从 `t k` 到 `t (m-1)`）。 -/
noncomputable def l3Link {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (p q : List V)
    (hp : D.Γ.IsPathFT p (D.t ⟨0, by omega⟩) (D.t ⟨k - 1, by omega⟩))
    (hq : D.Γ.IsPathFT q (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩))
    (hpω : D.ω ∉ p) (hqω : D.ω ∉ q) (hpq : List.Disjoint p q) : D.Linkage π' where
  path i := l3Path k p q i
  isPath i := by
    have hc := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hi := i.isLt
    show D.Γ.IsPathFT (l3Path k p q i) (D.t i) (D.t (π'.π i))
    unfold l3Path
    by_cases h1 : (i : ℕ) < k
    · rw [if_pos h1]
      by_cases h2 : (i : ℕ) = 0
      · rw [if_pos h2]
        have e1 : D.t i = D.t ⟨0, by omega⟩ := congrArg D.t (Fin.ext h2)
        have e2 : D.t (π'.π i) = D.t ⟨k - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = k - 1 by omega))
        rw [e1, e2]
        exact hp
      · rw [if_neg h2]
        have e1 : D.t i = D.t ⟨k - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (i : ℕ) = k - 1 by omega))
        have e2 : D.t (π'.π i) = D.t ⟨0, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = 0 by omega))
        rw [e1, e2]
        exact hp.reverse
    · rw [if_neg h1]
      by_cases h2 : (i : ℕ) = k
      · rw [if_pos h2]
        have e1 : D.t i = D.t ⟨k, hkm⟩ := congrArg D.t (Fin.ext h2)
        have e2 : D.t (π'.π i) = D.t ⟨m - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = m - 1 by omega))
        rw [e1, e2]
        exact hq
      · rw [if_neg h2]
        have e1 : D.t i = D.t ⟨m - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (i : ℕ) = m - 1 by omega))
        have e2 : D.t (π'.π i) = D.t ⟨k, hkm⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = k by omega))
        rw [e1, e2]
        exact hq.reverse
  symm i := by
    have hc := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hi := i.isLt
    have hpi := (π'.π i).isLt
    have hp1 : k = 1 → p = p.reverse := by
      intro e
      have e1 : D.t ⟨k - 1, by omega⟩ = D.t ⟨0, by omega⟩ :=
        congrArg D.t (Fin.ext (show k - 1 = 0 by omega))
      rw [e1] at hp
      rw [hp.eq_singleton, List.reverse_singleton]
    have hq1 : m - 1 = k → q = q.reverse := by
      intro e
      have e1 : D.t ⟨m - 1, by omega⟩ = D.t ⟨k, hkm⟩ :=
        congrArg D.t (Fin.ext (show m - 1 = k by omega))
      rw [e1] at hq
      rw [hq.eq_singleton, List.reverse_singleton]
    show l3Path k p q (π'.π i) = (l3Path k p q i).reverse
    unfold l3Path
    split_ifs <;> first
      | rfl
      | omega
      | exact hp1 (by omega)
      | exact hq1 (by omega)
      | simp only [List.reverse_reverse]
  avoid i := by
    show D.ω ∉ l3Path k p q i
    intro h
    rcases mem_l3Path h with ⟨-, h⟩ | ⟨-, h⟩
    · exact hpω h
    · exact hqω h
  disj i j hji hjπ := by
    have hci := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hcj := l3_π_cases hk1 hk2 hkm hmk π' h0 hk j
    have hv1 : (j : ℕ) ≠ i := fun e => hji (Fin.ext e)
    have hv2 : (j : ℕ) ≠ π'.π i := fun e => hjπ (Fin.ext e)
    intro x hx1 hx2
    rcases mem_l3Path hx1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases mem_l3Path hx2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · omega
    · exact hpq b1 b2
    · exact hpq b2 b1
    · omega

lemma l3Link_S {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (p q : List V)
    (hp : D.Γ.IsPathFT p (D.t ⟨0, by omega⟩) (D.t ⟨k - 1, by omega⟩))
    (hq : D.Γ.IsPathFT q (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩))
    (hpω : D.ω ∉ p) (hqω : D.ω ∉ q) (hpq : List.Disjoint p q) (x : V) :
    x ∈ (l3Link hk1 hk2 hkm hmk D π' h0 hk p q hp hq hpω hqω hpq).S ↔
      x = D.ω ∨ x ∈ p ∨ x ∈ q := by
  simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
    true_and, List.mem_toFinset]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · rcases mem_l3Path hi with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩
      show x ∈ l3Path k p q 0
      unfold l3Path
      rw [if_pos (show (0 : ℕ) < k by omega), if_pos rfl]
      exact h
    · refine Or.inr ⟨⟨k, hkm⟩, ?_⟩
      show x ∈ l3Path k p q k
      unfold l3Path
      rw [if_neg (show ¬ k < k by omega), if_pos rfl]
      exact h

/-! ## 两块子盘的 Tutte 接线 -/

/-- **两块子盘**：配对 `π'` 是块一 `[0, k)` 与块二 `[k, m)`（各是相邻一对或一个略过点），没有游离分支，
有接线；则有 Tutte 接线，控制除两块之间第 `k-1` 段以外的每一段。 -/
theorem l3_blocks {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (hfree : D.NoFree) (L : D.Linkage π') :
    ∃ P' : D.Linkage π', P'.IsTutte ∧ ∀ j : Fin m, (j : ℕ) ≠ k - 1 → P'.Ctrl j := by
  have hm : 0 < m := by omega
  have eb1 : D.tN hm (k - 1) = D.t ⟨k - 1, by omega⟩ := D.tN_of_lt hm (by omega)
  have ea2 : D.tN hm k = D.t ⟨k, hkm⟩ := D.tN_of_lt hm hkm
  have hseg := l3_seg D hm hk1 hkm
  have hlast := l3_last D hm hk1 hkm
  rw [eb1, ea2] at hseg hlast
  set b1 := D.t ⟨k - 1, by omega⟩ with hb1
  set a2 := D.t ⟨k, hkm⟩ with ha2
  set a1 := D.t ⟨0, hm⟩ with ha1
  set b2 := D.t ⟨m - 1, by omega⟩ with hb2
  set K := D.l3Data b1 a2 with hK
  set G' := D.Γ.restrict K with hG'
  have hωv : D.ω ∈ D.Γ.verts := D.ω_mem
  have htv : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have hadj0 : D.Γ.adj a2 D.ω := D.Γ.adj_symm (D.t_adj _)
  have hKa2 : G'.adj a2 D.ω := ⟨hadj0, fun e => Or.inr e.symm, fun _ => Or.inr rfl⟩
  have hKb1 : G'.adj D.ω b1 := ⟨D.t_adj _, fun _ => Or.inl rfl, fun e => Or.inl e.symm⟩
  -- 原接线的两条路
  have e0 : π'.π ⟨0, hm⟩ = ⟨k - 1, by omega⟩ := Fin.ext h0
  have ek : π'.π ⟨k, hkm⟩ = ⟨m - 1, by omega⟩ := Fin.ext hk
  have hp0 : D.Γ.IsPathFT (L.path ⟨0, hm⟩) a1 b1 := by
    have := L.isPath ⟨0, hm⟩
    rw [e0] at this
    exact this
  have hpk : D.Γ.IsPathFT (L.path ⟨k, hkm⟩) a2 b2 := by
    have := L.isPath ⟨k, hkm⟩
    rw [ek] at this
    exact this
  have hdisj : List.Disjoint (L.path ⟨0, hm⟩) (L.path ⟨k, hkm⟩) := by
    apply L.disj
    · intro e
      exact absurd (congrArg Fin.val e) (show k ≠ 0 by omega)
    · intro e
      rw [e0] at e
      exact absurd (congrArg Fin.val e) (show k ≠ k - 1 by omega)
  have hp0' : G'.IsPathFT (L.path ⟨0, hm⟩) a1 b1 := l3_path D hp0 (L.avoid _)
  have hpk' : G'.IsPathFT (L.path ⟨k, hkm⟩) a2 b2 := l3_path D hpk (L.avoid _)
  -- `G'` 中一切点都与 `a₂` 相连
  have hR : ∀ x ∈ D.Γ.verts, G'.ReachIn ↑D.Γ.verts a2 x := by
    have r1 : G'.ReachIn ↑D.Γ.verts a2 D.ω := G'.reachIn_of_adj hKa2 (htv _) hωv
    have r2 : G'.ReachIn ↑D.Γ.verts a2 b1 :=
      G'.reachIn_trans r1 (G'.reachIn_of_adj hKb1 hωv (htv _))
    have r3 : G'.ReachIn ↑D.Γ.verts a2 a1 :=
      G'.reachIn_trans r2 (hp0'.reverse.reachIn
        (fun z hz => hp0.mem_verts (List.mem_reverse.1 hz)))
    have r4 : G'.ReachIn ↑D.Γ.verts a2 b2 := hpk'.reachIn (fun z hz => hpk.mem_verts hz)
    have rt : ∀ i : Fin m, G'.ReachIn ↑D.Γ.verts a2 (D.t i) := by
      intro i
      have hi := i.isLt
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = k - 1 ∨ (i : ℕ) = k ∨ (i : ℕ) = m - 1 by omega) with
        e | e | e | e
      · rw [show i = ⟨0, hm⟩ from Fin.ext e]; exact r3
      · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext e]; exact r2
      · rw [show i = ⟨k, hkm⟩ from Fin.ext e]; exact G'.reachIn_refl _ _
      · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext e]; exact r4
    intro x hx
    by_cases hxω : x = D.ω
    · rw [hxω]; exact r1
    obtain ⟨i, hi⟩ := hfree x hx hxω
    exact G'.reachIn_trans (rt i) (l3_reach D hi (fun z hz => hz.2.1))
  have hdeg : ∀ x ∈ D.Γ.verts, ∃ w, K.K x w := by
    intro x hx
    by_cases hxa : x = a2
    · rw [hxa]; exact ⟨D.ω, hKa2⟩
    · obtain ⟨w, hw, -, -⟩ := PGraph.reachIn_last_adj (hR x hx) (Ne.symm hxa)
      exact ⟨w, K.K_symm hw⟩
  -- 除第 `k-1` 段以外各段露出的点都在 `G'` 的外面上
  have hon : ∀ j : Fin m, (j : ℕ) ≠ k - 1 → ∀ x, D.Γ.OnFace (D.t j) D.ω x →
      G'.OnFace a2 D.ω x := by
    intro j hj x hx
    obtain ⟨u, hu⟩ := D.Γ.onFace_merged K (D.Γ.adj_symm (D.t_adj j)) hx
    have hu' := PGraph.merged_trans K (hseg j hj) hu
    have hxv : x ∈ D.Γ.verts := D.Γ.adj_mem' (D.Γ.merged_adj K hadj0 hu')
    exact D.Γ.merged_onFace K hadj0 hKa2 PGraph.Merged.base hu' hxv (hdeg x hxv) (hR x hxv)
  -- Ozeki 定理 2(I) 的输入
  have hfr : finRotate m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
    apply Fin.ext
    rw [val_finRotate_l3]
    show (m - 1 + 1) % m = 0
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hx : G'.OnFace a2 D.ω a1 := by
    have h := D.t_succ_mem_seg ⟨m - 1, by omega⟩
    rw [hfr] at h
    exact hon ⟨m - 1, by omega⟩ (by show m - 1 ≠ k - 1; omega) _ h.2
  have hab : G'.DartOnFace a2 D.ω D.ω b1 :=
    D.Γ.merged_sameFace K hadj0 hKa2 hKb1 PGraph.Merged.base hlast
      (G'.reachIn_of_adj hKa2 (htv _) hωv)
  have hy : b2 ∈ G'.verts := htv _
  -- 终点 `b₂ = t (m-1)` 也在这个外面上（它在第 `m-1` 段上，`m - 1 ≠ k - 1`）
  have hyf : G'.OnFace a2 D.ω b2 :=
    hon ⟨m - 1, by omega⟩ (by show m - 1 ≠ k - 1; omega) _ (D.t_mem_seg ⟨m - 1, by omega⟩).2
  have hxy : a1 ≠ b2 := fun e =>
    absurd (congrArg Fin.val (D.t_inj e)) (show (0 : ℕ) ≠ m - 1 by omega)
  have hpath : ∃ l, G'.IsPathFT l a1 b2 ∧ UsesEdge l D.ω b1 := by
    refine ⟨L.path ⟨0, hm⟩ ++ D.ω :: L.path ⟨k, hkm⟩, ?_, ?_⟩
    · have h1 := hp0'.concat (G'.adj_symm hKb1) (L.avoid _)
      have h2 := hpk'.cons (G'.adj_symm hKa2) (L.avoid _)
      have h3 := G'.isPathFT_append h1 h2 (by
        intro z hz1 hz2
        rcases List.mem_append.1 hz1 with hz1 | hz1
        · rcases List.mem_cons.1 hz2 with hz2 | hz2
          · exact hz2
          · exact (hdisj hz1 hz2).elim
        · exact List.mem_singleton.1 hz1)
      have e : (L.path ⟨0, hm⟩ ++ [D.ω]) ++ (D.ω :: L.path ⟨k, hkm⟩).tail =
          L.path ⟨0, hm⟩ ++ D.ω :: L.path ⟨k, hkm⟩ := by simp
      rw [e] at h3
      exact h3
    · exact (usesEdge_append_of_getLast_head hp0.getLast? rfl).symm
  obtain ⟨l, hl, hlu, hT, hC⟩ := G'.ozeki_I hKa2 hx hy hyf hxy hab hpath
  -- 在 `ω` 处切开
  obtain ⟨l₁, l₂, rfl, -, -⟩ := hl.exists_split hlu.mem_left
  obtain ⟨p', y1, rfl⟩ : ∃ p' y1, l₁ = p' ++ [y1] := by
    cases h : l₁.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      subst h
      exfalso
      have := hl.2.1
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
      exact l3_t_ne_ω D _ this.symm
    | some y1 =>
      obtain ⟨p', hp'⟩ := List.getLast?_eq_some_iff.1 h
      exact ⟨p', y1, hp'⟩
  obtain ⟨y2, q', rfl⟩ : ∃ y2 q', l₂ = y2 :: q' := by
    cases l₂ with
    | nil =>
      exfalso
      have := hl.2.2
      simp at this
      exact l3_t_ne_ω D _ this.symm
    | cons y2 q' => exact ⟨y2, q', rfl⟩
  have hy1 : y1 = b1 ∨ y1 = a2 := by
    have hu : UsesEdge (p' ++ [y1] ++ D.ω :: y2 :: q') y1 D.ω := Or.inl ⟨p', y2 :: q', by simp⟩
    exact (l3_adj D (hl.1.adj_of_usesEdge hu)).2.2 rfl
  have hy2 : y2 = b1 ∨ y2 = a2 := by
    have hu : UsesEdge (p' ++ [y1] ++ D.ω :: y2 :: q') D.ω y2 :=
      Or.inl ⟨p' ++ [y1], q', by simp⟩
    exact (l3_adj D (hl.1.adj_of_usesEdge hu)).2.1 rfl
  have hl' : G'.IsPathFT (p' ++ y1 :: (D.ω :: y2 :: q')) a1 b2 := by simpa using hl
  have hP : G'.IsPathFT (p' ++ [y1]) a1 y1 := hl'.split.1
  have hl'' : G'.IsPathFT ((p' ++ [y1] ++ [D.ω]) ++ y2 :: q') a1 b2 := by simpa using hl
  have hQ : G'.IsPathFT (y2 :: q') y2 b2 := hl''.split.2
  have hdj : List.Disjoint (p' ++ [y1]) (D.ω :: y2 :: q') := List.disjoint_of_nodup_append hl.1.nodup
  have hωp : D.ω ∉ p' ++ [y1] := fun h => hdj h (by simp)
  have hωq : D.ω ∉ y2 :: q' := (List.nodup_cons.1 (List.Nodup.of_append_right hl.1.nodup)).1
  have hpq : List.Disjoint (p' ++ [y1]) (y2 :: q') := by
    intro x h1 h2
    exact hdj h1 (List.mem_cons_of_mem _ h2)
  have hy12 : y1 ≠ y2 := fun e => hpq (show y1 ∈ p' ++ [y1] by simp) (by rw [e]; simp)
  rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2
  · exact absurd (hy1.trans hy2.symm) hy12
  · -- 次序 `b₁, ω, a₂`：两段给出两块的接线
    subst y1
    subst y2
    have hp : D.Γ.IsPathFT (p' ++ [b1]) (D.t ⟨0, hm⟩) (D.t ⟨k - 1, by omega⟩) := hP.of_restrict
    have hq : D.Γ.IsPathFT (a2 :: q') (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩) := hQ.of_restrict
    obtain ⟨P', hP'S⟩ : ∃ P' : D.Linkage π',
        ∀ x, x ∈ P'.S ↔ x = D.ω ∨ x ∈ p' ++ [b1] ∨ x ∈ a2 :: q' :=
      ⟨_, l3Link_S hk1 hk2 hkm hmk D π' h0 hk _ _ hp hq hωp hωq hpq⟩
    have hS : P'.S = (p' ++ [b1] ++ D.ω :: a2 :: q').toFinset := by
      ext x
      rw [hP'S, List.mem_toFinset]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hSv : P'.S ⊆ K.W := fun x hx => P'.S_verts hx
    have hbd : ∀ {a b : V}, D.Γ.adj a b → a ∈ K.W → a ∉ P'.S → K.K a b := by
      intro a b hab _ haS
      refine ⟨hab, fun e => absurd (show a ∈ P'.S by rw [e]; exact P'.ω_mem_S) haS, fun e => ?_⟩
      exfalso
      obtain ⟨i, hi⟩ := D.t_all a (by rw [← e]; exact D.Γ.adj_symm hab)
      exact haS (hi ▸ P'.t_mem_S i)
    have hatt : ∀ u ∈ D.Γ.verts \ P'.S, D.Γ.att P'.S u = G'.att P'.S u := by
      intro u hu
      have h := (D.Γ.comp_att_restrict K P'.S hSv hbd (Finset.Subset.refl _) hu).2
      rwa [Finset.inter_eq_left.2 hSv] at h
    refine ⟨P', ?_, ?_⟩
    · show D.Γ.IsTutte P'.S
      intro u hu
      rw [hatt u hu]
      rw [hS] at hu ⊢
      exact hT u hu
    · intro j hj
      show D.Γ.Controls P'.S (D.seg j)
      rw [PGraph.controls_iff]
      intro x hx hxS
      rw [hatt x hxS]
      rw [hS] at hxS ⊢
      exact (PGraph.controls_iff _).1 hC x (hon j hj x hx.2) hxS
  · -- 次序 `a₂, ω, b₁`：两段交错，矛盾
    exfalso
    subst y1
    subst y2
    have ha1p : a1 ∈ p' ++ [a2] := hP.first_mem
    have hb2q : b2 ∈ b1 :: q' := hQ.last_mem
    by_cases hk1' : k = 1
    · have e : b1 = a1 := congrArg D.t (Fin.ext (show k - 1 = 0 by omega))
      exact hpq ha1p (by rw [← e]; simp)
    by_cases hmk' : m - 1 = k
    · have e : b2 = a2 := congrArg D.t (Fin.ext (show m - 1 = k by omega))
      exact hpq (show b2 ∈ p' ++ [a2] by rw [e]; simp) hb2q
    exact D.crossing (a := ⟨0, hm⟩) (b := ⟨k - 1, by omega⟩) (c := ⟨k, hkm⟩)
      (e := ⟨m - 1, by omega⟩) (Fin.lt_def.2 (show (0 : ℕ) < k - 1 by omega))
      (Fin.lt_def.2 (show k - 1 < k by omega)) (Fin.lt_def.2 (show k < m - 1 by omega))
      hP.of_restrict hQ.of_restrict hωp hωq hpq
  · exact absurd (hy1.trans hy2.symm) hy12

end PDisc

end GNW
