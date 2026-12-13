module

public import GNW.PlanarThomasYuFacts

@[expose] public section

/-!
# Thomas–Yu (2.6) 的证明：第二步的数据与定义

外圈是半边 `(u0, v0)` 所在的长 `n` 的面圈，`c t = faceSeq u0 v0 t`。
`S = c_i..c_j`（`0 < i ≤ j`，`j + 1 < n`），`T` 是从 `c_0` 到 `c_{j+1}` 不碰 `S` 的路，
满足 (T1)：`G - (S ∪ T)` 的每个分支在 `T` 上至多 3 个附着点；(T2)：分支若与 `S` 相邻、
或含外圈上 `c_t`（`j+1 < t < n`），则在 `T` 上至多 2 个附着点
（`T` 由 `G - S` 中的 Ozeki (I) 得到，见 GNW/PlanarThomasYu.lean）。

记 `R = S ∪ T`。对 `G - R` 的分支（以其中一点 `w` 代表）：
* `SAtt w`：在 `S` 上的附着点的下标（`i..j` 之间）；`TAtt w`：在 `T` 上的附着点。
* `IsCut m`：没有分支在 `m` 两侧（严格）都有 `S` 上的附着点。
* `grp m`：比 `m` 小、与 `m` 同被某分支附着的下标；非空时 `nxt m` 取其最小者，否则 `nxt m = m - 1`。
* 一组 `[a, m]`（`a = nxt m`）：`GComp a m` 是 `S` 上附着点都在 `[a, m]` 内、且不只附着于
  一个端点的分支的点；`U a m` 是这些分支在 `T` 上的附着点；`Wg a m = c_a..c_m ∪ GComp ∪ U`，
  `J a m` 是 `Wg a m` 的诱导子图。

所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- Ozeki 定理 2 (II-b) 的陈述（命题形式；与 GNW/PlanarOzekiMain.lean 的 `OzekiIIbProp` 字面相同）。 -/
def TYIIbProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 z₁ z₂ : V⦄ ⦃i j : ℕ⦄, Q.adj u0 v0 → i < j → Q.SegInj u0 v0 i j →
    Q.OnFace u0 v0 z₁ → Q.OnFace u0 v0 z₂ → z₁ ∉ Q.faceSeg u0 v0 i j → z₂ ∉ Q.faceSeg u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 i) (Q.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      Q.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      Q.Controls (l.toFinset ∪ {z₁, z₂}) (Q.faceSeg u0 v0 i j)

/-- Ozeki 定理 2 (II-a) 的陈述（命题形式；与 GNW/PlanarOzekiMain.lean 的 `OzekiIIaProp` 字面相同）。 -/
def TYIIaProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 : V⦄ ⦃i k j : ℕ⦄, Q.adj u0 v0 → i < k → k < j → Q.SegInj u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 k) (Q.faceSeq u0 v0 j) ∧ Q.faceSeq u0 v0 i ∉ l ∧
      Q.IsTutte (insert (Q.faceSeq u0 v0 i) l.toFinset) ∧
      Q.Controls (insert (Q.faceSeq u0 v0 i) l.toFinset) (Q.faceSeg u0 v0 i j)

/-- 不指定边的 Ozeki (I)（与 `ozeki_I0` 的陈述相同，命题形式）。 -/
def TYI0Prop (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y : V⦄, Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts → Q.OnFace u0 v0 y → x ≠ y →
    Q.ReachIn ↑Q.verts x y →
    ∃ l, Q.IsPathFT l x y ∧ Q.IsTutte l.toFinset ∧ Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}

/-- (2.6) 证明第二步的数据（见文件说明）。 -/
structure TYSet where
  u0 : V
  v0 : V
  n : ℕ
  i : ℕ
  j : ℕ
  T : List V
  hC : P.IsFaceCycle u0 v0 n
  hi : 0 < i
  hij : i ≤ j
  hjn : j + 1 < n
  hT : P.IsPathFT T (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 (j + 1))
  hTS : ∀ z ∈ T, z ∉ (P.segList u0 v0 i j).toFinset
  hT1 : ∀ w ∈ P.verts \ ((P.segList u0 v0 i j).toFinset ∪ T.toFinset),
    (P.att ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w \
      (P.segList u0 v0 i j).toFinset).card ≤ 3
  hT2 : ∀ w ∈ P.verts \ ((P.segList u0 v0 i j).toFinset ∪ T.toFinset),
    (∃ z ∈ P.comp ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w,
      (∃ s ∈ (P.segList u0 v0 i j).toFinset, P.adj z s) ∨
      (∃ t, j + 1 < t ∧ t < n ∧ z = P.faceSeq u0 v0 t)) →
    (P.att ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w \
      (P.segList u0 v0 i j).toFinset).card ≤ 2
  /-- 各组的路除 `c_a..c_m` 外还要控制的点（(2.6) 中取空集；Ozeki 主体中取 `x` 之前的一段外圈）。 -/
  Ex : Set V

namespace TYSet

variable {P} (X : P.TYSet)

/-- 外圈第 `t` 个点。 -/
def c (t : ℕ) : V := P.faceSeq X.u0 X.v0 t

/-- 外圈第 `a` 到第 `b` 个点。 -/
noncomputable def arc (a b : ℕ) : Finset V := (P.segList X.u0 X.v0 a b).toFinset

/-- `S = c_i..c_j`。 -/
noncomputable def S : Finset V := X.arc X.i X.j

/-- `R = S ∪ T`。 -/
noncomputable def R : Finset V := X.S ∪ X.T.toFinset

/-- 分支在 `S` 上附着点的下标。 -/
noncomputable def SAtt (w : V) : Finset ℕ := (Finset.Icc X.i X.j).filter (fun m => X.c m ∈ P.att X.R w)

/-- 分支在 `T` 上的附着点。 -/
noncomputable def TAtt (w : V) : Finset V := P.att X.R w \ X.S

/-- `m` 是分点：没有分支在 `m` 两侧（严格）都附着于 `S`。 -/
def IsCut (m : ℕ) : Prop :=
  X.i ≤ m ∧ m ≤ X.j ∧ ∀ w ∈ P.verts \ X.R, ∀ p ∈ X.SAtt w, ∀ q ∈ X.SAtt w, ¬ (p < m ∧ m < q)

/-- 比 `m` 小、与 `m` 同被某分支附着的下标。 -/
noncomputable def grp (m : ℕ) : Finset ℕ :=
  (Finset.Ico X.i m).filter (fun a => ∃ w ∈ P.verts \ X.R, a ∈ X.SAtt w ∧ m ∈ X.SAtt w)

/-- 下一个分点。 -/
noncomputable def nxt (m : ℕ) : ℕ := if h : (X.grp m).Nonempty then (X.grp m).min' h else m - 1

/-- 组 `[a, m]` 的分支的点。 -/
noncomputable def GComp (a m : ℕ) : Finset V :=
  (P.verts \ X.R).filter (fun w => X.SAtt w ⊆ Finset.Icc a m ∧ (X.SAtt w).Nonempty ∧
    X.SAtt w ≠ {a} ∧ X.SAtt w ≠ {m})

/-- 组 `[a, m]` 的分支在 `T` 上的附着点。 -/
noncomputable def U (a m : ℕ) : Finset V := (X.GComp a m).biUnion X.TAtt

/-- 组 `[a, m]` 的区域。 -/
noncomputable def Wg (a m : ℕ) : Finset V := X.arc a m ∪ X.GComp a m ∪ X.U a m

/-- 外圈第 `a` 到第 `m` 个点（集合）。 -/
def ArcSet (a m : ℕ) : Set V := {z | ∃ t, a ≤ t ∧ t ≤ m ∧ X.c t = z}

/-! ## 基本事实 -/

lemma c_mem_verts (t : ℕ) : X.c t ∈ P.verts := X.hC.seq_mem t

lemma c_inj {s t : ℕ} (hs : s < X.n) (ht : t < X.n) (h : X.c s = X.c t) : s = t :=
  X.hC.seq_inj hs ht h

lemma c_adj (t : ℕ) : P.adj (X.c t) (X.c (t + 1)) := X.hC.adj_seq t

lemma c_n : X.c X.n = X.c 0 := X.hC.seq_n

lemma mem_arc {a b : ℕ} {z : V} : z ∈ X.arc a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ X.c t = z := by
  unfold arc c; rw [List.mem_toFinset, mem_segList]

lemma c_mem_arc {a b t : ℕ} (h1 : a ≤ t) (h2 : t ≤ b) : X.c t ∈ X.arc a b :=
  X.mem_arc.2 ⟨t, h1, h2, rfl⟩

lemma mem_S {z : V} : z ∈ X.S ↔ ∃ t, X.i ≤ t ∧ t ≤ X.j ∧ X.c t = z := X.mem_arc

lemma c_mem_S {t : ℕ} (h1 : X.i ≤ t) (h2 : t ≤ X.j) : X.c t ∈ X.S := X.c_mem_arc h1 h2

lemma j_lt_n : X.j < X.n := by have := X.hjn; omega

/-- `S` 中两点的下标相同当且仅当点相同（下标在 `[i, j]` 内）。 -/
lemma c_eq_iff {s t : ℕ} (hs : s ≤ X.j) (ht : t ≤ X.j) : X.c s = X.c t ↔ s = t :=
  ⟨fun h => X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h,
    fun h => h ▸ rfl⟩

lemma T_not_S {z : V} (hz : z ∈ X.T) : z ∉ X.S := X.hTS z hz

lemma mem_R {z : V} : z ∈ X.R ↔ z ∈ X.S ∨ z ∈ X.T := by
  unfold R; rw [Finset.mem_union, List.mem_toFinset]

lemma S_sub_verts : X.S ⊆ P.verts := by
  intro z hz; obtain ⟨t, -, -, rfl⟩ := X.mem_S.1 hz; exact X.c_mem_verts t

lemma R_sub_verts : X.R ⊆ P.verts := by
  intro z hz
  rcases X.mem_R.1 hz with h | h
  · exact X.S_sub_verts h
  · exact X.hT.mem_verts h

lemma c_zero_not_S : X.c 0 ∉ X.S := by
  intro h; obtain ⟨t, h1, h2, ht⟩ := X.mem_S.1 h
  have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) ht
  have := X.hi; omega

lemma mem_SAtt {w : V} {m : ℕ} :
    m ∈ X.SAtt w ↔ X.i ≤ m ∧ m ≤ X.j ∧ X.c m ∈ P.att X.R w := by
  unfold SAtt; rw [Finset.mem_filter, Finset.mem_Icc]; tauto

lemma mem_TAtt {w p : V} : p ∈ X.TAtt w ↔ p ∈ P.att X.R w ∧ p ∉ X.S := by
  unfold TAtt; rw [Finset.mem_sdiff]

lemma TAtt_mem_T {w p : V} (h : p ∈ X.TAtt w) : p ∈ X.T := by
  obtain ⟨h1, h2⟩ := X.mem_TAtt.1 h
  rcases X.mem_R.1 (P.att_subset _ _ h1) with h3 | h3
  · exact absurd h3 h2
  · exact h3

lemma SAtt_eq_of_mem_comp {w z : V} (hz : z ∈ P.comp X.R w) : X.SAtt z = X.SAtt w := by
  unfold SAtt; rw [P.att_eq_of_mem hz]

lemma TAtt_eq_of_mem_comp {w z : V} (hz : z ∈ P.comp X.R w) : X.TAtt z = X.TAtt w := by
  unfold TAtt; rw [P.att_eq_of_mem hz]

/-- 附着点或在 `S` 上（以下标给出），或在 `TAtt` 中。 -/
lemma att_cases {w p : V} (hp : p ∈ P.att X.R w) :
    (∃ y ∈ X.SAtt w, p = X.c y) ∨ p ∈ X.TAtt w := by
  by_cases hS : p ∈ X.S
  · obtain ⟨t, h1, h2, rfl⟩ := X.mem_S.1 hS
    exact Or.inl ⟨t, X.mem_SAtt.2 ⟨h1, h2, hp⟩, rfl⟩
  · exact Or.inr (X.mem_TAtt.2 ⟨hp, hS⟩)

lemma mem_grp {m a : ℕ} :
    a ∈ X.grp m ↔ X.i ≤ a ∧ a < m ∧ ∃ w ∈ P.verts \ X.R, a ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  unfold grp; rw [Finset.mem_filter, Finset.mem_Ico]; tauto

lemma nxt_lt {m : ℕ} (h : 0 < m) : X.nxt m < m := by
  unfold nxt
  split_ifs with hg
  · exact (X.mem_grp.1 ((X.grp m).min'_mem hg)).2.1
  · omega

lemma nxt_eq_min {m : ℕ} (hg : (X.grp m).Nonempty) : X.nxt m = (X.grp m).min' hg := by
  unfold nxt; rw [dif_pos hg]

lemma nxt_eq_pred {m : ℕ} (hg : ¬ (X.grp m).Nonempty) : X.nxt m = m - 1 := by
  unfold nxt; rw [dif_neg hg]

lemma mem_GComp {a m : ℕ} {w : V} :
    w ∈ X.GComp a m ↔ w ∈ P.verts \ X.R ∧ X.SAtt w ⊆ Finset.Icc a m ∧ (X.SAtt w).Nonempty ∧
      X.SAtt w ≠ {a} ∧ X.SAtt w ≠ {m} := by
  unfold GComp; rw [Finset.mem_filter]

lemma mem_U {a m : ℕ} {z : V} : z ∈ X.U a m ↔ ∃ w ∈ X.GComp a m, z ∈ X.TAtt w := by
  unfold U; rw [Finset.mem_biUnion]

lemma U_sub_T {a m : ℕ} {z : V} (h : z ∈ X.U a m) : z ∈ X.T := by
  obtain ⟨w, -, hz⟩ := X.mem_U.1 h; exact X.TAtt_mem_T hz

lemma mem_Wg {a m : ℕ} {z : V} : z ∈ X.Wg a m ↔ z ∈ X.arc a m ∨ z ∈ X.GComp a m ∨ z ∈ X.U a m := by
  unfold Wg; rw [Finset.mem_union, Finset.mem_union]; tauto

lemma Wg_sub_verts (a m : ℕ) : X.Wg a m ⊆ P.verts := by
  intro z hz
  rcases X.mem_Wg.1 hz with h | h | h
  · obtain ⟨t, -, -, rfl⟩ := X.mem_arc.1 h; exact X.c_mem_verts t
  · exact (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).1
  · exact X.hT.mem_verts (X.U_sub_T h)

/-- 组 `[a, m]` 的诱导子图的数据。 -/
noncomputable def Jd (a m : ℕ) : P.SubData where
  W := X.Wg a m
  K := fun x y => P.adj x y ∧ x ∈ X.Wg a m ∧ y ∈ X.Wg a m
  K_symm := fun ⟨h, hx, hy⟩ => ⟨P.adj_symm h, hy, hx⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := X.Wg_sub_verts a m

/-- 组 `[a, m]` 的诱导子图。 -/
noncomputable def J (a m : ℕ) : PGraph V := P.restrict (X.Jd a m)

/-- 组路要控制的点：`c_a..c_m` 与 `Ex`。 -/
def Ctl (a m : ℕ) : Set V := X.ArcSet a m ∪ X.Ex

/-- 组路的要求：`J a m` 中从 `c_a` 到 `c_m`、不碰 `U` 的路，与 `U` 合起来是 Tutte 集并控制
`c_a..c_m` 与 `Ex`。 -/
def GrpPathSpec (a m : ℕ) (l : List V) : Prop :=
  (X.J a m).IsPathFT l (X.c a) (X.c m) ∧ (∀ z ∈ X.U a m, z ∉ l) ∧
    (X.J a m).IsTutte (l.toFinset ∪ X.U a m) ∧
    (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.Ctl a m)

/-- 每个有组的分点，其组上都有满足 `GrpPathSpec` 的路（GNW/PlanarTYGroup.lean 的
`grp_path_exists` 由 Ozeki (II-b) 与不指定边的 (I) 给出；Ozeki 主体中另有一组用 (II-a)）。 -/
def GrpOK : Prop :=
  ∀ m, X.IsCut m → X.i < m → (X.grp m).Nonempty → ∃ l, X.GrpPathSpec (X.nxt m) m l

end TYSet

end PGraph

end GNW
