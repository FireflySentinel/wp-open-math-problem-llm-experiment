module

public import GNW.PlanarOzekiSplit

@[expose] public section

/-!
# 删去外面上的一些点之后，一个分支的外面（Ozeki 主体的第一步）

`Z` 是外面（半边 `(u0, v0)` 所在的面）上的一些点（例如外圈的一段 `C[x, u1]`，见 `outerSeg`），
`K = P.comp Z u` 是 `G − Z` 的一个分支，`H` 是 `P` 在 `K` 上的诱导子图
`P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))`。

* `compGraph_face`：对 `H` 中任一保留下来的 `Merged` 半边 `(a, b)`（例如外圈在 `K` 中的一条边），
  `K` 中凡在外面上或与 `Z` 相邻的点都在 `H` 的面 `(a, b)` 上；外面上两端都在 `K` 中的半边
  （同方向）也在这个面上。
* `compGraph_outerFace`：这样的半边存在（`K` 至少两点、有一点在外面上或与 `Z` 相邻）。
* `restrict_dartSeq_seg'`：外圈连续一段的边都保留时，子图的面游走在这一段上与外圈相同（方向一致）。
* `comp_union_eq`、`att_union_iff`、`att_union_subset_of_not_mem`：`G − (Z ∪ T)`（`T ⊆ K`）的分支与
  `H − T` 的分支的关系；`claim3_first`：分支在 `Z` 上有附着点（或含外面上的点）时，
  它在 `T` 上至多 2 个附着点（`T` 控制 `H` 的外面时；Ozeki Claim 3 第一句）。

所有者：b 组 O（O1）。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma comp_subset_verts (Z : Finset V) (u : V) : P.comp Z u ⊆ P.verts :=
  fun _ hw => P.mem_verts_of_mem_comp hw

/-- 外圈第 `0` 到第 `k` 项。 -/
noncomputable def outerSeg (u0 v0 : V) (k : ℕ) : Finset V :=
  (Finset.range (k + 1)).image (P.faceSeq u0 v0)

lemma mem_outerSeg {u0 v0 : V} {k : ℕ} {z : V} :
    z ∈ P.outerSeg u0 v0 k ↔ ∃ i, i ≤ k ∧ P.faceSeq u0 v0 i = z := by
  unfold outerSeg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩

lemma outerSeg_onFace {u0 v0 : V} {k : ℕ} : ∀ p ∈ P.outerSeg u0 v0 k, P.OnFace u0 v0 p := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := P.mem_outerSeg.1 hp
  exact ⟨i, rfl⟩

/-- 在 `G − Z` 中从分支里的点走到的点仍在分支里。 -/
lemma mem_comp_of_reach {Z : Finset V} {u w x : V} (hw : w ∈ P.comp Z u)
    (h : P.ReachIn ↑(P.verts \ Z) w x) : x ∈ P.comp Z u := by
  rw [← P.comp_eq_of_mem hw]
  exact P.mem_comp.2 ⟨P.reachIn_mem_of_mem h (P.comp_subset Z u hw), h⟩

/-- 图连通、`Z` 非空时，`G − Z` 的每个分支都有与 `Z` 相邻的点。 -/
lemma comp_exists_adj (hc : P.Connected) {Z : Finset V} {u p0 : V} (hu : u ∈ P.verts \ Z)
    (hp0 : p0 ∈ Z) (hp0v : p0 ∈ P.verts) : ∃ z ∈ P.comp Z u, ∃ p ∈ Z, P.adj z p := by
  have key : ∀ w, P.ReachIn ↑P.verts u w →
      w ∈ P.comp Z u ∨ ∃ z ∈ P.comp Z u, ∃ p ∈ Z, P.adj z p := by
    intro w h
    unfold ReachIn at h
    induction h with
    | refl => exact Or.inl (P.mem_comp_self hu)
    | @tail b c _ hbc ih =>
      rcases ih with hb | h
      · by_cases hcZ : c ∈ Z
        · exact Or.inr ⟨b, hb, c, hcZ, hbc.1⟩
        · exact Or.inl (P.mem_comp_of_adj hb hbc.1 hcZ)
      · exact Or.inr h
  rcases key p0 (hc u (Finset.mem_sdiff.1 hu).1 p0 hp0v) with h | h
  · exact absurd h (P.not_mem_comp_of_mem hp0)
  · exact h

/-! ## 子图的面游走沿保留下来的外圈一段 -/

/-- 旋转的下一个邻点保留时，诱导旋转就是原旋转。 -/
lemma subRot_eq_rot {K : V → V → Prop} {v w : V} (h : K v (P.rot v w)) :
    P.subRot K v w = P.rot v w := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] w) := ⟨1, one_pos, by simpa using h⟩
  unfold subRot
  rw [dif_pos hex]
  have e : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex ⟨one_pos, by simpa using h⟩) (Nat.find_spec hex).1
  rw [e]; rfl

/-- 外面游走第 `a` 到 `b` 项之间的边都保留在子图中时，子图从半边 `(c a, c (a+1))` 出发的面游走
在这一段上与外面游走相同（方向一致）。 -/
lemma restrict_dartSeq_seg' (D : P.SubData) (u0 v0 : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1))) :
    ∀ t, a + t < b → (P.restrict D).dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t =
      (P.faceSeq u0 v0 (a + t), P.faceSeq u0 v0 (a + t + 1)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [(P.restrict D).dartSeq_succ, ih (by omega), restrict_rot]
    have hk := hK (a + t + 1) (by omega) (by omega)
    have e : P.rot (P.faceSeq u0 v0 (a + t + 1)) (P.faceSeq u0 v0 (a + t)) =
        P.faceSeq u0 v0 (a + t + 1 + 1) := P.rot_faceSeq u0 v0 (a + t)
    dsimp only
    rw [P.subRot_eq_rot (by rw [e]; exact hk), e, show a + (t + 1) = a + t + 1 by omega]

lemma restrict_faceSeq_seg' (D : P.SubData) (u0 v0 : V) {a b : ℕ}
    (hK : ∀ m, a ≤ m → m < b → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1))) :
    ∀ t, a + t ≤ b → (P.restrict D).faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t =
      P.faceSeq u0 v0 (a + t) := by
  intro t ht
  cases t with
  | zero => rfl
  | succ t =>
    rw [(P.restrict D).faceSeq_succ, P.restrict_dartSeq_seg' D u0 v0 hK t (by omega)]
    rfl

/-! ## 分支的诱导子图 -/

section CompFace

variable {P} {Z : Finset V} {u : V}

lemma compGraph_reachIn {a z : V} (ha : a ∈ P.comp Z u) (hz : z ∈ P.comp Z u) :
    (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).ReachIn ↑(P.comp Z u) a z := by
  rw [P.ind_reachIn _ _ subset_rfl]
  exact P.reachIn_of_mem_comp ha hz

lemma compGraph_nbr (hcard : 2 ≤ (P.comp Z u).card) {z : V} (hz : z ∈ P.comp Z u) :
    ∃ w, (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K z w := by
  obtain ⟨z', hz', hne⟩ : ∃ z' ∈ P.comp Z u, z' ≠ z :=
    Finset.exists_mem_ne (by omega) z
  rcases Relation.ReflTransGen.cases_head (compGraph_reachIn hz hz') with h | ⟨c, hc, -⟩
  · exact absurd h.symm hne
  · exact ⟨c, hc.1⟩

lemma compGraph_merged_of_onFace {u0 v0 : V} (h0 : P.adj u0 v0) {z : V} (hz : P.OnFace u0 v0 z) :
    ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z :=
  P.onFace_merged _ h0 hz

lemma compGraph_merged_of_adjZ {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    {z p : V} (hp : p ∈ Z) (hzp : P.adj z p) :
    ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
  obtain ⟨q, hq⟩ :=
    P.onFace_merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) h0 (hZ p hp)
  exact ⟨p, P.merged_around' _ h0 hq (P.not_mem_comp_of_mem hp) (P.adj_symm hzp)⟩

/-- 分支 `K` 的诱导子图 `H` 中，以任一保留下来的 `Merged` 半边 `(a, b)` 为外面：
`K` 中在外面上或与 `Z` 相邻的点都在这个面上；外面上两端都在 `K` 中的半边也在这个面上。 -/
theorem compGraph_face {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b) :
    (∀ z ∈ P.comp Z u, (P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z) ∧
    (∀ c d, P.DartOnFace u0 v0 c d → c ∈ P.comp Z u → d ∈ P.comp Z u →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b c d) := by
  have ha : a ∈ P.comp Z u := hab.2.1
  refine ⟨?_, ?_⟩
  · intro z hz hzC
    obtain ⟨q, hq⟩ : ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
      rcases hzC with h | ⟨p, hp, hzp⟩
      · exact compGraph_merged_of_onFace h0 h
      · exact compGraph_merged_of_adjZ h0 hZ hp hzp
    exact P.merged_onFace _ h0 hab hM hq hz (compGraph_nbr hcard hz) (compGraph_reachIn ha hz)
  · intro c d hcd hc hd
    obtain ⟨m, hm⟩ := hcd
    have hMcd := P.merged_dartSeq (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 m
    have hadj := P.dartSeq_adj h0 m
    rw [hm] at hMcd hadj
    have hKcd : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K c d := ⟨hadj, hc, hd⟩
    exact P.merged_sameFace _ h0 hab hKcd hM hMcd (compGraph_reachIn ha hc)

/-- 这样的外面半边存在：`K` 至少两点，且有一点在外面上或与 `Z` 相邻（图连通时后者由
`comp_exists_adj` 给出）。 -/
lemma compGraph_base {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card)
    (hex : ∃ z ∈ P.comp Z u, P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) :
    ∃ a b, (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b ∧
      P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b := by
  obtain ⟨z, hz, hzC⟩ := hex
  obtain ⟨q, hq⟩ : ∃ q, P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 q z := by
    rcases hzC with h | ⟨p, hp, hzp⟩
    · exact compGraph_merged_of_onFace h0 h
    · exact compGraph_merged_of_adjZ h0 hZ hp hzp
  obtain ⟨z', hK, hM⟩ := P.exists_kept_merged _ h0 hq (compGraph_nbr hcard hz)
  exact ⟨z, z', hK, hM⟩

/-- 合起来：`H` 有一个面 `(a, b)`，`K` 中在外面上或与 `Z` 相邻的点都在它上面，外面上两端都在 `K`
中的半边（同方向）也在它上面。 -/
theorem compGraph_outerFace {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card)
    (hex : ∃ z ∈ P.comp Z u, P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) :
    ∃ a b, (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).adj a b ∧
      (∀ z ∈ P.comp Z u, (P.OnFace u0 v0 z ∨ ∃ p ∈ Z, P.adj z p) →
        (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z) ∧
      (∀ c d, P.DartOnFace u0 v0 c d → c ∈ P.comp Z u → d ∈ P.comp Z u →
        (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b c d) := by
  obtain ⟨a, b, hab, hM⟩ := compGraph_base h0 hZ hcard hex
  exact ⟨a, b, hab, compGraph_face h0 hZ hcard hab hM⟩

/-- 外圈的第 `t`、`t+1` 项都在 `K` 中时，这条半边在 `H` 的这个面上。 -/
lemma compGraph_outerDart {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b) {t : ℕ}
    (ht : P.faceSeq u0 v0 t ∈ P.comp Z u) (ht1 : P.faceSeq u0 v0 (t + 1) ∈ P.comp Z u) :
    (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).DartOnFace a b
      (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
  (compGraph_face h0 hZ hcard hab hM).2 _ _ ⟨t, P.dartSeq_eq u0 v0 t⟩ ht ht1

/-- 外圈第 `t` 到 `s` 项都在 `K` 中时，`H` 从半边 `(c t, c (t+1))` 出发的面游走在这一段上沿外圈走。 -/
lemma compGraph_faceSeq_seg {u0 v0 : V} (h0 : P.adj u0 v0) {t s : ℕ}
    (hseg : ∀ m, t ≤ m → m ≤ s → P.faceSeq u0 v0 m ∈ P.comp Z u) :
    ∀ r, t + r ≤ s →
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).faceSeq
        (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) r = P.faceSeq u0 v0 (t + r) := by
  intro r hr
  refine P.restrict_faceSeq_seg' _ u0 v0 (b := s) ?_ r hr
  intro m h1 h2
  exact ⟨P.adj_faceSeq h0 m, hseg m h1 (by omega), hseg (m + 1) (by omega) (by omega)⟩

end CompFace

/-! ## `G − (Z ∪ T)` 的分支与 `H − T` 的分支（`T ⊆ K`） -/

section Bridges

variable {P} {Z : Finset V} {u : V}

/-- `w ∈ K \ T`：`G − (Z ∪ T)` 中 `w` 的分支就是 `H − T` 中 `w` 的分支。 -/
lemma comp_union_eq {T : Finset V} {w : V} (hw : w ∈ P.comp Z u) (hwT : w ∉ T) :
    P.comp (Z ∪ T) w =
      (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w := by
  have hsub : (↑(P.comp Z u \ T) : Set V) ⊆ ↑(P.comp Z u) :=
    Finset.coe_subset.2 Finset.sdiff_subset
  have hsub2 : (↑(P.comp Z u \ T) : Set V) ⊆ ↑(P.verts \ (Z ∪ T)) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_sdiff] at hz ⊢
    refine ⟨P.mem_verts_of_mem_comp hz.1, ?_⟩
    rw [Finset.mem_union, not_or]
    exact ⟨P.not_mem_of_mem_comp hz.1, hz.2⟩
  ext x
  rw [mem_comp, mem_comp, restrict_verts, indData_W, P.ind_reachIn _ _ hsub]
  constructor
  · rintro ⟨-, h⟩
    have key : ∀ y, P.ReachIn ↑(P.verts \ (Z ∪ T)) w y →
        y ∈ P.comp Z u \ T ∧ P.ReachIn ↑(P.comp Z u \ T) w y := by
      intro y hy
      unfold ReachIn at hy
      induction hy with
      | refl => exact ⟨Finset.mem_sdiff.2 ⟨hw, hwT⟩, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hr⟩ := ih
        have hc := Finset.mem_sdiff.1 hbc.2.2
        rw [Finset.mem_union, not_or] at hc
        have hcK : c ∈ P.comp Z u := P.mem_comp_of_adj (Finset.mem_sdiff.1 hb).1 hbc.1 hc.2.1
        have hc' : c ∈ P.comp Z u \ T := Finset.mem_sdiff.2 ⟨hcK, hc.2.2⟩
        exact ⟨hc', hr.tail ⟨hbc.1, hb, hc'⟩⟩
    exact key x h
  · rintro ⟨hx, h⟩
    exact ⟨hsub2 hx, P.reachIn_mono hsub2 h⟩

/-- `G − (Z ∪ T)` 中 `w`（`∈ K \ T`）的分支的附着点：在 `Z` 上的，或是 `H − T` 中的附着点。 -/
lemma att_union_iff {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V} (hw : w ∈ P.comp Z u)
    (hwT : w ∉ T) {p : V} :
    p ∈ P.att (Z ∪ T) w ↔
      (p ∈ Z ∧ ∃ x ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w,
        P.adj x p) ∨
      p ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w := by
  rw [mem_att, mem_att, comp_union_eq hw hwT, Finset.mem_union]
  constructor
  · rintro ⟨hpZ | hpT, x, hx, hxp⟩
    · exact Or.inl ⟨hpZ, x, hx, hxp⟩
    · refine Or.inr ⟨hpT, x, hx, hxp, ?_, hT hpT⟩
      exact (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T w hx)).1
  · rintro (⟨hpZ, x, hx, hxp⟩ | ⟨hpT, x, hx, hxp⟩)
    · exact ⟨Or.inl hpZ, x, hx, hxp⟩
    · exact ⟨Or.inr hpT, x, hx, hxp.1⟩

/-- `G − (Z ∪ T)` 中不在 `K` 里的分支只附着在 `Z` 上。 -/
lemma att_union_subset_of_not_mem {T : Finset V} (hT : T ⊆ P.comp Z u) {w : V}
    (hwK : w ∉ P.comp Z u) : P.att (Z ∪ T) w ⊆ Z := by
  intro p hp
  obtain ⟨hpZT, x, hx, hxp⟩ := P.mem_att.1 hp
  rcases Finset.mem_union.1 hpZT with h | hpT
  · exact h
  · exfalso
    have hxZT := P.not_mem_of_mem_comp hx
    rw [Finset.mem_union, not_or] at hxZT
    have hxK : x ∈ P.comp Z u := P.mem_comp_of_adj (hT hpT) (P.adj_symm hxp) hxZT.1
    have hwx : w ∈ P.comp (Z ∪ T) x := P.mem_comp_symm hx
    rw [comp_union_eq hxK hxZT.2] at hwx
    exact hwK (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T x hwx)).1

/-- Ozeki Claim 3 第一句：`T ⊆ K` 控制 `H` 的外面 `(a, b)` 时，`G − (Z ∪ T)` 中在 `Z` 上有附着点、
或含外面上一点的分支（`w ∈ K \ T`），在 `T` 上至多 2 个附着点。 -/
theorem claim3_first {u0 v0 : V} (h0 : P.adj u0 v0) (hZ : ∀ p ∈ Z, P.OnFace u0 v0 p)
    (hcard : 2 ≤ (P.comp Z u).card) {a b : V}
    (hab : (P.indData (P.comp Z u) (P.comp_subset_verts Z u)).K a b)
    (hM : P.Merged (P.indData (P.comp Z u) (P.comp_subset_verts Z u)) u0 v0 a b)
    {T : Finset V} (hT : T ⊆ P.comp Z u)
    (hTc : (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).Controls T
      {z | (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).OnFace a b z})
    {w : V} (hw : w ∈ P.comp Z u) (hwT : w ∉ T)
    (hB : (∃ p ∈ Z, p ∈ P.att (Z ∪ T) w) ∨ ∃ x ∈ P.comp (Z ∪ T) w, P.OnFace u0 v0 x) :
    ((P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).att T w).card ≤ 2 := by
  have hface := (compGraph_face h0 hZ hcard hab hM).1
  have hwH : w ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).verts \ T :=
    Finset.mem_sdiff.2 ⟨hw, hwT⟩
  have hxK : ∀ x ∈ (P.restrict (P.indData (P.comp Z u) (P.comp_subset_verts Z u))).comp T w,
      x ∈ P.comp Z u := fun x hx => (Finset.mem_sdiff.1 ((P.restrict _).comp_subset T w hx)).1
  rcases hB with ⟨p, hpZ, hp⟩ | ⟨x, hx, hxC⟩
  · rcases (att_union_iff hT hw hwT).1 hp with ⟨-, x, hx, hxp⟩ | hp'
    · exact hTc w hwH ⟨x, hx, hface x (hxK x hx) (Or.inr ⟨p, hpZ, hxp⟩)⟩
    · exfalso
      exact P.not_mem_comp_of_mem hpZ (hT ((P.restrict _).att_subset T w hp'))
  · rw [comp_union_eq hw hwT] at hx
    exact hTc w hwH ⟨x, hx, hface x (hxK x hx) (Or.inl hxC)⟩

end Bridges

end PGraph

end GNW
