module

public import GNW.PlanarBasic
public import GNW.PlanarFaceDelete
public import GNW.PlanarGlue
public import GNW.PlanarJordanFacts

@[expose] public section

/-!
# Ozeki 定理 2 (I)：割点情形（Claim 1）、小情形与 2 连通时外面上的边

Ozeki 原文 Claim 1：图有割点 `v` 时，取 `G - v` 中含 `x` 的一侧 `G1`（连同 `v`），另一侧 `G2`；
`y` 在 `G1` 中时在 `G1` 里取路，否则在 `G1` 中取 `x` 到 `v`、在 `G2` 中取 `v` 到 `y` 的路再接起来。
这里把"图不连通"也放进同一框架（`W` 为 `x` 所在分支，没有经过 `v` 的边）。

* `indData W`：`W` 上的诱导子图；`Bdry W v`：`W` 只经点 `v` 与其余部分相连；
* 子图的外面：`Merged` 半边（`PlanarFaceDelete`）给出子图中含原外面上各点的面；
* `lift_side`：子图中的 Tutte 路、控制在原图中仍成立；
* `OzReq`：对路的附加要求（无、经过外面上一条边、经过外面上一点），三种版本一起归纳；
* `twoConn_none_edge`、`twoConn_vert_edge`：2 连通时外面是圈，取外圈上的一条边，化为 (I)。

所有者：b 组 O（PlanarOzeki.lean 的辅助文件）。
-/

open Classical

namespace GNW

/-- 对 Tutte 路的附加要求：无、经过一条边、经过一点。 -/
inductive OzReq (V : Type*)
  | none
  | edge (a b : V)
  | vert (w : V)

namespace OzReq

variable {V : Type*}

/-- 路 `l` 满足要求。 -/
def holds : OzReq V → List V → Prop
  | none, _ => True
  | edge a b, l => UsesEdge l a b
  | vert w, l => w ∈ l

lemma holds.mono {r : OzReq V} {l m : List V} (h : r.holds l) (hlm : l <:+: m) : r.holds m := by
  cases r with
  | none => trivial
  | edge a b => exact UsesEdge.mono h hlm
  | vert w => exact hlm.subset h

end OzReq

/-- 长 2 的连续子表落在 `l₁ ++ v :: l₂` 中时，落在 `l₁ ++ [v]` 或 `v :: l₂` 中。 -/
lemma pair_infix_split {V : Type*} {a b v : V} {l₂ : List V} :
    ∀ {l₁ : List V}, [a, b] <:+: l₁ ++ v :: l₂ → [a, b] <:+: l₁ ++ [v] ∨ [a, b] <:+: v :: l₂ := by
  intro l₁ h
  induction l₁ with
  | nil => exact Or.inr (by simpa using h)
  | cons c l₁ ih =>
    rw [List.cons_append, List.infix_cons_iff] at h
    rcases h with h | h
    · left
      rw [List.cons_prefix_cons] at h
      obtain ⟨rfl, h⟩ := h
      apply List.IsPrefix.isInfix
      rw [List.cons_append, List.cons_prefix_cons]
      refine ⟨rfl, ?_⟩
      cases l₁ with
      | nil => simp at h ⊢; exact h
      | cons d l₁ => simp at h ⊢; exact h
    · rcases ih h with h' | h'
      · exact Or.inl (h'.trans (List.suffix_cons _ _).isInfix)
      · exact Or.inr h'

lemma OzReq.holds_split {V : Type*} {r : OzReq V} {l₁ l₂ : List V} {v : V}
    (h : r.holds (l₁ ++ v :: l₂)) : r.holds (l₁ ++ [v]) ∨ r.holds (v :: l₂) := by
  cases r with
  | none => exact Or.inl trivial
  | edge a b =>
    rcases h with h | h
    · rcases pair_infix_split h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases pair_infix_split h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | vert w =>
    have h' : w ∈ l₁ ++ v :: l₂ := h
    rcases List.mem_append.1 h' with h' | h'
    · exact Or.inl (List.mem_append_left _ h' : w ∈ l₁ ++ [v])
    · exact Or.inr h'

/-- 以 `v` 结尾的 `T1` 接上以 `v` 开头的 `T2`（去掉重复的 `v`）：`T2` 是结果的后缀。 -/
lemma suffix_append_tail {V : Type*} {T1 T2 : List V} {v : V} (h1 : T1.getLast? = some v)
    (h2 : T2.head? = some v) : T2 <:+ T1 ++ T2.tail := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h2
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h1
  simp only [List.tail_cons, List.append_assoc, List.singleton_append]
  exact List.suffix_append _ _

/-- 表中有满足 `p` 的元素时，可在第一个这样的元素处切开。 -/
lemma list_exists_first {V : Type*} (p : V → Prop) :
    ∀ l : List V, (∃ z ∈ l, p z) → ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ p s ∧ ∀ z ∈ l₁, ¬ p z
  | [], ⟨_, hz, _⟩ => absurd hz (List.not_mem_nil)
  | a :: t, ⟨z, hz, hpz⟩ => by
    by_cases ha : p a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have hz' : z ∈ t := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hpz ha
        · exact hz
      obtain ⟨l₁, s, l₂, rfl, hs, hl₁⟩ := list_exists_first p t ⟨z, hz', hpz⟩
      refine ⟨a :: l₁, s, l₂, rfl, hs, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ha
      · exact hl₁ w hw

/-! ## 下标连续的一段 `f p, f (p+1), …, f (p+k)` -/

/-- `f p, f (p+1), …, f (p+k)`。 -/
def seqArc {V : Type*} (f : ℕ → V) (p : ℕ) : ℕ → List V
  | 0 => [f p]
  | k + 1 => f p :: seqArc f (p + 1) k

section seqArc

variable {V : Type*} (f : ℕ → V)

lemma seqArc_succ (p k : ℕ) : seqArc f p (k + 1) = f p :: seqArc f (p + 1) k := rfl

lemma seqArc_ne_nil (p k : ℕ) : seqArc f p k ≠ [] := by
  cases k <;> simp [seqArc]

lemma seqArc_head? (p k : ℕ) : (seqArc f p k).head? = some (f p) := by
  cases k <;> rfl

lemma seqArc_eq_cons (p k : ℕ) : ∃ t, seqArc f p k = f p :: t := by
  cases k with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨_, rfl⟩

lemma seqArc_getLast? (p k : ℕ) : (seqArc f p k).getLast? = some (f (p + k)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := seqArc_eq_cons f (p + 1) k
    rw [seqArc_succ, ht, List.getLast?_cons_cons, ← ht, ih, show p + 1 + k = p + (k + 1) by omega]

lemma mem_seqArc {p k : ℕ} {z : V} : z ∈ seqArc f p k ↔ ∃ t, p ≤ t ∧ t ≤ p + k ∧ f t = z := by
  induction k generalizing p with
  | zero =>
    simp only [seqArc, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; exact ⟨p, le_rfl, le_rfl, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩; rw [show t = p by omega]
  | succ k ih =>
    rw [seqArc_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, h1, h2, rfl⟩)
      · exact ⟨p, le_rfl, by omega, rfl⟩
      · exact ⟨t, by omega, by omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      by_cases htp : t = p
      · left; rw [htp]
      · right; exact ⟨t, by omega, by omega, rfl⟩

lemma seqArc_isChain {R : V → V → Prop} (hR : ∀ m, R (f m) (f (m + 1))) (p k : ℕ) :
    (seqArc f p k).IsChain R := by
  induction k generalizing p with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    obtain ⟨t, ht⟩ := seqArc_eq_cons f (p + 1) k
    rw [seqArc_succ, ht, List.isChain_cons_cons]
    exact ⟨hR p, ht ▸ ih (p + 1)⟩

lemma seqArc_nodup {p k : ℕ}
    (hinj : ∀ s t, p ≤ s → s ≤ p + k → p ≤ t → t ≤ p + k → f s = f t → s = t) :
    (seqArc f p k).Nodup := by
  induction k generalizing p with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    rw [seqArc_succ, List.nodup_cons]
    refine ⟨?_, ih (fun s t h1 h2 h3 h4 he => hinj s t (by omega) (by omega) (by omega) (by omega) he)⟩
    rw [mem_seqArc]
    rintro ⟨t, h1, h2, he⟩
    have := hinj t p (by omega) (by omega) le_rfl (by omega) he
    omega

lemma seqArc_usesEdge {p k m : ℕ} (hpm : p ≤ m) (hmk : m < p + k) :
    UsesEdge (seqArc f p k) (f m) (f (m + 1)) := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [seqArc_succ]
    by_cases hm : m = p
    · subst hm
      obtain ⟨t, ht⟩ := seqArc_eq_cons f (m + 1) k
      rw [ht]
      exact Or.inl (List.prefix_append [f m, f (m + 1)] t).isInfix
    · exact (ih (p := p + 1) (by omega) (by omega)).mono (List.suffix_cons _ _).isInfix

end seqArc

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-! ## 要求与 (I) 的一般形式 -/

/-- 要求在半边 `(u0, v0)` 所在的面上：边是该面上的半边，点在该面上。 -/
def ReqOn (u0 v0 : V) : OzReq V → Prop
  | .none => True
  | .edge a b => P.DartOnFace u0 v0 a b
  | .vert w => P.OnFace u0 v0 w

/-- Ozeki 定理 2 (I) 的一般形式：要求可以是无、外面上的一条边、外面上的一点（`x`、`y` 都在外面上）。 -/
def OzekiGProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y : V⦄ (r : OzReq V), Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts →
    Q.OnFace u0 v0 y → x ≠ y → Q.ReqOn u0 v0 r → (∃ l, Q.IsPathFT l x y ∧ r.holds l) →
    ∃ l, Q.IsPathFT l x y ∧ r.holds l ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}

/-! ## 诱导子图 -/

/-- `W` 上的诱导子图的数据。 -/
noncomputable def indData (W : Finset V) (hW : W ⊆ P.verts) : P.SubData where
  W := W
  K := fun a b => P.adj a b ∧ a ∈ W ∧ b ∈ W
  K_symm := fun ⟨h, ha, hb⟩ => ⟨P.adj_symm h, hb, ha⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := hW

@[simp] lemma indData_W (W : Finset V) (hW : W ⊆ P.verts) : (P.indData W hW).W = W := rfl

/-- `W` 只经点 `v` 与其余部分相连。 -/
def Bdry (W : Finset V) (v : V) : Prop := ∀ ⦃p q : V⦄, P.adj p q → p ∈ W → q ∉ W → p = v

lemma ind_reachIn (W : Finset V) (hW : W ⊆ P.verts) {A : Set V} (hA : A ⊆ ↑W) :
    (P.restrict (P.indData W hW)).ReachIn A = P.ReachIn A := by
  unfold ReachIn
  congr 1
  ext a b
  unfold adjIn
  constructor
  · rintro ⟨h, ha, hb⟩; exact ⟨h.1, ha, hb⟩
  · rintro ⟨h, ha, hb⟩; exact ⟨⟨h, hA ha, hA hb⟩, ha, hb⟩

lemma ind_isPathFT_iff (W : Finset V) (hW : W ⊆ P.verts) {l : List V} {x y : V} :
    (P.restrict (P.indData W hW)).IsPathFT l x y ↔ P.IsPathFT l x y ∧ ∀ z ∈ l, z ∈ W := by
  unfold IsPathFT
  rw [restrict_isPath_iff]
  constructor
  · rintro ⟨⟨hp, hW', -⟩, h1, h2⟩; exact ⟨⟨hp, h1, h2⟩, hW'⟩
  · rintro ⟨⟨hp, h1, h2⟩, hW'⟩
    refine ⟨⟨hp, hW', fun a b hab => ⟨?_, hW' a (hab.subset (by simp)),
      hW' b (hab.subset (by simp))⟩⟩, h1, h2⟩
    exact List.isChain_pair.1 (hp.isChain.infix hab)

/-! ## 分支、附着点只看 `S` 在图中的部分 -/

lemma comp_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (u : V) :
    P.comp S u = P.comp S' u := by
  have e : P.verts \ S = P.verts \ S' := by
    ext z; simp only [Finset.mem_sdiff]; constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h z hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h z hz).1 h')⟩
  unfold comp; rw [e]

lemma att_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (u : V) :
    P.att S u = P.att S' u := by
  ext p
  rw [mem_att, mem_att, P.comp_congr h u]
  constructor
  · rintro ⟨hp, w, hw, hwp⟩; exact ⟨(h p (P.adj_mem' hwp)).1 hp, w, hw, hwp⟩
  · rintro ⟨hp, w, hw, hwp⟩; exact ⟨(h p (P.adj_mem' hwp)).2 hp, w, hw, hwp⟩

lemma isTutte_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') :
    P.IsTutte S ↔ P.IsTutte S' := by
  have e : ∀ u, u ∈ P.verts \ S ↔ u ∈ P.verts \ S' := by
    intro u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).1 h')⟩
  unfold IsTutte
  constructor
  · intro hT u hu; rw [← P.att_congr h u]; exact hT u ((e u).2 hu)
  · intro hT u hu; rw [P.att_congr h u]; exact hT u ((e u).1 hu)

lemma controls_congr {S S' : Finset V} (h : ∀ z ∈ P.verts, z ∈ S ↔ z ∈ S') (X : Set V) :
    P.Controls S X ↔ P.Controls S' X := by
  have e : ∀ u, u ∈ P.verts \ S ↔ u ∈ P.verts \ S' := by
    intro u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).2 h')⟩
    · rintro ⟨hz, hS⟩; exact ⟨hz, fun h' => hS ((h u hz).1 h')⟩
  unfold Controls
  constructor
  · intro hT u hu hX
    rw [← P.att_congr h u]; rw [← P.comp_congr h u] at hX; exact hT u ((e u).2 hu) hX
  · intro hT u hu hX
    rw [P.att_congr h u]; rw [P.comp_congr h u] at hX; exact hT u ((e u).1 hu) hX

lemma tutte_controls_of_verts_subset {S : Finset V} (h : P.verts ⊆ S) (X : Set V) :
    P.IsTutte S ∧ P.Controls S X := by
  have hn : ∀ u, u ∉ P.verts \ S := fun u hu =>
    (Finset.mem_sdiff.1 hu).2 (h (Finset.mem_sdiff.1 hu).1)
  exact ⟨fun u hu => absurd hu (hn u), fun u hu => absurd hu (hn u)⟩

lemma tutte_controls_of_forall {S : Finset V} {X : Set V}
    (h : ∀ u ∈ P.verts \ S, (P.att S u).card ≤ 3 ∧
      ((∃ w ∈ P.comp S u, w ∈ X) → (P.att S u).card ≤ 2)) :
    P.IsTutte S ∧ P.Controls S X :=
  ⟨fun u hu => (h u hu).1, fun u hu hX => (h u hu).2 hX⟩

/-! ## 只经一点与外面相连的顶点集 -/

section Bdry

variable {P}

/-- 从 `W` 中一点出发、在 `G - S` 中走：或一直在 `W` 中，或已经经过 `v` 走出 `W`。 -/
lemma sep_reach {W : Finset V} {v : V} (hbd : P.Bdry W v) {S : Finset V} {u w : V}
    (hu : u ∈ W) (h : P.ReachIn ↑(P.verts \ S) u w) :
    (w ∈ W ∧ P.ReachIn ↑(W \ S) u w) ∨ (w ∉ W ∧ v ∈ W ∧ v ∉ S ∧ P.ReachIn ↑(W \ S) u v) := by
  unfold ReachIn at h
  induction h with
  | refl => exact Or.inl ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
    have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
    rcases ih with ⟨hb, hr⟩ | ⟨hb, hv, hvS, hr⟩
    · by_cases hc : c ∈ W
      · exact Or.inl ⟨hc, hr.tail ⟨hbc.1, Finset.mem_sdiff.2 ⟨hb, hbS⟩,
          Finset.mem_sdiff.2 ⟨hc, hcS⟩⟩⟩
      · have hbv := hbd hbc.1 hb hc
        subst hbv
        exact Or.inr ⟨hc, hb, hbS, hr⟩
    · by_cases hc : c ∈ W
      · have hcv := hbd (P.adj_symm hbc.1) hc hb
        subst hcv
        exact Or.inl ⟨hc, hr⟩
      · exact Or.inr ⟨hc, hv, hvS, hr⟩

lemma sep_comp {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V}
    {u w : V} (hu : u ∈ W \ S) (hw : w ∈ P.comp S u) :
    w ∈ (P.restrict (P.indData W hW)).comp S u ∨
      (w ∉ W ∧ v ∈ (P.restrict (P.indData W hW)).comp S u) := by
  obtain ⟨huW, huS⟩ := Finset.mem_sdiff.1 hu
  have hsub : (↑(W \ S) : Set V) ⊆ ↑W := Finset.coe_subset.2 Finset.sdiff_subset
  rcases sep_reach hbd huW (P.mem_comp.1 hw).2 with ⟨hwW, hr⟩ | ⟨hwW, hv, hvS, hr⟩
  · left
    rw [mem_comp, restrict_verts, indData_W, P.ind_reachIn W hW hsub]
    exact ⟨Finset.mem_sdiff.2 ⟨hwW, P.not_mem_of_mem_comp hw⟩, hr⟩
  · right
    refine ⟨hwW, ?_⟩
    rw [mem_comp, restrict_verts, indData_W, P.ind_reachIn W hW hsub]
    exact ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, hr⟩

lemma sep_att {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V} {u : V}
    (hu : u ∈ W \ S) (hvS : v ∈ S ∨ S ⊆ W) :
    P.att S u = (P.restrict (P.indData W hW)).att S u := by
  ext p
  rw [mem_att, mem_att]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨hpS, ?_⟩
    rcases sep_comp hW hbd hu hw with hw' | ⟨hwW, hv⟩
    · have hwW : w ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hw')).1
      have hpW : p ∈ W := by
        by_contra hpW
        have hwv := hbd hwp hwW hpW
        subst hwv
        rcases hvS with h | h
        · exact ((P.restrict _).not_mem_of_mem_comp hw') h
        · exact hpW (h hpS)
      exact ⟨w, hw', hwp, hwW, hpW⟩
    · exfalso
      have hvS' : v ∉ S := (P.restrict _).not_mem_of_mem_comp hv
      rcases hvS with h | h
      · exact hvS' h
      · have hpv := hbd (P.adj_symm hwp) (h hpS) hwW
        subst hpv; exact hvS' hpS
  · rintro ⟨hpS, w, hw, hwp⟩
    refine ⟨hpS, w, ?_, hwp.1⟩
    rw [mem_comp] at hw ⊢
    obtain ⟨hw1, hw2⟩ := hw
    have hsub : (↑((P.restrict (P.indData W hW)).verts \ S) : Set V) ⊆ ↑(P.verts \ S) :=
      Finset.coe_subset.2 (Finset.sdiff_subset_sdiff hW (subset_refl _))
    exact ⟨hsub hw1, P.reachIn_mono hsub (P.reachIn_of_restrict _ hw2)⟩

/-- `W` 外一点的分支：或含 `v`（`v ∉ S`），或附着点至多是 `v`。 -/
lemma outside_att {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {S : Finset V}
    (hS : S ⊆ W) {u : V} (huW : u ∉ W) :
    (v ∈ W \ S ∧ v ∈ P.comp S u) ∨ P.att S u ⊆ {v} := by
  by_cases h : ∃ w ∈ P.comp S u, w ∈ W
  · obtain ⟨w, hw, hwW⟩ := h
    have hwS : w ∉ S := P.not_mem_of_mem_comp hw
    have hr : P.ReachIn ↑(P.verts \ S) w u := P.reachIn_symm (P.mem_comp.1 hw).2
    rcases sep_reach hbd hwW hr with ⟨h, -⟩ | ⟨-, hv, hvS, hr'⟩
    · exact absurd h huW
    · left
      refine ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, ?_⟩
      have hsub : (↑(W \ S) : Set V) ⊆ ↑(P.verts \ S) :=
        Finset.coe_subset.2 (Finset.sdiff_subset_sdiff hW (subset_refl _))
      have hvw : v ∈ P.comp S w :=
        P.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hW hv, hvS⟩, P.reachIn_mono hsub hr'⟩
      rw [← P.comp_eq_of_mem hw]; exact hvw
  · right
    push_neg at h
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := P.mem_att.1 hp
    have := hbd (P.adj_symm hwp) (hS hpS) (h w hw)
    rw [this]; exact Finset.mem_singleton_self v

/-- 从 `W` 中一点出发、一直不经 `v` 的链留在 `W` 中。 -/
lemma chain_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) (L : List V) :
    ∀ x, (x :: L).IsChain P.adj → x ∈ W → (∀ z ∈ (x :: L).dropLast, z ≠ v) →
      ∀ z ∈ x :: L, z ∈ W := by
  induction L with
  | nil => intro x _ hx _ z hz; rw [List.mem_singleton.1 hz]; exact hx
  | cons b L ih =>
    intro x hc hx hv z hz
    rw [List.isChain_cons_cons] at hc
    have hxv : x ≠ v := hv x (by simp)
    have hb : b ∈ W := by
      by_contra hb; exact hxv (hbd hc.1 hx hb)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact ih b hc.2 hb (fun z hz => hv z (by
        rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz)) z hz

lemma pathFT_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) {l : List V} {x y : V}
    (hl : P.IsPathFT l x y) (hx : x ∈ W) (hv : ∀ z ∈ l.dropLast, z ≠ v) : ∀ z ∈ l, z ∈ W := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  exact chain_mem_W hbd t x hl.1.isChain hx hv

lemma mem_of_mem_dropLast' {l : List V} {z : V} (h : z ∈ l.dropLast) : z ∈ l :=
  (List.dropLast_prefix l).subset h

/-- 首尾都在 `W` 中的路整个在 `W` 中。 -/
lemma path_mem_W {W : Finset V} {v : V} (hbd : P.Bdry W v) {l : List V} {x y : V}
    (hl : P.IsPathFT l x y) (hx : x ∈ W) (hy : y ∈ W) : ∀ z ∈ l, z ∈ W := by
  by_cases hvl : v ∈ l
  · obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hl.exists_split hvl
    have hnd := hl.isPath.nodup
    have hv1 : v ∉ l₁ := by
      intro h
      have := List.disjoint_of_nodup_append hnd h (List.mem_cons_self)
      exact this
    have hv2 : v ∉ l₂ := (List.nodup_cons.1 (hnd.sublist (List.sublist_append_right _ _))).1
    have hA := pathFT_mem_W hbd h1 hx (by
      rw [List.dropLast_concat]; intro z hz hzv; exact hv1 (hzv ▸ hz))
    have hB := pathFT_mem_W hbd h2.reverse hy (by
      rw [List.reverse_cons, List.dropLast_concat]
      intro z hz hzv; exact hv2 (hzv ▸ List.mem_reverse.1 hz))
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hA z (List.mem_append_left _ hz)
    · exact hB z (List.mem_reverse.2 hz)
  · exact pathFT_mem_W hbd hl hx (fun z hz hzv => hvl (hzv ▸ mem_of_mem_dropLast' hz))

end Bdry

/-! ## `Merged` 半边的传播 -/

/-- 进入被删点 `w` 的 `Merged` 半边可以绕 `w` 转到 `w` 的每条边上。 -/
lemma merged_around' (D : P.SubData) {u0 v0 a w z : V} (h0 : P.adj u0 v0)
    (hm : P.Merged D u0 v0 a w) (hw : w ∉ D.W) (hz : P.adj w z) : P.Merged D u0 v0 w z := by
  have haw : P.adj a w := P.merged_adj D h0 hm
  have key : ∀ n, P.Merged D u0 v0 w ((P.rot w)^[n + 1] a) := by
    intro n
    induction n with
    | zero => simpa using Merged.step hm
    | succ n ih =>
      have hnK : ¬ D.K w ((P.rot w)^[n + 1] a) := fun h => hw (D.K_mem h)
      have := Merged.step (Merged.cross ih hnK)
      rw [Function.iterate_succ_apply' (P.rot w) (n + 1) a]
      exact this
  obtain ⟨m, hm'⟩ := P.rot_orbit (P.adj_symm haw) hz
  obtain ⟨p, hp, hpa⟩ := P.rot_period (P.adj_symm haw)
  have e : (P.rot w)^[m + p - 1 + 1] a = z := by
    rw [Nat.sub_add_cancel (by omega), Function.iterate_add_apply, hpa, hm']
  rw [← e]; exact key _

/-- 从被删点 `w`（某个 `Merged` 半边之头）出发走进 `W`：第一次进入 `W` 的点 `v` 也是某个 `Merged` 半边之头。 -/
lemma merged_exit (D : P.SubData) {u0 v0 v : V} (h0 : P.adj u0 v0)
    (hbd : P.Bdry D.W v) {A : Set V} {w u : V} (hr : P.ReachIn A w u) (hu : u ∈ D.W) :
    ∀ a, P.Merged D u0 v0 a w → w ∉ D.W → ∃ b, P.Merged D u0 v0 b v := by
  unfold ReachIn at hr
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => intro a _ hw; exact absurd hu hw
  | @head w c hwc _ ih =>
    intro a ha hw
    have hm := P.merged_around' D h0 ha hw hwc.1
    by_cases hc : c ∈ D.W
    · have hcv := hbd (P.adj_symm hwc.1) hc hw
      subst hcv; exact ⟨w, hm⟩
    · exact ih w hm hc

/-- `Merged` 半边之头 `x` 在子图中有邻点时，子图中有从 `x` 出发的保留 `Merged` 半边。 -/
lemma exists_kept_merged (D : P.SubData) {u0 v0 u x : V} (h0 : P.adj u0 v0)
    (hx : P.Merged D u0 v0 u x) (hdeg : ∃ w, D.K x w) :
    ∃ x', D.K x x' ∧ P.Merged D u0 v0 x x' := by
  have hux : P.adj u x := P.merged_adj D h0 hx
  obtain ⟨w, hw⟩ := hdeg
  have hex : ∃ k, 0 < k ∧ D.K x ((P.rot x)^[k] u) := by
    obtain ⟨n, hn⟩ := P.rot_orbit (P.adj_symm hux) (D.K_adj hw)
    obtain ⟨p, hp, hpu⟩ := P.rot_period (P.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hw
  exact ⟨_, (Nat.find_spec hex).2, P.merged_subRot D hx hex⟩

/-! ## 子图的一侧：外面半边、面上的点、提升 -/

section Side

variable {P}

/-- 一侧 `W`（只经 `v` 与外面相连，其中点都与 `z0` 连通）：在 `z0` 处取子图的外面半边 `(z0, z1)`。 -/
lemma side_setup {W : Finset V} (hW : W ⊆ P.verts) {v : V} (hbd : P.Bdry W v) {u0 v0 z0 t : V}
    (h0 : P.adj u0 v0) (hz0 : z0 ∈ W) (ht : t ∈ W) (hzt : z0 ≠ t)
    (hreach : ∀ z ∈ W, P.ReachIn ↑P.verts z0 z)
    (hM : ∃ p, P.Merged (P.indData W hW) u0 v0 p z0) :
    ∃ z1, (P.indData W hW).K z0 z1 ∧ P.Merged (P.indData W hW) u0 v0 z0 z1 ∧
      (∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z) ∧
      (∀ z ∈ W, ∃ w, (P.indData W hW).K z w) := by
  have hconn : ∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z := by
    intro z hz
    have hr : P.ReachIn ↑(P.verts \ ∅) z0 z := by simpa using hreach z hz
    rcases sep_reach hbd hz0 hr with ⟨-, h⟩ | ⟨h, -⟩
    · rw [P.ind_reachIn W hW subset_rfl]; simpa using h
    · exact absurd hz h
  have hnbr : ∀ z ∈ W, ∃ w, (P.indData W hW).K z w := by
    intro z hz
    have : ∃ t', z ≠ t' ∧ (P.restrict (P.indData W hW)).ReachIn ↑W z t' := by
      by_cases hzz : z = z0
      · subst hzz; exact ⟨t, hzt, hconn t ht⟩
      · exact ⟨z0, hzz, (P.restrict _).reachIn_symm (hconn z hz)⟩
    obtain ⟨t', hne, hr⟩ := this
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc.1⟩
  obtain ⟨p, hp⟩ := hM
  obtain ⟨z1, hK, hM'⟩ := P.exists_kept_merged (P.indData W hW) h0 hp (hnbr z0 hz0)
  exact ⟨z1, hK, hM', hconn, hnbr⟩

variable {W : Finset V} (hW : W ⊆ P.verts) {u0 v0 z0 z1 : V} (h0 : P.adj u0 v0)
  (hK : (P.indData W hW).K z0 z1) (hM : P.Merged (P.indData W hW) u0 v0 z0 z1)
  (hconn : ∀ z ∈ W, (P.restrict (P.indData W hW)).ReachIn ↑W z0 z)
  (hnbr : ∀ z ∈ W, ∃ w, (P.indData W hW).K z w)
include hW h0 hK hM hconn hnbr

/-- `W` 中作为 `Merged` 半边之头的点在子图的外面 `(z0, z1)` 上。 -/
lemma side_onFace {z : V} (hz : z ∈ W) (hMz : ∃ p, P.Merged (P.indData W hW) u0 v0 p z) :
    (P.restrict (P.indData W hW)).OnFace z0 z1 z := by
  obtain ⟨p, hp⟩ := hMz
  exact P.merged_onFace (P.indData W hW) h0 hK hM hp hz (hnbr z hz) (hconn z hz)

/-- 要求搬到子图的外面 `(z0, z1)` 上。 -/
lemma side_req {r : OzReq V} {l : List V} (hr : P.ReqOn u0 v0 r) (hl : P.IsPath l)
    (hlW : ∀ z ∈ l, z ∈ W) (hrl : r.holds l) : (P.restrict (P.indData W hW)).ReqOn z0 z1 r := by
  cases r with
  | none => trivial
  | edge a b =>
    have hrl' : UsesEdge l a b := hrl
    have hab : P.adj a b := hl.adj_of_usesEdge hrl'
    have hKab : (P.indData W hW).K a b := ⟨hab, hlW a hrl'.mem_left, hlW b hrl'.mem_right⟩
    have hr' : P.DartOnFace u0 v0 a b := hr
    obtain ⟨n, hn⟩ := hr'
    have hMab : P.Merged (P.indData W hW) u0 v0 a b := by
      have := P.merged_dartSeq (P.indData W hW) u0 v0 n
      rw [hn] at this; exact this
    exact P.merged_sameFace (P.indData W hW) h0 hK hKab hM hMab (hconn a (hlW a hrl'.mem_left))
  | vert w =>
    have hrl' : w ∈ l := hrl
    have hr' : P.OnFace u0 v0 w := hr
    exact side_onFace hW h0 hK hM hconn hnbr (hlW w hrl') (P.onFace_merged _ h0 hr')

/-- 子图中的 Tutte 集与对外面的控制，提升到原图中 `W` 里的分支。 -/
lemma lift_side {v : V} (hbd : P.Bdry W v) {S : Finset V} (hvS : v ∈ S ∨ S ⊆ W)
    (hT : (P.restrict (P.indData W hW)).IsTutte S)
    (hC : (P.restrict (P.indData W hW)).Controls S
      {z | (P.restrict (P.indData W hW)).OnFace z0 z1 z})
    {u : V} (hu : u ∈ W \ S) :
    (P.att S u).card ≤ 3 ∧ ((∃ w ∈ P.comp S u, P.OnFace u0 v0 w) → (P.att S u).card ≤ 2) := by
  rw [sep_att hW hbd hu hvS]
  refine ⟨hT u hu, ?_⟩
  rintro ⟨w, hw, hwC⟩
  rcases sep_comp hW hbd hu hw with hw' | ⟨hwW, hv⟩
  · have hwW : w ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hw')).1
    exact hC u hu ⟨w, hw', side_onFace hW h0 hK hM hconn hnbr hwW (P.onFace_merged _ h0 hwC)⟩
  · have hvW : v ∈ W := (Finset.mem_sdiff.1 ((P.restrict _).comp_subset S u hv)).1
    obtain ⟨p, hp⟩ := P.onFace_merged (P.indData W hW) h0 hwC
    have hr : P.ReachIn ↑(P.verts \ S) w u := P.reachIn_symm (P.mem_comp.1 hw).2
    obtain ⟨b, hb⟩ := P.merged_exit (P.indData W hW) h0 hbd hr (Finset.mem_sdiff.1 hu).1 p hp hwW
    exact hC u hu ⟨v, hv, side_onFace hW h0 hK hM hconn hnbr hvW ⟨b, hb⟩⟩

/-- 情形 1（路整个在 `W` 中）：提升为原图的 Tutte 集并控制外面。 -/
lemma lift_case1 {v : V} (hbd : P.Bdry W v) {S : Finset V} (hS : S ⊆ W)
    (hT : (P.restrict (P.indData W hW)).IsTutte S)
    (hC : (P.restrict (P.indData W hW)).Controls S
      {z | (P.restrict (P.indData W hW)).OnFace z0 z1 z}) :
    P.IsTutte S ∧ P.Controls S {z | P.OnFace u0 v0 z} := by
  apply P.tutte_controls_of_forall
  intro u hu
  by_cases huW : u ∈ W
  · exact lift_side hW h0 hK hM hconn hnbr hbd (Or.inr hS) hT hC
      (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
  · rcases outside_att hW hbd hS huW with ⟨hv, hvc⟩ | hsub
    · have h := lift_side hW h0 hK hM hconn hnbr hbd (Or.inr hS) hT hC hv
      rw [← P.att_eq_of_mem hvc]
      refine ⟨h.1, fun ⟨w, hw, hwC⟩ => h.2 ⟨w, ?_, hwC⟩⟩
      rw [P.comp_eq_of_mem hvc]; exact hw
    · have : (P.att S u).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      exact ⟨by omega, fun _ => by omega⟩

end Side

/-! ## 拆分 -/

/-- 不是 2 连通（且至少 3 点）时的拆分：`W` 含 `x`，只经 `v` 与其余部分相连，点数更少；
或 `y ∈ W`，或 `y ∉ W`、`x ≠ v` 且图连通。 -/
lemma exists_split {x y : V} (hnot : ¬ P.TwoConnected) (h3 : 3 ≤ P.verts.card)
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hxy : x ≠ y) (hr : P.ReachIn ↑P.verts x y) :
    ∃ W v, W ⊆ P.verts ∧ x ∈ W ∧ v ∈ W ∧ W.card < P.verts.card ∧ P.Bdry W v ∧
      (∀ z ∈ W, P.ReachIn ↑P.verts x z) ∧ (y ∈ W ∨ (x ≠ v ∧ y ∉ W ∧ P.Connected)) := by
  by_cases hc : P.Connected
  · have hcut : ∃ z ∈ P.verts, ¬ (P.deleteVerts {z}).Connected := by
      by_contra h; push_neg at h; exact hnot ⟨h3, hc, h⟩
    obtain ⟨z, hz, hzc⟩ := hcut
    rw [deleteVerts_connected_iff] at hzc
    push_neg at hzc
    obtain ⟨p, hp, q, hq, hpq⟩ := hzc
    obtain ⟨t, ht, htz, hxt⟩ : ∃ t ∈ P.verts, t ≠ z ∧ (x = t ∨ (x = z ∧ y = t)) := by
      by_cases hxz : x = z
      · exact ⟨y, hy, fun h => hxy (hxz.trans h.symm), Or.inr ⟨hxz, rfl⟩⟩
      · exact ⟨x, hx, hxz, Or.inl rfl⟩
    have htv : t ∈ P.verts \ {z} := Finset.mem_sdiff.2 ⟨ht, by simpa using htz⟩
    have hWsub : insert z (P.comp {z} t) ⊆ P.verts :=
      Finset.insert_subset hz (fun w hw => P.mem_verts_of_mem_comp hw)
    have hbd : P.Bdry (insert z (P.comp {z} t)) z := by
      intro a b hab ha hb
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · exfalso; apply hb
        apply Finset.mem_insert_of_mem
        refine P.mem_comp_of_adj ha hab ?_
        rw [Finset.mem_singleton]; rintro rfl; exact hb (Finset.mem_insert_self _ _)
    have htW : t ∈ insert z (P.comp {z} t) := Finset.mem_insert_of_mem (P.mem_comp_self htv)
    have hxW : x ∈ insert z (P.comp {z} t) := by
      rcases hxt with rfl | ⟨rfl, -⟩
      · exact htW
      · exact Finset.mem_insert_self _ _
    refine ⟨insert z (P.comp {z} t), z, hWsub, hxW, Finset.mem_insert_self _ _, ?_, hbd,
      fun w hw => hc x hx w (hWsub hw), ?_⟩
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hWsub]
      by_contra hall
      push_neg at hall
      have hpz : p ≠ z := by simpa using (Finset.mem_sdiff.1 hp).2
      have hqz : q ≠ z := by simpa using (Finset.mem_sdiff.1 hq).2
      have hpc : p ∈ P.comp {z} t := by
        rcases Finset.mem_insert.1 (hall p (Finset.mem_sdiff.1 hp).1) with h | h
        · exact absurd h hpz
        · exact h
      have hqc : q ∈ P.comp {z} t := by
        rcases Finset.mem_insert.1 (hall q (Finset.mem_sdiff.1 hq).1) with h | h
        · exact absurd h hqz
        · exact h
      exact hpq (P.reachIn_trans (P.reachIn_symm (P.mem_comp.1 hpc).2) (P.mem_comp.1 hqc).2)
    · rcases hxt with rfl | ⟨rfl, rfl⟩
      · by_cases hyW : y ∈ insert z (P.comp {z} x)
        · exact Or.inl hyW
        · exact Or.inr ⟨htz, hyW, hc⟩
      · exact Or.inl htW
  · have hWsub : P.verts.filter (P.ReachIn ↑P.verts x) ⊆ P.verts := Finset.filter_subset _ _
    have hxW : x ∈ P.verts.filter (P.ReachIn ↑P.verts x) :=
      Finset.mem_filter.2 ⟨hx, P.reachIn_refl _ x⟩
    refine ⟨P.verts.filter (P.ReachIn ↑P.verts x), x, hWsub, hxW, hxW, ?_, ?_,
      fun w hw => (Finset.mem_filter.1 hw).2, Or.inl (Finset.mem_filter.2 ⟨hy, hr⟩)⟩
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hWsub]
      by_contra hall
      push_neg at hall
      apply hc
      intro a ha b hb
      exact P.reachIn_trans (P.reachIn_symm (Finset.mem_filter.1 (hall a ha)).2)
        (Finset.mem_filter.1 (hall b hb)).2
    · intro a b hab ha hb
      exfalso; apply hb
      exact Finset.mem_filter.2 ⟨P.adj_mem' hab,
        P.reachIn_trans (Finset.mem_filter.1 ha).2 (P.reachIn_of_adj hab (P.adj_mem hab) (P.adj_mem' hab))⟩

/-! ## 2 连通：外面是圈，取外圈上的边 -/

section FaceCycle

variable {P}

lemma faceCycle_period {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (m : ℕ) :
    P.faceSeq u0 v0 (n + m) = P.faceSeq u0 v0 m := by
  unfold faceSeq
  rw [P.dartSeq_shift, hC.2.2.1]

lemma faceCycle_mod {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (m : ℕ) :
    P.faceSeq u0 v0 m = P.faceSeq u0 v0 (m % n) := by
  have key : ∀ q r, P.faceSeq u0 v0 (n * q + r) = P.faceSeq u0 v0 r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm n, ← Nat.add_assoc,
        Nat.add_comm (n * q + r) n, faceCycle_period hC, ih]
  conv_lhs => rw [← Nat.div_add_mod m n]
  exact key _ _

lemma faceCycle_idx {u0 v0 z : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hz : P.OnFace u0 v0 z) : ∃ j, j < n ∧ P.faceSeq u0 v0 j = z := by
  obtain ⟨m, hm⟩ := hz
  exact ⟨m % n, Nat.mod_lt _ (by have := hC.2.1; omega), by rw [← faceCycle_mod hC]; exact hm⟩

lemma faceCycle_win {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {s t : ℕ} (hst : s ≤ t)
    (htn : t < s + n) (he : P.faceSeq u0 v0 s = P.faceSeq u0 v0 t) : s = t := by
  have hn : 0 < n := by have := hC.2.1; omega
  rw [faceCycle_mod hC s, faceCycle_mod hC t] at he
  have hmod := hC.2.2.2 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) he
  have hdvd : n ∣ t - s := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm |> Nat.dvd_of_mod_eq_zero
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- 外圈上连续一段（长不超过一圈）是路。 -/
lemma faceCycle_arc_path {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {p k : ℕ}
    (hk : k < n) : P.IsPathFT (seqArc (P.faceSeq u0 v0) p k) (P.faceSeq u0 v0 p)
      (P.faceSeq u0 v0 (p + k)) := by
  have hadj : ∀ m, P.adj (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) := P.adj_faceSeq hC.1
  refine ⟨⟨seqArc_ne_nil _ _ _, seqArc_isChain _ hadj p k, ?_, ?_⟩, seqArc_head? _ _ _, seqArc_getLast? _ _ _⟩
  · apply seqArc_nodup
    intro s t h1 h2 h3 h4 he
    rcases le_total s t with hst | hts
    · exact faceCycle_win hC hst (by omega) he
    · exact (faceCycle_win hC hts (by omega) he.symm).symm
  · intro z hz
    obtain ⟨t, -, -, rfl⟩ := (mem_seqArc _).1 hz
    exact P.adj_mem (hadj t)

lemma onFace_faceSeq (u0 v0 : V) (m : ℕ) : P.OnFace u0 v0 (P.faceSeq u0 v0 m) := ⟨m, rfl⟩

/-- 外圈上从 `c i` 到 `c k`、经过 `c j`（`j ≠ i`）的一段，其中有一条以 `c j` 为端点的外圈边。 -/
lemma faceCycle_arc_through {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k : ℕ} (hi : i < n)
    (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ A, P.IsPathFT A (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k) ∧ (∀ z ∈ A, P.OnFace u0 v0 z) ∧
      ∃ m, UsesEdge A (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) ∧
        (P.faceSeq u0 v0 m = P.faceSeq u0 v0 j ∨ P.faceSeq u0 v0 (m + 1) = P.faceSeq u0 v0 j) := by
  obtain ⟨j', hj1, hj2, hcj⟩ : ∃ j', i < j' ∧ j' < i + n ∧ P.faceSeq u0 v0 j' = P.faceSeq u0 v0 j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨n + j, by omega, by omega, faceCycle_period hC j⟩
  obtain ⟨k', hk1, hk2, hck⟩ : ∃ k', i < k' ∧ k' < i + n ∧ P.faceSeq u0 v0 k' = P.faceSeq u0 v0 k := by
    by_cases h : i < k
    · exact ⟨k, h, by omega, rfl⟩
    · exact ⟨n + k, by omega, by omega, faceCycle_period hC k⟩
  have hAC : ∀ p q, ∀ z ∈ seqArc (P.faceSeq u0 v0) p q, P.OnFace u0 v0 z := by
    intro p q z hz
    obtain ⟨t, -, -, rfl⟩ := (mem_seqArc _).1 hz
    exact onFace_faceSeq u0 v0 t
  by_cases hjk : j' ≤ k'
  · have hA := faceCycle_arc_path hC (p := i) (k := k' - i) (by omega)
    rw [show i + (k' - i) = k' by omega, hck] at hA
    refine ⟨_, hA, hAC _ _, j' - 1, seqArc_usesEdge _ (by omega) (by omega), Or.inr ?_⟩
    rw [show j' - 1 + 1 = j' by omega, hcj]
  · have hA := faceCycle_arc_path hC (p := k') (k := i + n - k') (by omega)
    rw [show k' + (i + n - k') = n + i by omega, faceCycle_period hC, hck] at hA
    refine ⟨_, hA.reverse, fun z hz => hAC _ _ z (List.mem_reverse.1 hz), j',
      (seqArc_usesEdge _ (by omega) (by omega)).reverse, Or.inl hcj⟩

end FaceCycle

/-- 2 连通、`x` 在外面上：外面上有以 `x` 为端点的边 `ab`，且有经过它的 `x`–`y` 路。 -/
lemma twoConn_none_edge (h2 : P.TwoConnected) {u0 v0 x y : V} (h0 : P.adj u0 v0)
    (hx : P.OnFace u0 v0 x) (hy : y ∈ P.verts) (hxy : x ≠ y) :
    ∃ a b, P.DartOnFace u0 v0 a b ∧ ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b := by
  obtain ⟨i, rfl⟩ := hx
  have hab : P.adj (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) := P.adj_faceSeq h0 i
  refine ⟨P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1), ⟨i, (P.dartSeq_eq u0 v0 i)⟩, ?_⟩
  have hxv : P.faceSeq u0 v0 i ∈ P.verts := P.adj_mem hab
  by_cases hby : P.faceSeq u0 v0 (i + 1) = y
  · rw [← hby]
    refine ⟨[P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1)], ?_, Or.inl (List.infix_refl _)⟩
    exact (P.isPathFT_singleton (P.adj_mem' hab)).cons hab (by simpa using P.adj_ne hab)
  · have hconn := (P.deleteVerts_connected_iff {P.faceSeq u0 v0 i}).1 (h2.2.2 _ hxv)
    have hb' : P.faceSeq u0 v0 (i + 1) ∈ P.verts \ {P.faceSeq u0 v0 i} :=
      Finset.mem_sdiff.2 ⟨P.adj_mem' hab, by simpa using (P.adj_ne hab).symm⟩
    have hy' : y ∈ P.verts \ {P.faceSeq u0 v0 i} :=
      Finset.mem_sdiff.2 ⟨hy, by simpa using (Ne.symm hxy)⟩
    obtain ⟨R, hR, hRx⟩ := P.exists_isPathFT_of_reachIn (hconn _ hb' y hy') (P.adj_mem' hab) hb'
    have hxR : P.faceSeq u0 v0 i ∉ R := fun h => by simpa using (Finset.mem_sdiff.1 (hRx _ h)).2
    refine ⟨_, hR.cons hab hxR, ?_⟩
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hR.2.1
    rw [ht]
    exact Or.inl (List.prefix_append [P.faceSeq u0 v0 i, P.faceSeq u0 v0 (i + 1)] t).isInfix

/-- 2 连通、`x`、`w` 在外面上（`w ≠ x`）：外面上有以 `w` 为端点的边 `ab`，且有经过它的 `x`–`y` 路。 -/
lemma twoConn_vert_edge (h2 : P.TwoConnected) {u0 v0 x y w : V} (h0 : P.adj u0 v0)
    (hx : P.OnFace u0 v0 x) (hy : y ∈ P.verts) (hxy : x ≠ y) (hw : P.OnFace u0 v0 w)
    (hwx : w ≠ x) :
    ∃ a b, P.DartOnFace u0 v0 a b ∧ (a = w ∨ b = w) ∧ ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b := by
  obtain ⟨n, hC⟩ := P.twoConnected_faceCycle h2 h0
  have hCv : ∀ z, P.OnFace u0 v0 z → z ∈ P.verts := by
    rintro z ⟨m, rfl⟩; exact P.adj_mem (P.adj_faceSeq h0 m)
  obtain ⟨s, Y, hsC, hsx, hY, hYC⟩ : ∃ s Y, P.OnFace u0 v0 s ∧ s ≠ x ∧ P.IsPathFT Y s y ∧
      ∀ z ∈ Y, P.OnFace u0 v0 z → z = s := by
    by_cases hyC : P.OnFace u0 v0 y
    · refine ⟨y, [y], hyC, Ne.symm hxy, P.isPathFT_singleton hy, ?_⟩
      intro z hz _; simpa using hz
    · have hconn := (P.deleteVerts_connected_iff {x}).1 (h2.2.2 x (hCv x hx))
      have hy' : y ∈ P.verts \ {x} := Finset.mem_sdiff.2 ⟨hy, by simpa using (Ne.symm hxy)⟩
      have hw' : w ∈ P.verts \ {x} := Finset.mem_sdiff.2 ⟨hCv w hw, by simpa using hwx⟩
      obtain ⟨R, hR, hRx⟩ := P.exists_isPathFT_of_reachIn (hconn y hy' w hw') hy hy'
      obtain ⟨l₁, s, l₂, hRe, hs, hl₁⟩ :=
        list_exists_first (P.OnFace u0 v0) R ⟨w, hR.last_mem, hw⟩
      have hsR : s ∈ R := by rw [hRe]; simp
      rw [hRe] at hR
      refine ⟨s, (l₁ ++ [s]).reverse, hs, ?_, hR.split.1.reverse, ?_⟩
      · intro h; subst h; simpa using (Finset.mem_sdiff.1 (hRx s hsR)).2
      · intro z hz hzC
        rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | hz
        · exact absurd hzC (hl₁ z hz)
        · exact hz
  obtain ⟨i, hi, rfl⟩ := faceCycle_idx hC hx
  obtain ⟨j, hj, rfl⟩ := faceCycle_idx hC hw
  obtain ⟨k, hk, rfl⟩ := faceCycle_idx hC hsC
  have hij : i ≠ j := fun h => hwx (by rw [h])
  have hik : i ≠ k := fun h => hsx (by rw [h])
  obtain ⟨A, hA, hAC, m, hAm, hm⟩ := faceCycle_arc_through hC hi hj hk hij hik
  refine ⟨P.faceSeq u0 v0 m, P.faceSeq u0 v0 (m + 1), ⟨m, P.dartSeq_eq u0 v0 m⟩, hm,
    A ++ Y.tail, ?_, hAm.append_right _⟩
  refine P.isPathFT_append hA hY ?_
  intro z hz1 hz2
  exact hYC z hz2 (hAC z hz1)

end PGraph

end GNW
