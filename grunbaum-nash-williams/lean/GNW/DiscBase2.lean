module

public import GNW.DiscTools
public import GNW.PlanarThomasYu
public import GNW.PlanarJordanFacts
public import GNW.DiscPeelAux

@[expose] public section

/-!
# 两端点盘中指定外沿上两点的 Tutte 路（PROOF.md 2.1 第二条结果的块链形式，2.4 中 i = 2 一步用）

盘 `D` 只有两个端点 `t 0`、`t 1`，配对把它们连起来（`π 0 = 1`）。第 1 段盘边（从 `t 1` 到 `t 0`，
即半边 `(t 1, ω)` 所在的面）上给两点 `u`、`w`。则有一条从 `t 0` 到 `t 1` 的 Tutte 路，控制第 1 段，
并且 `u`、`w` 各自或在路上、或所在的遗漏分支至多一个附着点。

证明思路：对顶点数归纳。整图（含 `ω`）2 连通时，第 1 段的面是圈（`twoConnected_faceCycle`），
用 Thomas–Yu (2.6)（`thomasYu_2_6`，指定与 `u`、`w` 相邻的外边）；有割点 `c` 时，去掉不含 `ω` 的一侧
（它只经 `c` 接到其余部分），对剩下的子盘归纳，落在去掉部分里的指定点改为 `c`。
不与 `t 0` 在 `Γ - ω` 中连通的部分同样只经 `ω` 挂着（实际不接任何点），一并这样去掉。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-! ## 一般工具 -/

/-- 图中除去 `r` 的顶点。 -/
abbrev b2off (G : PGraph V) (r : V) : Set V := {y | y ∈ G.verts ∧ y ≠ r}

lemma b2_fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- 只经 `r` 挂着的部分 `X`：`X` 外两点之间的可达可以绕开 `X`。 -/
lemma b2_reach_avoid {G : PGraph V} {X : Finset V} {r : V} {A B : Set V}
    (hX : ∀ y ∈ X, ∀ c, G.adj y c → c ∈ X ∨ c = r)
    (hAB : ∀ y ∈ A, y ∉ X → y ∈ B) {a b : V} (h : G.ReachIn A a b) (ha : a ∉ X) (hb : b ∉ X) :
    G.ReachIn B a b := by
  have key : ∀ c, G.ReachIn A a c → (c ∉ X ∧ G.ReachIn B a c) ∨ (c ∈ X ∧ G.ReachIn B a r) := by
    intro c hc
    unfold PGraph.ReachIn at hc
    induction hc with
    | refl => exact Or.inl ⟨ha, G.reachIn_refl _ _⟩
    | @tail b' c' _ hbc ih =>
      rcases ih with ⟨hbX, hb'⟩ | ⟨hbX, hr⟩
      · by_cases hcX : c' ∈ X
        · rcases hX c' hcX b' (G.adj_symm hbc.1) with h' | h'
          · exact absurd h' hbX
          · subst h'; exact Or.inr ⟨hcX, hb'⟩
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb'
            ⟨hbc.1, hAB _ hbc.2.1 hbX, hAB _ hbc.2.2 hcX⟩⟩
      · by_cases hcX : c' ∈ X
        · exact Or.inr ⟨hcX, hr⟩
        · rcases hX b' hbX c' hbc.1 with h' | h'
          · exact absurd h' hcX
          · subst h'; exact Or.inl ⟨hcX, hr⟩
  rcases key b h with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd h' hb

/-- 从 `s` 绕开 `r` 不可达的点只经 `r` 接到其余部分。 -/
lemma b2_hang (G : PGraph V) (r s : V) :
    ∀ y ∈ G.verts.filter (fun x => x ≠ r ∧ ¬ G.ReachIn (b2off G r) s x), ∀ c, G.adj y c →
      c ∈ G.verts.filter (fun x => x ≠ r ∧ ¬ G.ReachIn (b2off G r) s x) ∨ c = r := by
  intro y hy c hyc
  by_cases hcr : c = r
  · exact Or.inr hcr
  · left
    obtain ⟨hyv, hyr, hys⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨G.adj_mem' hyc, hcr, fun hc => hys ?_⟩
    exact Relation.ReflTransGen.tail hc ⟨G.adj_symm hyc, ⟨G.adj_mem' hyc, hcr⟩, ⟨hyv, hyr⟩⟩

/-- 往 `S` 里加一个邻点全在 `S` 中的点，不改变其他点的附着点。 -/
lemma b2_att_insert (G : PGraph V) {S : Finset V} {z u : V} (hz : ∀ y, G.adj z y → y ∈ S)
    (hu : u ≠ z) : G.att (insert z S) u = G.att S u := by
  refine (G.comp_att_eq_of_disjoint (Finset.subset_insert z S) ?_).2
  intro y hy hyc
  rcases Finset.mem_insert.1 hy with hyz | hyS
  · subst hyz
    obtain ⟨-, hr⟩ := G.mem_comp.1 hyc
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr hu
    exact (Finset.mem_sdiff.1 hwA).2 (hz w (G.adj_symm hw))
  · exact G.not_mem_comp_of_mem hyS hyc

lemma b2_infix_three {a b x y z : V} (h : [a, b] <:+: [x, y, z]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = z) := by
  obtain ⟨s, t, hst⟩ := h
  rcases s with _ | ⟨s0, _ | ⟨s1, s⟩⟩
  · simp at hst
    exact Or.inl ⟨hst.1, hst.2.1⟩
  · simp at hst
    exact Or.inr ⟨hst.2.1, hst.2.2.1⟩
  · have := congrArg List.length hst
    simp at this
    omega

/-- 路中间的点 `z` 的邻点只有两端时，`z` 之后只剩终点。 -/
lemma b2_tail_eq {G : PGraph V} {l₁ l₂ : List V} {x y z : V} (h : G.IsPathFT (l₁ ++ z :: l₂) x y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hnb : ∀ a, G.adj z a → a = x ∨ a = y) : l₂ = [y] := by
  have h2 := h.split.2
  cases l₂ with
  | nil =>
    exfalso
    have := h2.2.2
    simp at this
    exact hzy this
  | cons b t =>
    have hzb : G.adj z b := (List.isChain_cons_cons.1 h2.1.isChain).1
    have hb : G.IsPathFT (b :: t) b y :=
      ⟨h2.1.infix (List.suffix_cons z (b :: t)).isInfix (by simp), rfl,
        by rw [← h2.2.2, List.getLast?_cons_cons]⟩
    rcases hnb b hzb with hbx | hby
    · exfalso
      subst hbx
      have hhead := h.2.1
      cases l₁ with
      | nil =>
        simp at hhead
        exact hzx hhead
      | cons c l₁' =>
        simp at hhead
        subst hhead
        have hnd : (c :: (l₁' ++ z :: c :: t)).Nodup := h.1.nodup
        exact (List.nodup_cons.1 hnd).1 (by simp)
    · subst hby
      exact hb.eq_singleton

/-- 简单路经过一个只与两端相邻的中间点时，路就是这三点。 -/
lemma b2_eq_three {G : PGraph V} {l : List V} {x y z : V} (h : G.IsPathFT l x y) (hz : z ∈ l)
    (hzx : z ≠ x) (hzy : z ≠ y) (hnb : ∀ a, G.adj z a → a = x ∨ a = y) : l = [x, z, y] := by
  obtain ⟨l₁, l₂, rfl, -, -⟩ := h.exists_split hz
  have h2 := b2_tail_eq h hzx hzy hnb
  have hr : G.IsPathFT (l₂.reverse ++ z :: l₁.reverse) y x := by
    have := h.reverse
    simpa using this
  have h1 := b2_tail_eq hr hzy hzx (fun a ha => (hnb a ha).symm)
  have h1' : l₁ = [x] := by
    have := congrArg List.reverse h1
    simpa using this
  subst h2; subst h1'; rfl

lemma b2_usesEdge_mem {l : List V} {a b : V} (h : UsesEdge l a b) : a ∈ l ∧ b ∈ l := by
  rcases h with h | h
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩

/-! ## 盘上的事实 -/

lemma b2_seg_verts {n : ℕ} (D : PDisc V n) {i : Fin n} {x : V} (hx : x ∈ D.seg i) :
    x ∈ D.Γ.verts := by
  obtain ⟨-, k, rfl⟩ := hx
  exact D.Γ.adj_mem (D.Γ.adj_faceSeq (D.Γ.adj_symm (D.t_adj i)) k)

/-- 只经 `r` 挂着、不含端点的部分 `X` 中若有点在第 `i` 段露出，则 `r` 也在第 `i` 段露出。 -/
lemma b2_seg_root {n : ℕ} (D : PDisc V n) (i : Fin n) {X : Finset V} {r : V}
    (hX : ∀ y ∈ X, ∀ c, D.Γ.adj y c → c ∈ X ∨ c = r) (htX : ∀ j, D.t j ∉ X) {u : V}
    (huX : u ∈ X) (hu : u ∈ D.seg i) : r ∈ D.seg i := by
  obtain ⟨-, k, hk⟩ := hu
  have hex : ∃ k, D.Γ.faceSeq (D.t i) D.ω k ∈ X := ⟨k, by rw [hk]; exact huX⟩
  have hk0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk0
    exact htX i hk0
  obtain ⟨k1, hk1⟩ : ∃ k1, Nat.find hex = k1 + 1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : D.Γ.faceSeq (D.t i) D.ω k1 ∉ X := Nat.find_min hex (by omega)
  rw [hk1] at hk0
  have hadj := D.Γ.adj_faceSeq (D.Γ.adj_symm (D.t_adj i)) k1
  rcases hX _ hk0 _ (D.Γ.adj_symm hadj) with h | h
  · exact absurd h hprev
  · refine ⟨?_, k1, h⟩
    intro hrω
    rw [h, hrω] at hadj
    obtain ⟨j, hj⟩ := D.t_all _ hadj
    exact htX j (by rw [hj]; exact hk0)

/-! ## 2 连通的情形 -/

/-- 由一条从 `t 1` 到 `t 0`、不经 `ω` 的路给出的接线。 -/
noncomputable def b2Link (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (l : List V)
    (hl : D.Γ.IsPathFT l (D.t 1) (D.t 0)) (hω : D.ω ∉ l) : D.Linkage π where
  path i := if i = 0 then l.reverse else l
  isPath i := by
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl
    · rw [if_pos rfl, hπ]; exact hl.reverse
    · rw [if_neg (by decide), hπ1]; exact hl
  symm i := by
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl
    · rw [hπ, if_neg (by decide), if_pos rfl, List.reverse_reverse]
    · rw [hπ1, if_pos rfl, if_neg (by decide)]
  avoid i := by
    split_ifs
    · simpa using hω
    · exact hω
  disj i j h1 h2 := by
    exfalso
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl <;> rcases b2_fin2 j with rfl | rfl
    · exact h1 rfl
    · exact h2 hπ.symm
    · exact h2 hπ1.symm
    · exact h1 rfl

lemma b2Link_sel (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (l : List V)
    (hl : D.Γ.IsPathFT l (D.t 1) (D.t 0)) (hω : D.ω ∉ l) :
    (b2Link D hπ l hl hω).sel = l.toFinset := by
  ext x
  rw [Linkage.mem_sel]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.mem_toFinset]
    change x ∈ (if i = 0 then l.reverse else l) at hi
    split_ifs at hi
    · exact List.mem_reverse.1 hi
    · exact hi
  · intro hx
    refine ⟨1, ?_⟩
    change x ∈ (if (1 : Fin 2) = 0 then l.reverse else l)
    rw [if_neg (by decide)]
    exact List.mem_toFinset.1 hx

/-- 整图 2 连通时：两点都在路上。 -/
theorem b2_twoConn (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (h2 : D.Γ.TwoConnected)
    {u w : V} (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ u ∈ L.sel ∧ w ∈ L.sel := by
  have htω : ∀ j, D.t j ≠ D.ω := fun j => (D.Γ.adj_ne (D.t_adj j)).symm
  have hadj : D.Γ.adj (D.t 1) D.ω := D.Γ.adj_symm (D.t_adj 1)
  obtain ⟨n, hC⟩ := D.Γ.twoConnected_faceCycle h2 hadj
  have hn3 := hC.three_le
  have hc1 : D.Γ.faceSeq (D.t 1) D.ω 1 = D.ω := rfl
  have hc2 : D.Γ.faceSeq (D.t 1) D.ω 2 = D.t 0 := by
    show D.Γ.rot D.ω (D.t 1) = D.t 0
    rw [D.t_rot]
    congr 1
  -- 第 1 段上的点都在某条外边 `c_j c_{j+1}`（`2 ≤ j < n`）上
  have hidx : ∀ x ∈ D.seg 1, ∃ j, 2 ≤ j ∧ j < n ∧
      (x = D.Γ.faceSeq (D.t 1) D.ω j ∨ x = D.Γ.faceSeq (D.t 1) D.ω (j + 1)) := by
    intro x hx
    obtain ⟨hxω, hxf⟩ := hx
    obtain ⟨a, ha, rfl⟩ := (hC.onFace_iff x).1 hxf
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · refine ⟨n - 1, by omega, by omega, Or.inr ?_⟩
        rw [show n - 1 + 1 = n by omega, hC.seq_n]
      · exact absurd hc1 hxω
    · exact ⟨a, h, ha, Or.inl rfl⟩
  have hne : ∀ j, 2 ≤ j → j < n → D.Γ.faceSeq (D.t 1) D.ω j ≠ D.ω ∧
      D.Γ.faceSeq (D.t 1) D.ω (j + 1) ≠ D.ω := by
    intro j hj2 hjn
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← hc1] at e
      have := hC.seq_inj hjn (by omega) e
      omega
    · rcases Nat.lt_or_ge (j + 1) n with h | h
      · rw [← hc1] at e
        have := hC.seq_inj h (by omega) e
        omega
      · rw [show j + 1 = n by omega, hC.seq_n] at e
        exact htω 1 e
  obtain ⟨j1, hj1, hj1n, hju⟩ := hidx u hu
  obtain ⟨j2, hj2, hj2n, hjw⟩ := hidx w hw
  obtain ⟨l, hl, he1, he2, hlt, hlc⟩ := PGraph.thomasYu_2_6 D.Γ h2 hC (i := 2) (j := min j1 j2)
    (k := max j1 j2) (by norm_num) (le_min hj1 hj2) (min_le_max) (max_lt hj1n hj2n)
  rw [hc2] at hl
  have huse : ∀ j, (j = j1 ∨ j = j2) →
      UsesEdge l (D.Γ.faceSeq (D.t 1) D.ω j) (D.Γ.faceSeq (D.t 1) D.ω (j + 1)) := by
    rintro j (rfl | rfl)
    · rcases le_total j j2 with h | h
      · rw [min_eq_left h] at he1; exact he1
      · rw [max_eq_left h] at he2; exact he2
    · rcases le_total j1 j with h | h
      · rw [max_eq_right h] at he2; exact he2
      · rw [min_eq_right h] at he1; exact he1
  have hωnb : ∀ a, D.Γ.adj D.ω a → a = D.t 1 ∨ a = D.t 0 := by
    intro a ha
    obtain ⟨i, rfl⟩ := D.t_all a ha
    rcases b2_fin2 i with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hωl : D.ω ∉ l := by
    intro hωl
    have h3 := b2_eq_three hl hωl (htω 1).symm (htω 0).symm hωnb
    have hu1 := huse j1 (Or.inl rfl)
    rw [h3] at hu1
    obtain ⟨hn1, hn2⟩ := hne j1 hj1 hj1n
    rcases hu1 with h | h <;> rcases b2_infix_three h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hn2 e2
    · exact hn1 e1
    · exact hn1 e2
    · exact hn2 e1
  have hmem : ∀ x ∈ D.seg 1, ∀ j, 2 ≤ j → j < n → (j = j1 ∨ j = j2) →
      (x = D.Γ.faceSeq (D.t 1) D.ω j ∨ x = D.Γ.faceSeq (D.t 1) D.ω (j + 1)) → x ∈ l := by
    intro x _ j _ _ hj hx
    have := b2_usesEdge_mem (huse j hj)
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2
  let L : D.Linkage π := b2Link D hπ l hl hωl
  have hsel : L.sel = l.toFinset := b2Link_sel D hπ l hl hωl
  have hS : L.S = insert D.ω l.toFinset := by
    show insert D.ω L.sel = _
    rw [hsel]
  have hωS : ∀ y, D.Γ.adj D.ω y → y ∈ l.toFinset := by
    intro y hy
    rw [List.mem_toFinset]
    rcases hωnb y hy with rfl | rfl
    · exact hl.first_mem
    · exact hl.last_mem
  have hout : ∀ x, x ∈ D.Γ.verts \ L.S → x ≠ D.ω ∧ x ∈ D.Γ.verts \ l.toFinset := by
    intro x hx
    rw [hS] at hx
    obtain ⟨hxv, hxS⟩ := Finset.mem_sdiff.1 hx
    exact ⟨fun e => hxS (e ▸ Finset.mem_insert_self _ _),
      Finset.mem_sdiff.2 ⟨hxv, fun h => hxS (Finset.mem_insert_of_mem h)⟩⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · show D.Γ.IsTutte L.S
    intro x hx
    obtain ⟨hxω, hx'⟩ := hout x hx
    rw [hS, b2_att_insert D.Γ hωS hxω]
    exact hlt x hx'
  · show D.Γ.Controls L.S (D.seg 1)
    rw [D.Γ.controls_iff]
    intro x hxs hx
    obtain ⟨hxω, hx'⟩ := hout x hx
    rw [hS, b2_att_insert D.Γ hωS hxω]
    refine (D.Γ.controls_iff.1 hlc) x ?_ hx'
    obtain ⟨j, hj2, hjn, hxj⟩ := hidx x hxs
    rcases hxj with rfl | rfl
    · exact ⟨j, hj2, hjn.le, rfl⟩
    · exact ⟨j + 1, by omega, by omega, rfl⟩
  · rw [hsel, List.mem_toFinset]
    exact hmem u hu j1 hj1 hj1n (Or.inl rfl) hju
  · rw [hsel, List.mem_toFinset]
    exact hmem w hw j2 hj2 hj2n (Or.inr rfl) hjw

/-! ## 去掉悬挂部分 -/

/-- 指定点的要求：在路上，或所在遗漏分支至多一个附着点。 -/
def b2Mark {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (x : V) : Prop :=
  x ∈ L.sel ∨ (D.Γ.att L.S x).card ≤ 1

/-- 归纳一步：去掉只经 `r` 挂着、不含 `ω` 与端点的部分 `X`，在子盘上的结论搬回原盘。 -/
theorem b2_reduce (D : PDisc V 2) {π : Pairing 2} (X : Finset V) (r : V) (hXv : X ⊆ D.Γ.verts)
    (hXne : X.Nonempty) (hrX : r ∉ X) (hX : ∀ y ∈ X, ∀ c, D.Γ.adj y c → c ∈ X ∨ c = r)
    (hωX : D.ω ∉ X) (htX : ∀ j, D.t j ∉ X)
    (hcon : ∀ x ∈ D.Γ.verts, x ∉ X → x ≠ D.ω →
      ∃ i : Fin 2, D.Γ.ReachIn (b2off D.Γ D.ω) (D.t i) x)
    (h01 : D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1))
    (IH : ∀ D' : PDisc V 2, D'.Γ.verts.card < D.Γ.verts.card →
      D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) →
      ∀ u w, u ∈ D'.seg 1 → w ∈ D'.seg 1 →
        ∃ L : D'.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w)
    (u w : V) (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w := by
  have hW : D.Γ.verts \ X ⊆ D.Γ.verts := Finset.sdiff_subset
  have hωW : D.ω ∈ D.Γ.verts \ X := Finset.mem_sdiff.2 ⟨D.ω_mem, hωX⟩
  have htv : ∀ j, D.t j ∈ D.Γ.verts := fun j => D.Γ.adj_mem' (D.t_adj j)
  have htW : ∀ i : Fin 2, D.t i ∈ D.Γ.verts \ X ↔ (i : ℕ) < 2 :=
    fun i => ⟨fun _ => i.isLt, fun _ => Finset.mem_sdiff.2 ⟨htv i, htX i⟩⟩
  have hshort : ∀ a b, D.Γ.ReachIn (b2off D.Γ D.ω) a b → a ∉ X → b ∉ X →
      D.Γ.ReachIn {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω} a b :=
    fun a b h ha hb => b2_reach_avoid (B := {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω}) hX
      (fun y hy hyX => ⟨Finset.mem_sdiff.2 ⟨hy.1, hyX⟩, hy.2⟩) h ha hb
  have hcon' : ∀ x ∈ D.Γ.verts \ X, x ≠ D.ω → ∃ i : Fin 2, (i : ℕ) < 2 ∧
      D.Γ.ReachIn {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω} (D.t i) x := by
    intro x hx hxω
    obtain ⟨hxv, hxX⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨i, hi⟩ := hcon x hxv hxX hxω
    exact ⟨i, i.isLt, hshort _ _ hi (htX i) hxX⟩
  let D' : PDisc V 2 := D.sub (D.Γ.verts \ X) hW hωW (m := 2) (by norm_num) le_rfl htW
  have hI : D'.Γ.InducedIn D.Γ := D.sub_inducedIn (D.Γ.verts \ X) hW hωW (by norm_num) le_rfl htW
  have hcard : D'.Γ.verts.card < D.Γ.verts.card :=
    Finset.card_lt_card (Finset.sdiff_ssubset hXv hXne)
  have h01' : D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) :=
    hI.reachIn_of (hshort _ _ h01 (htX 0) (htX 1)) (fun z hz => hz.1)
  have hseg' : ∀ x ∈ D.Γ.verts \ X, x ∈ D.seg 1 → x ∈ D'.seg 1 := fun x hx hxs =>
    D.sub_seg_ge (D.Γ.verts \ X) hW hωW (by norm_num) le_rfl htW hcon' hx 1 (by decide) hxs
  have hrseg : ∀ x ∈ D.seg 1, x ∈ X → r ∈ D'.seg 1 := by
    intro x hxs hxX
    have hr := b2_seg_root D 1 hX htX hxX hxs
    exact hseg' r (Finset.mem_sdiff.2 ⟨b2_seg_verts D hr, hrX⟩) hr
  have hfseg : ∀ x ∈ D.seg 1, (if x ∈ X then r else x) ∈ D'.seg 1 := by
    intro x hxs
    split_ifs with hxX
    · exact hrseg x hxs hxX
    · exact hseg' x (Finset.mem_sdiff.2 ⟨b2_seg_verts D hxs, hxX⟩) hxs
  obtain ⟨L', hT', hC', hmu', hmw'⟩ := IH D' hcard h01' _ _ (hfseg u hu) (hfseg w hw)
  let L : D.Linkage π := L'.transfer rfl (fun i => rfl) hI
  have hS : L.S = L'.S := Linkage.transfer_S (D₂ := D) L' rfl (fun i => rfl) hI
  have hsel : L.sel = L'.sel := rfl
  have hHang : D.Γ.HangsOn ↑X (fun _ => r) := fun y hy =>
    ⟨hrX, fun y' hy' c hc => hX y' (D.Γ.reachIn_mem_of_mem hy' hy) c hc⟩
  have hHv : ∀ x ∈ D.Γ.verts, x ∈ D'.Γ.verts ↔ x ∉ (↑X : Set V) := by
    intro x hx
    show x ∈ D.Γ.verts \ X ↔ x ∉ (↑X : Set V)
    simp [hx]
  have hSX : ∀ s ∈ L'.S, s ∉ (↑X : Set V) := fun s hs =>
    (Finset.mem_sdiff.1 (show s ∈ D.Γ.verts \ X from L'.S_verts hs)).2
  have hmark : ∀ x ∈ D.Γ.verts, b2Mark L' (if x ∈ X then r else x) → b2Mark L x := by
    intro x hxv hx'
    unfold b2Mark at hx' ⊢
    rw [hS, hsel]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX] at hx'
      right
      rcases hHang.att_of_mem hSX (show x ∈ (↑X : Set V) from hxX) with h | h
      · exact (Finset.card_le_card h).trans (by simp)
      · have hrS : r ∉ L'.S := D.Γ.not_mem_of_mem_comp h
        have hrv : r ∈ D.Γ.verts := D.Γ.mem_verts_of_mem_comp h
        rw [← D.Γ.att_eq_of_mem h,
          hHang.att_eq hI hHv hSX (show r ∈ D'.Γ.verts from Finset.mem_sdiff.2 ⟨hrv, hrX⟩)]
        rcases hx' with h' | h'
        · exact absurd (Finset.mem_insert_of_mem h') hrS
        · exact h'
    · rw [if_neg hxX] at hx'
      rcases hx' with h' | h'
      · exact Or.inl h'
      · right
        rw [hHang.att_eq hI hHv hSX (show x ∈ D'.Γ.verts from Finset.mem_sdiff.2 ⟨hxv, hxX⟩)]
        exact h'
  refine ⟨L, ?_, ?_, hmark u (b2_seg_verts D hu) hmu', hmark w (b2_seg_verts D hw) hmw'⟩
  · show D.Γ.IsTutte L.S
    rw [hS]
    exact hHang.isTutte hI hHv hSX hT'
  · show D.Γ.Controls L.S (D.seg 1)
    rw [hS]
    refine hHang.controls hI hHv hSX hC' ?_ ?_
    · intro y hy hyX
      exact Or.inl (hseg' y (Finset.mem_sdiff.2 ⟨b2_seg_verts D hy, hyX⟩) hy)
    · intro y hy hyX
      exact Or.inl (hrseg y hy hyX)

/-! ## 归纳 -/

theorem b2_aux {π : Pairing 2} (hπ : π.π 0 = 1) : ∀ (N : ℕ) (D : PDisc V 2),
    D.Γ.verts.card ≤ N → D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1) →
    ∀ u w, u ∈ D.seg 1 → w ∈ D.seg 1 →
      ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w := by
  intro N
  induction N with
  | zero =>
    intro D hN
    exfalso
    have := Finset.card_pos.2 ⟨D.ω, D.ω_mem⟩
    omega
  | succ N ih =>
    intro D hN h01 u w hu hw
    have IH : ∀ D' : PDisc V 2, D'.Γ.verts.card < D.Γ.verts.card →
        D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) →
        ∀ u w, u ∈ D'.seg 1 → w ∈ D'.seg 1 →
          ∃ L : D'.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w :=
      fun D' hc => ih D' (by omega)
    have htv : ∀ j, D.t j ∈ D.Γ.verts := fun j => D.Γ.adj_mem' (D.t_adj j)
    have htω : ∀ j, D.t j ≠ D.ω := fun j => (D.Γ.adj_ne (D.t_adj j)).symm
    by_cases h2 : D.Γ.TwoConnected
    · obtain ⟨L, hT, hC, hu', hw'⟩ := b2_twoConn D hπ h2 hu hw
      exact ⟨L, hT, hC, Or.inl hu', Or.inl hw'⟩
    by_cases hconn : ∀ x ∈ D.Γ.verts, x ≠ D.ω → D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) x
    · -- 有割点 `z`
      have hcard3 : 3 ≤ D.Γ.verts.card := by
        have : 2 < D.Γ.verts.card := Finset.two_lt_card_iff.2 ⟨D.ω, D.t 0, D.t 1, D.ω_mem,
          htv 0, htv 1, (htω 0).symm, (htω 1).symm, fun h => absurd (D.t_inj h) (by decide)⟩
        omega
      have hreach0 : ∀ x ∈ D.Γ.verts, D.Γ.ReachIn ↑D.Γ.verts (D.t 0) x := by
        intro x hx
        by_cases hxω : x = D.ω
        · rw [hxω]
          exact D.Γ.reachIn_of_adj (D.Γ.adj_symm (D.t_adj 0)) (htv 0) D.ω_mem
        · exact D.Γ.reachIn_mono (fun y hy => hy.1) (hconn x hx hxω)
      have hconnected : D.Γ.Connected := fun a ha b hb =>
        D.Γ.reachIn_trans (D.Γ.reachIn_symm (hreach0 a ha)) (hreach0 b hb)
      have hcut : ¬ ∀ z ∈ D.Γ.verts, (D.Γ.deleteVerts {z}).Connected :=
        fun h => h2 ⟨hcard3, hconnected, h⟩
      push_neg at hcut
      obtain ⟨z, hzv, hz⟩ := hcut
      have hab : ∃ a b, a ∈ D.Γ.verts ∧ a ≠ z ∧ b ∈ D.Γ.verts ∧ b ≠ z ∧
          ¬ D.Γ.ReachIn (b2off D.Γ z) a b := by
        unfold PGraph.Connected at hz
        push_neg at hz
        obtain ⟨a, ha, b, hb, hab⟩ := hz
        have ha' := Finset.mem_sdiff.1 ha
        have hb' := Finset.mem_sdiff.1 hb
        refine ⟨a, b, ha'.1, by simpa using ha'.2, hb'.1, by simpa using hb'.2, fun hr => hab ?_⟩
        refine (D.Γ.inducedIn_deleteVerts {z}).reachIn_of (D.Γ.reachIn_mono ?_ hr) (fun y hy => hy)
        intro y hy
        exact Finset.mem_sdiff.2 ⟨hy.1, by simpa using hy.2⟩
      obtain ⟨a, b, hav, haz, hbv, hbz, hab⟩ := hab
      have hzω : z ≠ D.ω := by
        intro hzω
        rw [hzω] at hab
        exact hab (D.Γ.reachIn_trans (D.Γ.reachIn_symm (hconn a hav (hzω ▸ haz)))
          (hconn b hbv (hzω ▸ hbz)))
      have hωoff : D.ω ∈ b2off D.Γ z := ⟨D.ω_mem, hzω.symm⟩
      have hnotX : ∀ x ∈ D.Γ.verts, x ≠ z →
          x ∉ D.Γ.verts.filter (fun x => x ≠ z ∧ ¬ D.Γ.ReachIn (b2off D.Γ z) D.ω x) →
          D.Γ.ReachIn (b2off D.Γ z) D.ω x := by
        intro x hx hxz hxX
        by_contra hc
        exact hxX (Finset.mem_filter.2 ⟨hx, hxz, hc⟩)
      refine b2_reduce D (D.Γ.verts.filter (fun x => x ≠ z ∧ ¬ D.Γ.ReachIn (b2off D.Γ z) D.ω x))
        z (Finset.filter_subset _ _) ?_ ?_ (b2_hang D.Γ z D.ω) ?_ ?_ ?_ h01 IH u w hu hw
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have ha' := hnotX a hav haz (by rw [hne]; simp)
        have hb' := hnotX b hbv hbz (by rw [hne]; simp)
        exact hab (D.Γ.reachIn_trans (D.Γ.reachIn_symm ha') hb')
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro h
        exact (Finset.mem_filter.1 h).2.2 (D.Γ.reachIn_refl _ _)
      · intro j h
        obtain ⟨-, hjz, hjr⟩ := Finset.mem_filter.1 h
        exact hjr (D.Γ.reachIn_of_adj (D.t_adj j) hωoff ⟨htv j, hjz⟩)
      · intro x hx _ hxω
        exact ⟨0, hconn x hx hxω⟩
    · -- 有不与 `t 0` 相连的部分
      push_neg at hconn
      obtain ⟨x0, hx0v, hx0ω, hx0r⟩ := hconn
      refine b2_reduce D
        (D.Γ.verts.filter (fun x => x ≠ D.ω ∧ ¬ D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) x))
        D.ω (Finset.filter_subset _ _) ⟨x0, Finset.mem_filter.2 ⟨hx0v, hx0ω, hx0r⟩⟩ ?_
        (b2_hang D.Γ D.ω (D.t 0)) ?_ ?_ ?_ h01 IH u w hu hw
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro j h
        obtain ⟨-, -, hjr⟩ := Finset.mem_filter.1 h
        rcases b2_fin2 j with rfl | rfl
        · exact hjr (D.Γ.reachIn_refl _ _)
        · exact hjr h01
      · intro x hx hxX hxω
        refine ⟨0, ?_⟩
        by_contra hc
        exact hxX (Finset.mem_filter.2 ⟨hx, hxω, hc⟩)

/-- **两点版本**。 -/
theorem base2 (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (L0 : D.Linkage π) (u w : V)
    (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧
      (u ∈ L.sel ∨ (D.Γ.att L.S u).card ≤ 1) ∧ (w ∈ L.sel ∨ (D.Γ.att L.S w).card ≤ 1) := by
  have h01 : D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1) := by
    have hp := L0.isPath 0
    rw [hπ] at hp
    exact hp.reachIn (fun z hz => ⟨hp.mem_verts hz, fun e => L0.avoid 0 (e ▸ hz)⟩)
  exact b2_aux hπ _ D le_rfl h01 u w hu hw

end PDisc

end GNW
