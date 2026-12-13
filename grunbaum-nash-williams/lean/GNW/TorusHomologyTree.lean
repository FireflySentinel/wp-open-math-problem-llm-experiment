module

public import GNW.TorusHomologyBasic
public import GNW.TorusHomologyRadial
public import GNW.TorusHomologyWalk
public import GNW.TorusHomologyTreeBFS

@[expose] public section

/-!
# 环面地图的生成树与余树：`ℤ²` 坐标与一组对偶基

取原图的生成树 `T`，再在对偶图（`homDual`，顶点是面）中只用 `T` 以外的边取生成树 `T'`
（`T` 以外的边在对偶图中连通，由 `T` 上的闭链为零得到）。由 `V - E + F = 0`，剩下恰两条边
`x`、`y`（`CMap.TreeCotree`）。

* 坐标 `ω = (ωx, ωy)`：`ωz` 是 `z` 在对偶树中的基本圈的流量（`TreeCotree.coords`）。它在 `T` 上为零，
  `ωx x = 1`，`ωy x = 0`，`ωx y = 0`，`ωy y = 1`。
* 对偶基 `nx, ny`：`x`、`y` 在 `T` 中的基本圈（`TreeCotree.basis`）。
* 曲线：`x`、`y` 的对偶基本圈是对偶闭途径，`t.1` 个前者接 `t.2` 个后者给出曲线，它与任意链 `m`
  的交数为 `t.1 * (pairN m).1 + t.2 * (pairN m).2`（`TreeCotree.walkSurj`）。
* 类为零的闭链是面边界的整数组合（`TreeCotree.zeroClassBd`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

namespace TorusCoords

variable {M} (τ : M.TorusCoords)

/-- 每个非零目标 `t` 都有一条曲线，它与任意链 `m` 的交数为 `t.1 * (pairN m).1 + t.2 * (pairN m).2`。 -/
def WalkSurj : Prop :=
  ∀ t : ℤ × ℤ, t ≠ 0 → ∃ (n : ℕ) (S : M.VFCurve n), ∀ m : D → ℤ,
    S.crossingN (M.flowN m) = t.1 * (τ.pairN m).1 + t.2 * (τ.pairN m).2

/-- 类为零的闭链是面边界的整数组合：其流量为 `b (face d) - b (face (α d))`。 -/
def ZeroClassBd : Prop :=
  ∀ n : D → ℤ, M.BalancedN n → τ.pairN n = 0 →
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d))

end TorusCoords

/-- 树—余树分解：原图的生成树 `T`，对偶图中只用 `T` 以外的边的生成树 `T'`，剩下的两条边
`x`、`y`。 -/
structure TreeCotree where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  x : D
  y : D
  x_T : ¬ T.IsTreeDart x
  x_T' : ¬ T'.IsTreeDart x
  y_T : ¬ T.IsTreeDart y
  y_T' : ¬ T'.IsTreeDart y
  edge_ne : M.edge x ≠ M.edge y
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d ∨ d = x ∨ d = M.α x ∨ d = y ∨ d = M.α y

/-- 环面地图（半边非空）有树—余树分解。 -/
theorem exists_treeCotree (h : M.IsTorus) [Nonempty D] : Nonempty M.TreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  -- 原图的生成树
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [M.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := M.exists_bfsTree (fun _ => True) (M.vert d0) hreach
  -- 对偶图中不用树边的可达性
  have hreach' : ∀ v, Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (M.homDual.vert d0) v := by
    let R : M.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) v
    let b : M.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : M.BalancedN (fun d => b (M.face d)) := M.balancedN_face b
    have hsupp : ∀ d, M.flowN (fun d => b (M.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (M.face d) → R (M.face (M.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (M.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (M.face (M.α d)) → R (M.face d) := fun hR =>
        hR.tail ⟨M.α d, hT', rfl, by show M.face (M.α (M.α d)) = M.face d; rw [M.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (M.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (M.flowN_α _) hbal hsupp
    have hc : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := M.homDual.vert_surjective v
    have h0 : b (M.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := M.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) hreach'
  -- 计数
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d0⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d0⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 0 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := T.edges
  let E2 : Finset M.Edge := T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  obtain ⟨e1, e2, hne, hLeq⟩ := Finset.card_eq_two.1 hL
  obtain ⟨x, rfl⟩ := M.edge_surjective e1
  obtain ⟨y, rfl⟩ := M.edge_surjective e2
  have hx : M.edge x ∈ (E1 ∪ E2)ᶜ := by rw [hLeq]; simp
  have hy : M.edge y ∈ (E1 ∪ E2)ᶜ := by rw [hLeq]; simp
  simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx hy
  refine ⟨⟨M.vert d0, T, M.homDual.vert d0, T', x, y, fun h' => hx.1 ((hmem1 x).2 h'),
    fun h' => hx.2 ((hmem2 x).2 h'), fun h' => hy.1 ((hmem1 y).2 h'),
    fun h' => hy.2 ((hmem2 y).2 h'), hne, fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr (Or.inl h2)
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd
  · rcases (M.edge_eq_edge_iff_or x d).1 hd with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases (M.edge_eq_edge_iff_or y d).1 hd with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))

namespace TreeCotree

variable {M} (K : M.TreeCotree)

lemma dual_not_tree {d : D} (h : K.T'.IsTreeDart d) : ¬ K.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact K.T'.par_A u hu
  · exact fun h' => K.T'.par_A u hu ((K.T.isTreeDart_α).1 h')

lemma not_tree_α {d : D} (h : ¬ K.T.IsTreeDart d) : ¬ K.T.IsTreeDart (M.α d) :=
  fun h' => h ((K.T.isTreeDart_α).1 h')

lemma not_dual_α {d : D} (h : ¬ K.T'.IsTreeDart d) : ¬ K.T'.IsTreeDart (M.α d) :=
  fun h' => h ((K.T'.isTreeDart_α).1 h')

/-! ### 坐标 -/

/-- `z` 的对偶基本圈的流量。 -/
noncomputable def ωz (z : D) (d : D) : ℤ := M.flowN (K.T'.loop z) d

lemma ωz_α (z d : D) : K.ωz z (M.α d) = -K.ωz z d := M.flowN_α _ d

lemma ωz_face (z : D) (F : M.Face) :
    ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), K.ωz z d = 0 :=
  K.T'.loop_balanced z F

lemma ωz_tree (z : D) {d : D} (hd : K.T.IsTreeDart d) (hz : ¬ K.T.IsTreeDart z) :
    K.ωz z d = 0 := by
  have h1 : K.T'.loop z d = 0 :=
    K.T'.loop_eq_zero z (fun h => K.dual_not_tree h hd) (fun h => hz (h ▸ hd))
  have hd' : K.T.IsTreeDart (M.α d) := (K.T.isTreeDart_α).2 hd
  have h2 : K.T'.loop z (M.α d) = 0 :=
    K.T'.loop_eq_zero z (fun h => K.dual_not_tree h hd') (fun h => hz (h ▸ hd'))
  show K.T'.loop z d - K.T'.loop z (M.α d) = 0
  rw [h1, h2, sub_zero]

lemma ωz_self {z : D} (hz : ¬ K.T'.IsTreeDart z) : K.ωz z z = 1 := by
  have h2 : K.T'.loop z (M.α z) = 0 := K.T'.loop_eq_zero z (K.not_dual_α hz) (M.α_ne z)
  show K.T'.loop z z - K.T'.loop z (M.α z) = 1
  rw [K.T'.loop_self z hz, h2, sub_zero]

lemma ωz_other {z w : D} (hw : ¬ K.T'.IsTreeDart w) (hne : M.edge w ≠ M.edge z) :
    K.ωz z w = 0 := by
  have h1 : K.T'.loop z w = 0 := K.T'.loop_eq_zero z hw (fun h => hne (by rw [h]))
  have h2 : K.T'.loop z (M.α w) = 0 :=
    K.T'.loop_eq_zero z (K.not_dual_α hw) (fun h => hne (by rw [← h, M.edge_α]))
  show K.T'.loop z w - K.T'.loop z (M.α w) = 0
  rw [h1, h2, sub_zero]

/-- 坐标 `ω = (ωx, ωy)`。 -/
noncomputable def coords : M.TorusCoords where
  ω d := (K.ωz K.x d, K.ωz K.y d)
  ω_α d := by
    rw [K.ωz_α, K.ωz_α]
    rfl
  ω_face F := by
    ext
    · rw [Prod.fst_sum]; exact K.ωz_face K.x F
    · rw [Prod.snd_sum]; exact K.ωz_face K.y F

@[simp] lemma coords_ω (d : D) : K.coords.ω d = (K.ωz K.x d, K.ωz K.y d) := rfl

lemma coords_ω_tree {d : D} (hd : K.T.IsTreeDart d) : K.coords.ω d = 0 := by
  rw [coords_ω, K.ωz_tree K.x hd K.x_T, K.ωz_tree K.y hd K.y_T]
  rfl

lemma coords_ω_x : K.coords.ω K.x = (1, 0) := by
  rw [coords_ω, K.ωz_self K.x_T', K.ωz_other K.x_T' K.edge_ne]

lemma coords_ω_y : K.coords.ω K.y = (0, 1) := by
  rw [coords_ω, K.ωz_self K.y_T', K.ωz_other K.y_T' (Ne.symm K.edge_ne)]

lemma pairN_loop {z : D} (hz : ¬ K.T.IsTreeDart z) :
    K.coords.pairN (K.T.loop z) = K.coords.ω z := by
  unfold TorusCoords.pairN
  rw [Finset.sum_eq_single z]
  · rw [K.T.loop_self z hz, one_smul]
  · intro d _ hdz
    by_cases h0 : K.T.loop z d = 0
    · rw [h0, zero_smul]
    · rcases K.T.loop_supp z h0 with h | h
      · exact absurd h hdz
      · rw [K.coords_ω_tree h, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- 闭链与上闭链的配对只看在 `T` 外的值：`∑ loop z e * η e = η' z`，其中 `η'` 是 `η` 减去
沿 `T` 积分得到的上边缘。 -/
lemma sum_loop_mul {η : D → ℤ} (hηα : ∀ d, η (M.α d) = -η d) {z : D}
    (hz : ¬ K.T.IsTreeDart z) :
    ∑ e, K.T.loop z e * η e =
      η z - (K.T.pot η (M.head z) - K.T.pot η (M.vert z)) := by
  set a := K.T.pot η
  have h1 : ∑ e, K.T.loop z e * η e =
      ∑ e, K.T.loop z e * (η e - (a (M.head e) - a (M.vert e))) +
        ∑ e, K.T.loop z e * (a (M.head e) - a (M.vert e)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1, M.sum_mul_coboundary (K.T.loop_balanced z) a, add_zero, Finset.sum_eq_single z]
  · rw [K.T.loop_self z hz, one_mul]
  · intro e _ hez
    by_cases h0 : K.T.loop z e = 0
    · rw [h0, zero_mul]
    · rcases K.T.loop_supp z h0 with h | h
      · exact absurd h hez
      · rw [K.T.eq_coboundary_of_isTreeDart η hηα h, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h

/-- 对偶基。 -/
noncomputable def basis : K.coords.Basis where
  nx := K.T.loop K.x
  ny := K.T.loop K.y
  nx_bal := K.T.loop_balanced K.x
  ny_bal := K.T.loop_balanced K.y
  pair_x := by rw [K.pairN_loop K.x_T, K.coords_ω_x]
  pair_y := by rw [K.pairN_loop K.y_T, K.coords_ω_y]
  decomp η hη := by
    obtain ⟨hηα, hηF⟩ := hη
    set a := K.T.pot η with ha
    rw [K.sum_loop_mul hηα K.x_T, K.sum_loop_mul hηα K.y_T, ← ha]
    refine ⟨a, fun d => ?_⟩
    set c1 := η K.x - (a (M.head K.x) - a (M.vert K.x))
    set c2 := η K.y - (a (M.head K.y) - a (M.vert K.y))
    -- `ζ = η - δa - c1 ωx - c2 ωy` 只在对偶树上非零，故为零
    let ζ : D → ℤ := fun d =>
      η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d - c2 * K.ωz K.y d
    have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
      intro d
      show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) - c1 * K.ωz K.x (M.α d) -
        c2 * K.ωz K.y (M.α d) = -(η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d -
          c2 * K.ωz K.y d)
      have hh : M.head (M.α d) = M.vert d := by simp [head]
      rw [hηα, hh, K.ωz_α, K.ωz_α]
      show -η d - (a (M.vert d) - a (M.head d)) - c1 * -K.ωz K.x d - c2 * -K.ωz K.y d = _
      ring
    have hζsum : ∀ v : M.homDual.Vertex,
        ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
      intro v
      have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
      have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
          (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
      have e3 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), K.ωz K.x d = 0 :=
        K.ωz_face K.x v
      have e4 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), K.ωz K.y d = 0 :=
        K.ωz_face K.y v
      simp only [ζ]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2,
        ← Finset.mul_sum, ← Finset.mul_sum, e3, e4]
      ring
    have hζx : ζ K.x = 0 := by
      show η K.x - (a (M.head K.x) - a (M.vert K.x)) - c1 * K.ωz K.x K.x - c2 * K.ωz K.y K.x = 0
      rw [K.ωz_self K.x_T', K.ωz_other K.x_T' K.edge_ne]
      ring
    have hζy : ζ K.y = 0 := by
      show η K.y - (a (M.head K.y) - a (M.vert K.y)) - c1 * K.ωz K.x K.y - c2 * K.ωz K.y K.y = 0
      rw [K.ωz_self K.y_T', K.ωz_other K.y_T' (Ne.symm K.edge_ne)]
      ring
    have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
      intro d hd
      rcases K.cover d with h | h | rfl | rfl | rfl | rfl
      · exfalso
        apply hd
        show η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d - c2 * K.ωz K.y d = 0
        rw [K.T.eq_coboundary_of_isTreeDart η hηα h, K.ωz_tree K.x h K.x_T,
          K.ωz_tree K.y h K.y_T]
        ring
      · exact h
      · exact absurd hζx hd
      · exact absurd ((hζα K.x).trans (by rw [hζx, neg_zero])) hd
      · exact absurd hζy hd
      · exact absurd ((hζα K.y).trans (by rw [hζy, neg_zero])) hd
    have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
    have := congrFun hζ d
    simp only [ζ, Pi.zero_apply] at this
    simp only [coords_ω]
    linarith

/-! ### 曲线 -/

lemma mem_loopList_not_tree {z d : D} (hz : ¬ K.T.IsTreeDart z) (h : d ∈ K.T'.loopList z) :
    ¬ K.T.IsTreeDart d := by
  rcases K.T'.mem_loopList h with rfl | h'
  · exact hz
  · exact K.dual_not_tree h'

/-- `z` 的对偶基本圈途径上，反对称函数之和等于它与 `ωz` 的配对。 -/
lemma sum_loopList_flowN (z : D) (m : D → ℤ) :
    ((K.T'.loopList z).map (M.flowN m)).sum = ∑ d, m d * K.ωz z d := by
  rw [K.T'.sum_loopList z (M.flowN m) (fun d => M.flowN_α m d)]
  exact M.sum_mul_flowN_comm _ _

theorem walkSurj : K.coords.WalkSurj := by
  intro t ht
  let L := M.homDual.powList (K.T'.loopList K.x) t.1 ++ M.homDual.powList (K.T'.loopList K.y) t.2
  have hw : M.homDual.IsVWalk K.r' L K.r' :=
    ((K.T'.isVWalk_loopList K.x).powList t.1).append ((K.T'.isVWalk_loopList K.y).powList t.2)
  have hL : L ≠ [] := by
    by_cases h1 : t.1 = 0
    · have h2 : t.2 ≠ 0 := fun h2 => ht (Prod.ext h1 h2)
      simp only [L, ne_eq, List.append_eq_nil_iff, not_and_or]
      exact Or.inr (M.homDual.powList_ne_nil (K.T'.loopList_ne_nil _) h2)
    · simp only [L, ne_eq, List.append_eq_nil_iff, not_and_or]
      exact Or.inl (M.homDual.powList_ne_nil (K.T'.loopList_ne_nil _) h1)
  have hσ : ∀ d ∈ L, M.σ d ≠ d := by
    intro d hd
    apply K.T.sigma_ne_of_not_isTreeDart
    simp only [L, List.mem_append] at hd
    rcases hd with hd | hd
    · rcases M.homDual.mem_powList hd with h | ⟨e, he, rfl⟩
      · exact K.mem_loopList_not_tree K.x_T h
      · exact K.not_tree_α (K.mem_loopList_not_tree K.x_T he)
    · rcases M.homDual.mem_powList hd with h | ⟨e, he, rfl⟩
      · exact K.mem_loopList_not_tree K.y_T h
      · exact K.not_tree_α (K.mem_loopList_not_tree K.y_T he)
  obtain ⟨n, S, hS⟩ := M.exists_curve_of_dualWalk hL hw hσ
  refine ⟨n, S, fun m => ?_⟩
  rw [hS, List.map_append, List.sum_append,
    M.homDual.sum_powList _ _ (fun d => M.flowN_α m d),
    M.homDual.sum_powList _ _ (fun d => M.flowN_α m d),
    K.sum_loopList_flowN, K.sum_loopList_flowN, TorusCoords.pairN_fst, TorusCoords.pairN_snd]
  rfl

/-! ### 类为零的闭链 -/

theorem zeroClassBd : K.coords.ZeroClassBd := by
  intro n hn h0
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  -- `n` 与 `ωz` 的配对就是 `g z`
  have hgz : ∀ z, ¬ K.T'.IsTreeDart z → ∑ d, n d * K.ωz z d = g z := by
    intro z hz
    show ∑ d, n d * M.flowN (K.T'.loop z) d = g z
    rw [← M.sum_mul_flowN_comm]
    have h1 : ∑ d, K.T'.loop z d * M.flowN n d = ∑ d, K.T'.loop z d * g d +
        ∑ d, K.T'.loop z d * (p (M.homDual.head d) - p (M.homDual.vert d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [h1, M.homDual.sum_mul_coboundary (K.T'.loop_balanced z) p, add_zero,
      Finset.sum_eq_single z]
    · rw [K.T'.loop_self z hz, one_mul]
    · intro e _ hez
      by_cases h0 : K.T'.loop z e = 0
      · rw [h0, zero_mul]
      · rcases K.T'.loop_supp z h0 with h | h
        · exact absurd h hez
        · rw [hg_dual e h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h
  have hx0 : ∑ d, n d * K.ωz K.x d = 0 := by
    have := congrArg Prod.fst h0
    rw [TorusCoords.pairN_fst] at this
    simpa using this
  have hy0 : ∑ d, n d * K.ωz K.y d = 0 := by
    have := congrArg Prod.snd h0
    rw [TorusCoords.pairN_snd] at this
    simpa using this
  have hgx : g K.x = 0 := by rw [← hgz K.x K.x_T', hx0]
  have hgy : g K.y = 0 := by rw [← hgz K.y K.y_T', hy0]
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h | rfl | rfl | rfl | rfl
    · exact h
    · exact absurd (hg_dual d h) hd
    · exact absurd hgx hd
    · exact absurd (by rw [hgα, hgx, neg_zero]) hd
    · exact absurd hgy hd
    · exact absurd (by rw [hgα, hgy, neg_zero]) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith

end TreeCotree

/-- 环面地图（半边非空）有一组带对偶基的坐标，坐标的每个非零类都由曲线实现，且类为零的闭链是
面边界的整数组合。 -/
theorem exists_torusCoords_basis (h : M.IsTorus) [Nonempty D] :
    ∃ τ : M.TorusCoords, Nonempty τ.Basis ∧ τ.WalkSurj ∧ τ.ZeroClassBd := by
  obtain ⟨K⟩ := M.exists_treeCotree h
  exact ⟨K.coords, ⟨K.basis⟩, K.walkSurj, K.zeroClassBd⟩

end CMap

end GNW
