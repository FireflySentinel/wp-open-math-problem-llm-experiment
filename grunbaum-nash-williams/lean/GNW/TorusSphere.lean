module

public import GNW.TorusHomologyTreeBFS
public import GNW.DiscBasic

@[expose] public section

/-!
# 球面地图上的整系数面势

约定（与普覆面高相同）：链 `n : D → ℤ` 的面势是 `h : M.Face → ℤ`，满足
`h (cornerFace (σ d)) = h (cornerFace d) + flowN n (σ d)`，即在顶点处从角 `d` 转过半边 `σ d`
到角 `σ d` 时，面势增加 `σ d` 上的净流（出减入）。等价写法（`facePot_iff`）：
`h (face (α e)) = h (face e) + flowN n e`。

* `CMap.exists_facePot_of_sphere`：球面地图上每个闭链（`BalancedN`）都有面势。证明用原图生成树
  与对偶图中只用树外边的生成树：球面上 `V - E + F = 2`，两棵树分完全部边。
* `CMap.facePot_unique`：连通地图上同一链的两个面势只差一个常数。
* 盘（`Disc`）：`Disc.closeChain n c = n + ∑ i, c i • [tDart i]` 在 `ω` 的第 `i` 条边
  （从 `ω` 指向端点 `t i`）上补流 `c i`。若 `n` 在 `ω` 与端点以外处处平衡、在 `t i` 处净流（出减入）
  为 `c i`、在 `ω` 处平衡、且 `∑ c i = 0`，则补流后平衡（`Disc.balancedN_closeChain`），从而有面势
  （`Disc.exists_facePot_closeChain`）；其在相邻的 `ω` 处角上的值满足
  `h (cornerFace (tDart i)) = h (cornerFace (tDart (i - 1))) + c i + flowN n (tDart i)`，
  `n` 不碰 `ω` 时就是 `+ c i`（`Disc.exists_facePot_disc`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

/-! ## 面势的两种写法与唯一性 -/

variable {M} in
/-- 面势的两种写法：按角转动，或按半边两侧。 -/
lemma facePot_iff (hf : M.Face → ℤ) (f : D → ℤ) :
    (∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + f (M.σ d)) ↔
      ∀ e, hf (M.face (M.α e)) = hf (M.face e) + f e := by
  constructor
  · intro H e
    have := H (M.σ.symm e)
    rw [Equiv.apply_symm_apply, M.cornerFace_eq e] at this
    have h2 : M.cornerFace (M.σ.symm e) = M.face e := by
      unfold cornerFace; rw [Equiv.apply_symm_apply]
    rwa [h2] at this
  · intro H d
    rw [M.cornerFace_eq (M.σ d), H (M.σ d)]
    rfl

/-- 连通地图上，同一个按半边给值的 `f` 的两个面势只差一个常数。 -/
theorem facePot_unique (hc : M.Connected) {f : D → ℤ} {h₁ h₂ : M.Face → ℤ}
    (H₁ : ∀ d, h₁ (M.cornerFace (M.σ d)) = h₁ (M.cornerFace d) + f (M.σ d))
    (H₂ : ∀ d, h₂ (M.cornerFace (M.σ d)) = h₂ (M.cornerFace d) + f (M.σ d)) :
    ∃ c : ℤ, ∀ F, h₁ F = h₂ F + c := by
  rw [facePot_iff] at H₁ H₂
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    refine ⟨h₁ (M.face d0) - h₂ (M.face d0), fun F => ?_⟩
    obtain ⟨e, rfl⟩ := M.face_surjective F
    have key : ∀ x, h₁ (M.face (M.α x)) - h₂ (M.face (M.α x)) = h₁ (M.face x) - h₂ (M.face x) :=
      fun x => by rw [H₁, H₂]; ring
    have key2 : ∀ x, h₁ (M.face (M.σ x)) - h₂ (M.face (M.σ x)) =
        h₁ (M.face x) - h₂ (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ, key]
    have : h₁ (M.face e) - h₂ (M.face e) = h₁ (M.face d0) - h₂ (M.face d0) := by
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [key2]; exact ih
        · rw [key]; exact ih
    linarith
  · refine ⟨0, fun F => ?_⟩
    obtain ⟨e, -⟩ := M.face_surjective F
    exact absurd ⟨e⟩ hD

/-! ## 链的边界的线性 -/

lemma chainBd_smul (k : ℤ) (m : D → ℤ) (v : M.Vertex) :
    M.chainBd (k • m) v = k * M.chainBd m v := by
  simp only [chainBd, flowN, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]

lemma chainBd_sum_smul_single {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → D)
    (v : M.Vertex) :
    M.chainBd (∑ i ∈ s, c i • Pi.single (e i) 1) v =
      ∑ i ∈ s, c i * ((if M.vert (e i) = v then 1 else 0) - (if M.head (e i) = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, M.chainBd_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.chainBd_add, M.chainBd_smul,
      M.chainBd_single, ih]

/-- 有向半边集 `F` 的示性链在顶点 `v` 处的边界：以 `v` 为尾的个数减以 `v` 为头的个数。 -/
lemma chainBd_ind (F : Finset D) (v : M.Vertex) :
    M.chainBd (ind F) v =
      ((F.filter fun d => M.vert d = v).card : ℤ) - (F.filter fun d => M.head d = v).card := by
  have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F d =
      ((F.filter fun d => M.vert d = v).card : ℤ) := by
    rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
  have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F (M.α d) =
      ((F.filter fun d => M.head d = v).card : ℤ) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp M.α]
    simp only [M.α_α']
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.head d = v
      · have : M.vert (M.α d) = v := h
        simp [this, h, hd, ind]
      · have : M.vert (M.α d) ≠ v := h
        simp [this, h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert (M.α d) = v <;> simp [h, hd, ind]
  simp only [chainBd, flowN, Finset.sum_sub_distrib, e1, e2]

/-! ## 原图生成树与对偶树 -/

/-- 原图的生成树 `T` 与对偶图中只用 `T` 以外的边的生成树 `T'`。 -/
structure TreePair where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'

/-- 连通地图（半边非空）有原图生成树与对偶树。 -/
theorem exists_treePair (hc : M.Connected) [Nonempty D] : Nonempty M.TreePair := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction hc d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [M.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := M.exists_bfsTree (fun _ => True) (M.vert d0) hreach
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
    have hcb : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hcb]; exact ih
        · rw [hcb]; exact ih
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
  exact ⟨⟨_, T, _, T'⟩⟩

/-- 球面地图的半边非空（空地图的 Euler 数为 0）。 -/
lemma nonempty_of_isSphere (hs : M.IsSphere) : Nonempty D := by
  by_contra hD
  rw [not_nonempty_iff] at hD
  have hV : IsEmpty M.Vertex :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.vert_surjective v; exact hD.false d⟩
  have hE : IsEmpty M.Edge :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.edge_surjective v; exact hD.false d⟩
  have hF : IsEmpty M.Face :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.face_surjective v; exact hD.false d⟩
  have := hs.2
  simp [euler, numV, numE, numF, Nat.card_of_isEmpty] at this

namespace TreePair

variable {M} (P : M.TreePair)

lemma dual_not_tree {d : D} (h : P.T'.IsTreeDart d) : ¬ P.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact P.T'.par_A u hu
  · exact fun h' => P.T'.par_A u hu ((P.T.isTreeDart_α).1 h')

/-- 球面地图上两棵树分完全部边：每个半边在原图生成树或对偶树上。 -/
theorem cover_of_sphere (hs : M.IsSphere) (d : D) : P.T.IsTreeDart d ∨ P.T'.IsTreeDart d := by
  classical
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 2 := by
    have := hs.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := P.T.edges
  let E2 : Finset M.Edge := P.T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ P.T.IsTreeDart d := P.T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ P.T'.IsTreeDart d := P.T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact P.dual_not_tree ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := P.T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := P.T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [Finset.card_eq_zero] at hL
  rw [hL] at hd
  simp at hd

end TreePair

/-! ## 球面上的面势 -/

/-- **球面地图上的面势**：每个闭链 `n` 都有整数面势 `h`：在顶点处从角 `d` 转到角 `σ d` 时，
`h` 增加半边 `σ d` 上的净流 `flowN n (σ d)`。 -/
theorem exists_facePot_of_sphere (hs : M.IsSphere) {n : D → ℤ} (hn : M.BalancedN n) :
    ∃ hf : M.Face → ℤ, ∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + M.flowN n (M.σ d) := by
  classical
  haveI := M.nonempty_of_isSphere hs
  obtain ⟨P⟩ := M.exists_treePair hs.1
  have hcov := P.cover_of_sphere hs
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := P.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d => M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, P.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [P.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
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
  have hgsupp : ∀ d, g d ≠ 0 → P.T.IsTreeDart d := fun d hd =>
    (hcov d).resolve_right (fun h => hd (hg_dual d h))
  have hg := P.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨p, (facePot_iff p _).2 fun e => ?_⟩
  have := congrFun hg e
  simp only [g, Pi.zero_apply] at this
  show p (M.homDual.head e) = p (M.homDual.vert e) + M.flowN n e
  linarith

end CMap

/-! ## 盘上的面势 -/

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

private lemma vert_σpow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩)

private lemma vert_tDart' (i : Fin K.n) : M.vert (K.tDart i) = K.ω := vert_σpow _ _

private lemma t_ne_ω' (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart' K i)

private lemma tDart_inj' {i j : Fin K.n} (h : K.tDart i = K.tDart j) : i = j :=
  K.term_inj i j (congrArg M.head h)

private lemma σpow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  classical
  set S := Finset.univ.filter (fun d => M.vert d = M.vert K.x0) with hSdef
  have hS : S.card = K.n := K.deg_ω
  have himg : Finset.univ.image K.tDart = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨i, rfl⟩ := hd
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact vert_tDart' K i
    · rw [hS, Finset.card_image_of_injective _ (fun i j h => tDart_inj' K h), Finset.card_univ,
        Fintype.card_fin]
  have hmem : (M.σ ^ K.n) K.x0 ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact vert_σpow _ _
  rw [← himg] at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  have hlt := i.isLt
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by
      show (M.σ ^ (i : ℕ)) K.x0 = K.x0
      rw [h0, pow_zero, Perm.one_apply]
    rw [← hi, this]
  · exfalso
    have key : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
      apply (M.σ ^ (i : ℕ)).injective
      rw [← Perm.mul_apply, ← pow_add, show (i : ℕ) + (K.n - i) = K.n by omega]
      exact hi.symm
    have := tDart_inj' K (i := ⟨K.n - i, by omega⟩) (j := ⟨0, by omega⟩) (by
      show (M.σ ^ (K.n - i)) K.x0 = (M.σ ^ 0) K.x0
      rw [key, pow_zero, Perm.one_apply])
    have := congrArg Fin.val this
    simp only at this
    omega

private lemma σpow_mod (a : ℕ) : (M.σ ^ a) K.x0 = (M.σ ^ (a % K.n)) K.x0 := by
  have hq : ∀ q : ℕ, (M.σ ^ (K.n * q)) K.x0 = K.x0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, σpow_n K, ih]
  conv_lhs => rw [← Nat.mod_add_div a K.n]
  rw [pow_add, Perm.mul_apply, hq]

/-- 在 `ω` 的各条边上补流：第 `i` 条边（半边 `tDart i`，从 `ω` 指向端点 `t i`）上补流 `c i`。 -/
def closeChain (n : D → ℤ) (c : Fin K.n → ℤ) : D → ℤ :=
  n + ∑ i, c i • Pi.single (K.tDart i) 1

lemma closeChain_apply (n : D → ℤ) (c : Fin K.n → ℤ) (d : D) :
    K.closeChain n c d = n d + ∑ i, c i * (if d = K.tDart i then 1 else 0) := by
  simp only [closeChain, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]

private lemma corr_tDart (c : Fin K.n → ℤ) (j : Fin K.n) :
    ∑ i, c i * (if K.tDart j = K.tDart i then (1 : ℤ) else 0) = c j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg (fun h => hij (tDart_inj' K h).symm), mul_zero]
  · simp

private lemma corr_off (c : Fin K.n → ℤ) {d : D} (hd : M.vert d ≠ K.ω) :
    ∑ i, c i * (if d = K.tDart i then (1 : ℤ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (fun h => hd (by rw [h]; exact vert_tDart' K i)), mul_zero]

lemma chainBd_closeChain (n : D → ℤ) (c : Fin K.n → ℤ) (v : M.Vertex) :
    M.chainBd (K.closeChain n c) v =
      M.chainBd n v + ∑ i, c i * ((if K.ω = v then 1 else 0) - (if K.t i = v then 1 else 0)) := by
  unfold closeChain
  rw [M.chainBd_add, M.chainBd_sum_smul_single]
  simp only [vert_tDart' K]
  rfl

/-- 补流以后的链是闭链。 -/
theorem balancedN_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) : M.BalancedN (K.closeChain n c) := by
  intro v
  show M.chainBd (K.closeChain n c) v = 0
  rw [K.chainBd_closeChain]
  by_cases hvω : v = K.ω
  · subst hvω
    rw [hω, zero_add]
    have : ∀ i, c i * ((if K.ω = K.ω then (1 : ℤ) else 0) - (if K.t i = K.ω then 1 else 0)) =
        c i := fun i => by rw [if_pos rfl, if_neg (t_ne_ω' K i)]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), hsum]
  · by_cases hvt : ∃ j, v = K.t j
    · obtain ⟨j, rfl⟩ := hvt
      rw [hterm, Finset.sum_eq_single j]
      · rw [if_neg (fun h => hvω h.symm), if_pos rfl]
        ring
      · intro i _ hij
        rw [if_neg (fun h => hvω h.symm),
          if_neg (show ¬ K.t i = K.t j from fun h => hij (K.term_inj i j h))]
        ring
      · simp
    · have hvt' : ∀ i, v ≠ K.t i := fun i h => hvt ⟨i, h⟩
      rw [hbal v hvω hvt', zero_add]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h => hvω h.symm), if_neg (fun h => hvt' i h.symm)]
      ring

/-- 前一个端点的编号 `(i + n - 1) % n`。 -/
abbrev prevIdx (i : Fin K.n) : Fin K.n :=
  ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private lemma σ_tDart_prevIdx (i : Fin K.n) : M.σ (K.tDart (K.prevIdx i)) = K.tDart i := by
  have hlt := i.isLt
  show M.σ ((M.σ ^ (((i : ℕ) + K.n - 1) % K.n)) K.x0) = (M.σ ^ (i : ℕ)) K.x0
  rw [← Perm.mul_apply, ← pow_succ', σpow_mod K (((i : ℕ) + K.n - 1) % K.n + 1), Nat.mod_add_mod,
    show (i : ℕ) + K.n - 1 + 1 = i + K.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- **盘上的面势**：`n` 在 `ω` 与端点以外处处平衡，在端点 `t i` 处净流（出减入）为 `c i`，在 `ω`
处平衡，且 `∑ c i = 0`。则补流后的链 `closeChain n c` 有面势 `h`；在盘图的半边上 `h` 只看 `n`；
`ω` 处相邻两个角上的值相差 `c i + flowN n (tDart i)`，其中 `cornerFace (tDart i)` 是端点 `t i` 与
`t (i + 1)` 之间的角所在的面（`TorusLevel` 里的 `K.gap i`），`prevIdx i` 是前一个端点。 -/
theorem exists_facePot_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN (K.closeChain n c) (M.σ d)) ∧
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i + M.flowN n (K.tDart i)) := by
  obtain ⟨h, hh⟩ := M.exists_facePot_of_sphere K.sphere
    (K.balancedN_closeChain n c hbal hterm hω hsum)
  refine ⟨h, hh, fun d hd hd' => ?_, fun i => ?_⟩
  · rw [hh d]
    congr 1
    have hv : M.vert (M.σ d) ≠ K.ω := by rw [M.vert_σ]; exact hd
    have hv' : M.vert (M.α (M.σ d)) ≠ K.ω := hd'
    simp only [CMap.flowN, K.closeChain_apply, corr_off K c hv, corr_off K c hv']
    ring
  · have := hh (K.tDart (K.prevIdx i))
    rw [σ_tDart_prevIdx K i] at this
    rw [this]
    have hv' : M.vert (M.α (K.tDart i)) ≠ K.ω := t_ne_ω' K i
    simp only [CMap.flowN, K.closeChain_apply, corr_tDart K c i, corr_off K c hv']
    ring

/-- 同上，`n` 在 `ω` 处的半边上没有流时：`ω` 处相邻两个角上的面势恰相差 `c i`。 -/
theorem exists_facePot_disc (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i)
    (havoid : ∀ d, M.vert d = K.ω → M.flowN n d = 0) (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i) := by
  have hω : M.chainBd n K.ω = 0 :=
    Finset.sum_eq_zero fun d hd => havoid d (Finset.mem_filter.1 hd).2
  obtain ⟨h, -, h2, h3⟩ := K.exists_facePot_closeChain n c hbal hterm hω hsum
  refine ⟨h, h2, fun i => ?_⟩
  rw [h3 i, havoid _ (vert_tDart' K i), add_zero]

end Disc

end GNW
