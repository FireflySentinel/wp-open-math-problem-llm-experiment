module

public import GNW.TorusLevel
public import GNW.TorusHamilton
public import GNW.DiscLemma2Defs

@[expose] public section

/-!
# 盘内的生成接线粘回成 Hamilton 圈（PROOF.md 4.1 的最后一步）

盘 `K` 的顶点经 `p` 投影到图 `G` 的顶点（同一个原顶点的几个副本都在盘边上，是端点）。
盘内的生成接线 `F`（配对 `P`）投影成 `G` 的生成子图 `H`。若

* 盘内半边投影成 `G` 的边，且同一对投影端点只来自一条盘内半边；
* 每个原顶点都有盘内副本；两个不同副本都是端点；
* 每个被端点投影到的原顶点恰有两个非不动的副本端点；
* 端点在“配对”与“同一原顶点”两种关系下连通，

则 `H` 每点恰有两个邻点且连通，于是 `G` 有 Hamilton 圈。
-/

open Equiv Function

namespace GNW

namespace Disc

open SimpleGraph

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- **粘回**：盘内的生成接线投影成 `G` 的 Hamilton 圈。 -/
theorem isHamiltonian_of_glue {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : M.Vertex → V) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hspan : K.Spans F)
    (hedge : ∀ d, K.IsDiscDart d → G.Adj (p (M.vert d)) (p (M.head d)))
    (hinj : ∀ d d', K.IsDiscDart d → K.IsDiscDart d' → p (M.vert d) = p (M.vert d') →
      p (M.head d) = p (M.head d') → d = d')
    (hsurj : ∀ x : V, ∃ v, v ≠ K.ω ∧ p v = x)
    (hint : ∀ v w, v ≠ K.ω → w ≠ K.ω → v ≠ w → p v = p w → ∃ i, v = K.t i)
    (hdeg : ∀ i : Fin K.n,
      (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i) ∧ P.π j ≠ j).card = 2)
    (hconn : ∀ i j : Fin K.n,
      Relation.ReflTransGen (fun a b : Fin K.n => P.π a = b ∨ p (K.t a) = p (K.t b)) i j) :
    G.IsHamiltonian := by
  classical
  -- `F` 中的半边是盘内半边
  have hdisc : ∀ d ∈ F, K.IsDiscDart d := fun d hd =>
    ⟨hF.avoid d hd, hF.avoid (M.α d) (hF.α_mem d hd)⟩
  set rel : V → V → Prop := fun x y => ∃ d ∈ F, p (M.vert d) = x ∧ p (M.head d) = y with hrel
  set H : SimpleGraph V := SimpleGraph.fromRel rel with hH
  have hrel_symm : ∀ x y, rel x y → rel y x := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    exact ⟨M.α d, hF.α_mem d hd, rfl, by simp [CMap.head]⟩
  have hrel_ne : ∀ x y, rel x y → x ≠ y := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    exact (hedge d (hdisc d hd)).ne
  have hadj : ∀ x y, H.Adj x y ↔ rel x y := by
    intro x y
    rw [hH, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact hrel_symm _ _ h
    · intro h
      exact ⟨hrel_ne _ _ h, Or.inl h⟩
  have hHG : H ≤ G := by
    intro x y h
    obtain ⟨d, hd, rfl, rfl⟩ := (hadj x y).1 h
    exact hedge d (hdisc d hd)
  -- 每个原顶点处 `F` 的半边恰有两条
  have hdeg_ω : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.degIn F v = 2 := by
    intro v hv hvt
    have hsel := hspan v hv
    have h0 : M.degIn F v ≠ 0 := by
      rcases hsel with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h1 := hF.deg_ne_one v hvt
    have h2 := hF.deg_le v
    omega
  have hcard2 : ∀ x : V, (F.filter fun d => p (M.vert d) = x).card = 2 := by
    intro x
    obtain ⟨v₀, hv₀, rfl⟩ := hsurj x
    by_cases ht : ∃ i, v₀ = K.t i
    · obtain ⟨i, rfl⟩ := ht
      have hsplit : (F.filter fun d => p (M.vert d) = p (K.t i)) =
          (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i)).biUnion
            fun j => F.filter fun d => M.vert d = K.t j := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hd, hpd⟩
          have hvd : M.vert d ≠ K.ω := hF.avoid d hd
          by_cases heq : M.vert d = K.t i
          · exact ⟨i, rfl, hd, heq⟩
          · obtain ⟨j, hj⟩ := hint (M.vert d) (K.t i) hvd (K.t_ne_ω i) heq hpd
            exact ⟨j, by rw [← hj]; exact hpd, hd, hj⟩
        · rintro ⟨j, hj, hd, hvd⟩
          exact ⟨hd, by rw [hvd]; exact hj⟩
      rw [hsplit, Finset.card_biUnion]
      · have : ∀ j ∈ (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i)),
            (F.filter fun d => M.vert d = K.t j).card = if P.π j = j then 0 else 1 := by
          intro j _
          have := hF.deg_t j
          rw [CMap.degIn_eq_card] at this
          exact this
        rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter]
        rw [← hdeg i]
      · intro j _ j' _ hjj'
        rw [Function.onFun, Finset.disjoint_left]
        intro d hd hd'
        rw [Finset.mem_filter] at hd hd'
        exact hjj' (K.t_injective (hd.2.symm.trans hd'.2))
    · simp only [not_exists] at ht
      have hsame : (F.filter fun d => p (M.vert d) = p v₀) = F.filter fun d => M.vert d = v₀ := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd, hpd⟩
          refine ⟨hd, ?_⟩
          by_contra hne
          obtain ⟨i, hi⟩ := hint v₀ (M.vert d) hv₀ (hF.avoid d hd) (Ne.symm hne) hpd.symm
          exact ht i hi
        · rintro ⟨hd, rfl⟩
          exact ⟨hd, rfl⟩
      rw [hsame]
      exact hdeg_ω v₀ hv₀ ht
  have h2 : ∀ x, (H.neighborSet x).ncard = 2 := by
    intro x
    have hset : H.neighborSet x =
        (((F.filter fun d => p (M.vert d) = x).image fun d => p (M.head d) : Finset V) : Set V) := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, hadj]
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        exact ⟨d, ⟨hd, h1⟩, h2⟩
      · rintro ⟨d, ⟨hd, h1⟩, h2⟩
        exact ⟨d, hd, h1, h2⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, hcard2]
    intro d hd d' hd' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd hd'
    exact hinj d d' (hdisc d hd.1) (hdisc d' hd'.1) (hd.2.trans hd'.2.symm) heq
  -- 连通
  have hreachF : ∀ u w, M.FReach F u w → H.Reachable (p u) (p w) := by
    intro u w h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := hst
      exact ih.trans ((hadj _ _).2 ⟨d, hd, rfl, rfl⟩).reachable
  have hreachT : ∀ i j : Fin K.n, H.Reachable (p (K.t i)) (p (K.t j)) := by
    intro i j
    induction hconn i j with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      rename_i b c _
      rcases hst with h | h
      · rw [← h]; exact ih.trans (hreachF _ _ (hF.conn b))
      · rw [← h]; exact ih
  have i0 : Fin K.n := ⟨0, K.n_pos⟩
  have hbase : ∀ x, H.Reachable x (p (K.t i0)) := by
    intro x
    obtain ⟨v₀, hv₀, rfl⟩ := hsurj x
    rcases hspan v₀ hv₀ with h | ⟨i, rfl⟩
    · obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 h
      rw [Finset.mem_filter] at hd
      obtain ⟨i, hi⟩ := hF.noCycle d hd.1
      rw [hd.2] at hi
      exact (hreachF _ _ hi).trans (hreachT i i0)
    · exact hreachT i i0
  have hconnH : H.Connected := by
    have : Nonempty V := ⟨p (K.t i0)⟩
    exact SimpleGraph.Connected.mk fun x y => (hbase x).trans (hbase y).symm
  exact isHamiltonian_of_twoRegular G H hHG h2 hconnH

end Disc

end GNW

namespace GNW

/-- **折返后端点连通**（组合部分）。端点按平行列编号，`P'` 把第 `s` 到第 `e` 对改成折返；`π` 是端点的
投影。若段内每一对 `q_i`、`p_i` 都能只用段外的配对与同投影连起来，并且每个端点都能这样连到某个段内
的 `p_i`，则在 `P'` 与同投影下全部端点连通。 -/
theorem stripFold_conn {β : Type*} {Kk e1 e2 s e n : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hn : n = 2 * Kk + e1 + e2) (P' : Pairing n)
    (hP' : ∀ j : Fin n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j) (π : Fin n → β)
    (H1 : ∀ (i : ℕ) (hi1 : i - 1 < n) (hi2 : 2 * Kk + e1 - i < n), s ≤ i → i ≤ e →
      Relation.ReflTransGen (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b)
        ⟨2 * Kk + e1 - i, hi2⟩ ⟨i - 1, hi1⟩)
    (H2 : ∀ a : Fin n, ∃ (i : ℕ) (hi1 : i - 1 < n), s ≤ i ∧ i ≤ e ∧
      Relation.ReflTransGen (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b)
        a ⟨i - 1, hi1⟩) :
    ∀ a b : Fin n, Relation.ReflTransGen (fun a b : Fin n => P'.π a = b ∨ π a = π b) a b := by
  set R : Fin n → Fin n → Prop := fun a b => P'.π a = b ∨ π a = π b with hR
  have hRsymm : ∀ a b, R a b → R b a := by
    rintro a b (h | h)
    · left; rw [← h, P'.invol]
    · right; exact h.symm
  have hsymm : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hRsymm _ _ hbc) ih
  have hout : ∀ a b, Relation.ReflTransGen
      (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b) a b →
      Relation.ReflTransGen R a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ?_
      rcases hbc with ⟨-, h⟩ | h
      · exact Or.inl h
      · exact Or.inr h
  have hlt : ∀ i, 1 ≤ i → i ≤ Kk → i - 1 < n := fun i h1 h2 => by omega
  have hlt' : ∀ i, 1 ≤ i → i ≤ Kk → 2 * Kk + e1 - i < n := fun i h1 h2 => by omega
  set p : ℕ → Fin n := fun i => if h : i - 1 < n then ⟨i - 1, h⟩ else ⟨0, by omega⟩ with hp
  have hpi : ∀ i (h : i - 1 < n), p i = ⟨i - 1, h⟩ := fun i h => by simp [hp, h]
  -- 段内各 `p_i` 都连到 `p_s`
  have hblock : ∀ i, s ≤ i → i ≤ e → Relation.ReflTransGen R (p i) (p s) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro his hie
      by_cases h0 : i = s
      · subst h0; exact Relation.ReflTransGen.refl
      by_cases h1 : i = s + 1
      · subst h1
        refine Relation.ReflTransGen.single (Or.inl ?_)
        apply Fin.ext
        rw [hpi (s + 1) (hlt (s + 1) (by omega) (by omega)), hpi s (hlt s hs (by omega)), hP']
        unfold stripFoldNat
        simp only
        split_ifs <;> omega
      · -- `p_i` 与 `q_{i-2}` 折返相连，`q_{i-2}` 与 `p_{i-2}` 由 H1 相连
        have hq : P'.π (p i) = ⟨2 * Kk + e1 - (i - 2), hlt' (i - 2) (by omega) (by omega)⟩ := by
          apply Fin.ext
          rw [hpi i (hlt i (by omega) (by omega)), hP']
          unfold stripFoldNat
          simp only
          split_ifs <;> omega
        have h2 := H1 (i - 2) (hlt (i - 2) (by omega) (by omega)) (hlt' (i - 2) (by omega) (by omega))
          (by omega) (by omega)
        have h3 : Relation.ReflTransGen R (p i) (p (i - 2)) := by
          refine Relation.ReflTransGen.head (Or.inl hq) ?_
          rw [hpi (i - 2) (hlt (i - 2) (by omega) (by omega))]
          exact hout _ _ h2
        exact h3.trans (ih (i - 2) (by omega) (by omega) (by omega))
  have hall : ∀ a, Relation.ReflTransGen R a (p s) := by
    intro a
    obtain ⟨i, hi1, his, hie, ha⟩ := H2 a
    have := hblock i his hie
    rw [hpi i hi1] at this
    exact (hout _ _ ha).trans this
  intro a b
  exact (hall a).trans (hsymm _ _ (hall b))

end GNW
