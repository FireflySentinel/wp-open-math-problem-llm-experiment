module

public import GNW.EmbeddingPGraph
public import GNW.DiscBasic

@[expose] public section

/-!
# 盘中接线的边集（2.5 平面化论证用）

`K.linkE P F`：接线 `F` 的边，加上中心点 `ω` 到各非略过端点（`P.π i ≠ i`）的边。
它在每个顶点处度为偶（`ω` 处是非略过端点的个数，配对是对合故为偶；非略过端点处 `1 + 1`；
其余点处是 `F` 中的度 `0` 或 `2`）。除 `ω` 外有这种边的点恰有两条（`linkE_deg2`）；
每个选中点或沿这些边从 `ω` 可达，或与 `ω` 相邻（略过端点，`linkE_reach`）。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

include K in
/-- 盘的地图是简单地图。 -/
lemma mapSimple : M.IsSimple := ⟨K.noLoop, K.noMulti⟩

lemma lnk_vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by
  simp [tDart, ω, CMap.vert_σ_pow]

lemma lnk_t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (K.lnk_vert_tDart i)

lemma lnk_t_inj : Function.Injective K.t := fun i j h => K.term_inj i j h

lemma lnk_tDart_inj : Function.Injective K.tDart :=
  fun i j h => K.term_inj i j (congrArg M.head h)

/-- `ω` 处的每个半边都是某个 `tDart i`。 -/
lemma lnk_exists_tDart {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [ω] using K.lnk_vert_tDart i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ K.lnk_tDart_inj]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩

/-- `ω` 的邻点都是端点。 -/
lemma adj_ω_eq_t {w : M.Vertex} (h : M.Adj K.ω w) : ∃ i, w = K.t i := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨i, rfl⟩ := K.lnk_exists_tDart hd
  exact ⟨i, rfl⟩

/-- `ω` 与每个端点相邻。 -/
lemma adj_ω_t (i : Fin K.n) : M.Adj K.ω (K.t i) := ⟨K.tDart i, K.lnk_vert_tDart i, rfl⟩

/-- 接线的边加上 `ω` 到各非略过端点的边。 -/
def linkE (P : Pairing K.n) (F : Finset D) (u v : M.Vertex) : Prop :=
  (∃ d ∈ F, M.vert d = u ∧ M.head d = v) ∨ (u = K.ω ∧ ∃ i, P.π i ≠ i ∧ v = K.t i) ∨
    (v = K.ω ∧ ∃ i, P.π i ≠ i ∧ u = K.t i)

variable {K} {P : Pairing K.n} {F : Finset D}

/-! ## `F` 中的度 -/

lemma lnk_degIn_pos {d : D} (hd : d ∈ F) : M.degIn F (M.vert d) ≠ 0 := by
  unfold CMap.degIn
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hd, rfl⟩)

lemma lnk_exists_of_degIn {v : M.Vertex} (h : M.degIn F v ≠ 0) : ∃ d ∈ F, M.vert d = v := by
  unfold CMap.degIn at h
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2⟩

lemma lnk_eq_of_deg_le_one {v : M.Vertex} (h : M.degIn F v ≤ 1) {d e : D} (hd : d ∈ F)
    (hdv : M.vert d = v) (he : e ∈ F) (hev : M.vert e = v) : d = e :=
  Finset.card_le_one.1 h d (Finset.mem_filter.2 ⟨hd, hdv⟩) e (Finset.mem_filter.2 ⟨he, hev⟩)

omit [Fintype D] [DecidableEq D] in
/-- 对 `α` 封闭的半边集上，可达关系对称。 -/
lemma lnk_fReach_symm (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, M.head_α d⟩ ih

/-- 接线中半边的头不是 `ω`。 -/
lemma lnk_head_ne_ω (hF : K.IsLinkage P F) {d : D} (hd : d ∈ F) : M.head d ≠ K.ω :=
  hF.avoid _ (hF.α_mem d hd)

lemma lnk_degIn_ω (hF : K.IsLinkage P F) : M.degIn F K.ω = 0 := by
  unfold CMap.degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  exact hF.avoid d hd h

/-- `ω` 不是选中点。 -/
lemma not_sel_ω (hF : K.IsLinkage P F) : ¬ K.Sel F K.ω := by
  rintro (h | ⟨i, hi⟩)
  · exact h (lnk_degIn_ω hF)
  · exact K.lnk_t_ne_ω i hi.symm

lemma linkE_symm (hF : K.IsLinkage P F) {u v : M.Vertex} (h : K.linkE P F u v) :
    K.linkE P F v u := by
  rcases h with ⟨d, hd, rfl, rfl⟩ | ⟨rfl, i, hi, rfl⟩ | ⟨rfl, i, hi, rfl⟩
  · exact Or.inl ⟨M.α d, hF.α_mem d hd, rfl, M.head_α d⟩
  · exact Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)

lemma linkE_adj {u v : M.Vertex} (h : K.linkE P F u v) : M.Adj u v := by
  rcases h with ⟨d, -, rfl, rfl⟩ | ⟨rfl, i, -, rfl⟩ | ⟨rfl, i, -, rfl⟩
  · exact ⟨d, rfl, rfl⟩
  · exact K.adj_ω_t i
  · exact CMap.adj_symm (K.adj_ω_t i)

/-- 沿 `F` 可达给出沿 `linkE` 可达。 -/
lemma lnk_fReach_linkE {v w : M.Vertex} (h : M.FReach F v w) :
    Relation.ReflTransGen (K.linkE P F) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (Or.inl hst)

/-! ## 度数 -/

/-- `ω` 的 `linkE` 邻点是各非略过端点。 -/
lemma lnk_nbr_ω (hF : K.IsLinkage P F) :
    (Finset.univ.filter fun u => K.linkE P F K.ω u) =
      (Finset.univ.filter fun i => P.π i ≠ i).image K.t := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (⟨d, hd, hdv, -⟩ | ⟨-, i, hi, rfl⟩ | ⟨rfl, i, -, h⟩)
    · exact absurd hdv (hF.avoid d hd)
    · exact ⟨i, hi, rfl⟩
    · exact absurd h.symm (K.lnk_t_ne_ω i)
  · rintro ⟨i, hi, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)

lemma lnk_even_ω (hF : K.IsLinkage P F) :
    Even ((Finset.univ.filter fun u => K.linkE P F K.ω u).card) := by
  rw [lnk_nbr_ω hF, Finset.card_image_of_injective _ K.lnk_t_inj]
  have h2 := Equiv.Perm.two_dvd_card_support (σ := Function.Involutive.toPerm P.π P.invol)
    (by
      refine Equiv.Perm.ext fun x => ?_
      rw [sq, Equiv.Perm.mul_apply]
      exact P.invol x)
  have hs : (Finset.univ.filter fun i => P.π i ≠ i) =
      (Function.Involutive.toPerm P.π P.invol).support := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
    exact Iff.rfl
  rw [hs]
  exact even_iff_two_dvd.2 h2

/-- `ω` 以外的点处 `linkE` 的度为 `0` 或 `2`。 -/
lemma lnk_card_ne_ω (hF : K.IsLinkage P F) {v : M.Vertex} (hv : v ≠ K.ω) :
    (Finset.univ.filter fun u => K.linkE P F v u).card = 0 ∨
      (Finset.univ.filter fun u => K.linkE P F v u).card = 2 := by
  by_cases ht : ∃ i, v = K.t i
  · obtain ⟨i, rfl⟩ := ht
    have hdeg := hF.deg_t i
    by_cases hπ : P.π i = i
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      rcases hu with ⟨d, hd, hdv, -⟩ | ⟨h, -⟩ | ⟨-, j, hj, hji⟩
      · have := lnk_degIn_pos (M := M) hd
        rw [hdv, hdeg] at this
        simp only [hπ, ↓reduceIte] at this
        exact this rfl
      · exact hv h
      · obtain rfl := K.lnk_t_inj hji
        exact hj hπ
    · right
      simp only [hπ, ↓reduceIte] at hdeg
      obtain ⟨d, hd, hdv⟩ :=
        lnk_exists_of_degIn (show M.degIn F (K.t i) ≠ 0 by rw [hdeg]; exact one_ne_zero)
      have huniq : ∀ e ∈ F, M.vert e = K.t i → e = d := fun e he hev =>
        lnk_eq_of_deg_le_one hdeg.le he hev hd hdv
      have hS : (Finset.univ.filter fun u => K.linkE P F (K.t i) u) = {M.head d, K.ω} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨e, he, hev, rfl⟩ | ⟨h, -⟩ | ⟨rfl, -⟩)
          · left; rw [huniq e he hev]
          · exact absurd h (K.lnk_t_ne_ω i)
          · right; rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨d, hd, hdv, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, i, hπ, rfl⟩)
      rw [hS]
      exact Finset.card_pair_eq_two_iff.2 (lnk_head_ne_ω hF hd)
  · simp only [not_exists] at ht
    have hS : (Finset.univ.filter fun u => K.linkE P F v u) =
        (F.filter fun d => M.vert d = v).image M.head := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (⟨d, hd, hdv, rfl⟩ | ⟨h, -⟩ | ⟨-, i, -, h⟩)
        · exact ⟨d, ⟨hd, hdv⟩, rfl⟩
        · exact absurd h hv
        · exact absurd h (ht i)
      · rintro ⟨d, ⟨hd, hdv⟩, rfl⟩
        exact Or.inl ⟨d, hd, hdv, rfl⟩
    have hc : ((F.filter fun d => M.vert d = v).image M.head).card = M.degIn F v := by
      rw [Finset.card_image_of_injOn]
      · rfl
      · intro d hd e he h
        exact K.noMulti _ _ ((Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.trans
          (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.symm) h
    rw [hS, hc]
    have h1 := hF.deg_le v
    have h2 := hF.deg_ne_one v ht
    omega

lemma linkE_even (hF : K.IsLinkage P F) (v : M.Vertex) :
    Even ((Finset.univ.filter fun u => K.linkE P F v u).card) := by
  by_cases hv : v = K.ω
  · subst hv
    exact lnk_even_ω hF
  · rcases lnk_card_ne_ω hF hv with h | h
    · rw [h]; exact ⟨0, rfl⟩
    · rw [h]; exact ⟨1, rfl⟩

lemma linkE_sel (hF : K.IsLinkage P F) {u v : M.Vertex} (h : K.linkE P F u v) :
    K.Sel F u ∨ u = K.ω := by
  rcases h with ⟨d, hd, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, i, -, rfl⟩
  · exact Or.inl (Or.inl (lnk_degIn_pos hd))
  · exact Or.inr rfl
  · exact Or.inl (Or.inr ⟨i, rfl⟩)

lemma linkE_deg2 (hF : K.IsLinkage P F) {z : M.Vertex} (hz : z ≠ K.ω)
    (h : ∃ w, K.linkE P F z w) :
    ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, K.linkE P F z w ↔ (w = y1 ∨ w = y2) := by
  obtain ⟨w, hw⟩ := h
  have hne : (Finset.univ.filter fun u => K.linkE P F z u).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
  have h2 : (Finset.univ.filter fun u => K.linkE P F z u).card = 2 := by
    rcases lnk_card_ne_ω hF hz with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨y1, y2, hy, hS⟩ := Finset.card_eq_two.1 h2
  refine ⟨y1, y2, hy, fun x => ?_⟩
  have hm : x ∈ (Finset.univ.filter fun u => K.linkE P F z u) ↔
      x ∈ ({y1, y2} : Finset M.Vertex) := by rw [hS]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] using hm

lemma linkE_reach (hF : K.IsLinkage P F) {x : M.Vertex} (hx : K.Sel F x) :
    Relation.ReflTransGen (K.linkE P F) K.ω x ∨ M.Adj K.ω x := by
  by_cases ht : ∃ i, x = K.t i
  · obtain ⟨i, rfl⟩ := ht
    by_cases hπ : P.π i = i
    · exact Or.inr (K.adj_ω_t i)
    · exact Or.inl (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, i, hπ, rfl⟩)))
  simp only [not_exists] at ht
  have hdeg : M.degIn F x ≠ 0 := by
    rcases hx with h | ⟨i, hi⟩
    · exact h
    · exact absurd hi (ht i)
  obtain ⟨d, hd, rfl⟩ := lnk_exists_of_degIn hdeg
  obtain ⟨i, hi⟩ := hF.noCycle d hd
  rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, -, e, he, -, hec⟩
  · exact absurd h.symm (ht i)
  · have hdeg' : M.degIn F (K.t i) ≠ 0 := by
      have := lnk_degIn_pos (M := M) (hF.α_mem e he)
      rwa [CMap.vert_α, hec] at this
    have hπ : P.π i ≠ i := by
      intro hπ
      apply hdeg'
      rw [hF.deg_t i]
      simp only [hπ, ↓reduceIte]
    have hstep : K.linkE P F K.ω (K.t i) := Or.inr (Or.inl ⟨rfl, i, hπ, rfl⟩)
    exact Or.inl (Relation.ReflTransGen.head hstep
      (lnk_fReach_linkE (lnk_fReach_symm hF.α_mem hi)))

end Disc

end GNW
