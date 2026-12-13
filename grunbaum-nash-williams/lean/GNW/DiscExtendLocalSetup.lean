module

public import GNW.DiscExtendLocalChain

@[expose] public section

/-!
# 2.2 局部问题：局部图的一般事实

`LocalSetup` 在 `GNW.DiscExtendLocal` 中；这里的引理以其各条件为假设陈述
（`U = lcU σ σ' R = R ∪ {qi σ, qi σ'}`），对任意满足下列条件的子图数据 `SD` 成立：
`U ⊆ SD.W`（`hUW`），`U` 内的原边都保留（`hKU`）。

* `lc_reach_R`、`lc_deg_R`：`R` 中的点在局部图中连到 `qi σ'`、有邻点；
* `lc_merged_q0`：从基半边 `(qi σ', prev σ')` 沿原图的面 `m` 走到 `(qi 0, ω)`；
* `lc_onFace_of_merged`：`Merged` 半边之头（在局部图中连到 `qi σ'`、有邻点）在外面上；
* `lc_qwalk`、`lc_faceSeq`、`lc_segInj`：外面从基半边起沿 `Q` 倒走；
* `lc_qseg_path`：`Q` 的一段 `qi σ', …, qi σ` 是局部图中的路；
* `lc_comp`、`lc_att`：局部图的分支、附着点与 `LComp`、`LAtt` 的比较。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-- 局部图的点：`R` 与两端。 -/
noncomputable def lcU (σ σ' : ℕ) (R : Finset V) : Finset V := insert (E.qi σ) (insert (E.qi σ') R)

lemma mem_lcU {σ σ' : ℕ} {R : Finset V} {x : V} :
    x ∈ E.lcU σ σ' R ↔ x = E.qi σ ∨ x = E.qi σ' ∨ x ∈ R := by
  simp [lcU]

/-- 局部分支：`R \ T` 中从 `u` 可达的点（与 `GNW.DiscExtendLocal` 中的 `LComp` 相同）。 -/
def LComp (R : Finset V) (T : List V) (u : V) : Set V :=
  {z | z ∈ R ∧ z ∉ T ∧ E.D.Γ.ReachIn {x | x ∈ R ∧ x ∉ T} u z}

/-- 局部附着点：`T ∪ A` 中与局部分支相邻的点。 -/
noncomputable def LAtt (R A : Finset V) (T : List V) (u : V) : Finset V :=
  (T.toFinset ∪ A).filter fun p => ∃ z ∈ E.LComp R T u, E.D.Γ.adj z p

/-- 局部 Tutte：每个局部分支至多三个局部附着点；含 `Q` 的点的局部分支在 `T` 上至多两个附着点。 -/
def LGood (R A : Finset V) (T : List V) : Prop :=
  ∀ u ∈ R, u ∉ T → (E.LAtt R A T u).card ≤ 3 ∧
    ((∃ z ∈ E.LComp R T u, z ∈ E.Q) → ((E.LAtt R A T u).filter (· ∈ T)).card ≤ 2)

/-- 局部控制盘的第 `i` 段：含该段露出点的局部分支至多两个局部附着点。 -/
def LSeg (R A : Finset V) (T : List V) (i : Fin (m + 2)) : Prop :=
  ∀ u ∈ R, u ∉ T → (∃ z ∈ E.LComp R T u, z ∈ E.D.seg i) → (E.LAtt R A T u).card ≤ 2

/-- 局部问题的条件。 -/
structure LocalSetup (σ σ' : ℕ) (R A : Finset V) : Prop where
  lt : σ < σ'
  lt_len : σ' < E.Q.length
  R_verts : ∀ x ∈ R, x ∈ E.D.Γ.verts
  ω_R : E.D.ω ∉ R
  R_Q : ∀ x ∈ R, x ∈ E.Q → ∃ j, σ < j ∧ j < σ' ∧ E.qi j = x
  Q_R : ∀ j, σ < j → j < σ' → E.qi j ∈ R
  ends_R : E.qi σ ∉ R ∧ E.qi σ' ∉ R
  A_disj : ∀ x ∈ A, x ∉ R ∧ x ∉ E.Q ∧ x ≠ E.D.ω
  A_card : A.card ≤ 2
  A_adj : ∀ r ∈ A, ∃ x ∈ R, E.D.Γ.adj x r
  closed : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ' ∨ y ∈ A
  conn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ')
  exposed : ∀ r ∈ A, ∃ l, E.D.Γ.IsPathFT l E.D.ω r ∧ ∀ x ∈ l, x ≠ r → x ∉ R ∧ x ∉ A ∧ x ∉ E.Q

variable {σ σ' : ℕ} {R : Finset V}

/-- `qi σ … qi σ'` 都在 `U` 中（`Q_R` 给出内点在 `R` 中）。 -/
lemma lc_qi_mem (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    E.qi j ∈ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rcases Nat.lt_or_ge σ j with h | h
  · rcases Nat.lt_or_ge j σ' with h' | h'
    · exact Or.inr (Or.inr (hQR j h h'))
    · exact Or.inr (Or.inl (by rw [show j = σ' by omega]))
  · exact Or.inl (by rw [show j = σ by omega])

lemma lc_prev_mem (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) {k : ℕ} (h1 : σ < k) (h2 : k ≤ σ') :
    E.prev k ∈ E.lcU σ σ' R := by
  have : E.prev k = E.qi (k - 1) := by unfold prev; rw [if_neg (by omega)]
  rw [this]; exact E.lc_qi_mem hQR (by omega) (by omega)

lemma lcU_verts (hRv : ∀ x ∈ R, x ∈ E.D.Γ.verts) (hσ' : σ' < E.Q.length) (hlt : σ < σ') :
    E.lcU σ σ' R ⊆ E.D.Γ.verts := by
  intro x hx
  rcases E.mem_lcU.1 hx with rfl | rfl | hx
  · exact E.qi_verts (by omega)
  · exact E.qi_verts hσ'
  · exact hRv x hx

variable (SD : E.D.Γ.SubData)

/-- 外面沿 `Q` 倒走：`lo ≤ k ≤ σ'` 处的边 `qi k – prev k` 都保留时，从 `(qi σ', prev σ')` 走 `i ≤ σ' - lo` 步
到 `(qi (σ' - i), prev (σ' - i))`。 -/
lemma lc_qwalk {lo : ℕ} (hσ' : σ' < E.Q.length) (hlo : lo ≤ σ')
    (hK : ∀ k, lo ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k)) :
    ∀ i ≤ σ' - lo, (E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i =
      (E.qi (σ' - i), E.prev (σ' - i)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    show (((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).2,
      (E.D.Γ.restrict SD).rot ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).2
        ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).1) = _
    rw [ih]
    dsimp only
    have hp : E.prev (σ' - i) = E.qi (σ' - (i + 1)) := by
      unfold prev; rw [if_neg (by omega)]; exact congrArg E.qi (by omega)
    have hn : E.nxt (σ' - (i + 1)) = E.qi (σ' - i) := by
      unfold nxt; rw [if_pos (by omega)]; exact congrArg E.qi (by omega)
    have hrot := E.rot_nxt (k := σ' - (i + 1)) (by omega)
    rw [hn] at hrot
    have hK1 : SD.K (E.qi (σ' - (i + 1))) ((E.D.Γ.rot (E.qi (σ' - (i + 1))))^[1] (E.qi (σ' - i))) := by
      rw [Function.iterate_one, hrot]; exact hK _ (by omega) (by omega)
    rw [hp, PGraph.restrict_rot, PGraph.subRot_eq_of E.D.Γ one_pos hK1 (fun k' h0 h1 => by omega),
      Function.iterate_one, hrot]

variable (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) (hlt : σ < σ') (hσ' : σ' < E.Q.length)
  (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
include hQR hlt hσ' hKU

/-- `σ < k ≤ σ'` 处的边 `qi k – prev k` 保留。 -/
lemma lcs_K_prev : ∀ k, σ + 1 ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k) := by
  intro k h1 h2
  exact hKU _ _ (E.lc_qi_mem hQR (by omega) h2) (E.lc_prev_mem hQR (by omega) h2)
    (E.adj_prev (by omega))

lemma lc_faceSeq {i : ℕ} (hi : i ≤ σ' - σ) :
    (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') i = E.qi (σ' - i) := by
  have hK := E.lcs_K_prev SD hQR hlt hσ' hKU
  rcases Nat.lt_or_ge i (σ' - σ) with h | h
  · have hw := E.lc_qwalk SD (lo := σ + 1) hσ' (by omega) hK i (by omega)
    unfold PGraph.faceSeq; rw [hw]
  · obtain ⟨j, hj⟩ : ∃ j, σ' - σ = j + 1 := ⟨σ' - σ - 1, by omega⟩
    have hi' : i = j + 1 := by omega
    subst hi'
    have hw := E.lc_qwalk SD (lo := σ + 1) hσ' (by omega) hK j (by omega)
    show ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') j).2 = _
    rw [hw]
    show E.prev (σ' - j) = _
    unfold prev; rw [if_neg (by omega)]; exact congrArg E.qi (by omega)

lemma lc_segInj : (E.D.Γ.restrict SD).SegInj (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  intro s t _ hs _ ht he
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU hs, E.lc_faceSeq SD hQR hlt hσ' hKU ht] at he
  have := E.qi_inj (by omega) (by omega) he
  omega

lemma lc_faceSeg_Q {z : V} (hz : z ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ)) :
    z ∈ E.Q := by
  obtain ⟨t, -, ht, rfl⟩ := hz
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU ht]
  exact E.qi_mem (by omega)

/-- `R` 中 `Q` 的点在外面游走的 `0 … σ' - σ` 一段上。 -/
lemma lc_mem_faceSeg {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    E.qi j ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  refine ⟨σ' - j, Nat.zero_le _, by omega, ?_⟩
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU (by omega), show σ' - (σ' - j) = j by omega]

lemma lc_onFace_qi {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi j) := by
  refine ⟨σ' - j, ?_⟩
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU (by omega), show σ' - (σ' - j) = j by omega]

lemma lc_adj0 : (E.D.Γ.restrict SD).adj (E.qi σ') (E.prev σ') :=
  E.lcs_K_prev SD hQR hlt hσ' hKU σ' (by omega) le_rfl

variable (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
include hUW

/-- `Q` 的一段 `qi σ', …, qi σ` 是局部图中的路。 -/
lemma lc_qseg_path :
    (E.D.Γ.restrict SD).IsPathFT (E.lcQs σ σ').reverse (E.qi σ') (E.qi σ) := by
  have hp := (E.lcQs_isPathFT (k1 := σ) (k2 := σ') hlt.le hσ').reverse
  have hmem : ∀ x ∈ (E.lcQs σ σ').reverse, x ∈ E.lcU σ σ' R := by
    intro x hx
    obtain ⟨j, h1, h2, rfl⟩ := (E.mem_lcQs hσ').1 (List.mem_reverse.1 hx)
    exact E.lc_qi_mem hQR h1 h2
  refine ⟨(E.D.Γ.restrict_isPath_iff SD).2 ⟨hp.1, fun x hx => hUW x (hmem x hx), ?_⟩,
    hp.2.1, hp.2.2⟩
  intro a b hab
  have ha := hmem a (hab.subset (by simp))
  have hb := hmem b (hab.subset (by simp))
  exact hKU a b ha hb (hp.1.adj_of_usesEdge (Or.inl hab))

lemma lc_reach_R
    (hconn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ'))
    {x : V} (hx : x ∈ R) : (E.D.Γ.restrict SD).ReachIn ↑SD.W x (E.qi σ') := by
  have hA : ∀ y, y ∈ {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} → y ∈ E.lcU σ σ' R := by
    intro y hy; rw [E.mem_lcU]; rcases hy with h | h | h <;> tauto
  exact Relation.ReflTransGen.mono (fun a b hab => ⟨hKU _ _ (hA _ hab.2.1) (hA _ hab.2.2) hab.1,
    hUW _ (hA _ hab.2.1), hUW _ (hA _ hab.2.2)⟩) _ _ (hconn x hx)

lemma lc_deg_R (hends : E.qi σ ∉ R ∧ E.qi σ' ∉ R)
    (hconn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ'))
    {x : V} (hx : x ∈ R) : ∃ w, SD.K x w := by
  have hA : ∀ y, y ∈ {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} → y ∈ E.lcU σ σ' R := by
    intro y hy; rw [E.mem_lcU]; rcases hy with h | h | h <;> tauto
  have hne : x ≠ E.qi σ' := fun h => hends.2 (h ▸ hx)
  rcases Relation.ReflTransGen.cases_head (hconn x hx) with h | ⟨c, hc, -⟩
  · exact absurd h hne
  · exact ⟨c, hKU _ _ (hA x hc.2.1) (hA c hc.2.2) hc.1⟩

/-- 从基半边 `(qi σ', prev σ')` 沿原图的面 `m` 走到 `(qi 0, ω)`。 -/
lemma lc_merged_q0 : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') (E.qi 0) E.D.ω := by
  have h := E.D.Γ.merged_dartSeq SD (E.qi σ') (E.prev σ') σ'
  rw [E.dartSeq_Q hσ' le_rfl] at h
  have hp : E.prev 0 = E.D.ω := by unfold prev; rw [if_pos rfl]
  simp only [Nat.sub_self] at h
  rwa [hp] at h

/-- `Merged` 半边之头在外面上。 -/
lemma lc_onFace_of_merged {x u : V} (hxW : x ∈ SD.W)
    (hreach : (E.D.Γ.restrict SD).ReachIn ↑SD.W x (E.qi σ')) (hdeg : ∃ w, SD.K x w)
    (hm : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') u x) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') x :=
  E.D.Γ.merged_onFace SD (E.adj_prev hσ') (E.lcs_K_prev SD hQR hlt hσ' hKU σ' (by omega) le_rfl)
    PGraph.Merged.base hm hxW hdeg ((E.D.Γ.restrict SD).reachIn_symm hreach)

omit hQR hlt hσ' hKU hUW

/-! ### 局部图的分支与附着点 -/

variable {T : List V} {Sf : Finset V} {A : Finset V}

lemma lc_sdiff (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T) {u : V} (hu : u ∈ R)
    (huT : u ∉ T) : u ∈ (E.D.Γ.restrict SD).verts \ Sf := by
  rw [Finset.mem_sdiff]
  exact ⟨hRW u hu, fun h => huT (hRS u hu h)⟩

lemma lc_comp (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y) {u z : V} (hu : u ∈ R)
    (huT : u ∉ T) (hz : z ∈ E.LComp R T u) : z ∈ (E.D.Γ.restrict SD).comp Sf u := by
  obtain ⟨hzR, hzT, hr⟩ := hz
  rw [PGraph.mem_comp]
  refine ⟨E.lc_sdiff SD hRW hRS hzR hzT, ?_⟩
  exact Relation.ReflTransGen.mono (fun a b hab => ⟨hKR a hab.2.1.1 b hab.1 (hRW b hab.2.2.1),
    E.lc_sdiff SD hRW hRS hab.2.1.1 hab.2.1.2, E.lc_sdiff SD hRW hRS hab.2.2.1 hab.2.2.2⟩) _ _ hr

lemma lc_att (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y) {u p : V} (hu : u ∈ R)
    (huT : u ∉ T) (hp : p ∈ E.LAtt R A T u) (hpS : p ∈ Sf) (hpW : p ∈ SD.W) :
    p ∈ (E.D.Γ.restrict SD).att Sf u := by
  rw [PGraph.mem_att]
  obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 hp
  exact ⟨hpS, z, E.lc_comp SD hRW hRS hKR hu huT hz, hKR z hz.1 p hzp hpW⟩

end ExtData

end GNW
