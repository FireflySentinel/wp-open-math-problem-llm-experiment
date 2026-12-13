module

public import GNW.DiscExtendLocalSetup
public import GNW.PlanarOzeki

@[expose] public section

/-!
# 2.2：局部问题（PROOF.md 2.2 中每段 `[s, t]` 的局部图）

局部区域 `R`（`Q` 的 `(σ, σ')` 内点、只接 `Q` 的部分、这组的旧遗漏分支），两端 `qi σ`、`qi σ'`，
锚点集 `A`（至多两个，在 `R` 外）。局部图是 `R ∪ {qi σ, qi σ'}`（两锚点时再加 `A`）的诱导子图。

* `local_main`：无锚点用 Ozeki (I)（指定一点时用点版本），一个锚点 `r` 时在删去 `r` 的局部图中用 Ozeki (I)
  （`r` 的邻点都在外面上），两个锚点用 Ozeki (II-b)。
* `local_start`、`local_end`：一个锚点时把 `r` 沿旧路、`ω` 与 `Q` 的其余部分接到 `qi σ'`（或 `qi σ`）
  作为一条链，用 Ozeki (I) 取从 `r` 出发、经过整条链的路，控制含第 `m-1`（`m+1`）段露出点的面。

结论用 `K` 中的量表述：`LComp`（局部分支）、`LAtt`（局部附着点）。
定义 `LComp`、`LAtt`、`LGood`、`LSeg`、`LocalSetup` 在 `GNW.DiscExtendLocalSetup`。

外面一律取局部图中半边 `(qi σ', prev σ')` 所在的面（起点侧取链首的半边，它与前者同面）。
哪些点在外面上，用 `PGraph.merged_onFace`：从这个半边出发沿原图的面 `m` 走到 `(qi 0, ω)`，
再绕过被删去的 `ω`、锚点或穿过不在局部图中的边，传到所需的面上。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ}

/-! ### 小事实 -/

section aux

variable {E : ExtData V m} {σ σ' : ℕ} {R A : Finset V}

lemma lm_qσ_mem (S : E.LocalSetup σ σ' R A) : E.qi σ ∈ E.Q :=
  E.qi_mem (by have := S.lt; have := S.lt_len; omega)

lemma lm_qσ'_mem (S : E.LocalSetup σ σ' R A) : E.qi σ' ∈ E.Q := E.qi_mem S.lt_len

lemma lm_qσ_ne (S : E.LocalSetup σ σ' R A) : E.qi σ ≠ E.qi σ' := by
  intro h
  have := E.qi_inj (by have := S.lt; have := S.lt_len; omega) S.lt_len h
  have := S.lt
  omega

lemma lm_U_verts (S : E.LocalSetup σ σ' R A) : E.lcU σ σ' R ⊆ E.D.Γ.verts :=
  E.lcU_verts S.R_verts S.lt_len S.lt

lemma lm_R_U {x : V} (hx : x ∈ R) : x ∈ E.lcU σ σ' R := E.mem_lcU.2 (Or.inr (Or.inr hx))

lemma lm_σ_U : E.qi σ ∈ E.lcU σ σ' R := E.mem_lcU.2 (Or.inl rfl)

lemma lm_σ'_U : E.qi σ' ∈ E.lcU σ σ' R := E.mem_lcU.2 (Or.inr (Or.inl rfl))

lemma lm_not_U (S : E.LocalSetup σ σ' R A) {x : V} (hR : x ∉ R) (hQ : x ∉ E.Q) :
    x ∉ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rintro (rfl | rfl | h)
  · exact hQ (lm_qσ_mem S)
  · exact hQ (lm_qσ'_mem S)
  · exact hR h

lemma lm_ω_not_U (S : E.LocalSetup σ σ' R A) : E.D.ω ∉ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rintro (h | h | h)
  · exact E.qi_ne_ω (by have := S.lt; have := S.lt_len; omega) h.symm
  · exact E.qi_ne_ω S.lt_len h.symm
  · exact S.ω_R h

lemma lm_A_not_U (S : E.LocalSetup σ σ' R A) {r : V} (hr : r ∈ A) : r ∉ E.lcU σ σ' R :=
  lm_not_U S (S.A_disj r hr).1 (S.A_disj r hr).2.1

lemma lm_closed (S : E.LocalSetup σ σ' R A) {x : V} (hx : x ∈ R) {y : V} (h : E.D.Γ.adj x y) :
    y ∈ E.lcU σ σ' R ∨ y ∈ A := by
  rcases S.closed x hx y h with h | h | h | h
  · exact Or.inl (lm_R_U h)
  · exact Or.inl (h ▸ lm_σ_U)
  · exact Or.inl (h ▸ lm_σ'_U)
  · exact Or.inr h

lemma lm_mem_LAtt {T : List V} {u p : V} :
    p ∈ E.LAtt R A T u ↔ (p ∈ T ∨ p ∈ A) ∧ ∃ z ∈ E.LComp R T u, E.D.Γ.adj z p := by
  simp [LAtt]

lemma lm_LComp_R {T : List V} {u z : V} (hz : z ∈ E.LComp R T u) : z ∈ R := hz.1

lemma lm_t_rot {i j : ℕ} (hi : i < m + 2) (hj : j < m + 2) (hij : j = i + 1) :
    E.D.Γ.rot E.D.ω (E.D.t ⟨i, hi⟩) = E.D.t ⟨j, hj⟩ := by
  rw [E.D.t_rot]
  congr 1
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  · exact hij.symm
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

/-- 由局部图的附着点数得到局部附着点数的界：`LAtt` 中不在 `B` 里的点都在 `Sf` 与局部图中。 -/
lemma lm_card (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y)
    {u : V} (hu : u ∈ R) (huT : u ∉ T) (B : Finset V)
    (hB : ∀ p ∈ E.LAtt R A T u, p ∉ B → p ∈ Sf ∧ p ∈ SD.W) :
    (E.LAtt R A T u).card ≤ ((E.D.Γ.restrict SD).att Sf u).card + B.card := by
  have hsub : E.LAtt R A T u ⊆ (E.D.Γ.restrict SD).att Sf u ∪ B := by
    intro p hp
    by_cases hpB : p ∈ B
    · exact Finset.mem_union_right _ hpB
    · obtain ⟨h1, h2⟩ := hB p hp hpB
      exact Finset.mem_union_left _ (E.lc_att SD hRW hRS hKR hu huT hp h1 h2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma lm_card_filter (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y)
    {u : V} (hu : u ∈ R) (huT : u ∉ T)
    (hB : ∀ p ∈ E.LAtt R A T u, p ∈ T → p ∈ Sf ∧ p ∈ SD.W) :
    ((E.LAtt R A T u).filter (· ∈ T)).card ≤ ((E.D.Γ.restrict SD).att Sf u).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hpT⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := hB p hp hpT
  exact E.lc_att SD hRW hRS hKR hu huT hp h1 h2

/-- 局部图中 Tutte 集给出局部分支的附着点至多三个。 -/
lemma lm_tutte (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hT : (E.D.Γ.restrict SD).IsTutte Sf) {u : V} (hu : u ∈ R) (huT : u ∉ T) :
    ((E.D.Γ.restrict SD).att Sf u).card ≤ 3 :=
  hT u (E.lc_sdiff SD hRW hRS hu huT)

/-- 局部图中受控的集合 `X` 含局部分支的点时，附着点至多两个。 -/
lemma lm_ctrl (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V} {X : Set V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y)
    (hC : (E.D.Γ.restrict SD).Controls Sf X) {u : V} (hu : u ∈ R) (huT : u ∉ T)
    {z : V} (hz : z ∈ E.LComp R T u) (hzX : z ∈ X) :
    ((E.D.Γ.restrict SD).att Sf u).card ≤ 2 :=
  hC u (E.lc_sdiff SD hRW hRS hu huT) ⟨z, E.lc_comp SD hRW hRS hKR hu huT hz, hzX⟩

/-! ### 外面上的点 -/

variable (SD : E.D.Γ.SubData)

/-- 一个 `Merged` 半边所在的原图面上的 `R` 的点在外面上。 -/
lemma lm_face_of_merged (S : E.LocalSetup σ σ' R A)
    (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    {a b : V} (hab : E.D.Γ.adj a b) (hm : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') a b)
    {z : V} (hz : z ∈ R) (hzf : E.D.Γ.OnFace a b z) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
  obtain ⟨u, hu⟩ := ELoc.merged_head_of_onFace E.D.Γ SD hab hm hzf
  exact E.lc_onFace_of_merged SD S.Q_R S.lt S.lt_len hKU hUW (hUW z (lm_R_U hz))
    (E.lc_reach_R SD S.Q_R S.lt S.lt_len hKU hUW S.conn hz)
    (E.lc_deg_R SD S.Q_R S.lt S.lt_len hKU hUW S.ends_R S.conn hz) hu

/-- `R` 中 `Q` 的点在外面上。 -/
lemma lm_face_Q (S : E.LocalSetup σ σ' R A)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    {z : V} (hz : z ∈ R) (hzQ : z ∈ E.Q) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
  obtain ⟨j, h1, h2, rfl⟩ := S.R_Q z hz hzQ
  exact E.lc_onFace_qi SD S.Q_R S.lt S.lt_len hKU h1.le h2.le

lemma lm_faceSeg_Q (S : E.LocalSetup σ σ' R A)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    {z : V} (hz : z ∈ R) (hzQ : z ∈ E.Q) :
    z ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  obtain ⟨j, h1, h2, rfl⟩ := S.R_Q z hz hzQ
  exact E.lc_mem_faceSeg SD S.Q_R S.lt S.lt_len hKU h1.le h2.le

/-- 锚点 `r` 被删去时，它在 `R` 中的邻点在外面上。 -/
lemma lm_face_anchor (S : E.LocalSetup σ σ' R A)
    (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    (hdel : ∀ x, x ∉ R → x ∉ A → x ∉ E.Q → x ∉ SD.W) {r : V} (hr : r ∈ A) (hrW : r ∉ SD.W)
    {z : V} (hz : z ∈ R) (hzr : E.D.Γ.adj z r) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr
  have hm0 := E.lc_merged_q0 SD S.Q_R S.lt S.lt_len hKU hUW
  obtain ⟨x, -, -, hmx⟩ := ExtRot.merged_along SD (E.adj_prev S.lt_len) hl0
    (fun x hx hxr => hdel x (hl0p x hx hxr).1 (hl0p x hx hxr).2.1 (hl0p x hx hxr).2.2) hm0
    (S.A_disj r hr).2.2.symm
  have hm := (ExtRot.merged_around SD (E.adj_prev S.lt_len) hrW hmx (E.D.Γ.adj_symm hzr)).1
  exact E.lc_onFace_of_merged SD S.Q_R S.lt S.lt_len hKU hUW (hUW z (lm_R_U hz))
    (E.lc_reach_R SD S.Q_R S.lt S.lt_len hKU hUW S.conn hz)
    (E.lc_deg_R SD S.Q_R S.lt S.lt_len hKU hUW S.ends_R S.conn hz) hm

/-- 锚点 `r` 保留时，它在外面上。 -/
lemma lm_face_anchor_mem (S : E.LocalSetup σ σ' R A)
    (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    (hdel : ∀ x, x ∉ R → x ∉ A → x ∉ E.Q → x ∉ SD.W) {r : V} (hr : r ∈ A) (hrW : r ∈ SD.W)
    (hKA : ∀ x ∈ R, E.D.Γ.adj x r → SD.K x r) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') r := by
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr
  have hm0 := E.lc_merged_q0 SD S.Q_R S.lt S.lt_len hKU hUW
  obtain ⟨x, -, -, hmx⟩ := ExtRot.merged_along SD (E.adj_prev S.lt_len) hl0
    (fun x hx hxr => hdel x (hl0p x hx hxr).1 (hl0p x hx hxr).2.1 (hl0p x hx hxr).2.2) hm0
    (S.A_disj r hr).2.2.symm
  obtain ⟨z, hz, hzr⟩ := S.A_adj r hr
  have hK : SD.K z r := hKA z hz hzr
  refine E.lc_onFace_of_merged SD S.Q_R S.lt S.lt_len hKU hUW hrW ?_ ⟨z, SD.K_symm hK⟩ hmx
  exact Relation.ReflTransGen.head ⟨SD.K_symm hK, hrW, hUW z (lm_R_U hz)⟩
    (E.lc_reach_R SD S.Q_R S.lt S.lt_len hKU hUW S.conn hz)

end aux

/-! ### 局部图中的链 -/

section chain

variable {E : ExtData V m}

lemma lm_dart_succ (G : PGraph V) {u v a b : V} {n : ℕ} (hn : G.dartSeq u v n = (a, b)) :
    G.dartSeq u v (n + 1) = (b, G.rot b a) := by
  simp [PGraph.dartSeq, hn]

lemma lm_qi_not_U {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) {j : ℕ}
    (hj : j < E.Q.length) (h : j < σ ∨ σ' < j) : E.qi j ∉ E.lcU σ σ' R := by
  have hσ := S.lt; have hσ' := S.lt_len
  rw [E.mem_lcU]
  rintro (h1 | h1 | h1)
  · have := E.qi_inj hj (by omega) h1; omega
  · have := E.qi_inj hj hσ' h1; omega
  · obtain ⟨j', hj1, hj2, hj3⟩ := S.R_Q _ h1 (E.qi_mem hj)
    have := E.qi_inj (by omega) hj hj3; omega

/-- 链 `c` 的内点不在 `U'` 中时，它在局部图中恰有链上前后两个邻点。 -/
lemma lm_chain_nb (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y) (hnd : c.Nodup)
    (hint : ∀ x y z, [x, y, z] <:+: c → y ∉ U') {x y z : V} (h : [x, y, z] <:+: c) (w : V)
    (hw : (E.D.Γ.restrict SD).adj y w) : w = x ∨ w = z := by
  rcases (hK y w).1 hw with ⟨-, hy, -⟩ | hw
  · exact absurd hy (hint x y z h)
  · exact ELoc.usesEdge_mid hnd h hw

lemma lm_chain_rot (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y) (hnd : c.Nodup)
    (hint : ∀ x y z, [x, y, z] <:+: c → y ∉ U') {x y z : V} (h : [x, y, z] <:+: c) :
    (E.D.Γ.restrict SD).rot y x = z ∧ (E.D.Γ.restrict SD).rot y z = x := by
  have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
  have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
  have hadx : (E.D.Γ.restrict SD).adj y x := (hK y x).2 (Or.inr (Or.inr hxy))
  have hadz : (E.D.Γ.restrict SD).adj y z := (hK y z).2 (Or.inr (Or.inl hyz))
  have hxz : x ≠ z := by
    have hnd3 : [x, y, z].Nodup := hnd.sublist h.sublist
    intro hxz; subst hxz; simp at hnd3
  have hnb := lm_chain_nb SD hK hnd hint h
  exact ⟨ELoc.rot_deg2 _ hadx hadz hxz hnb,
    ELoc.rot_deg2 _ hadz hadx hxz.symm (fun w hw => (hnb w hw).symm)⟩

/-- 点都在 `U'` 中的原图路是局部图中的路。 -/
lemma lm_path_of_U (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hW : ∀ x, x ∈ SD.W ↔ x ∈ U' ∨ x ∈ c)
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y)
    {l : List V} {x y : V} (hl : E.D.Γ.IsPathFT l x y) (hlU : ∀ z ∈ l, z ∈ U') :
    (E.D.Γ.restrict SD).IsPathFT l x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨hl.1, fun z hz => ?_, fun a b hab => ?_⟩, hl.2.1, hl.2.2⟩
  · exact (hW z).2 (Or.inl (hlU z hz))
  · exact (hK a b).2 (Or.inl ⟨hl.1.adj_of_usesEdge (Or.inl hab),
      hlU a (hab.subset (by simp)), hlU b (hab.subset (by simp))⟩)

/-- 链本身是局部图中的路。 -/
lemma lm_chain_path (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hW : ∀ x, x ∈ SD.W ↔ x ∈ U' ∨ x ∈ c)
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y)
    {x y : V} (hl : E.D.Γ.IsPathFT c x y) : (E.D.Γ.restrict SD).IsPathFT c x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨hl.1, fun z hz => ?_, fun a b hab => ?_⟩, hl.2.1, hl.2.2⟩
  · exact (hW z).2 (Or.inr hz)
  · exact (hK a b).2 (Or.inr (Or.inl hab))

/-- **链上的局部问题**（`local_start`、`local_end` 共用）。局部图是 `U ∪ {r}` 上的原边加链 `c` 上的边，
链从 `r` 到一端 `e`，内点在局部图中度二。外面上有 `r` 与链的第一条边，用 Ozeki (I) 取从 `r` 到另一端 `f`
经过这条边的路；它被迫走完整条链，余下的一段 `e … f` 即所求，局部量的界由局部图的 Tutte 性与控制得到。 -/
theorem lm_chain_main {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r})
    (i : Fin (m + 2)) {c c' : List V} {c1 e f : V} (hcc : c = r :: c1 :: c')
    (hc : E.D.Γ.IsPathFT c r e) (heU : e ∈ E.lcU σ σ' R) (heR : e ∉ R)
    (hfU : f ∈ E.lcU σ σ' R) (hfc : f ∉ c)
    (hcU : ∀ y ∈ c, y ≠ r → y ≠ e → y ∉ insert r (E.lcU σ σ' R))
    (SD : E.D.Γ.SubData) (hW : ∀ x, x ∈ SD.W ↔ x ∈ insert r (E.lcU σ σ' R) ∨ x ∈ c)
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ insert r (E.lcU σ σ' R) ∧
      y ∈ insert r (E.lcU σ σ' R)) ∨ UsesEdge c x y)
    {u0 v0 a b : V} (h0 : (E.D.Γ.restrict SD).adj u0 v0)
    (hrf : (E.D.Γ.restrict SD).OnFace u0 v0 r) (hff : (E.D.Γ.restrict SD).OnFace u0 v0 f)
    (hab : (E.D.Γ.restrict SD).DartOnFace u0 v0 a b) (hab' : (a = r ∧ b = c1) ∨ (a = c1 ∧ b = r))
    (hpath : ∃ l, (E.D.Γ.restrict SD).IsPathFT l r f ∧ UsesEdge l a b)
    (hX : ∀ z ∈ R, (z ∈ E.Q ∨ z ∈ E.D.seg i) → (E.D.Γ.restrict SD).OnFace u0 v0 z) :
    ∃ P : List V, E.D.Γ.IsPathFT P e f ∧ (∀ x ∈ P, x ∈ E.lcU σ σ' R) ∧
      ∀ T : List V, (∀ x, x ∈ T ↔ x ∈ P) → E.LGood R {r} T ∧ E.LSeg R {r} T i := by
  have hr1 : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  obtain ⟨hrR, -, -⟩ := S.A_disj r hr1
  have hrU : r ∉ E.lcU σ σ' R := lm_A_not_U S hr1
  have hnd : c.Nodup := hc.1.nodup
  have hcR : ∀ y ∈ c, y ∉ R := by
    intro y hy hyR
    by_cases hyr : y = r
    · exact hrR (hyr ▸ hyR)
    by_cases hye : y = e
    · exact heR (hye ▸ hyR)
    exact hcU y hy hyr hye (Finset.mem_insert_of_mem (lm_R_U hyR))
  have hint : ∀ x y z, [x, y, z] <:+: c → y ∉ insert r (E.lcU σ σ' R) := by
    intro x y z h
    have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
    have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
    exact hcU y (hyz.subset (by simp)) (ELoc.infix_ne_head hnd hxy hc.2.1)
      (ELoc.infix_ne_last hnd hyz hc.2.2)
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W :=
    fun x hx => (hW x).2 (Or.inl (Finset.mem_insert_of_mem hx))
  have hrW : r ∈ SD.W := (hW r).2 (Or.inl (Finset.mem_insert_self r _))
  have hRW : ∀ x ∈ R, x ∈ SD.W := fun x hx => hUW x (lm_R_U hx)
  have hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y := by
    intro x hx y h _
    refine (hK x y).2 (Or.inl ⟨h, Finset.mem_insert_of_mem (lm_R_U hx), ?_⟩)
    rcases lm_closed S hx h with h | h
    · exact Finset.mem_insert_of_mem h
    · rw [Finset.mem_singleton] at h; rw [h]; exact Finset.mem_insert_self r _
  -- Ozeki 定理 (I)
  have hy : f ∈ (E.D.Γ.restrict SD).verts := hUW f hfU
  have hrf' : r ≠ f := fun h => hrU (h ▸ hfU)
  obtain ⟨l, hl, hlu, hlT, hlC⟩ := PGraph.ozeki_I _ h0 hrf hy hff hrf' hab hpath
  have hrc1 : r ≠ c1 := by
    intro h; rw [hcc, h] at hnd; simp at hnd
  have hlu' : UsesEdge l r c1 := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlu
    · exact hlu.symm
  obtain ⟨l', hl'⟩ := ELoc.head_two_of_usesEdge hl.1.nodup hl.2.1 hrc1 hlu'
  -- 路被迫走完整条链
  have hpre : c <+: l := by
    rw [hl', hcc]
    refine ELoc.prefix_of_deg2 _ c' l' r c1 (hl' ▸ hl.1.nodup) (hl' ▸ hl.1.isChain) ?_ ?_
    · intro x y z h w hw
      rw [← hcc] at h
      exact lm_chain_nb SD hK hnd hint h w hw
    · intro y hy
      rw [← hl', hl.2.2] at hy
      cases hy
      rw [← hcc]; exact hfc
  obtain ⟨rest, hrest⟩ := hpre
  obtain ⟨c0, hc0⟩ := List.getLast?_eq_some_iff.1 hc.2.2
  have hl2 : l = c0 ++ e :: rest := by rw [← hrest, hc0]; simp
  have hP : (E.D.Γ.restrict SD).IsPathFT (e :: rest) e f := (hl2 ▸ hl).split.2
  have hlnd : (c ++ rest).Nodup := hrest ▸ hl.1.nodup
  have hrestc : ∀ x ∈ rest, x ∉ c := by
    intro x hx hxc
    exact List.disjoint_of_nodup_append hlnd hxc hx
  have hPU : ∀ x ∈ e :: rest, x ∈ E.lcU σ σ' R := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact heU
    · rcases (hW x).1 (hl.mem_verts (hrest ▸ List.mem_append_right c hx)) with h | h
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact absurd hc.first_mem (hrestc _ hx)
        · exact h
      · exact absurd h (hrestc x hx)
  have hec : e ∈ c := hc.last_mem
  refine ⟨e :: rest, hP.of_restrict, hPU, fun T hT => ?_⟩
  have hRS : ∀ x ∈ R, x ∈ l.toFinset → x ∈ T := by
    intro x hx hxl
    rw [← hrest, List.mem_toFinset, List.mem_append] at hxl
    rcases hxl with h | h
    · exact absurd hx (hcR x h)
    · exact (hT x).2 (List.mem_cons_of_mem _ h)
  have hTW : ∀ u, ∀ p ∈ E.LAtt R {r} T u, p ∈ l.toFinset ∧ p ∈ SD.W := by
    intro u p hp
    rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
    · have hpP := (hT p).1 hpT
      refine ⟨?_, hUW p (hPU p hpP)⟩
      rw [List.mem_toFinset, ← hrest]
      rcases List.mem_cons.1 hpP with rfl | h
      · exact List.mem_append_left _ hec
      · exact List.mem_append_right _ h
    · rw [Finset.mem_singleton] at hpA; subst hpA
      exact ⟨List.mem_toFinset.2 (hrest ▸ List.mem_append_left _ hc.first_mem), hrW⟩
  refine ⟨fun u hu huT => ?_, fun u hu huT ⟨z, hz, hzs⟩ => ?_⟩
  · have hT3 := lm_tutte SD hRW hRS hlT hu huT
    have hc3 := lm_card SD hRW hRS hKR hu huT ∅ (fun p hp _ => hTW u p hp)
    simp at hc3
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz, hzQ⟩
    have h1 := lm_ctrl SD hRW hRS hKR hlC hu huT hz (hX z (lm_LComp_R hz) (Or.inl hzQ))
    have h2 := lm_card_filter SD hRW hRS hKR hu huT (fun p hp _ => hTW u p hp)
    omega
  · have h1 := lm_ctrl SD hRW hRS hKR hlC hu huT hz (hX z (lm_LComp_R hz) (Or.inr hzs))
    have hc3 := lm_card SD hRW hRS hKR hu huT ∅ (fun p hp _ => hTW u p hp)
    simp at hc3
    omega

end chain

variable (E : ExtData V m)

/-! ### `local_main` -/

/-- 至多一个锚点。 -/
theorem lm_main_le1 {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) (hA : A.card ≤ 1)
    (kp : Option ℕ) (hkp : ∀ k ∈ kp, σ < k ∧ k < σ') :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧ (∀ k ∈ kp, E.qi k ∈ T) ∧
      E.LGood R A T ∧
      (A = ∅ → E.LSeg R A T ⟨m - 1, by have := E.hm; omega⟩ ∧ E.LSeg R A T ⟨m + 1, by omega⟩) := by
  have hUv := lm_U_verts S
  have hcv : ∀ x ∈ ([] : List V), x ∈ E.D.Γ.verts := by simp
  have hcc : ([] : List V).IsChain E.D.Γ.adj := List.IsChain.nil
  obtain ⟨SD, hSD⟩ : ∃ SD, SD = ELoc.lsd E.D.Γ (E.lcU σ σ' R) [] hUv hcv hcc := ⟨_, rfl⟩
  have hW : ∀ x, x ∈ SD.W ↔ x ∈ E.lcU σ σ' R := by
    intro x; rw [hSD, ELoc.mem_lsd_W]; simp
  have hK : ∀ x y, SD.K x y ↔ E.D.Γ.adj x y ∧ x ∈ E.lcU σ σ' R ∧ y ∈ E.lcU σ σ' R := by
    intro x y; rw [hSD, ELoc.lsd_K]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (by simp [UsesEdge])
    · exact Or.inl
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W := fun x hx => (hW x).2 hx
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 ⟨h, hx, hy⟩
  have hRW : ∀ x ∈ R, x ∈ SD.W := fun x hx => hUW x (lm_R_U hx)
  have hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y :=
    fun x hx y h hy => hKU x y (lm_R_U hx) ((hW y).1 hy) h
  have h0 := E.lc_adj0 SD S.Q_R S.lt S.lt_len hKU
  have hq := E.lc_qseg_path SD S.Q_R S.lt S.lt_len hKU hUW
  -- Ozeki 定理
  obtain ⟨l, hl, hlk, hlT, hlC⟩ : ∃ l, (E.D.Γ.restrict SD).IsPathFT l (E.qi σ') (E.qi σ) ∧
      (∀ k ∈ kp, E.qi k ∈ l) ∧ (E.D.Γ.restrict SD).IsTutte l.toFinset ∧
      (E.D.Γ.restrict SD).Controls l.toFinset
        {z | (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z} := by
    have hx : (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi σ') := ⟨0, rfl⟩
    have hy : E.qi σ ∈ (E.D.Γ.restrict SD).verts := hUW _ lm_σ_U
    have hyf : (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi σ) :=
      E.lc_onFace_qi SD S.Q_R S.lt S.lt_len hKU le_rfl S.lt.le
    have hxy : E.qi σ' ≠ E.qi σ := (lm_qσ_ne S).symm
    cases kp with
    | none =>
      obtain ⟨l, hl, h1, h2⟩ := PGraph.ozeki_I0 _ h0 hx hy hyf hxy
        (hq.reachIn (fun z hz => hq.mem_verts hz))
      exact ⟨l, hl, by simp, h1, h2⟩
    | some k =>
      obtain ⟨hk1, hk2⟩ := hkp k rfl
      have hw := E.lc_onFace_qi SD S.Q_R S.lt S.lt_len hKU hk1.le hk2.le
      have hpath : ∃ l, (E.D.Γ.restrict SD).IsPathFT l (E.qi σ') (E.qi σ) ∧ E.qi k ∈ l :=
        ⟨_, hq, List.mem_reverse.2 ((E.mem_lcQs S.lt_len).2 ⟨k, hk1.le, hk2.le, rfl⟩)⟩
      obtain ⟨l, hl, hkl, h1, h2⟩ := PGraph.ozeki_I_vertex _ h0 hx hy hyf hxy hw hpath
      refine ⟨l, hl, ?_, h1, h2⟩
      intro k' hk'
      cases hk'
      exact hkl
  have hlU : ∀ x ∈ l, x ∈ E.lcU σ σ' R := fun x hx => (hW x).1 (hl.mem_verts hx)
  have hRS : ∀ x ∈ R, x ∈ l.toFinset → x ∈ l.reverse := by
    intro x _ hx; exact List.mem_reverse.2 (List.mem_toFinset.1 hx)
  have hTW : ∀ p ∈ l.reverse, p ∈ l.toFinset ∧ p ∈ SD.W := fun p hp =>
    ⟨List.mem_toFinset.2 (List.mem_reverse.1 hp), hUW p (hlU p (List.mem_reverse.1 hp))⟩
  -- 外面上的点受控
  have hctl : ∀ u ∈ R, u ∉ l.reverse → ∀ z ∈ E.LComp R l.reverse u,
      (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z →
      ((E.D.Γ.restrict SD).att l.toFinset u).card ≤ 2 :=
    fun u hu huT z hz hzf => lm_ctrl SD hRW hRS hKR hlC hu huT hz hzf
  refine ⟨l.reverse, hl.of_restrict.reverse, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases E.mem_lcU.1 (hlU x (List.mem_reverse.1 hx)) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · intro k hk; exact List.mem_reverse.2 (hlk k hk)
  · intro u hu huT
    have hT3 := lm_tutte SD hRW hRS hlT hu huT
    refine ⟨?_, ?_⟩
    · have hA' : A = ∅ ∨ ∃ r, A = {r} := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hA with h | h
        · exact Or.inl (Finset.card_eq_zero.1 h)
        · exact Or.inr (Finset.card_eq_one.1 h)
      rcases hA' with rfl | ⟨r, rfl⟩
      · have := lm_card SD (A := ∅) hRW hRS hKR hu huT ∅ (by
          intro p hp _
          rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
          · exact hTW p hpT
          · simp at hpA)
        simp at this; omega
      · by_cases hr : ∃ z ∈ E.LComp R l.reverse u, E.D.Γ.adj z r
        · -- `r` 与这个局部分支相邻：分支含 `r` 的邻点，它在外面上
          obtain ⟨z, hz, hzr⟩ := hr
          have hrW : r ∉ SD.W := fun h => lm_A_not_U S (Finset.mem_singleton_self r) ((hW r).1 h)
          have hdel : ∀ x, x ∉ R → x ∉ ({r} : Finset V) → x ∉ E.Q → x ∉ SD.W :=
            fun x hR _ hQ h => lm_not_U S hR hQ ((hW x).1 h)
          have hzf := lm_face_anchor SD S hUW hKU hdel (Finset.mem_singleton_self r) hrW
            (lm_LComp_R hz) hzr
          have h1 := hctl u hu huT z hz hzf
          have h2 := lm_card SD (A := {r}) hRW hRS hKR hu huT {r} (by
            intro p hp hpr
            rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
            · exact hTW p hpT
            · exact absurd hpA hpr)
          simp at h2; omega
        · have := lm_card SD (A := {r}) hRW hRS hKR hu huT ∅ (by
            intro p hp _
            rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, z, hz, hzp⟩
            · exact hTW p hpT
            · rw [Finset.mem_singleton] at hpA; subst hpA
              exact absurd ⟨z, hz, hzp⟩ hr)
          simp at this; omega
    · intro ⟨z, hz, hzQ⟩
      have := lm_card_filter SD (A := A) hRW hRS hKR hu huT (fun p _ hpT => hTW p hpT)
      have := hctl u hu huT z hz (lm_face_Q SD S hKU (lm_LComp_R hz) hzQ)
      omega
  · intro hA0
    subst hA0
    have hωW : E.D.ω ∉ SD.W := fun h => lm_ω_not_U S ((hW _).1 h)
    have hseg : ∀ (i : Fin (m + 2)), E.LSeg R ∅ l.reverse i := by
      intro i u hu huT ⟨z, hz, hzs⟩
      have hm0 := E.lc_merged_q0 SD S.Q_R S.lt S.lt_len hKU hUW
      have hmi := (ExtRot.merged_around SD (E.adj_prev S.lt_len) hωW hm0 (E.D.t_adj i)).2
      have hzf := lm_face_of_merged SD S hUW hKU (E.D.Γ.adj_symm (E.D.t_adj i)) hmi
        (lm_LComp_R hz) hzs.2
      have h1 := hctl u hu huT z hz hzf
      have h2 := lm_card SD (A := ∅) hRW hRS hKR hu huT ∅ (by
        intro p hp _
        rcases (lm_mem_LAtt.1 hp) with ⟨hpTA, -⟩
        rcases hpTA with hpT | hpA
        · exact hTW p hpT
        · simp at hpA)
      simp at h2; omega
    exact ⟨hseg _, hseg _⟩

/-- 两个锚点：在含锚点的局部图上用 Ozeki (II-b)。 -/
theorem lm_main_two {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) (hA : A.card = 2) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧ E.LGood R A T := by
  have hAv : ∀ x ∈ A, x ∈ E.D.Γ.verts := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := S.A_adj x hx
    exact E.D.Γ.adj_mem' hzx
  have hUv : E.lcU σ σ' R ∪ A ⊆ E.D.Γ.verts := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact lm_U_verts S h
    · exact hAv x h
  have hcv : ∀ x ∈ ([] : List V), x ∈ E.D.Γ.verts := by simp
  have hcc : ([] : List V).IsChain E.D.Γ.adj := List.IsChain.nil
  obtain ⟨SD, hSD⟩ : ∃ SD, SD = ELoc.lsd E.D.Γ (E.lcU σ σ' R ∪ A) [] hUv hcv hcc := ⟨_, rfl⟩
  have hW : ∀ x, x ∈ SD.W ↔ x ∈ E.lcU σ σ' R ∪ A := by
    intro x; rw [hSD, ELoc.mem_lsd_W]; simp
  have hK : ∀ x y, SD.K x y ↔ E.D.Γ.adj x y ∧ x ∈ E.lcU σ σ' R ∪ A ∧ y ∈ E.lcU σ σ' R ∪ A := by
    intro x y; rw [hSD, ELoc.lsd_K]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (by simp [UsesEdge])
    · exact Or.inl
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W := fun x hx => (hW x).2 (Finset.mem_union_left _ hx)
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 ⟨h, Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  have hRW : ∀ x ∈ R, x ∈ SD.W := fun x hx => hUW x (lm_R_U hx)
  have hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y :=
    fun x hx y h hy => (hK x y).2 ⟨h, Finset.mem_union_left _ (lm_R_U hx), (hW y).1 hy⟩
  have hdel : ∀ x, x ∉ R → x ∉ A → x ∉ E.Q → x ∉ SD.W := by
    intro x hR hA hQ h
    rcases Finset.mem_union.1 ((hW x).1 h) with h | h
    · exact lm_not_U S hR hQ h
    · exact hA h
  have hface : ∀ r ∈ A, (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') r := fun r hr =>
    lm_face_anchor_mem SD S hUW hKU hdel hr ((hW r).2 (Finset.mem_union_right _ hr))
      (fun x hx h => (hK x r).2 ⟨h, Finset.mem_union_left _ (lm_R_U hx),
        Finset.mem_union_right _ hr⟩)
  have hnotSeg : ∀ r ∈ A, r ∉ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) :=
    fun r hr h => (S.A_disj r hr).2.1 (E.lc_faceSeg_Q SD S.Q_R S.lt S.lt_len hKU h)
  obtain ⟨z₁, z₂, hz12, rfl⟩ := Finset.card_eq_two.1 hA
  have hz₁ : z₁ ∈ ({z₁, z₂} : Finset V) := by simp
  have hz₂ : z₂ ∈ ({z₁, z₂} : Finset V) := by simp
  have h0 := E.lc_adj0 SD S.Q_R S.lt S.lt_len hKU
  obtain ⟨l, hl, hl1, hl2, hlT, hlC⟩ := PGraph.ozeki_IIb _ h0 (by have := S.lt; omega : 0 < σ' - σ)
    (E.lc_segInj SD S.Q_R S.lt S.lt_len hKU) (hface z₁ hz₁) (hface z₂ hz₂)
    (hnotSeg z₁ hz₁) (hnotSeg z₂ hz₂)
  have e0 : (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') 0 = E.qi σ' := rfl
  have e1 : (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') (σ' - σ) = E.qi σ := by
    rw [E.lc_faceSeq SD S.Q_R S.lt S.lt_len hKU le_rfl]
    congr 1; have := S.lt; omega
  rw [e0, e1] at hl
  have hlU : ∀ x ∈ l, x ∈ E.lcU σ σ' R := by
    intro x hx
    rcases Finset.mem_union.1 ((hW x).1 (hl.mem_verts hx)) with h | h
    · exact h
    · exfalso
      rcases Finset.mem_insert.1 h with rfl | h
      · exact hl1 hx
      · rw [Finset.mem_singleton] at h; subst h; exact hl2 hx
  set Sf : Finset V := l.toFinset ∪ {z₁, z₂} with hSf
  have hRS : ∀ x ∈ R, x ∈ Sf → x ∈ l.reverse := by
    intro x hx hxS
    rcases Finset.mem_union.1 hxS with h | h
    · exact List.mem_reverse.2 (List.mem_toFinset.1 h)
    · exact absurd hx (S.A_disj x h).1
  have hTW : ∀ u, ∀ p ∈ E.LAtt R {z₁, z₂} l.reverse u, p ∈ Sf ∧ p ∈ SD.W := by
    intro u p hp
    rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
    · exact ⟨Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_reverse.1 hpT)),
        hUW p (hlU p (List.mem_reverse.1 hpT))⟩
    · exact ⟨Finset.mem_union_right _ hpA, (hW p).2 (Finset.mem_union_right _ hpA)⟩
  refine ⟨l.reverse, hl.of_restrict.reverse, ?_, ?_⟩
  · intro x hx
    rcases E.mem_lcU.1 (hlU x (List.mem_reverse.1 hx)) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · intro u hu huT
    have hT3 := lm_tutte SD hRW hRS hlT hu huT
    have hc := lm_card SD hRW hRS hKR hu huT ∅ (fun p hp _ => hTW u p hp)
    simp at hc
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz, hzQ⟩
    have h1 := lm_ctrl SD hRW hRS hKR hlC hu huT hz (lm_faceSeg_Q SD S hKU (lm_LComp_R hz) hzQ)
    have h2 := lm_card_filter SD hRW hRS hKR hu huT (fun p hp _ => hTW u p hp)
    omega

/-- **局部引理**。 -/
theorem local_main {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) (kp : Option ℕ)
    (hkp : ∀ k ∈ kp, σ < k ∧ k < σ' ∧ A.card ≤ 1) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧ (∀ k ∈ kp, E.qi k ∈ T) ∧
      E.LGood R A T ∧
      (A = ∅ → E.LSeg R A T ⟨m - 1, by have := E.hm; omega⟩ ∧ E.LSeg R A T ⟨m + 1, by omega⟩) := by
  by_cases hA : A.card ≤ 1
  · exact E.lm_main_le1 S hA kp (fun k hk => ⟨(hkp k hk).1, (hkp k hk).2.1⟩)
  · have hA2 : A.card = 2 := by have := S.A_card; omega
    obtain ⟨T, h1, h2, h3⟩ := E.lm_main_two S hA2
    refine ⟨T, h1, h2, ?_, h3, ?_⟩
    · intro k hk; have := (hkp k hk).2.2; omega
    · intro h; rw [h] at hA2; simp at hA2

/-- 一个锚点时的链与局部图（`local_start`、`local_end` 共用的准备）。 -/
theorem lm_chain_setup {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r})
    {c : List V} {e : V} (hcP : E.D.Γ.IsPathFT c r e) (he : e ∈ E.lcU σ σ' R) :
    ∃ SD : E.D.Γ.SubData, (∀ x, x ∈ SD.W ↔ x ∈ insert r (E.lcU σ σ' R) ∨ x ∈ c) ∧
      (∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ insert r (E.lcU σ σ' R) ∧
        y ∈ insert r (E.lcU σ σ' R)) ∨ UsesEdge c x y) := by
  have hU'v : insert r (E.lcU σ σ' R) ⊆ E.D.Γ.verts := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hcP.first_mem_verts
    · exact lm_U_verts S hx
  exact ⟨ELoc.lsd E.D.Γ (insert r (E.lcU σ σ' R)) c hU'v (fun x hx => hcP.mem_verts hx)
    hcP.1.isChain, fun x => ELoc.mem_lsd_W _ _ _ _ _ _, fun x y => ELoc.lsd_K _ _ _ _ _ _⟩

/-- **起点侧的特殊处理**（一个锚点）。 -/
theorem local_start {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r}) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧
      E.LGood R {r} T ∧ E.LSeg R {r} T ⟨m - 1, by have := E.hm; omega⟩ := by
  have hr1 : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr1
  obtain ⟨hrR, hrQ, hrω⟩ := S.A_disj r hr1
  have hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q := fun x hx hxr => (hl0p x hx hxr).2.2
  have hσ := S.lt
  have hσ' := S.lt_len
  have hm1 := E.hm
  obtain ⟨c, hcdef⟩ : ∃ c, c = E.lcStart l0 σ' := ⟨_, rfl⟩
  have hcP : E.D.Γ.IsPathFT c r (E.qi σ') := hcdef ▸ E.lcStart_isPathFT hl0 hrQ hl0Q hσ'
  have hrU : r ∉ E.lcU σ σ' R := lm_A_not_U S hr1
  have hcU : ∀ y ∈ c, y ≠ r → y ≠ E.qi σ' → y ∉ insert r (E.lcU σ σ' R) := by
    intro y hy hyr hyσ'
    rw [Finset.mem_insert, not_or]
    refine ⟨hyr, ?_⟩
    rw [hcdef, E.mem_lcStart] at hy
    rcases hy with hy | ⟨j, hj1, hj2, rfl⟩
    · exact lm_not_U S (hl0p y hy hyr).1 (hl0p y hy hyr).2.2
    · have : j ≠ σ' := fun h => hyσ' (h ▸ rfl)
      exact lm_qi_not_U S hj2 (Or.inr (by omega))
  obtain ⟨SD, hW, hK⟩ := E.lm_chain_setup S hcP lm_σ'_U
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W :=
    fun x hx => (hW x).2 (Or.inl (Finset.mem_insert_of_mem hx))
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 (Or.inl ⟨h, Finset.mem_insert_of_mem hx,
      Finset.mem_insert_of_mem hy⟩)
  have hnd : c.Nodup := hcP.1.nodup
  have hint : ∀ x y z, [x, y, z] <:+: c → y ∉ insert r (E.lcU σ σ' R) := by
    intro x y z h
    have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
    have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
    exact hcU y (hyz.subset (by simp)) (ELoc.infix_ne_head hnd hxy hcP.2.1)
      (ELoc.infix_ne_last hnd hyz hcP.2.2)
  obtain ⟨c1, c', hcc⟩ : ∃ c1 c', c = r :: c1 :: c' := by
    have h2 := hcP.two_le_length (fun h => hrU (h ▸ lm_σ'_U))
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hcP.2.1
    rw [ht] at h2
    match t, h2 with
    | c1 :: c', _ => exact ⟨c1, c', ht⟩
  -- 外面：从 `(r, c1)` 沿链走到 `(nxt σ', qi σ')`，再一步到 `(qi σ', prev σ')`
  have hw1 : (E.D.Γ.restrict SD).DartOnFace r c1 (E.nxt σ') (E.qi σ') := by
    refine ELoc.dartOnFace_walk _ c' r c1 (fun x y z h => ?_) _ _ ?_
    · exact (lm_chain_rot SD hK hnd hint (hcc ▸ h)).1
    · rw [← hcc, hcdef]; exact E.lcStart_pair hl0 hσ'
  have hstep : (E.D.Γ.restrict SD).rot (E.qi σ') (E.nxt σ') = E.prev σ' := by
    show E.D.Γ.subRot SD.K (E.qi σ') (E.nxt σ') = E.prev σ'
    have hK1 : SD.K (E.qi σ') ((E.D.Γ.rot (E.qi σ'))^[1] (E.nxt σ')) := by
      rw [Function.iterate_one, E.rot_nxt hσ']
      exact hKU _ _ lm_σ'_U (E.lc_prev_mem S.Q_R hσ le_rfl) (E.adj_prev hσ')
    rw [PGraph.subRot_eq_of E.D.Γ one_pos hK1 (fun k' h1 h2 => by omega), Function.iterate_one,
      E.rot_nxt hσ']
  have hw2 : (E.D.Γ.restrict SD).DartOnFace r c1 (E.qi σ') (E.prev σ') := by
    obtain ⟨n, hn⟩ := hw1
    exact ⟨n + 1, by rw [lm_dart_succ _ hn, hstep]⟩
  have hface : ∀ z, (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z →
      (E.D.Γ.restrict SD).OnFace r c1 z := fun z hz => ELoc.onFace_of_dartOnFace _ hw2 hz
  -- 第 `m-1` 段露出的点：穿过不在局部图中的边 `qi 0 – ω`
  have hseg : ∀ z ∈ R, z ∈ E.D.seg ⟨m - 1, by omega⟩ →
      (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
    intro z hz hzs
    have hm0 := E.lc_merged_q0 SD S.Q_R hσ hσ' hKU hUW
    have hnK : ¬ SD.K (E.qi 0) E.D.ω := by
      intro h
      rcases (hK _ _).1 h with ⟨-, -, hω⟩ | h
      · rcases Finset.mem_insert.1 hω with h | h
        · exact hrω h.symm
        · exact lm_ω_not_U S h
      · exact E.lcStart_not_usesEdge hl0 hrQ hrω hl0Q hσ' (hcdef ▸ h)
    have hmc := PGraph.Merged.cross hm0 hnK
    rw [E.qi_zero] at hmc
    have hd : E.D.Γ.DartOnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω E.D.ω (E.D.t ⟨m, by omega⟩) :=
      ⟨1, by
        show (E.D.ω, E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩)) = _
        rw [lm_t_rot (i := m - 1) (j := m) (by omega) (by omega) (by omega)]⟩
    have hd' := E.D.Γ.dartOnFace_symm (E.D.Γ.adj_symm (E.D.t_adj _)) hd
    have hm2 := ELoc.merged_of_dartOnFace _ SD hmc hd'
    exact lm_face_of_merged SD S hUW hKU (E.D.Γ.adj_symm (E.D.t_adj _)) hm2 hz hzs.2
  -- Ozeki 的路：链接上 `qi σ', …, qi σ`
  have hcH := lm_chain_path SD hW hK hcP
  have hqH := E.lc_qseg_path SD S.Q_R hσ hσ' hKU hUW
  have hfull := PGraph.isPathFT_append _ hcH hqH (by
    intro z hz1 hz2
    have hzU : z ∈ E.lcU σ σ' R := by
      obtain ⟨j, hj1, hj2, rfl⟩ := (E.mem_lcQs hσ').1 (List.mem_reverse.1 hz2)
      exact E.lc_qi_mem S.Q_R hj1 hj2
    by_contra hne
    exact hcU z hz1 (fun h => hrU (h ▸ hzU)) hne (Finset.mem_insert_of_mem hzU))
  have hrc1 : [r, c1] <:+: c := ⟨[], c', by rw [hcc]; rfl⟩
  have huse : UsesEdge (c ++ (E.lcQs σ σ').reverse.tail) r c1 :=
    Or.inl (hrc1.trans (List.prefix_append _ _).isInfix)
  have hqσc : E.qi σ ∉ c := by
    intro h
    exact hcU _ h (fun h' => hrQ (h' ▸ lm_qσ_mem S)) (lm_qσ_ne S)
      (Finset.mem_insert_of_mem lm_σ_U)
  obtain ⟨P, hP, hPU, hgood⟩ := E.lm_chain_main S ⟨m - 1, by omega⟩ hcc hcP lm_σ'_U S.ends_R.2
    lm_σ_U hqσc hcU SD hW hK (u0 := r) (v0 := c1) (a := r) (b := c1)
    ((hK r c1).2 (Or.inr (Or.inl hrc1))) ⟨0, rfl⟩
    (hface _ (E.lc_onFace_qi SD S.Q_R hσ hσ' hKU le_rfl hσ.le)) ⟨0, rfl⟩ (Or.inl ⟨rfl, rfl⟩)
    ⟨_, hfull, huse⟩
    (fun z hz hzX => by
      rcases hzX with hzQ | hzs
      · exact hface z (lm_face_Q SD S hKU hz hzQ)
      · exact hface z (hseg z hz hzs))
  have hT : ∀ x, x ∈ P.reverse ↔ x ∈ P := fun x => List.mem_reverse
  refine ⟨P.reverse, hP.reverse, fun x hx => ?_, (hgood _ hT).1, (hgood _ hT).2⟩
  rcases E.mem_lcU.1 (hPU x (List.mem_reverse.1 hx)) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- **终点侧的特殊处理**（一个锚点）。 -/
theorem local_end {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r}) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧
      E.LGood R {r} T ∧ E.LSeg R {r} T ⟨m + 1, by omega⟩ := by
  have hr1 : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr1
  obtain ⟨hrR, hrQ, hrω⟩ := S.A_disj r hr1
  have hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q := fun x hx hxr => (hl0p x hx hxr).2.2
  have hσ := S.lt
  have hσ' := S.lt_len
  have hσl : σ < E.Q.length := by omega
  obtain ⟨c, hcdef⟩ : ∃ c, c = E.lcEnd l0 σ := ⟨_, rfl⟩
  have hcP : E.D.Γ.IsPathFT c r (E.qi σ) := hcdef ▸ E.lcEnd_isPathFT hl0 hrQ hl0Q hσl
  have hrU : r ∉ E.lcU σ σ' R := lm_A_not_U S hr1
  have hcU : ∀ y ∈ c, y ≠ r → y ≠ E.qi σ → y ∉ insert r (E.lcU σ σ' R) := by
    intro y hy hyr hyσ
    rw [Finset.mem_insert, not_or]
    refine ⟨hyr, ?_⟩
    rw [hcdef, E.mem_lcEnd hσl] at hy
    rcases hy with hy | ⟨j, hj1, rfl⟩
    · exact lm_not_U S (hl0p y hy hyr).1 (hl0p y hy hyr).2.2
    · have : j ≠ σ := fun h => hyσ (h ▸ rfl)
      exact lm_qi_not_U S (by omega) (Or.inl (by omega))
  obtain ⟨SD, hW, hK⟩ := E.lm_chain_setup S hcP lm_σ_U
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W :=
    fun x hx => (hW x).2 (Or.inl (Finset.mem_insert_of_mem hx))
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 (Or.inl ⟨h, Finset.mem_insert_of_mem hx,
      Finset.mem_insert_of_mem hy⟩)
  have hnd : c.Nodup := hcP.1.nodup
  have hint : ∀ x y z, [x, y, z] <:+: c → y ∉ insert r (E.lcU σ σ' R) := by
    intro x y z h
    have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
    have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
    exact hcU y (hyz.subset (by simp)) (ELoc.infix_ne_head hnd hxy hcP.2.1)
      (ELoc.infix_ne_last hnd hyz hcP.2.2)
  obtain ⟨c1, c', hcc⟩ : ∃ c1 c', c = r :: c1 :: c' := by
    have h2 := hcP.two_le_length (fun h => hrU (h ▸ lm_σ_U))
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hcP.2.1
    rw [ht] at h2
    match t, h2 with
    | c1 :: c', _ => exact ⟨c1, c', ht⟩
  obtain ⟨d, hd⟩ := E.lcEnd_rev hl0 hσl
  rw [← hcdef] at hd
  have hpσ : [E.prev σ, E.qi σ] <:+: c := by
    have h : [E.qi σ, E.prev σ] <:+: c.reverse := by rw [hd]; exact ⟨[], d, rfl⟩
    exact List.reverse_infix.1 (by simpa using h)
  -- 外面：从 `(qi σ', prev σ')` 沿 `Q` 倒走到 `(qi σ, prev σ)`，再沿链倒走到 `(c1, r)`
  have hK' : ∀ k, σ ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k) := by
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1
    · exact (hK _ _).2 (Or.inr (Or.inr hpσ))
    · exact hKU _ _ (E.lc_qi_mem S.Q_R hk1.le hk2) (E.lc_prev_mem S.Q_R hk1 hk2)
        (E.adj_prev (by omega))
  have hqw := E.lc_qwalk SD hσ' hσ.le hK' (σ' - σ) le_rfl
  rw [show σ' - (σ' - σ) = σ by omega] at hqw
  have hw1 : (E.D.Γ.restrict SD).DartOnFace (E.qi σ') (E.prev σ') (E.qi σ) (E.prev σ) :=
    ⟨σ' - σ, hqw⟩
  have hw2 : (E.D.Γ.restrict SD).DartOnFace (E.qi σ) (E.prev σ) c1 r := by
    refine ELoc.dartOnFace_walk _ d (E.qi σ) (E.prev σ) (fun x y z h => ?_) _ _ ?_
    · have h2 : [x, y, z] <:+: c.reverse := by rw [hd]; exact h
      have h' : [z, y, x] <:+: c := List.reverse_infix.1 (by simpa using h2)
      exact (lm_chain_rot SD hK hnd hint h').2
    · rw [← hd]
      have h := (List.reverse_infix (l₁ := [r, c1]) (l₂ := c)).2 ⟨[], c', by rw [hcc]; rfl⟩
      simpa using h
  have hw := (E.D.Γ.restrict SD).dartOnFace_trans hw1 hw2
  have hrf : (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') r := by
    obtain ⟨N, hN⟩ := hw
    exact ⟨N + 1, by show ((E.D.Γ.restrict SD).dartSeq _ _ (N + 1)).1 = r; rw [lm_dart_succ _ hN]⟩
  -- 第 `m+1` 段露出的点：穿过不在局部图中的边 `ω – qi (len-1)`
  have hseg : ∀ z ∈ R, z ∈ E.D.seg ⟨m + 1, by omega⟩ →
      (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
    intro z hz hzs
    have hm0 := E.lc_merged_q0 SD S.Q_R hσ hσ' hKU hUW
    have hms := PGraph.Merged.step hm0
    rw [E.qi_zero, lm_t_rot (i := m) (j := m + 1) (by omega) (by omega) rfl] at hms
    have hnK : ¬ SD.K E.D.ω (E.D.t ⟨m + 1, by omega⟩) := by
      intro h
      rcases (hK _ _).1 h with ⟨-, hω, -⟩ | h
      · rcases Finset.mem_insert.1 hω with h | h
        · exact hrω h.symm
        · exact lm_ω_not_U S h
      · rw [← E.qi_last] at h
        exact E.lcEnd_not_usesEdge hl0 hrQ hrω hl0Q hσl (hcdef ▸ h)
    have hmc := PGraph.Merged.cross hms hnK
    exact lm_face_of_merged SD S hUW hKU (E.D.Γ.adj_symm (E.D.t_adj _)) hmc hz hzs.2
  -- Ozeki 的路：链接上 `qi σ, …, qi σ'`
  have hcH := lm_chain_path SD hW hK hcP
  have hqH := (E.lc_qseg_path SD S.Q_R hσ hσ' hKU hUW).reverse
  rw [List.reverse_reverse] at hqH
  have hfull := PGraph.isPathFT_append _ hcH hqH (by
    intro z hz1 hz2
    have hzU : z ∈ E.lcU σ σ' R := by
      obtain ⟨j, hj1, hj2, rfl⟩ := (E.mem_lcQs hσ').1 hz2
      exact E.lc_qi_mem S.Q_R hj1 hj2
    by_contra hne
    exact hcU z hz1 (fun h => hrU (h ▸ hzU)) hne (Finset.mem_insert_of_mem hzU))
  have hrc1 : [r, c1] <:+: c := ⟨[], c', by rw [hcc]; rfl⟩
  have huse : UsesEdge (c ++ (E.lcQs σ σ').tail) c1 r :=
    Or.inr (hrc1.trans (List.prefix_append _ _).isInfix)
  have hqσ'c : E.qi σ' ∉ c := by
    intro h
    exact hcU _ h (fun h' => hrQ (h' ▸ lm_qσ'_mem S)) (lm_qσ_ne S).symm
      (Finset.mem_insert_of_mem lm_σ'_U)
  obtain ⟨P, hP, hPU, hgood⟩ := E.lm_chain_main S ⟨m + 1, by omega⟩ hcc hcP lm_σ_U S.ends_R.1
    lm_σ'_U hqσ'c hcU SD hW hK (u0 := E.qi σ') (v0 := E.prev σ') (a := c1) (b := r)
    (E.lc_adj0 SD S.Q_R hσ hσ' hKU) hrf ⟨0, rfl⟩ hw (Or.inr ⟨rfl, rfl⟩) ⟨_, hfull, huse⟩
    (fun z hz hzX => by
      rcases hzX with hzQ | hzs
      · exact lm_face_Q SD S hKU hz hzQ
      · exact hseg z hz hzs)
  refine ⟨P, hP, fun x hx => ?_, (hgood P (fun _ => Iff.rfl)).1, (hgood P (fun _ => Iff.rfl)).2⟩
  rcases E.mem_lcU.1 (hPU x hx) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

end ExtData

end GNW
