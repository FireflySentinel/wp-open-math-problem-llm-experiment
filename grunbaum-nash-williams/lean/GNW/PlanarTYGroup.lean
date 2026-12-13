module

public import GNW.PlanarTYGeom

@[expose] public section

/-!
# Thomas–Yu (2.6) 的证明：每一组上的路

分点 `m`（`i < m`）有组时，记 `a = nxt m`。在组的诱导子图 `J a m` 中：
* 从半边 `(c_a, c_{a+1})` 出发的面游走前 `m - a` 步就是 `c_a..c_m`（这一段的边都保留，
  `tyf_restrict_faceSeq_seg`），所以这一段在 `J` 的这个面上；
* `U` 中的点也在这个面上：从 `T` 的一端（`c_0` 或 `c_{j+1}`，在原外面上）沿 `T` 走到它，
  途中的点都不在 `J` 中（`T ∩ Wg = U`，`|U| ≤ 2`，取不经过 `U` 中另一点的那一头），
  用 `tyf_merged_along`、`merged_onFace`；
* 于是 `|U| = 2`、`1` 时用 Ozeki (II-b)（`z₁ = z₂` 亦可），`U = ∅` 时用 Ozeki (I)（不指定边）；
  这两条作为假设 `GrpOK` 传入。
所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

/-! ## 组的区域与 `T` -/

lemma arc_sub_S {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V} (hz : z ∈ X.arc a m) :
    z ∈ X.S := by
  obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 hz
  exact X.c_mem_S (by omega) (by omega)

lemma GComp_not_T {a m : ℕ} {z : V} (hz : z ∈ X.GComp a m) : z ∉ X.T := fun hT =>
  (Finset.mem_sdiff.1 (X.mem_GComp.1 hz).1).2 (X.mem_R.2 (Or.inr hT))

/-- `T` 上落在组区域里的点都在 `U` 中。 -/
lemma mem_U_of_T_Wg {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V} (hT : z ∈ X.T)
    (hW : z ∈ X.Wg a m) : z ∈ X.U a m := by
  rcases X.mem_Wg.1 hW with h | h | h
  · exact absurd (X.arc_sub_S ha hm h) (X.T_not_S hT)
  · exact absurd hT (X.GComp_not_T h)
  · exact h

lemma c_mem_Wg {a m t : ℕ} (h1 : a ≤ t) (h2 : t ≤ m) : X.c t ∈ X.Wg a m :=
  X.mem_Wg.2 (Or.inl (X.c_mem_arc h1 h2))

lemma Jd_K_iff {a m : ℕ} {x y : V} :
    (X.Jd a m).K x y ↔ P.adj x y ∧ x ∈ X.Wg a m ∧ y ∈ X.Wg a m := Iff.rfl

lemma Jd_K_c {a m t : ℕ} (h1 : a ≤ t) (h2 : t < m) : (X.Jd a m).K (X.c t) (X.c (t + 1)) :=
  X.Jd_K_iff.2 ⟨X.c_adj t, X.c_mem_Wg h1 h2.le, X.c_mem_Wg (by omega) h2⟩

/-- 组的分支中的点仍在组的分支中。 -/
lemma mem_GComp_of_mem_comp {a m : ℕ} {w x : V} (hw : w ∈ X.GComp a m)
    (hx : x ∈ P.comp X.R w) : x ∈ X.GComp a m := by
  have h := X.mem_GComp.1 hw
  rw [X.mem_GComp, X.SAtt_eq_of_mem_comp hx]
  exact ⟨P.comp_subset _ _ hx, h.2⟩

lemma mem_Wg_of_mem_comp {a m : ℕ} {w x : V} (hw : w ∈ X.GComp a m)
    (hx : x ∈ P.comp X.R w) : x ∈ X.Wg a m :=
  X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp_of_mem_comp hw hx)))

/-! ## `J` 中的面游走与可达 -/

/-- `J a m` 中从半边 `(c_a, c_{a+1})` 出发的面游走，前 `m - a` 步就是外圈 `c_a..c_m`。 -/
lemma J_faceSeq {a m t : ℕ} (ht : a + t ≤ m) :
    (X.J a m).faceSeq (X.c a) (X.c (a + 1)) t = X.c (a + t) :=
  P.tyf_restrict_faceSeq_seg (X.Jd a m) X.u0 X.v0 (fun _ h1 h2 => X.Jd_K_c h1 h2) t ht

/-- 原图在 `Wg` 内的可达即 `J` 中的可达（`J` 是诱导子图）。 -/
lemma J_reachIn_of {a m : ℕ} {x y : V} (h : P.ReachIn ↑(X.Wg a m) x y) :
    (X.J a m).ReachIn ↑(X.Wg a m) x y := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail ⟨X.Jd_K_iff.2 ⟨hbc.1, hbc.2.1, hbc.2.2⟩, hbc.2.1, hbc.2.2⟩

/-- 沿外圈 `c_a..c_t` 在 `Wg` 内可达。 -/
lemma reach_arc {a m t : ℕ} (h1 : a ≤ t) (h2 : t ≤ m) :
    P.ReachIn ↑(X.Wg a m) (X.c a) (X.c t) := by
  induction t with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact P.reachIn_refl _ _
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]; exact P.reachIn_refl _ _
    · exact P.reachIn_trans (ih (by omega) (by omega))
        (P.reachIn_of_adj (X.c_adj t) (X.c_mem_Wg (by omega) (by omega)) (X.c_mem_Wg (by omega) h2))

/-- `U` 中的点在 `J` 中从 `c_a` 可达。 -/
lemma reach_U {a m : ℕ} {z : V} (hz : z ∈ X.U a m) :
    P.ReachIn ↑(X.Wg a m) (X.c a) z := by
  obtain ⟨w, hw, hzw⟩ := X.mem_U.1 hz
  obtain ⟨-, w', hw', hw'z⟩ := P.mem_att.1 (X.mem_TAtt.1 hzw).1
  have hG := X.mem_GComp.1 hw
  obtain ⟨y, hy⟩ := hG.2.2.1
  have hyI := Finset.mem_Icc.1 (hG.2.1 hy)
  obtain ⟨-, w'', hw'', hw''y⟩ := P.mem_att.1 (X.mem_SAtt.1 hy).2.2
  have hzW : z ∈ X.Wg a m := X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hsub : (↑(P.comp X.R w) : Set V) ⊆ ↑(X.Wg a m) := fun x hx => X.mem_Wg_of_mem_comp hw hx
  refine P.reachIn_trans (X.reach_arc hyI.1 hyI.2) ?_
  refine P.reachIn_trans (P.reachIn_of_adj (P.adj_symm hw''y) (X.c_mem_Wg hyI.1 hyI.2)
    (X.mem_Wg_of_mem_comp hw hw'')) ?_
  refine P.reachIn_trans (P.reachIn_mono hsub (P.reachIn_of_mem_comp hw'' hw')) ?_
  exact P.reachIn_of_adj hw'z (X.mem_Wg_of_mem_comp hw hw') hzW

/-! ## `Merged` 半边 -/

lemma merged_c_succ (D : P.SubData) (t : ℕ) : ∃ b, P.Merged D X.u0 X.v0 b (X.c (t + 1)) :=
  ⟨_, P.merged_dartSeq D X.u0 X.v0 t⟩

lemma merged_c_zero (D : P.SubData) : ∃ b, P.Merged D X.u0 X.v0 b (X.c 0) := by
  obtain ⟨b, hb⟩ := X.merged_c_succ D (X.n - 1)
  have hn : X.n - 1 + 1 = X.n := by have := X.hC.three_le; omega
  rw [hn, X.c_n] at hb
  exact ⟨b, hb⟩

/-- 沿路往前：起点是 `Merged` 半边之头，路上除终点外都被删去，则终点也是。 -/
lemma merged_of_path (D : P.SubData) {l : List V} {x y : V} (hp : P.IsPathFT l x y)
    (hx : ∃ b, P.Merged D X.u0 X.v0 b x) (hdrop : ∀ z ∈ l.dropLast, z ∉ D.W) :
    ∃ b, P.Merged D X.u0 X.v0 b y := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨L, rfl⟩ := List.head?_eq_some_iff.1 hp.2.1
  exact P.tyf_merged_along D X.hC.1 L b x hb hp.1.isChain hdrop y hp.2.2

/-- `U` 中的点是某个 `Merged` 半边之头：从 `T` 的一端沿 `T` 走到它，取不经过 `U` 中另一点的那一头。 -/
lemma merged_U {a m : ℕ} (ha : X.i ≤ a) (hm : m ≤ X.j) (hU : (X.U a m).card ≤ 2)
    {z : V} (hz : z ∈ X.U a m) : ∃ u, P.Merged (X.Jd a m) X.u0 X.v0 u z := by
  have hzT : z ∈ X.T := X.U_sub_T hz
  obtain ⟨T1, T2, hTeq, hp1, hp2⟩ := X.hT.exists_split hzT
  have hnd : (T1 ++ z :: T2).Nodup := hTeq ▸ X.hT.1.nodup
  obtain ⟨-, hnd2, hdisj⟩ := List.nodup_append.1 hnd
  have hzT2 : z ∉ T2 := (List.nodup_cons.1 hnd2).1
  have hnotW : ∀ y ∈ X.T, y ∉ X.U a m → y ∉ (X.Jd a m).W := fun y hy hyU hyW =>
    hyU (X.mem_U_of_T_Wg ha hm hy hyW)
  by_cases h1 : ∃ y ∈ T1, y ∈ X.U a m
  · -- 走 `T2` 一侧（从 `c_{j+1}` 反向走到 `z`）
    obtain ⟨y0, hy0T1, hy0U⟩ := h1
    refine X.merged_of_path (X.Jd a m) hp2.reverse (X.merged_c_succ (X.Jd a m) X.j) ?_
    intro y hy
    rw [List.reverse_cons, List.dropLast_concat, List.mem_reverse] at hy
    refine hnotW y (by rw [hTeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)) ?_
    intro hyU
    have hzy0 : z ≠ y0 := fun h => hdisj y0 hy0T1 z (List.mem_cons_self) h.symm
    have hzy : z ≠ y := fun h => hzT2 (h ▸ hy)
    have hy0y : y0 ≠ y := hdisj y0 hy0T1 y (List.mem_cons_of_mem _ hy)
    have h3 : ({z, y0, y} : Finset V) ⊆ X.U a m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({z, y0, y} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨z, y0, y, hzy0, hzy, hy0y, rfl⟩
    have := Finset.card_le_card h3
    omega
  · -- 走 `T1` 一侧（从 `c_0` 走到 `z`）
    refine X.merged_of_path (X.Jd a m) hp1 (X.merged_c_zero (X.Jd a m)) ?_
    intro y hy
    rw [List.dropLast_concat] at hy
    exact hnotW y (by rw [hTeq]; exact List.mem_append_left _ hy) (fun hyU => h1 ⟨y, hy, hyU⟩)

/-- `U` 中的点在 `J` 的面 `(c_a, c_{a+1})` 上。 -/
lemma U_onFace {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) {z : V} (hz : z ∈ X.U a m) :
    (X.J a m).OnFace (X.c a) (X.c (a + 1)) z := by
  obtain ⟨u, hu⟩ := X.merged_U ha hm hU hz
  obtain ⟨w, hw, hzw⟩ := X.mem_U.1 hz
  obtain ⟨-, w', hw', hw'z⟩ := P.mem_att.1 (X.mem_TAtt.1 hzw).1
  have hzW : z ∈ X.Wg a m := X.mem_Wg.2 (Or.inr (Or.inr hz))
  exact P.merged_onFace (X.Jd a m) X.hC.1 (X.Jd_K_c le_rfl ham)
    (P.merged_dartSeq (X.Jd a m) X.u0 X.v0 a) hu hzW
    ⟨w', X.Jd_K_iff.2 ⟨P.adj_symm hw'z, hzW, X.mem_Wg_of_mem_comp hw hw'⟩⟩
    (X.J_reachIn_of (X.reach_U hz))

/-! ## 外圈弧在 `J` 的面上 -/

lemma J_segInj {a m : ℕ} (ham : a ≤ m) (hm : m ≤ X.j) :
    (X.J a m).SegInj (X.c a) (X.c (a + 1)) 0 (m - a) := by
  intro s t _ hs _ ht h
  rw [X.J_faceSeq (t := s) (by omega), X.J_faceSeq (t := t) (by omega)] at h
  have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h
  omega

lemma arcSet_sub_faceSeg {a m : ℕ} (ham : a ≤ m) :
    X.ArcSet a m ⊆ (X.J a m).faceSeg (X.c a) (X.c (a + 1)) 0 (m - a) := by
  rintro z ⟨t, h1, h2, rfl⟩
  refine ⟨t - a, Nat.zero_le _, by omega, ?_⟩
  rw [X.J_faceSeq (t := t - a) (by omega)]
  congr 1; omega

lemma arcSet_sub_onFace {a m : ℕ} :
    X.ArcSet a m ⊆ {z | (X.J a m).OnFace (X.c a) (X.c (a + 1)) z} := by
  rintro z ⟨t, h1, h2, rfl⟩
  refine ⟨t - a, ?_⟩
  rw [X.J_faceSeq (t := t - a) (by omega)]
  congr 1; omega

lemma T_not_faceSeg {a m : ℕ} (ham : a ≤ m) (ha : X.i ≤ a) (hm : m ≤ X.j) {z : V}
    (hz : z ∈ X.T) : z ∉ (X.J a m).faceSeg (X.c a) (X.c (a + 1)) 0 (m - a) := by
  rintro ⟨t, -, ht, rfl⟩
  rw [X.J_faceSeq (t := t) (by omega)] at hz
  exact X.T_not_S hz (X.c_mem_S (by omega) (by omega))

/-- `|U| ≤ 2` 且非空时 `U = {z₁, z₂}`（可以 `z₁ = z₂`）。 -/
lemma U_eq_pair {a m : ℕ} (hU : (X.U a m).card ≤ 2) (hne : (X.U a m).Nonempty) :
    ∃ z₁ z₂, X.U a m = {z₁, z₂} := by
  obtain ⟨z₁, hz₁⟩ := hne
  by_cases h : ∃ z₂ ∈ X.U a m, z₂ ≠ z₁
  · obtain ⟨z₂, hz₂, hne⟩ := h
    refine ⟨z₁, z₂, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair_eq_two_iff.2 (Ne.symm hne)]; exact hU
  · refine ⟨z₁, z₁, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
    constructor
    · intro hx; by_contra hx'; exact h ⟨x, hx, hx'⟩
    · rintro rfl; exact hz₁

/-- 一般的组 `[a, m]`（`i ≤ a < m ≤ j`，`|U| ≤ 2`）上有满足 `GrpPathSpec` 的路。 -/
theorem grp_path_exists_aux0 {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) (hJ : TYIIbProp (X.J a m) ∧ TYI0Prop (X.J a m)) :
    ∃ l, (X.J a m).IsPathFT l (X.c a) (X.c m) ∧ (∀ z ∈ X.U a m, z ∉ l) ∧
      (X.J a m).IsTutte (l.toFinset ∪ X.U a m) ∧
      (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.ArcSet a m) := by
  have h0 : (X.J a m).adj (X.c a) (X.c (a + 1)) := X.Jd_K_c le_rfl ham
  have hend : (X.J a m).faceSeq (X.c a) (X.c (a + 1)) (m - a) = X.c m := by
    rw [X.J_faceSeq (t := m - a) (by omega)]; congr 1; omega
  rcases (X.U a m).eq_empty_or_nonempty with hE | hne
  · -- `U = ∅`：Ozeki (I)
    have hxy : X.c a ≠ X.c m := fun h => by
      have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h
      omega
    obtain ⟨l, hl, hT, hC⟩ := hJ.2 h0 ⟨0, rfl⟩ (X.c_mem_Wg ham.le le_rfl) ⟨m - a, hend⟩ hxy
      (X.J_reachIn_of (X.reach_arc ham.le le_rfl))
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · intro z hz; rw [hE] at hz; simp at hz
    · rw [hE, Finset.union_empty]; exact hT
    · rw [hE, Finset.union_empty]; exact hC.mono X.arcSet_sub_onFace
  · -- `U = {z₁, z₂}`：Ozeki (II-b)
    obtain ⟨z₁, z₂, hpair⟩ := X.U_eq_pair hU hne
    have hz₁ : z₁ ∈ X.U a m := by rw [hpair]; simp
    have hz₂ : z₂ ∈ X.U a m := by rw [hpair]; simp
    obtain ⟨l, hl, hl₁, hl₂, hT, hC⟩ := hJ.1 h0 (show (0 : ℕ) < m - a by omega)
      (X.J_segInj ham.le hm) (X.U_onFace ham ha hm hU hz₁)
      (X.U_onFace ham ha hm hU hz₂) (X.T_not_faceSeg ham.le ha hm (X.U_sub_T hz₁))
      (X.T_not_faceSeg ham.le ha hm (X.U_sub_T hz₂))
    rw [hend] at hl
    refine ⟨l, hl, ?_, ?_, ?_⟩
    · intro z hz
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [hpair]; exact hT
    · rw [hpair]; exact hC.mono (X.arcSet_sub_faceSeg ham.le)

/-- 组内 `Ex` 的点都在 `U` 中时，控制 `c_a..c_m` 即控制 `Ctl a m`。 -/
lemma controls_Ctl {a m : ℕ} {l : List V}
    (hEx : ∀ z ∈ X.Wg a m, z ∈ X.Ex → z ∈ X.U a m)
    (h : (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.ArcSet a m)) :
    (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.Ctl a m) := by
  unfold Ctl
  rw [controls_union]
  refine ⟨h, (X.J a m).controls_of_disjoint ?_⟩
  intro z hz hzJ
  have hzW : z ∈ X.Wg a m := (Finset.mem_sdiff.1 hzJ).1
  exact (Finset.mem_sdiff.1 hzJ).2 (Finset.mem_union_right _ (hEx z hzW hz))

/-- 一般的组 `[a, m]` 上有满足 `GrpPathSpec` 的路（组内 `Ex` 的点都在 `U` 中时）。 -/
theorem grp_path_exists_aux {a m : ℕ} (ham : a < m) (ha : X.i ≤ a) (hm : m ≤ X.j)
    (hU : (X.U a m).card ≤ 2) (hJ : TYIIbProp (X.J a m) ∧ TYI0Prop (X.J a m))
    (hEx : ∀ z ∈ X.Wg a m, z ∈ X.Ex → z ∈ X.U a m) : ∃ l, X.GrpPathSpec a m l := by
  obtain ⟨l, h1, h2, h3, h4⟩ := X.grp_path_exists_aux0 ham ha hm hU hJ
  exact ⟨l, h1, h2, h3, X.controls_Ctl hEx h4⟩

/-- 每一组上都有满足 `GrpPathSpec` 的路（组的诱导子图满足 (II-b) 与不指定边的 (I)，
组内 `Ex` 的点都在 `U` 中）。 -/
theorem grp_path_exists {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hJ : TYIIbProp (X.J (X.nxt m) m) ∧ TYI0Prop (X.J (X.nxt m) m))
    (hEx : ∀ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex → z ∈ X.U (X.nxt m) m) :
    ∃ l, X.GrpPathSpec (X.nxt m) m l := by
  have hga := X.mem_grp.1 (X.nxt_mem_grp hg)
  exact X.grp_path_exists_aux hga.2.1 hga.1 hm.2.1 (X.U_card hm him hg) hJ hEx

end TYSet

end PGraph

end GNW
