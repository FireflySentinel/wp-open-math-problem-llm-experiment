module

public import GNW.PlanarTYTile

@[expose] public section

/-!
# Thomas–Yu (2.6) 的证明：第一步与最后的核对

* `ty_step1`：`G - S` 中用 Ozeki (I) 取从 `c_0` 到 `c_{j+1}` 过 `f` 的路 `T`，得到 `TYSet`
  （(T2) 中与 `S` 相邻的点在 `G - S` 的外面上，由 `tyf_merged_around`、`merged_onFace` 得到）。
* `L = T ++ tile j`：从 `c_0` 到 `c_i` 的路；`fin_tutte_controls`：它是 Tutte 集并控制
  `c_i..c_n`。核对时 `G - L` 的分支或在某个路上的组的区域内（用 `comp_att_restrict` 化到组的
  诱导子图，用组路的性质），或是 `G - R` 的分支、在 `S` 上至多一个附着点（用 (T1)(T2)）。
所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

/-! ## 组路的点 -/

lemma fin_arc_sub {m : ℕ} (hm : X.IsCut m) (him : X.i < m) {z : V}
    (hz : z ∈ X.arc (X.nxt m) m) : z ∈ X.S := by
  obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 hz
  have := (X.nxt_cut hm him).2
  exact X.c_mem_S (by omega) (by have := hm.2.1; omega)

lemma fin_pathOf_mem (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {z : V} (hz : z ∈ X.pathOf m) : z ∈ X.arc (X.nxt m) m ∨ z ∈ X.GComp (X.nxt m) m := by
  have hs := X.pathOf_spec hm him hg hJ
  have hW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
  have hU : z ∉ X.U (X.nxt m) m := fun h => hs.2.1 z h hz
  rcases X.mem_Wg.1 hW with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hU

lemma GComp_not_R {a m : ℕ} {z : V} (h : z ∈ X.GComp a m) : z ∉ X.R :=
  (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).2

/-! ## 拼成的路 -/

/-- 拼成的路：`T` 接 `tile j`。 -/
noncomputable def L : List V := X.T ++ X.tile X.j

lemma mem_L {z : V} : z ∈ X.L ↔ z ∈ X.T ∨ z ∈ X.tile X.j := by
  unfold L; exact List.mem_append

lemma mem_L_toFinset {z : V} : z ∈ X.L.toFinset ↔ z ∈ X.T ∨ z ∈ X.tile X.j := by
  rw [List.mem_toFinset]; exact X.mem_L

lemma tile_not_T (hJ : X.GrpOK) {z : V} (hz : z ∈ X.tile X.j) : z ∉ X.T := by
  intro hT
  have hS := X.T_not_S hT
  rcases (X.tile_spec hJ X.cut_j).2.1 z hz with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
  · exact hS (X.c_mem_S hy.1 hy.2.1)
  · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
    · exact hS (X.fin_arc_sub hm' him' h)
    · exact X.GComp_not_R h (X.mem_R.2 (Or.inr hT))

theorem L_path (hJ : X.GrpOK) : P.IsPathFT X.L (X.c 0) (X.c X.i) :=
  P.tyf_isPathFT_append_edge X.hT (X.tile_spec hJ X.cut_j).1 (P.adj_symm (X.c_adj X.j))
    (fun _ hz hz' => X.tile_not_T hJ hz' hz)

theorem L_usesEdge (hJ : X.GrpOK) : UsesEdge X.L (X.c X.j) (X.c (X.j + 1)) := by
  have h := usesEdge_append_of_getLast_head X.hT.getLast? (X.tile_spec hJ X.cut_j).1.head?
  exact h.symm

/-! ## 路上的组 -/

/-- 分点 `m` 有组，且组路整个在 `tile j` 上。 -/
def OnTile (m : ℕ) : Prop :=
  X.IsCut m ∧ X.i < m ∧ (X.grp m).Nonempty ∧ ∀ z ∈ X.pathOf m, z ∈ X.tile X.j

/-- 分点 `m'` 有组时，其组路在 `tile j` 上。 -/
lemma onTile_of_cut (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty) :
    X.OnTile m := by
  refine ⟨hm, him, hg, ?_⟩
  rcases (X.tile_spec hJ X.cut_j).2.2 m hm.1 hm.2.1 with ⟨-, -, hh⟩ | ⟨m'', -, -, -, hg'', h1, h2, -⟩
  · exact hh him hg
  · exact absurd hm (X.not_cut_inside hg'' h1 h2)

/-- 路上的组的区域与 `L` 的交恰是组路与 `U`。 -/
lemma fin_inter (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) :
    X.L.toFinset ∩ X.Wg (X.nxt m) m = (X.pathOf m).toFinset ∪ X.U (X.nxt m) m := by
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  have tspec := X.tile_spec hJ X.cut_j
  have hnm := X.nxt_lt (show 0 < m by omega)
  ext z
  rw [Finset.mem_inter, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  constructor
  · rintro ⟨hzL, hzW⟩
    rcases X.mem_L.1 hzL with hzT | hzt
    · right
      rcases X.mem_Wg.1 hzW with h | h | h
      · exact absurd (X.fin_arc_sub hcut him h) (X.T_not_S hzT)
      · exact absurd (X.mem_R.2 (Or.inr hzT)) (X.GComp_not_R h)
      · exact h
    · left
      rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · have hyS : X.c y ∈ X.S := X.c_mem_S hy.1 hy.2.1
        rcases X.mem_Wg.1 hzW with h | h | h
        · obtain ⟨t, ht1, ht2, ht⟩ := X.mem_arc.1 h
          have hty : t = y := (X.c_eq_iff (by have := hcut.2.1; omega) hy.2.1).1 ht
          subst hty
          rcases Nat.lt_or_ge (X.nxt m) t with h1 | h1
          · rcases Nat.lt_or_ge t m with h2 | h2
            · exact absurd hy (X.not_cut_inside hg h1 h2)
            · have : t = m := by omega
              subst this; exact hs.1.last_mem
          · have : t = X.nxt m := by omega
            rw [this]; exact hs.1.first_mem
        · exact absurd (X.mem_R.2 (Or.inl hyS)) (X.GComp_not_R h)
        · exact absurd hyS (X.T_not_S (X.U_sub_T h))
      · by_cases hmm : m' = m
        · subst hmm; exact hz'
        · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with hA | hG
          · rcases X.mem_Wg.1 hzW with hA2 | hG2 | hU2
            · obtain ⟨t, ht1, ht2, rfl⟩ := X.mem_arc.1 hA
              obtain ⟨s, hs1, hs2, hst⟩ := X.mem_arc.1 hA2
              have hm'j := hm'.2.1
              have hmj := hcut.2.1
              have hts : s = t := (X.c_eq_iff (by omega) (by omega)).1 hst
              subst hts
              rcases Nat.lt_or_gt_of_ne hmm with hlt | hgt
              · have := X.cut_le_nxt hm' hg hlt
                have : s = X.nxt m := by omega
                rw [this]; exact hs.1.first_mem
              · have := X.cut_le_nxt hcut hg' hgt
                have : s = m := by omega
                rw [this]; exact hs.1.last_mem
            · exact absurd (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' hA))) (X.GComp_not_R hG2)
            · exact absurd (X.fin_arc_sub hm' him' hA) (X.T_not_S (X.U_sub_T hU2))
          · exfalso
            rcases X.mem_Wg.1 hzW with hA2 | hG2 | hU2
            · exact X.GComp_not_R hG (X.mem_R.2 (Or.inl (X.fin_arc_sub hcut him hA2)))
            · obtain ⟨-, h1, ⟨y0, hy0⟩, -, -⟩ := X.mem_GComp.1 hG
              obtain ⟨-, h1', -, h3', h4'⟩ := X.mem_GComp.1 hG2
              rcases Nat.lt_or_gt_of_ne hmm with hlt | hgt
              · have hle := X.cut_le_nxt hm' hg hlt
                apply h3'
                rw [Finset.eq_singleton_iff_unique_mem]
                have key : ∀ y ∈ X.SAtt z, y = X.nxt m := by
                  intro y hy
                  have a1 := Finset.mem_Icc.1 (h1 hy)
                  have a2 := Finset.mem_Icc.1 (h1' hy)
                  omega
                exact ⟨key y0 hy0 ▸ hy0, key⟩
              · have hle := X.cut_le_nxt hcut hg' hgt
                apply h4'
                rw [Finset.eq_singleton_iff_unique_mem]
                have key : ∀ y ∈ X.SAtt z, y = m := by
                  intro y hy
                  have a1 := Finset.mem_Icc.1 (h1 hy)
                  have a2 := Finset.mem_Icc.1 (h1' hy)
                  omega
                exact ⟨key y0 hy0 ▸ hy0, key⟩
            · exact X.GComp_not_R hG (X.mem_R.2 (Or.inr (X.U_sub_T hU2)))
  · rintro (hz | hz)
    · have hzW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
      exact ⟨X.mem_L.2 (Or.inr (hsub z hz)), hzW⟩
    · exact ⟨X.mem_L.2 (Or.inl (X.U_sub_T hz)), X.mem_Wg.2 (Or.inr (Or.inr hz))⟩

/-- 外圈 `c_i..c_n` 上不在 `R` 中的点只能是 `c_t`（`j + 1 < t < n`）。 -/
lemma fin_face_cases {w : V} (hw : w ∈ P.faceSeg X.u0 X.v0 X.i X.n) (hwR : w ∉ X.R) :
    ∃ t, X.j + 1 < t ∧ t < X.n ∧ w = X.c t := by
  obtain ⟨t, h1, h2, rfl⟩ := hw
  refine ⟨t, ?_, ?_, rfl⟩
  · by_contra h
    rcases Nat.lt_or_ge t (X.j + 1) with h3 | h3
    · exact hwR (X.mem_R.2 (Or.inl (X.c_mem_S h1 (by omega))))
    · have : t = X.j + 1 := by omega
      subst this
      exact hwR (X.mem_R.2 (Or.inr X.hT.last_mem))
  · by_contra h
    have : t = X.n := by omega
    subst this
    have h0 : X.c X.n ∈ X.T := by rw [X.c_n]; exact X.hT.first_mem
    exact hwR (X.mem_R.2 (Or.inr h0))

/-! ## 两种情形 -/

lemma fin_caseA (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) {u : V} (huW : u ∈ X.Wg (X.nxt m) m)
    (huL : u ∉ X.L.toFinset) :
    (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
  have hm' := hm
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  set a := X.nxt m with ha
  set Xb : Finset V := insert (X.c a) (insert (X.c m) (X.U a m)) with hXb
  have hXW : Xb ⊆ X.Wg a m := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc le_rfl (X.nxt_lt (by omega)).le))
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc (X.nxt_lt (by omega)).le le_rfl))
    · exact X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hbd : ∀ {x y : V}, P.adj x y → x ∈ (X.Jd a m).W → x ∉ Xb → (X.Jd a m).K x y :=
    fun hxy hx hxX => ⟨hxy, hx, X.Wg_closed hcut him hg hx hxX hxy⟩
  have hXL : Xb ⊆ X.L.toFinset := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.first_mem))
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.last_mem))
    · exact X.mem_L_toFinset.2 (Or.inl (X.U_sub_T hz))
  obtain ⟨hc, hatt⟩ := P.comp_att_restrict (X.Jd a m) Xb hXW hbd hXL
    (u := u) (Finset.mem_sdiff.2 ⟨huW, huL⟩)
  have e : X.L.toFinset ∩ (X.Jd a m).W = (X.pathOf m).toFinset ∪ X.U a m := X.fin_inter hJ hm'
  rw [e] at hc hatt
  have huS' : u ∈ (X.J a m).verts \ ((X.pathOf m).toFinset ∪ X.U a m) := by
    refine Finset.mem_sdiff.2 ⟨huW, fun h => huL ?_⟩
    have : u ∈ X.L.toFinset ∩ X.Wg a m := by rw [X.fin_inter hJ hm']; exact h
    exact (Finset.mem_inter.1 this).1
  refine ⟨?_, ?_⟩
  · rw [hatt]; exact hs.2.2.1 u huS'
  · rintro ⟨w, hw, hwF⟩
    rw [hatt]
    apply hs.2.2.2 u huS'
    have hwJ : w ∈ (X.J a m).comp ((X.pathOf m).toFinset ∪ X.U a m) u := by
      rw [hc] at hw; exact hw
    refine ⟨w, hwJ, ?_⟩
    have hwW : w ∈ X.Wg a m := (Finset.mem_sdiff.1 ((X.J a m).comp_subset _ _ hwJ)).1
    have hwL : w ∉ X.L.toFinset := P.not_mem_of_mem_comp hw
    rcases X.mem_Wg.1 hwW with h | h | h
    · obtain ⟨t, h1, h2, rfl⟩ := X.mem_arc.1 h
      exact Or.inl ⟨t, h1, h2, rfl⟩
    · exfalso
      have hwR := X.GComp_not_R h
      obtain ⟨t, ht1, ht2, rfl⟩ := X.fin_face_cases hwF hwR
      obtain ⟨hwv, -, hne, -, -⟩ := X.mem_GComp.1 h
      exact X.far_not_mem hwv hne ht1 ht2 (P.mem_comp_self hwv)
    · exact absurd (X.mem_L_toFinset.2 (Or.inl (X.U_sub_T h))) hwL

lemma fin_caseB (hJ : X.GrpOK) {u : V} (huv : u ∈ P.verts) (huL : u ∉ X.L.toFinset)
    (hno : ∀ m, X.OnTile m → u ∉ X.Wg (X.nxt m) m) :
    (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
  have tspec := X.tile_spec hJ X.cut_j
  have cov := tspec.2.2
  have huT : u ∉ X.T := fun h => huL (X.mem_L_toFinset.2 (Or.inl h))
  have hutile : u ∉ X.tile X.j := fun h => huL (X.mem_L_toFinset.2 (Or.inr h))
  have huS : u ∉ X.S := by
    intro hS
    obtain ⟨y, hy1, hy2, rfl⟩ := X.mem_S.1 hS
    rcases cov y hy1 hy2 with ⟨-, hin, -⟩ | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact hutile hin
    · exact hno m' ⟨hm', him', hg', hsub⟩ (X.mem_Wg.2 (Or.inl (X.c_mem_arc h1.le h2.le)))
  have huR : u ∈ P.verts \ X.R :=
    Finset.mem_sdiff.2 ⟨huv, fun h => (X.mem_R.1 h).elim huS huT⟩
  -- `S` 上的附着点都是路上的分点
  have hSA : ∀ y ∈ X.SAtt u, X.IsCut y ∧ X.c y ∈ X.tile X.j ∧
      (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile X.j) := by
    intro y hy
    obtain ⟨hy1, hy2, -⟩ := X.mem_SAtt.1 hy
    rcases cov y hy1 hy2 with h | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact h
    · exfalso
      have hcut' := (X.nxt_cut hm' him').1
      have hsubI := X.SAtt_sub_of_between hcut' hm' huR hy h1 h2
      apply hno m' ⟨hm', him', hg', hsub⟩
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hsubI, ⟨y, hy⟩, ?_, ?_⟩)))
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
  -- `S` 上至多一个附着点
  have hlt : ∀ p ∈ X.SAtt u, ∀ q ∈ X.SAtt u, p < q → False := by
    intro p hp q hq hpq
    obtain ⟨hcq, -, hgrpq⟩ := hSA q hq
    have hpi := (X.mem_SAtt.1 hp).1
    have hpg : p ∈ X.grp q := X.mem_grp.2 ⟨hpi, hpq, u, huR, hp, hq⟩
    have hg : (X.grp q).Nonempty := ⟨p, hpg⟩
    have hiq : X.i < q := by omega
    have hsub := hgrpq hiq hg
    have hnp : X.nxt q ≤ p := X.nxt_le_of_mem_grp hpg
    have hnq := X.nxt_lt (show 0 < q by omega)
    have hcutn := (X.nxt_cut hcq hiq).1
    have hS : X.SAtt u ⊆ Finset.Icc (X.nxt q) q := by
      intro y hy
      rw [Finset.mem_Icc]
      constructor
      · by_contra h
        exact hcutn.2.2 u huR y hy q hq ⟨by omega, hnq⟩
      · by_contra h
        exact hcq.2.2 u huR p hp y hy ⟨hpq, by omega⟩
    apply hno q ⟨hcq, hiq, hg, hsub⟩
    refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hS, ⟨q, hq⟩, ?_, ?_⟩)))
    · intro h; rw [h, Finset.mem_singleton] at hq; omega
    · intro h; rw [h, Finset.mem_singleton] at hp; omega
  have hcard1 : (X.SAtt u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rcases lt_trichotomy p q with h | h | h
    · exact (hlt p hp q hq h).elim
    · exact h
    · exact (hlt q hq p hp h).elim
  -- `att R u ⊆ L`，`L` 不碰 `u` 的分支
  have hattL : P.att X.R u ⊆ X.L.toFinset := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact X.mem_L_toFinset.2 (Or.inr (hSA y hy).2.1)
    · exact X.mem_L_toFinset.2 (Or.inl (X.TAtt_mem_T hpT))
  have hdisj : ∀ z ∈ X.L.toFinset, z ∉ P.comp X.R u := by
    intro z hz hzc
    have hzR : z ∉ X.R := P.not_mem_of_mem_comp hzc
    rcases X.mem_L_toFinset.1 hz with hzT | hzt
    · exact hzR (X.mem_R.2 (Or.inr hzT))
    · rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · exact hzR (X.mem_R.2 (Or.inl (X.c_mem_S hy.1 hy.2.1)))
      · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
        · exact hzR (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' h)))
        · apply hno m' (X.onTile_of_cut hJ hm' him' hg')
          have hSAz := X.SAtt_eq_of_mem_comp hzc
          obtain ⟨-, h1, h2, h3, h4⟩ := X.mem_GComp.1 h
          rw [hSAz] at h1 h2 h3 h4
          exact X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, h1, h2, h3, h4⟩)))
  obtain ⟨hcompeq, hatteq⟩ := P.tyf_comp_att_eq_of_att_subset huR hattL hdisj
  -- `att R u` 的大小
  have hsplit : P.att X.R u ⊆ (X.SAtt u).image X.c ∪ X.TAtt u := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
    · exact Finset.mem_union_right _ hpT
  have hcard : (P.att X.R u).card ≤ (X.SAtt u).card + (X.TAtt u).card :=
    (Finset.card_le_card hsplit).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  have hT1 : (X.TAtt u).card ≤ 3 := X.hT1 u huR
  rw [hatteq, hcompeq]
  refine ⟨?_, ?_⟩
  · rcases (X.SAtt u).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h, Finset.card_empty] at hcard; omega
    · have hT2 : (X.TAtt u).card ≤ 2 := by
        apply X.hT2 u huR
        obtain ⟨-, -, hpatt⟩ := X.mem_SAtt.1 hp
        obtain ⟨-, w, hw, hwp⟩ := P.mem_att.1 hpatt
        exact ⟨w, hw, Or.inl ⟨X.c p, X.c_mem_S (X.mem_SAtt.1 hp).1 (X.mem_SAtt.1 hp).2.1, hwp⟩⟩
      omega
  · rintro ⟨w, hw, hwF⟩
    obtain ⟨t, ht1, ht2, rfl⟩ := X.fin_face_cases hwF (P.not_mem_of_mem_comp hw)
    have hempty : X.SAtt u = ∅ := by
      by_contra hne
      exact X.far_not_mem huR (Finset.nonempty_iff_ne_empty.2 hne) ht1 ht2 hw
    have hT2 : (X.TAtt u).card ≤ 2 := X.hT2 u huR ⟨X.c t, hw, Or.inr ⟨t, ht1, ht2, rfl⟩⟩
    rw [hempty, Finset.card_empty] at hcard
    omega

/-- `L` 是 Tutte 集并控制 `c_i..c_n`。 -/
theorem fin_tutte_controls (hJ : X.GrpOK) :
    P.IsTutte X.L.toFinset ∧ P.Controls X.L.toFinset (P.faceSeg X.u0 X.v0 X.i X.n) := by
  have key : ∀ u ∈ P.verts \ X.L.toFinset, (P.att X.L.toFinset u).card ≤ 3 ∧
      ((∃ w ∈ P.comp X.L.toFinset u, w ∈ P.faceSeg X.u0 X.v0 X.i X.n) →
        (P.att X.L.toFinset u).card ≤ 2) := by
    intro u hu
    obtain ⟨huv, huL⟩ := Finset.mem_sdiff.1 hu
    by_cases h : ∃ m, X.OnTile m ∧ u ∈ X.Wg (X.nxt m) m
    · obtain ⟨m, hm, huW⟩ := h
      exact X.fin_caseA hJ hm huW huL
    · push_neg at h
      exact X.fin_caseB hJ huv huL h
  exact ⟨fun u hu => (key u hu).1, fun u hu hw => (key u hu).2 hw⟩

end TYSet

/-! ## 第一步：在 `G - S` 中取 `T` -/

/-- 删点子图的数据（与 `deleteVerts` 定义相同）。 -/
noncomputable def tyDelD (P : PGraph V) (Z : Finset V) : P.SubData where
  W := P.verts \ Z
  K := fun u v => P.adj u v ∧ u ∉ Z ∧ v ∉ Z
  K_symm := fun ⟨h, hu, hv⟩ => ⟨P.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨P.adj_mem h, hu⟩
  W_sub := Finset.sdiff_subset

lemma deleteVerts_eq_tyDelD (P : PGraph V) (Z : Finset V) :
    P.deleteVerts Z = P.restrict (P.tyDelD Z) := rfl


end PGraph

end GNW
