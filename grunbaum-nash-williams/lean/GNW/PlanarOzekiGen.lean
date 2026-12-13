module

public import GNW.PlanarOzekiII
public import GNW.PlanarOzekiSplit

@[expose] public section

/-!
# Ozeki 定理 2 (I) 的一般形式由 (I) 得到

`OzekiGProp`（GNW/PlanarOzekiSplit.lean）把 (I)、不指定边、指定外面上一点三种版本合在一起。
`ozekiG_step'`：`Q` 2 连通时 (I) 成立、点数更少的图满足一般形式，则 `Q` 满足一般形式。
`ozekiG_of_I_lt`：点数小于 `n` 的图都满足 (I)，则它们都满足一般形式
（Ozeki 主体里对子图 `H` 用"经过外面一点"的版本时用它）。
本文件不 import GNW.PlanarOzekiMain，GNW/PlanarOzekiMain.lean 可以 import 本文件。所有者：b 组 O。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma OzekiGProp.apply {Q : PGraph V} (h : OzekiGProp Q) {u0 v0 x y : V} (r : OzReq V)
    (h0 : Q.adj u0 v0) (hx : Q.OnFace u0 v0 x) (hy : y ∈ Q.verts) (hyf : Q.OnFace u0 v0 y)
    (hxy : x ≠ y) (hr : Q.ReqOn u0 v0 r) (hp : ∃ l, Q.IsPathFT l x y ∧ r.holds l) :
    ∃ l, Q.IsPathFT l x y ∧ r.holds l ∧ Q.IsTutte l.toFinset ∧
      Q.Controls l.toFinset {z | Q.OnFace u0 v0 z} :=
  h r h0 hx hy hyf hxy hr hp

lemma ozekiI_of_G {Q : PGraph V} (h : OzekiGProp Q) : OzekiIProp Q := by
  intro u0 v0 x y a b h0 hx hy hyf hxy hab hpath
  exact h.apply (OzReq.edge a b) h0 hx hy hyf hxy hab hpath

/-- 一步：`Q` 2 连通时 (I) 成立、点数更少的图满足一般形式时，`Q` 满足一般形式
（不指定边、指定外面上一点都由 (I) 得到；不是 2 连通时按割点拆分）。 -/
theorem ozekiG_step' (Q : PGraph V) (hI2 : Q.TwoConnected → OzekiIProp Q)
    (hsmall : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card → OzekiGProp Q') :
    OzekiGProp Q := by
  intro u0 v0 x y r h0 hx hy hyf hxy hrOn hpath
  obtain ⟨l0, hl0, hl0r⟩ := hpath
  have hxv : x ∈ Q.verts := hl0.first_mem_verts
  by_cases h3 : Q.verts.card < 3
  · -- 小情形：路本身经过全部顶点
    refine ⟨l0, hl0, hl0r, Q.tutte_controls_of_verts_subset ?_ _⟩
    have hsub : ({x, y} : Finset V) ⊆ Q.verts := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hxv
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have hcard2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    have heq : ({x, y} : Finset V) = Q.verts := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq]
    intro z hz
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hl0.first_mem
    · rw [Finset.mem_singleton.1 hz]; exact hl0.last_mem
  by_cases h2 : Q.TwoConnected
  · -- 2 连通：外面是圈
    cases r with
    | none =>
      obtain ⟨a, b, hab, hp⟩ := Q.twoConn_none_edge h2 h0 hx hy hxy
      obtain ⟨T, hT, -, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
      exact ⟨T, hT, trivial, hTt, hTc⟩
    | edge a b =>
      have hab : Q.DartOnFace u0 v0 a b := hrOn
      have hl0r' : UsesEdge l0 a b := hl0r
      exact hI2 h2 h0 hx hy hyf hxy hab ⟨l0, hl0, hl0r'⟩
    | vert w =>
      have hw : Q.OnFace u0 v0 w := hrOn
      by_cases hwx : w = x
      · obtain ⟨a, b, hab, hp⟩ := Q.twoConn_none_edge h2 h0 hx hy hxy
        obtain ⟨T, hT, -, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
        refine ⟨T, hT, ?_, hTt, hTc⟩
        show w ∈ T
        rw [hwx]; exact hT.first_mem
      · obtain ⟨a, b, hab, hwab, hp⟩ := Q.twoConn_vert_edge h2 h0 hx hy hxy hw hwx
        obtain ⟨T, hT, hTe, hTt, hTc⟩ := hI2 h2 h0 hx hy hyf hxy hab hp
        refine ⟨T, hT, ?_, hTt, hTc⟩
        show w ∈ T
        rcases hwab with rfl | rfl
        · exact hTe.mem_left
        · exact hTe.mem_right
  · -- 有割点或不连通：拆分（Ozeki Claim 1）
    obtain ⟨W, v, hW, hxW, hvW, hcard, hbd, hreach, hcase⟩ :=
      Q.exists_split h2 (by omega) hxv hy hxy (hl0.reachIn fun z hz => hl0.mem_verts hz)
    have hMx := Q.onFace_merged (Q.indData W hW) h0 hx
    rcases hcase with hyW | ⟨hxv', hyW, hconnQ⟩
    · -- 情形 1：`y` 与 `x` 在同一侧，路整个在这一侧
      have hl0W := path_mem_W hbd hl0 hxW hyW
      obtain ⟨x1, hK, hM, hconn, hnbr⟩ := side_setup hW hbd h0 hxW hyW hxy hreach hMx
      obtain ⟨T, hT, hTr, hTt, hTc⟩ :=
        (hsmall (Q.restrict (Q.indData W hW)) hcard).apply (u0 := x) (v0 := x1) (x := x) (y := y)
          r hK ⟨0, rfl⟩ hyW (side_onFace hW h0 hK hM hconn hnbr hyW (Q.onFace_merged _ h0 hyf))
          hxy (side_req hW h0 hK hM hconn hnbr hrOn hl0.isPath hl0W hl0r)
          ⟨l0, (Q.ind_isPathFT_iff W hW).2 ⟨hl0, hl0W⟩, hl0r⟩
      obtain ⟨hT', hTW⟩ := (Q.ind_isPathFT_iff W hW).1 hT
      have hS : T.toFinset ⊆ W := fun z hz => hTW z (List.mem_toFinset.1 hz)
      exact ⟨T, hT', hTr, lift_case1 hW h0 hK hM hconn hnbr hbd hS hTt hTc⟩
    · -- 情形 2：`y` 在另一侧，路经过割点 `v`
      have hW2 : insert v (Q.verts \ W) ⊆ Q.verts :=
        Finset.insert_subset (hW hvW) Finset.sdiff_subset
      have hbd2 : Q.Bdry (insert v (Q.verts \ W)) v := by
        intro p q hpq hp hq
        by_contra hpv
        have hpW : p ∉ W := by
          rcases Finset.mem_insert.1 hp with h | h
          · exact absurd h hpv
          · exact (Finset.mem_sdiff.1 h).2
        have hqW : q ∈ W := by
          by_contra hqW
          exact hq (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Q.adj_mem' hpq, hqW⟩))
        have hqv : q ≠ v := fun h => hq (h ▸ Finset.mem_insert_self _ _)
        exact hqv (hbd (Q.adj_symm hpq) hqW hpW)
      have hW12 : ∀ z, z ∈ W → z ∈ insert v (Q.verts \ W) → z = v := by
        intro z hz hz2
        rcases Finset.mem_insert.1 hz2 with h | h
        · exact h
        · exact absurd hz (Finset.mem_sdiff.1 h).2
      have hy2 : y ∈ insert v (Q.verts \ W) :=
        Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hy, hyW⟩)
      have hcard2 : (insert v (Q.verts \ W)).card < Q.verts.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hW2]
        exact ⟨x, hxv, fun h => hxv' (hW12 x hxW h)⟩
      have hvy : v ≠ y := fun h => hyW (h ▸ hvW)
      have hvl0 : v ∈ l0 := by
        by_contra hvl
        exact hyW (pathFT_mem_W hbd hl0 hxW
          (fun z hz hzv => hvl (hzv ▸ mem_of_mem_dropLast' hz)) y hl0.last_mem)
      obtain ⟨l₁, l₂, hl0e, hP1, hP2⟩ := hl0.exists_split hvl0
      have hnd := hl0.isPath.nodup
      rw [hl0e] at hnd
      have hv1 : v ∉ l₁ := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
      have hv2 : v ∉ l₂ := (List.nodup_cons.1 (hnd.sublist (List.sublist_append_right _ _))).1
      have hP1W : ∀ z ∈ l₁ ++ [v], z ∈ W := pathFT_mem_W hbd hP1 hxW (by
        rw [List.dropLast_concat]; intro z hz hzv; exact hv1 (hzv ▸ hz))
      have hP2W : ∀ z ∈ v :: l₂, z ∈ insert v (Q.verts \ W) := by
        have h := pathFT_mem_W hbd2 hP2.reverse hy2 (by
          rw [List.reverse_cons, List.dropLast_concat]
          intro z hz hzv; exact hv2 (hzv ▸ List.mem_reverse.1 hz))
        intro z hz; exact h z (List.mem_reverse.2 hz)
      -- 要求分到两侧之一
      rw [hl0e] at hl0r
      obtain ⟨r1, r2, hr1, hr2, hrOn1, hrOn2, hrr⟩ : ∃ r1 r2 : OzReq V,
          r1.holds (l₁ ++ [v]) ∧ r2.holds (v :: l₂) ∧ Q.ReqOn u0 v0 r1 ∧ Q.ReqOn u0 v0 r2 ∧
          (r1 = r ∨ r2 = r) := by
        rcases OzReq.holds_split hl0r with h | h
        · exact ⟨r, .none, h, trivial, hrOn, trivial, Or.inl rfl⟩
        · exact ⟨.none, r, trivial, h, trivial, hrOn, Or.inr rfl⟩
      -- 两侧的外面：`G1` 在 `x` 处，`G2` 在 `v` 处
      obtain ⟨x1, hK1, hM1, hconn1, hnbr1⟩ := side_setup hW hbd h0 hxW hvW hxv' hreach hMx
      -- `v` 在 `G1` 的外面上：从外面上的 `y`（在 `W` 外）走回 `x`，第一次进入 `W` 的点是 `v`
      have hMv1 : ∃ p, Q.Merged (Q.indData W hW) u0 v0 p v := by
        obtain ⟨p, hp⟩ := Q.onFace_merged (Q.indData W hW) h0 hyf
        exact Q.merged_exit (Q.indData W hW) h0 hbd
          (hl0.reverse.reachIn (A := ↑Q.verts) fun z hz => hl0.mem_verts (List.mem_reverse.1 hz))
          hxW p hp hyW
      have hMv : ∃ p, Q.Merged (Q.indData (insert v (Q.verts \ W)) hW2) u0 v0 p v := by
        obtain ⟨p, hp⟩ := Q.onFace_merged (Q.indData (insert v (Q.verts \ W)) hW2) h0 hx
        exact Q.merged_exit (Q.indData (insert v (Q.verts \ W)) hW2) h0 hbd2
          (hl0.reachIn (A := ↑Q.verts) fun z hz => hl0.mem_verts hz) hy2 p hp
          (fun h => hxv' (hW12 x hxW h))
      obtain ⟨v1, hK2, hM2, hconn2, hnbr2⟩ := side_setup hW2 hbd2 h0 (Finset.mem_insert_self _ _)
        hy2 hvy (fun z hz => hconnQ v (hW hvW) z (hW2 hz)) hMv
      obtain ⟨T1, hT1, hT1r, hT1t, hT1c⟩ :=
        (hsmall (Q.restrict (Q.indData W hW)) hcard).apply (u0 := x) (v0 := x1) (x := x) (y := v)
          r1 hK1 ⟨0, rfl⟩ hvW (side_onFace hW h0 hK1 hM1 hconn1 hnbr1 hvW hMv1)
          hxv' (side_req hW h0 hK1 hM1 hconn1 hnbr1 hrOn1 hP1.isPath hP1W hr1)
          ⟨_, (Q.ind_isPathFT_iff W hW).2 ⟨hP1, hP1W⟩, hr1⟩
      obtain ⟨T2, hT2, hT2r, hT2t, hT2c⟩ :=
        (hsmall (Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)) hcard2).apply
          (u0 := v) (v0 := v1) (x := v) (y := y)
          r2 hK2 ⟨0, rfl⟩ hy2 (side_onFace hW2 h0 hK2 hM2 hconn2 hnbr2 hy2 (Q.onFace_merged _ h0 hyf))
          hvy (side_req hW2 h0 hK2 hM2 hconn2 hnbr2 hrOn2 hP2.isPath hP2W hr2)
          ⟨_, (Q.ind_isPathFT_iff (insert v (Q.verts \ W)) hW2).2 ⟨hP2, hP2W⟩, hr2⟩
      obtain ⟨hT1', hT1W⟩ := (Q.ind_isPathFT_iff W hW).1 hT1
      obtain ⟨hT2', hT2W⟩ := (Q.ind_isPathFT_iff (insert v (Q.verts \ W)) hW2).1 hT2
      have hT := Q.isPathFT_append hT1' hT2' (fun z h1 h2 => hW12 z (hT1W z h1) (hT2W z h2))
      refine ⟨T1 ++ T2.tail, hT, ?_, ?_⟩
      · rcases hrr with rfl | rfl
        · exact hT1r.mono (List.prefix_append _ _).isInfix
        · exact hT2r.mono (suffix_append_tail hT1'.2.2 hT2'.2.1).isInfix
      · have hvT : v ∈ (T1 ++ T2.tail).toFinset :=
          List.mem_toFinset.2 (List.mem_append_left _ hT1'.last_mem)
        obtain ⟨t2, ht2⟩ := List.head?_eq_some_iff.1 hT2'.2.1
        have hvt : v ∉ t2 := by
          have h := hT2'.isPath.nodup; rw [ht2] at h; exact (List.nodup_cons.1 h).1
        have hc1 : ∀ z ∈ (Q.restrict (Q.indData W hW)).verts,
            z ∈ T1.toFinset ↔ z ∈ (T1 ++ T2.tail).toFinset := by
          intro z hz
          rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, ht2, List.tail_cons]
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · exfalso
              have hz2 := hT2W z (by rw [ht2]; exact List.mem_cons_of_mem _ h)
              have hzv := hW12 z hz hz2
              rw [hzv] at h; exact hvt h
        have hc2 : ∀ z ∈ (Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).verts,
            z ∈ T2.toFinset ↔ z ∈ (T1 ++ T2.tail).toFinset := by
          intro z hz
          rw [List.mem_toFinset, List.mem_toFinset, List.mem_append, ht2, List.tail_cons,
            List.mem_cons]
          constructor
          · rintro (h | h)
            · rw [h]; exact Or.inl hT1'.last_mem
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (hW12 z (hT1W z h) hz)
            · exact Or.inr h
        rw [(Q.restrict (Q.indData W hW)).isTutte_congr hc1] at hT1t
        rw [(Q.restrict (Q.indData W hW)).controls_congr hc1] at hT1c
        rw [(Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).isTutte_congr hc2] at hT2t
        rw [(Q.restrict (Q.indData (insert v (Q.verts \ W)) hW2)).controls_congr hc2] at hT2c
        apply Q.tutte_controls_of_forall
        intro u hu
        have huS := (Finset.mem_sdiff.1 hu).2
        by_cases huW : u ∈ W
        · exact lift_side hW h0 hK1 hM1 hconn1 hnbr1 hbd (Or.inl hvT) hT1t hT1c
            (Finset.mem_sdiff.2 ⟨huW, huS⟩)
        · have huW2 : u ∈ insert v (Q.verts \ W) :=
            Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hu).1, huW⟩)
          exact lift_side hW2 h0 hK2 hM2 hconn2 hnbr2 hbd2 (Or.inl hvT) hT2t hT2c
            (Finset.mem_sdiff.2 ⟨huW2, huS⟩)

/-- 点数小于 `n` 的图都满足 (I)，则它们都满足一般形式（含不指定边、指定外面上一点两种版本）。 -/
theorem ozekiG_of_I_lt (n : ℕ) (h : ∀ Q : PGraph V, Q.verts.card < n → OzekiIProp Q) :
    ∀ Q : PGraph V, Q.verts.card < n → OzekiGProp Q := by
  suffices key : ∀ m, ∀ Q : PGraph V, Q.verts.card = m → m < n → OzekiGProp Q from
    fun Q hQ => key _ Q rfl hQ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Q hQ hmn
    exact ozekiG_step' Q (fun _ => h Q (by omega))
      (fun Q' hQ' => ih _ (by omega) Q' rfl (by omega))

/-- 同上，归纳假设取 `ozeki_I_twoConnected` 的形式（`R Q` 处放 `OzekiIIaProp Q ∧ OzekiIIbProp Q`）。 -/
theorem ozekiG_of_IH {P : PGraph V} {R : PGraph V → Prop}
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiIProp Q ∧ R Q) :
    ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q :=
  ozekiG_of_I_lt _ fun Q hQ => (hIH Q hQ).1

end PGraph

end GNW
