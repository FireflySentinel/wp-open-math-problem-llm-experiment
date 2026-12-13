module

public import GNW.Statement
public import GNW.TorusCylSpans
public import GNW.TorusFoldGlue

@[expose] public section

/-!
# 覆盖全盘的接线粘回成 Hamilton 圈（PROOF.md 4.1 的最后一步，`CylDisc` 版）

`M = ρ.toCMap`，盘 `CD.K`。投影 `p = CD.spnProj`（盘顶点 ↦ 半边的起点）。用 `Disc.isHamiltonian_of_glue`
（GNW/TorusFoldGlue.lean）：

* 盘内半边都是 `inl d`，投影成图的边 `d`；同两端的盘内半边只有一条（简单图中半边由两端决定）。
* 每个图顶点都是某个半边的起点（四连通图没有孤立点）。
* 同一原顶点的两个不同盘副本：它被切开（否则在盘中只有一份），各份都是端点（`CD.split`）。
* 端点 `i` 所在的原顶点恰有一个高份端点（`high_ex`、`high_all`）与一个低份端点（`low_ex`、`low_all`），
  其余端点是混合份，恰是平行配对的不动点（`pairing_fix_iff`），由 `hfix` 也是 `P` 的不动点。
* 端点连通由假设经 `p (t a) = (c (-a)).fst` 转过去。
-/

open SimpleGraph Function

namespace GNW.CMap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **粘回成 Hamilton 圈**：配对与平行配对有相同的不动点，覆盖全盘的接线、端点在配对与同一原顶点下
连通，则 `G` 有 Hamilton 圈。 -/
theorem CylDisc.isHamiltonian_of_spanning_fold (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian := by
  classical
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j, (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  -- 不是中心点的盘点都是某个 `inl e` 的尾
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  -- 盘内半边都是 `inl`
  have hdd : ∀ x, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  -- 端点的投影
  have hpt : ∀ j, CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  -- 被切开的原顶点处，半边不能既在扇区内又在扇区外
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    rintro d (⟨i, hi⟩ | ⟨k, hk⟩) hH hL
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  -- 图没有孤立点
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K ρ.toCMap_isSimple hZ) G CD.spnProj P F hF hspan
    ?_ ?_ ?_ ?_ ?_ ?_
  · -- 盘内半边投影成图的边
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  · -- 同两端的盘内半边只有一条
    intro d d' hd hd' h1 h2
    obtain ⟨e, rfl⟩ := hdd d hd
    obtain ⟨e', rfl⟩ := hdd d' hd'
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at h1
    rw [CD.spnProj_head_inl, CD.spnProj_head_inl] at h2
    exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  · -- 每个图顶点都有盘内副本
    intro x
    obtain ⟨w, hw⟩ := hconnG.exists_adj_of_two_le_card hcard x
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl ⟨(x, w), hw⟩), ?_, rfl⟩
    rw [hvl]
    exact hneω _
  · -- 两个不同副本都是端点
    intro v w hv hw hvw hp
    obtain ⟨d, rfl⟩ := hinl v hv
    obtain ⟨e, rfl⟩ := hinl w hw
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
    have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp
    by_cases hs : CA.Split d
    · obtain ⟨j, hj⟩ := CD.split d hs
      exact ⟨j, (hvl d).trans ((congrArg (CA.disc.apexIncl CD.c) hj).trans (ht j).symm)⟩
    · exact (hvw (by rw [hvl, hvl, CA.disc_vert_eq_of_not_split hs h1])).elim
  · -- 端点所在的原顶点恰有两个非不动的副本端点：高份与低份
    intro i
    have hsu : CA.Split (CD.c (-i)) := CD.term_split (-i)
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex (CD.c (-i)) hsu
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex (CD.c (-i)) hsu
    have hsdh : CA.Split dh := (CA.split_iff_of_vert_eq hdh).2 hsu
    have hsdl : CA.Split dl := (CA.split_iff_of_vert_eq hdl).2 hsu
    obtain ⟨jh, hjh⟩ := CD.split dh hsdh
    obtain ⟨jl, hjl⟩ := CD.split dl hsdl
    have hjhK : jh.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ jh.val ∧ jh.val < 2 * CD.Kk + CD.e1
      · exact hHL dh hsdh hH (CD.low jh hlow.1 hlow.2 dh hjh)
      · exact (CD.mixed jh (by omega) dh hjh).1 hH
    have hjlK : CD.Kk + CD.e1 ≤ jl.val ∧ jl.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : jl.val < CD.Kk
      · exact hHL dl hsdl (CD.high jl hhigh dl hjl) hL
      · exact (CD.mixed jl (by omega) dl hjl).2 hL
    have hvh : ρ.toCMap.vert (CD.c (-jh)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjh.symm).trans hdh
    have hvlo : ρ.toCMap.vert (CD.c (-jl)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjl.symm).trans hdl
    have hnfix : ∀ j : Fin (CD.m' + 1), P.π j ≠ j ↔
        (j.val < CD.Kk ∨ (CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1)) := by
      intro j
      have hj := j.isLt
      have hn := CD.hn
      rw [Ne, hfix j, CD.pairing_fix_iff j]
      constructor <;> intro h <;> omega
    have hne : jh ≠ jl := by
      rintro rfl
      omega
    rw [Finset.card_eq_two]
    refine ⟨jh, jl, hne, Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hP⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert (CD.c (-i)) :=
        (ρ.vert_eq_vert_iff _ _).2 ((hpt j).symm.trans (hp.trans (hpt i)))
      rcases (hnfix j).1 hP with hj' | hj'
      · have h1 := CD.high_all j hj' dh (hdh.trans hv.symm) hH
        have hjj : j = jh := neg_injective (CD.hcv (h1.symm.trans hjh))
        rw [hjj]
        exact Finset.mem_insert_self _ _
      · have h1 := CD.low_all j hj'.1 hj'.2 dl (hdl.trans hv.symm) hL
        have hjj : j = jl := neg_injective (CD.hcv (h1.symm.trans hjl))
        rw [hjj]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        exact ⟨(hpt jh).trans (((ρ.vert_eq_vert_iff _ _).1 hvh).trans (hpt i).symm),
          (hnfix _).2 (Or.inl hjhK)⟩
      · rw [Finset.mem_singleton.1 hj]
        exact ⟨(hpt jl).trans (((ρ.vert_eq_vert_iff _ _).1 hvlo).trans (hpt i).symm),
          (hnfix _).2 (Or.inr hjlK)⟩
  · -- 端点连通
    intro a b
    have hab := hconn a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpt y).trans (((ρ.vert_eq_vert_iff _ _).1 h).trans (hpt z).symm))

end GNW.CMap
