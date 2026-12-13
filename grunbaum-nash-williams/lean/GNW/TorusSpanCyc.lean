module

public import GNW.TorusFamily
public import GNW.TorusHamilton
public import GNW.Statement

@[expose] public section

/-!
# 生成的单圈圈组给出 Hamilton 圈

圈组 `A` 经过每个顶点且只有一个圈时，`A` 的半边连成 `G` 的 Hamilton 圈。
-/

namespace GNW

open SimpleGraph CMap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- 生成的单圈圈组给出 Hamilton 圈。 -/
theorem isHamiltonian_of_spanning_cyc (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    (hspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    (h1 : (ρ.toCMap.famCycles A).card = 1) : G.IsHamiltonian := by
  classical
  set M := ρ.toCMap with hMdef
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  -- 每个顶点处 A 的出半边
  have hout : ∀ u : V, ∃ d ∈ A, d.fst = u := by
    intro u
    obtain ⟨w, huw⟩ := hconnG.exists_adj_of_two_le_card hcard u
    obtain ⟨d, hd, hdv⟩ := hspan (M.vert (⟨(u, w), huw⟩ : G.Dart))
    exact ⟨d, hd, (ρ.vert_eq_vert_iff d _).1 hdv⟩
  have hin : ∀ u : V, ∃ d ∈ A, d.snd = u := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
    exact ⟨e, he, by rw [← hdu]; exact (ρ.head_eq_vert_iff e d).1 heu⟩
  have out_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.fst = d'.fst → d = d' := fun d hd d' hd' h =>
    hA.out_unique hd hd' ((ρ.vert_eq_vert_iff d d').2 h)
  have in_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.snd = d'.snd → d = d' := by
    intro d hd d' hd' h
    apply hA.in_unique hd hd'
    obtain ⟨e, -, he⟩ := hout d.snd
    have h2 : M.head d = M.vert e := (ρ.head_eq_vert_iff d e).2 he.symm
    have h3 : M.head d' = M.vert e := (ρ.head_eq_vert_iff d' e).2 (h.symm.trans he.symm)
    rw [h2, h3]
  -- 子图 H
  let R : V → V → Prop := fun u v => ∃ d ∈ A, d.fst = u ∧ d.snd = v
  let H : SimpleGraph V := SimpleGraph.fromRel R
  have hHG : H ≤ G := by
    intro u v huv
    rcases huv with ⟨-, ⟨d, -, rfl, rfl⟩ | ⟨d, -, rfl, rfl⟩⟩
    · exact d.adj
    · exact d.adj.symm
  have hnbr : ∀ u, (H.neighborSet u).ncard = 2 := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := hin u
    have hne : d.snd ≠ e.fst := by
      intro h
      have : e = d.symm := by
        ext
        · simp [h]
        · simp [heu, hdu]
      apply hA.α_not_mem d hd
      have : M.α d = e := by rw [this]; rfl
      rw [this]; exact he
    have hset : H.neighborSet u = {d.snd, e.fst} := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, H, SimpleGraph.fromRel_adj, R, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, ⟨d', hd', hfst, hsnd⟩ | ⟨d', hd', hfst, hsnd⟩⟩
        · left; rw [← hsnd, out_uniq d' hd' d hd (hfst.trans hdu.symm)]
        · right; rw [← hfst, in_uniq d' hd' e he (hsnd.trans heu.symm)]
      · rintro (rfl | rfl)
        · refine ⟨?_, Or.inl ⟨d, hd, hdu, rfl⟩⟩
          rw [← hdu]; exact d.adj.ne
        · refine ⟨?_, Or.inr ⟨e, he, rfl, heu⟩⟩
          rw [← heu]; exact e.adj.ne.symm
    rw [hset, Set.ncard_pair hne]
  -- H 连通：A 只有一个圈
  have hstep : ∀ d ∈ A, H.Reachable d.fst (M.famNext A d).fst ∧ M.famNext A d ∈ A := by
    intro d hd
    have hex : ∃ e ∈ A, M.vert e = M.head d := by
      obtain ⟨e, he, h⟩ := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
      exact ⟨e, he, h⟩
    have hspec : M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
      unfold CMap.famNext
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    refine ⟨?_, hspec.1⟩
    have hfst : (M.famNext A d).fst = d.snd := ((ρ.head_eq_vert_iff d _).1 hspec.2.symm).symm
    rw [hfst]
    exact SimpleGraph.Adj.reachable ⟨d.adj.ne, Or.inl ⟨d, hd, rfl, rfl⟩⟩
  have hiter : ∀ d ∈ A, ∀ k : ℕ, H.Reachable d.fst ((M.famNext A)^[k] d).fst ∧
      (M.famNext A)^[k] d ∈ A := by
    intro d hd k
    induction k with
    | zero => exact ⟨SimpleGraph.Reachable.refl _, hd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1', h2'⟩ := hstep _ ih.2
      exact ⟨ih.1.trans h1', h2'⟩
  have hconn : H.Connected := by
    have : Nonempty V := hconnG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨du, hdu, rfl⟩ := hout u
    obtain ⟨dv, hdv, rfl⟩ := hout v
    have hcu : M.famCycle A du ∈ M.famCycles A := Finset.mem_image_of_mem _ hdu
    have hcv : M.famCycle A dv ∈ M.famCycles A := Finset.mem_image_of_mem _ hdv
    have heq : M.famCycle A dv = M.famCycle A du :=
      Finset.card_le_one.1 h1.le _ hcv _ hcu
    have hmem : dv ∈ M.famCycle A du := by
      rw [← heq]; unfold CMap.famCycle; simp only [Finset.mem_filter]
      exact ⟨hdv, 0, rfl⟩
    unfold CMap.famCycle at hmem
    simp only [Finset.mem_filter] at hmem
    obtain ⟨-, k, hk⟩ := hmem
    have := (hiter du hdu k).1
    rw [hk] at this
    exact this
  exact isHamiltonian_of_twoRegular G H hHG hnbr hconn


end GNW
