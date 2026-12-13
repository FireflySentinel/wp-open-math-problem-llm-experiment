module

public import GNW.TorusFiveDiscBuild

@[expose] public section

/-!
# 由形状造盘：外环条件与缩点（接 GNW/TorusFiveDiscBuild.lean）

`Shape.exists_pdisc`：有盘 `D : PDisc Rg.X (2h+2)`，点集为 `R` 加中心点 `ω`，`R` 内的相邻关系就是
普覆中的相邻，端点依次为 `Sh.term j`。
-/

open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

instance nT_neZero : NeZero Sh.nT := ⟨by have := Sh.hh; unfold nT; omega⟩

/-- 外环与辐条满足 `RingHyp`。 -/
noncomputable def ringHyp (Q : PGraph Rg.X) (hQ : ∀ u w, Q.adj u w ↔ Sh.E u w) :
    RingHyp Q (fun j : Fin Sh.nT => Sh.term j) where
  N := Sh.ringL.length
  hN := by have := Sh.ringL_length; omega
  r := Sh.rr
  r_per := Sh.rr_per
  r_inj := fun i j hi hj h => by
    rw [Sh.rr_eq_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h; exact h
  r_adj := fun i => (hQ _ _).2 (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  π := fun j => Sh.πr j
  π_mono := fun a b hab => Sh.πr_mono hab b.isLt
  π_lt := fun j => Sh.πr_lt j.isLt
  len := fun j => Sh.len j
  len_pos := fun j => Sh.len_pos j
  sp := fun j o => Sh.sp j o
  sp_zero := fun j => Sh.sp_zero j
  sp_len := fun j => by rw [Sh.sp_len, Sh.rr_πr j.isLt]
  sp_adj := fun j i hi => (hQ _ _).2 (Or.inr (Or.inl ⟨j, j.isLt, i, hi, Or.inl ⟨rfl, rfl⟩⟩))
  sp_int := fun j i h0 hi => by
    refine ⟨fun h => ?_, fun u hu => ?_⟩
    · have := (Sh.sp_inj j.isLt j.isLt (by omega) (by omega) h).2; omega
    · rcases (hQ _ _).1 hu with ⟨h1, -, -⟩ | ⟨j', hj', o', ho', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', h⟩
      · have := (Sh.sp_mem_R_iff j.isLt).1 h1; omega
      · obtain ⟨rfl, rfl⟩ := Sh.sp_inj j.isLt hj' hi.le ho'.le h1
        exact Or.inr h2
      · obtain ⟨rfl, rfl⟩ := Sh.sp_inj j.isLt hj' hi.le ho' h2
        exact Or.inl (by rw [h1]; rfl)
      · exfalso
        have hm : Sh.sp j i ∈ Sh.ringL := by
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact Sh.rr_mem _
        have := (Sh.sp_mem_ringL_iff j.isLt hi.le).1 hm; omega
  sp_off := fun j i hi k h => by
    have hm : Sh.sp j i ∈ Sh.ringL := by rw [show Sh.sp j i = Sh.rr k from h]; exact Sh.rr_mem _
    have := (Sh.sp_mem_ringL_iff j.isLt hi.le).1 hm; omega
  r_nb := fun i u hu => by
    have hpos := Sh.ringL_pos
    rcases (hQ _ _).1 hu with ⟨h1, -, -⟩ | ⟨j, hj, o, ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', h⟩
    · exact (Sh.ringL_disj_R (Sh.rr_mem i) h1).elim
    · exfalso
      have hm : Sh.sp j o ∈ Sh.ringL := by rw [← h1]; exact Sh.rr_mem _
      have := (Sh.sp_mem_ringL_iff hj ho.le).1 hm; omega
    · have hm : Sh.sp j (o + 1) ∈ Sh.ringL := by rw [← h2]; exact Sh.rr_mem _
      have ho1 := (Sh.sp_mem_ringL_iff hj ho).1 hm
      refine Or.inr (Or.inr ⟨⟨j, hj⟩, ?_, ?_⟩)
      · have : Sh.rr i = Sh.rr (Sh.πr j) := by
          rw [h2, show o + 1 = Sh.len j from ho1, Sh.sp_len, Sh.rr_πr hj]
        rw [Sh.rr_eq_iff, Nat.mod_eq_of_lt (Sh.πr_lt hj)] at this
        exact this
      · show u = Sh.sp j (Sh.len j - 1)
        rw [h1, show Sh.len j - 1 = o by omega]
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left
        rw [h2, Sh.rr_eq_iff]
        have := (Sh.rr_eq_iff).1 h1
        rw [Nat.add_mod, ← this, ← Nat.add_mod]
      · left
        rw [h1, Sh.rr_eq_iff]
        have := (Sh.rr_eq_iff).1 h2
        have h3 : Nat.ModEq Sh.ringL.length (i' + 1) (i + Sh.ringL.length - 1 + 1) := by
          unfold Nat.ModEq
          rw [← this, show i + Sh.ringL.length - 1 + 1 = i + Sh.ringL.length by omega,
            Nat.add_mod_right]
        exact Nat.ModEq.add_right_cancel' 1 h3
  conn := fun j => by
    have hj0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
    have hmono : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ Sh.R ∧ b ∈ Sh.R ∧ Fr.adj a b) a b →
        Q.ReachIn {v | ∀ k, v ≠ Sh.rr k} a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        refine ih.tail ⟨(hQ _ _).2 (Or.inl hbc), fun k e => ?_, fun k e => ?_⟩
        · exact Sh.ringL_disj_R (e ▸ Sh.rr_mem k) hbc.1
        · exact Sh.ringL_disj_R (e ▸ Sh.rr_mem k) hbc.2.1
    exact hmono _ _ (Sh.conn _ (Sh.term_mem_R hj0) _ (Sh.term_mem_R j.isLt))

omit Sh in
lemma infinite_X : Infinite Rg.X := by
  obtain ⟨g, -⟩ := Rg.cycΓ
  refine Infinite.of_injective (fun n : ℕ => (Rg.next ^ (n : ℤ)) g) fun a b h => ?_
  have := RowGraph.zpow_inj h
  exact_mod_cast this

/-- **由形状造盘**。 -/
theorem exists_pdisc : ∃ D : PDisc Rg.X Sh.nT, D.Γ.verts = insert D.ω Sh.R ∧ D.ω ∉ Sh.R ∧
    (∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w)) ∧
    ∀ j : Fin Sh.nT, D.t j = Sh.term j := by
  obtain ⟨Q, hQv, hQ⟩ := Sh.exists_Q
  obtain ⟨Q', hv', ha', hface⟩ := (Sh.ringHyp Q hQ).exists_face
  have hQ' : ∀ u w, Q'.adj u w ↔ Sh.E u w := by intro u w; rw [ha']; exact hQ u w
  haveI : Infinite Rg.X := infinite_X
  obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset Sh.S
  have hωR : ω ∉ Sh.R := fun h => hω (Sh.R_sub_S h)
  set Z : Finset Rg.X := Sh.S \ Sh.R with hZ
  have hspZ : ∀ j, j < Sh.nT → ∀ o, 1 ≤ o → o ≤ Sh.len j → Sh.sp j o ∈ Z := by
    intro j hj o h1 h2
    rw [hZ, Finset.mem_sdiff]
    refine ⟨Sh.sp_mem_S hj h2, fun h => ?_⟩
    have := (Sh.sp_mem_R_iff hj).1 h; omega
  have hrZ : ∀ i, Sh.rr i ∈ Z := by
    intro i
    rw [hZ, Finset.mem_sdiff]
    exact ⟨Sh.rr_mem_S i, fun h => Sh.ringL_disj_R (Sh.rr_mem i) h⟩
  -- 沿辐条、沿外环在 `Z` 中可达
  have hsp_reach : ∀ j, j < Sh.nT → ∀ o, 1 ≤ o → o ≤ Sh.len j →
      Q'.ReachIn ↑Z (Sh.sp j 1) (Sh.sp j o) := by
    intro j hj o h1 h2
    induction o with
    | zero => omega
    | succ o ih =>
      rcases Nat.eq_zero_or_pos o with rfl | ho
      · exact Relation.ReflTransGen.refl
      · refine (ih ho (by omega)).tail ⟨(hQ' _ _).2 (Or.inr (Or.inl ⟨j, hj, o, by omega,
          Or.inl ⟨rfl, rfl⟩⟩)), hspZ j hj o ho (by omega), hspZ j hj (o + 1) (by omega) h2⟩
  have hring_reach : ∀ a d, Q'.ReachIn ↑Z (Sh.rr a) (Sh.rr (a + d)) := by
    intro a d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      exact ih.tail ⟨(hQ' _ _).2 (Or.inr (Or.inr ⟨a + d, Or.inl ⟨rfl, rfl⟩⟩)), hrZ _, hrZ _⟩
  have H : OmegaHyp Q' Sh.R Z (fun j => Sh.term j) (fun j => Sh.sp j 1) ω :=
    { verts := by
        rw [hv', hQv, hZ]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hx; by_cases h : x ∈ Sh.R
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro (h | ⟨h, -⟩)
          · exact Sh.R_sub_S h
          · exact h
      disj := by rw [hZ]; exact Finset.disjoint_sdiff
      ωR := hωR
      t_inj := fun a b h => Fin.ext (Sh.term_inj a.isLt b.isLt h)
      tR := fun j => Sh.term_mem_R j.isLt
      oZ := fun j => hspZ j j.isLt 1 le_rfl (Sh.len_pos j)
      t_o := fun j => (hQ' _ _).2 (Or.inr (Or.inl ⟨j, j.isLt, 0, Sh.len_pos j,
        Or.inl ⟨(Sh.sp_zero j).symm, rfl⟩⟩))
      RZ := fun v hv u hu huv => by
        have huR : u ∉ Sh.R := (Finset.mem_sdiff.1 hu).2
        rcases (hQ' _ _).1 huv with ⟨-, h2, -⟩ | ⟨j, hj, o, ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, h⟩
        · exact absurd h2 huR
        · have h0 : o = 0 := (Sh.sp_mem_R_iff hj).1 (h1 ▸ hv)
          subst h0
          exact ⟨⟨j, hj⟩, by rw [h1, Sh.sp_zero], h2.symm⟩
        · have := (Sh.sp_mem_R_iff hj).1 (h2 ▸ hv); omega
        · exfalso
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;>
            exact Sh.ringL_disj_R (h1 ▸ Sh.rr_mem _) hv
      face := fun j => hface j
      reach := fun j => by
        set j' := finRotate Sh.nT j with hj'
        have h1 := hsp_reach j j.isLt (Sh.len j) (Sh.len_pos j) le_rfl
        have h3 := Q'.reachIn_symm (hsp_reach j' j'.isLt (Sh.len j') (Sh.len_pos j') le_rfl)
        have hj1 : Sh.sp j (Sh.len j) = Sh.rr (Sh.πr j) := by rw [Sh.sp_len, Sh.rr_πr j.isLt]
        have hj2 : Sh.sp j' (Sh.len j') = Sh.rr (Sh.πr j') := by rw [Sh.sp_len, Sh.rr_πr j'.isLt]
        rw [hj1] at h1
        rw [hj2] at h3
        refine Q'.reachIn_trans h1 (Q'.reachIn_trans ?_ h3)
        have hv := Pairing.val_finRotate j
        rw [← hj'] at hv
        by_cases hlt : (j : ℕ) + 1 < Sh.nT
        · rw [Nat.mod_eq_of_lt hlt] at hv
          have hmono := Sh.πr_mono (show (j : ℕ) < j' by omega) j'.isLt
          have := hring_reach (Sh.πr j) (Sh.πr j' - Sh.πr j)
          rwa [Nat.add_sub_cancel' hmono.le] at this
        · have hjv : (j : ℕ) + 1 = Sh.nT := by have := j.isLt; omega
          rw [hjv, Nat.mod_self] at hv
          have hlt' := Sh.πr_lt j.isLt
          have := hring_reach (Sh.πr j) (Sh.πr j' + Sh.ringL.length - Sh.πr j)
          rw [Nat.add_sub_cancel' (by omega), Sh.rr_per] at this
          exact this }
  refine ⟨H.toPDisc, by rw [H.toPDisc_verts, H.toPDisc_ω], by rw [H.toPDisc_ω]; exact hωR,
    fun u w hu hw => ?_, fun j => by rw [H.toPDisc_t]⟩
  rw [H.toPDisc_adj_R hu hw, hQ']
  exact Sh.E_R hu hw

end Shape

end GNW.Five
