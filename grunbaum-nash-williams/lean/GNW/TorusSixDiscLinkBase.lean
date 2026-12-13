module

public import GNW.TorusSixDiscDefs

@[expose] public section

/-!
# 第 6 节的盘：辅助引理（`Q` 在 `S` 的顶点处、盘的各份）

* `posCross_local`：`PosCross S Q` 时，`Q` 在 `S` 的第 `i` 个顶点处有出边在扇区里，出边都在扇区里，入边反向
  后都不在扇区里；`posCross_in`：`Q` 在该顶点有入边。
* `CylArc.sdl_S_corner_arc`：`S` 的切口角若落在弧的某个 `Z` 顶点上，它就是弧的角。
* `CylArc.sdl_cut_vert_of_disc`：盘的顶点投影到 `Z` 的顶点。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace TorusCoords

/-- `PosCross` 的局部形式：`Q` 在 `S` 的第 `i` 个顶点处有出边在扇区内，出边都在扇区内，入边反向后都不在。 -/
theorem posCross_local {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q) (i : Fin (n + 1)) :
    (∃ d ∈ Q, d ∈ S.sector i) ∧ (∀ d ∈ Q, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ Q, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  set a : ℕ := ((S.sector i).filter (· ∈ Q)).card with ha
  set b : ℕ := ((S.sector i).filter (fun d => M.α d ∈ Q)).card with hb
  have hflow : ∑ d ∈ S.sector i, M.flow Q d = (a : ℤ) - b := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : a ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hQ.out_le (S.vertex i))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, VFCurve.mem_sector_vert hd.1⟩
  have h1 := hpos i
  rw [hflow] at h1
  have hai : a = 1 := by omega
  have hbi : b = 0 := by omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ Q)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨⟨d0, hd0.2, hd0.1⟩, fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hQ.out_unique hd hd0.2 (hdv.trans (VFCurve.mem_sector_vert hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ Q) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b := Finset.card_pos.2 ⟨_, this⟩
    omega

/-- `PosCross` 时 `Q` 在 `S` 的第 `i` 个顶点处有入边。 -/
theorem posCross_in {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q) (i : Fin (n + 1)) :
    ∃ e ∈ Q, M.head e = S.vertex i := by
  obtain ⟨d, hd, hds⟩ := (posCross_local hQ hpos i).1
  exact (hQ.exists_head_iff (S.vertex i)).2 ⟨d, hd, VFCurve.mem_sector_vert hds⟩

end TorusCoords

private lemma sdl_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i

private lemma sdl_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)

private lemma sdl_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (sdl_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (sdl_cut_vert_inC_ne_outC hS i)
  · rfl

namespace CylArc

variable (CA : CylArc S)

/-- 盘的顶点投影到 `Z` 的顶点。 -/
theorem sdl_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

/-- 弧的出角与入角在同一个原顶点。 -/
theorem sdl_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)

/-- `S` 的切口角落在弧的某个 `Z` 顶点上，它就是弧的角（弧端角）。 -/
theorem sdl_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (sdl_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (CA.sdl_M_vert_outC _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩

end CylArc

end GNW.CMap
