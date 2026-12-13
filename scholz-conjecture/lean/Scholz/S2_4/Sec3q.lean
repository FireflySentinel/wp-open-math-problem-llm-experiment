module

public import Scholz.S2_4.Sec3p

@[expose] public section

/-!
# 窗口门处的切口与秩一

g 干净，权重 1_I（I ⊆ F，g ∉ I，I 中各门跨度 ≤ l_g）：v = sp g + 1 是切口。
于是对余下门组成的 T，p 在 g 之上、q 在 g 之下时 Prod 满足秩一关系。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

section Cut

variable {g : ℕ} (hg : P.Cl g) {I : Finset ℕ} (hIF : I ⊆ P.C.Fset 10) (hgI : g ∉ I)
  (hIl : ∀ t ∈ I, P.C.l 10 t ≤ P.C.l 10 g)
include hg hIF hgI hIl

theorem cut_window :
    ∀ u, P.C.sp g + 1 < u → u ≤ P.C.N →
      P.C.sp g + 1 ≤ P.C.bp u ∧ (P.C.sp u < P.C.sp g + 1 → wsp (P.C.Fset 10) (ind I) u = 0) := by
  classical
  intro u hu huN
  have hspan := P.Cl_span hg
  have hje := P.Cl_j_eq hg
  obtain ⟨hg0, hgN⟩ := P.Cl_pos hg
  have hu0 : 0 < u := by omega
  have h1 := P.Cl_hU hg 1 (by omega)
  have h2 := P.Cl_hU hg 2 (by omega)
  -- u > sp g + 1 ⇒ h u ≥ s + 2
  have hhu : P.C.h 10 (P.C.sp g) + 2 ≤ P.C.h 10 u := by
    have := P.C.h_mono 10 (show P.C.sp g + 2 ≤ u by omega); omega
  have hbl := P.C.bp_lt u hu0 huN
  have hsl := P.C.sp_lt hu0 huN
  constructor
  · by_contra hc; rw [not_le] at hc
    have := P.C.h_mono 10 (show P.C.bp u ≤ P.C.sp g by omega)
    have := P.C.bp_layer_le 10 hu0 huN
    omega
  · intro hs
    have hsh : P.C.h 10 (P.C.sp u) ≤ P.C.h 10 (P.C.sp g) :=
      P.C.h_mono 10 (show P.C.sp u ≤ P.C.sp g by omega)
    by_contra hw
    rcases P.C.trichotomy 10 (j := u) hu0 huN with hF | hB | hG
    · have huI : u ∈ I := by
        unfold wsp ind at hw; rw [if_pos hF] at hw; by_contra h; rw [if_neg h] at hw; exact hw rfl
      have hl := hIl u huI
      by_cases hRm : u ∈ P.Rm
      · have b1 : P.C.h 10 u ∈ P.Bd := by
          unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
          left; left; right; exact ⟨u, hRm, rfl⟩
        have b2 : P.C.h 10 (P.C.sp u) ∈ P.Bd := by
          unfold Bd; simp only [Finset.mem_union, Finset.mem_image]
          left; right; exact ⟨u, hRm, rfl⟩
        have c1 := hg.2 _ b1
        have c2 := hg.2 _ b2
        have := P.C.h_mono 10 (P.C.sp_lt hg0 hgN).le
        unfold Chain.l at hl
        omega
      · have huR : u ∈ P.Rem := by unfold Rem; exact Finset.mem_sdiff.mpr ⟨hF, hRm⟩
        rcases lt_trichotomy u g with hlt | heq | hgt
        · rcases P.Cl_F_near hg hF (by omega) (by have := P.C.h_mono 10 hlt.le; omega) with
            h | ⟨_, hh⟩
          · omega
          · omega
        · exact hgI (heq ▸ huI)
        · have := P.le_sp_of_Rem (P.Cl_F hg) huR hgt; omega
    · have := P.C.B_sp_layer hB
      exact P.Cl_not_B hg hB (by omega) (by omega)
    · have := P.C.G_sp_layer hG; omega

end Cut

section Rank

variable {g : ℕ} (hg : P.Cl g) {I : Finset ℕ} (hIF : I ⊆ P.C.Fset 10) (hgI : g ∉ I)
  (hIl : ∀ t ∈ I, P.C.l 10 t ≤ P.C.l 10 g)
include hg hIF hgI hIl

/-- 以 g 为界把 Prod 分成上下两部分（g 的取舍固定）。 -/
lemma Prod_factor (S : Finset ℕ) (hS : ∀ t ∈ S, t ∈ P.Rem) :
    P.C.Prod (P.C.Fset 10) (ind I) P.C.N S =
      (if g ∈ S then
        P.C.Pv (P.C.Fset 10) (ind I) g P.C.N (S.filter (g < ·)) *
          P.C.Prod (P.C.Fset 10) (ind I) (P.C.sp g) (S.filter (· < g))
      else
        P.C.Pv (P.C.Fset 10) (ind I) (P.C.sp g + 1) P.C.N (S.filter (g < ·)) *
          P.C.Prod (P.C.Fset 10) (ind I) (P.C.sp g + 1) (S.filter (· < g))) := by
  classical
  have hgF := P.Cl_F hg
  have hgR := hg.1
  obtain ⟨hg0, hgN⟩ := P.Cl_pos hg
  have hsg := P.C.sp_lt hg0 hgN
  split_ifs with hgS
  · have heq : S = S.filter (g < ·) ∪ insert g (S.filter (· < g)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro ht
        rcases lt_trichotomy g t with h | h | h
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr ⟨ht, h⟩)
      · rintro (⟨h, _⟩ | rfl | ⟨h, _⟩)
        · exact h
        · exact hgS
        · exact h
    conv_lhs => rw [heq]
    exact P.C.Prod_split_at (P.C.Fset 10) (ind I) (fun t ht => (Finset.mem_filter.mp ht).2) _
      (fun t ht => (Finset.mem_filter.mp ht).2) P.C.N
  · have heq : S = S.filter (g < ·) ∪ S.filter (· < g) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht
        rcases lt_trichotomy g t with h | h | h
        · exact Or.inl ⟨ht, h⟩
        · exact absurd (h ▸ ht) hgS
        · exact Or.inr ⟨ht, h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    conv_lhs => rw [heq]
    have hNv : P.C.sp g + 1 ≤ P.C.N := by omega
    apply P.C.Prod_split_cut (P.C.Fset 10) (ind I) (P.cut_window hg hIF hgI hIl)
    · intro t ht
      rw [Finset.mem_filter] at ht
      have := P.le_sp_of_Rem ((P.mem_Rem).mp (hS t ht.1)).1 hgR ht.2
      omega
    · intro t ht
      rw [Finset.mem_filter] at ht
      have htR := hS t ht.1
      have := P.le_sp_of_Rem hgF htR ht.2
      have htF := ((P.mem_Rem).mp htR).1
      have := P.C.sp_lt ((P.C.mem_Fset).mp htF).1.1 ((P.C.mem_Fset).mp htF).1.2
      constructor <;> omega
    · omega

/-- 秩一：p 在 g 之上、q 在 g 之下（链序），g 的取舍由 T 固定。 -/
theorem rank_one (T : Finset ℕ) (hT : ∀ t ∈ T, t ∈ P.Rem) {p q : ℕ} (hp : p ∈ P.Rem)
    (hq : q ∈ P.Rem) (hpg : g < p) (hqg : q < g) :
    P.C.Prod (P.C.Fset 10) (ind I) P.C.N (insert p (insert q T)) *
        P.C.Prod (P.C.Fset 10) (ind I) P.C.N T =
      P.C.Prod (P.C.Fset 10) (ind I) P.C.N (insert p T) *
        P.C.Prod (P.C.Fset 10) (ind I) P.C.N (insert q T) := by
  classical
  have hS1 : ∀ t ∈ insert p (insert q T), t ∈ P.Rem := by
    intro t ht; simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht <;> [exact hp; exact hq; exact hT t ht]
  have hS2 : ∀ t ∈ insert p T, t ∈ P.Rem := by
    intro t ht; simp only [Finset.mem_insert] at ht
    rcases ht with rfl | ht <;> [exact hp; exact hT t ht]
  have hS3 : ∀ t ∈ insert q T, t ∈ P.Rem := by
    intro t ht; simp only [Finset.mem_insert] at ht
    rcases ht with rfl | ht <;> [exact hq; exact hT t ht]
  rw [P.Prod_factor hg hIF hgI hIl _ hS1, P.Prod_factor hg hIF hgI hIl _ hT,
    P.Prod_factor hg hIF hgI hIl _ hS2, P.Prod_factor hg hIF hgI hIl _ hS3]
  have hgp : g ≠ p := by omega
  have hgq : g ≠ q := by omega
  have e1 : (insert p (insert q T)).filter (g < ·) = insert p (T.filter (g < ·)) := by
    rw [Finset.filter_insert, if_pos hpg, Finset.filter_insert, if_neg (by omega)]
  have e2 : (insert p (insert q T)).filter (· < g) = insert q (T.filter (· < g)) := by
    rw [Finset.filter_insert, if_neg (by omega), Finset.filter_insert, if_pos hqg]
  have e3 : (insert p T).filter (g < ·) = insert p (T.filter (g < ·)) := by
    rw [Finset.filter_insert, if_pos hpg]
  have e4 : (insert p T).filter (· < g) = T.filter (· < g) := by
    rw [Finset.filter_insert, if_neg (by omega)]
  have e5 : (insert q T).filter (g < ·) = T.filter (g < ·) := by
    rw [Finset.filter_insert, if_neg (by omega)]
  have e6 : (insert q T).filter (· < g) = insert q (T.filter (· < g)) := by
    rw [Finset.filter_insert, if_pos hqg]
  rw [e1, e2, e3, e4, e5, e6]
  have m1 : g ∈ insert p (insert q T) ↔ g ∈ T := by simp [hgp, hgq]
  have m2 : g ∈ insert p T ↔ g ∈ T := by simp [hgp]
  have m3 : g ∈ insert q T ↔ g ∈ T := by simp [hgq]
  simp only [m1, m2, m3]
  split_ifs <;> ring

end Rank

end Scholz.Setting
