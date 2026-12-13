module

public import Scholz.S2_4.Sec3h

@[expose] public section

/-!
# 3.1 节（六）：ε = 0 的计数与邻门

* ClSet：干净门的集合；
* nxt g：以 g 为小父的余下门（至多一个）；
* 死槽（ε = 0 且无 nxt）≤ 2^{17} K；强制对（ε = 0 且有 nxt）≤ 2^{18} K。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

open Classical in
noncomputable def ClSet : Finset ℕ := P.Rem.filter (fun j => P.Cl j)

lemma mem_ClSet {j : ℕ} : j ∈ P.ClSet ↔ P.Cl j := by
  classical
  unfold ClSet; rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- 以 g 为小父的余下门存在。 -/
def HasNext (g : ℕ) : Prop := ∃ u ∈ P.Rem, P.C.sp u = g

lemma Rem_no_F_between {u : ℕ} (hu : u ∈ P.Rem) :
    ∀ f ∈ P.C.Fset 10, ¬ (P.C.sp u < f ∧ f < u) := by
  intro f hf ⟨h1, h2⟩
  exact ((P.mem_Rem).mp hu).2.1 ⟨f, hf, h1, h2⟩

lemma next_unique {g u u' : ℕ} (hu : u ∈ P.Rem) (hu' : u' ∈ P.Rem)
    (h : P.C.sp u = g) (h' : P.C.sp u' = g) : u = u' := by
  have huF := ((P.mem_Rem).mp hu).1
  have hu'F := ((P.mem_Rem).mp hu').1
  have hlt : g < u := by
    rw [← h]; exact P.C.sp_lt ((P.C.mem_Fset).mp huF).1.1 ((P.C.mem_Fset).mp huF).1.2
  have hlt' : g < u' := by
    rw [← h']; exact P.C.sp_lt ((P.C.mem_Fset).mp hu'F).1.1 ((P.C.mem_Fset).mp hu'F).1.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact P.Rem_no_F_between hu' u huF ⟨by omega, hl⟩
  · exact P.Rem_no_F_between hu u' hu'F ⟨by omega, hl⟩

open Classical in
/-- 以 g 为小父的余下门（不存在时取 0）。 -/
noncomputable def nxt (g : ℕ) : ℕ := if h : P.HasNext g then h.choose else 0

lemma nxt_spec {g : ℕ} (h : P.HasNext g) : P.nxt g ∈ P.Rem ∧ P.C.sp (P.nxt g) = g := by
  classical
  unfold nxt; rw [dif_pos h]; exact h.choose_spec

lemma nxt_eq {g u : ℕ} (hu : u ∈ P.Rem) (h : P.C.sp u = g) : P.nxt g = u :=
  P.next_unique (P.nxt_spec ⟨u, hu, h⟩).1 hu (P.nxt_spec ⟨u, hu, h⟩).2 h

section Eps0

variable {g : ℕ} (hg : P.Cl g) (he : P.epsv g = 0)
include hg he

lemma eps0_bp {u : ℕ} (hu : g < u) (huN : u ≤ P.C.N) : P.C.bp u ≠ g := by
  intro hb
  obtain ⟨hg0, hgN⟩ := P.Cl_pos hg
  have hsp := P.C.sp_lt hg0 hgN
  rcases P.Cl_reader_bp hg (u := u) (by omega) huN (by omega) (by omega) with h | ⟨h1, _⟩
  · rw [hb] at h; subst h
    unfold epsv at he; rw [if_pos hb] at he; omega
  · omega

lemma eps0_sp {u : ℕ} (hu : g < u) (huN : u ≤ P.C.N) (hs : P.C.sp u = g) : u ∈ P.Rem := by
  obtain ⟨hg0, hgN⟩ := P.Cl_pos hg
  have hsp := P.C.sp_lt hg0 hgN
  rcases P.Cl_reader_sp hg (u := u) (by omega) huN (by omega) (by omega) with ⟨h, _⟩ | ⟨h1, _⟩ |
    ⟨_, h⟩
  · rw [hs] at h; subst h
    unfold epsv at he; rw [if_pos hs] at he; omega
  · omega
  · exact h

end Eps0

open Classical in
/-- 死槽。 -/
noncomputable def Dead : Finset ℕ := P.ClSet.filter (fun g => P.epsv g = 0 ∧ ¬ P.HasNext g)

open Classical in
/-- 强制对的前一门。 -/
noncomputable def Forc : Finset ℕ := P.ClSet.filter (fun g => P.epsv g = 0 ∧ P.HasNext g)

lemma card_Dead : ((P.Dead.card : ℕ) : ℝ) ≤ 2 ^ 17 * P.K := by
  classical
  apply P.singles_le
  · intro g hg
    unfold Dead at hg; rw [Finset.mem_filter, P.mem_ClSet] at hg
    exact P.Cl_F hg.1
  · intro S _ hS
    rw [Finset.disjoint_right]
    intro g hgD hgS
    unfold Dead at hgD; rw [Finset.mem_filter, P.mem_ClSet] at hgD
    obtain ⟨hg, he, hnx⟩ := hgD
    apply hS
    have hlt := P.Cl_lt_N hg
    exact P.C.cnt_zero_of_unread hgS (fun u hu huN =>
      ⟨P.eps0_bp hg he hu huN, fun hs => absurd ⟨u, P.eps0_sp hg he hu huN hs, hs⟩ hnx⟩)
      P.C.N hlt le_rfl

lemma card_Forc : ((P.Forc.card : ℕ) : ℝ) ≤ 2 ^ 18 * P.K := by
  classical
  have hmem : ∀ g ∈ P.Forc, P.Cl g ∧ P.epsv g = 0 ∧ P.HasNext g := by
    intro g hg; unfold Forc at hg; rw [Finset.mem_filter, P.mem_ClSet] at hg; exact hg
  apply P.card_pairs_le P.Forc P.nxt (true, false)
  · intro g hg
    obtain ⟨hc, -, hn⟩ := hmem g hg
    exact ⟨P.Cl_F hc, ((P.mem_Rem).mp (P.nxt_spec hn).1).1⟩
  · intro g hg
    obtain ⟨hc, -, hn⟩ := hmem g hg
    obtain ⟨hR, hs⟩ := P.nxt_spec hn
    have hRF := ((P.mem_Rem).mp hR).1
    have hlt : g < P.nxt g := by
      have := P.C.sp_lt ((P.C.mem_Fset).mp hRF).1.1 ((P.C.mem_Fset).mp hRF).1.2
      rwa [hs] at this
    exact P.rk_succ_of_next (P.Cl_F hc) hlt (fun f hf hb =>
      P.Rem_no_F_between hR f hf (by rw [hs]; exact hb))
  · intro g hg g' hg' h
    obtain ⟨-, -, hn⟩ := hmem g hg
    obtain ⟨-, -, hn'⟩ := hmem g' hg'
    rw [← (P.nxt_spec hn).2, ← (P.nxt_spec hn').2, h]
  · intro S _ hS g hg heq
    obtain ⟨hc, he, hn⟩ := hmem g hg
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at heq
    obtain ⟨hgS, hnS⟩ := heq
    apply hS
    have hlt := P.Cl_lt_N hc
    exact P.C.cnt_zero_of_unread hgS (fun u hu huN =>
      ⟨P.eps0_bp hc he hu huN, fun hs => by
        have hR := P.eps0_sp hc he hu huN hs
        have := P.nxt_eq hR hs
        subst this
        exact ⟨((P.mem_Rem).mp hR).1, hnS⟩⟩) P.C.N hlt le_rfl

end Scholz.Setting
