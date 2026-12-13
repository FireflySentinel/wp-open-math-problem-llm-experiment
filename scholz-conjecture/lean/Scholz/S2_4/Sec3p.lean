module

public import Scholz.S2_4.Sec3o

@[expose] public section

/-!
# 切口处的分解与秩一

Pv Φ x v u T：同 Prod，但最后一段是到 v 的 Wt_v（而不是到 0 的 W）。
* 切口 v 处（W_cut 的条件），T_a 中各门 t 满足 v ≤ sp t、T_b 中各门 < v 时：
  Prod u (T_a ∪ T_b) = Pv v u T_a · Prod v T_b；
* 门 g 处：T_a 中各门 > g、T_b 中各门 < g 时 Prod u (T_a ∪ insert g T_b) = Pv g u T_a · Prod (sp g) T_b。
由此得秩一：p 在 g 之上、q 在 g 之下（链序），g 的取舍固定时
Prod(T ∪ {p, q}) · Prod(T) = Prod(T ∪ {p}) · Prod(T ∪ {q})。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

/-- 依次走 T 中各门的小槽、最后到 v 的加权路径数。 -/
noncomputable def Pv (Φ : Finset ℕ) (x : ℕ → ℕ) (v : ℕ) (u : ℕ) (T : Finset ℕ) : ℕ :=
  if h : T.Nonempty then
    C.Wt Φ x (T.max' h) u * Pv Φ x v (C.sp (T.max' h)) (T.erase (T.max' h))
  else C.Wt Φ x v u
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem _ _)

lemma Pv_of_nonempty (Φ : Finset ℕ) (x : ℕ → ℕ) (v u : ℕ) {T : Finset ℕ} (hT : T.Nonempty) :
    C.Pv Φ x v u T = C.Wt Φ x (T.max' hT) u * C.Pv Φ x v (C.sp (T.max' hT)) (T.erase (T.max' hT)) := by
  rw [Pv, dif_pos hT]

lemma Pv_empty (Φ : Finset ℕ) (x : ℕ → ℕ) (v u : ℕ) : C.Pv Φ x v u ∅ = C.Wt Φ x v u := by
  rw [Pv]; simp

/-- 切口以下：T_b 各门 < v、u ≥ v 时 Prod u T_b = Wt_v(u) · Prod v T_b。 -/
lemma Prod_cut (Φ : Finset ℕ) (x : ℕ → ℕ) {v : ℕ}
    (hcut : ∀ u, v < u → u ≤ C.N → v ≤ C.bp u ∧ (C.sp u < v → wsp Φ x u = 0))
    {Tb : Finset ℕ} (hTb : ∀ t ∈ Tb, t ≤ v) :
    ∀ u, v ≤ u → C.Prod Φ x u Tb = C.Wt Φ x v u * C.Prod Φ x v Tb := by
  intro u hvu
  by_cases hne : Tb.Nonempty
  · rw [C.Prod_of_nonempty Φ x u hne, C.Prod_of_nonempty Φ x v hne,
      C.Wt_cut Φ x (hTb _ (Finset.max'_mem _ hne)) hcut u hvu]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    rw [Prod_empty, Prod_empty]; exact C.W_cut Φ x hcut u hvu

/-- 切口处的分解。 -/
theorem Prod_split_cut (Φ : Finset ℕ) (x : ℕ → ℕ) {v : ℕ}
    (hcut : ∀ u, v < u → u ≤ C.N → v ≤ C.bp u ∧ (C.sp u < v → wsp Φ x u = 0))
    {Tb : Finset ℕ} (hTb : ∀ t ∈ Tb, t ≤ v) :
    ∀ Ta : Finset ℕ, (∀ t ∈ Ta, v ≤ C.sp t ∧ C.sp t < t) →
      ∀ u, v ≤ u → C.Prod Φ x u (Ta ∪ Tb) = C.Pv Φ x v u Ta * C.Prod Φ x v Tb := by
  intro Ta
  induction Ta using Finset.strongInduction with
  | H Ta ih =>
    intro hTa u hvu
    by_cases hne : Ta.Nonempty
    · set t := Ta.max' hne
      have htT : t ∈ Ta := Finset.max'_mem Ta hne
      obtain ⟨htv, htsp⟩ := hTa t htT
      have hmaxU : (Ta ∪ Tb).max' (hne.mono Finset.subset_union_left) = t := by
        apply le_antisymm
        · apply Finset.max'_le; intro y hy
          rw [Finset.mem_union] at hy
          rcases hy with hy | hy
          · exact Finset.le_max' Ta y hy
          · have := hTb y hy; omega
        · exact Finset.le_max' _ _ (Finset.mem_union_left _ htT)
      have hTbt : t ∉ Tb := fun h => by have := hTb t h; omega
      rw [C.Prod_of_nonempty Φ x u (hne.mono Finset.subset_union_left), hmaxU,
        Finset.erase_union_distrib, Finset.erase_eq_of_notMem hTbt,
        ih (Ta.erase t) (Finset.erase_ssubset htT)
          (fun y hy => hTa y (Finset.mem_of_mem_erase hy)) (C.sp t) htv,
        C.Pv_of_nonempty Φ x v u hne]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      rw [Finset.empty_union, Pv_empty]
      exact C.Prod_cut Φ x hcut hTb u hvu

/-- 门 g 处的分解。 -/
theorem Prod_split_at (Φ : Finset ℕ) (x : ℕ → ℕ) {g : ℕ} {Tb : Finset ℕ}
    (hTb : ∀ t ∈ Tb, t < g) :
    ∀ Ta : Finset ℕ, (∀ t ∈ Ta, g < t) →
      ∀ u, C.Prod Φ x u (Ta ∪ insert g Tb) = C.Pv Φ x g u Ta * C.Prod Φ x (C.sp g) Tb := by
  intro Ta
  induction Ta using Finset.strongInduction with
  | H Ta ih =>
    intro hTa u
    by_cases hne : Ta.Nonempty
    · set t := Ta.max' hne
      have htT : t ∈ Ta := Finset.max'_mem Ta hne
      have htg := hTa t htT
      have hmaxU : (Ta ∪ insert g Tb).max' (hne.mono Finset.subset_union_left) = t := by
        apply le_antisymm
        · apply Finset.max'_le; intro y hy
          rw [Finset.mem_union, Finset.mem_insert] at hy
          rcases hy with hy | rfl | hy
          · exact Finset.le_max' Ta y hy
          · omega
          · have := hTb y hy; omega
        · exact Finset.le_max' _ _ (Finset.mem_union_left _ htT)
      have hgt : t ∉ insert g Tb := by
        rw [Finset.mem_insert]; rintro (h | h)
        · omega
        · have := hTb t h; omega
      rw [C.Prod_of_nonempty Φ x u (hne.mono Finset.subset_union_left), hmaxU,
        Finset.erase_union_distrib, Finset.erase_eq_of_notMem hgt,
        ih (Ta.erase t) (Finset.erase_ssubset htT)
          (fun y hy => hTa y (Finset.mem_of_mem_erase hy)) (C.sp t),
        C.Pv_of_nonempty Φ x g u hne]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      rw [Finset.empty_union, Pv_empty, C.Prod_insert Φ x u hTb]

end Scholz.Chain
