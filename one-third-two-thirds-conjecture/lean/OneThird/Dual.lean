import OneThird.Labels

/-!
# The dual poset

Reversing every extension: ranks become `n + 1 - f`, heights `n + 1 - h`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

theorem mem_ext_dual {l : List α} : l ∈ P.dual.ext ↔ l.reverse ∈ P.ext := by
  rw [P.dual.mem_ext, P.mem_ext]
  unfold IsExt
  rw [List.nodup_reverse, List.pairwise_reverse]
  simp only [List.mem_reverse]
  exact Iff.rfl

theorem dual_ext_eq : P.dual.ext = P.ext.image List.reverse := by
  ext l
  rw [P.mem_ext_dual, Finset.mem_image]
  constructor
  · intro h
    exact ⟨l.reverse, h, List.reverse_reverse l⟩
  · rintro ⟨m, hm, rfl⟩
    rwa [List.reverse_reverse]

theorem dual_e : P.dual.e = P.e := by
  unfold e
  rw [P.dual_ext_eq, Finset.card_image_of_injective _ List.reverse_injective]

theorem dual_Ex (X : List α → ℝ) : P.dual.Ex X = P.Ex (fun l => X l.reverse) := by
  unfold Ex
  rw [P.dual_e, P.dual_ext_eq,
    Finset.sum_image (fun x _ y _ hxy => List.reverse_injective hxy)]

theorem dual_Pr (E : List α → Prop) : P.dual.Pr E = P.Pr (fun l => E l.reverse) := by
  rw [P.dual.Pr_eq_sum, P.Pr_eq_sum, P.dual_e, P.dual_ext_eq,
    Finset.sum_image (fun x _ y _ hxy => List.reverse_injective hxy)]

theorem list_idxOf_reverse {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) :
    l.reverse.idxOf a = l.length - 1 - l.idxOf a := by
  have hi := List.idxOf_lt_length_of_mem ha
  have hk : l.length - 1 - l.idxOf a < l.reverse.length := by
    rw [List.length_reverse]
    omega
  have hget : l.reverse[l.length - 1 - l.idxOf a] = a := by
    rw [List.getElem_reverse]
    have e1 : l.length - 1 - (l.length - 1 - l.idxOf a) = l.idxOf a := by omega
    simp only [e1, List.getElem_idxOf]
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem (List.nodup_reverse.2 hnd) _ hk

theorem rk_reverse_of_ext {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) :
    rk l.reverse a = P.S.card + 1 - rk l a := by
  have h := P.mem_ext.1 hl
  have hma : a ∈ l := (h.2.1 a).2 ha
  have hi := List.idxOf_lt_length_of_mem hma
  unfold rk
  rw [list_idxOf_reverse h.1 hma, ← h.length]
  omega

theorem h_dual {a : α} (ha : a ∈ P.S) : P.dual.h a = P.S.card + 1 - P.h a := by
  unfold FP.h
  rw [P.dual_Ex]
  have key : ∀ l ∈ P.ext, ((rk l.reverse a : ℕ) : ℝ) = (P.S.card + 1 : ℝ) - (rk l a : ℝ) := by
    intro l hl
    rw [P.rk_reverse_of_ext hl ha]
    have := P.rk_le hl ha
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [P.Ex_congr key, P.Ex_sub, P.Ex_const]

theorem prec_dual {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S) : P.dual.prec a b = P.prec b a := by
  unfold prec
  rw [P.dual_Pr]
  apply P.Pr_congr
  intro l hl
  rw [P.rk_reverse_of_ext hl ha, P.rk_reverse_of_ext hl hb]
  have := P.rk_le hl ha
  have := P.rk_le hl hb
  omega

theorem HQ_dual (hHQ : P.HQ) : P.dual.HQ := by
  intro a ha b hb hab
  rw [P.prec_dual ha hb, P.prec_dual hb ha]
  exact (hHQ a ha b hb hab).symm

theorem Inputs_dual_ok : P.dual.S = P.S := rfl

/-- The reversed labelling of the dual. -/
noncomputable def Lab.dual {P : FP α} (L : P.Lab) : P.dual.Lab where
  v i := L.v (P.S.card + 1 - i)
  mem i h1 h2 := by
    change i ≤ P.S.card at h2
    exact L.mem _ (by omega) (by omega)
  surj a ha := by
    obtain ⟨k, hk1, hk2, rfl⟩ := L.surj a ha
    refine ⟨P.S.card + 1 - k, by omega, show _ ≤ P.S.card by omega, ?_⟩
    show L.v (P.S.card + 1 - (P.S.card + 1 - k)) = L.v k
    congr 1
    omega
  mono i j hi hij hj := by
    change j ≤ P.S.card at hj
    show P.dual.h (L.v (P.S.card + 1 - i)) < P.dual.h (L.v (P.S.card + 1 - j))
    rw [P.h_dual (L.mem _ (by omega) (by omega)), P.h_dual (L.mem _ (by omega) (by omega))]
    have := L.mono (P.S.card + 1 - j) (P.S.card + 1 - i) (by omega) (by omega) (by omega)
    linarith

theorem Lab.dual_H {P : FP α} (L : P.Lab) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ P.S.card) :
    L.dual.H i = P.S.card + 1 - L.H (P.S.card + 1 - i) := by
  rw [L.dual.H_of_le h1 (show i ≤ P.dual.S.card from h2), L.H_of_le (by omega) (by omega)]
  show P.dual.h (L.v (P.S.card + 1 - i)) = _
  rw [P.h_dual (L.mem _ (by omega) (by omega))]

end FP

end OneThird
