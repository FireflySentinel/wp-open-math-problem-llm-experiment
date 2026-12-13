module

public import Scholz.S2_4.Sec3z

@[expose] public section

/-!
# (8)：可作窗口末位的位置

Cert p：p = i + 19，窗口 i 满足 Win，窗口内 20 个位置都是好位置且不与跨度相近的门相邻。
此时 Lf·Rf = 1，R_p = 2^{−w_p}，R_{p+1} = 2^{−2 w_p}。
-/

namespace Scholz.Setting

open Finset Chain

variable (P : Setting)

/-- 可作窗口末位的位置。 -/
def Cert (p : ℕ) : Prop :=
  19 ≤ p ∧ P.Win (p - 19) ∧ ∀ j < 20, P.Good (p - 19 + j) ∧ ¬ P.Near (p - 19 + j)

/-- range 20 中至多三个坏位置时，有起点 ≤ 9 的连续三个好位置。 -/
lemma three_run (S : Finset ℕ) (hS : S.card ≤ 3) :
    ∃ k, k ≤ 9 ∧ k ∉ S ∧ k + 1 ∉ S ∧ k + 2 ∉ S := by
  classical
  by_contra hno
  push_neg at hno
  have hpick : ∀ t ∈ ({0, 3, 6, 9} : Finset ℕ), ∃ s ∈ S, t ≤ s ∧ s ≤ t + 2 := by
    intro t ht
    have ht9 : t ≤ 9 := by simp at ht; omega
    by_cases h0 : t ∈ S
    · exact ⟨t, h0, le_rfl, by omega⟩
    by_cases h1 : t + 1 ∈ S
    · exact ⟨t + 1, h1, by omega, by omega⟩
    exact ⟨t + 2, hno t ht9 h0 h1, by omega, le_rfl⟩
  choose! f hf using hpick
  have hinj : Set.InjOn f (({0, 3, 6, 9} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hf a ha
    have hb' := hf b hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    omega
  have hc := Finset.card_le_card_of_injOn f (fun t ht => (hf t ht).1) hinj
  simp at hc
  omega

/-- (8)。 -/
theorem eight {p : ℕ} (hc : P.Cert p) :
    P.Lf p * P.Rf p = 1 ∧ P.Rval p = (1 / 2 : ℝ) ^ P.wexp p ∧
      P.Rval (p + 1) = ((1 / 2 : ℝ) ^ P.wexp p) ^ 2 := by
  classical
  obtain ⟨h19, hw, hgood⟩ := hc
  obtain ⟨i, hi⟩ : ∃ i, i = p - 19 := ⟨_, rfl⟩
  rw [← hi] at hw hgood
  have hp : p = i + 19 := by omega
  subst hp
  have hlt := hw.lt
  have h11 := P.eleven hw
  obtain ⟨k, hk9, hk0, hk1, hk2⟩ := three_run _ h11
  have sq : ∀ j, j < 20 → j ∉ (Finset.range 20).filter
      (fun j => P.Rval (i + j + 1) ≠ P.Rval (i + j) ^ 2) → P.Rval (i + j + 1) = P.Rval (i + j) ^ 2 := by
    intro j hj hjS; by_contra h
    exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩)
  have e0 := sq k (by omega) hk0
  have e1 := sq (k + 1) (by omega) hk1
  have e2 := sq (k + 2) (by omega) hk2
  have hL := P.three_first (k := i + k) (hgood k (by omega)).1 (hgood (k + 1) (by omega)).1
    (hgood (k + 2) (by omega)).1 (hgood k (by omega)).2 e0 e1 e2
  have q0 := P.xLR_eq_R (hgood k (by omega)).1 e0
  rw [mul_assoc, hL, mul_one] at q0
  have hpw : ∀ t, k + 1 + t ≤ 19 → ∃ e, P.Rval (i + (k + 1 + t)) = (1 / 2 : ℝ) ^ e := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨2 * P.wexp (i + k), ?_⟩
      rw [show i + (k + 1 + 0) = i + k + 1 by ring, e0, ← q0, ← pow_mul, mul_comm]
    | succ t ih =>
      intro ht
      obtain ⟨e, he⟩ := ih (by omega)
      have hst := P.step_pow (m := i + (k + 1 + t)) (hgood (k + 1 + t) (by omega)).1 (by omega)
        (by omega)
        (by have := hw.nex (k + t) (by omega); rwa [show i + (k + t) = i + (k + 1 + t) - 1 by omega] at this)
        (hw.nex (k + 1 + t) (by omega))
        (by have := hw.nex (k + 2 + t) (by omega); rwa [show i + (k + 2 + t) = i + (k + 1 + t) + 1 by omega] at this)
        he
      refine ⟨2 * P.wexp (i + (k + 1 + t)), ?_⟩
      rw [show i + (k + 1 + (t + 1)) = i + (k + 1 + t) + 1 by omega, hst.2.2, ← pow_mul, mul_comm]
  obtain ⟨e, he⟩ := hpw (18 - k) (by omega)
  rw [show i + (k + 1 + (18 - k)) = i + 19 by omega] at he
  exact P.step_pow (m := i + 19) (hgood 19 (by omega)).1 (by omega) (by omega)
    (by have := hw.nex 18 (by omega); rwa [show i + 18 = i + 19 - 1 by omega] at this)
    (hw.nex 19 (by omega)) (by have := hw.nex 20 (by omega); rwa [show i + 20 = i + 19 + 1 by omega] at this) he

end Scholz.Setting
