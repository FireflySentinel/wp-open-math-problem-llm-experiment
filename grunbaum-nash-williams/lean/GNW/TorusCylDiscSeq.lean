module

public import GNW.TorusCylDiscVert
public import GNW.TorusCylDiscWalk

@[expose] public section

/-!
# 切口角序列 `w` 与端点 `ee`

记号见 GNW/TorusCylDiscDefs.lean。

* `w s`（`s < N`）恰好列出全部切口角，各一次（`w_isCut`、`w_inj`、`exists_w`）。
* `Δ` 中 `w (s+1)` 之后（沿 `B`）是 `w s`，`w 0` 之后是 `w (N-1)`（`next_w`、`next_w_wrap`）。
* 端点 `ee j = w ((r0 + j) % N)`：`j < Kk` 整份在扇区内；`Kk ≤ j < Kk + eE` 混合；
  `Kk + eE ≤ j < 2 Kk + eE` 整份在扇区外；其余（`j = N - 1`，当 `eS = 1`）混合。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

/-! ### `Fin (m+1)` 里的自然数 -/

lemma val_natCast_le {m a : ℕ} (ha : a ≤ m) : ((a : Fin (m + 1)) : ℕ) = a :=
  Fin.val_cast_of_lt (by omega)

lemma fin_natCast_inj {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : (a : Fin (m + 1)) = (b : Fin (m + 1))) : a = b := by
  have h' := congrArg Fin.val h
  rwa [val_natCast_le ha, val_natCast_le hb] at h'

lemma fin_natCast_eq_last_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = Fin.last m ↔ a = m := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_last]

lemma fin_natCast_eq_zero_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = 0 ↔ a = 0 := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_zero]

variable (CA : CylArc S)

/-! ### 算术 -/

lemma arith : CA.N = 2 * (CA.m + 1) + CA.lenL + CA.lenR ∧ CA.lenL + CA.eS = n + 1 ∧
    CA.lenR + CA.eE = n + 1 ∧ CA.eS ≤ 1 ∧ CA.eE ≤ 1 ∧ CA.Kk = CA.lenL + (CA.m + 1 - CA.eE) := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  refine ⟨rfl, ?_, ?_, h1, h2, rfl⟩
  · unfold lenL; omega
  · unfold lenR; omega

theorem N_eq : CA.N = 2 * CA.Kk + CA.eE + CA.eS := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  omega

/-! ### `w` 的四段 -/

lemma w_outC_nat {s : ℕ} (hs : s ≤ CA.m) : CA.w s = CA.arc.outC (s : Fin (CA.m + 1)) := by
  unfold w; rw [ite_eq_left hs]

lemma w_outC_fin {s : ℕ} {k : Fin (CA.m + 1)} (hk : s = k.val) : CA.w s = CA.arc.outC k := by
  have := k.isLt
  have hs : s ≤ CA.m := by omega
  rw [CA.w_outC_nat hs]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hs]
  exact hk

lemma w_holeR {s t : ℕ} (h1 : CA.m < s) (h2 : s ≤ CA.m + CA.lenR)
    (ht : CA.m + CA.lenR - s + CA.eE = t) : CA.w s = S.holeC (!CA.oL) CA.pR t := by
  have c1 : ¬ s ≤ CA.m := by omega
  unfold w; rw [ite_eq_right c1, ite_eq_left h2, ht]

lemma w_inC_nat {s k : ℕ} (h1 : CA.m + CA.lenR < s) (h2 : s ≤ 2 * CA.m + 1 + CA.lenR)
    (hk : 2 * CA.m + 1 + CA.lenR - s = k) : CA.w s = CA.arc.inC (k : Fin (CA.m + 1)) := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  unfold w; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left h2, hk]

lemma w_inC_fin {s : ℕ} {k : Fin (CA.m + 1)} (h1 : CA.m + CA.lenR < s)
    (h2 : s ≤ 2 * CA.m + 1 + CA.lenR) (hk : 2 * CA.m + 1 + CA.lenR - s = k.val) :
    CA.w s = CA.arc.inC k := by
  have := k.isLt
  have hk' : k.val ≤ CA.m := by omega
  rw [CA.w_inC_nat h1 h2 hk]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hk']

lemma w_holeL {s t : ℕ} (h1 : 2 * CA.m + 1 + CA.lenR < s) (ht : CA.N - 1 - s + CA.eS = t) :
    CA.w s = S.holeC CA.oL CA.pL t := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  have c3 : ¬ s ≤ 2 * CA.m + 1 + CA.lenR := by omega
  unfold w; rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ht]

lemma w_cases (s : ℕ) :
    (s ≤ CA.m ∧ CA.w s = CA.arc.outC (s : Fin (CA.m + 1))) ∨
    (CA.m < s ∧ s ≤ CA.m + CA.lenR ∧
      CA.w s = S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)) ∨
    (CA.m + CA.lenR < s ∧ s ≤ 2 * CA.m + 1 + CA.lenR ∧
      CA.w s = CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))) ∨
    (2 * CA.m + 1 + CA.lenR < s ∧ CA.w s = S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)) := by
  by_cases h1 : s ≤ CA.m
  · exact Or.inl ⟨h1, CA.w_outC_nat h1⟩
  by_cases h2 : s ≤ CA.m + CA.lenR
  · exact Or.inr (Or.inl ⟨by omega, h2, CA.w_holeR (by omega) h2 rfl⟩)
  by_cases h3 : s ≤ 2 * CA.m + 1 + CA.lenR
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, CA.w_inC_nat (by omega) h3 rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, CA.w_holeL (by omega) rfl⟩))

/-! ### 切口角 -/

lemma holeC_isCut (o : Bool) (p : Fin (n + 1)) (t : ℕ) : CA.IsCutC (S.holeC o p t) := by
  cases o
  · rw [VFCurve.holeC_false]; exact Or.inl ⟨_, Or.inl rfl⟩
  · rw [VFCurve.holeC_true]; exact Or.inl ⟨_, Or.inr rfl⟩

theorem w_isCut (hS : S.IsSimple) {s : ℕ} (hs : s < CA.N) : CA.IsCutC (CA.w s) := by
  rcases CA.w_cases s with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact Or.inr ⟨_, Or.inr rfl⟩
  · exact CA.holeC_isCut _ _ _
  · exact Or.inr ⟨_, Or.inl rfl⟩
  · exact CA.holeC_isCut _ _ _

lemma outC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩

lemma inC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩

lemma outC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩

lemma inC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩

theorem w_inj (hS : S.IsSimple) {s s' : ℕ} (hs : s < CA.N) (hs' : s' < CA.N)
    (h : CA.w s = CA.w s') : s = s' := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have hne : (!CA.oL) ≠ CA.oL := by cases CA.oL <;> decide
  rcases CA.w_cases s with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases CA.w_cases s' with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, e2⟩ <;>
  rw [e1, e2] at h
  -- (1, *)
  · exact fin_natCast_inj a1 a2 (VFArc.outC_injective CA.simple h)
  · exact absurd h (CA.outC_ne_holeR hS (by omega) (by omega))
  · exact absurd h.symm (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.outC_ne_holeL hS (by omega) (by omega))
  -- (2, *)
  · exact absurd h.symm (CA.outC_ne_holeR hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega
  · exact absurd h.symm (CA.inC_ne_holeR hS (by omega) (by omega))
  · exact absurd h (VFCurve.holeC_ne hS hne _ _ _ _)
  -- (3, *)
  · exact absurd h (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.inC_ne_holeR hS (by omega) (by omega))
  · have := fin_natCast_inj (by omega) (by omega) (VFArc.inC_injective CA.simple h)
    omega
  · exact absurd h (CA.inC_ne_holeL hS (by omega) (by omega))
  -- (4, *)
  · exact absurd h.symm (CA.outC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (VFCurve.holeC_ne hS hne _ _ _ _)
  · exact absurd h.symm (CA.inC_ne_holeL hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega

/-! ### 每个切口角都在 `w` 里 -/

lemma exists_w_arc {x : D} (hx : CA.IsArcC x) : ∃ s < CA.N, CA.w s = x := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  obtain ⟨k, hk | hk⟩ := hx
  · have := k.isLt
    exact ⟨2 * CA.m + 1 + CA.lenR - k.val, by omega,
      (CA.w_inC_fin (s := 2 * CA.m + 1 + CA.lenR - k.val) (k := k) (by omega) (by omega)
        (by omega)).trans hk.symm⟩
  · have := k.isLt
    exact ⟨k.val, by omega, (CA.w_outC_fin (s := k.val) (k := k) rfl).trans hk.symm⟩

lemma exists_w_L (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC CA.oL CA.pL t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eS ≤ t
  · exact ⟨CA.N - 1 + CA.eS - t, by omega,
      CA.w_holeL (s := CA.N - 1 + CA.eS - t) (t := t) (by omega) (by omega)⟩
  · have heS1 : CA.eS = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.inC_zero_eq_holeC hS heS1]
    exact CA.exists_w_arc ⟨0, Or.inl rfl⟩

lemma exists_w_R (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC (!CA.oL) CA.pR t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eE ≤ t
  · exact ⟨CA.m + CA.lenR + CA.eE - t, by omega,
      CA.w_holeR (s := CA.m + CA.lenR + CA.eE - t) (t := t) (by omega) (by omega) (by omega)⟩
  · have heE1 : CA.eE = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.outC_last_eq_holeC hS heE1]
    exact CA.exists_w_arc ⟨Fin.last CA.m, Or.inr rfl⟩

theorem exists_w (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : ∃ s < CA.N, CA.w s = x := by
  rcases hx with ⟨i, hi | hi⟩ | hx
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_right (by decide)))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_true] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_right (by decide)))⟩
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_false] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_left rfl))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (ite_eq_left rfl))⟩
  · exact CA.exists_w_arc hx

/-! ### 沿 `B` 的次序 -/

theorem next_w (hS : S.IsSimple) {s : ℕ} (hs : s + 1 < CA.N) : CA.Next (CA.w (s + 1)) (CA.w s) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases c1 : s + 1 ≤ CA.m
  · rw [CA.w_outC_nat c1, CA.w_outC_nat (s := s) (by omega)]
    exact CA.next_outC hS s (by omega)
  by_cases c2 : s = CA.m
  · rw [CA.w_outC_fin (s := s) (k := Fin.last CA.m) (by rw [Fin.val_last]; exact c2)]
    by_cases hR0 : CA.lenR = 0
    · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
      exact CA.next_R_empty hS hR0
    · rw [CA.w_holeR (s := s + 1) (t := n) (by omega) (by omega) (by omega)]
      exact CA.next_R_last hS (by omega)
  by_cases c3 : s + 1 ≤ CA.m + CA.lenR
  · rw [CA.w_holeR (s := s + 1) (t := CA.m + CA.lenR - s - 1 + CA.eE) (by omega) c3 (by omega),
      CA.w_holeR (s := s) (t := CA.m + CA.lenR - s - 1 + CA.eE + 1) (by omega) (by omega)
        (by omega)]
    exact CA.next_R_step hS (by omega) (by omega)
  by_cases c4 : s = CA.m + CA.lenR
  · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega),
      CA.w_holeR (s := s) (t := CA.eE) (by omega) (by omega) (by omega)]
    exact CA.next_R_first hS (by omega)
  by_cases c5 : s + 1 ≤ 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_inC_nat (s := s + 1) (k := 2 * CA.m + CA.lenR - s) (by omega) c5 (by omega),
      CA.w_inC_nat (s := s) (k := 2 * CA.m + CA.lenR - s + 1) (by omega) (by omega) (by omega)]
    exact CA.next_inC hS _ (by omega)
  by_cases c6 : s = 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_holeL (s := s + 1) (t := n) (by omega) (by omega),
      CA.w_inC_fin (s := s) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_last hS (by omega)
  · rw [CA.w_holeL (s := s + 1) (t := CA.N - 2 - s + CA.eS) (by omega) (by omega),
      CA.w_holeL (s := s) (t := CA.N - 2 - s + CA.eS + 1) (by omega) (by omega)]
    exact CA.next_L_step hS (by omega) (by omega)

theorem next_w_wrap (hS : S.IsSimple) : CA.Next (CA.w 0) (CA.w (CA.N - 1)) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
  by_cases hL0 : CA.lenL = 0
  · rw [CA.w_inC_fin (s := CA.N - 1) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_empty hS hL0
  · rw [CA.w_holeL (s := CA.N - 1) (t := CA.eS) (by omega) (by omega)]
    exact CA.next_L_first hS (by omega)

/-! ### 端点的类型 -/

lemma r0_true (h : CA.oL = true) : CA.r0 = CA.N - CA.lenL := by
  unfold r0; simp [h]

lemma r0_false (h : CA.oL = false) : CA.r0 = CA.eS := by
  unfold r0; simp [h]

lemma pos_true_lt (h : CA.oL = true) {j : ℕ} (hj : j < CA.lenL) :
    (CA.r0 + j) % CA.N = CA.N - CA.lenL + j := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.r0_true h]
  exact Nat.mod_eq_of_lt (by omega)

lemma pos_true_ge (h : CA.oL = true) {j : ℕ} (hj1 : CA.lenL ≤ j) (hj2 : j < CA.N) :
    (CA.r0 + j) % CA.N = j - CA.lenL := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + j = (j - CA.lenL) + CA.N := by rw [CA.r0_true h]; omega
  rw [e, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

lemma pos_false_lt (h : CA.oL = false) {j : ℕ} (hj : CA.eS + j < CA.N) :
    (CA.r0 + j) % CA.N = CA.eS + j := by
  rw [CA.r0_false h]
  exact Nat.mod_eq_of_lt hj

lemma pos_false_last (h : CA.oL = false) (heS1 : CA.eS = 1) : (CA.r0 + (CA.N - 1)) % CA.N = 0 := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + (CA.N - 1) = CA.N := by rw [CA.r0_false h]; omega
  rw [e, Nat.mod_self]

lemma holeL_high (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna

lemma holeL_low (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna

lemma holeR_high (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_false, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna

lemma holeR_low (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_true, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna

lemma not_UI (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = false → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = true → k ≠ Fin.last CA.m) : ¬ CA.UI k := by
  intro hU
  rcases CA.UI_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a

lemma not_UO (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = true → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = false → k ≠ Fin.last CA.m) : ¬ CA.UO k := by
  intro hU
  rcases CA.UO_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a

theorem ee_high (hS : S.IsSimple) {j : ℕ} (hj : j < CA.Kk) : CA.HighPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h1 : CA.eS + j ≤ CA.m
    · rw [CA.w_outC_nat h1]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h1]; omega
      · exact absurd (hoL.symm.trans h') (by decide)
    · rw [CA.w_holeR (s := CA.eS + j) (by omega) (by omega) rfl]
      exact CA.holeR_high hS hoL (by omega) (by omega)
  · by_cases h1 : j < CA.lenL
    · rw [CA.pos_true_lt hoL h1, CA.w_holeL (s := CA.N - CA.lenL + j) (by omega) rfl]
      exact CA.holeL_high hS hoL (by omega) (by omega)
    · have h2 : j - CA.lenL ≤ CA.m := by omega
      rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_nat h2]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h2]; omega

theorem ee_mixed1 (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk ≤ j) (h2 : j < CA.Kk + CA.eE) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heE1 : CA.eE = 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega),
      CA.w_inC_fin (s := CA.eS + j) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_last hS heE1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_outC_fin (s := j - CA.lenL) (k := Fin.last CA.m) (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_outC hS _ (CA.UI_last hS heE1 hoL)

theorem ee_low (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk + CA.eE ≤ j) (h2 : j < 2 * CA.Kk + CA.eE) :
    CA.LowPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h3 : CA.eS + j ≤ 2 * CA.m + 1 + CA.lenR
    · have h4 : 2 * CA.m + 1 + CA.lenR - (CA.eS + j) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := CA.eS + j) (by omega) h3 rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h4]; omega
    · rw [CA.w_holeL (s := CA.eS + j) (by omega) rfl]
      exact CA.holeL_low hS hoL (by omega) (by omega)
  · rw [CA.pos_true_ge hoL (by omega) (by omega)]
    by_cases h3 : j - CA.lenL ≤ CA.m + CA.lenR
    · rw [CA.w_holeR (s := j - CA.lenL) (by omega) h3 rfl]
      exact CA.holeR_low hS hoL (by omega) (by omega)
    · have h4 : 2 * CA.m + 1 + CA.lenR - (j - CA.lenL) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := j - CA.lenL) (by omega) (by omega) rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h4]; omega
      · exact absurd (hoL.symm.trans h') (by decide)

theorem ee_mixed2 (hS : S.IsSimple) {j : ℕ} (h1 : 2 * CA.Kk + CA.eE ≤ j) (h2 : j < CA.N) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heS1 : CA.eS = 1 := by omega
  obtain rfl : j = CA.N - 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_last hoL heS1, CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
    exact CA.mixedPart_outC hS _ (CA.UI_zero hS heS1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_inC_fin (s := CA.N - 1 - CA.lenL) (k := 0) (by omega) (by omega)
        (by rw [Fin.val_zero]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_zero hS heS1 hoL)

end CylArc

end GNW.CMap
