module

public import Mathlib

@[expose] public section

/-!
# 周期事件序列里的短换洞间隔（PROOF.md (2) 的计数部分）

`E` 是 `ℕ` 上周期为 `P` 的事件谓词，每个事件 `t` 有进值 `fin t`、出值 `fout t`，都取 `0`、`1`，也是周期的。
记 `Σ` 为一个周期里各事件 `fout − fin` 之和。若 `Σ ≠ 0`，则有相邻两个事件 `p < e`（中间没有事件，
`e ≤ p + P`），`fout p ≠ fin e`，并且 `(e − p) · |Σ| ≤ P`。

证明：`nxt t` 为 `t` 之后的第一个事件。`t ↦ nxt t mod P` 是一个周期内事件集 `T` 上的双射，于是
`∑_T (nxt t − t) = P`，`∑_T (fin (nxt t) − fout t) = −Σ`。换洞值在 `−1, 0, 1` 中，与 `−Σ` 同号的至少 `|Σ|` 个，
它们的间隔之和不超过 `P`，其中最短的一个满足要求。
-/

namespace GNW

theorem exists_gap_short {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E]
    (fin fout : ℕ → ℤ) (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hfin01 : ∀ t, 0 ≤ fin t ∧ fin t ≤ 1) (hfout01 : ∀ t, 0 ≤ fout t ∧ fout t ≤ 1)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e ∧
      ((e - p : ℕ) : ℤ) * |∑ t ∈ (Finset.range P).filter E, (fout t - fin t)| ≤ P := by
  classical
  set T := (Finset.range P).filter E with hT
  set Sg := ∑ t ∈ T, (fout t - fin t) with hSg
  -- 周期延伸
  have hEk : ∀ t k, E (t + k * P) ↔ E t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hE, ih]
  have hfink : ∀ t k, fin (t + k * P) = fin t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hfin, ih]
  have hEmod : ∀ t, E t ↔ E (t % P) := by
    intro t
    have h := hEk (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hfinmod : ∀ t, fin t = fin (t % P) := by
    intro t
    have h := hfink (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hmemT : ∀ t, t ∈ T ↔ t < P ∧ E t := by
    intro t; simp [hT]
  -- `T` 非空
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hSg, h, Finset.sum_empty] at hsum
    exact hsum rfl
  obtain ⟨t₀, ht₀⟩ := hTne
  have ht₀E : E t₀ := ((hmemT t₀).1 ht₀).2
  -- 下一个事件
  have hex : ∀ t, ∃ e, t < e ∧ E e := by
    intro t
    refine ⟨t₀ + (t + 1) * P, ?_, (hEk t₀ (t + 1)).2 ht₀E⟩
    have : t + 1 ≤ (t + 1) * P := Nat.le_mul_of_pos_right _ hP
    omega
  set nxt : ℕ → ℕ := fun t => Nat.find (hex t) with hnxtdef
  have hnxt : ∀ t, t < nxt t ∧ E (nxt t) := fun t => Nat.find_spec (hex t)
  have hnxt_min : ∀ t s, t < s → s < nxt t → ¬ E s := fun t s h1 h2 hs =>
    Nat.find_min (hex t) h2 ⟨h1, hs⟩
  have hnxt_le : ∀ t s, t < s → E s → nxt t ≤ s := fun t s h1 hs =>
    Nat.find_min' (hex t) ⟨h1, hs⟩
  have hnxt_P : ∀ t, E t → nxt t ≤ t + P := fun t ht =>
    hnxt_le t (t + P) (by omega) ((hE t).2 ht)
  -- `t ↦ nxt t mod P` 是 `T` 上的双射
  set g : ℕ → ℕ := fun t => nxt t % P with hgdef
  have hg_mem : ∀ t ∈ T, g t ∈ T := by
    intro t _
    rw [hmemT]
    exact ⟨Nat.mod_lt _ hP, (hEmod _).1 (hnxt t).2⟩
  have hlt_of : ∀ t ∈ T, ∀ t' ∈ T, t < t' → nxt t < nxt t' ∧ nxt t' < nxt t + P := by
    intro t ht t' ht' hlt
    have h1 := (hmemT t).1 ht
    have h2 := (hmemT t').1 ht'
    have a1 : nxt t ≤ t' := hnxt_le t t' hlt h2.2
    have a2 : t' < nxt t' := (hnxt t').1
    have a3 : nxt t' ≤ t + P := hnxt_le t' (t + P) (by omega) ((hE t).2 h1.2)
    have a4 : t < nxt t := (hnxt t).1
    omega
  have hmod_ne : ∀ a b : ℕ, a < b → b < a + P → a % P ≠ b % P := by
    intro a b h1 h2 h
    have hd : P ∣ b - a := (Nat.modEq_iff_dvd' h1.le).1 h
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  have hg_inj : Set.InjOn g T := by
    intro t ht t' ht' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨b1, b2⟩ := hlt_of t ht t' ht' hlt
      exact hmod_ne _ _ b1 b2 h
    · obtain ⟨b1, b2⟩ := hlt_of t' ht' t ht hlt
      exact hmod_ne _ _ b1 b2 h.symm
  have himg : T.image g = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact hg_mem t ht
    · rw [Finset.card_image_of_injOn hg_inj]
  have hsum_g : ∀ F : ℕ → ℤ, ∑ t ∈ T, F (g t) = ∑ u ∈ T, F u := by
    intro F
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hg_inj]
  -- (W) 换洞值之和
  have hW : ∑ t ∈ T, (fin (nxt t) - fout t) = -Sg := by
    have e1 : ∑ t ∈ T, fin (nxt t) = ∑ t ∈ T, fin t := by
      rw [← hsum_g fin]
      exact Finset.sum_congr rfl fun t _ => hfinmod (nxt t)
    rw [Finset.sum_sub_distrib, e1, hSg, Finset.sum_sub_distrib]
    ring
  -- (L) 间隔之和
  obtain ⟨tm, htmT, htm_max⟩ : ∃ tm ∈ T, ∀ t ∈ T, t ≤ tm :=
    ⟨T.max' ⟨t₀, ht₀⟩, T.max'_mem _, fun t ht => T.le_max' t ht⟩
  have hdiv : ∀ t ∈ T, nxt t / P = if t = tm then 1 else 0 := by
    intro t ht
    have h1 := (hmemT t).1 ht
    have hle := hnxt_P t h1.2
    split_ifs with htm
    · subst htm
      have hge : P ≤ nxt t := by
        by_contra hcon
        push_neg at hcon
        have := htm_max (nxt t) ((hmemT _).2 ⟨hcon, (hnxt t).2⟩)
        have := (hnxt t).1
        omega
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · have hlt : t < tm := lt_of_le_of_ne (htm_max t ht) htm
      have := hnxt_le t tm hlt ((hmemT tm).1 htmT).2
      have := ((hmemT tm).1 htmT).1
      exact Nat.div_eq_of_lt (by omega)
  have hL : ∑ t ∈ T, ((nxt t : ℤ) - t) = P := by
    have e1 : ∀ t, (nxt t : ℤ) = (g t : ℤ) + P * (nxt t / P : ℕ) := by
      intro t
      have h := (Nat.mod_add_div (nxt t) P).symm
      simp only [hgdef]
      exact_mod_cast h
    have e2 : ∑ t ∈ T, (g t : ℤ) = ∑ t ∈ T, (t : ℤ) := hsum_g (fun u => (u : ℤ))
    have e3 : ∑ t ∈ T, ((nxt t / P : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_congr rfl fun t ht => by rw [hdiv t ht]]
      push_cast
      rw [Finset.sum_ite_eq' T tm (fun _ => (1 : ℤ)), ite_eq_left_iff.2 (fun h => absurd htmT h)]
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum, e3]
    ring
  -- 与 `−Σ` 同号的换洞
  set sg : ℤ := if 0 < Sg then -1 else 1 with hsg
  have hsgabs : sg * (-Sg) = |Sg| := by
    rw [hsg]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have hw_bd : ∀ t, sg * (fin (nxt t) - fout t) ≤ 1 := by
    intro t
    have := hfin01 (nxt t)
    have := hfout01 t
    rw [hsg]; split_ifs <;> linarith
  set Gs := T.filter fun t => sg * (fin (nxt t) - fout t) = 1 with hGs
  have hcount : |Sg| ≤ Gs.card := by
    rw [← hsgabs, ← hW, Finset.mul_sum]
    calc ∑ t ∈ T, sg * (fin (nxt t) - fout t)
        ≤ ∑ t ∈ T, (if sg * (fin (nxt t) - fout t) = 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h
          · rw [h]
          · have h1 := hw_bd t
            have h2 : sg * (fin (nxt t) - fout t) ≠ 1 := h
            have hint : ∀ z : ℤ, z ≤ 1 → z ≠ 1 → z ≤ 0 := fun z a b => by omega
            exact hint _ h1 h2
      _ = Gs.card := by rw [Finset.sum_boole, hGs]
  have hSgpos : 0 < |Sg| := abs_pos.2 hsum
  have hGne : Gs.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast lt_of_lt_of_le hSgpos hcount
  -- 最短的一个
  have hex_short : ∃ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| ≤ P := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ t ∈ Gs, (P : ℤ) < ∑ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| :=
      Finset.sum_lt_sum_of_nonempty hGne fun t ht => hcon t ht
    have hsub : ∑ t ∈ Gs, ((nxt t : ℤ) - t) ≤ ∑ t ∈ T, ((nxt t : ℤ) - t) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t _ _
      have := (hnxt t).1
      omega
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hlt
    have h1 : (Gs.card : ℤ) * P ≥ |Sg| * P := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2 : (∑ t ∈ Gs, ((nxt t : ℤ) - t)) * |Sg| ≤ P * |Sg| := by
      rw [hL] at hsub
      exact mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
    nlinarith
  obtain ⟨t, htG, hshort⟩ := hex_short
  have htT : t ∈ T := (Finset.mem_filter.1 htG).1
  have htw : sg * (fin (nxt t) - fout t) = 1 := (Finset.mem_filter.1 htG).2
  have htP := (hmemT t).1 htT
  refine ⟨t, nxt t, htP.2, (hnxt t).2, (hnxt t).1, hnxt_P t htP.2, fun s h1 h2 => hnxt_min t s h1 h2,
    ?_, ?_⟩
  · intro h
    rw [h, sub_self, mul_zero] at htw
    exact zero_ne_one htw
  · rw [Nat.cast_sub (hnxt t).1.le]
    exact hshort

end GNW
