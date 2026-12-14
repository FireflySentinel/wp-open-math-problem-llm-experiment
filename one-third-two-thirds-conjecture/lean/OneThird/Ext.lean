import OneThird.Basic

/-!
# Basic API for linear extensions, probabilities and expectations
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type*} [DecidableEq α]

namespace FP

variable (P : FP α)

theorem mem_ext {l : List α} : l ∈ P.ext ↔ P.IsExt l := by
  unfold ext
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [List.perm_ext_iff_of_nodup h.1 (Finset.nodup_toList _)]
    intro x
    rw [h.2.1 x, Finset.mem_toList]

/-- Every finite ground set carries a list compatible with the order. -/
theorem exists_isExt_aux (T : Finset α) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ T) ∧ l.Pairwise (fun a b => ¬ P.lt b a) := by
  induction T using Finset.strongInduction with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    · obtain ⟨m, hm, hmin⟩ :=
        T.exists_min_image (fun x => (T.filter (fun z => P.lt z x)).card) hne
      have hmin' : ∀ z ∈ T, ¬ P.lt z m := by
        intro z hz hzm
        have h1 := hmin z hz
        have hsub : T.filter (fun y => P.lt y z) ⊂ T.filter (fun y => P.lt y m) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨z, by simp [hz, hzm], by simp [P.irrefl]⟩
          · intro y hy
            simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, P.trans hy.2 hzm⟩
        have h2 := Finset.card_lt_card hsub
        omega
      obtain ⟨l, hnd, hmem, hpw⟩ := ih (T.erase m) (Finset.erase_ssubset hm)
      refine ⟨m :: l, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun h => by simpa using (hmem m).1 h, hnd⟩
      · intro x
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, h⟩)
          · exact hm
          · exact h
        · intro hx
          by_cases h : x = m
          · exact Or.inl h
          · exact Or.inr ⟨h, hx⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => hmin' b ((Finset.mem_erase.1 ((hmem b).1 hb)).2), hpw⟩

theorem ext_nonempty : P.ext.Nonempty := by
  obtain ⟨l, h1, h2, h3⟩ := P.exists_isExt_aux P.S
  exact ⟨l, P.mem_ext.2 ⟨h1, h2, h3⟩⟩

theorem e_pos : 0 < P.e := Finset.card_pos.2 P.ext_nonempty

theorem e_pos_real : (0 : ℝ) < P.e := by
  exact_mod_cast P.e_pos

theorem IsExt.length {P : FP α} {l : List α} (hl : P.IsExt l) : l.length = P.S.card := by
  rw [← List.toFinset_card_of_nodup hl.1]
  congr 1
  ext x
  rw [List.mem_toFinset]
  exact hl.2.1 x

theorem rk_pos (l : List α) (a : α) : 1 ≤ rk l a := by
  unfold rk; omega

theorem rk_le {l : List α} (hl : l ∈ P.ext) {a : α} (ha : a ∈ P.S) : rk l a ≤ P.S.card := by
  have h := P.mem_ext.1 hl
  have hmem : a ∈ l := (h.2.1 a).2 ha
  have h1 := List.idxOf_lt_length_of_mem hmem
  rw [h.length] at h1
  unfold rk
  omega

theorem rk_lt_rk {l : List α} (hl : l ∈ P.ext) {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S)
    (hab : P.lt a b) : rk l a < rk l b := by
  have h := P.mem_ext.1 hl
  have hma : a ∈ l := (h.2.1 a).2 ha
  have hmb : b ∈ l := (h.2.1 b).2 hb
  have ia := List.idxOf_lt_length_of_mem hma
  have ib := List.idxOf_lt_length_of_mem hmb
  unfold rk
  rcases Nat.lt_trichotomy (List.idxOf a l) (List.idxOf b l) with h1 | h1 | h1
  · omega
  · have : a = b := (List.idxOf_inj hma).1 h1
    subst this
    exact absurd hab (P.irrefl _)
  · have h2 := List.pairwise_iff_getElem.1 h.2.2 _ _ ib ia h1
    simp only [List.getElem_idxOf] at h2
    exact absurd hab h2

theorem rk_inj {l : List α} (hl : l ∈ P.ext) {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S)
    (h : rk l a = rk l b) : a = b := by
  have hma : a ∈ l := ((P.mem_ext.1 hl).2.1 a).2 ha
  unfold rk at h
  exact (List.idxOf_inj hma).1 (by omega)

/-- `Pr` as a normalized sum of indicators. -/
theorem Pr_eq_sum (E : List α → Prop) :
    P.Pr E = (∑ l ∈ P.ext, if E l then (1 : ℝ) else 0) / P.e := by
  unfold Pr cnt
  rw [Finset.sum_boole]

theorem Pr_nonneg (E : List α → Prop) : 0 ≤ P.Pr E := by
  unfold Pr
  positivity

theorem Pr_le_one (E : List α → Prop) : P.Pr E ≤ 1 := by
  unfold Pr cnt
  rw [div_le_one P.e_pos_real]
  exact_mod_cast Finset.card_filter_le _ _

theorem Pr_true : P.Pr (fun _ => True) = 1 := by
  rw [P.Pr_eq_sum]
  simp only [ite_eq_left trivial, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt P.e_pos_real)

theorem Pr_false : P.Pr (fun _ => False) = 0 := by
  unfold Pr cnt
  simp

theorem Pr_compl (E : List α → Prop) : P.Pr (fun l => ¬ E l) = 1 - P.Pr E := by
  rw [P.Pr_eq_sum, P.Pr_eq_sum, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun l _ => by by_cases h : E l <;> simp [h])]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt P.e_pos_real)

theorem Pr_mono {E F : List α → Prop} (h : ∀ l ∈ P.ext, E l → F l) : P.Pr E ≤ P.Pr F := by
  rw [P.Pr_eq_sum, P.Pr_eq_sum]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  apply Finset.sum_le_sum
  intro l hl
  by_cases hE : E l
  · simp [hE, h l hl hE]
  · rw [ite_eq_right hE]
    split_ifs <;> norm_num

theorem Pr_congr {E F : List α → Prop} (h : ∀ l ∈ P.ext, (E l ↔ F l)) : P.Pr E = P.Pr F :=
  le_antisymm (P.Pr_mono fun l hl => (h l hl).1) (P.Pr_mono fun l hl => (h l hl).2)

theorem Pr_or {E F : List α → Prop} (h : ∀ l ∈ P.ext, ¬ (E l ∧ F l)) :
    P.Pr (fun l => E l ∨ F l) = P.Pr E + P.Pr F := by
  rw [P.Pr_eq_sum, P.Pr_eq_sum, P.Pr_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have := h l hl
  by_cases hE : E l <;> by_cases hF : F l <;> simp_all

theorem Pr_or_le (E F : List α → Prop) : P.Pr (fun l => E l ∨ F l) ≤ P.Pr E + P.Pr F := by
  rw [P.Pr_eq_sum, P.Pr_eq_sum, P.Pr_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (le_of_lt P.e_pos_real)
  apply Finset.sum_le_sum
  intro l _
  by_cases hE : E l <;> by_cases hF : F l <;> simp [hE, hF]

theorem Pr_and_add_and_not (E F : List α → Prop) :
    P.Pr (fun l => E l ∧ F l) + P.Pr (fun l => E l ∧ ¬ F l) = P.Pr E := by
  rw [P.Pr_eq_sum, P.Pr_eq_sum, P.Pr_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  by_cases hE : E l <;> by_cases hF : F l <;> simp [hE, hF]

theorem Ex_add (X Y : List α → ℝ) : P.Ex (fun l => X l + Y l) = P.Ex X + P.Ex Y := by
  unfold Ex
  rw [Finset.sum_add_distrib, add_div]

theorem Ex_sub (X Y : List α → ℝ) : P.Ex (fun l => X l - Y l) = P.Ex X - P.Ex Y := by
  unfold Ex
  rw [Finset.sum_sub_distrib, sub_div]

theorem Ex_const_mul (c : ℝ) (X : List α → ℝ) : P.Ex (fun l => c * X l) = c * P.Ex X := by
  unfold Ex
  rw [← Finset.mul_sum, mul_div_assoc]

theorem Ex_const (c : ℝ) : P.Ex (fun _ => c) = c := by
  unfold Ex
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (ne_of_gt P.e_pos_real)

theorem Ex_mono {X Y : List α → ℝ} (h : ∀ l ∈ P.ext, X l ≤ Y l) : P.Ex X ≤ P.Ex Y := by
  unfold Ex
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (le_of_lt P.e_pos_real)

theorem Ex_congr {X Y : List α → ℝ} (h : ∀ l ∈ P.ext, X l = Y l) : P.Ex X = P.Ex Y := by
  unfold Ex
  rw [Finset.sum_congr rfl h]

theorem Ex_indicator (E : List α → Prop) : P.Ex (fun l => if E l then 1 else 0) = P.Pr E := by
  rw [P.Pr_eq_sum]
  rfl

theorem Ex_sum {ι : Type*} (s : Finset ι) (X : ι → List α → ℝ) :
    P.Ex (fun l => ∑ i ∈ s, X i l) = ∑ i ∈ s, P.Ex (X i) := by
  unfold Ex
  rw [Finset.sum_comm, Finset.sum_div]

theorem Ex_nonneg {X : List α → ℝ} (h : ∀ l ∈ P.ext, 0 ≤ X l) : 0 ≤ P.Ex X := by
  unfold Ex
  exact div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

theorem prec_add_prec {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S) (hab : a ≠ b) :
    P.prec a b + P.prec b a = 1 := by
  unfold prec
  have hdis : ∀ l ∈ P.ext, ¬ (rk l a < rk l b ∧ rk l b < rk l a) :=
    fun l _ h => absurd h.1 (not_lt.2 h.2.le)
  rw [← P.Pr_or hdis, ← P.Pr_true]
  apply P.Pr_congr
  intro l hl
  have hne : rk l a ≠ rk l b := fun h => hab (P.rk_inj hl ha hb h)
  simp only [iff_true]
  omega

theorem prec_eq_zero_of_lt {a b : α} (ha : a ∈ P.S) (hb : b ∈ P.S) (hab : P.lt b a) :
    P.prec a b = 0 := by
  unfold prec
  rw [← P.Pr_false]
  apply P.Pr_congr
  intro l hl
  have := P.rk_lt_rk hl hb ha hab
  simp only [iff_false, not_lt]
  omega

end FP

end OneThird
