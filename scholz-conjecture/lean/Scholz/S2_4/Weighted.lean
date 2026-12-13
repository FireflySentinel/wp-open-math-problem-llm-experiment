module

public import Scholz.S2_4.Group

@[expose] public section

/-!
# 加权路径数

W Φ x u：从 u 倒读到 0 的路径，每在 Φ 的门取小父一次就乘 x(门)。
* 按取法展开：Σ_{S ⊆ Φ∩[0,u]} (Π_{i∈S} x i)·cnt_S(u) = W Φ x u；
* x ≡ 1 时 W = a；
* 使用某个小槽 j 的路径数 D_j(u) = a_u − W(1−e_j)(u) 满足 D_j(u)·a_j ≤ sv_j·a_u，
  即从末端均匀取路径时经过 j 的小槽的比例至多 sv_j/a_j。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

open Classical in
/-- 加权路径数。 -/
noncomputable def W (Φ : Finset ℕ) (x : ℕ → ℕ) (u : ℕ) : ℕ :=
  if hu : 0 < u ∧ u ≤ C.N then
    have h1 : C.bp u < u := C.bp_lt u hu.1 hu.2
    have h2 : C.sp u < u := C.sp_lt hu.1 hu.2
    W Φ x (C.bp u) + (if u ∈ Φ then x u else 1) * W Φ x (C.sp u)
  else if u = 0 then 1 else 0
termination_by u

lemma W_zero (Φ : Finset ℕ) (x : ℕ → ℕ) : C.W Φ x 0 = 1 := by
  rw [W, dif_neg (by omega), if_pos rfl]

lemma W_unfold (Φ : Finset ℕ) (x : ℕ → ℕ) {u : ℕ} (h0 : 0 < u) (hN : u ≤ C.N) :
    C.W Φ x u = C.W Φ x (C.bp u) + (if u ∈ Φ then x u else 1) * C.W Φ x (C.sp u) := by
  rw [W, dif_pos ⟨h0, hN⟩]

lemma W_one (Φ : Finset ℕ) : ∀ u, u ≤ C.N → C.W Φ (fun _ => 1) u = C.a u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hN
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [W_zero, C.a_zero]
    · rw [C.W_unfold Φ _ h0 hN, ih _ (C.bp_lt u h0 hN) (by have := C.bp_lt u h0 hN; omega),
        ih _ (C.sp_lt h0 hN) (by have := C.sp_lt h0 hN; omega), C.a_eq u h0 hN]
      split_ifs <;> ring

/-- 按取法展开加权路径数。 -/
theorem sum_weighted (Φ : Finset ℕ) (hΦ : ∀ x ∈ Φ, 0 < x) (x : ℕ → ℕ) :
    ∀ u, u ≤ C.N →
      ∑ S ∈ (Φle Φ u).powerset, (∏ i ∈ S, x i) * C.cnt Φ S 0 u = C.W Φ x u := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · have : Φle Φ 0 = ∅ := by
        ext y; simp only [mem_Φle, Finset.notMem_empty, iff_false, not_and]
        intro hy hy0; have := hΦ y hy; omega
      rw [this]; simp [C.cnt_self, C.W_zero]
    have h1 : C.bp u < u := C.bp_lt u hu0 huN
    have h2 : C.sp u < u := C.sp_lt hu0 huN
    rw [C.W_unfold Φ x hu0 huN]
    simp_rw [C.cnt_unfold (Φ := Φ) (w := 0) hu0 huN, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · -- 大父槽
      rw [← ih _ h1 (by omega)]
      unfold bterm
      have : ∀ S ∈ (Φle Φ u).powerset,
          (∏ i ∈ S, x i) * (if u ∈ Φ ∧ u ∈ S then 0 else
            (if Disjoint S (Ioo (C.bp u) u) then C.cnt Φ S 0 (C.bp u) else 0)) =
          (if S ∈ (Φle Φ (C.bp u)).powerset then (∏ i ∈ S, x i) * C.cnt Φ S 0 (C.bp u)
            else 0) := by
        intro S hS
        rw [Finset.mem_powerset] at hS
        have key : (¬ (u ∈ Φ ∧ u ∈ S) ∧ Disjoint S (Ioo (C.bp u) u)) ↔
            S ⊆ Φle Φ (C.bp u) := by
          constructor
          · rintro ⟨hn, hd⟩ y hy
            have hy' := hS hy
            rw [mem_Φle] at hy' ⊢
            refine ⟨hy'.1, ?_⟩
            by_contra hgt
            rw [not_le] at hgt
            rcases lt_or_eq_of_le hy'.2 with hlt | heq
            · exact Finset.disjoint_left.mp hd hy (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩)
            · subst heq; exact hn ⟨hy'.1, hy⟩
          · intro hsub
            refine ⟨?_, ?_⟩
            · rintro ⟨-, hu⟩
              have := (mem_Φle.mp (hsub hu)).2; omega
            · rw [Finset.disjoint_left]
              intro y hy hy2
              have := (mem_Φle.mp (hsub hy)).2
              rw [Finset.mem_Ioo] at hy2; omega
        simp only [Finset.mem_powerset]
        by_cases hc : S ⊆ Φle Φ (C.bp u)
        · obtain ⟨hn, hd⟩ := key.mpr hc
          rw [if_neg hn, if_pos hd, if_pos hc]
        · rw [if_neg hc]
          by_cases hn : u ∈ Φ ∧ u ∈ S
          · rw [if_pos hn, mul_zero]
          · rw [if_neg hn]
            have : ¬ Disjoint S (Ioo (C.bp u) u) := fun hd => hc (key.mp ⟨hn, hd⟩)
            rw [if_neg this, mul_zero]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h
        refine ⟨fun y hy => ?_, h⟩
        have := mem_Φle.mp (h hy); exact mem_Φle.mpr ⟨this.1, by omega⟩
    · -- 小父槽
      rw [← ih _ h2 (by omega)]
      unfold sterm
      by_cases huΦ : u ∈ Φ
      · rw [if_pos huΦ, Finset.mul_sum]
        have : ∀ S ∈ (Φle Φ u).powerset,
            (∏ i ∈ S, x i) * (if u ∈ Φ ∧ u ∉ S then 0 else
              (if Disjoint S (Ioo (C.sp u) u) then C.cnt Φ S 0 (C.sp u) else 0)) =
            (if u ∈ S ∧ S.erase u ⊆ Φle Φ (C.sp u) then
              x u * ((∏ i ∈ S.erase u, x i) * C.cnt Φ (S.erase u) 0 (C.sp u)) else 0) := by
          intro S hS
          rw [Finset.mem_powerset] at hS
          by_cases huS : u ∈ S
          · have hcongr : C.cnt Φ S 0 (C.sp u) = C.cnt Φ (S.erase u) 0 (C.sp u) :=
              C.cnt_congr Φ 0 (C.sp u) (fun y hy => by
                rw [Finset.mem_erase]; constructor
                · intro h; exact ⟨by omega, h⟩
                · intro h; exact h.2)
            have hprod : ∏ i ∈ S, x i = x u * ∏ i ∈ S.erase u, x i :=
              (Finset.mul_prod_erase S x huS).symm
            have key : Disjoint S (Ioo (C.sp u) u) ↔ S.erase u ⊆ Φle Φ (C.sp u) := by
              constructor
              · intro hd y hy
                rw [Finset.mem_erase] at hy
                have hy' := mem_Φle.mp (hS hy.2)
                rw [mem_Φle]; refine ⟨hy'.1, ?_⟩
                by_contra hgt; rw [not_le] at hgt
                have : y < u := lt_of_le_of_ne hy'.2 hy.1
                exact Finset.disjoint_left.mp hd hy.2 (Finset.mem_Ioo.mpr ⟨hgt, this⟩)
              · intro hsub
                rw [Finset.disjoint_left]
                intro y hy hy2
                rw [Finset.mem_Ioo] at hy2
                have : y ∈ S.erase u := Finset.mem_erase.mpr ⟨by omega, hy⟩
                have := (mem_Φle.mp (hsub this)).2; omega
            rw [if_neg (by tauto), hcongr, hprod]
            by_cases hd : Disjoint S (Ioo (C.sp u) u)
            · rw [if_pos hd, if_pos ⟨huS, key.mp hd⟩]; ring
            · rw [if_neg hd, if_neg (fun h => hd (key.mpr h.2)), mul_zero]
          · rw [if_pos ⟨huΦ, huS⟩, if_neg (fun h => huS h.1), mul_zero]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        apply Finset.sum_nbij' (fun S => S.erase u) (fun S => insert u S)
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_coe] at hS ⊢
          exact hS.2.2
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_coe] at hS ⊢
          have hnot : u ∉ S := fun h => by have := (mem_Φle.mp (hS h)).2; omega
          refine ⟨?_, Finset.mem_insert_self u S, ?_⟩
          · intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact mem_Φle.mpr ⟨huΦ, le_rfl⟩
            · have := mem_Φle.mp (hS hy); exact mem_Φle.mpr ⟨this.1, by omega⟩
          · rw [Finset.erase_insert hnot]; exact hS
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_coe] at hS
          exact Finset.insert_erase hS.2.1
        · intro S hS
          simp only [Finset.mem_coe, Finset.mem_powerset] at hS
          have hnot : u ∉ S := fun h => by have := (mem_Φle.mp (hS h)).2; omega
          exact Finset.erase_insert hnot
        · intro S hS; rfl
      · rw [if_neg huΦ, one_mul]
        have : ∀ S ∈ (Φle Φ u).powerset,
            (∏ i ∈ S, x i) * (if u ∈ Φ ∧ u ∉ S then 0 else
              (if Disjoint S (Ioo (C.sp u) u) then C.cnt Φ S 0 (C.sp u) else 0)) =
            (if S ∈ (Φle Φ (C.sp u)).powerset then (∏ i ∈ S, x i) * C.cnt Φ S 0 (C.sp u)
              else 0) := by
          intro S hS
          rw [Finset.mem_powerset] at hS
          rw [if_neg (fun h => huΦ h.1)]
          have key : Disjoint S (Ioo (C.sp u) u) ↔ S ⊆ Φle Φ (C.sp u) := by
            constructor
            · intro hd y hy
              have hy' := mem_Φle.mp (hS hy)
              rw [mem_Φle]; refine ⟨hy'.1, ?_⟩
              by_contra hgt; rw [not_le] at hgt
              have hne : y ≠ u := fun h => huΦ (h ▸ hy'.1)
              have : y < u := lt_of_le_of_ne hy'.2 hne
              exact Finset.disjoint_left.mp hd hy (Finset.mem_Ioo.mpr ⟨hgt, this⟩)
            · intro hsub
              rw [Finset.disjoint_left]
              intro y hy hy2
              rw [Finset.mem_Ioo] at hy2
              have := (mem_Φle.mp (hsub hy)).2; omega
          simp only [Finset.mem_powerset]
          by_cases hd : Disjoint S (Ioo (C.sp u) u)
          · rw [if_pos hd, if_pos (key.mp hd)]
          · rw [if_neg hd, if_neg (fun h => hd (key.mpr h)), mul_zero]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        congr 1
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h
          refine ⟨fun y hy => ?_, h⟩
          have := mem_Φle.mp (h hy); exact mem_Φle.mpr ⟨this.1, by omega⟩

/-! ## 经过一个小槽的路径的比例 -/

/-- 只把 j 的小槽权重置 0 的权重。 -/
def offAt (j : ℕ) : ℕ → ℕ := fun i => if i = j then 0 else 1

lemma W_le_a (Φ : Finset ℕ) (x : ℕ → ℕ) (hx : ∀ i, x i ≤ 1) :
    ∀ u, u ≤ C.N → C.W Φ x u ≤ C.a u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hN
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [W_zero, C.a_zero]
    · have hb := ih _ (C.bp_lt u h0 hN) (by have := C.bp_lt u h0 hN; omega)
      have hs := ih _ (C.sp_lt h0 hN) (by have := C.sp_lt h0 hN; omega)
      rw [C.W_unfold Φ x h0 hN, C.a_eq u h0 hN]
      have : (if u ∈ Φ then x u else 1) ≤ 1 := by split_ifs; exact hx u; exact le_rfl
      have := Nat.mul_le_mul this hs
      omega

lemma W_offAt_eq_a_of_lt (Φ : Finset ℕ) (j : ℕ) :
    ∀ u, u < j → u ≤ C.N → C.W Φ (offAt j) u = C.a u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hj hN
    rcases Nat.eq_zero_or_pos u with rfl | h0
    · rw [W_zero, C.a_zero]
    · have h1 := C.bp_lt u h0 hN
      have h2 := C.sp_lt h0 hN
      rw [C.W_unfold Φ _ h0 hN, ih _ h1 (by omega) (by omega), ih _ h2 (by omega) (by omega),
        C.a_eq u h0 hN]
      have : (if u ∈ Φ then offAt j u else 1) = 1 := by
        unfold offAt; split_ifs <;> first | rfl | omega
      rw [this, one_mul]

/-- 使用 j 的小槽的路径数 D_j(u) = a_u − W(offAt j)(u) 满足 D_j(u)·a_j ≤ sv_j·a_u。 -/
theorem through_slot_le (Φ : Finset ℕ) {j : ℕ} (hjΦ : j ∈ Φ) (hj0 : 0 < j) (hjN : j ≤ C.N) :
    ∀ u, u ≤ C.N → (C.a u - C.W Φ (offAt j) u) * C.a j ≤ C.sv j * C.a u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hN
    have hle : ∀ v, v ≤ C.N → C.W Φ (offAt j) v ≤ C.a v :=
      C.W_le_a Φ _ (fun i => by unfold offAt; split_ifs <;> omega)
    rcases lt_trichotomy u j with hlt | rfl | hgt
    · rw [C.W_offAt_eq_a_of_lt Φ j u hlt hN, Nat.sub_self, zero_mul]; exact Nat.zero_le _
    · have h1 := C.bp_lt u hj0 hjN
      rw [C.W_unfold Φ _ hj0 hjN, if_pos hjΦ]
      have hoff : offAt u u = 0 := by simp [offAt]
      rw [hoff, zero_mul, Nat.add_zero, C.W_offAt_eq_a_of_lt Φ u _ h1 (by omega)]
      have := C.bv_add_sv hj0 hjN
      unfold bv at this
      have e : C.a u - C.a (C.bp u) = C.sv u := by omega
      rw [e]
    · have h0 : 0 < u := by omega
      have h1 := C.bp_lt u h0 hN
      have h2 := C.sp_lt h0 hN
      have ib := ih _ h1 (by omega)
      have is := ih _ h2 (by omega)
      have hb := hle _ (show C.bp u ≤ C.N by omega)
      have hs := hle _ (show C.sp u ≤ C.N by omega)
      rw [C.W_unfold Φ _ h0 hN, C.a_eq u h0 hN]
      have : (if u ∈ Φ then offAt j u else 1) = 1 := by
        unfold offAt; split_ifs <;> first | rfl | omega
      rw [this, one_mul]
      have e : C.a (C.bp u) + C.a (C.sp u) - (C.W Φ (offAt j) (C.bp u) + C.W Φ (offAt j) (C.sp u))
          = (C.a (C.bp u) - C.W Φ (offAt j) (C.bp u)) + (C.a (C.sp u) - C.W Φ (offAt j) (C.sp u)) := by
        omega
      rw [e, add_mul, mul_add]
      exact Nat.add_le_add ib is

end Scholz.Chain
