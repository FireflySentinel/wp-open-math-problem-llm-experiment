module

public import Scholz.S2_4.Layers

@[expose] public section

/-!
# 指定取法的路径数（2.1 节的计数对象）

给定一批“记录的门” Φ（实际取 F 门）和 S ⊆ Φ（路径实际使用的小槽），
cnt Φ S w u 是从 u 倒读到 w、在 (w, u] 中恰好使用 S 的那些小槽的路径数：
在 Φ ∩ S 的门只能取小父，在 Φ \ S 的门只能取大父，其余门两槽都可取，
并且不能跳过 S 中的门（相应的区间条件 Disjoint S (Ioo p u)）。

主要结论：对 u ≤ N，∑_{S ⊆ Φ ∩ [1,u]} cnt Φ S 0 u = a u（每条路径恰属一种取法）。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

open Classical in
/-- 从 u 倒读到 w、在 (w,u] 中恰好使用 S 的小槽的路径数。 -/
noncomputable def cnt (Φ S : Finset ℕ) (w : ℕ) (u : ℕ) : ℕ :=
  if hu : w < u ∧ u ≤ C.N then
    have h1 : C.bp u < u := C.bp_lt u (by omega) hu.2
    have h2 : C.sp u < u := C.sp_lt (by omega) hu.2
    (if u ∈ Φ ∧ u ∈ S then 0 else
      (if Disjoint S (Ioo (C.bp u) u) then cnt Φ S w (C.bp u) else 0)) +
    (if u ∈ Φ ∧ u ∉ S then 0 else
      (if Disjoint S (Ioo (C.sp u) u) then cnt Φ S w (C.sp u) else 0))
  else if u = w then 1 else 0
termination_by u

open Classical in
/-- 大父槽的贡献。 -/
noncomputable def bterm (Φ S : Finset ℕ) (w u : ℕ) : ℕ :=
  if u ∈ Φ ∧ u ∈ S then 0 else
    (if Disjoint S (Ioo (C.bp u) u) then C.cnt Φ S w (C.bp u) else 0)

open Classical in
/-- 小父槽的贡献。 -/
noncomputable def sterm (Φ S : Finset ℕ) (w u : ℕ) : ℕ :=
  if u ∈ Φ ∧ u ∉ S then 0 else
    (if Disjoint S (Ioo (C.sp u) u) then C.cnt Φ S w (C.sp u) else 0)

lemma cnt_unfold {Φ S : Finset ℕ} {w u : ℕ} (hu : w < u) (hN : u ≤ C.N) :
    C.cnt Φ S w u = C.bterm Φ S w u + C.sterm Φ S w u := by
  rw [cnt, dif_pos ⟨hu, hN⟩]; rfl

lemma cnt_self (Φ S : Finset ℕ) (w : ℕ) : C.cnt Φ S w w = 1 := by
  rw [cnt, dif_neg (by omega), if_pos rfl]

lemma cnt_of_lt {Φ S : Finset ℕ} {w u : ℕ} (hu : u < w) : C.cnt Φ S w u = 0 := by
  rw [cnt, dif_neg (by omega), if_neg (by omega)]

lemma cnt_of_gt_N {Φ S : Finset ℕ} {w u : ℕ} (hu : C.N < u) (hw : w ≠ u) : C.cnt Φ S w u = 0 := by
  rw [cnt, dif_neg (by omega), if_neg (by omega)]

/-- cnt 只依赖 S ∩ [0, u]。 -/
lemma cnt_congr (Φ : Finset ℕ) {S S' : Finset ℕ} (w : ℕ) :
    ∀ u, (∀ x, x ≤ u → (x ∈ S ↔ x ∈ S')) → C.cnt Φ S w u = C.cnt Φ S' w u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hS
    by_cases hu : w < u ∧ u ≤ C.N
    · rw [C.cnt_unfold hu.1 hu.2, C.cnt_unfold hu.1 hu.2]
      have h1 : C.bp u < u := C.bp_lt u (by omega) hu.2
      have h2 : C.sp u < u := C.sp_lt (by omega) hu.2
      have hd : ∀ p, p < u → (Disjoint S (Ioo p u) ↔ Disjoint S' (Ioo p u)) := by
        intro p hp
        simp only [Finset.disjoint_left, Finset.mem_Ioo]
        constructor
        · intro h x hx hx2; exact h ((hS x (by omega)).mpr hx) hx2
        · intro h x hx hx2; exact h ((hS x (by omega)).mp hx) hx2
      have hmem : u ∈ S ↔ u ∈ S' := hS u le_rfl
      have eb : C.bterm Φ S w u = C.bterm Φ S' w u := by
        unfold bterm
        rw [ih _ h1 (fun x hx => hS x (by omega))]
        simp only [hmem, hd _ h1]
      have es : C.sterm Φ S w u = C.sterm Φ S' w u := by
        unfold sterm
        rw [ih _ h2 (fun x hx => hS x (by omega))]
        simp only [hmem, hd _ h2]
      rw [eb, es]
    · rw [cnt, dif_neg hu, cnt, dif_neg hu]

/-- 取法 S 记录的门集合 Φ 的前段：Φ ∩ [0, u]。 -/
noncomputable def Φle (Φ : Finset ℕ) (u : ℕ) : Finset ℕ := Φ.filter (· ≤ u)

lemma mem_Φle {Φ : Finset ℕ} {u x : ℕ} : x ∈ Φle Φ u ↔ x ∈ Φ ∧ x ≤ u := by
  unfold Φle; simp

/-- 每条路径恰属一种取法：∑_{S ⊆ Φ ∩ [0,u]} cnt Φ S 0 u = a u。 -/
theorem sum_cnt (Φ : Finset ℕ) (hΦ : ∀ x ∈ Φ, 0 < x) :
    ∀ u, u ≤ C.N → ∑ S ∈ (Φle Φ u).powerset, C.cnt Φ S 0 u = C.a u := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · have : Φle Φ 0 = ∅ := by
        ext x; simp only [mem_Φle, Finset.notMem_empty, iff_false, not_and]
        intro hx hx0; have := hΦ x hx; omega
      rw [this]; simp [C.cnt_self, C.a_zero]
    have h1 : C.bp u < u := C.bp_lt u hu0 huN
    have h2 : C.sp u < u := C.sp_lt hu0 huN
    rw [C.a_eq u hu0 huN]
    simp_rw [C.cnt_unfold (Φ := Φ) (w := 0) hu0 huN]
    rw [Finset.sum_add_distrib]
    congr 1
    · -- 大父槽
      rw [← ih _ h1 (by omega)]
      unfold bterm
      have : ∀ S ∈ (Φle Φ u).powerset,
          (if u ∈ Φ ∧ u ∈ S then 0 else
            (if Disjoint S (Ioo (C.bp u) u) then C.cnt Φ S 0 (C.bp u) else 0)) =
          (if S ∈ (Φle Φ (C.bp u)).powerset then C.cnt Φ S 0 (C.bp u) else 0) := by
        intro S hS
        rw [Finset.mem_powerset] at hS
        have key : (¬ (u ∈ Φ ∧ u ∈ S) ∧ Disjoint S (Ioo (C.bp u) u)) ↔
            S ⊆ Φle Φ (C.bp u) := by
          constructor
          · rintro ⟨hn, hd⟩ x hx
            have hx' := hS hx
            rw [mem_Φle] at hx' ⊢
            refine ⟨hx'.1, ?_⟩
            by_contra hgt
            rw [not_le] at hgt
            rcases lt_or_eq_of_le hx'.2 with hlt | heq
            · exact Finset.disjoint_left.mp hd hx (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩)
            · subst heq; exact hn ⟨hx'.1, hx⟩
          · intro hsub
            refine ⟨?_, ?_⟩
            · rintro ⟨-, hu⟩
              have := (mem_Φle.mp (hsub hu)).2; omega
            · rw [Finset.disjoint_left]
              intro x hx hx2
              have := (mem_Φle.mp (hsub hx)).2
              rw [Finset.mem_Ioo] at hx2; omega
        simp only [Finset.mem_powerset]
        by_cases hc : S ⊆ Φle Φ (C.bp u)
        · obtain ⟨hn, hd⟩ := key.mpr hc
          rw [if_neg hn, if_pos hd, if_pos hc]
        · rw [if_neg hc]
          by_cases hn : u ∈ Φ ∧ u ∈ S
          · rw [if_pos hn]
          · rw [if_neg hn]
            have : ¬ Disjoint S (Ioo (C.bp u) u) := fun hd => hc (key.mp ⟨hn, hd⟩)
            rw [if_neg this]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h
        refine ⟨fun x hx => ?_, h⟩
        have := mem_Φle.mp (h hx); exact mem_Φle.mpr ⟨this.1, by omega⟩
    · -- 小父槽
      rw [← ih _ h2 (by omega)]
      unfold sterm
      by_cases huΦ : u ∈ Φ
      · -- 取 u 的那些 S 与 Φle Φ (sp u) 的子集一一对应
        have : ∀ S ∈ (Φle Φ u).powerset,
            (if u ∈ Φ ∧ u ∉ S then 0 else
              (if Disjoint S (Ioo (C.sp u) u) then C.cnt Φ S 0 (C.sp u) else 0)) =
            (if u ∈ S ∧ S.erase u ⊆ Φle Φ (C.sp u) then C.cnt Φ (S.erase u) 0 (C.sp u) else 0) := by
          intro S hS
          rw [Finset.mem_powerset] at hS
          by_cases huS : u ∈ S
          · have hcongr : C.cnt Φ S 0 (C.sp u) = C.cnt Φ (S.erase u) 0 (C.sp u) :=
              C.cnt_congr Φ 0 (C.sp u) (fun x hx => by
                rw [Finset.mem_erase]; constructor
                · intro h; exact ⟨by omega, h⟩
                · intro h; exact h.2)
            have key : Disjoint S (Ioo (C.sp u) u) ↔ S.erase u ⊆ Φle Φ (C.sp u) := by
              constructor
              · intro hd x hx
                rw [Finset.mem_erase] at hx
                have hx' := mem_Φle.mp (hS hx.2)
                rw [mem_Φle]; refine ⟨hx'.1, ?_⟩
                by_contra hgt; rw [not_le] at hgt
                have : x < u := lt_of_le_of_ne hx'.2 hx.1
                exact Finset.disjoint_left.mp hd hx.2 (Finset.mem_Ioo.mpr ⟨hgt, this⟩)
              · intro hsub
                rw [Finset.disjoint_left]
                intro x hx hx2
                rw [Finset.mem_Ioo] at hx2
                have : x ∈ S.erase u := Finset.mem_erase.mpr ⟨by omega, hx⟩
                have := (mem_Φle.mp (hsub this)).2; omega
            rw [if_neg (by tauto), hcongr]
            by_cases hd : Disjoint S (Ioo (C.sp u) u)
            · rw [if_pos hd, if_pos ⟨huS, key.mp hd⟩]
            · rw [if_neg hd, if_neg (fun h => hd (key.mpr h.2))]
          · rw [if_pos ⟨huΦ, huS⟩, if_neg (fun h => huS h.1)]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        apply Finset.sum_nbij' (fun S => S.erase u) (fun S => insert u S)
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact hS.2.2
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          have hnot : u ∉ S := fun h => by have := (mem_Φle.mp (hS h)).2; omega
          refine ⟨?_, Finset.mem_insert_self u S, ?_⟩
          · intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact mem_Φle.mpr ⟨huΦ, le_rfl⟩
            · have := mem_Φle.mp (hS hx); exact mem_Φle.mpr ⟨this.1, by omega⟩
          · rw [Finset.erase_insert hnot]; exact hS
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          exact Finset.insert_erase hS.2.1
        · intro S hS
          simp only [Finset.mem_coe, Finset.mem_powerset] at hS
          have hnot : u ∉ S := fun h => by have := (mem_Φle.mp (hS h)).2; omega
          exact Finset.erase_insert hnot
        · intro S hS; rfl
      · -- u ∉ Φ：S 中不会含 u
        have : ∀ S ∈ (Φle Φ u).powerset,
            (if u ∈ Φ ∧ u ∉ S then 0 else
              (if Disjoint S (Ioo (C.sp u) u) then C.cnt Φ S 0 (C.sp u) else 0)) =
            (if S ∈ (Φle Φ (C.sp u)).powerset then C.cnt Φ S 0 (C.sp u) else 0) := by
          intro S hS
          rw [Finset.mem_powerset] at hS
          rw [if_neg (fun h => huΦ h.1)]
          have key : Disjoint S (Ioo (C.sp u) u) ↔ S ⊆ Φle Φ (C.sp u) := by
            constructor
            · intro hd x hx
              have hx' := mem_Φle.mp (hS hx)
              rw [mem_Φle]; refine ⟨hx'.1, ?_⟩
              by_contra hgt; rw [not_le] at hgt
              have hne : x ≠ u := fun h => huΦ (h ▸ hx'.1)
              have : x < u := lt_of_le_of_ne hx'.2 hne
              exact Finset.disjoint_left.mp hd hx (Finset.mem_Ioo.mpr ⟨hgt, this⟩)
            · intro hsub
              rw [Finset.disjoint_left]
              intro x hx hx2
              rw [Finset.mem_Ioo] at hx2
              have := (mem_Φle.mp (hsub hx)).2; omega
          simp only [Finset.mem_powerset]
          by_cases hd : Disjoint S (Ioo (C.sp u) u)
          · rw [if_pos hd, if_pos (key.mp hd)]
          · rw [if_neg hd, if_neg (fun h => hd (key.mpr h))]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
        congr 1
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h
          refine ⟨fun x hx => ?_, h⟩
          have := mem_Φle.mp (h hx); exact mem_Φle.mpr ⟨this.1, by omega⟩

end Scholz.Chain
