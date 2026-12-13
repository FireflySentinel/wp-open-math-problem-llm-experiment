module

public import Mathlib
public import Scholz.Defs
public import Scholz.S9_12.Cut
public import Scholz.S9_12.Num

@[expose] public section

/-!
# 第 9.1 节：平移组的基本设置

第二份形式空间取坐标形式：坐标类型 `κ`，向量为 `κ → ℚ`，`ᾱ_a = e (ia a)`、`β̄_b = e (ib b)`
为单位坐标（`ia, ib` 单射且值域不交）。行 `p`、列 `i` 以自然数为下标。

本文件给出：相邻（相差一个正负单位坐标）、中间点的度数，以及
"两种走法的中间点度数都小于 `q` 的对至多 `2qN_0 log N_0` 个" 与
"任意点集内相邻对数至多 `4N' log N'`"。
-/

open Finset

namespace Scholz.S9_12

variable {κ : Type*} [DecidableEq κ]

/-- 单位坐标 `e j`。 -/
def eU (j : κ) : κ → ℚ := Pi.single j 1

lemma eU_apply (j j' : κ) : eU j j' = if j' = j then 1 else 0 := by
  unfold eU; rw [Pi.single_apply]

lemma eU_self (j : κ) : eU j j = 1 := by simp [eU]

lemma eU_ne {j j' : κ} (h : j' ≠ j) : eU j j' = 0 := by simp [eU, h]

lemma eU_inj {j j' : κ} (h : eU j = eU j') : j = j' := by
  by_contra hne
  have := congrFun h j
  rw [eU_self, eU_ne hne] at this
  exact one_ne_zero this

/-- `x` 与 `y` 相邻：相差一个正负单位坐标。 -/
def Adj (x y : κ → ℚ) : Prop := ∃ j, x - y = eU j ∨ y - x = eU j

/-- 相邻的两点只在一个坐标上不同，那里差 `±1`。 -/
lemma adj_coord {x y : κ → ℚ} {j : κ} (h : x - y = eU j ∨ y - x = eU j) (j' : κ)
    (hj' : x j' ≠ y j') : j' = j := by
  by_contra hne
  rcases h with h | h
  · have := congrFun h j'; simp only [Pi.sub_apply, eU_ne hne] at this; exact hj' (by linarith)
  · have := congrFun h j'; simp only [Pi.sub_apply, eU_ne hne] at this; exact hj' (by linarith)

/-- 若两点相邻且在坐标 `j` 上不同，则另一点是 `x ± e j`。 -/
lemma adj_eq_of_coord {x y : κ → ℚ} (h : Adj x y) {j : κ} (hj : x j ≠ y j) :
    y = x - eU j ∨ y = x + eU j := by
  obtain ⟨j0, h0⟩ := h
  have := adj_coord h0 j hj
  subst this
  rcases h0 with h0 | h0
  · left; rw [← h0]; ring
  · right; rw [← h0]; ring

open Classical in
/-- 中间点 `z` 在点集 `S` 中的邻点。 -/
noncomputable def nbr (S : Finset (κ → ℚ)) (z : κ → ℚ) : Finset (κ → ℚ) :=
  S.filter fun s => Adj s z

/-- 度数。 -/
noncomputable def deg (S : Finset (κ → ℚ)) (z : κ → ℚ) : ℕ := (nbr S z).card

open Classical in
/-- 任意点集内（有序的）相邻对数至多 `4 N log₂ N`（切分引理，`M = 4`）。 -/
theorem adj_pairs_bound (T : Finset (κ → ℚ)) (R : Finset ((κ → ℚ) × (κ → ℚ)))
    (hR : R ⊆ T ×ˢ T) (hadj : ∀ p ∈ R, Adj p.1 p.2) :
    (R.card : ℝ) ≤ 4 * T.card * Real.logb 2 T.card := by
  apply cut_bound (fun j (x : κ → ℚ) => x j) 4 (by norm_num) T.card T R le_rfl hR
  · intro p hp
    obtain ⟨j, hj⟩ := hadj p hp
    refine ⟨j, ?_⟩
    show p.1 j ≠ p.2 j
    intro h'
    rcases hj with h | h
    · have := congrFun h j; simp only [Pi.sub_apply, eU_self] at this
      rw [h', sub_self] at this; exact zero_ne_one this
    · have := congrFun h j; simp only [Pi.sub_apply, eU_self] at this
      rw [h', sub_self] at this; exact zero_ne_one this
  · intro x _ j
    -- 伙伴只能是 x ± e j，有序对至多 4 个
    have hsub : (R.filter fun p => (p.1 = x ∨ p.2 = x) ∧ p.1 j ≠ p.2 j) ⊆
        ({(x, x - eU j), (x, x + eU j), (x - eU j, x), (x + eU j, x)} : Finset _) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hpR, hx, hj⟩ := hp'
      have ha := hadj p hpR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with hx | hx
      · rcases adj_eq_of_coord ha hj with h | h
        · left; rw [hx] at h; exact Prod.ext hx h
        · right; left; rw [hx] at h; exact Prod.ext hx h
      · have ha' : Adj p.2 p.1 := by
          obtain ⟨j0, h0⟩ := ha; exact ⟨j0, h0.symm⟩
        rcases adj_eq_of_coord ha' (Ne.symm hj) with h | h
        · right; right; left; exact Prod.ext (by rw [h, hx]) hx
        · right; right; right; exact Prod.ext (by rw [h, hx]) hx
    have := (Finset.card_le_card hsub).trans (Finset.card_le_four)
    exact_mod_cast this

end Scholz.S9_12
