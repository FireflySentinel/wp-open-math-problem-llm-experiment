module

public import Mathlib

@[expose] public section

/-!
# 第 10.2 节：剩余非中央段的末槽

去掉两类列：

* 末槽是 6.1 节交叠例外的门的列（每个门的小槽只在一次转移中恢复，故只属于一列），
  至多为例外门的个数；
* 末槽以前经过了不属于 𝓛 的自由门头、B 或 G 的列。由 (33)，这样的头离末槽的小父不足
  `δ/2`，而各末槽的小父层高两两相差至少 `δ`，故每个头只影响至多一个末槽、一列。
-/

open Finset

namespace Scholz.S9_12

/-- 每个头只影响至多一个末槽：近头的列数不超过头的个数。 -/
theorem card_near_heads {Slot Head : Type*} [DecidableEq Slot] [DecidableEq Head]
    (Sl : Finset Slot) (colOf : Slot → ℕ) (hs : Slot → ℝ) (Xh : Finset Head) (ht : Head → ℝ)
    (δ : ℝ) (hsep : ∀ t ∈ Sl, ∀ t' ∈ Sl, t ≠ t' → δ ≤ |hs t - hs t'|)
    (Bd : Finset ℕ)
    (hBd : ∀ i ∈ Bd, ∃ t ∈ Sl, colOf t = i ∧ ∃ x ∈ Xh, |ht x - hs t| < δ / 2) :
    Bd.card ≤ Xh.card := by
  classical
  choose t ht1 ht2 x hx1 hx2 using hBd
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun i : {i // i ∈ Bd} => x i.1 i.2)
  · intro i _; exact hx1 i.1 i.2
  · intro i _ i' _ h
    simp only at h
    by_contra hne
    have htt : t i.1 i.2 ≠ t i'.1 i'.2 := by
      intro he; apply hne; apply Subtype.ext; rw [← ht2 i.1 i.2, ← ht2 i'.1 i'.2, he]
    have := hsep _ (ht1 i.1 i.2) _ (ht1 i'.1 i'.2) htt
    have a := hx2 i.1 i.2
    have b := hx2 i'.1 i'.2
    rw [h] at a
    have : |hs (t i.1 i.2) - hs (t i'.1 i'.2)| < δ := by
      calc |hs (t i.1 i.2) - hs (t i'.1 i'.2)|
          = |(ht (x i'.1 i'.2) - hs (t i'.1 i'.2)) - (ht (x i'.1 i'.2) - hs (t i.1 i.2))| := by
            ring_nf
        _ ≤ |ht (x i'.1 i'.2) - hs (t i'.1 i'.2)| + |ht (x i'.1 i'.2) - hs (t i.1 i.2)| :=
            abs_sub _ _
        _ < δ / 2 + δ / 2 := add_lt_add b a
        _ = δ := by ring
    linarith

/-- 末槽属于例外门的列至多为例外门的个数。 -/
theorem card_exc_cols {Slot : Type*} [DecidableEq Slot] (Exc : Finset Slot) (colOf : Slot → ℕ)
    (Bd : Finset ℕ) (hBd : ∀ i ∈ Bd, ∃ t ∈ Exc, colOf t = i) : Bd.card ≤ Exc.card := by
  classical
  choose t ht1 ht2 using hBd
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun i : {i // i ∈ Bd} => t i.1 i.2)
  · intro i _; exact ht1 i.1 i.2
  · intro i _ i' _ h
    simp only at h
    apply Subtype.ext
    rw [← ht2 i.1 i.2, ← ht2 i'.1 i'.2, h]

end Scholz.S9_12
