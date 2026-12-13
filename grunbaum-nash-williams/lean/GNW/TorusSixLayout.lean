module

public import GNW.TorusSixDiscDefs

@[expose] public section

/-!
# 第 6 节：由 `CylDisc` 的端点序列得到排列

gnw-d-span 的构造（GNW/TorusCylDiscDefs.lean）把切口角沿边界面排成序列
`w = a.outC 0..m, holeC (!oL) pR (n..eE), a.inC m..0, holeC oL pL (n..eS)`，端点 `j` 是 `ee j = w ((r0 + j) % N)`。
若 `CD.c (-j) = CA.ee j` 且 `CD.m' + 1 = CA.N`，`bL = hOut`（`oL = true`），则取 `dir = 1`、`nR = lenR`、
`j₀` 使 `(r0 + j₀) % N = 0`，就是 `CylDisc.Layout`。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 由端点序列得到排列。 -/
theorem layout_of_ee (hbL : CA.bL = S.hOut) (hNw : CD.m' + 1 = CA.N)
    (hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val) : Nonempty CD.Layout := by
  classical
  have hN2 := CA.two_le_N
  have hr0 := CA.r0_le_N
  have hoL : CA.oL = true := by unfold CylArc.oL; simp [hbL]
  set N := CA.N with hNdef
  have hNpos : 0 < N := by omega
  let j₀ : Fin (CD.m' + 1) := ⟨(N - CA.r0) % N, by rw [hNw]; exact Nat.mod_lt _ hNpos⟩
  have key : ∀ t : ℕ, t < N → CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * 1)) = CA.w t := by
    intro t ht
    rw [mul_one, hc]
    unfold CylArc.ee
    congr 1
    have hmod : ∀ A, A < 2 * N → A % N = if A < N then A else A - N := by
      intro A hA
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv : (j₀ + (t : Fin (CD.m' + 1))).val = ((N - CA.r0) % N + t) % N := by
      rw [Fin.val_add, Fin.val_natCast]
      simp only [j₀, hNw]
      rw [Nat.mod_eq_of_lt ht]
    have h1 := hmod (N - CA.r0) (by omega)
    have h2 := hmod ((N - CA.r0) % N + t) (by split_ifs at h1 <;> omega)
    have h3 := hmod (CA.r0 + ((N - CA.r0) % N + t) % N) (by split_ifs at h1 h2 <;> omega)
    rw [hv, h3]
    split_ifs at h1 h2 ⊢ <;> omega
  have hNe : N = 2 * (CA.m + 1) + CA.lenL + CA.lenR := rfl
  refine ⟨⟨j₀, 1, Or.inl rfl, CA.lenR, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_pos ht]
  · intro t ht
    rw [key _ (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2
    rw [show 2 * CA.m + 1 + CA.lenR - (CA.m + 1 + CA.lenR + t) = CA.m - t by omega]
  · intro t ht1 ht2
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_pos ht2, hoL]
    exact ⟨_, rfl⟩
  · intro t ht1 ht2
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hoL]
    exact ⟨_, rfl⟩
  · omega

end CylDisc

end GNW.CMap
