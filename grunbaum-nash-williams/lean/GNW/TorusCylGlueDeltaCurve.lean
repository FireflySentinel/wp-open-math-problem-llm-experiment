module

public import GNW.TorusCylGlueBase

@[expose] public section

/-!
# `δ` 全为零时 `curveCls S = 0`（PROOF.md 3.3 末段）

`P` 是盘 `Δ = CA.disc` 上 `ω` 的势。若弧的每个顶点处 `CA.delta P k = 0`，则 `Q x := P (Δ.vert x)` 对
`Z = S.cut` 的旋转不变（`Δ.σ` 与 `Z.σ` 只在弧的角 `inC k`、`outC k` 处不同，那里 `Q` 的差就是 `δ k`），
所以 `Q` 是 `Z` 的顶点上的函数，`ω d = Q (α d) - Q d`。`S` 的第 `i` 段 `φ^t (σ (outC i))`
（`t < segLen i`）是 `Z` 中从 `inC i` 那份到 `inC (i+1)` 那份的路（中间经过的角都不是 `S` 的角，
用 `segLen` 的极小性与 `S.IsSimple`），于是 `segDisp i = Q (inC (i+1)) - Q (inC i)`，求和得 `curveCls S = 0`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace VFCurve

/-- 若 `Q` 对 `Z = S.cut` 的旋转不变且 `ω d = Q (α d) - Q d`，则第 `i` 段的位移是
`Q (inC (i+1)) - Q (inC i)`。 -/
lemma segDisp_eq_of_cut_invariant (hS : S.IsSimple) {τ : M.TorusCoords} {Q : D → ℤ × ℤ}
    (hQ : ∀ x, Q (S.cut.σ x) = Q x) (hω : ∀ d, τ.ω d = Q (M.α d) - Q d) (i : Fin (n + 1)) :
    τ.segDisp S i = Q (S.inC (i + 1)) - Q (S.inC i) := by
  unfold TorusCoords.segDisp
  set L := S.segLen i with hL
  set d0 := M.σ (S.outC i) with hd0
  have hLspec : (M.φ ^ L) d0 = M.σ (S.inC (i + 1)) := S.pow_segLen i
  have hLmin : ∀ t, t < L → (M.φ ^ t) d0 ≠ M.σ (S.inC (i + 1)) :=
    fun t ht => Nat.find_min (S.exists_segLen i) ht
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exfalso
      have h' := hLspec
      rw [h, pow_zero, Perm.one_apply] at h'
      exact inC_ne_outC hS (i + 1) i (M.σ.injective h').symm
    · exact h
  have hface : ∀ t, M.face ((M.φ ^ t) d0) = S.face i := fun t =>
    (M.face_eq_iff _ _).2 (Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _))
  have hnc : ∀ t, t + 1 < L → ∀ j,
      M.α ((M.φ ^ t) d0) ≠ S.inC j ∧ M.α ((M.φ ^ t) d0) ≠ S.outC j := by
    intro t ht j
    have hstep : (M.φ ^ (t + 1)) d0 = M.σ (M.α ((M.φ ^ t) d0)) := by
      rw [pow_succ', Perm.mul_apply, φ_apply]
    have hf := hface (t + 1)
    rw [hstep] at hf
    constructor
    · intro hj
      rw [hj] at hstep hf
      have hj' : S.face (j - 1) = S.face i := by
        rw [← hf]
        show M.cornerFace (S.outC (j - 1)) = M.cornerFace (S.inC j)
        rw [S.same_face (j - 1), sub_add_cancel]
      have hji : j = i + 1 := by rw [← hS.2 hj', sub_add_cancel]
      rw [hji] at hstep
      exact hLmin (t + 1) ht hstep
    · intro hj
      rw [hj] at hstep hf
      have hji : j = i := hS.2 hf
      rw [hji] at hstep
      have hstep' : (M.φ ^ (t + 1)) d0 = d0 := hstep
      apply hLmin (L - (t + 1)) (by omega)
      rw [← hLspec]
      conv_rhs => rw [show L = (L - (t + 1)) + (t + 1) by omega, pow_add, Perm.mul_apply, hstep']
  have hend : M.α ((M.φ ^ (L - 1)) d0) = S.inC (i + 1) := by
    apply M.σ.injective
    have h' := hLspec
    rw [show L = (L - 1) + 1 by omega, pow_succ', Perm.mul_apply, φ_apply] at h'
    exact h'
  have hstepQ : ∀ t, t + 1 < L → Q ((M.φ ^ (t + 1)) d0) = Q (M.α ((M.φ ^ t) d0)) := by
    intro t ht
    rw [pow_succ', Perm.mul_apply, φ_apply, ← cut_σ_of_ne (S := S) (hnc t ht), hQ]
  have h0Q : Q d0 = Q (S.inC i) := by
    rw [hd0, ← cut_σ_inC hS i, hQ]
  let g : ℕ → ℤ × ℤ := fun t => if t = 0 then Q (S.inC i) else Q (M.α ((M.φ ^ (t - 1)) d0))
  have hg1 : ∀ t, g (t + 1) = Q (M.α ((M.φ ^ t) d0)) := fun t => by simp [g]
  have hg0 : ∀ t, t < L → g t = Q ((M.φ ^ t) d0) := by
    intro t ht
    rcases t with _ | t
    · simp [g, h0Q]
    · rw [hg1, hstepQ t ht]
  have hterm : ∀ t ∈ Finset.range L, τ.ω ((M.φ ^ t) d0) = g (t + 1) - g t := by
    intro t ht
    rw [hω, hg1, hg0 t (Finset.mem_range.1 ht)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub, show L = (L - 1) + 1 by omega, hg1, hend]
  simp [g]

end VFCurve

namespace CylArc

variable (CA : CylArc S)

/-- `δ` 全为零时 `Q x = P (Δ.vert x)` 对 `Z = S.cut` 的旋转不变。 -/
lemma disc_potential_cut_σ {P : CA.disc.Vertex → ℤ × ℤ} (h0 : ∀ k, CA.delta P k = 0) (x : D) :
    P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) := by
  by_cases hx : ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
  · obtain ⟨k, rfl | rfl⟩ := hx
    · rw [← VFArc.cut_σ_outC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact (sub_eq_zero.1 h).symm
    · rw [← VFArc.cut_σ_inC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact sub_eq_zero.1 h
  · push Not at hx
    rw [← VFArc.cut_σ_of_ne (A := CA.arc) hx, CMap.vert_σ]

/-- **`δ` 全为零时曲线的类为零**。 -/
theorem curveCls_eq_zero_of_delta (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    (h0 : ∀ k, CA.delta P k = 0) : τ.curveCls S = 0 := by
  have hQ : ∀ x, P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) :=
    CA.disc_potential_cut_σ h0
  have hω : ∀ d, τ.ω d = P (CA.disc.vert (M.α d)) - P (CA.disc.vert d) := fun d => hP d
  unfold TorusCoords.curveCls
  rw [Finset.sum_congr rfl (fun i _ =>
      VFCurve.segDisp_eq_of_cut_invariant (Q := fun x => P (CA.disc.vert x)) hS hQ hω i),
    Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)

end CylArc

end GNW.CMap
