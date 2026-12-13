module

public import GNW.TorusCylGlueBase

@[expose] public section

/-!
# `δ` 沿弧不变（PROOF.md 3.3 末段）

`P` 是盘 `Δ = CA.disc` 上 `ω` 的势，`CA.delta P k = P (Δ.vert (arc.inC k)) - P (Δ.vert (arc.outC k))`。
弧从第 `k` 个顶点走到第 `k+1` 个顶点时所在的面 `f_k`（`Z = S.cut` 中，`arc.innerFace`）不是洞
（`CA.simple`、`CA.holes`），所以它在 `Z` 中的半边恰是 `M` 的一个面的半边，`ω` 在其上和为零。
对 `f_k` 里的每个半边 `x`，`P (Δ.head x) - P (Δ.vert (Z.φ x))` 在 `α x` 不是弧的角时为零
（`Δ.σ (α x) = Z.σ (α x) = Z.φ x`）；`f_k` 里 `α x` 是弧的角的恰有两个：`α (inC (k+1))` 处为 `δ (k+1)`，
`α (outC k)` 处为 `-δ k`。对 `f_k` 求和，`Z.φ` 是 `f_k` 上的置换，`∑ P (Δ.vert (Z.φ x)) = ∑ P (Δ.vert x)`，
左边成为 `∑ ω = 0`，于是 `δ k = δ (k+1)`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

variable (CA : CylArc S)

/-- 弧的内部面不是洞：其中半边所在的 `M` 面不是 `S` 经过的面。 -/
lemma innerFace_not_mem (hS : S.IsSimple) (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) : ∀ j, M.face x ≠ S.face j := by
  intro j hj
  have hne := CA.simple.2.2.1 i
  have hholes := CA.holes
  simp only [VFCurve.hIn, VFCurve.hOut] at hholes
  rcases VFCurve.cut_face_of_mem hS hj with h | h <;> rw [hx] at h <;>
    rcases hholes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.2 (h.trans h2.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.2 (h.trans h2.symm)

/-- 内部面 `f_i` 里的半边 `x`：`P (Δ.head x) - P (Δ.vert (Z.φ x))` 只在 `α (inC (i+1))`、
`α (outC i)` 两处非零。 -/
lemma head_sub_vert_φ {P : CA.disc.Vertex → ℤ × ℤ} (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) :
    P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x)) =
      (if x = M.α (CA.arc.inC i.succ) then CA.delta P i.succ else 0) -
        (if x = M.α (CA.arc.outC i.castSucc) then CA.delta P i.castSucc else 0) := by
  have hne := CA.simple.2.2.1 i
  have hφ : S.cut.φ x = S.cut.σ (M.α x) := rfl
  have hhead : CA.disc.head x = CA.disc.vert (M.α x) := rfl
  by_cases h1 : ∃ k, M.α x = CA.arc.inC k
  · obtain ⟨k, hk⟩ := h1
    have hxk : x = M.α (CA.arc.inC k) := by rw [← hk, M.α_α']
    have hk' : k = i.succ := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exfalso
        rw [hxk] at hx
        exact hne.1 (hx.symm.trans (VFArc.face_α_inC_zero CA.arc))
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_inC_succ CA.arc j).symm.trans hx)]
    subst hk'
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [ite_eq_left hxk, ite_eq_right hx2, sub_zero]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.outC i.succ) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_outC CA.simple i.succ).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    rfl
  by_cases h2 : ∃ k, M.α x = CA.arc.outC k
  · obtain ⟨k, hk⟩ := h2
    have hxk : x = M.α (CA.arc.outC k) := by rw [← hk, M.α_α']
    have hk' : k = i.castSucc := by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_outC_castSucc CA.arc j).symm.trans hx)]
      · exfalso
        rw [hxk] at hx
        exact hne.2 (hx.symm.trans (VFArc.face_α_outC_last CA.arc))
    subst hk'
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [ite_eq_right hx1, ite_eq_left hxk]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.inC i.castSucc) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_inC CA.simple i.castSucc).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    unfold delta
    abel
  · push Not at h1 h2
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h; exact h1 i.succ (by rw [h, M.α_α'])
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h; exact h2 i.castSucc (by rw [h, M.α_α'])
    rw [ite_eq_right hx1, ite_eq_right hx2, sub_zero, hhead, hφ,
      ← VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨h1 k, h2 k⟩)]
    change P (CA.disc.vert (M.α x)) - P (CA.disc.vert (CA.disc.σ (M.α x))) = 0
    rw [CMap.vert_σ, sub_self]

/-- 相邻两个弧顶点处的 `δ` 相同。 -/
theorem delta_castSucc_eq_succ (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (i : Fin CA.m) :
    CA.delta P i.castSucc = CA.delta P i.succ := by
  have hd2face : S.cut.face (M.α (CA.arc.outC i.castSucc)) = CA.arc.innerFace i :=
    VFArc.face_α_outC_castSucc CA.arc i
  have hd1face : S.cut.face (M.α (CA.arc.inC i.succ)) = CA.arc.innerFace i :=
    VFArc.face_α_inC_succ CA.arc i
  have hz2 := CA.innerFace_not_mem hS i hd2face
  have hO : ∀ x, x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc)))
      ↔ S.cut.face x = CA.arc.innerFace i := by
    intro x
    rw [Finset.mem_filter, ← hd2face]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).2 h.symm).symm
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).1 h.symm).symm
  have hω := τ.ω_face (M.face (M.α (CA.arc.outC i.castSucc)))
  -- `Z.φ` 是 `f_i` 上的置换
  have hb : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert (S.cut.φ x)) =
      ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert x) := by
    refine Finset.sum_nbij' (fun x => S.cut.φ x) (fun x => S.cut.φ.symm x) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [hO] at ha ⊢
      rw [CMap.face_φ]; exact ha
    · intro a ha
      rw [hO] at ha ⊢
      rw [← CMap.face_φ, Equiv.apply_symm_apply]; exact ha
    · intro a _; exact Equiv.symm_apply_apply _ _
    · intro a _; exact Equiv.apply_symm_apply _ _
    · intro a _; rfl
  have hsum : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      (P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x))) = 0 := by
    rw [Finset.sum_sub_distrib, hb, ← Finset.sum_sub_distrib, ← hω]
    exact Finset.sum_congr rfl fun x _ => (hP x).symm
  rw [Finset.sum_congr rfl fun x hx => CA.head_sub_vert_φ (P := P) i ((hO x).1 hx),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left ((hO _).2 hd1face), ite_eq_left ((hO _).2 hd2face)] at hsum
  exact (sub_eq_zero.1 hsum).symm

/-- **`δ` 沿弧不变**。 -/
theorem delta_eq (hS : S.IsSimple) {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (k : Fin (CA.m + 1)) :
    CA.delta P k = CA.delta P 0 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← CA.delta_castSucc_eq_succ hS hP i, ih]

end CylArc

end GNW.CMap
