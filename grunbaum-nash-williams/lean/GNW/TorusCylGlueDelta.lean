module

public import GNW.TorusCylGlueDeltaArc
public import GNW.TorusCylGlueDeltaCurve

@[expose] public section

/-!
# 粘回第 4 步：不经过 `S` 的圈类不为零（PROOF.md 3.3 末段）

`P` 是盘 `Δ = CA.disc` 上 `ω` 的势。弧的第 `k` 个顶点处记
`δ k := P (Δ.vert (arc.inC k)) - P (Δ.vert (arc.outC k))`。

* `δ` 沿弧不变：弧经过的面 `f_k`（`Z` 中不是洞，故是原面）被弧分成两半，各是 `Δ` 中的路，
  一半从 `inC k` 那份到 `inC (k+1)` 那份，另一半从 `outC (k+1)` 那份到 `outC k` 那份，两半合起来是整个面，
  `ω` 和为零。
* `δ ≠ 0`：否则 `Q x := P (Δ.vert x)` 对 `Z = S.cut` 的旋转不变，`ω` 在 `Z` 上是上边缘；
  `S` 的第 `i` 段 `φ^t (σ (outC i))`（`t < segLen i`）是 `Z` 中从 `inC i` 那份到 `inC (i+1)` 那份的路，
  于是 `curveCls S = 0`。
* 不经过 `S` 的圈 `C`（满足 `LocPos`）：`cls C = Σ_{d ∈ C} (P (head d) - P (vert (next d)))`，
  头没被切开的项为零，头被切开（弧上不在 `S` 上的顶点 `k`）的项为 `δ k`；至少有一项，故 `cls C ≠ 0`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

include CD in
/-- **不经过 `S` 的圈类不为零**。 -/
theorem cls_ne_zero_of_avoid (hS : S.IsSimple) {τ : M.TorusCoords} (hY : τ.curveCls S ≠ 0)
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C)
    (havoid : ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) (hsplit : ∃ d ∈ C, CA.Split d) :
    τ.cls C ≠ 0 := by
  classical
  set δ0 := CA.delta P 0
  have hδ : ∀ k, CA.delta P k = δ0 := fun k => CA.delta_eq hS hP k
  have hδ0 : δ0 ≠ 0 := by
    intro h0
    exact hY (CA.curveCls_eq_zero_of_delta hS hP (fun k => (hδ k).trans h0))
  have hsum1 : τ.cls C = ∑ d ∈ C, (P (CA.disc.head d) - P (CA.disc.vert d)) := by
    unfold TorusCoords.cls
    exact Finset.sum_congr rfl fun d _ => hP d
  -- `famNext` 是 `C` 上的置换
  have hnext : ∑ d ∈ C, P (CA.disc.vert d) = ∑ d ∈ C, P (CA.disc.vert (M.famNext C d)) := by
    symm
    refine Finset.sum_bij (fun d _ => M.famNext C d) (fun d hd => hC.famNext_mem hd)
      (fun d₁ h₁ d₂ h₂ h => hC.famNext_inj h₁ h₂ h) (fun b hb => ?_) (fun d _ => rfl)
    obtain ⟨a, ha, hab⟩ := (hC.exists_head_iff (M.vert b)).2 ⟨b, hb, rfl⟩
    exact ⟨a, ha, hC.famNext_eq_of ha hb hab.symm⟩
  -- 每一项：头没被切开为零，头被切开（弧上不在 `S` 上的顶点 `k`）为 `δ k`
  have hterm : ∀ d ∈ C, P (CA.disc.head d) - P (CA.disc.vert (M.famNext C d)) =
      if CA.Split (M.α d) then δ0 else 0 := by
    intro d hd
    have he := hC.famNext_mem hd
    have hev : M.vert (M.famNext C d) = M.vert (M.α d) := hC.vert_famNext hd
    by_cases hs : CA.Split (M.α d)
    · simp only [hs, ↓reduceIte]
      have hnS : ∀ i, M.vert (M.α d) ≠ S.vertex i := fun i hi => havoid _ he i (hev.trans hi)
      obtain ⟨k, hk⟩ : ∃ k, S.cut.vert (M.α d) = CA.arc.vertex k := by
        rcases hs with ⟨i, hi⟩ | h
        · exact absurd hi (hnS i)
        · exact h
      have hdk : M.vert (M.α d) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
      have hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i := fun i hi => hnS i (hdk.trans hi)
      have h1 : CA.disc.vert (M.α d) = CA.disc.vert (CA.arc.inC k) :=
        CD.low_eq hs (hCp.2 d hd hs) (CA.low_inC k hkS) hdk
      have hse : CA.Split (M.famNext C d) := (CA.split_iff_of_vert_eq hev).2 hs
      have h2 : CA.disc.vert (M.famNext C d) = CA.disc.vert (CA.arc.outC k) :=
        CD.high_eq hse (hCp.1 _ he hse) (CA.high_outC k hkS)
          (hev.trans (hdk.trans (CA.vert_inC_eq_vert_outC k)))
      have h1' : CA.disc.head d = CA.disc.vert (CA.arc.inC k) := h1
      rw [h1', h2]
      exact hδ k
    · simp only [hs, ↓reduceIte]
      have : CA.disc.head d = CA.disc.vert (M.famNext C d) :=
        CA.disc_vert_eq_of_not_split hs hev.symm
      rw [this, sub_self]
  have hcls : τ.cls C = ∑ d ∈ C, (if CA.Split (M.α d) then δ0 else 0) := by
    rw [hsum1, Finset.sum_sub_distrib, hnext, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  -- 至少有一项是 `δ0`
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  obtain ⟨d, hd, hdv⟩ := (hC.exists_head_iff (M.vert d0)).2 ⟨d0, hd0, rfl⟩
  have hsd : CA.Split (M.α d) :=
    (CA.split_iff_of_vert_eq (show M.vert d0 = M.vert (M.α d) from hdv.symm)).1 hs0
  rw [hcls, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  intro h
  rcases smul_eq_zero.1 h with h | h
  · have h' := Finset.card_eq_zero.1 h
    rw [Finset.filter_eq_empty_iff] at h'
    exact h' hd hsd
  · exact hδ0 h

end CylDisc

end GNW.CMap
