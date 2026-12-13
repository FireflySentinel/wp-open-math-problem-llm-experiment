module

public import GNW.TorusFiveRedBlueGen
public import GNW.TorusFiveBlueArcAlign

@[expose] public section

/-!
# PROOF.md 4.2 事实 1（一般形式，不依赖 `FiveData`）

`fact1_general`：`A`（`k` 个类为 `a` 的圈）、`B` 两个圈组，紧围线 `S`（`n + 1 = [cls A, Γ] = [cls B, Γ]`），
`cls A − cls B = Γ`，`[T, Γ] = 1`。反设没有 Hamilton 圈，则 `Fact1 τ A T S k`：长 `k − 1` 的窗口 `X = [x, x + k − 2]`，
若有蓝区间 `[a, b]` 避开 `X` 及其右邻一格（`x + k − 1 < a`、`b < x + N`），则 `X` 内（模 `N`）有红区间。

证法（PROOF.md 4.2「第一条取 `I` 为 `X` 加右邻一格」）：蓝区间的步行给出下降截弧（`exists_blueArc`），盘的真区下标
`i` 对应条带标号 `v0 + i`（`BlueArc.align`），`Kk = N + u0 − v0`。把 `I` 平移 `N` 到 `[x + N, x + N + k − 1]`，它落在
`[u + 1, v + N] ⊆ [u0 + 1, v0 + N]` 里，对应盘段 `[s, e]`，`s = x + N − v0`。若 `X` 内没有红区间，则 `fold_core` 的
距离要求都成立（`BlueArc.hdist`：否则条带中 `L[v0+i]` 到 `R[v0+j]` 有长 `≤ j − i + 1` 的步行，即红区间
`[v0+i, v0+j]`，平移 `−N` 后在 `X` 内），于是有 Hamilton 圈，矛盾。

只用镜像下保持的前提（GNW/TorusFiveRedBlueFact2.lean 在镜像地图上用它得到事实 2）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

section Height

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- 紧围线 `S` 上 `A` 的规范化面高：`ψ L[k] = k`。 -/
theorem exists_height_norm (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    {S : M.VFCurve n} (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight A ψ ∧ ∀ k, ψ (τ.lGap S k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ A hA.balanced
  have hH : τ.IsHeight A h := ⟨hrot, hsh⟩
  have hpos : PosCross S A := fun i => sixa_sum_sector_flow_of_tight hτ hA S hSA i
  have hL : ∀ k : ℤ, h (τ.lGap S k).1 = h (τ.lGap S 0).1 + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hH.lGap_succ hS hpos, ih]; ring
    | pred i ih =>
      have h1 := hH.lGap_succ hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h1
      linarith
  refine ⟨fun F => h F + -h (τ.lGap S 0).1, hH.add_const _, fun k => ?_⟩
  show h (τ.lGap S k).1 + -h (τ.lGap S 0).1 = k
  rw [hL k]; ring

end Height

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **PROOF.md 4.2 事实 1**（一般形式）。 -/
theorem fact1_general (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (hH : ¬ G.IsHamiltonian) (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus)
    {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    τ.Fact1 A T S k := by
  classical
  intro x a' b' hblue hxa hbx
  obtain ⟨hab, hlen, p, hp⟩ := hblue
  have hMs := ρ.toCMap_isSimple
  have hZc : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  have hAB : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd, sub_sub_cancel]
    rw [hB', det_sub_right, det_self, ← hSA]
    push_cast
    omega
  -- `k ≤ N`
  have hkN : (k : ℤ) ≤ n + 1 := by
    have h1 : ((n + 1 : ℕ) : ℤ) = (k : ℤ) * det a (τ.curveCls S) := by
      rw [hSA, cls_eq_card_smul hA hcyc, hk]
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    push_cast at h1
    have hk0 : (2 : ℤ) ≤ k := by exact_mod_cast hk2
    have hpos : 0 < det a (τ.curveCls S) := by
      by_contra hc
      push_neg at hc
      nlinarith
    nlinarith
  -- 蓝弧与盘
  obtain ⟨ψ, hψ, hψL⟩ := exists_height_norm hτ hA hS hSA
  obtain ⟨BA⟩ := exists_blueArc hτ hZ hA hB.balanced hAB S hS hSA hTΓ hψ hψL
    (u := b') (v := a' - 1) (by omega) (by omega) p (by omega)
  obtain ⟨CD⟩ := BA.CA.exists_cylDisc hS
  have hKk := BA.Kk_eq CD hS
  have h1 := BA.v_le_c
  have h2 := BA.c_le_v0
  have h3 := BA.v0_le_u0
  have h4' := BA.u0_le
  have h5 := BA.le_u
  -- 反设 `X` 内没有红区间
  by_contra hno
  push_neg at hno
  apply hH
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = x + (n + 1) - BA.v0 :=
    ⟨(x + (n + 1) - BA.v0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < s + k - 1 →
      ∀ q : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i))
        (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)), (j : ℤ) - i + 2 ≤ q.length := by
    intro i j hsi hij hje q
    by_contra hlt
    push_neg at hlt
    have hj' : (j : ℤ) ≤ s + k - 2 := by
      have : j + 1 ≤ s + k - 1 := hje
      omega
    have hR : τ.IsRedG A T S (BA.v0 + i) (BA.v0 + j) := by
      refine ⟨by push_cast; omega, by push_cast; omega, q, by push_cast; omega⟩
    refine hno _ _ hR ⟨-1, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA BA.CA BA.apos CD hZc
    (s := s) (e := s + k - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (BA.hdist CD hS hMs hZc (by omega) (by omega) hred)

end GNW.CMap.TorusCoords
