module

public import GNW.TorusStripReach
public import GNW.TorusCylBasic
public import GNW.TorusSixDataAlg
public import GNW.TorusSixDataRGap

@[expose] public section

/-!
# 第 6 节的设定（PROOF.md 第 6 节开头）

`SixData τ`：紧围线 `S`（经过 `N = n + 1 ≥ 2` 个顶点，类 `Γ = curveCls S`），两端圈组 `A`、`B` 各有 `N` 个圈，
`A` 的圈类都是 `a`，`B` 的圈类都是 `b`，`[a, Γ] = [b, Γ] = 1`，`a - b = e Γ`，`e ≥ 1`（必要时交换 `A`、`B`）。
于是 `A - B = d Γ`，`d = N e ≥ 2`，且 `σ = 0`（右侧下一份围线是平移 `a`）。

* `SixData.exists`：由 `six_hamiltonian` 的假设得到（交换 `A`、`B` 使 `e ≥ 1`）。
* `tight_A`、`tight_B`、`posCross_A`、`posCross_B`：`A`、`B` 在 `S` 的每个经过点正向穿过一次。
* `exists_heightA`、`exists_heightB`：规范化的面高 `h_A (L[k]) = k`、`h_B (L[k]) = k`；
  `h_A (R[k]) = k`、`h_B (R[k]) = k + N e`（`R = R_a`）。
* `inStrip_rGap`：`R_a[k]` 在条带 0 中（沿 `A` 的圈的提升从 `L` 份走到 `R` 份）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 第 6 节的设定。 -/
structure SixData (τ : M.TorusCoords) where
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  hn : 1 ≤ n
  A : Finset D
  B : Finset D
  hA : M.IsFamily A
  hB : M.IsFamily B
  a : ℤ × ℤ
  b : ℤ × ℤ
  hAa : ∀ C ∈ M.famCycles A, τ.cls C = a
  hBb : ∀ C ∈ M.famCycles B, τ.cls C = b
  hAk : (M.famCycles A).card = n + 1
  hBk : (M.famCycles B).card = n + 1
  ha : det a (τ.curveCls S) = 1
  hb : det b (τ.curveCls S) = 1
  e : ℤ
  he : 1 ≤ e
  hab : a - b = e • τ.curveCls S

namespace SixData

variable {τ : M.TorusCoords}

/-- 由 `six_hamiltonian` 的假设得到设定（必要时交换 `A`、`B`）。 -/
theorem exists_of (hτ : τ.IsGood) {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAk : (M.famCycles A).card = n + 1) (hBk : (M.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ M.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) : Nonempty (SixData τ) := by
  obtain ⟨a, hAa, ha⟩ := sixa_exists_famCycles_cls hτ hA hAk hAc
  obtain ⟨b, hBb, hb⟩ := sixa_exists_famCycles_cls hτ hB hBk hBc
  have hclsA := sixa_cls_eq_card_smul (τ := τ) hA hAa
  have hclsB := sixa_cls_eq_card_smul (τ := τ) hB hBb
  rw [hAk] at hclsA
  rw [hBk] at hclsB
  have hab0 : det (a - b) (τ.curveCls S) = 0 := by
    simp only [det, Prod.fst_sub, Prod.snd_sub] at ha hb ⊢
    linear_combination ha - hb
  have hw := sixa_eq_smul_of_det ha hab0
  have he0 : det a (a - b) ≠ 0 := by
    intro h0
    apply hne
    have hab' : a = b := by
      rw [← sub_eq_zero, hw, h0, zero_smul]
    rw [hclsA, hclsB, hab']
  rcases lt_or_gt_of_ne he0 with hlt | hgt
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := B, B := A, hA := hB, hB := hA, a := b
      b := a, hAa := hBb, hBb := hAa, hAk := hBk, hBk := hAk, ha := hb, hb := ha
      e := -det a (a - b), he := by omega, hab := by rw [neg_smul, ← hw, neg_sub] }⟩
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := A, B := B, hA := hA, hB := hB, a := a
      b := b, hAa := hAa, hBb := hBb, hAk := hAk, hBk := hBk, ha := ha, hb := hb
      e := det a (a - b), he := by omega, hab := hw }⟩

variable (E : SixData τ)

theorem cls_A : τ.cls E.A = ((E.n + 1 : ℕ) : ℤ) • E.a := by
  rw [sixa_cls_eq_card_smul E.hA E.hAa, E.hAk]

theorem cls_B : τ.cls E.B = ((E.n + 1 : ℕ) : ℤ) • E.b := by
  rw [sixa_cls_eq_card_smul E.hB E.hBb, E.hBk]

theorem tight_A : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.A) (τ.curveCls E.S) := by
  rw [E.cls_A, sixa_det_smul_left, E.ha, mul_one]

theorem tight_B : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.B) (τ.curveCls E.S) := by
  rw [E.cls_B, sixa_det_smul_left, E.hb, mul_one]

theorem posCross_A (hτ : τ.IsGood) : PosCross E.S E.A :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hA E.S E.tight_A i

theorem posCross_B (hτ : τ.IsGood) : PosCross E.S E.B :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hB E.S E.tight_B i

/-- `[a, b] = -e`（`b = a - e Γ`）。 -/
theorem sixd_det_a_b : det E.a E.b = -E.e := by
  have hb' : E.b = E.a - E.e • τ.curveCls E.S := by rw [← E.hab, sub_sub_cancel]
  rw [hb', det_sub_right, det_self, sixa_det_smul_right, E.ha]
  ring

theorem det_cls_A_B : det (τ.cls E.A) (τ.cls E.B) ≠ 0 := by
  rw [E.cls_A, E.cls_B, sixa_det_smul_left, sixa_det_smul_right, E.sixd_det_a_b]
  have he := E.he
  have hN : (0 : ℤ) < ((E.n + 1 : ℕ) : ℤ) := by positivity
  exact mul_ne_zero hN.ne' (mul_ne_zero hN.ne' (by omega))

theorem det_a_a : det (τ.cls E.A) E.a = 0 := by
  rw [E.cls_A, sixa_det_smul_left, det_self, mul_zero]

theorem det_B_a : det (τ.cls E.B) E.a = ((E.n + 1 : ℕ) : ℤ) * E.e := by
  rw [E.cls_B, sixa_det_smul_left, sixa_det_comm, E.sixd_det_a_b, neg_neg]

/-- 正向穿过时，面高在 `L` 间隙上逐个加一：`ψ (L[k]) = ψ (L[0]) + k`。 -/
theorem sixd_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross E.S C) (k : ℤ) : ψ (τ.lGap E.S k).1 = ψ (τ.lGap E.S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hC.lGap_succ E.hS hpos, ih]; ring
  | pred i ih =>
    have h1 := hC.lGap_succ E.hS hpos (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    linarith

/-- 规范化的 `A` 面高：`h_A (L[k]) = k`，于是 `h_A (R_a[k]) = k`。 -/
theorem exists_heightA (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.A ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.A E.hA.balanced
  have hH : τ.IsHeight E.A h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_A hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_a_a]; ring

/-- 规范化的 `B` 面高：`h_B (L[k]) = k`，于是 `h_B (R_a[k]) = k + N e`。 -/
theorem exists_heightB (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.B ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.B E.hB.balanced
  have hH : τ.IsHeight E.B h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_B hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_B_a]; ring

/-- `R_a[k]` 在条带 0 中。 -/
theorem inStrip_rGap (hτ : τ.IsGood) (k : ℤ) : τ.InStrip E.S (τ.rGap E.S E.a k) :=
  InStripD.inStrip E.hS (srg_inStripD_rGap hτ E.hS E.hA E.tight_A E.hAa E.ha k)

end SixData

end GNW.CMap.TorusCoords
