module

public import GNW.TorusFamily
public import GNW.TorusCylBasic

@[expose] public section

/-!
# 第 6 节设定的代数辅助引理（供 `GNW/TorusSixData.lean` 用）

* `sixa_det_smul_left`、`sixa_det_smul_right`、`sixa_det_comm`：`det` 的整数倍与反称。
* `sixa_eq_smul_of_det`：`[w, Γ] = 0`、`[a, Γ] = 1` 时 `w = [a, w] Γ`。
* `sixa_eq_of_det`：`[x, Γ] = [y, Γ] = 1`、`[x, y] = 0` 时 `x = y`。
* `sixa_cls_eq_card_smul`：各圈同类 `a` 时 `cls A = 圈数 • a`。
* `sixa_exists_famCycles_cls`：圈组的各圈与 `Γ` 的交数都是 1 时，各圈同类。
* `sixa_sum_sector_flow_of_tight`：紧（`n + 1 = [cls A, cls S]`）时 `A` 在每个扇区的流量之和为 1。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

lemma sixa_det_smul_left (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sixa_det_smul_right (t : ℤ) (x y : ℤ × ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sixa_det_comm (x y : ℤ × ℤ) : det y x = - det x y := by
  unfold det; ring

/-- `[w, g] = 0`、`[a, g] = 1` 时 `w = [a, w] g`。 -/
lemma sixa_eq_smul_of_det {a w g : ℤ × ℤ} (h1 : det a g = 1) (h0 : det w g = 0) :
    w = det a w • g := by
  unfold det at h1 h0 ⊢
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination a.1 * h0 - w.1 * h1
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination a.2 * h0 - w.2 * h1

/-- `[x, g] = [y, g] = 1`、`[x, y] = 0` 时 `x = y`。 -/
lemma sixa_eq_of_det {x y g : ℤ × ℤ} (hx : det x g = 1) (hy : det y g = 1) (hxy : det x y = 0) :
    x = y := by
  unfold det at hx hy hxy
  ext
  · linear_combination y.1 * hx - x.1 * hy - g.1 * hxy
  · linear_combination y.2 * hx - x.2 * hy - g.2 * hxy

namespace CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- 圈组各圈的类同为 `a` 时，总类是 `圈数 • a`。 -/
theorem sixa_cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hAa, Finset.sum_const, natCast_zsmul]

/-- 圈组的两个圈与 `g` 的交数都是 1 时同类（不同的圈点不交，类平行）。 -/
theorem sixa_cls_eq_of_famCycles (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) {C C' : Finset D}
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) : τ.cls C = τ.cls C' := by
  by_cases hne : C = C'
  · rw [hne]
  exact sixa_eq_of_det (hAc C hC) (hAc C' hC')
    (det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.1 (hA.mem_famCycles hC').1.1
      (hA.famCycles_vertex_disjoint hC hC' hne))

/-- 圈组有 `n + 1 ≥ 1` 个圈、各圈与 `g` 的交数都是 1 时，各圈有公共类 `a`，`[a, g] = 1`。 -/
theorem sixa_exists_famCycles_cls (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} {n : ℕ} (hAk : (M.famCycles A).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) :
    ∃ a : ℤ × ℤ, (∀ C ∈ M.famCycles A, τ.cls C = a) ∧ det a g = 1 := by
  obtain ⟨C0, hC0⟩ : (M.famCycles A).Nonempty := by
    rw [← Finset.card_pos, hAk]; exact Nat.succ_pos n
  exact ⟨τ.cls C0, fun C hC => sixa_cls_eq_of_famCycles hτ hA hAc hC hC0, hAc C0 hC0⟩

/-- 紧（`n + 1 = [cls A, cls S]`）时，`A` 在每个扇区的流量之和为 1。 -/
theorem sixa_sum_sector_flow_of_tight (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d = 1 := by
  classical
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  exact (hflow i).trans (hone i)

end CMap.TorusCoords

end GNW
