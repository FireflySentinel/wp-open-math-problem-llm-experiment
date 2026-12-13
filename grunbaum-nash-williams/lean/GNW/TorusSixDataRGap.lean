module

public import GNW.TorusStripReach
public import GNW.TorusCylBasic

@[expose] public section

/-!
# `R_a[k]` 在条带 0 中（GNW/TorusSixData.lean 的 `inStrip_rGap` 用）

紧围线 `S`（`n + 1 = [cls A, Γ]`）与圈组 `A`（每个圈的类都是 `a`，`[a, Γ] = 1`）：

* `srg_cycle_vert`：过扇区 `i` 中 `A` 的出边 `d0` 的圈只在 `S` 的第 `i` 个顶点处碰 `S`，而且在那里只有 `d0`
  （圈与 `S` 的交数为 `[a, Γ] = 1`，每个碰到的顶点贡献正一）。
* `srg_inStripD_rGap`：从 `S` 第 `k` 个顶点的 `L` 份沿这个圈的提升走一圈，途中只经过不在 `S` 上的顶点，回到该
  顶点的 `R` 份，位移是圈的类 `a`；所以 `R_a[k]` 的半边 `(σ (outC k), sPos k + a)` 在条带 0 中。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

/-- 过扇区 `i` 中 `A` 的出边 `d0` 的圈只在 `S` 的第 `i` 个顶点处碰 `S`，且在那里是 `d0`。 -/
lemma srg_cycle_vert (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1)
    {i : Fin (n + 1)} {d0 : D} (hd0A : d0 ∈ A) (hd0 : d0 ∈ S.sector i)
    {e : D} (he : e ∈ M.famCycle A d0) {j : Fin (n + 1)} (hej : M.vert e = S.vertex j) :
    e = d0 := by
  classical
  have hCmem : M.famCycle A d0 ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hCmem
  have hCbal : M.Balanced (M.famCycle A d0) := hCcyc.isFamily.balanced
  have hcross : S.crossing (M.famCycle A d0) = 1 := by
    rw [hτ.1 n S _ hCbal, hAa _ hCmem, ha]
  have hloc := tight_local hτ hA S htight
  have hflow : ∀ i', ∀ d ∈ S.sector i', M.flow (M.famCycle A d0) d =
      if d ∈ M.famCycle A d0 then 1 else 0 := by
    intro i' d hd
    have hα : M.α d ∉ M.famCycle A d0 := by
      intro hαC
      refine (hloc i').2.2 (M.α d) (hCA hαC) ?_ (by rw [M.α_α']; exact hd)
      rw [CMap.head, M.α_α']
      exact VFCurve.mem_sector_vert hd
    simp [CMap.flow, hα]
  have hnn : ∀ i', ∀ x ∈ S.sector i', 0 ≤ M.flow (M.famCycle A d0) x := by
    intro i' x hx
    rw [hflow i' x hx]
    split_ifs <;> norm_num
  have hfnn : ∀ i', 0 ≤ ∑ d ∈ S.sector i', M.flow (M.famCycle A d0) d := fun i' =>
    Finset.sum_nonneg (hnn i')
  have hfpos : ∀ i', ∀ d ∈ S.sector i', d ∈ M.famCycle A d0 →
      1 ≤ ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x := by
    intro i' d hd hdC
    have h1 := Finset.single_le_sum (f := M.flow (M.famCycle A d0)) (hnn i') hd
    rw [hflow i' d hd] at h1
    simpa [hdC] using h1
  have heA : e ∈ A := hCA he
  have hej' : e ∈ S.sector j := (hloc j).2.1 e heA hej
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hA.out_unique heA hd0A (hej.trans (VFCurve.mem_sector_vert hd0).symm))
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i' => ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x)
    (Finset.subset_univ ({i, j} : Finset (Fin (n + 1)))) (fun x _ _ => hfnn x)
  rw [Finset.sum_pair hij] at h2
  have h2' : (∑ x ∈ S.sector i, M.flow (M.famCycle A d0) x) +
      ∑ x ∈ S.sector j, M.flow (M.famCycle A d0) x ≤ S.crossing (M.famCycle A d0) := h2
  have h3 := hfpos i d0 hd0 (IsFamily.self_mem_famCycle hd0A)
  have h4 := hfpos j e hej' he
  omega

/-- `R_a[k]` 的半边在条带 0 中。 -/
theorem srg_inStripD_rGap (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1) (k : ℤ) :
    τ.InStripD S (M.σ (S.outC (sIdx n k)), τ.sPos S k + a) := by
  classical
  have hloc := tight_local hτ hA S htight
  obtain ⟨d0, hd0A, hd0⟩ := (hloc (sIdx n k)).1
  -- 起点：`L[k]` 的半边在条带 0 中，`d0` 与 `outC` 在圆柱中同顶点
  have hL : τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) :=
    sr_cylReach_lgap hS (τ.sPos_succ S) k
  have hstart : τ.InStripD S (d0, τ.sPos S k) := by
    have h1 := hL.α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1
      ((VFCurve.cut_vert_eq_outC_iff hS _ d0).2 hd0).symm⟩)
  -- 圈的周期
  have hper : d0 ∈ periodicPts (M.famNext A) := by
    obtain ⟨N, hN, hperN⟩ := hA.famNext_exists_period
    exact ⟨N, hN, hperN d0 hd0A⟩
  have hLpos : 0 < minimalPeriod (M.famNext A) d0 := minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨L', hL'⟩ : ∃ L', minimalPeriod (M.famNext A) d0 = L' + 1 :=
    ⟨minimalPeriod (M.famNext A) d0 - 1, by omega⟩
  have hmemC : ∀ j, (M.famNext A)^[j] d0 ∈ M.famCycle A d0 := fun j =>
    IsFamily.mem_famCycle.2 ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  -- 途中的顶点不在 `S` 上
  have hoff : ∀ j, 0 < j → j ≤ L' → ∀ i', M.vert ((M.famNext A)^[j] d0) ≠ S.vertex i' := by
    intro j hj0 hjL i' hv
    have h1 := srg_cycle_vert hτ hA htight hAa ha hd0A hd0 (hmemC j) hv
    have h2 : j = 0 := iterate_injOn_Iio_minimalPeriod (f := M.famNext A) (x := d0)
      (show j ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega)
      (show 0 ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega) h1
    omega
  -- 沿圈的提升走
  have hwalk : ∀ j, j ≤ L' → τ.InStripD S (M.α ((M.famNext A)^[j] d0),
      τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := hstart.α
      simpa using h1
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hv := hoff (j + 1) (by omega) hj
      have hvj : M.vert (M.α ((M.famNext A)^[j] d0)) = M.vert ((M.famNext A)^[j + 1] d0) := by
        rw [Function.iterate_succ_apply']
        exact (hA.vert_famNext (hA.famNext_iterate_mem hd0A j)).symm
      have hsame : S.cut.vert (M.α ((M.famNext A)^[j] d0)) =
          S.cut.vert ((M.famNext A)^[j + 1] d0) :=
        (VFCurve.cut_vert_eq_iff_of_not (fun i' h => hv i' (hvj.symm.trans h)) _).2 hvj
      have h2 := (h1.cylReach (cylReach_of_sameSV (q := ((M.famNext A)^[j + 1] d0,
        τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)))
        ⟨rfl, (S.cut.vert_eq_iff _ _).1 hsame⟩)).α
      have e : (M.α ((M.famNext A)^[j + 1] d0),
          τ.sPos S k + ∑ t ∈ Finset.range (j + 1 + 1), τ.ω ((M.famNext A)^[t] d0)) =
          τ.cover.α ((M.famNext A)^[j + 1] d0,
            τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
        simp only [cover_α_apply]
        rw [Finset.sum_range_succ _ (j + 1), add_assoc]
      rw [e]
      exact h2
  -- 走完一圈：位移是圈的类
  have hCimage : M.famCycle A d0 =
      (Finset.range (minimalPeriod (M.famNext A) d0)).image (fun j => (M.famNext A)^[j] d0) := by
    ext x
    rw [IsFamily.mem_famCycle, Finset.mem_image]
    constructor
    · rintro ⟨_, m, rfl⟩
      exact ⟨m % _, Finset.mem_range.2 (Nat.mod_lt _ hLpos), iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  have hsumC : ∑ t ∈ Finset.range (L' + 1), τ.ω ((M.famNext A)^[t] d0) = a := by
    rw [← hAa (M.famCycle A d0) (IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩), ← hL']
    unfold cls
    rw [hCimage, Finset.sum_image]
    intro x hx y hy hxy
    exact iterate_injOn_Iio_minimalPeriod (by simpa using hx) (by simpa using hy) hxy
  have hend := hwalk L' le_rfl
  rw [hsumC] at hend
  -- 最后一条边回到第 `k` 个顶点的 `R` 份
  obtain ⟨e, he⟩ : ∃ e, e = (M.famNext A)^[L'] d0 := ⟨_, rfl⟩
  rw [← he] at hend
  have heA : e ∈ A := he ▸ hA.famNext_iterate_mem hd0A L'
  have hfe : M.famNext A e = d0 := by
    have h1 : (M.famNext A)^[L' + 1] d0 = d0 := by rw [← hL']; exact iterate_minimalPeriod
    rw [he]
    exact (Function.iterate_succ_apply' (M.famNext A) L' d0).symm.trans h1
  have hhead : M.head e = S.vertex (sIdx n k) := by
    rw [← hA.vert_famNext heA, hfe]
    exact VFCurve.mem_sector_vert hd0
  have hnot : M.α e ∉ S.sector (sIdx n k) := (hloc _).2.2 e heA hhead
  have hcut : S.cut.vert (M.α e) = S.cut.vert (M.σ (S.outC (sIdx n k))) := by
    rw [(VFCurve.cut_vert_eq_inC_iff hS _ (M.α e)).2 ⟨hhead, hnot⟩, ← VFCurve.cut_σ_inC hS]
    exact (S.cut.vert_σ _).symm
  exact hend.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1 hcut⟩)

end GNW.CMap.TorusCoords
