module

public import GNW.TorusFold
public import GNW.TorusFive
public import GNW.TorusSix
public import GNW.TorusTight
public import GNW.TorusHamilton
public import GNW.TorusMirror
public import GNW.TorusSpanCyc
public import GNW.TorusMirrorZero

@[expose] public section

/-!
# 环面情形的合成（PROOF.md 3.1 末尾的分情形与第 4–6 节的入口）

`GNW.torusCase : GNW.TorusCase`。取 `ℤ²` 坐标 `τ`，格点集 `W = famW τ`，取 `sMax` 最大的边法向 `Γ` 及其两端
`A`、`B`（`Lattice.EdgeSetup`）；由紧围线、生成圈组按 `k`、`ℓ`、`d`、`N` 分情形：
* `k = 1`：生成的单圈；
* `N ≥ 2k` 且 `d ≥ 2`：4.1 折返；
* `d = 1`：第 5 节（按 (6) 选端，必要时换到镜像地图）；
* `k = ℓ = N`：第 6 节；
* 其余情形换端（镜像地图上 `A`、`B` 对调）归入以上各条。
-/

namespace GNW

open SimpleGraph CMap


namespace Lattice

/-- PROOF.md (2) ⇒ (4) 的坐标无关形式。`A = k • a`，`N = det A Γ`，`kq = −det A Γ'`，`δ = det Γ' Γ`。 -/
theorem short_of_edge {A a Γ Γ' : ℤ × ℤ} {k a₀ : ℤ} (hk : 0 < k) (ha : Primitive a)
    (hAa : A = k • a) (hδ : 0 < det Γ' Γ) (hq : 0 < -det A Γ') (hkq : -det A Γ' ≤ det A Γ)
    (hr : 2 * k ≤ det A Γ) (ha₀ : 0 ≤ a₀) (h : a₀ * det Γ' Γ ≤ -det A Γ') :
    a₀ ≤ det A Γ - k := by
  subst hAa
  simp only [det_smul_left] at hq hkq hr h ⊢
  set r := det a Γ with hrdef
  set q := -det a Γ' with hqdef
  have hkq' : k * q = -(k * det a Γ') := by rw [hqdef]; ring
  have hq' : 0 < q := by
    have : 0 < k * q := by rw [hkq']; exact hq
    exact pos_of_mul_pos_right this hk.le
  have hqr : q ≤ r := by
    have : k * q ≤ k * r := by rw [hkq']; exact hkq
    exact le_of_mul_le_mul_left this hk
  have hr2 : 2 ≤ r := by
    have : k * 2 ≤ k * r := by linarith
    exact le_of_mul_le_mul_left this hk
  have hh : a₀ * det Γ' Γ ≤ k * q := by rw [hkq']; exact h
  rcases lt_or_eq_of_le (show 1 ≤ det Γ' Γ from hδ) with hδ2 | hδ1
  · have h1 : a₀ * 2 ≤ k * q :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) ha₀) hh
    nlinarith
  · have hqr' : q ≠ r := by
      intro hqr
      have h0 : det a (Γ + Γ') = 0 := by
        rw [det_add_right]; rw [hrdef, hqdef] at hqr; linarith
      have h0' : det (Γ + Γ') a = 0 := by rw [det_comm a (Γ + Γ'), h0, neg_zero]
      obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero ha h0'
      have hΓ' : Γ' = t • a - Γ := by rw [← ht]; abel
      have hdt : det Γ' Γ = t * r := by
        rw [hΓ', det_sub_left, det_smul_left, det_self, sub_zero]
      rw [← hδ1] at hdt
      rcases le_or_gt t 0 with ht0 | ht0 <;> nlinarith
    have hq2 : q ≤ r - 1 := by omega
    have h1 : a₀ ≤ k * q := by
      have := hh; rw [← hδ1, mul_one] at this; exact this
    nlinarith

end Lattice

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace CMap.TorusCoords

/-- 一个 `EdgeSetup` 的端点 `A` 落在可直接处理的情形时，`G` 有 Hamilton 圈。 -/
theorem hamiltonian_of_setup (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd) (E : Lattice.EdgeSetup (famW τ))
    (hcase : E.k = 1 ∨ (2 * E.k ≤ Lattice.sMax (famW τ) E.Γ ∧ 2 ≤ E.d) ∨
      (E.k = Lattice.sMax (famW τ) E.Γ ∧ E.ℓ = Lattice.sMax (famW τ) E.Γ ∧
        2 ≤ Lattice.sMax (famW τ) E.Γ) ∨
      (E.d = 1 ∧ 2 ≤ E.k ∧ 2 ≤ E.ℓ ∧ ∃ T, Lattice.det T E.Γ = 1 ∧ E.k ≤ Lattice.det E.A T ∧
        E.k + E.ℓ - 1 ≤ Lattice.sMax (famW τ) E.Γ - Lattice.det E.A T)) :
    G.IsHamiltonian := by
  classical
  -- 两端的圈组
  obtain ⟨A, ⟨hA, -⟩, hAcls, hAk, hAa⟩ := famW_realize hτ E.A_mem E.k_pos E.a_prim E.A_eq
  obtain ⟨B, ⟨hB, -⟩, hBcls, hBk, hBb⟩ := famW_realize hτ E.B_mem E.ℓ_pos E.b_prim E.B_eq
  have hNA : det (τ.cls A) E.Γ = Lattice.sMax (famW τ) E.Γ := by rw [hAcls]; exact E.A_max
  have hNB : det (τ.cls B) E.Γ = Lattice.sMax (famW τ) E.Γ := by rw [hBcls]; exact E.B_max
  have hAmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' → det (τ.cls A') E.Γ ≤ det (τ.cls A) E.Γ := by
    intro A' hA'; rw [hNA]; exact det_cls_le_sMax hτ hA' E.Γ
  have hBA : τ.cls B ≠ τ.cls A := by
    intro h
    have h2 := E.A_sub_B
    rw [← hAcls, ← hBcls, h, sub_self] at h2
    exact E.d_pos.ne' (Lattice.eq_zero_of_smul_eq_zero E.Γ_ne_zero h2.symm)
  -- 紧围线 S
  obtain ⟨n, S, hS, hSn, hSc⟩ := exists_tightCurve hτ hT E.Γ_prim hA hB hAmax
    (hNB.trans hNA.symm) hBA (by rw [hNA]; exact E.N_pos)
  -- A 处的另一条边与紧围线 S'
  obtain ⟨Cx, hCxW, hCxA, hCxdet⟩ := E.Γ'_two
  obtain ⟨C, ⟨hC, -⟩, hCcls⟩ := mem_famW.1 hCxW
  have hNA' : det (τ.cls A) (-E.Γ') = Lattice.sMax (famW τ) (-E.Γ') := by
    rw [hAcls, E.sMax_neg_Γ', det_neg_right]; rfl
  have hAmax' : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (-E.Γ') ≤ det (τ.cls A) (-E.Γ') := by
    intro A' hA'; rw [hNA']; exact det_cls_le_sMax hτ hA' _
  have hCY : det (τ.cls C) (-E.Γ') = det (τ.cls A) (-E.Γ') := by
    rw [hCcls, hAcls, det_neg_right, det_neg_right]
    exact congrArg Neg.neg hCxdet
  have hCA : τ.cls C ≠ τ.cls A := by rw [hCcls, hAcls]; exact hCxA
  have hposA' : 0 < det (τ.cls A) (-E.Γ') := by
    rw [hAcls, det_neg_right]; exact neg_pos.2 E.det_A_Γ'_neg
  obtain ⟨n', S', hS', hS'n, hS'c⟩ := exists_tightCurve hτ hT (Lattice.primitive_neg.2 E.Γ'_prim)
    hA hC hAmax' hCY hCA hposA'
  have hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0 := by
    rw [hS'c, hSc, det_neg_left]; exact neg_ne_zero.2 E.δ_pos.ne'
  have hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S) := by rw [hSc]; exact hSn
  have hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S') := by rw [hS'c]; exact hS'n
  have hNn : Lattice.sMax (famW τ) E.Γ = (n : ℤ) + 1 := by rw [← hNA, ← hSn]; push_cast; ring
  have hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) := by
    rw [hSc]; exact hNB.trans hNA.symm
  -- 生成圈组
  obtain ⟨A2, hA2, hA2span, hA2cls, hA2k, hA2a⟩ := exists_spanning_family h4 hnp ρ hT hτ hA
    E.a_prim.ne_zero hAa S hS hSA S' hS' hS'A hcross
  -- PROOF.md (4)
  have hshort : 2 * E.k ≤ Lattice.sMax (famW τ) E.Γ → ∀ a₀ : ℤ, 0 ≤ a₀ →
      a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 → a₀ ≤ n + 1 - E.k := by
    intro hr a₀ ha₀ h
    have habs : |det (τ.curveCls S') (τ.curveCls S)| = Lattice.det E.Γ' E.Γ := by
      rw [hS'c, hSc, det_neg_left, abs_neg]; exact abs_of_pos E.δ_pos
    have hn' : ((n' : ℤ) + 1) = -Lattice.det E.A E.Γ' := by
      have := hS'n; push_cast at this; rw [this, hAcls, det_neg_right]; rfl
    rw [habs, hn'] at h
    have hkq : -Lattice.det E.A E.Γ' ≤ Lattice.det E.A E.Γ := by
      rw [E.A_max]; exact E.neg_det_A_Γ'_le
    have := Lattice.short_of_edge E.k_pos E.a_prim E.A_eq E.δ_pos (neg_pos.2 E.det_A_Γ'_neg) hkq
      (by rw [E.A_max]; exact hr) ha₀ h
    rw [E.A_max, hNn] at this; linarith
  have hkcard : ((ρ.toCMap.famCycles A).card : ℤ) = E.k := hAk
  rcases hcase with h1 | ⟨hr, hd2⟩ | ⟨hkN, hℓN, hN2⟩ | ⟨hd1, hk2, hℓ2, T, hT1, hσ, hβ⟩
  · -- k = 1：生成的单圈
    refine isHamiltonian_of_spanning_cyc h4 ρ hA2 hA2span ?_
    have : ((ρ.toCMap.famCycles A2).card : ℤ) = 1 := by rw [hA2k, hkcard, h1]
    exact_mod_cast this
  · -- 4.1：d ≥ 2
    refine fold_hamiltonian h4 hnp ρ hT hτ hA hB E.a_prim hAa rfl S hS hSA hSB (d := E.d) ?_ ?_
      S' hS' hS'A hcross ?_
    · rw [hAcls, hBcls, hSc]; exact E.A_sub_B
    · rw [abs_of_pos E.d_pos]; exact hd2
    · intro a₀ ha₀ h; rw [hkcard]; exact hshort hr a₀ ha₀ h
  · -- 第 6 节：k = ℓ = N
    have hdetA : ∀ C ∈ ρ.toCMap.famCycles A, det (τ.cls C) (τ.curveCls S) = 1 := by
      intro C hCm
      rw [hAa C hCm, hSc]
      have h1 : Lattice.det E.A E.Γ = E.k * Lattice.det E.a E.Γ := by
        rw [E.A_eq, Lattice.det_smul_left]
      rw [E.A_max, hkN] at h1
      have hN0 : Lattice.sMax (famW τ) E.Γ ≠ 0 := E.N_pos.ne'
      have : Lattice.det E.a E.Γ = 1 := by
        have := mul_left_cancel₀ hN0 (h1.symm.trans (mul_one _).symm)
        exact this
      exact this
    have hdetB : ∀ C ∈ ρ.toCMap.famCycles B, det (τ.cls C) (τ.curveCls S) = 1 := by
      intro C hCm
      rw [hBb C hCm, hSc]
      have h1 : Lattice.det E.B E.Γ = E.ℓ * Lattice.det E.b E.Γ := by
        rw [E.B_eq, Lattice.det_smul_left]
      rw [E.B_max, hℓN] at h1
      have hN0 : Lattice.sMax (famW τ) E.Γ ≠ 0 := E.N_pos.ne'
      exact mul_left_cancel₀ hN0 (h1.symm.trans (mul_one _).symm)
    refine six_hamiltonian h4 hnp ρ hT hτ hZ S hS ?_ hA hB ?_ ?_ hdetA hdetB hBA.symm
    · have : (2 : ℤ) ≤ n + 1 := by rw [← hNn]; exact hN2
      omega
    · have : ((ρ.toCMap.famCycles A).card : ℤ) = (n : ℤ) + 1 := by rw [hkcard, hkN, hNn]
      exact_mod_cast this
    · have : ((ρ.toCMap.famCycles B).card : ℤ) = (n : ℤ) + 1 := by rw [hBk, hℓN, hNn]
      exact_mod_cast this
  · -- 第 5 节：d = 1
    have hA2c : τ.cls A2 = τ.cls A := hA2cls
    have hr : 2 * E.k ≤ Lattice.sMax (famW τ) E.Γ := by
      have := (E.d_one_bound hd1 hk2 hℓ2).1
      nlinarith
    have hk2' : 2 ≤ (ρ.toCMap.famCycles A2).card := by
      have : ((ρ.toCMap.famCycles A2).card : ℤ) = E.k := by rw [hA2k, hkcard]
      omega
    have hℓ2' : 2 ≤ (ρ.toCMap.famCycles B).card := by
      have : ((ρ.toCMap.famCycles B).card : ℤ) = E.ℓ := hBk
      omega
    have hk2c : ((ρ.toCMap.famCycles A2).card : ℤ) = E.k := by rw [hA2k, hkcard]
    refine five_hamiltonian h4 hnp ρ hT hτ hZ hA2 hB hA2span E.a_prim E.b_prim hA2a hBb rfl rfl hk2'
      hℓ2' S hS (by rw [hA2c]; exact hSA) (by rw [hA2c]; exact hSB) ?_ ?_ ?_ (T := T) ?_ ?_ ?_
      S' hS' (by rw [hA2c]; exact hS'A) hcross ?_
    · rw [hA2c, hAcls, hBcls, hSc, E.A_sub_B, hd1, one_smul]
    · intro A' hA'; rw [hA2c]; rw [hSc]; exact hAmax A' hA'
    · intro A' hA' hdet
      rw [hA2c, hSc] at hdet
      rw [hA2c]
      have hmem := cls_mem_famW_of_eq_sMax hτ hA' E.N_pos (hdet.trans hNA)
      obtain ⟨t, ht0, htd, ht⟩ := E.seg _ hmem (hdet.trans hNA)
      rw [hd1] at htd
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · left; rw [ht, zero_smul, sub_zero, hAcls]
      · right; rw [ht, one_smul, hBcls]
        have := E.A_sub_B; rw [hd1, one_smul] at this
        rw [← this]; abel
    · rw [hSc]; exact hT1
    · rw [hk2c, hA2c, hAcls]; exact hσ
    · rw [hk2c, hA2c, hAcls]
      have : ((ρ.toCMap.famCycles B).card : ℤ) = E.ℓ := hBk
      rw [this]; rw [← hNn]; exact hβ
    · intro a₀ ha₀ h; rw [hk2c]; exact hshort hr a₀ ha₀ h

/-- 同一结论，格点集以等式给出（便于在镜像地图上使用）。 -/
theorem hamiltonian_of_setup' (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd) {W : Finset (ℤ × ℤ)} (hW : famW τ = W) (E : Lattice.EdgeSetup W)
    (hcase : E.k = 1 ∨ (2 * E.k ≤ Lattice.sMax W E.Γ ∧ 2 ≤ E.d) ∨
      (E.k = Lattice.sMax W E.Γ ∧ E.ℓ = Lattice.sMax W E.Γ ∧ 2 ≤ Lattice.sMax W E.Γ) ∨
      (E.d = 1 ∧ 2 ≤ E.k ∧ 2 ≤ E.ℓ ∧ ∃ T, Lattice.det T E.Γ = 1 ∧ E.k ≤ Lattice.det E.A T ∧
        E.k + E.ℓ - 1 ≤ Lattice.sMax W E.Γ - Lattice.det E.A T)) :
    G.IsHamiltonian := by
  subst hW
  exact hamiltonian_of_setup h4 hnp ρ hT hτ hZ E hcase

end CMap.TorusCoords

/-- 镜像地图（定向反转）：同一个图的另一个环面旋转系统，坐标取镜像，格点集是原来的镜像。
（由 GNW/TorusMirror.lean 给出。） -/
theorem exists_mirror_world (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus)
    {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) :
    ∃ (ρm : G.RotationSystem) (_ : ρm.toCMap.IsTorus) (τm : ρm.toCMap.TorusCoords),
      τm.IsGood ∧ τm.ZeroClassBd ∧ CMap.TorusCoords.famW τm = (CMap.TorusCoords.famW τ).image Lattice.mirror := by
  refine ⟨ρ.reverse, ?_, τ.mirror, hτ.mirror, hZ.mirror, CMap.TorusCoords.famW_mirror τ⟩
  rw [SimpleGraph.RotationSystem.reverse_toCMap]
  exact (CMap.reverse_isTorus_iff ρ.toCMap).2 hT

/-- **环面情形**（PROOF.md 第 3–6 节）。 -/
theorem torusCase : TorusCase := by
  intro V _ _ G _ h4 ρ hT hnp
  classical
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  have : Nonempty G.Dart := by
    obtain ⟨u⟩ := hconnG.nonempty
    obtain ⟨w, huw⟩ := hconnG.exists_adj_of_two_le_card hcard u
    exact ⟨⟨(u, w), huw⟩⟩
  obtain ⟨τ, hτ, hZ⟩ := CMap.TorusCoords.exists_good_zero hT
  have hn := CMap.TorusCoords.famW_negClosed (τ := τ)
  have hsp := CMap.TorusCoords.famW_spans hτ hT
  obtain ⟨Γ, hΓ⟩ := Lattice.exists_isMaxEdgeNormal hn hsp
  obtain ⟨E, -⟩ := Lattice.EdgeSetup.exists_of_max hn hsp hΓ
  obtain ⟨ρm, hTm, τm, hτm, hZm, hmirW⟩ := exists_mirror_world ρ hT hτ hZ
  -- 换端：E.swap 给出镜像格点集上的 EdgeSetup
  obtain ⟨E', hE'Γ, hE'A, hE'B, hE'd, hE'k, hE'ℓ⟩ := E.swap
  have hNm : Lattice.sMax ((CMap.TorusCoords.famW τ).image Lattice.mirror) E'.Γ =
      Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    rw [hE'Γ, Lattice.sMax_mirror]
  -- k、ℓ 整除 N
  have hkN : E.k ∣ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    refine ⟨Lattice.det E.a E.Γ, ?_⟩
    rw [← E.A_max, E.A_eq, Lattice.det_smul_left]
  have hℓN : E.ℓ ∣ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    refine ⟨Lattice.det E.b E.Γ, ?_⟩
    rw [← E.B_max, E.B_eq, Lattice.det_smul_left]
  by_cases hk1 : E.k = 1
  · exact CMap.TorusCoords.hamiltonian_of_setup h4 hnp ρ hT hτ hZ E (Or.inl hk1)
  by_cases hℓ1 : E.ℓ = 1
  · exact CMap.TorusCoords.hamiltonian_of_setup' h4 hnp ρm hTm hτm hZm hmirW E'
      (Or.inl (hE'k.trans hℓ1))
  have hk2 : 2 ≤ E.k := by have := E.k_pos; omega
  have hℓ2 : 2 ≤ E.ℓ := by have := E.ℓ_pos; omega
  by_cases hd1 : E.d = 1
  · obtain ⟨W', S', T, hW', hNS', hd', hkℓ, hT1, hσ, hβ⟩ := E.choose_end hd1 hk2 hℓ2
    have hk2' : 2 ≤ S'.k := by rcases hkℓ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
    have hℓ2' : 2 ≤ S'.ℓ := by rcases hkℓ with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> assumption
    rcases hW' with hW' | hW'
    · exact CMap.TorusCoords.hamiltonian_of_setup' h4 hnp ρ hT hτ hZ hW'.symm S'
        (Or.inr (Or.inr (Or.inr ⟨hd', hk2', hℓ2', T, hT1, hσ, hβ⟩)))
    · exact CMap.TorusCoords.hamiltonian_of_setup' h4 hnp ρm hTm hτm hZm (hmirW.trans hW'.symm) S'
        (Or.inr (Or.inr (Or.inr ⟨hd', hk2', hℓ2', T, hT1, hσ, hβ⟩)))
  have hd2 : 2 ≤ E.d := by have := E.d_pos; omega
  by_cases hrk : 2 * E.k ≤ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ
  · exact CMap.TorusCoords.hamiltonian_of_setup h4 hnp ρ hT hτ hZ E (Or.inr (Or.inl ⟨hrk, hd2⟩))
  by_cases hrℓ : 2 * E.ℓ ≤ Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ
  · refine CMap.TorusCoords.hamiltonian_of_setup' h4 hnp ρm hTm hτm hZm hmirW E'
      (Or.inr (Or.inl ⟨?_, ?_⟩))
    · rw [hE'k, hNm]; exact hrℓ
    · rw [hE'd]; exact hd2
  -- 两端都是 N/k = N/ℓ = 1
  have hkeq : E.k = Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    obtain ⟨r, hr⟩ := hkN
    have hpos := E.N_pos
    have hrpos : 0 < r := by
      by_contra h
      push_neg at h
      have : E.k * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos E.k_pos.le h
      rw [← hr] at this; omega
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      apply hrk; rw [hr]; nlinarith [E.k_pos]
    rw [hr, hr1, mul_one]
  have hℓeq : E.ℓ = Lattice.sMax (CMap.TorusCoords.famW τ) E.Γ := by
    obtain ⟨r, hr⟩ := hℓN
    have hpos := E.N_pos
    have hrpos : 0 < r := by
      by_contra h
      push_neg at h
      have : E.ℓ * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos E.ℓ_pos.le h
      rw [← hr] at this; omega
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      apply hrℓ; rw [hr]; nlinarith [E.ℓ_pos]
    rw [hr, hr1, mul_one]
  exact CMap.TorusCoords.hamiltonian_of_setup h4 hnp ρ hT hτ hZ E
    (Or.inr (Or.inr (Or.inl ⟨hkeq, hℓeq, by rw [← hkeq]; exact hk2⟩)))

end GNW
