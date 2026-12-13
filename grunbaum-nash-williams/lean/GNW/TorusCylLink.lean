module

public import GNW.TorusCylDisc
public import GNW.SphereHomology
public import GNW.TorusLevel
public import GNW.TorusCylLinkVert
public import GNW.TorusCylLinkCorner
public import GNW.TorusCylLinkArith

@[expose] public section

/-!
# 盘里的平行接线（PROOF.md 3.3 的 (3)）

接口由 br-gnw-lean-d 定下。`A` 是 `S` 的紧圈组，正向穿过截弧（`CA.APos A`）。在盘 `CD.K` 中，
`A` 的半边加上中心点处按端点类型定向的边（`High` 端点：中心点 → 端点；`Low` 端点：端点 → 中心点）
是闭链，球面上有面高（`IsSphere.exists_facePotential`），它满足 `K.IsLip`，盘边段上的值沿
`High` 端点逐一升、沿 `Low` 端点逐一降，略过点处不变。于是 `K.exists_isLinkage`（GNW/TorusLevel.lean）
给出平行配对 `CD.pairing` 的接线。

* `pairing_noncrossing`、`pairing_leaves`：平行配对不交叉、叶区至多三个（纯算术）。
* `pairing_fix_iff`：不动点恰是两个略过点。
* `exists_linkage`：平行配对有接线。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

theorem pairing_noncrossing : CD.pairing.NonCrossing := CD.pairing_noncrossing'

theorem pairing_leaves : CD.pairing.leaves.card ≤ 3 := CD.pairing_leaves'

theorem pairing_fix_iff (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val :=
  CD.pairing_fix_iff' j

/-- 前 `Kk` 个端点配到第 `Kk + e1` 到 `2 Kk + e1 - 1` 个端点，反之亦然。 -/
theorem pairing_high_low (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 :=
  CD.pairing_high_low' j hj

theorem pairing_low_high (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk :=
  CD.pairing_low_high' j hj1 hj2

/-- **平行配对有接线**。 -/
theorem exists_linkage {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ F, (CD.K hMs hZ).IsLinkage CD.pairing F := by
  -- 闭链 `lkA` 与面高 `b`
  have hbal : (CA.disc.addApex CD.m' CD.c).BalancedN (ind (CD.lkA A)) :=
    ((CA.disc.addApex CD.m' CD.c).balanced_iff_balancedN _).1 (CD.lk_balanced hτ hA hSN hpos)
  obtain ⟨b, hb⟩ := (CD.K hMs hZ).sphere.exists_facePotential _ hbal
  have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
  have hKn2 : (CD.K hMs hZ).n = 2 * CD.Kk + CD.e1 + CD.e2 := hKn.trans CD.hn
  have htD : ∀ i : Fin (CD.K hMs hZ).n,
      (CD.K hMs hZ).tDart i = Sum.inr (-(Fin.cast hKn i), true) := fun i =>
    CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
      (Fin.cast hKn i)
  -- 中心点处：相邻两段盘边的面高之差是端点处的跳
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.coe_cast, hStep]
  obtain ⟨β, hβ⟩ : ∃ β, β = b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev ⟨0, (CD.K hMs hZ).n_pos⟩)) :=
    ⟨_, rfl⟩
  have hval : ∀ k (hk : k < (CD.K hMs hZ).n),
      b ((CD.K hMs hZ).gap ⟨k, hk⟩) = β - (svNat CD.Kk CD.e1 k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hgap ⟨0, hk⟩
      rw [svNat_zero, hβ]
      simp only at h1
      linarith
    | succ k ih =>
      intro hk
      have h1 := hgap ⟨k + 1, hk⟩
      have hprev : (CD.K hMs hZ).prev ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext
        show (k + 1 + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n = k
        rw [show k + 1 + (CD.K hMs hZ).n - 1 = k + (CD.K hMs hZ).n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev, ih (by omega)] at h1
      rw [svNat_succ]
      simp only at h1
      push_cast
      linarith
  have hval' : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap i) = β - (svNat CD.Kk CD.e1 i.val : ℤ) :=
    fun i => hval i.val i.isLt
  have hvalP : ∀ i : Fin (CD.K hMs hZ).n, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) =
      β - (svNat CD.Kk CD.e1 ((i.val + (2 * CD.Kk + CD.e1 + CD.e2) - 1) %
        (2 * CD.Kk + CD.e1 + CD.e2)) : ℤ) := by
    intro i
    rw [hval' ((CD.K hMs hZ).prev i)]
    have : ((CD.K hMs hZ).prev i).val = (i.val + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n := rfl
    rw [this]
    generalize (i : ℕ) = iv
    rw [hKn2]
  -- 跨层
  have hstr : ∀ (t : ℤ) (i : Fin (CD.K hMs hZ).n),
      (CD.K hMs hZ).Straddles b t i ↔ StrQ CD.Kk CD.e1 (β - t) i.val := by
    intro t i
    unfold Disc.Straddles
    rw [hvalP i, hval' i]
    have := i.isLt
    exact isStep_sv_iff CD.he1 CD.he2 (by omega) β t
  have hstr' : ∀ (u : ℤ) (i : Fin (CD.K hMs hZ).n), StrQ CD.Kk CD.e1 u i.val →
      (CD.K hMs hZ).Straddles b (β - u) i := by
    intro u i h
    rw [hstr, sub_sub_cancel]
    exact h
  have hcount : ∀ t, (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 0 ∨
      (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 2 := by
    intro t
    have e : Finset.univ.filter ((CD.K hMs hZ).Straddles b t) =
        Finset.univ.filter fun i : Fin (CD.K hMs hZ).n => StrQ CD.Kk CD.e1 (β - t) i.val :=
      Finset.filter_congr fun i _ => hstr t i
    rw [e]
    exact card_strQ hKn2 (β - t)
  -- 非中心顶点处 Lipschitz
  have hLip : (CD.K hMs hZ).IsLip b := by
    intro c c' hcc hcω
    rcases CD.lk_vert_cases ((CA.disc.addApex CD.m' CD.c).vert c) with h | ⟨d0, hd0⟩
    · exact absurd h hcω
    · obtain ⟨hO, hI, -, -⟩ := CD.lk_vertex hτ hA hSN hpos d0
      refine abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) b _ hb
        (fun x _ => (CA.disc.addApex CD.m' CD.c).flowN_ind_cases _ x) ?_ ?_ hd0 (hcc.symm.trans hd0)
      · intro x y hx hy hfx hfy
        exact Finset.card_le_one.1 hO x
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfx, hx⟩) y
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfy, hy⟩)
      · intro x y hx hy hfx hfy
        apply (CA.disc.addApex CD.m' CD.c).α.injective
        exact Finset.card_le_one.1 hI _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfx,
            by rw [CMap.head_α]; exact hx⟩) _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfy,
            by rw [CMap.head_α]; exact hy⟩)
  -- 略过点处平坦
  have hflat : ∀ i, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) = b ((CD.K hMs hZ).gap i) →
      ∀ c, (CA.disc.addApex CD.m' CD.c).vert c = (CD.K hMs hZ).t i →
        b ((CA.disc.addApex CD.m' CD.c).cornerFace c) = b ((CD.K hMs hZ).gap i) := by
    intro i hi c hc
    have h0 : hStep CD.Kk CD.e1 i.val = 0 := by
      rw [← hgap i, hi, sub_self]
    have hmix : (CD.Kk ≤ (Fin.cast hKn i).val ∧ (Fin.cast hKn i).val < CD.Kk + CD.e1) ∨
        2 * CD.Kk + CD.e1 ≤ (Fin.cast hKn i).val := by
      rw [Fin.coe_cast]
      unfold hStep at h0
      split_ifs at h0 <;> omega
    have ht : (CD.K hMs hZ).t i =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
      show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
      rw [htD, head, addApex_α_inr, Bool.not_true]
      exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
    obtain ⟨-, -, -, hm⟩ := CD.lk_vertex hτ hA hSN hpos (CD.c (-(Fin.cast hKn i)))
    obtain ⟨ho, hin⟩ := hm (Fin.cast hKn i) rfl hmix
    have hz : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) →
        (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) x = 0 := by
      intro x hx
      rcases (CA.disc.addApex CD.m' CD.c).flowN_ind_cases (CD.lkA A) x with h | h | h
      · exfalso
        have hm : (CA.disc.addApex CD.m' CD.c).α x ∈ CD.lkIn A (CD.c (-(Fin.cast hKn i))) :=
          CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one h,
            by rw [CMap.head_α]; exact hx⟩
        rw [hin] at hm
        exact Finset.notMem_empty _ hm
      · exact h
      · exfalso
        have hm : x ∈ CD.lkOut A (CD.c (-(Fin.cast hKn i))) :=
          CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one h, hx⟩
        rw [ho] at hm
        exact Finset.notMem_empty _ hm
    obtain ⟨y, hy⟩ : ∃ y, y = (CA.disc.addApex CD.m' CD.c).α ((CD.K hMs hZ).tDart i) := ⟨_, rfl⟩
    have hc' : (CA.disc.addApex CD.m' CD.c).vert ((CA.disc.addApex CD.m' CD.c).σ.symm y) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
      have h1 := (CA.disc.addApex CD.m' CD.c).vert_σ ((CA.disc.addApex CD.m' CD.c).σ.symm y)
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1, hy, (CD.K hMs hZ).vert_α_tDart, ht]
    have hcf : (CA.disc.addApex CD.m' CD.c).cornerFace ((CA.disc.addApex CD.m' CD.c).σ.symm y) =
        (CD.K hMs hZ).gap i := by
      rw [cornerFace, Equiv.apply_symm_apply, hy, (CD.K hMs hZ).face_α_tDart]
    rw [← hcf]
    exact corner_eq_of_zero (CA.disc.addApex CD.m' CD.c) b _ hb hz (hc.trans ht) hc'
  -- 配对：同层的两个端点
  have hP : ∀ i : Fin (CD.K hMs hZ).n, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    exact ⟨β - u, hstr' u i hu1, hstr' u (CD.pairing.π i) hu2⟩
  have hPfix : ∀ i : Fin (CD.K hMs hZ).n, CD.pairing.π i = i →
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) = b ((CD.K hMs hZ).gap i) := by
    intro i hi
    have h1 := hgap i
    rw [hStep_of_fix (show stripNat CD.Kk CD.e1 i.val = i.val from congrArg Fin.val hi)] at h1
    linarith
  exact (CD.K hMs hZ).exists_isLinkage hLip hcount hflat CD.pairing hP hPfix

end CylDisc

end GNW.CMap
