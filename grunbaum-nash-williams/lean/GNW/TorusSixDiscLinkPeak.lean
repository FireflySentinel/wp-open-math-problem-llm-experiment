module

public import GNW.TorusSixDiscDefs

@[expose] public section

/-!
# 第 6 节：两个峰不同时相配（`CylDisc.peak_not_both'`）

若弧第 `p`、`p+1` 个顶点的出角两份相配，入角两份也相配，则 `Q` 从一份走到另一份，形成只在
弧的这两个顶点处被切开的圈 `d1 → … → d2 → … → d1`；`Q` 是单个圈，经过 `S` 的某个顶点，于是
`S` 的那个顶点是弧的这两个顶点之一，而 `Q` 在该处的出边与入边（反向）落在弧的同一个 `Z` 顶点上，
与 `PosCross`（出边在扇区内、入边反向后在扇区外）矛盾。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

/-! ### 辅助 -/

open GNW.CMap.TorusCoords in
/-- `PosCross` 的局部形式：`Q` 在 `S` 的第 `i` 个顶点处的出边都在扇区内，入边反向后都不在。 -/
private lemma pk_posCross_local {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q)
    (i : Fin (n + 1)) :
    (∀ d ∈ Q, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ Q, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  set a : ℕ := ((S.sector i).filter (· ∈ Q)).card with ha
  set b : ℕ := ((S.sector i).filter (fun d => M.α d ∈ Q)).card with hb
  have hflow : ∑ d ∈ S.sector i, M.flow Q d = (a : ℤ) - b := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : a ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hQ.out_le (S.vertex i))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, VFCurve.mem_sector_vert hd.1⟩
  have h1 := hpos i
  rw [hflow] at h1
  have hai : a = 1 := by omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ Q)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hQ.out_unique hd hd0.2 (hdv.trans (VFCurve.mem_sector_vert hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ Q) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b := Finset.card_pos.2 ⟨_, this⟩
    omega

/-- 盘的顶点投影到 `Z` 的顶点。 -/
private lemma pk_cut_vert_of_disc {CA : CylArc S} {y y' : D}
    (h : CA.disc.vert y = CA.disc.vert y') : S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

/-- 弧第 `k` 个顶点的出角那份与入角那份在 `Z` 中是同一个顶点。 -/
private lemma pk_cut_same {CA : CylArc S} {k : Fin (CA.m + 1)} {x y : D}
    (hx : CA.disc.vert x = CA.disc.vert (CA.arc.outC k))
    (hy : CA.disc.vert y = CA.disc.vert (CA.arc.inC k)) : S.cut.vert x = S.cut.vert y :=
  (pk_cut_vert_of_disc hx).trans ((CA.arc.vert_outC k).trans (pk_cut_vert_of_disc hy).symm)

/-- `Q` 不能在弧同一顶点的出角那份与入角那份各有一条出边。 -/
private lemma pk_excl (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} {x y : D} (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (hx : CA.disc.vert x = CA.disc.vert (CA.arc.outC k))
    (hy : CA.disc.vert y = CA.disc.vert (CA.arc.inC k)) : False := by
  have hxy : x = y :=
    hQ.out_unique hxQ hyQ (VFCurve.vert_eq_of_cut_vert_eq (pk_cut_same hx hy))
  subst hxy
  have h1 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (hy.symm.trans hx)
  exact ((CA.disc_vert_eq_inC_iff hS k _).1 rfl).2 h1

open GNW.CMap.TorusCoords in
/-- `Q` 在 `S` 的顶点处的出边 `x` 与入边 `e`（反向）不在 `Z` 的同一个顶点上。 -/
private lemma pk_S_contra (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {i : Fin (n + 1)} {x e : D} (hxQ : x ∈ Q) (heQ : e ∈ Q)
    (hfe : M.famNext Q e = x) (hxi : M.vert x = S.vertex i)
    (hz : S.cut.vert x = S.cut.vert (M.α e)) : False := by
  have hloc := pk_posCross_local hQ hpos i
  have hxs : x ∈ S.sector i := hloc.1 x hxQ hxi
  have hhe : M.head e = S.vertex i := by rw [← hQ.vert_famNext heQ, hfe, hxi]
  have hes : M.α e ∉ S.sector i := hloc.2 e heQ hhe
  exact hes ((VFCurve.cut_vert_eq_outC_iff hS i _).1
    (hz.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i x).2 hxs)))

open GNW.CMap.TorusCoords in
/-- 圈 `d1 → … → e1 → d2 → … → e2 → d1` 只在 `d1`、`d2` 处被切开，且 `d1` 与 `e2`（反向）、`d2` 与
`e1`（反向）在 `Z` 的同一顶点上：与 `Q` 是经过 `S` 的单个圈、正向穿过 `S` 矛盾。 -/
private lemma pk_core (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q) {d1 d2 : D} (hd1 : d1 ∈ Q) (hd2 : d2 ∈ Q) {ℓ1 ℓ2 : ℕ}
    (h1 : ∀ i < ℓ1, ¬ CA.Split (M.α ((M.famNext Q)^[i] d1)))
    (h2 : ∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2)))
    (hn1 : M.famNext Q ((M.famNext Q)^[ℓ1] d1) = d2)
    (hn2 : M.famNext Q ((M.famNext Q)^[ℓ2] d2) = d1)
    (hz1 : S.cut.vert d1 = S.cut.vert (M.α ((M.famNext Q)^[ℓ2] d2)))
    (hz2 : S.cut.vert d2 = S.cut.vert (M.α ((M.famNext Q)^[ℓ1] d1))) : False := by
  -- 中间的半边不被切开
  have hns : ∀ {x : D}, x ∈ Q → ∀ {ℓ : ℕ}, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] x))) →
      ∀ i < ℓ, ¬ CA.Split ((M.famNext Q)^[i + 1] x) := by
    intro x hx ℓ hℓ i hi hs
    apply hℓ i hi
    rw [Function.iterate_succ_apply'] at hs
    exact (CA.split_iff_of_vert_eq (show M.vert (M.famNext Q ((M.famNext Q)^[i] x)) =
      M.vert (M.α ((M.famNext Q)^[i] x)) from hQ.vert_famNext (hQ.famNext_iterate_mem hx i))).1 hs
  have hd2' : (M.famNext Q)^[ℓ1 + 1] d1 = d2 := by rw [Function.iterate_succ_apply', hn1]
  have hd1' : (M.famNext Q)^[ℓ2 + 1] d2 = d1 := by rw [Function.iterate_succ_apply', hn2]
  obtain ⟨N, hN⟩ : ∃ N, N = ℓ2 + 1 + (ℓ1 + 1) := ⟨_, rfl⟩
  have hper : IsPeriodicPt (M.famNext Q) N d1 := by
    show (M.famNext Q)^[N] d1 = d1
    rw [hN, Function.iterate_add_apply, hd2', hd1']
  have hmod : ∀ r, (M.famNext Q)^[r] d1 = (M.famNext Q)^[r % N] d1 := by
    intro r
    conv_lhs => rw [← Nat.mod_add_div r N]
    rw [Function.iterate_add_apply, (hper.mul_const (r / N)).eq]
  obtain ⟨d, hdQ, i, hdi⟩ := hQS
  have hcyc : M.famCycle Q d1 = Q := by
    have : M.famCycle Q d1 ∈ M.famCycles Q := IsFamily.mem_famCycles_iff.2 ⟨d1, hd1, rfl⟩
    rw [hQ1] at this
    exact Finset.mem_singleton.1 this
  have hdc : d ∈ M.famCycle Q d1 := by rw [hcyc]; exact hdQ
  obtain ⟨-, r, hr⟩ := IsFamily.mem_famCycle.1 hdc
  rw [hmod r] at hr
  have hlt : r % N < N := Nat.mod_lt _ (by omega)
  have hsplit : CA.Split ((M.famNext Q)^[r % N] d1) := by rw [hr]; exact Or.inl ⟨i, hdi⟩
  rcases Nat.lt_or_ge (r % N) (ℓ1 + 2) with hs | hs
  · rcases Nat.eq_zero_or_pos (r % N) with h0 | h0
    · rw [h0, Function.iterate_zero_apply] at hr
      subst hr
      exact pk_S_contra hS hQ hpos hd1 (hQ.famNext_iterate_mem hd2 ℓ2) hn2 hdi hz1
    · rcases Nat.lt_or_ge (r % N) (ℓ1 + 1) with h3 | h3
      · obtain ⟨t, ht⟩ : ∃ t, r % N = t + 1 := ⟨r % N - 1, by omega⟩
        rw [ht] at hsplit
        exact hns hd1 h1 t (by omega) hsplit
      · have h4 : r % N = ℓ1 + 1 := by omega
        rw [h4, hd2'] at hr
        subst hr
        exact pk_S_contra hS hQ hpos hd2 (hQ.famNext_iterate_mem hd1 ℓ1) hn1 hdi hz2
  · obtain ⟨t, ht⟩ : ∃ t, r % N = (t + 1) + (ℓ1 + 1) := ⟨r % N - (ℓ1 + 2), by omega⟩
    rw [ht, Function.iterate_add_apply, hd2'] at hsplit
    exact hns hd2 h2 t (by omega) hsplit

open GNW.CMap.TorusCoords in
/-- 出角两份由 `d1 → e1` 相连、入角两份由 `d2 → e2` 相连时的矛盾。 -/
private lemma pk_finish (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q) {k1 k1' k2 k2' : Fin (CA.m + 1)} (hk : k1 = k2 ∨ (k1' = k2 ∧ k2' = k1))
    {d1 d2 : D} (hd1 : d1 ∈ Q) (hd2 : d2 ∈ Q) {ℓ1 ℓ2 : ℕ}
    (h1 : ∀ i < ℓ1, ¬ CA.Split (M.α ((M.famNext Q)^[i] d1)))
    (h2 : ∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2)))
    (hv1 : CA.disc.vert d1 = CA.disc.vert (CA.arc.outC k1))
    (hw1 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = CA.disc.vert (CA.arc.outC k1'))
    (hv2 : CA.disc.vert d2 = CA.disc.vert (CA.arc.inC k2))
    (hw2 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ2] d2)) = CA.disc.vert (CA.arc.inC k2')) :
    False := by
  rcases hk with rfl | ⟨rfl, rfl⟩
  · exact pk_excl hS hQ hd1 hd2 hv1 hv2
  · have hz2 : S.cut.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = S.cut.vert d2 := pk_cut_same hw1 hv2
    have hz1 : S.cut.vert d1 = S.cut.vert (M.α ((M.famNext Q)^[ℓ2] d2)) := pk_cut_same hv1 hw2
    have he1 := hQ.famNext_iterate_mem hd1 ℓ1
    have he2 := hQ.famNext_iterate_mem hd2 ℓ2
    have hn1 : M.famNext Q ((M.famNext Q)^[ℓ1] d1) = d2 :=
      hQ.famNext_eq_of he1 hd2 (VFCurve.vert_eq_of_cut_vert_eq hz2).symm
    have hn2 : M.famNext Q ((M.famNext Q)^[ℓ2] d2) = d1 :=
      hQ.famNext_eq_of he2 hd1 (VFCurve.vert_eq_of_cut_vert_eq hz1)
    exact pk_core hS hQ hQ1 hQS hpos hd1 hd2 h1 h2 hn1 hn2 hz1 hz2.symm

variable {CA : CylArc S} (CD : CylDisc CA)

/-- `qSign` 只取 `1`、`0`、`-1`。 -/
private lemma pk_qSign_cases (Q : Finset D) (j : Fin (CD.m' + 1)) :
    CD.qSign Q j = 1 ∨ CD.qSign Q j = 0 ∨ CD.qSign Q j = -1 := by
  unfold qSign
  split_ifs <;> norm_num

/-- 相配的两个不同端点中，符号为 `1` 的那个给出 `Q` 的一段，从它那份走到另一份。 -/
private lemma pk_pair {Q : Finset D} {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {j j' : Fin (CD.m' + 1)} (hjj : P.π j = j') (hne : j ≠ j') :
    ∃ x y : Fin (CD.m' + 1), ((x = j ∧ y = j') ∨ (x = j' ∧ y = j)) ∧
      ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-x)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-y)) := by
  have h0 : CD.qSign Q j ≠ 0 := fun h => hne (((hfix j).2 h).symm.trans hjj)
  have hs := hsym j (by rw [hjj]; exact hne.symm)
  rw [hjj] at hs
  rcases pk_qSign_cases CD Q j with h1 | h1 | h1
  · obtain ⟨d, hd, hdv, ℓ, hℓ, -, hℓv⟩ := hP j h1
    exact ⟨j, j', Or.inl ⟨rfl, rfl⟩, d, hd, hdv, ℓ, hℓ, by rw [hℓv, hjj]⟩
  · exact absurd h1 h0
  · have h2 : CD.qSign Q j' = 1 := by linarith
    have hj' : P.π j' = j := by rw [← hjj, P.invol]
    obtain ⟨d, hd, hdv, ℓ, hℓ, -, hℓv⟩ := hP j' h2
    exact ⟨j', j, Or.inr ⟨rfl, rfl⟩, d, hd, hdv, ℓ, hℓ, by rw [hℓv, hj']⟩

/-! ### 主定理 -/

open GNW.CMap.TorusCoords in
/-- 两个峰不能都相配：否则沿 `Q` 从弧第 `p` 个顶点走两段就回到原处，不经过 `S` 的顶点，与 `Q` 是经过 `S` 的
单个圈矛盾。 -/
theorem peak_not_both' (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q)
    {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {p : ℕ} (hpm : p < CA.m) (L : CD.Layout) :
    ¬ (P.π (L.j₀ + (p : Fin (CD.m' + 1)) * L.dir) = L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir ∧
      P.π (L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir) =
        L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir) := by
  rintro ⟨hA, hB⟩
  have cA1 := L.arc_hi p hpm.le
  have cA2 := L.arc_hi (p + 1) hpm
  have cB1 := L.arc_lo (CA.m - p - 1) (by omega)
  have cB2 := L.arc_lo (CA.m - p) (by omega)
  rw [show CA.m - (CA.m - p - 1) = p + 1 by omega] at cB1
  rw [show CA.m - (CA.m - p) = p by omega] at cB2
  have hab : ((p : ℕ) : Fin (CA.m + 1)) ≠ ((p + 1 : ℕ) : Fin (CA.m + 1)) := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hA12 : L.j₀ + (p : Fin (CD.m' + 1)) * L.dir ≠
      L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir := by
    intro h
    apply hab
    apply CA.simple.1
    have h2 : CA.arc.outC ((p : ℕ) : Fin (CA.m + 1)) = CA.arc.outC ((p + 1 : ℕ) : Fin (CA.m + 1)) := by
      rw [← cA1, ← cA2, h]
    rw [← CA.arc.vert_outC, ← CA.arc.vert_outC, h2]
  have hB12 : L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir ≠
      L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir := by
    intro h
    apply hab
    apply CA.simple.1
    have h2 : CA.arc.inC ((p + 1 : ℕ) : Fin (CA.m + 1)) = CA.arc.inC ((p : ℕ) : Fin (CA.m + 1)) := by
      rw [← cB1, ← cB2, h]
    show S.cut.vert (CA.arc.inC _) = S.cut.vert (CA.arc.inC _)
    rw [h2]
  obtain ⟨x1, y1, hxy1, d1, hd1, hv1, ℓ1, h1, hw1⟩ := pk_pair CD hfix hP hsym hA hA12
  obtain ⟨x2, y2, hxy2, d2, hd2, hv2, ℓ2, h2, hw2⟩ := pk_pair CD hfix hP hsym hB hB12
  obtain ⟨k1, k1', hk1, hv1', hw1'⟩ : ∃ k1 k1' : Fin (CA.m + 1),
      ((k1 = ((p : ℕ) : Fin (CA.m + 1)) ∧ k1' = ((p + 1 : ℕ) : Fin (CA.m + 1))) ∨
        (k1 = ((p + 1 : ℕ) : Fin (CA.m + 1)) ∧ k1' = ((p : ℕ) : Fin (CA.m + 1)))) ∧
      CA.disc.vert d1 = CA.disc.vert (CA.arc.outC k1) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = CA.disc.vert (CA.arc.outC k1') := by
    rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hv1, cA1], by rw [hw1, cA2]⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hv1, cA2], by rw [hw1, cA1]⟩
  obtain ⟨k2, k2', hk2, hv2', hw2'⟩ : ∃ k2 k2' : Fin (CA.m + 1),
      ((k2 = ((p + 1 : ℕ) : Fin (CA.m + 1)) ∧ k2' = ((p : ℕ) : Fin (CA.m + 1))) ∨
        (k2 = ((p : ℕ) : Fin (CA.m + 1)) ∧ k2' = ((p + 1 : ℕ) : Fin (CA.m + 1)))) ∧
      CA.disc.vert d2 = CA.disc.vert (CA.arc.inC k2) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ2] d2)) = CA.disc.vert (CA.arc.inC k2') := by
    rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hv2, cB1], by rw [hw2, cB2]⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hv2, cB2], by rw [hw2, cB1]⟩
  have hk : k1 = k2 ∨ (k1' = k2 ∧ k2' = k1) := by
    rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  exact pk_finish hS hQ hQ1 hQS hpos hk hd1 hd2 h1 h2 hv1' hw1' hv2' hw2'

end CylDisc

end GNW.CMap
