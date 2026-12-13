module

public import GNW.TorusSixDiscDefs
public import GNW.TorusSixDiscLinkBase
public import GNW.TorusSixDiscLinkSign
public import GNW.TorusSixDiscLinkPeak
public import GNW.TorusSixDiscLinkQ

@[expose] public section

/-!
# 第 6 节：`Q` 在盘里给出接线；端点符号；两个峰不同时相配
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- **`Q` 在盘里给出接线**。 -/
theorem exists_qLinkage (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {Q : Finset D}
    (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q}) (hsplit : ∃ d ∈ Q, CA.Split d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e)) :
    ∃ P : Pairing (CD.m' + 1),
      (CD.K hMs hZ).IsLinkage P ((Q ∪ Q.image M.α).image Sum.inl) ∧
      (∀ j, P.π j = j ↔ CD.qSign Q j = 0) ∧
      (∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0) ∧
      ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))) := by
  exact CD.exists_qLinkage' hMs hZ hQ hQ1 hsplit hcross

end CylDisc

namespace CylArc

variable {CA : CylArc S}

open GNW.CMap.TorusCoords in
/-- `Q` 在每个被切开的顶点处出边与入边（反向）落在盘的不同份里：`S` 的顶点处由正向穿过 `S`，弧的顶点处由
升（`QUp`）或降（`QDown`）。 -/
theorem cross_of_profile (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) (hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k) :
    ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d → CA.disc.vert d ≠ CA.disc.vert (M.α e) := by
  intro d hd e he hed hsplit hdv
  have hZ : S.cut.vert d = S.cut.vert (M.α e) := CA.sdl_cut_vert_of_disc hdv
  by_cases hSv : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hSv
    obtain ⟨-, hout, hin⟩ := posCross_local hQ hpos i
    have h1 : d ∈ S.sector i := hout d hd hi
    have h2 : M.α e ∉ S.sector i := hin e he (hed.trans hi)
    exact h2 ((VFCurve.cut_vert_eq_outC_iff hS i _).1
      (hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 h1)))
  · have hk' : ∃ k, S.cut.vert d = CA.arc.vertex k := by
      rcases hsplit with ⟨i, hi⟩ | hk
      · exact absurd ⟨i, hi⟩ hSv
      · exact hk
    obtain ⟨k, hk⟩ := hk'
    have hvd : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
    rcases hprof k with hU | hD
    · obtain ⟨⟨o, hoQ, hos⟩, hnot⟩ := hU
      have hov : M.vert o = M.vert d :=
        (VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)).trans hvd.symm
      have hod : o = d := hQ.out_unique hoQ hd hov
      subst hod
      have h1 := (CA.disc_vert_eq_outC_iff hS k o).2 hos
      exact hnot e he ((CA.disc_vert_eq_outC_iff hS k _).1 (hdv.symm.trans h1))
    · obtain ⟨hnot, ⟨e', he'Q, he's⟩⟩ := hD
      have h3 : M.vert (M.α e') = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he's)
      have hev : M.head e' = M.head e := by
        show M.vert (M.α e') = M.head e
        rw [hed]
        exact h3.trans hvd.symm
      have hee : e' = e := hQ.in_unique he'Q he hev
      subst hee
      have h1 := (CA.disc_vert_eq_outC_iff hS k _).2 he's
      exact hnot d hd ((CA.disc_vert_eq_outC_iff hS k d).1 (hdv.trans h1))

open GNW.CMap.TorusCoords in
/-- 被切开的顶点都在 `Q` 上：`S` 的顶点由正向穿过，弧的顶点由升或降。 -/
theorem onQ_of_profile (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) (hprof : ∀ k, CA.QUp Q k ∨ CA.QDown Q k) :
    ∀ d, CA.Split d → ∃ q ∈ Q, M.vert q = M.vert d := by
  intro d hsplit
  rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
  · obtain ⟨⟨q, hq, hqs⟩, -, -⟩ := posCross_local hQ hpos i
    exact ⟨q, hq, (VFCurve.mem_sector_vert hqs).trans hi.symm⟩
  · have hvd : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
    rcases hprof k with hU | hD
    · obtain ⟨⟨o, hoQ, hos⟩, -⟩ := hU
      exact ⟨o, hoQ, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
        (CMap.vert_of_mem_sectorOf S.cut hos)).trans hvd.symm⟩
    · obtain ⟨-, ⟨e, he, hes⟩⟩ := hD
      have h3 : M.vert (M.α e) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hes)
      obtain ⟨q, hq, hqv⟩ := (hQ.exists_head_iff (M.head e)).1 ⟨e, he, rfl⟩
      exact ⟨q, hq, hqv.trans (h3.trans hvd.symm)⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

open GNW.CMap.TorusCoords in
/-- 按排列算出的端点符号（`leaves_le_three_of_layout` 的各条假设）。 -/
theorem qSign_layout (hS : S.IsSimple) (hL0 : CA.bL = S.hOut) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {p : ℕ} (hpm : p < CA.m) (hup : ∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp Q k)
    (hdown : ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown Q k) (L : CD.Layout) :
    (∀ t : ℕ, t ≤ p → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, p < t → t ≤ CA.m → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (∀ t : ℕ, CA.m < t → t ≤ CA.m + L.nR → CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1 ∨
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 0 < t → t < CA.m - p →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = 1) ∧
    (∀ t : ℕ, CA.m - p ≤ t → t < CA.m →
      CD.qSign Q (L.j₀ + ((CA.m + 1 + L.nR + t : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1) ∧
    (CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = -1 ∨
      CD.qSign Q (L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir) = 0) ∧
    (∀ t : ℕ, 2 * CA.m + 1 + L.nR < t → t < CD.m' + 1 →
      CD.qSign Q (L.j₀ + (t : Fin (CD.m' + 1)) * L.dir) = 1) := by
  exact CD.qSign_layout' hS hL0 hQ hpos hpm hup hdown L

open GNW.CMap.TorusCoords in
/-- 两个峰不能都相配：否则沿 `Q` 从弧第 `p` 个顶点走两段就回到原处，不经过 `S` 的顶点，与 `Q` 是经过 `S` 的
单个圈矛盾。 -/
theorem peak_not_both (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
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
  exact CD.peak_not_both' hS hQ hQ1 hQS hpos hfix hP hsym hpm L

end CylDisc

end GNW.CMap
