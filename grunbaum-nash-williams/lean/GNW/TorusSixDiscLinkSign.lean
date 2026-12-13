module

public import GNW.TorusSixDiscDefs
public import GNW.TorusSixDiscLinkBase

@[expose] public section

/-!
# 第 6 节：按排列算出的端点符号（`CylDisc.qSign_layout'`）

记 `Δ = CA.disc`、`Z = S.cut`，位置 `t` 的端点是 `L.j₀ + t * L.dir`。

* 弧的出角那份是 `CA.sector k`，入角那份是 `u_k` 中扇区以外的半边；升（`QUp`）、降（`QDown`）直接给出
  两个指示量。弧的内部顶点不在 `S` 上，`Z` 的顶点就是原顶点。
* `S` 的切口角不是弧的角（位置不同、`c` 单射），所以它的 `Z` 顶点不在弧上，那份就是 `Z` 中的那份；
  `PosCross` 给出两个指示量。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

/-- 位置互不相同。 -/
theorem qsg_pos_inj {N : ℕ} {j₀ dir : Fin (N + 1)} (hd : dir = 1 ∨ dir = -1) {t t' : ℕ}
    (ht : t < N + 1) (ht' : t' < N + 1)
    (h : j₀ + (t : Fin (N + 1)) * dir = j₀ + (t' : Fin (N + 1)) * dir) : t = t' := by
  have h1 := add_left_cancel h
  have h2 : (t : Fin (N + 1)) = (t' : Fin (N + 1)) := by
    rcases hd with rfl | rfl
    · simpa using h1
    · have h3 : -(t : Fin (N + 1)) = -(t' : Fin (N + 1)) := by
        rw [← mul_neg_one, ← mul_neg_one (t' : Fin (N + 1))]; exact h1
      exact neg_injective h3
  have h3 := congrArg Fin.val h2
  rwa [Fin.val_cast_of_lt ht, Fin.val_cast_of_lt ht'] at h3

variable {CA : CylArc S} (CD : CylDisc CA)

/-! ### 符号的取值 -/

theorem qsg_val_one_zero {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)))
    (h2 : ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = 1 := by
  unfold qSign
  rw [if_pos h1, if_neg h2]
  norm_num

theorem qsg_val_zero_one {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)))
    (h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 := by
  unfold qSign
  rw [if_neg h1, if_pos h2]
  norm_num

theorem qsg_val_ge {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h2 : ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = 1 ∨ CD.qSign Q j = 0 := by
  unfold qSign
  rw [if_neg h2]
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))
  · rw [if_pos h1]; norm_num
  · rw [if_neg h1]; norm_num

theorem qsg_val_le {Q : Finset D} {j : Fin (CD.m' + 1)}
    (h1 : ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 ∨ CD.qSign Q j = 0 := by
  unfold qSign
  rw [if_neg h1]
  by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · rw [if_pos h2]; norm_num
  · rw [if_neg h2]; norm_num

/-! ### 位置与角 -/

/-- 两个位置的角相同，位置就相同。 -/
theorem qsg_pos_eq (L : CD.Layout) {t t' : ℕ} (ht : t < CD.m' + 1) (ht' : t' < CD.m' + 1)
    (h : CD.c (-(L.j₀ + (t : Fin (CD.m' + 1)) * L.dir)) =
      CD.c (-(L.j₀ + (t' : Fin (CD.m' + 1)) * L.dir))) : t = t' :=
  qsg_pos_inj L.dir_pm ht ht' (neg_injective (CA.disc.injective_of_vert_comp CD.hcv h))

/-- 不在弧的位置上的 `S` 的切口角，其 `Z` 顶点不在弧上。 -/
theorem qsg_S_not_arc (hS : S.IsSimple) (L : CD.Layout) {t : ℕ} (ht : t < CD.m' + 1)
    (h1 : CA.m < t) (h2 : ∀ s, s ≤ CA.m → t ≠ CA.m + 1 + L.nR + s) {i : Fin (n + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hx : CD.c (-(L.j₀ + (t : Fin (CD.m' + 1)) * L.dir)) = x) :
    ∀ k, S.cut.vert x ≠ CA.arc.vertex k := by
  intro k hk
  obtain ⟨k', hk'⟩ := CA.sdl_S_corner_arc hS hxS hk
  have hsz := L.size
  have hk'm : k'.val ≤ CA.m := Nat.lt_succ_iff.1 k'.isLt
  have hk'' : ((k'.val : ℕ) : Fin (CA.m + 1)) = k' := Fin.ext (Fin.val_cast_of_lt k'.isLt)
  rcases hk' with h | h
  · have hlo := L.arc_lo (CA.m - k'.val) (Nat.sub_le _ _)
    have e1 : CA.m - (CA.m - k'.val) = k'.val := by omega
    rw [e1, hk''] at hlo
    have := CD.qsg_pos_eq L (by omega) ht (hlo.trans (h.symm.trans hx.symm))
    exact h2 (CA.m - k'.val) (Nat.sub_le _ _) this.symm
  · have hhi := L.arc_hi k'.val hk'm
    rw [hk''] at hhi
    have := CD.qsg_pos_eq L (by omega) ht (hhi.trans (h.symm.trans hx.symm))
    omega

/-! ### 弧的入角那份 -/

/-- 升：入角那份里没有 `Q` 的出边。 -/
theorem qsg_inC_first_not (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hu : CA.QUp Q k) {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  rintro ⟨d, hd, hdv⟩
  rw [CA.disc_vert_eq_inC_iff hS k d] at hdv
  obtain ⟨⟨o, ho, hos⟩, -⟩ := hu
  have hov : M.vert o = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)
  have hdv' : M.vert d = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hdv.1
  have hdo : d = o := hQ.out_unique hd ho (hdv'.trans hov.symm)
  exact hdv.2 (by rw [hdo]; exact hos)

/-- 降：入角那份里没有 `Q` 的入边（反向）。 -/
theorem qsg_inC_second_not (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hdn : CA.QDown Q k) {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  rintro ⟨e, he, hev⟩
  rw [CA.disc_vert_eq_inC_iff hS k _] at hev
  obtain ⟨-, ⟨e0, he0, he0s⟩⟩ := hdn
  have h0 : M.vert (M.α e0) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he0s)
  have h1 : M.vert (M.α e) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hev.1
  have hee : e = e0 :=
    hQ.in_unique he he0 (show M.vert (M.α e) = M.vert (M.α e0) from h1.trans h0.symm)
  exact hev.2 (by rw [hee]; exact he0s)

/-- 降、内部顶点：入角那份里有 `Q` 的出边。 -/
theorem qsg_inC_first (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hdn : CA.QDown Q k) (hin : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i)
    {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  obtain ⟨hno, ⟨e0, he0, he0s⟩⟩ := hdn
  have h0 : M.vert (M.α e0) = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut he0s)
  obtain ⟨d, hd, hdv⟩ := (hQ.exists_head_iff (M.head e0)).1 ⟨e0, he0, rfl⟩
  refine ⟨d, hd, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨?_, hno d hd⟩⟩
  have h2 : M.vert d = M.vert (CA.arc.inC k) := hdv.trans h0
  exact ((VFCurve.cut_vert_eq_iff_of_not hin d).2 h2.symm).symm

/-- 升、内部顶点：入角那份里有 `Q` 的入边（反向）。 -/
theorem qsg_inC_second (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} (hu : CA.QUp Q k) (hin : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i)
    {j : Fin (CD.m' + 1)} (hx : CD.c (-j) = CA.arc.inC k) :
    ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  rw [hx]
  obtain ⟨⟨o, ho, hos⟩, hno⟩ := hu
  have h0 : M.vert o = M.vert (CA.arc.inC k) :=
    VFCurve.vert_eq_of_cut_vert_eq (S := S) (CMap.vert_of_mem_sectorOf S.cut hos)
  obtain ⟨e, he, hev⟩ := (hQ.exists_head_iff (M.vert o)).2 ⟨o, ho, rfl⟩
  refine ⟨e, he, (CA.disc_vert_eq_inC_iff hS k _).2 ⟨?_, hno e he⟩⟩
  have h2 : M.vert (M.α e) = M.vert (CA.arc.inC k) := hev.trans h0
  exact ((VFCurve.cut_vert_eq_iff_of_not hin _).2 h2.symm).symm

/-! ### 主定理 -/

open GNW.CMap.TorusCoords in
/-- 按排列算出的端点符号（`leaves_le_three_of_layout` 的各条假设）。 -/
theorem qSign_layout' (hS : S.IsSimple) (hL0 : CA.bL = S.hOut) {Q : Finset D} (hQ : M.IsFamily Q)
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
  have hsz := L.size
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, ?_, fun t ht1 ht2 => ?_,
    fun t ht1 ht2 => ?_, ?_, fun t ht1 ht2 => ?_⟩
  · -- 1. 弧的出角，升
    have hc := L.arc_hi t (by omega)
    have hk : ((t : Fin (CA.m + 1))).val = t := Fin.val_cast_of_lt (by omega)
    obtain ⟨⟨o, ho, hos⟩, hno⟩ := hup (t : Fin (CA.m + 1)) (by rw [hk]; exact ht)
    refine CD.qsg_val_one_zero ⟨o, ho, ?_⟩ ?_
    · rw [hc]; exact (CA.disc_vert_eq_outC_iff hS _ o).2 hos
    · rintro ⟨e, he, hev⟩
      rw [hc] at hev
      exact hno e he ((CA.disc_vert_eq_outC_iff hS _ _).1 hev)
  · -- 2. 弧的出角，降
    have hc := L.arc_hi t ht2
    have hk : ((t : Fin (CA.m + 1))).val = t := Fin.val_cast_of_lt (by omega)
    obtain ⟨hno, ⟨e, he, hes⟩⟩ := hdown (t : Fin (CA.m + 1)) (by rw [hk]; exact ht1)
    refine CD.qsg_val_zero_one ?_ ⟨e, he, ?_⟩
    · rintro ⟨d, hd, hdv⟩
      rw [hc] at hdv
      exact hno d hd ((CA.disc_vert_eq_outC_iff hS _ _).1 hdv)
    · rw [hc]; exact (CA.disc_vert_eq_outC_iff hS _ _).2 hes
  · -- 3. `S` 的入角
    obtain ⟨i, hi⟩ := L.side_R t ht1 ht2
    have hnot := CD.qsg_S_not_arc hS L (by omega) ht1 (fun s _ => by omega) (Or.inl rfl) hi
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
        M.vert d = S.vertex i ∧ d ∉ S.sector i := by
      intro d
      have h1 := CA.disc_vert_eq_iff_of_not hS hnot d
      have h2 := VFCurve.cut_vert_eq_inC_iff hS i d
      constructor
      · intro h; exact h2.1 (h1.1 h.symm).symm
      · intro h; exact (h1.2 (h2.2 h).symm).symm
    have hl := posCross_local hQ hpos i
    refine CD.qsg_val_zero_one ?_ ?_
    · rintro ⟨d, hd, hdv⟩
      rw [hi, hiff] at hdv
      exact hdv.2 (hl.2.1 d hd hdv.1)
    · obtain ⟨e, he, hev⟩ := posCross_in hQ hpos i
      exact ⟨e, he, by rw [hi, hiff]; exact ⟨hev, hl.2.2 e he hev⟩⟩
  · -- 4. 弧的入角 `inC m`，降
    have hc : CD.c (-(L.j₀ + ((CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir)) =
        CA.arc.inC ((CA.m : ℕ) : Fin (CA.m + 1)) := L.arc_lo 0 (Nat.zero_le _)
    have hk : ((CA.m : ℕ) : Fin (CA.m + 1)).val = CA.m := Fin.val_cast_of_lt (Nat.lt_succ_self _)
    have hdn := hdown ((CA.m : ℕ) : Fin (CA.m + 1)) (by rw [hk]; exact hpm)
    exact CD.qsg_val_ge (CD.qsg_inC_second_not hS hQ hdn hc)
  · -- 5. 弧的入角，内部，降
    have hc := L.arc_lo t (by omega)
    have hk : ((CA.m - t : ℕ) : Fin (CA.m + 1)).val = CA.m - t := Fin.val_cast_of_lt (by omega)
    have hdn := hdown ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega)
    have hin := CA.inner ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega) (by rw [hk]; omega)
    exact CD.qsg_val_one_zero (CD.qsg_inC_first hS hQ hdn hin hc)
      (CD.qsg_inC_second_not hS hQ hdn hc)
  · -- 6. 弧的入角，内部，升
    have hc := L.arc_lo t (by omega)
    have hk : ((CA.m - t : ℕ) : Fin (CA.m + 1)).val = CA.m - t := Fin.val_cast_of_lt (by omega)
    have hu := hup ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega)
    have hin := CA.inner ((CA.m - t : ℕ) : Fin (CA.m + 1)) (by rw [hk]; omega) (by rw [hk]; omega)
    exact CD.qsg_val_zero_one (CD.qsg_inC_first_not hS hQ hu hc)
      (CD.qsg_inC_second hS hQ hu hin hc)
  · -- 7. 弧的入角 `inC 0`，升
    have e1 : CA.m + 1 + L.nR + CA.m = 2 * CA.m + 1 + L.nR := by omega
    have hc : CD.c (-(L.j₀ + ((2 * CA.m + 1 + L.nR : ℕ) : Fin (CD.m' + 1)) * L.dir)) =
        CA.arc.inC ((0 : ℕ) : Fin (CA.m + 1)) := by
      have h := L.arc_lo CA.m le_rfl
      rw [e1, Nat.sub_self] at h
      exact h
    have hk : ((0 : ℕ) : Fin (CA.m + 1)).val = 0 := Fin.val_cast_of_lt (Nat.succ_pos _)
    have hu := hup ((0 : ℕ) : Fin (CA.m + 1)) (by rw [hk]; exact Nat.zero_le _)
    exact CD.qsg_val_le (CD.qsg_inC_first_not hS hQ hu hc)
  · -- 8. `S` 的出角
    obtain ⟨i, hi⟩ := L.side_L t ht1 ht2
    have hnot := CD.qsg_S_not_arc hS L ht2 (by omega) (fun s _ => by omega) (Or.inr rfl) hi
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := by
      intro d
      have h1 := CA.disc_vert_eq_iff_of_not hS hnot d
      have h2 := VFCurve.cut_vert_eq_outC_iff hS i d
      constructor
      · intro h; exact h2.1 (h1.1 h.symm).symm
      · intro h; exact (h1.2 (h2.2 h).symm).symm
    have hl := posCross_local hQ hpos i
    refine CD.qsg_val_one_zero ?_ ?_
    · obtain ⟨d, hd, hds⟩ := hl.1
      exact ⟨d, hd, by rw [hi, hiff]; exact hds⟩
    · rintro ⟨e, he, hev⟩
      rw [hi, hiff] at hev
      exact hl.2.2 e he (VFCurve.mem_sector_vert hev) hev

end CylDisc

end GNW.CMap
