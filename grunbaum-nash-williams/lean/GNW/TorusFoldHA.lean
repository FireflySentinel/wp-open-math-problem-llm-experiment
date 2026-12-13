module

public import GNW.TorusCylLinkVert
public import GNW.TorusCylLinkCorner
public import GNW.TorusCylLinkArith
public import GNW.SphereHomology
public import GNW.TorusFoldDiscCore
public import GNW.TorusFamily

@[expose] public section

/-!
# 4.1：端点数与 `A` 在盘上的面高（GNW/TorusFoldSetup.lean 的 `Kk_eq`、`exists_heightA`）

* `CylDisc.ha_Kk_eq`：高端点与被切开的原顶点一一对应，被切开的原顶点是 `S` 的 `N` 个顶点与弧上
  不在 `S` 上的 `a0` 个顶点，故 `Kk = N + a0`。
* `CylDisc.ha_main`：`A` 的半边加上中心点处按端点类型定向的边是闭链（`CD.lkA A`），它的面高取负号
  就是所求的 `f`：`f (face (inl (α z))) = f (face (inl z)) + flow A z`，盘边段值 `c0 + stripVal`，
  `IsLip`，盘内半边属于 `A` 的像当且仅当两侧值不同；`A` 的像是平行配对的接线（度数逐点数出；
  连通用 `f` 的层；没有多余的圈要求 `A` 的每个圈都碰到被切开的顶点）。
* `CylDisc.ha_meet_of_cyc`：`A` 的各圈同类时，每个圈都经过 `S` 的某个顶点（交数公式）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-! ## 端点数 -/

/-- 被切开的原顶点有一个高端点。 -/
lemma ha_exists_high (d : D) (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ M.vert (CD.c (-j)) = M.vert d := by
  obtain ⟨d', hd'v, hd'H⟩ := CD.high_ex d hd
  have hs' : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
  obtain ⟨j, hj⟩ := CD.split d' hs'
  refine ⟨j, ?_, (CA.vert_eq_of_disc_vert_eq hj).symm.trans hd'v⟩
  by_contra hjK
  push Not at hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h1 | h1
  · exact (CD.mixed j (Or.inl ⟨hjK, h1⟩) d' hj).1 hd'H
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h2 | h2
  · exact CylArc.lk_not_high_low hs' hd'H (CD.low j h1 h2 d' hj)
  · exact (CD.mixed j (Or.inr h2) d' hj).1 hd'H

/-- **端点数**：`Kk = N + a0`。 -/
theorem ha_Kk_eq (hS : S.IsSimple) :
    CD.Kk = n + 1 + (Finset.univ.filter fun k : Fin (CA.m + 1) =>
      ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card := by
  classical
  have hKle : CD.Kk ≤ CD.m' + 1 := by have := CD.hn; omega
  let g : Fin CD.Kk → M.Vertex := fun i =>
    M.vert (CD.c (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1))))
  have hginj : Injective g := by
    intro i i' h
    have h1 := CD.high_all ⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ i.isLt
      (CD.c (-(⟨i'.val, lt_of_lt_of_le i'.isLt hKle⟩ : Fin (CD.m' + 1)))) h.symm
      (CD.high ⟨i'.val, lt_of_lt_of_le i'.isLt hKle⟩ i'.isLt _ rfl)
    have h2 := neg_injective (CD.hcv h1)
    exact Fin.ext (congrArg Fin.val h2).symm
  set U := Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i
    with hUdef
  have hU : (U.image fun k => M.vert (CA.arc.inC k)).card = U.card := by
    apply Finset.card_image_of_injOn
    intro k hk k' hk' h
    have hk1 : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    have hc : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
      (VFCurve.cut_vert_eq_iff_of_not hk1 _).2 h
    exact CA.simple.1 hc
  have hdisj : Disjoint (Finset.univ.image S.vertex) (U.image fun k => M.vert (CA.arc.inC k)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 hv'
    exact (Finset.mem_filter.1 hk).2 i hki
  have heq : Finset.univ.image g =
      Finset.univ.image S.vertex ∪ U.image fun k => M.vert (CA.arc.inC k) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases CD.term_split (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1))) with
        ⟨i0, hi0⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨i0, hi0.symm⟩
      · have hv : M.vert (CD.c (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1)))) =
            M.vert (CA.arc.inC k) :=
          VFCurve.vert_eq_of_cut_vert_eq (S := S)
            (show S.cut.vert _ = S.cut.vert (CA.arc.inC k) from hk)
        by_cases hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i
        · exact Or.inr ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS⟩, hv.symm⟩
        · push Not at hkS
          obtain ⟨i0, hi0⟩ := hkS
          exact Or.inl ⟨i0, (hv.trans hi0).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨j, hj, hjv⟩ := CD.ha_exists_high (S.inC i) (Or.inl ⟨i, rfl⟩)
        exact ⟨⟨j.val, hj⟩, hjv⟩
      · obtain ⟨j, hj, hjv⟩ := CD.ha_exists_high (CA.arc.inC k) (Or.inr ⟨k, rfl⟩)
        exact ⟨⟨j.val, hj⟩, hjv⟩
  have h1 := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hS.1, Finset.card_univ,
    Fintype.card_fin, hU] at h1
  exact h1

/-! ## `A` 在盘中的像 -/

/-- `A` 在盘中的像（两个方向），与 `CylDisc.AK` 相同。 -/
def haAK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩

lemma mem_haAK_inl {A : Finset D} {z : D} : Sum.inl z ∈ CD.haAK A ↔ z ∈ A ∨ M.α z ∈ A := by
  simp only [haAK, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk, Sum.inl.injEq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hw | ⟨a, ha, rfl⟩
    · exact Or.inl hw
    · right; rw [M.α_α']; exact ha
  · rintro (h | h)
    · exact ⟨z, Or.inl h, rfl⟩
    · exact ⟨z, Or.inr ⟨M.α z, h, M.α_α' z⟩, rfl⟩

lemma exists_inl_of_mem_haAK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)}
    (hx : x ∈ CD.haAK A) : ∃ z, x = Sum.inl z := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
  exact ⟨z, rfl⟩

end CylDisc

namespace CylArc

variable (CA : CylArc S)

/-- 盘顶点 `vert (inl d0)` 处 `A` 的出边。 -/
def haOut (A : Finset D) (d0 : D) : Finset D := A.filter fun z => CA.disc.vert z = CA.disc.vert d0

/-- 盘顶点 `vert (inl d0)` 处 `A` 的入边。 -/
def haIn (A : Finset D) (d0 : D) : Finset D :=
  A.filter fun e => CA.disc.vert (M.α e) = CA.disc.vert d0

variable {CA}

/-- 没被切开的顶点处：出入各至多一条且相等。 -/
lemma ha_cnt_not_split {A : Finset D} (hA : M.IsFamily A) {d0 : D} (h0 : ¬ CA.Split d0) :
    (CA.haOut A d0).card = (CA.haIn A d0).card ∧ (CA.haOut A d0).card ≤ 1 := by
  have e1 : CA.haOut A d0 = A.filter fun z => M.vert z = M.vert d0 := by
    unfold haOut
    exact Finset.filter_congr fun z _ => CylArc.lk_disc_vert_iff_of_not_split h0 z
  have e2 : CA.haIn A d0 = A.filter fun e => M.head e = M.vert d0 := by
    unfold haIn
    exact Finset.filter_congr fun e _ => CylArc.lk_disc_vert_iff_of_not_split h0 (M.α e)
  rw [e1, e2]
  exact ⟨(hA.in_eq_out _).symm, hA.out_le _⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- `A` 的像在盘顶点 `vert (inl d0)` 处的度：出边数加入边数。 -/
lemma ha_deg {A : Finset D} (hA : M.IsFamily A) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).card + (CA.haIn A d0).card := by
  classical
  have e : (CD.haAK A).filter (fun x => (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (CA.haIn A d0).image (fun e => Sum.inl (M.α e)) := by
    ext x
    rcases x with z | p
    · rw [Finset.mem_filter, mem_haAK_inl, lk_vert_inl, Finset.mem_union, Finset.mem_map,
        Finset.mem_image]
      simp only [CylArc.haOut, CylArc.haIn, Finset.mem_filter, Function.Embedding.coeFn_mk, Sum.inl.injEq]
      constructor
      · rintro ⟨hz | hz, hv⟩
        · exact Or.inl ⟨z, ⟨hz, hv⟩, rfl⟩
        · refine Or.inr ⟨M.α z, ⟨hz, ?_⟩, M.α_α' z⟩
          rw [M.α_α']; exact hv
      · rintro (⟨w, ⟨hw, hv⟩, rfl⟩ | ⟨w, ⟨hw, hv⟩, rfl⟩)
        · exact ⟨Or.inl hw, hv⟩
        · refine ⟨Or.inr ?_, hv⟩
          rw [M.α_α']; exact hw
    · rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_image]
      simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false,
        iff_false, not_and]
      intro hx
      obtain ⟨z, hz⟩ := CD.exists_inl_of_mem_haAK hx
      cases hz
  have hdisj : Disjoint ((CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((CA.haIn A d0).image
        (fun e => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool)))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 hx'
    simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at hwz
    subst hwz
    exact hA.α_not_mem w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hz).1
  have hinj : Injective (fun e : D => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool))) :=
    fun a b h => M.α.injective (Sum.inl_injective h)
  show ((CD.haAK A).filter _).card = _
  rw [e, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_image_of_injective _ hinj]

/-- 端点处：高、低端点出入合计一条，略过点处没有。 -/
lemma ha_cnt_term {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d0 : D}
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j))) :
    (CA.haOut A d0).card + (CA.haIn A d0).card = if CD.pairing.π j = j then 0 else 1 := by
  classical
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  have h0 : CA.Split d0 := CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))
  have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
  have hfix := CD.pairing_fix_iff' j
  have hjlt := j.isLt
  have hn := CD.hn
  rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
  · -- 高端点
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
      (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
    have hout : CA.haOut A d0 = {d1} := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, hzv⟩
        exact hA.out_unique hzA hd1A ((CA.vert_eq_of_disc_vert_eq hzv).trans hd1v.symm)
      · rintro rfl
        exact ⟨hd1A, hd1⟩
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      have hh := CD.high j hjH (M.α e) (hev.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hev.symm h0) hh (hLo heA)
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
  · -- 略过点 `Kk`
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inl ⟨hjH, hjM⟩)
    rw [hout, hin, if_pos hf]
    simp
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
  · -- 低端点
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
    have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
      (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      have hl := CD.low j hjM hjL z (hzv.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hzv.symm h0) (hHi hzA) hl
    have hin : CA.haIn A d0 = {e1} := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heA, hev⟩
        exact hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)
      · rintro rfl
        exact ⟨he1A, he1⟩
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  · -- 略过点 `2 Kk + e1`
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inr hjL) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inr hjL)
    rw [hout, hin, if_pos hf]
    simp

lemma ha_two_cases {α : Type*} {x y a b k : α} (hab : a ≠ b) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hk : k = x ∨ k = y) : k = a ∨ k = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all

lemma ha_svNat_eq {K e1 : ℕ} (he1 : e1 ≤ 1) (j : ℕ) : (svNat K e1 j : ℤ) = stripVal K e1 j := by
  unfold svNat stripVal
  split_ifs <;> omega

/-! ## 面高 -/

/-- **`A` 在盘上的面高**（`A` 的每个圈都碰到被切开的顶点时）。 -/
theorem ha_main {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hmeet : ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w)) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.haAK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.haAK A) := by
  classical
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
  have ht : ∀ i : Fin (CD.K hMs hZ).n, (CD.K hMs hZ).t i =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
    intro i
    show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
    rw [htD, head, addApex_α_inr, Bool.not_true]
    exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
  -- 中心点处：相邻两段盘边的面高之差是端点处的跳
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.val_cast, hStep]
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
  -- 配对：同层的两个端点
  have hP : ∀ i, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    refine ⟨β - u, (hstr _ _).2 ?_, (hstr _ _).2 ?_⟩
    · rw [sub_sub_cancel]; exact hu1
    · rw [sub_sub_cancel]; exact hu2
  -- `A` 的半边两侧的面高
  have hflowA : ∀ z : D,
      (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) (Sum.inl z) = M.flow A z := by
    intro z
    show ind (CD.lkA A) (Sum.inl z) - ind (CD.lkA A) (Sum.inl (M.α z)) =
      (if z ∈ A then 1 else 0) - (if M.α z ∈ A then 1 else 0)
    simp only [CMap.ind, mem_lkA_inl]
  have hfz : ∀ z : D, -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z := by
    intro z
    have h := hb (Sum.inl z)
    rw [hflowA] at h
    have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
    rw [hα] at h
    linarith
  have hvω : ∀ z : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl z) ≠ (CD.K hMs hZ).ω :=
    fun z h => CD.lk_vert_inr_true 0 z h.symm
  have hkey : ∀ u t : ℤ, (u ≠ u + t ↔ t ≠ 0) := by
    intro u t
    constructor
    · intro h h'; apply h; omega
    · intro h h'; apply h; omega
  have hFf : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
      (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
      (x ∈ CD.haAK A ↔ -b ((CA.disc.addApex CD.m' CD.c).face x) ≠
        -b ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x))) := by
    intro x hx1 hx2
    rcases x with z | ⟨i, _ | _⟩
    · rw [mem_haAK_inl]
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, hfz z, hkey]
      have hnb : ¬ (z ∈ A ∧ M.α z ∈ A) := fun h => hA.α_not_mem z h.1 h.2
      unfold CMap.flow
      by_cases h1 : z ∈ A <;> by_cases h2 : M.α z ∈ A <;> simp [h1, h2] at hnb ⊢
    · exact absurd (CA.disc.addApex_head_inr_false i) hx2
    · exact absurd (CA.disc.addApex_vert_inr_true i) hx1
  -- 沿 `A` 走到端点
  have hterm : ∀ u : D, CA.Split u → ∃ i : Fin (CD.K hMs hZ).n,
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl u) = (CD.K hMs hZ).t i := by
    intro u hu
    obtain ⟨j, hj⟩ := CD.split u hu
    refine ⟨Fin.cast hKn.symm j, ?_⟩
    rw [ht]
    exact (CD.lk_vert_inl _ _).2 hj
  have hreach : ∀ w ∈ A, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i) := by
    intro w hw
    obtain ⟨t0, ht0⟩ := hmeet w hw
    have key : ∀ s : ℕ, (∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i)) ∨
        (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl ((M.famNext A)^[s] w))) := by
      intro s
      induction s with
      | zero => exact Or.inr Relation.ReflTransGen.refl
      | succ s ih =>
        rcases ih with h | h
        · exact Or.inl h
        · have huA : (M.famNext A)^[s] w ∈ A := hA.famNext_iterate_mem hw s
          have hstep : (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl (M.α ((M.famNext A)^[s] w)))) :=
            h.tail ⟨Sum.inl ((M.famNext A)^[s] w), (CD.mem_haAK_inl).2 (Or.inl huA), rfl, rfl⟩
          by_cases hsp : CA.Split (M.α ((M.famNext A)^[s] w))
          · obtain ⟨i, hi⟩ := hterm _ hsp
            exact Or.inl ⟨i, hi ▸ hstep⟩
          · right
            rw [Function.iterate_succ_apply']
            have hv : M.vert (M.α ((M.famNext A)^[s] w)) =
                M.vert (M.famNext A ((M.famNext A)^[s] w)) := (hA.vert_famNext huA).symm
            have hd := CA.disc_vert_eq_of_not_split hsp hv
            rw [← (CD.lk_vert_inl _ _).2 hd]
            exact hstep
    rcases key t0 with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hterm _ ht0
      exact ⟨i, hi ▸ h⟩
  -- 度数
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) = 0 := by
    show ((CD.haAK A).filter _).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
    exact fun h => CD.lk_vert_inr_true 0 z h.symm
  refine ⟨fun F => -b F, -β, ?_, hfz, ?_, hFf, ?_⟩
  · -- Lipschitz
    intro c c' hcc hcω
    have := hLip c c' hcc hcω
    show |-b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
      -b ((CA.disc.addApex CD.m' CD.c).cornerFace c')| ≤ 1
    rw [show -b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
        -b ((CA.disc.addApex CD.m' CD.c).cornerFace c') =
        -(b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
          b ((CA.disc.addApex CD.m' CD.c).cornerFace c')) by ring, abs_neg]
    exact this
  · -- 盘边段的值
    intro j
    show -b ((CD.K hMs hZ).gap j) = _
    rw [hval' j, ha_svNat_eq CD.he1]
    ring
  · -- 接线
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, mem_haAK_inl, M.α_α']
      rcases (CD.mem_haAK_inl).1 hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      exact hvω z
    · intro v
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · obtain ⟨j, hj⟩ := CD.split d0 h0
          rw [CD.ha_cnt_term hτ hA hSN hpos hj]
          split_ifs <;> omega
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      rw [ht i, CD.ha_deg hA, CD.ha_cnt_term hτ hA hSN hpos (j := Fin.cast hKn i) rfl]
      rfl
    · intro v hv
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · exfalso
          obtain ⟨i, hi⟩ := hterm d0 h0
          exact hv i hi
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      by_cases hπ : CD.pairing.π i = i
      · rw [hπ]; exact Relation.ReflTransGen.refl
      · obtain ⟨t, hi, hπi⟩ := hP i hπ
        have honly : ∀ k, (CD.K hMs hZ).Straddles b t k → k = i ∨ k = CD.pairing.π i := by
          intro k hk
          rcases hcount t with h0 | h2
          · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
          · obtain ⟨x, y, -, hs⟩ := Finset.card_eq_two.1 h2
            have mem : ∀ z, (CD.K hMs hZ).Straddles b t z → z = x ∨ z = y := by
              intro z hz
              have hz' : z ∈ Finset.univ.filter ((CD.K hMs hZ).Straddles b t) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
              rw [hs] at hz'
              simpa using hz'
            exact ha_two_cases (Ne.symm hπ) (mem _ hi) (mem _ hπi) (mem _ hk)
        have hR := (CD.K hMs hZ).layer_fReach hLip (Ne.symm hπ) hi hπi honly
        refine (CA.disc.addApex CD.m' CD.c).fReach_mono ?_ hR
        intro x hx
        obtain ⟨h1, h2, h3⟩ := (CD.K hMs hZ).mem_layer.1 hx
        refine (hFf x h1 h2).2 ?_
        unfold Disc.IsStep at h3
        intro h
        omega
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      rcases (CD.mem_haAK_inl).1 hx with hz | hz
      · exact hreach z hz
      · obtain ⟨i, hi⟩ := hreach (M.α z) hz
        exact ⟨i, Relation.ReflTransGen.head ⟨Sum.inl z, hx, rfl, rfl⟩ hi⟩

end CylDisc

/-! ## 各圈同类时每个圈都碰到 `S` -/

namespace CylDisc

/-- `A` 的各圈同类时，每个圈都经过 `S` 的某个顶点，从而碰到被切开的顶点。 -/
theorem ha_meet_of_cyc {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (CA : CylArc S) :
    ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w) := by
  classical
  intro w hw
  have hCm : M.famCycle A w ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨w, hw, rfl⟩
  obtain ⟨hCcyc, -⟩ := hA.mem_famCycles hCm
  have hCf : M.IsFamily (M.famCycle A w) := hCcyc.isFamily
  suffices h : ∃ e ∈ M.famCycle A w, ∃ i, M.vert e = S.vertex i by
    obtain ⟨e, he, i, hi⟩ := h
    obtain ⟨-, t, ht⟩ := IsFamily.mem_famCycle.1 he
    exact ⟨t, Or.inl ⟨i, by rw [ht]; exact hi⟩⟩
  by_contra hno
  push Not at hno
  have hcr := hτ.1 n S (M.famCycle A w) hCf.balanced
  unfold VFCurve.crossing at hcr
  have hz : ∀ i, ∀ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 := by
    intro i d hd
    have hdv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
    have h1 : d ∉ M.famCycle A w := fun h => hno d h i hdv
    have h2 : M.α d ∉ M.famCycle A w := by
      intro h
      have hin := hCf.in_eq_out (S.vertex i)
      have hpos : 0 < ((M.famCycle A w).filter fun x => M.head x = S.vertex i).card := by
        refine Finset.card_pos.2 ⟨M.α d, Finset.mem_filter.2 ⟨h, ?_⟩⟩
        show M.vert (M.α (M.α d)) = S.vertex i
        rw [M.α_α']; exact hdv
      have hzero : ((M.famCycle A w).filter fun x => M.vert x = S.vertex i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; exact hno x hx i
      omega
    unfold CMap.flow
    rw [if_neg h1, if_neg h2, sub_zero]
  have hsum0 : ∑ i, ∑ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d hd => hz i d hd
  rw [hsum0, hcyc _ hCm] at hcr
  have hclsA : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hk : det (τ.cls A) (τ.curveCls S) =
      ((M.famCycles A).card : ℤ) * det a (τ.curveCls S) := by
    rw [hclsA]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hk, ← hcr, mul_zero] at hSN
  omega

end CylDisc

end GNW.CMap

