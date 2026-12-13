module

public import GNW.TorusCylDisc
public import GNW.TorusLevel

@[expose] public section

/-!
# 盘里平行接线的闭链：顶点处的出入（GNW/TorusCylLink.lean 的准备）

`A` 是 `S` 的紧圈组、正向穿过截弧。在加了中心点的盘 `N = CA.disc.addApex CD.m' CD.c` 上取半边集
`CD.lkA A`：`A` 的半边，加上中心点处 `High` 端点 `j` 的 `inr (-j, true)`（中心点 → 端点）与 `Low`
端点 `j` 的 `inr (-j, false)`（端点 → 中心点）。

* `CylArc.lk_high_of_mem`、`lk_low_of_mem`：`A` 的半边整份在扇区内，反向后整份在扇区外。
* `CylDisc.lk_vertex`：每个非中心顶点 `N.vert (inl d0)` 处，`lkA` 的出边与入边各至多一条且条数相等；
  混合端点处没有。
* `CylDisc.lk_balanced`：`lkA` 在 `N` 的每个顶点处平衡（中心点处由总数相消得到）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-! ## 一般地图上的计数 -/

section General

variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)

/-- 除一个顶点外都平衡，则处处平衡。 -/
theorem balanced_of_ne (C : Finset E) (v0 : N.Vertex)
    (h : ∀ v, v ≠ v0 → (C.filter fun d => N.vert d = v).card = (C.filter fun d => N.head d = v).card) :
    N.Balanced C := by
  have e1 : C.card = ∑ v, (C.filter fun d => N.vert d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.vert x))
  have e2 : C.card = ∑ v, (C.filter fun d => N.head d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.head x))
  have s1 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.vert d = v).card) (Finset.mem_univ v0)
  have s2 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.head d = v).card) (Finset.mem_univ v0)
  have s3 : ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.vert d = v).card =
      ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.head d = v).card :=
    Finset.sum_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
  intro v
  by_cases hv : v = v0
  · subst hv
    omega
  · exact h v hv

lemma flowN_ind_cases (C : Finset E) (x : E) :
    N.flowN (ind C) x = -1 ∨ N.flowN (ind C) x = 0 ∨ N.flowN (ind C) x = 1 := by
  unfold flowN ind
  split_ifs <;> simp

lemma mem_of_flowN_ind_eq_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = 1) : x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega

lemma α_mem_of_flowN_ind_eq_neg_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = -1) :
    N.α x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega

end General

/-! ## 扇区：`A` 的半边在内，反向后在外 -/

namespace CylArc

variable {CA : CylArc S}

lemma lk_high_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hd : d ∈ A) : CA.High d :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi, fun k hk => hpos.1 k d hd hk⟩

lemma lk_low_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {e : D}
    (he : e ∈ A) : CA.Low (M.α e) :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
    fun k hk => hpos.2.1 k e he hk⟩

lemma lk_not_high_low {d : D} (hs : CA.Split d) (hh : CA.High d) (hl : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hl.1 i hi (hh.1 i hi)
  · exact hl.2 k hk (hh.2 k hk)

/-- 被切开的原顶点上有 `A` 的出边。 -/
lemma lk_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hs : CA.Split d) : ∃ d' ∈ A, M.vert d' = M.vert d := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨d', hd'A, (VFCurve.mem_sector_vert hd's).trans hi.symm⟩
  · push Not at hS0
    rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact absurd hi (hS0 i)
    have hv : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (show S.cut.vert d = S.cut.vert (CA.arc.inC k) from hk)
    obtain ⟨d', hd'A, hd'k⟩ := hpos.2.2 k (fun i h => hS0 i (hv.trans h))
    exact ⟨d', hd'A, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
      (show S.cut.vert d' = S.cut.vert (CA.arc.inC k) from hd'k)).trans hv.symm⟩

lemma lk_disc_vert_iff_of_not_split {d0 : D} (h0 : ¬ CA.Split d0) (d : D) :
    CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 :=
  ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split h0 h.symm).symm⟩

lemma lk_split_of_disc_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') (hs : CA.Split d) :
    CA.Split d' :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).1 hs

end CylArc

/-! ## 盘上的半边集 `lkA` -/

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma lk_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv

/-- 端点 `j` 的份整份在扇区内。 -/
def lkHi (j : Fin (CD.m' + 1)) : Prop := j.val < CD.Kk

/-- 端点 `j` 的份整份在扇区外。 -/
def lkLo (j : Fin (CD.m' + 1)) : Prop := CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1

instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkHi j) := by unfold lkHi; infer_instance
instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkLo j) := by unfold lkLo; infer_instance

/-- 盘上的半边集：`A` 的半边，`High` 端点处中心点 → 端点的半边，`Low` 端点处端点 → 中心点的半边。 -/
def lkP (A : Finset D) : D ⊕ (Fin (CD.m' + 1) × Bool) → Prop
  | Sum.inl d => d ∈ A
  | Sum.inr (i, true) => CD.lkHi (-i)
  | Sum.inr (i, false) => CD.lkLo (-i)

instance (A : Finset D) : DecidablePred (CD.lkP A) := by
  intro x
  rcases x with d | ⟨i, _ | _⟩ <;> unfold lkP <;> infer_instance

def lkA (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  Finset.univ.filter (CD.lkP A)

@[simp] lemma mem_lkA_inl {A : Finset D} {d : D} : Sum.inl d ∈ CD.lkA A ↔ d ∈ A := by
  simp [lkA, lkP]

@[simp] lemma mem_lkA_inr_true {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, true) ∈ CD.lkA A ↔ CD.lkHi (-i) := by
  simp [lkA, lkP]

@[simp] lemma mem_lkA_inr_false {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, false) ∈ CD.lkA A ↔ CD.lkLo (-i) := by
  simp [lkA, lkP]

lemma lk_vert_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert d = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]

lemma lk_vert_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, true)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [Ne, CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]

lemma lk_vert_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, false)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]

lemma lk_head_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert (M.α d) = CA.disc.vert d0 := by
  rw [head, addApex_α_inl]
  exact CD.lk_vert_inl _ _

lemma lk_head_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, true)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_false _ _

lemma lk_head_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, false)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_true _ _

/-- `N` 的顶点：中心点，或某个 `N.vert (inl d0)`。 -/
lemma lk_vert_cases (v : (CA.disc.addApex CD.m' CD.c).Vertex) :
    v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true)) ∨
      ∃ d0, v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  obtain ⟨x, rfl⟩ := (CA.disc.addApex CD.m' CD.c).vert_surjective v
  rcases x with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨d, rfl⟩
  · exact Or.inr ⟨CD.c i, CA.disc.addApex_vert_inr_false CD.lk_hc i⟩
  · exact Or.inl (CA.disc.addApex_vert_inr_true i)

/-- 顶点 `N.vert (inl d0)` 处 `lkA` 的出边。 -/
def lkOut (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).vert x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)

/-- 顶点 `N.vert (inl d0)` 处 `lkA` 的入边。 -/
def lkIn (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).head x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)

lemma mem_lkOut {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkOut A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkOut]

lemma mem_lkIn {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkIn A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).head x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkIn]

/-- 端点 `j` 所在的盘顶点上只有端点 `j`。 -/
lemma lk_term_iff {j : Fin (CD.m' + 1)} {d0 : D} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j)))
    (i : Fin (CD.m' + 1)) : CA.disc.vert (CD.c i) = CA.disc.vert d0 ↔ -i = j := by
  constructor
  · intro h
    have := CD.hcv (h.trans hj)
    rw [this, neg_neg]
  · rintro rfl
    rw [hj, neg_neg]

/-- **顶点处的出入**：每个非中心顶点处，`lkA` 的出边、入边各至多一条，条数相等；混合端点处没有。 -/
theorem lk_vertex {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) (d0 : D) :
    (CD.lkOut A d0).card ≤ 1 ∧ (CD.lkIn A d0).card ≤ 1 ∧
      (CD.lkOut A d0).card = (CD.lkIn A d0).card ∧
      ∀ j : Fin (CD.m' + 1), CA.disc.vert d0 = CA.disc.vert (CD.c (-j)) →
        ((CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val) →
        CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  by_cases h0 : CA.Split d0
  · obtain ⟨j, hj⟩ := CD.split d0 h0
    have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
    have hterm := CD.lk_term_iff hj
    -- `d` 在这一份上则 `d` 所在原顶点被切开
    have hsp : ∀ d, M.vert d = M.vert d0 → CA.Split d := fun d hd =>
      (CA.split_iff_of_vert_eq hd).2 h0
    rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
    · -- High 端点
      obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
      have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
        (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
      have hout : CD.lkOut A d0 = {Sum.inl d1} := by
        ext x
        rw [mem_lkOut, Finset.mem_singleton]
        rcases x with d | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_vert_inl]
          constructor
          · rintro ⟨hdA, hdv⟩
            rw [hA.out_unique hdA hd1A ((CA.vert_eq_of_disc_vert_eq hdv).trans hd1v.symm)]
          · intro h
            cases h
            exact ⟨hd1A, hd1⟩
        · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
          simp only [reduceCtorEq, iff_false, not_and]
          rintro hlo rfl
          unfold lkLo at hlo
          omega
        · simp [lk_vert_inr_true]
      have hin : CD.lkIn A d0 = {Sum.inr (-j, true)} := by
        ext x
        rw [mem_lkIn, Finset.mem_singleton]
        rcases x with e | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_head_inl]
          simp only [reduceCtorEq, iff_false, not_and]
          intro heA hev
          have hh := CD.high j hjH (M.α e) (hev.trans hj)
          exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hev)) hh (hLo heA)
        · simp [lk_head_inr_false]
        · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
          constructor
          · rintro ⟨-, rfl⟩
            simp
          · intro h
            simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
            subst h
            refine ⟨?_, by rw [neg_neg]⟩
            unfold lkHi
            rw [neg_neg]
            exact hjH
      refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
      intro j' hj' hmix
      have : -j = -j' := by
        have := CD.hcv (hj.symm.trans hj')
        exact this
      have hjj : j = j' := neg_injective this
      subst hjj
      omega
    rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
    · rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
      · -- 混合端点（略过点 `Kk`）
        have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
          constructor
          · ext x
            rw [mem_lkOut]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with d | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_vert_inl]
              intro hdA hdv
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) d (hdv.trans hj)).1 (hHi hdA)
            · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
              rintro hlo rfl
              unfold lkLo at hlo
              omega
            · intro _; exact CD.lk_vert_inr_true _ _
          · ext x
            rw [mem_lkIn]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with e | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_head_inl]
              intro heA hev
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
            · intro _; exact CD.lk_head_inr_false _ _
            · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
              rintro hhi rfl
              unfold lkHi at hhi
              omega
        refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
        intro _ _ _; exact hmix
      · -- Low 端点
        obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
        obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
        have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
          (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
        have hout : CD.lkOut A d0 = {Sum.inr (-j, false)} := by
          ext x
          rw [mem_lkOut, Finset.mem_singleton]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            simp only [reduceCtorEq, iff_false, not_and]
            intro hdA hdv
            have hl := CD.low j hjM hjL d (hdv.trans hj)
            exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hdv)) (hHi hdA) hl
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            constructor
            · rintro ⟨-, rfl⟩
              simp
            · intro h
              simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
              subst h
              refine ⟨?_, by rw [neg_neg]⟩
              unfold lkLo
              rw [neg_neg]
              exact ⟨hjM, hjL⟩
          · simp [lk_vert_inr_true]
        have hin : CD.lkIn A d0 = {Sum.inl e1} := by
          ext x
          rw [mem_lkIn, Finset.mem_singleton]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            constructor
            · rintro ⟨heA, hev⟩
              rw [hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)]
            · intro h
              cases h
              exact ⟨he1A, he1⟩
          · simp [lk_head_inr_false]
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            simp only [reduceCtorEq, iff_false, not_and]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
        refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
        intro j' hj' hmix
        have hjj : j = j' := neg_injective (CD.hcv (hj.symm.trans hj'))
        subst hjj
        omega
    · -- 混合端点（略过点 `2 Kk + e1`）
      have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
        constructor
        · ext x
          rw [mem_lkOut]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            intro hdA hdv
            exact (CD.mixed j (Or.inr hjL) d (hdv.trans hj)).1 (hHi hdA)
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            rintro hlo rfl
            unfold lkLo at hlo
            omega
          · intro _; exact CD.lk_vert_inr_true _ _
        · ext x
          rw [mem_lkIn]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            intro heA hev
            exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
          · intro _; exact CD.lk_head_inr_false _ _
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
      refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
      intro _ _ _; exact hmix
  · -- 没被切开的顶点：就是原顶点
    have hout : CD.lkOut A d0 = (A.filter fun d => M.vert d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkOut, Finset.mem_map]
      rcases x with d | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_vert_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · rw [mem_lkA_inr_false, lk_vert_inr_false]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
      · simp [lk_vert_inr_true]
    have hin : CD.lkIn A d0 = (A.filter fun d => M.head d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkIn, Finset.mem_map]
      rcases x with e | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_head_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · simp [lk_head_inr_false]
      · rw [mem_lkA_inr_true, lk_head_inr_true]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout, Finset.card_map]; exact hA.out_le _
    · rw [hin, Finset.card_map]; exact hA.in_le _
    · rw [hout, hin, Finset.card_map, Finset.card_map]; exact (hA.in_eq_out _).symm
    · intro j hj _
      exact absurd (CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))) h0

/-- `lkA` 在 `N` 的每个顶点处平衡。 -/
theorem lk_balanced {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    (CA.disc.addApex CD.m' CD.c).Balanced (CD.lkA A) := by
  refine balanced_of_ne _ _ ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) fun v hv => ?_
  rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
  · exact absurd h hv
  · exact (CD.lk_vertex hτ hA hSN hpos d0).2.2.1

end CylDisc

end GNW.CMap
