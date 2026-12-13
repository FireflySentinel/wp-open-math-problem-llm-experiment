module

public import GNW.TorusCylDisc
public import GNW.TorusCylBasic
public import GNW.DiscLemma2Defs

@[expose] public section

/-!
# 盘边上端点的次序（PROOF.md (3) 的编号；4.1 要用）

`CD : CylDisc CA` 的端点 `t j` 取在被切开的原顶点各份的切口角 `CD.c (-j)` 上。下面的 `CylDisc.order`
陈述 4.1 要用的次序事实（属于 `exists_cylDisc` 的构造，待定由谁出）：

* (E1) 每个 `c j` 是 `S.inC i`、`S.outC i`、`CA.arc.inC k`、`CA.arc.outC k` 之一；
* (E2) 这些角都是某个 `c j`；
* (E3) 真区：记 `N = n + 1`，`Kk − N < i ≤ N` 时 `p_i = t (i-1)` 的原顶点是 `S` 的第 `r₀ + i` 个顶点，
  `q_i = t (2Kk+e1-i)` 的原顶点是第 `r₁ + i` 个顶点（下标模 `N`），即 PROOF.md 的 `L_i`、`R_i`；
* (E3') 弧从 `hIn` 出发（`bL = hIn`）时，真区里 `p_i`、`q_i` 的切口角就是 `S.outC (r₀ + i)`、`S.inC (r₁ + i)`
  （弧从 `hOut` 出发且弧端落在 `S` 上时，真区两端各有一份的切口角是弧的角，所以只在这个方向断言）。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- `A` 在盘中的像（两个方向）。 -/
def AK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩

/-- 段内改成折返的配对（`stripFoldNat`），在 `Fin (m' + 1)` 上。 -/
def foldPairing (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) : Pairing (CD.m' + 1) where
  π j := ⟨stripFoldNat CD.Kk CD.e1 s e j, by
    have h := stripFoldNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)
    have := CD.hn; omega⟩
  invol j := by
    apply Fin.ext
    exact stripFoldNat_stripFoldNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)


/-! ### `Fin (n+1)` 上的小算术 -/

section FinArith

open Fin.NatCast

lemma fo_mk_mod {n a : ℕ} (h : a % (n + 1) < n + 1) :
    (⟨a % (n + 1), h⟩ : Fin (n + 1)) = (a : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast]

lemma fo_cast_add_mul {n A k : ℕ} : ((A + (n + 1) * k : ℕ) : Fin (n + 1)) = (A : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mul_mod_self_left]

lemma fo_sub {n : ℕ} (p : Fin (n + 1)) {t : ℕ} (ht : t ≤ n) :
    p - (t : Fin (n + 1)) = ((p.val + (n + 1 - t) : ℕ) : Fin (n + 1)) := by
  apply Fin.ext
  rw [Fin.val_natCast, Fin.sub_def]
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show t < n + 1 by omega)]
  rw [Nat.add_comm]

lemma fo_add {n : ℕ} (p : Fin (n + 1)) (t : ℕ) :
    p + 1 + (t : Fin (n + 1)) = ((p.val + 1 + t : ℕ) : Fin (n + 1)) := by
  push_cast; simp

end FinArith

/-- 弧的两端不会同时在 `S` 上而弧只有一个顶点。 -/
lemma fo_eS_eE (hS : S.IsSimple) (CA : CylArc S) : CA.eS + CA.eE ≤ CA.m + 1 := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  by_cases hm : CA.m = 0
  · by_contra hcon
    have heS : CA.eS = 1 := by omega
    have heE : CA.eE = 1 := by omega
    obtain ⟨i, hi⟩ := CA.exists_of_eS_eq_one heS
    obtain ⟨i', hi'⟩ := CA.exists_of_eE_eq_one heE
    have hlast : Fin.last CA.m = 0 := by apply Fin.ext; simp [hm]
    rw [hlast] at hi'
    have hZ : S.cut.vert (CA.arc.inC 0) = S.cut.vert (CA.arc.outC 0) :=
      (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex 0)
    have hne := CA.arc.ne 0
    have hM := VFCurve.vert_eq_of_cut_vert_eq hZ
    have hvo : ∀ j, M.vert (S.outC j) = S.vertex j := fun j => VFCurve.vert_outC S j
    have hvi : ∀ j, M.vert (S.inC j) = S.vertex j := fun j => rfl
    rcases hi with hi | hi <;> rcases hi' with hi' | hi' <;> rw [hi, hi'] at hM hZ hne
    · rw [hvi, hvi] at hM
      have := hS.1 hM; subst this; exact hne rfl
    · rw [hvi, hvo] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ
    · rw [hvo, hvi] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ.symm
    · rw [hvo, hvo] at hM
      have := hS.1 hM; subst this; exact hne rfl
  · omega

/-- **盘边端点的次序**。 -/
theorem order (hS : S.IsSimple) :
    (∀ j, (∃ i, CD.c j = S.inC i ∨ CD.c j = S.outC i) ∨
      ∃ k, CD.c j = CA.arc.inC k ∨ CD.c j = CA.arc.outC k) ∧
    (∀ k, (∃ j, CD.c j = CA.arc.inC k) ∧ ∃ j, CD.c j = CA.arc.outC k) ∧
    (∀ i, (∃ j, CD.c j = S.inC i) ∧ ∃ j, CD.c j = S.outC i) ∧
    (∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1) (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1),
      CD.Kk < n + 1 + i → i ≤ n + 1 →
      M.vert (CD.c (-⟨i - 1, hi⟩)) = S.vertex ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      M.vert (CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩)) =
        S.vertex ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) ∧
    (CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) = S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := by
  classical
  obtain ⟨hNd, hLS, hRE, heS1, heE1, hKkA⟩ := CA.arith
  have hNeq := CA.N_eq
  have hm1 := fo_eS_eE hS CA
  have hN2 := CA.two_le_N
  have hN := CD.hN
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val := CD.c_eq
  have hc' : ∀ j : Fin (CD.m' + 1), CD.c j = CA.ee (-j).val := fun j => by rw [← hc, neg_neg]
  have hee : ∀ j, CA.ee j = CA.w ((CA.r0 + j) % CA.N) := fun j => rfl
  have hvo : ∀ x, M.vert (S.outC x) = S.vertex x := fun x => VFCurve.vert_outC S x
  have hvi : ∀ x, M.vert (S.inC x) = S.vertex x := fun x => rfl
  have harcv : ∀ k, M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) := fun k =>
    (VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))).symm
  -- 以 `w` 中的位置取到切口角
  have hgetj : ∀ x, CA.IsCutC x → ∃ j, CD.c j = x := by
    intro x hx
    obtain ⟨s, hs, hws⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨-⟨j, by omega⟩, ?_⟩
    rw [hc ⟨j, by omega⟩, hee, hjs, hws]
  -- 由 `bL = hIn` 得到的切口角形式
  have hE3' : CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) =
        S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro hbL
    have hoL : CA.oL = false := CA.oL_eq_of_bL hS (hbL.trans VFCurve.hole_false_eq_hIn.symm)
    have hr0 := CA.r0_false hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 1) := ⟨_, rfl⟩
    have hPge : CA.m + 1 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pR.val + CA.eS + P - (CA.m + 1), CA.pL.val + CA.eS, ?_⟩
    intro i hi hi' hlo hhi
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee, CA.pos_false_lt hoL (by omega)]
      by_cases hpos : CA.eS + (i - 1) ≤ CA.m
      · have heE : CA.eE = 1 := by omega
        have hk : CA.eS + (i - 1) = (Fin.last CA.m).val := by simp; omega
        rw [CA.w_outC_fin hk, CA.outC_last_eq_holeC hS heE, hoL]
        show S.outC (CA.pR - ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i = CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) := by
          rw [← hP]; omega
        rw [e]
        have e2 : CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) =
            CA.pR.val + (n + 1 - 0) + (n + 1) * CA.m := by
          rw [Nat.mul_succ]; omega
        rw [e2, fo_cast_add_mul]
      · have h2 : CA.eS + (i - 1) ≤ CA.m + CA.lenR := by omega
        rw [CA.w_holeR (by omega) h2 rfl, hoL]
        show S.outC (CA.pR - ((CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i =
            CA.pR.val + (n + 1 - (CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE)) + (n + 1) * (CA.m + 1) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_false_lt hoL (by omega)]
      by_cases hL : i ≤ CA.lenL
      · rw [CA.w_holeL (by omega) rfl, hoL]
        show S.inC (CA.pL + 1 + ((CA.N - 1 - (CA.eS + (2 * CA.Kk + CA.eE - i)) + CA.eS : ℕ) :
          Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (CA.eS + (2 * CA.Kk + CA.eE - i)) = (0 : Fin (CA.m + 1)).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, CA.inC_zero_eq_holeC hS heS, hoL]
        show S.inC (CA.pL + 1 + ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pL.val + CA.eS + i = CA.pL.val + 1 + 0 + (n + 1) * 1 := by omega
        rw [e, fo_cast_add_mul]
  refine ⟨fun j => ?_, fun k => ⟨hgetj _ (Or.inr ⟨k, Or.inl rfl⟩), hgetj _ (Or.inr ⟨k, Or.inr rfl⟩)⟩,
    fun i => ⟨hgetj _ (Or.inl ⟨i, Or.inl rfl⟩), hgetj _ (Or.inl ⟨i, Or.inr rfl⟩)⟩, ?_, hE3'⟩
  · rw [hc' j, hee]
    exact CA.w_isCut hS (Nat.mod_lt _ (by omega))
  -- (E3)：原顶点
  cases hoL : CA.oL with
  | false =>
    have hbL : CA.bL = S.hIn := by
      rw [CA.bL_eq_hole hS, hoL]; rfl
    obtain ⟨r₀, r₁, h⟩ := hE3' hbL
    refine ⟨r₀, r₁, fun i hi hi' hlo hhi => ?_⟩
    obtain ⟨h1, h2⟩ := h i hi hi' hlo hhi
    rw [h1, h2, hvo, hvi]
    exact ⟨rfl, rfl⟩
  | true =>
    have hr0 := CA.r0_true hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 2) := ⟨_, rfl⟩
    have hPge : CA.m + 2 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pL.val, CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2), fun i hi hi' hlo hhi => ?_⟩
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee]
      by_cases hL : i - 1 < CA.lenL
      · rw [CA.pos_true_lt hoL hL, CA.w_holeL (by omega) rfl, hoL]
        show M.vert (S.outC (CA.pL - ((CA.N - 1 - (CA.N - CA.lenL + (i - 1)) + CA.eS : ℕ) :
          Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : i - 1 - CA.lenL = (0 : Fin (CA.m + 1)).val := by simp; omega
        rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_fin hk, harcv,
          CA.inC_zero_eq_holeC hS heS, hoL]
        show M.vert (S.outC (CA.pL - ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        congr 1
        omega
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_true_ge hoL (by omega) (by omega)]
      by_cases hR : 2 * CA.Kk + CA.eE - i - CA.lenL ≤ CA.m + CA.lenR
      · rw [CA.w_holeR (by omega) hR rfl, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE : ℕ) :
          Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + (CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE) +
              (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
      · have heE : CA.eE = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) = (Fin.last CA.m).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, ← harcv, CA.outC_last_eq_holeC hS heE, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + 0 + (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]

end CylDisc

end GNW.CMap
