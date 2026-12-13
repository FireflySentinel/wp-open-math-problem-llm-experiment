module

public import Mathlib
public import Scholz.S5_8.Space2
public import Scholz.S5_8.Eq18
public import Scholz.S5_8.Sec52b
public import Scholz.S1.Facts

@[expose] public section

/-!
# §5.2: the vector form of (18)

"在 u_p, v_i, c, α, β, 𝟏 上另取一份有理向量空间，列入实际成立的系数绝对值不超过 R*_10 的整关系，
再将常数商去，以横线表示所得类。……所以 ᾱ, β̄, c̄ 线性无关（它们是 T 的不同正整数次幂），各 ū_p
互异，各 v̄_i 互异（间隔至少 G_*）。已证的是
  {ū_p + v̄_i : h_{pi} > 0} = {ᾱ_a + β̄_b : a ∼ b}."  (18)

The second formal space has symbols u_p, v_i (p, i ≤ r), α_a, β_b; a coordinate system C in which
𝟏 and all α_a, β_b are unit columns exists (they are distinct powers of T). The class of a symbol
modulo the constant is its coordinate vector with the 𝟏-coordinate dropped (vecS).
-/

open Finset

namespace Scholz.S58

namespace Coords

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {val : σ → ℤ} {R : ℕ} (C : Coords val R)

theorem coord_sub (x y : QV σ) (o : Option σ) : C.coord (x - y) o = C.coord x o - C.coord y o := by
  simp [coord, map_sub, sub_div]

/-- The class of a symbol modulo the relations and the constant, in coordinates. -/
noncomputable def vecS (s : Option σ) : Option σ → ℚ :=
  fun o => if o ∈ C.Bs ∧ o ≠ none then C.coord (Pi.single s 1) o else 0

/-- A unit column gives a unit vector. -/
theorem vecS_unit {s : Option σ} (hs : s ∈ C.Bs) (hsn : s ≠ none) : C.vecS s = Pi.single s 1 := by
  funext o
  unfold vecS
  split_ifs with ho
  · rw [C.coord_unit hs ho.1, Pi.single_apply]
    by_cases h : o = s
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  · rw [Pi.single_apply, if_neg]
    rintro rfl
    exact ho ⟨hs, hsn⟩

theorem small_mem {x : ZV σ} (hb : ∀ o, |x o| ≤ R) (hev : evZ val x = 0) :
    toQ x ∈ relSpace val R :=
  Submodule.subset_span ⟨x, ⟨hb, hev⟩, rfl⟩

/-- A small relation among four symbols and the constant gives an equation of classes. -/
theorem vecS_rel4 (hnone : none ∈ C.Bs) (s1 s2 s3 s4 : Option σ) (d : ℤ)
    (hb : ∀ o, |((Pi.single s1 1 + Pi.single s2 1 - Pi.single s3 1 - Pi.single s4 1 -
      d • oneZ : ZV σ)) o| ≤ R)
    (hev : evZ val (Pi.single s1 1 + Pi.single s2 1 - Pi.single s3 1 - Pi.single s4 1 -
      d • oneZ : ZV σ) = 0) :
    C.vecS s1 + C.vecS s2 = C.vecS s3 + C.vecS s4 := by
  funext o
  simp only [Pi.add_apply, vecS]
  split_ifs with ho
  · have h := C.coord_rel (small_mem hb hev) ho.1
    simp only [toQ_sub, toQ_add, toQ_smul, oneZ, toQ_single, C.coord_sub, C.coord_add,
      C.coord_smul] at h
    have hn : C.coord (Pi.single none 1) o = 0 := by
      rw [C.coord_unit hnone ho.1, if_neg (Ne.symm ho.2)]
    rw [hn] at h
    linarith
  · simp

theorem vecS_none (hnone : none ∈ C.Bs) : C.vecS none = 0 := by
  funext o
  simp only [vecS, Pi.zero_apply]
  split_ifs with ho
  · rw [C.coord_unit hnone ho.1, if_neg (Ne.symm ho.2)]
  · rfl

/-- A symbol of value 0 has class 0. -/
theorem vecS_zero {s : Option σ} (hR : 1 ≤ R) (hv : valO val s = 0) : C.vecS s = 0 := by
  funext o
  simp only [vecS, Pi.zero_apply]
  split_ifs with ho
  · have hb : ∀ o', |(Pi.single s 1 : ZV σ) o'| ≤ R := by
      intro o'
      rw [Pi.single_apply]
      split_ifs <;> simp <;> exact_mod_cast hR
    have hev : evZ val (Pi.single s 1 : ZV σ) = 0 := by
      unfold evZ
      rw [Finset.sum_eq_single s]
      · simp [hv]
      · intro o' _ ho'; simp [Pi.single_apply, ho']
      · simp
    have h := C.coord_rel (small_mem hb hev) ho.1
    rwa [toQ_single] at h
  · rfl

theorem evQ_single (s : Option σ) : evQ val (Pi.single s 1) = (valO val s : ℚ) := by
  simp only [evQ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro o _ ho; simp [Pi.single_apply, ho]
  · simp

/-- Two symbols with equal classes have values differing by at most twice the height bound. -/
theorem val_diff_of_vecS_eq (hnone : none ∈ C.Bs) {s s' : Option σ}
    (h : C.vecS s = C.vecS s') :
    |(valO val s : ℚ) - valO val s'| ≤
      2 * (((Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) : ℤ) : ℚ) := by
  set w : QV σ := Pi.single s 1 - Pi.single s' 1 with hw
  have hm := evQ_rel val R (C.sub_coord_mem w)
  rw [map_sub, map_sum] at hm
  have hsum : ∑ o ∈ C.Bs, evQ val (C.coord w o • (Pi.single o 1 : QV σ)) =
      C.coord w none := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · rw [map_smul, evQ_single]; simp [valO]
    · intro o ho hon
      have := congrFun h o
      simp only [vecS, if_pos (And.intro ho hon)] at this
      rw [map_smul, hw, C.coord_sub, this, sub_self, zero_smul]
  rw [hsum, hw, map_sub, evQ_single, evQ_single, C.coord_sub] at hm
  have e1 := C.coord_unit_abs_le s none
  have e2 := C.coord_unit_abs_le s' none
  have : (valO val s : ℚ) - valO val s' = C.coord (Pi.single s 1) none -
      C.coord (Pi.single s' 1) none := by linarith
  rw [this]
  calc |C.coord (Pi.single s 1) none - C.coord (Pi.single s' 1) none|
      ≤ |C.coord (Pi.single s 1) none| + |C.coord (Pi.single s' 1) none| := abs_sub _ _
    _ ≤ _ := by push_cast at e1 e2 ⊢; linarith

end Coords

/-- Existence of a coordinate system containing a set P of columns that carries no small
relation. -/
theorem coords_of_noRel {σ : Type*} [Fintype σ] [DecidableEq σ] (val : σ → ℤ) (R : ℕ)
    (P : Finset (Option σ))
    (hP : ∀ y : ZV σ, (∀ o, o ∉ P → y o = 0) → evZ val y = 0 →
      (∀ o, |y o| ≤ (Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ)) →
      ∀ o ∈ P, y o = 0) :
    ∃ C : Coords val R, ∀ p ∈ P, p ∈ C.Bs := by
  obtain ⟨C, hC⟩ := exists_coords val R P
  refine ⟨C, fun p hp => ?_⟩
  by_contra hpB
  obtain ⟨y, hyp, hyP, hy0, hyb⟩ := hC p hp hpB
  exact hyp (hP y hyP hy0 hyb p hp)

/-- Letters of the second formal space: α_a, β_b, and c (the unit). -/
abbrev Let2 := (PLab ⊕ LLab) ⊕ Fin 1

instance : DecidableEq Let2 := instDecidableEqSum
instance : Fintype Let2 := instFintypeSum _ _

/-- Symbols of the second formal space: u_p, v_i (p, i ≤ r), α_a, β_b, c. -/
abbrev Sym2 (r : ℕ) := (Fin (r + 1) ⊕ Fin (r + 1)) ⊕ Let2

instance (r : ℕ) : DecidableEq (Sym2 r) := instDecidableEqSum
instance (r : ℕ) : Fintype (Sym2 r) := instFintypeSum _ _

/-- Values of the letters. -/
def valL : Let2 → ℤ :=
  Sum.elim (Sum.elim (fun a => (alpha a : ℤ)) (fun b => (beta b : ℤ))) (fun _ => (c : ℤ))

/-- Their actual values; v_i = u_r - u_i. -/
def val2 (r : ℕ) (U : ℕ → ℕ) : Sym2 r → ℤ :=
  Sum.elim (Sum.elim (fun p => (U p : ℤ)) (fun i => (U r : ℤ) - U i)) valL

/-- The columns 𝟏, α_a, β_b, c. -/
def P2 (r : ℕ) : Finset (Option (Sym2 r)) :=
  insert none ((Finset.univ : Finset Let2).image (fun s => some (Sum.inr s)))

/-- The height bound of the second space. -/
def Qb (r R : ℕ) : ℤ :=
  (Fintype.card (Option (Sym2 r))).factorial * entBound R ^ Fintype.card (Option (Sym2 r))

theorem one_le_Qb (r R : ℕ) : 1 ≤ Qb r R := by
  unfold Qb
  have h1 : (1:ℤ) ≤ (Fintype.card (Option (Sym2 r))).factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (1:ℤ) ≤ entBound R ^ Fintype.card (Option (Sym2 r)) :=
    one_le_pow₀ (le_max_right _ _)
  nlinarith

/-- No small relation among 𝟏, α_a, β_b, c (distinct powers of T). -/
theorem noRel2 (r : ℕ) (U : ℕ → ℕ) (Q : ℤ) (hQ : 1 ≤ Q)
    (hT : Q * (((2 * m + 1 : ℕ) : ℤ) + 1) < (T : ℤ))
    (y : ZV (Sym2 r)) (hsupp : ∀ o, o ∉ P2 r → y o = 0) (hev : evZ (val2 r U) y = 0)
    (hb : ∀ o, |y o| ≤ Q) : ∀ o ∈ P2 r, y o = 0 := by
  classical
  set e : Let2 → ℕ := Sum.elim (Sum.elim pIdx (fun b => m + lIdx b)) (fun _ => 2 * m + 1) with he
  have hval : ∀ s : Let2, val2 r U (Sum.inr s) = (T : ℤ) ^ e s := by
    rintro ((a | b) | u) <;> simp [val2, valL, he, alpha, beta, c]
  have hzero : ∀ x : Fin (r + 1) ⊕ Fin (r + 1), y (some (Sum.inl x)) = 0 := by
    intro x
    apply hsupp
    simp [P2]
  have hevf : evZ (val2 r U) y = y none + ∑ s : Let2, y (some (Sum.inr s)) * (T : ℤ) ^ e s := by
    unfold evZ
    rw [Fintype.sum_option]
    simp only [valO, Option.elim, mul_one]
    congr 1
    conv_lhs => rw [Fintype.sum_sum_type]
    simp only [hzero, zero_mul, Finset.sum_const_zero, zero_add, hval]
  have hev' : y none + ∑ s : Let2, y (some (Sum.inr s)) * (T : ℤ) ^ e s = 0 := by
    rw [← hevf, hev]
  have hrel := no_rel_powers (Finset.univ : Finset Let2) e (2 * m + 1) (T : ℤ) Q hQ hT
    (by
      rintro ((a | b) | u) _
      · simp only [he, Sum.elim_inl]
        exact ⟨one_le_pIdx a, by have := pIdx_le a; omega⟩
      · simp only [he, Sum.elim_inl, Sum.elim_inr]
        exact ⟨by have := one_le_lIdx b; omega, by have := lIdx_le b; omega⟩
      · simp only [he, Sum.elim_inr]; omega)
    (by
      rintro ((a | b) | u) _ ((a' | b') | u') _ h <;>
        simp only [he, Sum.elim_inl, Sum.elim_inr] at h
      · rw [pIdx_injective h]
      · have := pIdx_le a; have := one_le_lIdx b'; omega
      · have := pIdx_le a; omega
      · have := pIdx_le a'; have := one_le_lIdx b; omega
      · have := lIdx_injective (show lIdx b = lIdx b' by omega)
        rw [this]
      · have := lIdx_le b; omega
      · have := pIdx_le a'; omega
      · have := lIdx_le b'; omega
      · rw [Fin.fin_one_eq_zero u, Fin.fin_one_eq_zero u'])
    (y none) (fun s => y (some (Sum.inr s))) (hb none) (fun s _ => hb _) hev'
  intro o ho
  simp only [P2, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ho
  rcases ho with rfl | ⟨s, rfl⟩
  · exact hrel.1
  · exact hrel.2 s (Finset.mem_univ _)

/-- A coordinate system of the second space with 𝟏, α_a, β_b among the unit columns. -/
theorem exists_coords2 (r : ℕ) (U : ℕ → ℕ) (R : ℕ)
    (hT : Qb r R * (((2 * m + 1 : ℕ) : ℤ) + 1) < (T : ℤ)) :
    ∃ C : Coords (val2 r U) R, ∀ p ∈ P2 r, p ∈ C.Bs :=
  coords_of_noRel _ R (P2 r) (fun y hs hev hb =>
    noRel2 r U (Qb r R) (one_le_Qb r R) hT y hs hev hb)

theorem evZ_single {σ : Type*} [Fintype σ] [DecidableEq σ] (val : σ → ℤ) (s : Option σ) :
    evZ val (Pi.single s 1 : ZV σ) = valO val s := by
  unfold evZ
  rw [Finset.sum_eq_single s]
  · simp
  · intro o _ ho; simp [Pi.single_apply, ho]
  · simp

theorem abs_rel4_le {σ : Type*} [DecidableEq σ] (s1 s2 s3 s4 : Option σ) (d : ℤ) (R : ℕ)
    (hd : |d| + 4 ≤ R) (o : Option σ) :
    |((Pi.single s1 1 + Pi.single s2 1 - Pi.single s3 1 - Pi.single s4 1 - d • oneZ : ZV σ)) o|
      ≤ R := by
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, oneZ]
  have h01 : ∀ s : Option σ, (Pi.single s (1:ℤ) : ZV σ) o = 0 ∨ (Pi.single s (1:ℤ) : ZV σ) o = 1 := by
    intro s; rw [Pi.single_apply]; split_ifs <;> simp
  have hd' := abs_le.mp (show |d| ≤ |d| from le_rfl)
  rw [abs_le]
  rcases h01 s1 with h1 | h1 <;> rcases h01 s2 with h2 | h2 <;> rcases h01 s3 with h3 | h3 <;>
    rcases h01 s4 with h4 | h4 <;> rcases h01 none with h5 | h5 <;>
    simp only [h1, h2, h3, h4, h5] <;> constructor <;> push_cast <;> linarith [hd'.1, hd'.2]

/-- The pairs (p, i) with h_{pi} > 0. -/
def Hset (X : ExpData) (r : ℕ) : Finset (ℕ × ℕ) :=
  ((range (r + 1)) ×ˢ (range (r + 1))).filter (fun e => e.1 < e.2 ∧ 0 < X.h e.1 e.2)

theorem mem_Hset {X : ExpData} {r : ℕ} {e : ℕ × ℕ} :
    e ∈ Hset X r ↔ e.1 < e.2 ∧ e.2 ≤ r ∧ 0 < X.h e.1 e.2 := by
  simp only [Hset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨h3, by omega, h4⟩
  · rintro ⟨h3, h2, h4⟩; exact ⟨⟨by omega, by omega⟩, h3, h4⟩

/-- The symbols. -/
def symU (r p : ℕ) : Option (Sym2 r) :=
  some (Sum.inl (Sum.inl ⟨min p r, Nat.lt_succ_of_le (min_le_right _ _)⟩))
def symV (r i : ℕ) : Option (Sym2 r) :=
  some (Sum.inl (Sum.inr ⟨min i r, Nat.lt_succ_of_le (min_le_right _ _)⟩))
def symA (r : ℕ) (a : PLab) : Option (Sym2 r) := some (Sum.inr (Sum.inl (Sum.inl a)))
def symB (r : ℕ) (b : LLab) : Option (Sym2 r) := some (Sum.inr (Sum.inl (Sum.inr b)))
def symC (r : ℕ) : Option (Sym2 r) := some (Sum.inr (Sum.inr 0))

theorem symA_injective (r : ℕ) : Function.Injective (symA r) := by
  intro a a' h; simpa [symA] using h
theorem symB_injective (r : ℕ) : Function.Injective (symB r) := by
  intro b b' h; simpa [symB] using h
theorem symA_ne_symB (r : ℕ) (a : PLab) (b : LLab) : symA r a ≠ symB r b := by
  simp [symA, symB]

theorem valO_symU (r : ℕ) (U : ℕ → ℕ) {p : ℕ} (hp : p ≤ r) :
    valO (val2 r U) (symU r p) = U p := by
  simp [symU, valO, val2, min_eq_left hp]
theorem valO_symV (r : ℕ) (U : ℕ → ℕ) {i : ℕ} (hi : i ≤ r) :
    valO (val2 r U) (symV r i) = (U r : ℤ) - U i := by
  simp [symV, valO, val2, min_eq_left hi]
theorem valO_symA (r : ℕ) (U : ℕ → ℕ) (a : PLab) : valO (val2 r U) (symA r a) = alpha a := by
  simp [symA, valO, val2, valL]
theorem valO_symB (r : ℕ) (U : ℕ → ℕ) (b : LLab) : valO (val2 r U) (symB r b) = beta b := by
  simp [symB, valO, val2, valL]
theorem valO_symC (r : ℕ) (U : ℕ → ℕ) : valO (val2 r U) (symC r) = c := by
  simp [symC, valO, val2, valL]
theorem symA_ne_symC (r : ℕ) (a : PLab) : symA r a ≠ symC r := by simp [symA, symC]
theorem symB_ne_symC (r : ℕ) (b : LLab) : symB r b ≠ symC r := by simp [symB, symC]

theorem ExpData.u_zero (X : ExpData) : X.u 0 = 0 := by simp [ExpData.u]

/-- The vector form of (18): classes ū_p, v̄_i modulo the relations and the constant, with
ᾱ_a, β̄_b, c̄ unit vectors. -/
structure Vec18Out (X : ExpData) (r : ℕ) where
  ub : ℕ → Option (Sym2 r) → ℚ
  vb : ℕ → Option (Sym2 r) → ℚ
  h18a : ∀ e ∈ Hset X r, ∃ x ∈ IncPairs,
    ub e.1 + vb e.2 = Pi.single (symA r x.1) 1 + Pi.single (symB r x.2) 1
  h18b : ∀ x ∈ IncPairs, ∃ e ∈ Hset X r,
    ub e.1 + vb e.2 = Pi.single (symA r x.1) 1 + Pi.single (symB r x.2) 1
  hu0 : ub 0 = 0
  hu_inj : Set.InjOn ub ((Hset X r).image Prod.fst)
  hv_inj : Set.InjOn vb ((Hset X r).image Prod.snd)
  hur : ub r = Pi.single (symC r) 1
  hvb : ∀ i ≤ r, vb i = ub r - ub i

/-- (18) in vector form, from the comparison K1, K2, K3 of the expansion of (17) with n. -/
theorem vec18 (X : ExpData) {r : ℕ} {a : ℕ → ℚ} {n0 c0 : ℕ} {Δ H A1b : ℤ} {G F3 g : ℕ}
    (hyp : X.CmpHyp r a IncPairs (fun x => alpha x.1 + beta x.2) n0 c0 Δ H A1b G F3 g)
    (hc0 : c0 = c)
    (R : ℕ) (hR : 5 + ExpData.spanB r IncPairs g ≤ R)
    (hT : Qb r R * (((2 * m + 1 : ℕ) : ℤ) + 1) < (T : ℤ)) (hG : 2 * Qb r R < G) :
    Nonempty (Vec18Out X r) := by
  classical
  obtain ⟨C, hC⟩ := exists_coords2 r X.u R hT
  have hnone : none ∈ C.Bs := hC none (Finset.mem_insert_self _ _)
  have hA : ∀ a, symA r a ∈ C.Bs := fun a => hC _ (by simp [P2, symA])
  have hB : ∀ b, symB r b ∈ C.Bs := fun b => hC _ (by simp [P2, symB])
  have key : ∀ p i, p < i → i ≤ r → ∀ x : PLab × LLab,
      |((X.u r - (X.u i - X.u p) : ℕ) : ℤ) - ((alpha x.1 + beta x.2 : ℕ) : ℤ)| ≤
        ExpData.spanB r IncPairs g →
      C.vecS (symU r p) + C.vecS (symV r i) =
        Pi.single (symA r x.1) 1 + Pi.single (symB r x.2) 1 := by
    intro p i hpi hir x hx
    have hpu := X.u_mono (le_of_lt hpi)
    have hiu := X.u_mono hir
    rw [← C.vecS_unit (hA x.1) (by simp [symA]), ← C.vecS_unit (hB x.2) (by simp [symB])]
    set d : ℤ := (X.u p : ℤ) + ((X.u r : ℤ) - X.u i) - alpha x.1 - beta x.2 with hd
    have hdx : |d| ≤ ExpData.spanB r IncPairs g := by
      have : ((X.u r - (X.u i - X.u p) : ℕ) : ℤ) - ((alpha x.1 + beta x.2 : ℕ) : ℤ) = d := by
        rw [hd]; push_cast [Nat.cast_sub hpu, Nat.cast_sub (le_trans (Nat.sub_le _ _) hiu)]; ring
      rw [← this]; exact hx
    apply C.vecS_rel4 hnone _ _ _ _ d
    · intro o
      apply abs_rel4_le
      have : ((5 + ExpData.spanB r IncPairs g : ℕ) : ℤ) ≤ R := by exact_mod_cast hR
      push_cast at this; linarith
    · rw [evZ_sub, evZ_sub, evZ_sub, evZ_add, evZ_smul, evZ_oneZ, evZ_single, evZ_single,
        evZ_single, evZ_single, valO_symU r X.u (by omega), valO_symV r X.u hir, valO_symA,
        valO_symB, hd]
      ring
  refine ⟨⟨fun p => C.vecS (symU r p), fun i => C.vecS (symV r i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    obtain ⟨h1, h2, h3⟩ := mem_Hset.mp he
    obtain ⟨x, hx, hb⟩ := hyp.K1 h1 h2 h3
    exact ⟨x, hx, key _ _ h1 h2 x hb⟩
  · intro x hx
    obtain ⟨p, i, hpi, hir, hpos, hb⟩ := hyp.K2 hx
    exact ⟨(p, i), mem_Hset.mpr ⟨hpi, hir, hpos⟩, key p i hpi hir x hb⟩
  · apply C.vecS_zero (by omega)
    rw [valO_symU r X.u (Nat.zero_le _), X.u_zero]; rfl
  · intro p hp p' hp' heq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp')
    obtain ⟨h1, h2, _⟩ := mem_Hset.mp he
    obtain ⟨h1', h2', _⟩ := mem_Hset.mp he'
    have hd := C.val_diff_of_vecS_eq hnone heq
    rw [valO_symU r X.u (by omega), valO_symU r X.u (by omega)] at hd
    have hd' : |(X.u e.1 : ℤ) - X.u e'.1| ≤ 2 * Qb r R := by
      unfold Qb; exact_mod_cast hd
    rcases abs_le.mp hd' with ⟨hl, hu⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hg := hyp.u_gap hlt (by omega) (by omega)
      have hm := X.u_mono (le_of_lt hlt)
      have : (G : ℤ) ≤ (X.u e'.1 : ℤ) - X.u e.1 := by
        have := (Nat.cast_le (α := ℤ)).mpr hg; push_cast [Nat.cast_sub hm] at this; exact this
      linarith
    · have hg := hyp.u_gap hlt (by omega) (by omega)
      have hm := X.u_mono (le_of_lt hlt)
      have : (G : ℤ) ≤ (X.u e.1 : ℤ) - X.u e'.1 := by
        have := (Nat.cast_le (α := ℤ)).mpr hg; push_cast [Nat.cast_sub hm] at this; exact this
      linarith
  · intro i hi i' hi' heq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi')
    obtain ⟨h1, h2, _⟩ := mem_Hset.mp he
    obtain ⟨h1', h2', _⟩ := mem_Hset.mp he'
    have hd := C.val_diff_of_vecS_eq hnone heq
    rw [valO_symV r X.u h2, valO_symV r X.u h2'] at hd
    have hd' : |((X.u r : ℤ) - X.u e.2) - ((X.u r : ℤ) - X.u e'.2)| ≤ 2 * Qb r R := by
      unfold Qb; exact_mod_cast hd
    rcases abs_le.mp hd' with ⟨hl, hu⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hg := hyp.u_gap hlt (by omega) h2'
      have hm := X.u_mono (le_of_lt hlt)
      have : (G : ℤ) ≤ (X.u e'.2 : ℤ) - X.u e.2 := by
        have := (Nat.cast_le (α := ℤ)).mpr hg; push_cast [Nat.cast_sub hm] at this; exact this
      linarith
    · have hg := hyp.u_gap hlt (by omega) h2
      have hm := X.u_mono (le_of_lt hlt)
      have : (G : ℤ) ≤ (X.u e.2 : ℤ) - X.u e'.2 := by
        have := (Nat.cast_le (α := ℤ)).mpr hg; push_cast [Nat.cast_sub hm] at this; exact this
      linarith
  · show C.vecS (symU r r) = _
    rw [← C.vecS_unit (hC _ (by simp [P2, symC])) (by simp [symC])]
    have h3 := hyp.K3
    rw [hc0] at h3
    have h := C.vecS_rel4 hnone (symU r r) none (symC r) none ((X.u r : ℤ) - c)
      (fun o => abs_rel4_le _ _ _ _ _ R (by
        have : ((5 + ExpData.spanB r IncPairs g : ℕ) : ℤ) ≤ R := by exact_mod_cast hR
        push_cast at this; linarith) o)
      (by
        simp only [evZ_sub, evZ_add, evZ_smul, evZ_oneZ, evZ_single]
        rw [valO_symU r X.u le_rfl, valO_symC]
        simp [valO]; ring)
    exact add_right_cancel h
  · intro i hi
    show C.vecS (symV r i) = C.vecS (symU r r) - C.vecS (symU r i)
    have h := C.vecS_rel4 hnone (symV r i) (symU r i) (symU r r) none (-1)
      (fun o => abs_rel4_le _ _ _ _ _ R (by
        have : ((5 + ExpData.spanB r IncPairs g : ℕ) : ℤ) ≤ R := by exact_mod_cast hR
        push_cast at this; simp; linarith) o)
      (by
        simp only [evZ_sub, evZ_add, evZ_smul, evZ_oneZ, evZ_single]
        rw [valO_symU r X.u le_rfl, valO_symU r X.u hi, valO_symV r X.u hi]
        simp [valO])
    rw [C.vecS_none hnone, add_zero] at h
    rw [← h]; abel

/-- "每个 h_{pi} > 0 的 p 必为 0 或低端，因为 u_{i_0} > 2c/3"：every row of Hset is smaller than
every column of Hset. -/
theorem Hset_row_lt_col (X : ExpData) {r : ℕ} {a : ℕ → ℚ} {n0 c0 : ℕ} {Δ H A1b : ℤ} {G F3 g : ℕ}
    (hyp : X.CmpHyp r a IncPairs (fun x => alpha x.1 + beta x.2) n0 c0 Δ H A1b G F3 g) :
    ∀ e ∈ Hset X r, ∀ e' ∈ Hset X r, e.1 < e'.2 := by
  intro e he e' he'
  obtain ⟨h1, h2, h3⟩ := mem_Hset.mp he
  obtain ⟨h1', h2', h3'⟩ := mem_Hset.mp he'
  obtain ⟨x, hx, ha, -⟩ := hyp.K1' h1 h2 h3
  obtain ⟨x', hx', ha', -⟩ := hyp.K1' h1' h2' h3'
  have hex : 4 * ((alpha x.1 + beta x.2 : ℕ) : ℤ) < c0 := by exact_mod_cast hyp.hex x hx
  have hex' : 4 * ((alpha x'.1 + beta x'.2 : ℕ) : ℤ) < c0 := by exact_mod_cast hyp.hex x' hx'
  have hK3 := (abs_le.mp hyp.K3).1
  have hcb : (6 * F3 + 8 * ExpData.spanB r IncPairs g : ℤ) < c0 := by
    have := hyp.hcbig
    have hs : ExpData.spanB r IncPairs g = (3 ^ r + IncPairs.card + 1) * g := rfl
    rw [← hs] at this
    exact_mod_cast this
  by_contra hlt
  push_neg at hlt
  have m1 : (X.u e'.2 : ℤ) ≤ X.u e.1 := by exact_mod_cast X.u_mono hlt
  have m2 : (X.u e.2 : ℤ) ≤ X.u r := by exact_mod_cast X.u_mono h2
  have m3 : (X.u e'.1 : ℤ) ≤ X.u e'.2 := by exact_mod_cast X.u_mono (le_of_lt h1')
  have m4 : (X.u e.1 : ℤ) ≤ X.u e.2 := by exact_mod_cast X.u_mono (le_of_lt h1)
  have hF : (0:ℤ) ≤ F3 := by positivity
  push_cast at ha ha' hex hex'
  linarith

end Scholz.S58
