import SpherePack.SetupX
import SpherePack.LatGen

/-!
# Y-coordinates of `V mult` (auxiliary for `Lat.lean`)

A Y-point of `X mult` is `⟨i, κ, t⟩` with `t j ≠ 0` exactly at the non-trivial primes of `i`.
The vectors `vecG` of the Y-points form a basis of `V mult`; the Y-points of components in `S` give
a basis of `VS S`, under which `Zint` corresponds to the integer vectors. The Gram matrix splits
into the blocks `(i, κ)`.
-/

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack
namespace X
namespace LatXAux
namespace Y
open LatGen Config

variable (c : Config) (mult : c.Comp → ℕ)

/-- Y-points of component `i` -/
def good (i : c.Comp) (t : c.Pt) : Prop := ∀ j, t j = 0 ↔ i j = none

instance (i : c.Comp) : DecidablePred (good c i) := fun t => by unfold good; infer_instance

/-- the one-variable coefficients of the expansion in Y-points -/
def coef {q k : ℕ} : Option (Line q k) → ZMod q → ZMod q → ℝ
  | none, _, _ => 1
  | some _, t, s => if t = 0 then -1 else if t = s then 1 else 0

def coefP (i : c.Comp) (t s : c.Pt) : ℝ := ∏ j, coef (i j) (t j) (s j)

variable {c}

theorem coef_sum {q k : ℕ} [NeZero q] (o : Option (Line q k)) (ho : o ≠ none) (σ : ZMod q)
    (hσ : σ ≠ 0) : ∑ s : ZMod q, coef o s σ = 0 := by
  obtain ⟨ℓ, rfl⟩ := Option.ne_none_iff_exists'.1 ho
  simp only [coef]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  simp only [if_pos rfl]
  rw [Finset.sum_congr rfl fun s hs => by rw [if_neg (Finset.ne_of_mem_erase hs)]]
  rw [Finset.sum_ite_eq' (Finset.univ.erase 0) σ]
  simp [hσ]

theorem coefP_good (i : c.Comp) (t s : c.Pt) (ht : good c i t) (hs : good c i s) :
    coefP c i t s = if t = s then 1 else 0 := by
  by_cases h : t = s
  · subst h
    rw [if_pos rfl, coefP]
    refine Finset.prod_eq_one fun j _ => ?_
    cases hij : i j with
    | none => rfl
    | some ℓ =>
      have : t j ≠ 0 := fun h0 => by rw [ht j] at h0; rw [h0] at hij; exact absurd hij (by simp)
      simp [coef, this]
  · rw [if_neg h, coefP]
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ s j := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hij : i j with
    | none => exact absurd (((ht j).2 hij).trans ((hs j).2 hij).symm) hj
    | some ℓ =>
      have : t j ≠ 0 := fun h0 => by rw [ht j] at h0; rw [h0] at hij; exact absurd hij (by simp)
      simp [coef, this, hj]

theorem coefP_update (i : c.Comp) (t s : c.Pt) (j : Fin c.n) (s' : ZMod (c.p j)) :
    coefP c i (Function.update t j s') s =
      coef (i j) s' (s j) * ∏ j' ∈ Finset.univ \ {j}, coef (i j') (t j') (s j') := by
  rw [coefP]
  have : (fun j' => coef (i j') (Function.update t j s' j') (s j')) =
      Function.update (fun j' => coef (i j') (t j') (s j')) j (coef (i j) s' (s j)) := by
    funext j'
    by_cases h : j' = j
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ j)]

theorem coefP_sum (i : c.Comp) (t s : c.Pt) (hs : good c i s) (j : Fin c.n) (hj : i j ≠ none) :
    ∑ s', coefP c i (Function.update t j s') s = 0 := by
  simp only [coefP_update]
  rw [← Finset.sum_mul]
  have hsj : s j ≠ 0 := fun h0 => hj ((hs j).1 h0)
  rw [coef_sum (i j) hj (s j) hsj, zero_mul]

theorem coefP_const (i : c.Comp) (t s : c.Pt) (j : Fin c.n) (hj : i j = none)
    (s' : ZMod (c.p j)) : coefP c i (Function.update t j s') s = coefP c i t s := by
  rw [coefP_update]
  conv_rhs => rw [coefP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [hj, Finset.sdiff_singleton_eq_erase]
  rfl

theorem coef_int {q k : ℕ} (o : Option (Line q k)) (t s : ZMod q) : ∃ m : ℤ, coef o t s = m := by
  cases o with
  | none => exact ⟨1, by simp [coef]⟩
  | some ℓ =>
    simp only [coef]
    split_ifs
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

theorem isInt_iff (x : ℝ) : (∃ m : ℤ, x = m) ↔ x ∈ (Int.castRingHom ℝ).range := by
  simp [RingHom.mem_range, eq_comm]

theorem coefP_int (i : c.Comp) (t s : c.Pt) : ∃ m : ℤ, coefP c i t s = m := by
  rw [isInt_iff, coefP]
  exact Subring.prod_mem _ fun j _ => (isInt_iff _).1 (coef_int _ _ _)

theorem X_eq_iff {i i' : c.Comp} {κ : Fin (mult i)} {κ' : Fin (mult i')} {t t' : c.Pt} :
    (⟨i, κ, t⟩ : c.X mult) = ⟨i', κ', t'⟩ ↔ i = i' ∧ (κ : ℕ) = κ' ∧ t = t' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, hκ, rfl⟩; rw [Fin.ext hκ]

variable (c)

/-- the vector of a (Y-)point -/
def vecG (x : c.X mult) : c.E mult :=
  WithLp.toLp 2 (fun z => if z.1 = x.1 ∧ (z.2.1 : ℕ) = x.2.1 then coefP c z.1 z.2.2 x.2.2 else 0)

theorem vecG_apply (x z : c.X mult) :
    vecG c mult x z = if z.1 = x.1 ∧ (z.2.1 : ℕ) = x.2.1 then coefP c z.1 z.2.2 x.2.2 else 0 := rfl

theorem vecG_supp (x z : c.X mult) (h : vecG c mult x z ≠ 0) :
    (⟨z.1, z.2.1⟩ : Σ i, Fin (mult i)) = ⟨x.1, x.2.1⟩ := by
  rw [vecG_apply] at h
  split_ifs at h with hc
  · obtain ⟨z1, z2, z3⟩ := z
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨h1, h2⟩ := hc
    simp only at h1 h2
    subst h1
    rw [Fin.ext h2]
  · exact absurd rfl h

theorem mem_V (F : c.E mult) : F ∈ c.V mult ↔ ∀ (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt)
    (j : Fin c.n), (i j ≠ none → ∑ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = 0) ∧
    (i j = none → ∀ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = F ⟨i, κ, t⟩) := Iff.rfl

theorem vecG_mem (x : c.X mult) (hx : good c x.1 x.2.2) : vecG c mult x ∈ c.V mult := by
  rw [mem_V]
  intro i κ t j
  refine ⟨fun hj => ?_, fun hj s => ?_⟩
  · simp only [vecG_apply]
    by_cases hc : i = x.1 ∧ (κ : ℕ) = x.2.1
    · obtain ⟨rfl, hκ⟩ := hc
      rw [Finset.sum_congr rfl (fun s _ => if_pos ⟨rfl, hκ⟩)]
      exact coefP_sum _ t _ hx j hj
    · simp [hc]
  · simp only [vecG_apply]
    by_cases hc : i = x.1 ∧ (κ : ℕ) = x.2.1
    · obtain ⟨rfl, hκ⟩ := hc
      rw [if_pos ⟨rfl, hκ⟩, if_pos ⟨rfl, hκ⟩]
      exact coefP_const _ _ _ j hj s
    · rw [if_neg hc, if_neg hc]

/-- Y-points of the components in `S` -/
abbrev YS (S : Finset c.Comp) := {x : c.X mult // good c x.1 x.2.2 ∧ x.1 ∈ S}

instance instFintypeYS (S : Finset c.Comp) : Fintype (YS c mult S) :=
  Subtype.fintype (fun x : c.X mult => good c x.1 x.2.2 ∧ x.1 ∈ S)

theorem vecG_Y {S : Finset c.Comp} (y y' : YS c mult S) :
    vecG c mult y.1 y'.1 = if y = y' then 1 else 0 := by
  obtain ⟨⟨i, κ, t⟩, hy, hyS⟩ := y
  obtain ⟨⟨i', κ', t'⟩, hy', hyS'⟩ := y'
  rw [vecG_apply]
  simp only at hy hy' ⊢
  by_cases hc : i' = i ∧ (κ' : ℕ) = κ
  · obtain ⟨rfl, hκ⟩ := hc
    rw [if_pos ⟨rfl, hκ⟩, coefP_good _ _ _ hy' hy]
    have : (⟨⟨i', κ, t⟩, hy, hyS⟩ : YS c mult S) = ⟨⟨i', κ', t'⟩, hy', hyS'⟩ ↔ t' = t := by
      rw [Subtype.mk.injEq, X_eq_iff]
      exact ⟨fun h => h.2.2.symm, fun h => ⟨rfl, hκ.symm, h.symm⟩⟩
    by_cases ht : t' = t
    · rw [if_pos ht, if_pos (this.2 ht)]
    · rw [if_neg ht, if_neg (fun h => ht (this.1 h))]
  · rw [if_neg hc, if_neg]
    intro h
    rw [Subtype.mk.injEq, X_eq_iff] at h
    exact hc ⟨h.1.symm, h.2.1.symm⟩

/-- the extension from Y-points -/
def extG (S : Finset c.Comp) : (YS c mult S → ℝ) →ₗ[ℝ] c.E mult :=
  Fintype.linearCombination ℝ (fun y : YS c mult S => vecG c mult y.1)

theorem extG_apply (S : Finset c.Comp) (f : YS c mult S → ℝ) (z : c.X mult) :
    extG c mult S f z = ∑ y, f y * vecG c mult y.1 z := by
  simp [extG, Fintype.linearCombination_apply]

theorem extG_Y (S : Finset c.Comp) (f : YS c mult S → ℝ) (y : YS c mult S) :
    extG c mult S f y.1 = f y := by
  rw [extG_apply]; simp [vecG_Y]

theorem extG_single (S : Finset c.Comp) (y : YS c mult S) :
    extG c mult S (Pi.single y 1) = vecG c mult y.1 := by
  rw [extG, Fintype.linearCombination_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

theorem extG_memV (S : Finset c.Comp) (f : YS c mult S → ℝ) : extG c mult S f ∈ c.V mult := by
  rw [extG, Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (vecG_mem c mult y.1 y.2.1)

theorem extG_supp (S : Finset c.Comp) (f : YS c mult S → ℝ) (z : c.X mult) (hz : z.1 ∉ S) :
    extG c mult S f z = 0 := by
  rw [extG_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases h : vecG c mult y.1 z = 0
  · simp [h]
  · have := congrArg Sigma.fst (vecG_supp c mult y.1 z h)
    simp only at this
    exact absurd (this ▸ y.2.2) hz

theorem cproj_apply (i : c.Comp) (F : c.E mult) (z : c.X mult) :
    c.cproj mult i F z = if z.1 = i then F z else 0 := rfl

theorem mem_VS (S : Finset c.Comp) (x : c.V mult) :
    x ∈ c.VS mult S ↔ ∀ z : c.X mult, z.1 ∉ S → (x : c.E mult) z = 0 := by
  show (∀ i ∉ S, c.cproj mult i (x : c.E mult) = 0) ↔ _
  constructor
  · intro h z hz
    have := congrArg (fun F : c.E mult => F z) (h z.1 hz)
    simpa [cproj_apply] using this
  · intro h i hi
    ext z
    rw [cproj_apply]
    split_ifs with hz
    · rw [h z (hz ▸ hi)]; rfl
    · rfl

/-! ### Induction over the coordinates of a point -/

theorem pt_induction (A : Finset (Fin c.n)) (P : c.Pt → Prop)
    (h0 : ∀ t, (∀ j, t j = 0 ↔ j ∉ A) → P t)
    (hc : ∀ t j, j ∉ A → P (Function.update t j 0) → P t)
    (hs : ∀ t j, j ∈ A → t j = 0 → (∀ s, s ≠ 0 → P (Function.update t j s)) → P t) :
    ∀ t, P t := by
  classical
  let B : c.Pt → Finset (Fin c.n) := fun t => Finset.univ.filter (fun j => (t j = 0 ↔ j ∈ A))
  have hB : ∀ t j (s : ZMod (c.p j)), j ∈ B t → ¬ (s = 0 ↔ j ∈ A) →
      (B (Function.update t j s)).card < (B t).card := by
    intro t j s hj hs'
    apply Finset.card_lt_card
    refine ⟨fun j' hj' => ?_, fun hsub => ?_⟩
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      by_cases h : j' = j
      · subst h; simp at hj'; exact absurd hj' hs'
      · rwa [Function.update_of_ne h] at hj'
    · have := hsub hj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at this
      exact hs' this
  intro t
  induction hn : (B t).card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases hb : ∃ j, j ∈ B t
    · obtain ⟨j, hj⟩ := hb
      have hj' : (t j = 0 ↔ j ∈ A) := by simpa [B] using hj
      by_cases hA : j ∈ A
      · refine hs t j hA (hj'.2 hA) fun s hs0 => ?_
        exact ih _ (hn ▸ hB t j s hj (by simp [hs0, hA])) _ rfl
      · refine hc t j hA ?_
        exact ih _ (hn ▸ hB t j 0 hj (by simp [hA])) _ rfl
    · push_neg at hb
      refine h0 t fun j => ?_
      have := hb j
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this
      tauto

theorem V_eq_zero (x : c.E mult) (hx : x ∈ c.V mult)
    (h : ∀ z : c.X mult, good c z.1 z.2.2 → x z = 0) : x = 0 := by
  rw [mem_V] at hx
  ext z
  obtain ⟨i, κ, t⟩ := z
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  revert t
  refine pt_induction c (Finset.univ.filter (fun j => i j ≠ none)) _ (fun t ht => ?_)
    (fun t j hj ht => ?_) (fun t j hj ht0 ht => ?_)
  · exact h ⟨i, κ, t⟩ fun j => by have := ht j; simp at this; exact this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    rw [← (hx i κ t j).2 hj 0]; exact ht
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hsum := (hx i κ t j).1 hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (c.p j)))] at hsum
    have h0 : Function.update t j 0 = t := by rw [← ht0]; exact Function.update_eq_self j t
    rw [h0, Finset.sum_eq_zero (fun s hs => ht s (Finset.ne_of_mem_erase hs)), add_zero] at hsum
    exact hsum

/-- the isomorphism from Y-coordinates onto `VS S` -/
def φG (S : Finset c.Comp) : (YS c mult S → ℝ) ≃ₗ[ℝ] c.VS mult S :=
  LinearEquiv.ofBijective
    (((extG c mult S).codRestrict (c.V mult) (extG_memV c mult S)).codRestrict (c.VS mult S)
      (fun f => (mem_VS c mult S _).2 fun z hz => extG_supp c mult S f z hz))
    ⟨fun f f' hff' => by
      have h := congrArg (fun x : c.VS mult S => ((x : c.V mult) : c.E mult)) hff'
      simp only [LinearMap.codRestrict_apply] at h
      funext y
      rw [← extG_Y c mult S f y, ← extG_Y c mult S f' y, h],
     fun x => by
      refine ⟨fun y => ((x : c.V mult) : c.E mult) y.1, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [LinearMap.codRestrict_apply]
      have hx := (mem_VS c mult S _).1 x.2
      have := V_eq_zero c mult (extG c mult S (fun y => ((x : c.V mult) : c.E mult) y.1) -
          ((x : c.V mult) : c.E mult)) (sub_mem (extG_memV c mult S _) (x : c.V mult).2)
        (fun z hz => by
          by_cases hzS : z.1 ∈ S
          · have := extG_Y c mult S (fun y => ((x : c.V mult) : c.E mult) y.1) ⟨z, hz, hzS⟩
            simp only at this
            simp [this]
          · simp [extG_supp c mult S _ z hzS, hx z hzS])
      exact sub_eq_zero.1 this⟩

@[simp] theorem φG_apply (S : Finset c.Comp) (f : YS c mult S → ℝ) :
    (((φG c mult S f : c.VS mult S) : c.V mult) : c.E mult) = extG c mult S f := rfl

theorem vecG_linIndep (S : Finset c.Comp) :
    LinearIndependent ℝ (fun y : YS c mult S => vecG c mult y.1) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf y
  have := congrArg (fun w : c.E mult => w y.1) hf
  simp only at this
  rw [← extG_Y c mult S f y, extG, Fintype.linearCombination_apply]
  simpa using this

/-! ### Integrality -/

theorem vecG_int (x z : c.X mult) : ∃ m : ℤ, vecG c mult x z = m := by
  rw [vecG_apply]
  split_ifs
  · exact coefP_int _ _ _
  · exact ⟨0, by simp⟩

theorem mem_Zint (x : c.V mult) : x ∈ c.Zint mult ↔ ∀ z, ∃ m : ℤ, (x : c.E mult) z = m := Iff.rfl

theorem extG_Zint (S : Finset c.Comp) (f : YS c mult S → ℝ) :
    f ∈ Zpi (YS c mult S) ↔ ∀ z, ∃ m : ℤ, extG c mult S f z = m := by
  constructor
  · intro hf z
    rw [extG_apply, isInt_iff]
    refine Subring.sum_mem _ fun y _ => Subring.mul_mem _ ?_ ?_
    · exact (isInt_iff _).1 ((mem_Zpi f).1 hf y)
    · exact (isInt_iff _).1 (vecG_int c mult y.1 z)
  · intro h
    rw [mem_Zpi]
    intro y
    rw [← extG_Y c mult S f y]
    exact h y.1


/-! ### The whole space and `Zint` -/

theorem VS_univ : c.VS mult Finset.univ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact (mem_VS c mult Finset.univ x).2 fun z hz => absurd (Finset.mem_univ _) hz

/-- Y-coordinates of the whole space -/
def ψV : (YS c mult Finset.univ → ℝ) ≃ₗ[ℝ] c.V mult :=
  (φG c mult Finset.univ).trans (LinearEquiv.ofTop _ (VS_univ c mult))

@[simp] theorem ψV_apply (f : YS c mult Finset.univ → ℝ) :
    ((ψV c mult f : c.V mult) : c.E mult) = extG c mult Finset.univ f := rfl

theorem Zint_eq : c.Zint mult = ZLattice.comap ℝ (Zpi (YS c mult Finset.univ))
    (ψV c mult).symm.toContinuousLinearEquiv.toLinearMap := by
  ext x
  show x ∈ c.Zint mult ↔ (ψV c mult).symm x ∈ Zpi _
  rw [extG_Zint, mem_Zint]
  have : extG c mult Finset.univ ((ψV c mult).symm x) = (x : c.E mult) := by
    rw [← ψV_apply, LinearEquiv.apply_symm_apply]
  rw [this]

theorem Zint_lat : ∃ _ : DiscreteTopology (c.Zint mult), IsZLattice ℝ (c.Zint mult) := by
  have h1 : IsZLattice ℝ (Zpi (YS c mult Finset.univ)) := inferInstance
  have h2 := instIsZLatticeComap ℝ (Zpi (YS c mult Finset.univ))
    (ψV c mult).symm.toContinuousLinearEquiv
  exact zlat_of_eq (Zint_eq c mult)

theorem actE_eval (a : c.Grp) (F : c.E mult) (z : c.X mult) :
    c.actE mult a F z = F ⟨z.1, z.2.1, z.2.2 - c.shift z.1 a⟩ := by
  simp [actE, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  rfl


/-! ### Counting Y-points -/

theorem card_good (i : c.Comp) : Fintype.card {t : c.Pt // good c i t} = c.adim i := by
  classical
  let e : {t : c.Pt // good c i t} ≃ ((j : Fin c.n) → {s : ZMod (c.p j) // s = 0 ↔ i j = none}) :=
    { toFun := fun t j => ⟨t.1 j, t.2 j⟩
      invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi, Config.adim, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.card_subtype]
  by_cases h : i j = none
  · simp only [h, iff_true, if_neg (not_not.2 rfl)]
    rw [Finset.filter_eq' Finset.univ (0 : ZMod (c.p j))]; simp
  · simp only [h, iff_false, if_pos (show ¬ i j = none from h), not_false_eq_true]
    rw [Finset.filter_ne' Finset.univ (0 : ZMod (c.p j)), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]

theorem card_YS (S : Finset c.Comp) : Fintype.card (YS c mult S) = c.dS mult S := by
  classical
  let e : YS c mult S ≃ Σ i : S, Fin (mult i) × {t : c.Pt // good c i t} :=
    { toFun := fun y => ⟨⟨y.1.1, y.2.2⟩, (y.1.2.1, ⟨y.1.2.2, y.2.1⟩)⟩
      invFun := fun w => ⟨⟨w.1.1, (w.2.1, w.2.2.1)⟩, w.2.2.2, w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Config.dS]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, card_good, mul_comm]

/-! ### Gram blocks -/

/-- Gram determinant of one copy `(i, κ)` -/
def detG (i : c.Comp) (κ : Fin (mult i)) : ℝ :=
  (Matrix.gram ℝ (fun t : {t : c.Pt // good c i t} => vecG c mult ⟨i, κ, t.1⟩)).det

theorem detG_pos (i : c.Comp) (κ : Fin (mult i)) : 0 < detG c mult i κ := by
  have hli := (vecG_linIndep c mult Finset.univ).comp
    (fun t : {t : c.Pt // good c i t} => (⟨⟨i, κ, t.1⟩, t.2, Finset.mem_univ _⟩ : YS c mult Finset.univ))
    (fun a b h => by
      have := congrArg Subtype.val h
      rw [X_eq_iff] at this
      exact Subtype.ext this.2.2)
  have h0 : detG c mult i κ ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.2 hli
  exact lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm h0)

/-- the per-point share of the Gram determinant -/
def ψG (z : c.X mult) : ℝ :=
  Real.log (detG c mult z.1 z.2.1) / (2 * Fintype.card {t : c.Pt // good c z.1 t})

theorem inner_eq_sum (v w : c.E mult) : inner ℝ v w = ∑ z, v z * w z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem half_log_det_gramG (S : Finset c.Comp) :
    Real.log (Matrix.gram ℝ (fun y : YS c mult S => vecG c mult y.1)).det / 2 =
      ∑ y : YS c mult S, ψG c mult y.1 := by
  classical
  set β : YS c mult S → Σ i : c.Comp, Fin (mult i) := fun y => ⟨y.1.1, y.1.2.1⟩
  have horth : ∀ y y' : YS c mult S, β y ≠ β y' →
      inner ℝ (vecG c mult y.1) (vecG c mult y'.1) = 0 := by
    intro y y' h
    rw [inner_eq_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra hz
    have h1 := vecG_supp c mult y.1 z (left_ne_zero_of_mul hz)
    have h2 := vecG_supp c mult y'.1 z (right_ne_zero_of_mul hz)
    exact h (h1.symm.trans h2)
  rw [det_gram_blocks _ β horth]
  have hblk : ∀ a : Σ i : c.Comp, Fin (mult i), (Fintype.card {y // β y = a} : ℝ) *
      (Real.log (detG c mult a.1 a.2) / (2 * Fintype.card {t : c.Pt // good c a.1 t})) =
      Real.log (Matrix.gram ℝ (fun y : {y // β y = a} => vecG c mult y.1.1)).det / 2 ∧
      0 < (Matrix.gram ℝ (fun y : {y // β y = a} => vecG c mult y.1.1)).det := by
    rintro ⟨i, κ⟩
    by_cases hi : i ∈ S
    · let f : {t : c.Pt // good c i t} → {y // β y = ⟨i, κ⟩} :=
        fun t => ⟨⟨⟨i, κ, t.1⟩, t.2, hi⟩, rfl⟩
      have hf : Function.Bijective f := by
        refine ⟨fun a b hab => ?_, fun y => ?_⟩
        · have := congrArg (fun z => z.1.1) hab
          simp only [f] at this
          rw [X_eq_iff] at this
          exact Subtype.ext this.2.2
        · obtain ⟨⟨⟨i', κ', t'⟩, hg, hS⟩, hβ⟩ := y
          simp only [β, Sigma.mk.inj_iff] at hβ
          obtain ⟨rfl, hκ⟩ := hβ
          cases eq_of_heq hκ
          exact ⟨⟨t', hg⟩, rfl⟩
      let F := Equiv.ofBijective f hf
      have hcard : Fintype.card {y // β y = ⟨i, κ⟩} = Fintype.card {t : c.Pt // good c i t} :=
        (Fintype.card_congr F).symm
      have hdet : (Matrix.gram ℝ (fun y : {y // β y = ⟨i, κ⟩} => vecG c mult y.1.1)).det =
          detG c mult i κ := by
        rw [← Matrix.det_submatrix_equiv_self F]
        rfl
      refine ⟨?_, by rw [hdet]; exact detG_pos c mult i κ⟩
      rw [hcard, hdet]
      have : (0 : ℝ) < Fintype.card {t : c.Pt // good c i t} := by
        rw [card_good]
        exact_mod_cast Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (c.prime j).one_lt
      field_simp
    · have : IsEmpty {y // β y = ⟨i, κ⟩} := ⟨fun ⟨⟨⟨i', κ', t'⟩, hg, hS⟩, hβ⟩ => by
        simp only [β, Sigma.mk.inj_iff] at hβ
        exact hi (hβ.1 ▸ hS)⟩
      simp [Matrix.det_isEmpty]
  rw [Real.log_prod (fun a _ => (hblk a).2.ne'), Finset.sum_div]
  rw [sum_fiberwise_const β (fun y => ψG c mult y.1)
    (fun a => Real.log (detG c mult a.1 a.2) / (2 * Fintype.card {t : c.Pt // good c a.1 t}))
    (fun y => rfl)]
  exact Finset.sum_congr rfl fun a _ => ((hblk a).1).symm

end Y
end LatXAux
end X
end SpherePack
