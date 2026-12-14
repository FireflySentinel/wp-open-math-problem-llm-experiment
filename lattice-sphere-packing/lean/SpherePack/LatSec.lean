import SpherePack.LatL

/-!
# The section formula (auxiliary for `Lat.lean`)

For a prime `j` the Y-points of `V_S` split into the fibres `o = (b, ρ, i', σ)` (`FibIdx j`) and the
rest; under this split the comap of `Lj j` is the product of the fibre lattices `MF` and integer
lattices (`covol_Mj`), and per-point sums split accordingly (`sum_phiJ`).
-/

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack
namespace LatSec
open LatGen LatY LatFib LatL Config SP

variable {Pm : Params}

/-- fibre indices at the prime `j` -/
abbrev FibIdx (j : Fin Pm.c.n) :=
  {o : (Σ b : Blk Pm, Fin (Pm.R b.1)) × Pm.c.Comp × Pm.c.Pt //
    j.val < o.1.1.1 ∧ o.2.1 j = none ∧ Pm.c.TrivFrom o.1.1.1 o.2.1 ∧ good Pm.c o.2.1 o.2.2}

instance (j : Fin Pm.c.n) : Fintype (FibIdx j) :=
  Subtype.fintype (fun o : (Σ b : Blk Pm, Fin (Pm.R b.1)) × Pm.c.Comp × Pm.c.Pt =>
    j.val < o.1.1.1 ∧ o.2.1 j = none ∧ Pm.c.TrivFrom o.1.1.1 o.2.1 ∧ good Pm.c o.2.1 o.2.2)

instance (j : Fin Pm.c.n) : DecidableEq (FibIdx j) := Classical.decEq _

variable {j : Fin Pm.c.n}

abbrev ob (o : FibIdx j) : Blk Pm := o.1.1.1
abbrev oρ (o : FibIdx j) : Fin (Pm.R (ob o).1) := o.1.1.2
abbrev oi (o : FibIdx j) : Pm.c.Comp := o.1.2.1
abbrev oσ (o : FibIdx j) : Pm.c.Pt := o.1.2.2
theorem ojb (o : FibIdx j) : j.val < (ob o).1 := o.2.1
theorem ohi (o : FibIdx j) : oi o j = none := o.2.2.1
theorem ohT (o : FibIdx j) : Pm.c.TrivFrom (ob o).1 (oi o) := o.2.2.2.1
theorem ohg (o : FibIdx j) : good Pm.c (oi o) (oσ o) := o.2.2.2.2

abbrev ul (o : FibIdx j) : ℕ := Pm.Ly.u (lF (ob o) (oi o) - 1)
abbrev gl (o : FibIdx j) : ℕ := Pm.Ly.g (lF (ob o) (oi o))
abbrev ll (o : FibIdx j) : ℕ := lF (ob o) (oi o)
abbrev sl (o : FibIdx j) : ℕ := Pm.Ly.s (lF (ob o) (oi o))

def secL (S : Finset Pm.c.Comp) (o : FibIdx j) : Finset (Line (Pm.c.p j) Pm.c.k) :=
  Finset.univ.filter (fun ℓ => Function.update (oi o) j (some ℓ) ∈ S)
def secE (S : Finset Pm.c.Comp) (o : FibIdx j) : Bool := decide (oi o ∈ S)

abbrev YFo (S : Finset Pm.c.Comp) (o : FibIdx j) :=
  YF (Pm.c.p j) Pm.c.k (ul o) (gl o) (secL S o) (secE S o)

theorem good_update_some {c : Config} (i : c.Comp) (t : c.Pt) (hg : good c i t) (j : Fin c.n)
    (ℓ : Line (c.p j) c.k) (s : ZMod (c.p j)) (hs : s ≠ 0) :
    good c (Function.update i j (some ℓ)) (Function.update t j s) := by
  intro j'
  by_cases h : j' = j
  · subst h; simp [hs]
  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hg j'

theorem good_update_none {c : Config} (i : c.Comp) (t : c.Pt) (hg : good c i t) (j : Fin c.n) :
    good c (Function.update i j none) (Function.update t j 0) := by
  intro j'
  by_cases h : j' = j
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hg j'

theorem oσ_j (o : FibIdx j) : oσ o j = 0 := (ohg o j).2 (ohi o)

/-- the Y-point of `V_S` at a Y-point of the fibre -/
def Ψ (S : Finset Pm.c.Comp) (o : FibIdx j) : YFo S o → YS Pm.c Pm.mult S
  | ⟨Sum.inl y, hy⟩ => ⟨⟨Function.update (oi o) j (some y.1),
      enc Pm _ (Sum.inl ⟨⟨ob o, (oρ o, Fin.cast (castL_eq (ob o) (oi o) j (ojb o) (ohi o) y.1) y.2.1)⟩,
        trivFrom_update Pm _ _ j (ojb o) (ohT o) _⟩), Function.update (oσ o) j y.2.2⟩,
      good_update_some _ _ (ohg o) j y.1 y.2.2 hy.2, (Finset.mem_filter.1 hy.1).2⟩
  | ⟨Sum.inr m, hm⟩ => ⟨⟨oi o, enc Pm (oi o) (Sum.inl ⟨⟨ob o, (oρ o,
        Fin.cast (castT_eq (ob o) (oi o) j (ojb o) (ohi o)) m)⟩, ohT o⟩), oσ o⟩,
      ohg o, by
        have h : secE S o = true := hm
        simpa [secE] using h⟩

theorem slice_Ψ (S : Finset Pm.c.Comp) (o : FibIdx j) (x : Pm.c.E Pm.mult) (pos : YFo S o) :
    slice j (ob o) (oρ o) (oi o) (oσ o) (ojb o) (ohi o) (ohT o) x pos.1 = x (Ψ S o pos).1 := by
  obtain ⟨y, hy⟩ := pos
  cases y with
  | inl y => rfl
  | inr m => rfl

/-- the fibre of a Y-point (`none` if its copy does not contain `j`) -/
def βj (S : Finset Pm.c.Comp) (j : Fin Pm.c.n) (y : YS Pm.c Pm.mult S) : Option (FibIdx j) :=
  match dec Pm y.1.1 y.1.2.1 with
  | Sum.inl x => if hjb : j.val < x.1.1.1 then
      some ⟨(⟨x.1.1, x.1.2.1⟩, Function.update y.1.1 j none, Function.update y.1.2.2 j 0),
        hjb, by simp, trivFrom_update Pm _ _ j hjb x.2 none, good_update_none _ _ y.2.1 j⟩
    else none
  | Sum.inr _ => none

theorem βj_none_iff (S : Finset Pm.c.Comp) (y : YS Pm.c Pm.mult S) :
    βj S j y = none ↔ ¬ InJ j y.1 := by
  unfold βj
  split
  · next x hx =>
    constructor
    · intro hb ⟨x', hx', hjb'⟩
      rw [hx] at hx'
      cases hx'
      rw [dif_pos hjb'] at hb
      exact absurd hb (by simp)
    · intro hn
      rw [dif_neg]
      exact fun hjb => hn ⟨x, hx, hjb⟩
  · next x hx =>
    refine ⟨fun _ ⟨x', hx', _⟩ => ?_, fun _ => rfl⟩
    rw [hx] at hx'
    cases hx'

theorem βj_of (S : Finset Pm.c.Comp) (y : YS Pm.c Pm.mult S) (x : CopiesB Pm y.1.1)
    (hx : dec Pm y.1.1 y.1.2.1 = Sum.inl x) (hjb : j.val < x.1.1.1) :
    βj S j y = some ⟨(⟨x.1.1, x.1.2.1⟩, Function.update y.1.1 j none, Function.update y.1.2.2 j 0),
      hjb, by simp, trivFrom_update Pm _ _ j hjb x.2 none, good_update_none _ _ y.2.1 j⟩ := by
  unfold βj
  split
  · next x' hx' =>
    rw [hx] at hx'
    cases hx'
    rw [dif_pos hjb]
  · next x' hx' =>
    rw [hx] at hx'
    cases hx'

theorem Ψ_inl (S : Finset Pm.c.Comp) (o : FibIdx j)
    (y : Line (Pm.c.p j) Pm.c.k × Fin (ul o) × ZMod (Pm.c.p j)) (hy) :
    (Ψ S o ⟨Sum.inl y, hy⟩).1 = ⟨Function.update (oi o) j (some y.1),
      enc Pm _ (Sum.inl ⟨⟨ob o, (oρ o, Fin.cast (castL_eq (ob o) (oi o) j (ojb o) (ohi o) y.1) y.2.1)⟩,
        trivFrom_update Pm _ _ j (ojb o) (ohT o) _⟩), Function.update (oσ o) j y.2.2⟩ := rfl

theorem Ψ_inr (S : Finset Pm.c.Comp) (o : FibIdx j) (m : Fin (ul o * gl o)) (hm) :
    (Ψ S o ⟨Sum.inr m, hm⟩).1 = ⟨oi o, enc Pm (oi o) (Sum.inl ⟨⟨ob o, (oρ o,
        Fin.cast (castT_eq (ob o) (oi o) j (ojb o) (ohi o)) m)⟩, ohT o⟩), oσ o⟩ := rfl

theorem βj_of' (S : Finset Pm.c.Comp) (y : YS Pm.c Pm.mult S) (i : Pm.c.Comp) (κ : Fin (Pm.mult i))
    (t : Pm.c.Pt) (hy1 : y.1 = ⟨i, κ, t⟩) (hg : good Pm.c i t) (x : CopiesB Pm i)
    (hx : dec Pm i κ = Sum.inl x) (hjb : j.val < x.1.1.1) :
    βj S j y = some ⟨(⟨x.1.1, x.1.2.1⟩, Function.update i j none, Function.update t j 0),
      hjb, by simp, trivFrom_update Pm _ _ j hjb x.2 none, good_update_none _ _ hg j⟩ := by
  obtain ⟨y1, hg1, hS1⟩ := y
  simp only at hy1
  subst hy1
  unfold βj
  split
  · next x' hx' =>
    simp only at hx'
    rw [hx] at hx'
    cases hx'
    rw [dif_pos hjb]
  · next x' hx' =>
    simp only at hx'
    rw [hx] at hx'
    cases hx'

theorem βj_Ψ (S : Finset Pm.c.Comp) (o : FibIdx j) (pos : YFo S o) : βj S j (Ψ S o pos) = some o := by
  obtain ⟨y, hy⟩ := pos
  cases y with
  | inl y =>
    rw [βj_of' S _ _ _ _ (Ψ_inl S o y hy) (good_update_some _ _ (ohg o) j y.1 y.2.2 hy.2) _
      (dec_enc Pm _ _) (ojb o)]
    congr 1
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show Function.update (Function.update (oi o) j (some y.1)) j none = oi o
      simp only [Function.update_idem]; exact Function.update_eq_self_iff.2 (ohi o).symm
    · show Function.update (Function.update (oσ o) j y.2.2) j 0 = oσ o
      simp only [Function.update_idem]; exact Function.update_eq_self_iff.2 (oσ_j o).symm
  | inr m =>
    rw [βj_of' S _ _ _ _ (Ψ_inr S o m hy) (ohg o) _ (dec_enc Pm _ _) (ojb o)]
    congr 1
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show Function.update (oi o) j none = oi o
      exact Function.update_eq_self_iff.2 (ohi o).symm
    · show Function.update (oσ o) j 0 = oσ o
      exact Function.update_eq_self_iff.2 (oσ_j o).symm

theorem Ψ_injective (S : Finset Pm.c.Comp) (o : FibIdx j) : Function.Injective (Ψ S o) := by
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
  have h1 := congrArg Subtype.val h
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    cases y' with
    | inl y' =>
      obtain ⟨ℓ', κ', s'⟩ := y'
      simp only [Ψ, X_eq_iff] at h1
      obtain ⟨hc, hv, ht⟩ := h1
      have hℓ : ℓ = ℓ' := by
        have := congrFun hc j
        simp only [Function.update_self, Option.some.injEq] at this
        exact this
      subst hℓ
      have hs : s = s' := by
        have := congrFun ht j
        simpa using this
      subst hs
      have he := enc_injective Pm _ (Fin.ext hv)
      simp only [Sum.inl.injEq, Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq,
        true_and] at he
      have hκ : κ = κ' := by
        apply Fin.ext
        have := congrArg Fin.val he
        simpa using this
      subst hκ
      rfl
    | inr m' =>
      simp only [Ψ, X_eq_iff] at h1
      have := congrFun h1.1 j
      rw [Function.update_self, ohi o] at this
      exact absurd this (by simp)
  | inr m =>
    cases y' with
    | inl y' =>
      simp only [Ψ, X_eq_iff] at h1
      have := congrFun h1.1 j
      rw [Function.update_self, ohi o] at this
      exact absurd this.symm (by simp)
    | inr m' =>
      simp only [Ψ, X_eq_iff] at h1
      have he := enc_injective Pm _ (Fin.ext h1.2.1)
      simp only [Sum.inl.injEq, Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq,
        true_and] at he
      have hm : m = m' := by
        apply Fin.ext
        have := congrArg Fin.val he
        simpa using this
      subst hm
      rfl

theorem Ψ_surj (S : Finset Pm.c.Comp) (o : FibIdx j) (y : YS Pm.c Pm.mult S)
    (hy : βj S j y = some o) : ∃ pos, Ψ S o pos = y := by
  obtain ⟨⟨i, κ, t⟩, hg, hS⟩ := y
  dsimp only at hg hS
  rcases hx : dec Pm i κ with x | x
  · by_cases hjb : j.val < x.1.1.1
    · rw [βj_of S ⟨⟨i, κ, t⟩, hg, hS⟩ x hx hjb] at hy
      have ho := Option.some.inj hy
      subst ho
      obtain ⟨⟨b, ρ, κb⟩, hT⟩ := x
      dsimp only at hT hjb hx ⊢
      cases hij : i j with
      | none =>
        have hi' : Function.update i j none = i := Function.update_eq_self_iff.2 hij.symm
        have ht' : Function.update t j 0 = t := Function.update_eq_self_iff.2 ((hg j).2 hij).symm
        have hcast : Pm.Ly.u (cnt Pm.c b.1 i) =
            Pm.Ly.u (lF b (Function.update i j none) - 1) * Pm.Ly.g (lF b (Function.update i j none)) :=
          (congrArg (fun i₀ => Pm.Ly.u (cnt Pm.c b.1 i₀)) hi'.symm).trans
            (castT_eq b (Function.update i j none) j hjb (by simp)).symm
        refine ⟨⟨Sum.inr (Fin.cast hcast κb), ?_⟩, ?_⟩
        · show secE S _ = true
          simp only [secE, oi, hi', decide_eq_true_eq]; exact hS
        · apply Subtype.ext
          show (⟨Function.update i j none, _, Function.update t j 0⟩ : Pm.c.X Pm.mult) = ⟨i, κ, t⟩
          rw [X_eq_iff]
          refine ⟨hi', ?_, ht'⟩
          conv_rhs => rw [← enc_dec Pm i κ, hx]
          exact enc_val_congr Pm hi' b ρ _ _ (by simp) _ _
      | some ℓ =>
        have hcomp : Function.update (Function.update i j none) j (some ℓ) = i := by
          rw [Function.update_idem]; exact Function.update_eq_self_iff.2 hij.symm
        have hcnt : lF b (Function.update i j none) - 1 = cnt Pm.c b.1 i := by
          have := cnt_update_some Pm b.1 (Function.update i j none) j hjb (by simp) ℓ
          rw [hcomp] at this
          unfold lF; omega
        have htj : t j ≠ 0 := fun h0 => by rw [(hg j).1 h0] at hij; exact absurd hij (by simp)
        refine ⟨⟨Sum.inl (ℓ, Fin.cast (congrArg Pm.Ly.u hcnt).symm κb, t j), ?_, ?_⟩, ?_⟩
        · show ℓ ∈ secL S _
          simp only [secL, oi, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hcomp]; exact hS
        · exact htj
        · apply Subtype.ext
          show (⟨Function.update (Function.update i j none) j (some ℓ), _,
            Function.update (Function.update t j 0) j (t j)⟩ : Pm.c.X Pm.mult) = ⟨i, κ, t⟩
          rw [X_eq_iff]
          refine ⟨hcomp, ?_, ?_⟩
          · conv_rhs => rw [← enc_dec Pm i κ, hx]
            exact enc_val_congr Pm hcomp b ρ _ _ (by simp) _ _
          · rw [Function.update_idem]; exact Function.update_eq_self j t
    · have : βj S j ⟨⟨i, κ, t⟩, hg, hS⟩ = none :=
        (βj_none_iff S _).2 fun ⟨x', hx', hjb'⟩ => by
          simp only at hx'; rw [hx] at hx'; cases hx'; exact hjb hjb'
      rw [this] at hy; exact absurd hy (by simp)
  · have : βj S j ⟨⟨i, κ, t⟩, hg, hS⟩ = none :=
      (βj_none_iff S _).2 fun ⟨x', hx', _⟩ => by
        simp only at hx'; rw [hx] at hx'; cases hx'
    rw [this] at hy; exact absurd hy (by simp)

/-- the fibre `o` as a block of Y-points -/
def blockEquiv (S : Finset Pm.c.Comp) (o : FibIdx j) : YFo S o ≃ {y // βj S j y = some o} :=
  Equiv.ofBijective (fun pos => ⟨Ψ S o pos, βj_Ψ S o pos⟩)
    ⟨fun p p' h => Ψ_injective S o (congrArg Subtype.val h),
     fun y => by
      obtain ⟨pos, hpos⟩ := Ψ_surj S o y.1 y.2
      exact ⟨pos, Subtype.ext hpos⟩⟩


/-! ### The comap of `Lj` in Y-coordinates -/

/-- Y-coordinates of `V_S` inside `V` -/
def ψS (S : Finset Pm.c.Comp) : (YS Pm.c Pm.mult S → ℝ) →ₗ[ℝ] Pm.c.V Pm.mult :=
  (Pm.c.VS Pm.mult S).subtype ∘ₗ (φG Pm.c Pm.mult S).toLinearMap

@[simp] theorem ψS_apply (S : Finset Pm.c.Comp) (f : YS Pm.c Pm.mult S → ℝ) :
    ((ψS S f : Pm.c.V Pm.mult) : Pm.c.E Pm.mult) = extG Pm.c Pm.mult S f := rfl

variable (j) in
def Mj (S : Finset Pm.c.Comp) : Submodule ℤ (YS Pm.c Pm.mult S → ℝ) :=
  (Lj j).comap ((ψS S).restrictScalars ℤ)

theorem slice_mem_fibSec (S : Finset Pm.c.Comp) (o : FibIdx j) (f : YS Pm.c Pm.mult S → ℝ) :
    slice j (ob o) (oρ o) (oi o) (oσ o) (ojb o) (ohi o) (ohT o) (extG Pm.c Pm.mult S f) ∈
      fibSec (Pm.c.p j) Pm.c.k (ul o) (gl o) (secL S o) (secE S o) := by
  rw [mem_fibSec]
  refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ s => ?_, fun he m => ?_⟩
  · simp only [slice_inl]
    exact ((mem_V _ _ _).1 (extG_memV _ _ S f) _ _ (oσ o) j).1 (by simp)
  · rw [slice_inl]
    apply extG_supp
    simpa [secL] using hℓ
  · rw [slice_inr]
    apply extG_supp
    simpa [secE] using he

theorem slice_extG (S : Finset Pm.c.Comp) (o : FibIdx j) (f : YS Pm.c Pm.mult S → ℝ) :
    slice j (ob o) (oρ o) (oi o) (oσ o) (ojb o) (ohi o) (ohT o) (extG Pm.c Pm.mult S f) =
      extF (Pm.c.p j) Pm.c.k (ul o) (gl o) (secL S o) (secE S o) (fun pos => f (Ψ S o pos)) := by
  have := fibSec_eq_zero _ _ _ _ _ _
    (slice j (ob o) (oρ o) (oi o) (oσ o) (ojb o) (ohi o) (ohT o) (extG Pm.c Pm.mult S f) -
      extF (Pm.c.p j) Pm.c.k (ul o) (gl o) (secL S o) (secE S o) (fun pos => f (Ψ S o pos)))
    (sub_mem (slice_mem_fibSec S o f) (extF_mem _ _ _ _ _ _ _)) (fun pos => by
      rw [PiLp.sub_apply, slice_Ψ, extG_Y, extF_Y, sub_self])
  exact sub_eq_zero.1 this

theorem slice_const (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.E Pm.mult)
    (hx : x ∈ Pm.c.V Pm.mult) (j' : Fin Pm.c.n) (hj' : i j' = none) :
    slice j b ρ i σ hjb hi hT x = slice j b ρ i (Function.update σ j' 0) hjb hi hT x := by
  rw [mem_V] at hx
  ext y
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    rw [slice_inl, slice_inl]
    by_cases h : j' = j
    · subst h; rw [Function.update_idem]
    · rw [Function.update_comm h]
      symm
      exact (hx _ _ _ j').2 (by rw [Function.update_of_ne h]; exact hj') 0
  | inr m =>
    rw [slice_inr, slice_inr]
    exact ((hx _ _ _ j').2 hj' 0).symm

theorem slice_sum (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.E Pm.mult)
    (hx : x ∈ Pm.c.V Pm.mult) (j' : Fin Pm.c.n) (hj' : i j' ≠ none) :
    ∑ s, slice j b ρ i (Function.update σ j' s) hjb hi hT x = 0 := by
  rw [mem_V] at hx
  have hne : j' ≠ j := fun h => by subst h; exact hj' hi
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s₀⟩ := y
    simp only [slice_inl]
    rw [Finset.sum_congr rfl fun s _ => by rw [Function.update_comm hne]]
    exact (hx _ _ _ j').1 (by rw [Function.update_of_ne hne]; exact hj')
  | inr m =>
    simp only [slice_inr]
    exact (hx _ _ _ j').1 hj'

theorem slice_all (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.E Pm.mult)
    (hx : x ∈ Pm.c.V Pm.mult)
    (hY : ∀ σ, good Pm.c i σ → slice j b ρ i σ hjb hi hT x ∈
      fibLatQ (Pm.c.p j) Pm.c.k (lF b i) (Pm.Ly.u (lF b i - 1)) (Pm.Ly.g (lF b i)) (Pm.Ly.s (lF b i))) :
    ∀ σ, slice j b ρ i σ hjb hi hT x ∈
      fibLatQ (Pm.c.p j) Pm.c.k (lF b i) (Pm.Ly.u (lF b i - 1)) (Pm.Ly.g (lF b i)) (Pm.Ly.s (lF b i)) := by
  refine pt_induction Pm.c (Finset.univ.filter (fun j' => i j' ≠ none)) _ (fun σ hσ => ?_)
    (fun σ j' hj' h => ?_) (fun σ j' hj' hσ h => ?_)
  · exact hY σ fun j' => by have := hσ j'; simp at this; exact this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj'
    rw [slice_const b ρ i σ hjb hi hT x hx j' hj']; exact h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hs := slice_sum b ρ i σ hjb hi hT x hx j' hj'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (Pm.c.p j')))] at hs
    have h0 : Function.update σ j' 0 = σ := by rw [← hσ]; exact Function.update_eq_self j' σ
    rw [h0, add_eq_zero_iff_eq_neg] at hs
    rw [hs]
    exact neg_mem (Submodule.sum_mem _ fun s hs' => h s (Finset.ne_of_mem_erase hs'))

theorem InJ_sigma (w w' : Pm.c.X Pm.mult)
    (h : (⟨w.1, w.2.1⟩ : Σ i, Fin (Pm.mult i)) = ⟨w'.1, w'.2.1⟩) : InJ j w ↔ InJ j w' := by
  obtain ⟨w1, w2, w3⟩ := w
  obtain ⟨w1', w2', w3'⟩ := w'
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h2⟩ := h
  cases eq_of_heq h2
  exact Iff.rfl

theorem mem_Mj (S : Finset Pm.c.Comp) (f : YS Pm.c Pm.mult S → ℝ) :
    f ∈ Mj j S ↔ (∀ o : FibIdx j, (fun pos => f (Ψ S o pos)) ∈
      MF (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o)) ∧
      (∀ y, βj S j y = none → ∃ m : ℤ, f y = m) := by
  constructor
  · intro hf
    have hf' : ψS S f ∈ Lj j := hf
    refine ⟨fun o => ?_, fun y hy => ?_⟩
    · have := hf'.1 (ob o) (oρ o) (oi o) (oσ o) (ojb o) (ohi o) (ohT o)
      rw [ψS_apply, slice_extG] at this
      exact this
    · obtain ⟨m, hm⟩ := hf'.2 y.1 ((βj_none_iff S y).1 hy)
      rw [ψS_apply, extG_Y] at hm
      exact ⟨m, hm⟩
  · rintro ⟨h1, h2⟩
    show ψS S f ∈ Lj j
    refine ⟨fun b ρ i σ hjb hi hT => ?_, fun z hz => ?_⟩
    · refine slice_all b ρ i hjb hi hT _ (ψS S f).2 (fun σ' hσ' => ?_) σ
      let o : FibIdx j := ⟨(⟨b, ρ⟩, i, σ'), hjb, hi, hT, hσ'⟩
      show slice j (ob o) (oρ o) (oi o) (oσ o) (ojb o) (ohi o) (ohT o) (extG Pm.c Pm.mult S f) ∈ _
      rw [slice_extG]
      exact h1 o
    · rw [ψS_apply, extG_apply]
      rw [LatY.isInt_iff]
      refine Subring.sum_mem _ fun y _ => ?_
      by_cases hv : vecG Pm.c Pm.mult y.1 z = 0
      · rw [hv, mul_zero]; exact Subring.zero_mem _
      · have hs := vecG_supp Pm.c Pm.mult y.1 z hv
        have hn : ¬ InJ j y.1 := fun h => hz ((InJ_sigma z y.1 hs).2 h)
        obtain ⟨m, hm⟩ := h2 y ((βj_none_iff S y).2 hn)
        refine Subring.mul_mem _ ((LatY.isInt_iff _).1 ⟨m, hm⟩) ((LatY.isInt_iff _).1 (vecG_int _ _ _ _))

theorem Mj_sandwich (S : Finset Pm.c.Comp) :
    (∀ f ∈ Zpi (YS Pm.c Pm.mult S), (qj Pm j : ℝ) • f ∈ Mj j S) ∧
      (∀ f ∈ Mj j S, (qj Pm j : ℝ) • f ∈ Zpi (YS Pm.c Pm.mult S)) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · show ψS S ((qj Pm j : ℝ) • f) ∈ Lj j
    rw [map_smul]
    exact natsmul_mem _ (Zint_le_Lj j _
      (show ψS S f ∈ Pm.c.Zint Pm.mult from (extG_Zint _ _ S f).1 hf)) _
  · rw [extG_Zint]
    have := Lj_le j _ hf
    intro z
    obtain ⟨m, hm⟩ := this z
    refine ⟨m, ?_⟩
    rw [map_smul]
    exact hm

theorem Mj_lat (S : Finset Pm.c.Comp) : ∃ _ : DiscreteTopology (Mj j S), IsZLattice ℝ (Mj j S) :=
  sandwich _ _ _ (qj_pos Pm j) (Mj_sandwich S).1 (Mj_sandwich S).2

theorem covol_Mj (S : Finset Pm.c.Comp) :
    ZLattice.covolume (Mj j S) = ∏ o : FibIdx j,
      ZLattice.covolume (MF (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o)) := by
  classical
  obtain ⟨_, _⟩ := Mj_lat (j := j) S
  let M : ∀ a : Option (FibIdx j), Submodule ℤ ({y // βj S j y = a} → ℝ) := fun a =>
    match a with
    | none => Zpi _
    | some o => (MF (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o)).comap
        ((LinearEquiv.funCongrLeft ℝ ℝ (blockEquiv S o)).toLinearMap.restrictScalars ℤ)
  have hM : ∀ a, ∃ _ : DiscreteTopology (M a), IsZLattice ℝ (M a) := by
    intro a
    cases a with
    | none => exact ⟨inferInstance, inferInstance⟩
    | some o =>
      obtain ⟨_, _⟩ := MF_lat (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o)
      have := instIsZLatticeComap ℝ
        (MF (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o))
        (LinearEquiv.funCongrLeft ℝ ℝ (blockEquiv S o)).toContinuousLinearEquiv
      exact zlat_of_eq (L' := ZLattice.comap ℝ _
        (LinearEquiv.funCongrLeft ℝ ℝ (blockEquiv S o)).toContinuousLinearEquiv.toLinearMap) rfl
  haveI : ∀ a, DiscreteTopology (M a) := fun a => (hM a).fst
  haveI : ∀ a, IsZLattice ℝ (M a) := fun a => (hM a).snd
  rw [covol_blocks (βj S j) M (Mj j S) (fun f => by
    rw [mem_Mj, Option.forall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_Zpi _).2 fun y => h2 y.1 y.2, fun o => h1 o⟩
    · rintro ⟨h2, h1⟩
      exact ⟨fun o => h1 o, fun y hy => (mem_Zpi _).1 h2 ⟨y, hy⟩⟩)]
  rw [Fintype.prod_option]
  have hnone : ZLattice.covolume (M none) = 1 := covol_Zpi _
  rw [hnone, one_mul]
  refine Finset.prod_congr rfl fun o _ => ?_
  obtain ⟨_, _⟩ := MF_lat (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o)
  exact covol_reindex (blockEquiv S o).symm _ (M (some o)) (fun g => Iff.rfl)

/-! ### The per-point metric terms -/

variable (j) in
def lineVal (l : ℕ) (ℓ : Line (Pm.c.p j) Pm.c.k) (κn : ℕ) : ℝ :=
  if h : κn < Pm.Ly.u (l - 1) then
    ψF (Pm.c.p j) Pm.c.k (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Sum.inl (ℓ, ⟨κn, h⟩, 0)) +
      Real.log (fibScale (Pm.c.p j) Pm.c.k l (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Pm.Ly.s l)
        (Sum.inl (ℓ, ⟨κn, h⟩, 0)))
  else 0

variable (j) in
def trivVal (l : ℕ) (mn : ℕ) : ℝ :=
  if h : mn < Pm.Ly.u (l - 1) * Pm.Ly.g l then
    ψF (Pm.c.p j) Pm.c.k (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Sum.inr ⟨mn, h⟩) +
      Real.log (fibScale (Pm.c.p j) Pm.c.k l (Pm.Ly.u (l - 1)) (Pm.Ly.g l) (Pm.Ly.s l)
        (Sum.inr ⟨mn, h⟩))
  else 0

variable (j) in
/-- the share of the prime `j` in the metric of a point -/
def phiJ (z : Pm.c.X Pm.mult) : ℝ :=
  match dec Pm z.1 z.2.1 with
  | Sum.inl x => if j.val < x.1.1.1 then
      (match z.1 j with
        | some ℓ => lineVal j (lF x.1.1 (Function.update z.1 j none)) ℓ x.1.2.2.val
        | none => trivVal j (lF x.1.1 z.1) x.1.2.2.val)
    else 0
  | Sum.inr _ => 0

theorem phiJ_of (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) (t : Pm.c.Pt) (x : CopiesB Pm i)
    (hx : dec Pm i κ = Sum.inl x) (hjb : j.val < x.1.1.1) :
    phiJ j ⟨i, κ, t⟩ = (match i j with
        | some ℓ => lineVal j (lF x.1.1 (Function.update i j none)) ℓ x.1.2.2.val
        | none => trivVal j (lF x.1.1 i) x.1.2.2.val) := by
  unfold phiJ
  split
  · next x' hx' =>
    simp only at hx'
    rw [hx] at hx'
    cases hx'
    rw [if_pos hjb]
  · next x' hx' =>
    simp only at hx'
    rw [hx] at hx'
    cases hx'

theorem phiJ_eq_zero (z : Pm.c.X Pm.mult) (hz : ¬ InJ j z) : phiJ j z = 0 := by
  unfold phiJ
  split
  · next x hx =>
    rw [if_neg]
    exact fun hjb => hz ⟨x, hx, hjb⟩
  · rfl

theorem phiJ_Ψ (S : Finset Pm.c.Comp) (o : FibIdx j) (pos : YFo S o) :
    phiJ j (Ψ S o pos).1 = ψF (Pm.c.p j) Pm.c.k (ul o) (gl o) pos.1 +
      Real.log (fibScale (Pm.c.p j) Pm.c.k (ll o) (ul o) (gl o) (sl o) pos.1) := by
  obtain ⟨y, hy⟩ := pos
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    rw [Ψ_inl, phiJ_of _ _ _ _ (dec_enc Pm _ _) (ojb o)]
    simp only [Function.update_self, Function.update_idem]
    rw [Function.update_eq_self_iff.2 (ohi o).symm]
    simp only [lineVal, Fin.coe_cast]
    rw [dif_pos κ.2]
    have h1 : ψF (Pm.c.p j) Pm.c.k (ul o) (gl o) (Sum.inl (ℓ, κ, s)) =
        ψF (Pm.c.p j) Pm.c.k (ul o) (gl o) (Sum.inl (ℓ, κ, 0)) := rfl
    rw [h1, fibScale_inl (Pm.c.p j) Pm.c.k (ll o) (ul o) (gl o) (sl o) ℓ κ s 0]
  | inr m =>
    rw [Ψ_inr, phiJ_of _ _ _ _ (dec_enc Pm _ _) (ojb o)]
    simp only [ohi o]
    simp only [trivVal, Fin.coe_cast]
    rw [dif_pos m.2]

theorem phiJ_t (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) (t t' : Pm.c.Pt) :
    phiJ j ⟨i, κ, t⟩ = phiJ j ⟨i, κ, t'⟩ := by
  rcases hx : dec Pm i κ with x | x
  · by_cases hjb : j.val < x.1.1.1
    · rw [phiJ_of i κ t x hx hjb, phiJ_of i κ t' x hx hjb]
    · have hn : ∀ t₀ : Pm.c.Pt, ¬ InJ j ⟨i, κ, t₀⟩ := fun t₀ ⟨x', hx', hjb'⟩ => by
        simp only at hx'; rw [hx] at hx'; cases hx'; exact hjb hjb'
      rw [phiJ_eq_zero _ (hn t), phiJ_eq_zero _ (hn t')]
  · have hn : ∀ t₀ : Pm.c.Pt, ¬ InJ j ⟨i, κ, t₀⟩ := fun t₀ ⟨x', hx', _⟩ => by
      simp only at hx'; rw [hx] at hx'; cases hx'
    rw [phiJ_eq_zero _ (hn t), phiJ_eq_zero _ (hn t')]

theorem sum_phiJ (S : Finset Pm.c.Comp) :
    ∑ y : YS Pm.c Pm.mult S, phiJ j y.1 = ∑ o : FibIdx j, ∑ pos : YFo S o,
      (ψF (Pm.c.p j) Pm.c.k (ul o) (gl o) pos.1 +
        Real.log (fibScale (Pm.c.p j) Pm.c.k (ll o) (ul o) (gl o) (sl o) pos.1)) := by
  rw [← Fintype.sum_fiberwise (βj S j) (fun y => phiJ j y.1), Fintype.sum_option]
  have h0 : ∀ y : {y // βj S j y = none}, phiJ j y.1.1 = 0 :=
    fun y => phiJ_eq_zero _ ((βj_none_iff S y.1).1 y.2)
  simp only [h0, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← (blockEquiv S o).sum_comp]
  refine Finset.sum_congr rfl fun pos _ => ?_
  exact phiJ_Ψ S o pos


/-! ### The glued lattice in Y-coordinates -/

def MΛ (S : Finset Pm.c.Comp) : Submodule ℤ (YS Pm.c Pm.mult S → ℝ) :=
  (Λtot Pm).comap ((ψS S).restrictScalars ℤ)

theorem qj_coprime (i j : Fin Pm.c.n) (h : i ≠ j) : Nat.Coprime (qj Pm i) (qj Pm j) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (Pm.c.prime i) (Pm.c.prime j)).2
    (fun he => h (Pm.c.inj he)))

theorem MΛ_eq (S : Finset Pm.c.Comp) : MΛ S = crtLat (qj Pm) (fun j => Mj j S) Finset.univ := by
  ext f
  show ψS S f ∈ Λtot Pm ↔ _
  rw [mem_crtLat]
  have hZ : ∀ n : ℕ, (n : ℝ) • ψS S f ∈ Pm.c.Zint Pm.mult ↔ (n : ℝ) • f ∈ Zpi _ := by
    intro n
    rw [← map_smul, extG_Zint]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hZ _).1 h1, fun j _ => ?_⟩
    show ψS S _ ∈ Lj j
    rw [map_smul]; exact h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨(hZ _).2 h1, fun j => ?_⟩
    have := h2 j (Finset.mem_univ j)
    have h' : ψS S ((((∏ j' ∈ Finset.univ.erase j, qj Pm j' : ℕ)) : ℝ) • f) ∈ Lj j := this
    rwa [map_smul] at h'

theorem MΛ_covol (S : Finset Pm.c.Comp) :
    (∃ (_ : DiscreteTopology (MΛ S)) (_ : IsZLattice ℝ (MΛ S)),
      ZLattice.covolume (MΛ S) = ∏ j, ZLattice.covolume (Mj j S)) := by
  rw [MΛ_eq]
  exact crt (fun j => qj_pos Pm j) qj_coprime (fun j => (Mj_sandwich S).1)
    (fun j => (Mj_sandwich S).2) Finset.univ

/-! ### Section covolumes in Y-coordinates -/

theorem secCovol_eq (Γ : Submodule ℤ (Pm.c.V Pm.mult)) (S : Finset Pm.c.Comp)
    [DiscreteTopology (Γ.comap ((ψS S).restrictScalars ℤ))]
    [IsZLattice ℝ (Γ.comap ((ψS S).restrictScalars ℤ))] :
    Pm.c.secCovol Pm.mult Γ S = ZLattice.covolume (Γ.comap ((ψS S).restrictScalars ℤ)) *
      √(Matrix.gram ℝ (fun y : YS Pm.c Pm.mult S => vecG Pm.c Pm.mult y.1)).det := by
  let ips : InnerProductSpace ℝ ↥(Pm.c.VS Pm.mult S) := inferInstance
  have h := @covol_ips _ _ ips _ _ _ _ _ (φG Pm.c Pm.mult S)
    (Γ.comap ((Pm.c.VS Pm.mult S).subtype.restrictScalars ℤ))
    (Γ.comap ((ψS S).restrictScalars ℤ)) _ _ (fun f => Iff.rfl)
  refine h.trans (congrArg (fun G => _ * √(Matrix.det G)) ?_)
  ext y y'
  show inner ℝ (extG Pm.c Pm.mult S (Pi.single y 1)) (extG Pm.c Pm.mult S (Pi.single y' 1)) = _
  rw [extG_single, extG_single]
  rfl

/-! ### The metric -/

variable (Pm) in
def logτ (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) : ℝ :=
  ∑ j, phiJ j ⟨i, κ, 0⟩ - ψG Pm.c Pm.mult ⟨i, κ, 0⟩

variable (Pm) in
def τ (d : ℕ) (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) : ℝ :=
  ((d : ℝ) * vball d) ^ ((1 : ℝ) / d) * Real.exp (logτ Pm i κ)

theorem τ_pos (d : ℕ) (hdv : 0 < (d : ℝ) * vball d) (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) :
    0 < τ Pm d i κ := mul_pos (Real.rpow_pos_of_pos hdv _) (Real.exp_pos _)

theorem scaleV_symm_ψS (τ' : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ' i κ ≠ 0)
    (S : Finset Pm.c.Comp) (f : YS Pm.c Pm.mult S → ℝ) :
    (scaleV τ' hτ).symm (ψS S f) = ψS S (diagEquiv (fun y : YS Pm.c Pm.mult S => (τ' y.1.1 y.1.2.1)⁻¹)
      (fun y => inv_ne_zero (hτ _ _)) f) := by
  apply Subtype.ext
  ext z
  rw [scaleV_symm_apply, scaleE_apply, ψS_apply, ψS_apply, extG_apply, extG_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [diagEquiv_apply]
  by_cases hv : vecG Pm.c Pm.mult y.1 z = 0
  · simp [hv]
  · have hs := vecG_supp Pm.c Pm.mult y.1 z hv
    have : τ' z.1 z.2.1 = τ' y.1.1 y.1.2.1 :=
      congrArg (fun a : Σ i, Fin (Pm.mult i) => τ' a.1 a.2) hs
    rw [this]; ring

set_option synthInstance.maxHeartbeats 200000 in
theorem secCovol_GammaT (d : ℕ) (hdv : 0 < (d : ℝ) * vball d) (S : Finset Pm.c.Comp) :
    Pm.c.secCovol Pm.mult (GammaT Pm (τ Pm d) (fun i κ => (τ_pos d hdv i κ).ne')) S =
      ((d : ℝ) * vball d) ^ ((Fintype.card (YS Pm.c Pm.mult S) : ℝ) / d) *
        Real.exp ((∑ j : Fin Pm.c.n, ∑ o : FibIdx j,
          Hfib (Pm.c.p j) Pm.c.k (ll o) (ul o) (gl o) (sl o) (secL S o) (secE S o)) / 2) := by
  classical
  have hτ : ∀ i κ, τ Pm d i κ ≠ 0 := fun i κ => (τ_pos d hdv i κ).ne'
  obtain ⟨_, _, hcovΛ⟩ := MΛ_covol (Pm := Pm) S
  set D := diagEquiv (fun y : YS Pm.c Pm.mult S => (τ Pm d y.1.1 y.1.2.1)⁻¹)
    (fun y => inv_ne_zero (hτ _ _)) with hD
  have hM : (GammaT Pm (τ Pm d) hτ).comap ((ψS S).restrictScalars ℤ) =
      ZLattice.comap ℝ (MΛ S) D.toContinuousLinearEquiv.toLinearMap := by
    ext f
    show ψS S f ∈ GammaT Pm (τ Pm d) hτ ↔ ψS S (D f) ∈ Λtot Pm
    rw [GammaT_eq]
    show (scaleV (τ Pm d) hτ).symm (ψS S f) ∈ Λtot Pm ↔ _
    rw [scaleV_symm_ψS]
  have := instIsZLatticeComap ℝ (MΛ S) D.toContinuousLinearEquiv
  obtain ⟨_, _⟩ := zlat_of_eq hM
  rw [secCovol_eq]
  have hcovM : ZLattice.covolume ((GammaT Pm (τ Pm d) hτ).comap ((ψS S).restrictScalars ℤ)) =
      ZLattice.covolume (MΛ S) * ∏ y : YS Pm.c Pm.mult S, τ Pm d y.1.1 y.1.2.1 := by
    rw [covol_comap_equiv D (MΛ S) _ (fun f => by rw [hM]; rfl), hD, det_diagEquiv,
      Finset.prod_inv_distrib, abs_inv, div_inv_eq_mul,
      abs_of_pos (Finset.prod_pos fun y _ => τ_pos d hdv _ _)]
  rw [hcovM, hcovΛ]
  -- Gram part
  have hdet0 : (Matrix.gram ℝ (fun y : YS Pm.c Pm.mult S => vecG Pm.c Pm.mult y.1)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.2 (vecG_linIndep _ _ S)
  have hdpos : 0 < (Matrix.gram ℝ (fun y : YS Pm.c Pm.mult S => vecG Pm.c Pm.mult y.1)).det :=
    lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm hdet0)
  have hsq : √(Matrix.gram ℝ (fun y : YS Pm.c Pm.mult S => vecG Pm.c Pm.mult y.1)).det =
      Real.exp (∑ y : YS Pm.c Pm.mult S, ψG Pm.c Pm.mult y.1) := by
    rw [← half_log_det_gramG, ← Real.log_sqrt hdpos.le, Real.exp_log (Real.sqrt_pos.2 hdpos)]
  -- the fibre covolumes
  have hMF : ∀ j : Fin Pm.c.n, ZLattice.covolume (Mj j S) = Real.exp (∑ o : FibIdx j,
      Real.log (ZLattice.covolume (MF (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o)
        (secL S o) (secE S o)))) := by
    intro j
    rw [covol_Mj, Real.exp_sum]
    refine Finset.prod_congr rfl fun o _ => ?_
    obtain ⟨_, _⟩ := MF_lat (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o) (secL S o) (secE S o)
    rw [Real.exp_log (ZLattice.covolume_pos _ _)]
  -- the metric
  have hτprod : ∏ y : YS Pm.c Pm.mult S, τ Pm d y.1.1 y.1.2.1 =
      ((d : ℝ) * vball d) ^ ((Fintype.card (YS Pm.c Pm.mult S) : ℝ) / d) *
        Real.exp (∑ y : YS Pm.c Pm.mult S, logτ Pm y.1.1 y.1.2.1) := by
    simp only [τ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdv.le]
    congr 2
    ring
  simp only [hMF, hτprod, hsq, ← Real.exp_sum]
  rw [show ∀ A X B C : ℝ, A * (X * B) * C = X * (A * B * C) from fun A X B C => by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  -- the exponent
  have hlog : ∀ y : YS Pm.c Pm.mult S, logτ Pm y.1.1 y.1.2.1 =
      ∑ j, phiJ j y.1 - ψG Pm.c Pm.mult y.1 := by
    rintro ⟨⟨i, κ, t⟩, _, _⟩
    simp only [logτ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact phiJ_t i κ 0 t
  simp only [hlog, Finset.sum_sub_distrib]
  have hswap : ∑ y : YS Pm.c Pm.mult S, ∑ j, phiJ j y.1 = ∑ j, ∑ y : YS Pm.c Pm.mult S, phiJ j y.1 :=
    Finset.sum_comm
  rw [hswap]
  simp only [sum_phiJ]
  rw [Finset.sum_div]
  have hH : ∀ j : Fin Pm.c.n, (∑ o : FibIdx j, Hfib (Pm.c.p j) Pm.c.k (ll o) (ul o) (gl o) (sl o)
      (secL S o) (secE S o)) / 2 = ∑ o : FibIdx j, (∑ pos : YFo S o,
        (ψF (Pm.c.p j) Pm.c.k (ul o) (gl o) pos.1 +
          Real.log (fibScale (Pm.c.p j) Pm.c.k (ll o) (ul o) (gl o) (sl o) pos.1)) +
        Real.log (ZLattice.covolume (MF (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o)
          (secL S o) (secE S o)))) := by
    intro j
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Hfib_decomp (Pm.c.p j) Pm.c.k (ul o) (gl o) (ll o) (sl o)]
    ring
  simp only [hH, Finset.sum_add_distrib]
  ring

end LatSec
end SpherePack
