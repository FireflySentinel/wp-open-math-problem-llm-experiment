import SpherePack.SP
import SpherePack.LatGen

/-!
# The fibre of one prime in Y-coordinates (auxiliary for `Lat.lean`)

Y-points of a section `(𝓛, e)` of `FibX p k u g`: the line points `(ℓ, κ, t)` with `ℓ ∈ 𝓛`, `t ≠ 0`,
and, if `e`, all trivial points. `extF` maps functions on the Y-points isomorphically onto
`fibSec p k u g 𝓛 e`. Under it `Hfib` splits into a sum over the Y-points of a local metric term and
`2 log covol (MF …)`, where `MF` is `fibLatQ ∩ fibSec` in Y-coordinates.
-/

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack
namespace LatFib
open LatGen SP

variable (p k : ℕ) [Fact p.Prime] (u g : ℕ)

def yF (𝓛 : Finset (Line p k)) (e : Bool) : FibX p k u g → Prop
  | Sum.inl x => x.1 ∈ 𝓛 ∧ x.2.2 ≠ 0
  | Sum.inr _ => e = true

instance (𝓛 : Finset (Line p k)) (e : Bool) : DecidablePred (yF p k u g 𝓛 e) := fun y =>
  match y with
  | Sum.inl x => inferInstanceAs (Decidable (x.1 ∈ 𝓛 ∧ x.2.2 ≠ 0))
  | Sum.inr _ => inferInstanceAs (Decidable (e = true))

abbrev YF (𝓛 : Finset (Line p k)) (e : Bool) := {y : FibX p k u g // yF p k u g 𝓛 e y}

/-- the vectors of the Y-points -/
def vF : FibX p k u g → FibE p k u g
  | Sum.inl x => EuclideanSpace.single (Sum.inl x) 1 -
      EuclideanSpace.single (Sum.inl (x.1, x.2.1, 0)) 1
  | Sum.inr m => EuclideanSpace.single (Sum.inr m) 1

theorem vF_inl_inl (ℓ : Line p k) (κ : Fin u) (t : ZMod p) (ℓ' : Line p k) (κ' : Fin u)
    (t' : ZMod p) :
    vF p k u g (Sum.inl (ℓ, κ, t)) (Sum.inl (ℓ', κ', t')) =
      (if ℓ' = ℓ ∧ κ' = κ ∧ t' = t then 1 else 0) - (if ℓ' = ℓ ∧ κ' = κ ∧ t' = 0 then 1 else 0) := by
  simp [vF, EuclideanSpace.single_apply]

theorem vF_inl_inr (x : Line p k × Fin u × ZMod p) (m : Fin (u * g)) :
    vF p k u g (Sum.inl x) (Sum.inr m) = 0 := by
  simp [vF, EuclideanSpace.single_apply]

theorem vF_inr_inl (m : Fin (u * g)) (x : Line p k × Fin u × ZMod p) :
    vF p k u g (Sum.inr m) (Sum.inl x) = 0 := by
  simp [vF, EuclideanSpace.single_apply]

theorem vF_inr_inr (m m' : Fin (u * g)) :
    vF p k u g (Sum.inr m) (Sum.inr m') = if m' = m then 1 else 0 := by
  simp [vF, EuclideanSpace.single_apply]

theorem mem_fibSec (𝓛 : Finset (Line p k)) (e : Bool) (x : FibE p k u g) :
    x ∈ fibSec p k u g 𝓛 e ↔
    (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧
    (∀ ℓ ∉ 𝓛, ∀ κ t, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (e = false → ∀ m, x (Sum.inr m) = 0) :=
  Iff.rfl

variable {p k u g}

theorem vF_mem {𝓛 : Finset (Line p k)} {e : Bool} (y : YF p k u g 𝓛 e) :
    vF p k u g y.1 ∈ fibSec p k u g 𝓛 e := by
  obtain ⟨y, hy⟩ := y
  rw [mem_fibSec]
  cases y with
  | inl x =>
    obtain ⟨ℓ, κ, t⟩ := x
    obtain ⟨hl, ht⟩ := hy
    refine ⟨fun ℓ' κ' => ?_, fun ℓ' hl' κ' t' => ?_, fun _ m => vF_inl_inr p k u g _ m⟩
    · simp only [vF_inl_inl]
      rw [Finset.sum_sub_distrib]
      by_cases h : ℓ' = ℓ ∧ κ' = κ
      · simp [h]
      · have h1 : ∀ t'' : ZMod p, ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t'' = t) := fun t'' h' => h ⟨h'.1, h'.2.1⟩
        have h2 : ∀ t'' : ZMod p, ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t'' = 0) := fun t'' h' => h ⟨h'.1, h'.2.1⟩
        simp only [h1, h2, if_false, Finset.sum_const_zero, sub_zero]
    · have : ℓ' ≠ ℓ := fun h => hl' (h ▸ hl)
      simp [vF_inl_inl, this]
  | inr m =>
    refine ⟨fun ℓ' κ' => by simp [vF_inr_inl], fun ℓ' _ κ' t' => vF_inr_inl p k u g m _,
      fun he => ?_⟩
    simp [yF] at hy; rw [hy] at he; exact absurd he (by decide)

theorem vF_Y {𝓛 : Finset (Line p k)} {e : Bool} (y y' : YF p k u g 𝓛 e) :
    vF p k u g y.1 y'.1 = if y = y' then 1 else 0 := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨y', hy'⟩ := y'
  cases y with
  | inl x =>
    obtain ⟨ℓ, κ, t⟩ := x
    cases y' with
    | inl x' =>
      obtain ⟨ℓ', κ', t'⟩ := x'
      have ht' : t' ≠ 0 := hy'.2
      rw [vF_inl_inl]
      have h0 : ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t' = 0) := fun h => ht' h.2.2
      rw [if_neg h0, sub_zero]
      simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq]
      by_cases h : ℓ' = ℓ ∧ κ' = κ ∧ t' = t
      · rw [if_pos h, if_pos ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩)]
    | inr m' => simp [vF_inl_inr]
  | inr m =>
    cases y' with
    | inl x' => simp [vF_inr_inl]
    | inr m' =>
      rw [vF_inr_inr]
      simp only [Subtype.mk.injEq, Sum.inr.injEq]
      by_cases h : m' = m
      · simp [h]
      · rw [if_neg h, if_neg (Ne.symm h)]

variable (p k u g)

/-- the extension from Y-points -/
def extF (𝓛 : Finset (Line p k)) (e : Bool) : (YF p k u g 𝓛 e → ℝ) →ₗ[ℝ] FibE p k u g :=
  Fintype.linearCombination ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1)

theorem extF_apply (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ)
    (w : FibX p k u g) : extF p k u g 𝓛 e f w = ∑ y, f y * vF p k u g y.1 w := by
  simp [extF, Fintype.linearCombination_apply]

theorem extF_mem (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ) :
    extF p k u g 𝓛 e f ∈ fibSec p k u g 𝓛 e := by
  rw [extF, Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (vF_mem y)

theorem extF_Y (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ) (y : YF p k u g 𝓛 e) :
    extF p k u g 𝓛 e f y.1 = f y := by
  rw [extF_apply]
  simp [vF_Y]

theorem extF_single (𝓛 : Finset (Line p k)) (e : Bool) (y : YF p k u g 𝓛 e) :
    extF p k u g 𝓛 e (Pi.single y 1) = vF p k u g y.1 := by
  rw [extF, Fintype.linearCombination_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp

theorem fibSec_eq_zero (𝓛 : Finset (Line p k)) (e : Bool) (x : FibE p k u g)
    (hx : x ∈ fibSec p k u g 𝓛 e) (h : ∀ y : YF p k u g 𝓛 e, x y.1 = 0) : x = 0 := by
  rw [mem_fibSec] at hx
  ext w
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  cases w with
  | inl x' =>
    obtain ⟨ℓ, κ, t⟩ := x'
    by_cases hl : ℓ ∈ 𝓛
    · by_cases ht : t = 0
      · subst ht
        have hs := hx.1 ℓ κ
        rwa [Finset.sum_eq_single (0 : ZMod p)
          (fun t' _ ht' => h ⟨Sum.inl (ℓ, κ, t'), hl, ht'⟩) (by simp)] at hs
      · exact h ⟨Sum.inl (ℓ, κ, t), hl, ht⟩
    · exact hx.2.1 ℓ hl κ t
  | inr m =>
    cases e with
    | true => exact h ⟨Sum.inr m, rfl⟩
    | false => exact hx.2.2 rfl m

/-- the isomorphism from Y-coordinates onto the section space -/
def φF (𝓛 : Finset (Line p k)) (e : Bool) : (YF p k u g 𝓛 e → ℝ) ≃ₗ[ℝ] fibSec p k u g 𝓛 e :=
  LinearEquiv.ofBijective ((extF p k u g 𝓛 e).codRestrict _ (extF_mem p k u g 𝓛 e))
    ⟨fun f f' hff' => by
      have h := congrArg Subtype.val hff'
      simp only [LinearMap.codRestrict_apply] at h
      funext y
      rw [← extF_Y p k u g 𝓛 e f y, ← extF_Y p k u g 𝓛 e f' y, h],
     fun x => by
      refine ⟨fun y => (x : FibE p k u g) y.1, Subtype.ext ?_⟩
      simp only [LinearMap.codRestrict_apply]
      have := fibSec_eq_zero p k u g 𝓛 e (extF p k u g 𝓛 e (fun y => (x : FibE p k u g) y.1) - x)
        (sub_mem (extF_mem p k u g 𝓛 e _) x.2) (fun y => by simp [extF_Y])
      exact sub_eq_zero.1 this⟩

@[simp] theorem φF_apply (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ) :
    (φF p k u g 𝓛 e f : FibE p k u g) = extF p k u g 𝓛 e f := rfl

theorem vF_linIndep (𝓛 : Finset (Line p k)) (e : Bool) :
    LinearIndependent ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc y
  have := congrArg (fun w : FibE p k u g => w y.1) hc
  simp only at this
  rw [← extF_Y p k u g 𝓛 e c y, extF, Fintype.linearCombination_apply]
  simpa using this

/-! ### Integrality -/

theorem isInt_iff (x : ℝ) : (∃ m : ℤ, x = m) ↔ x ∈ (Int.castRingHom ℝ).range := by
  simp [RingHom.mem_range, eq_comm]

theorem vF_int (y w : FibX p k u g) : ∃ m : ℤ, vF p k u g y w = m := by
  cases y with
  | inl x =>
    obtain ⟨ℓ, κ, t⟩ := x
    cases w with
    | inl x' =>
      obtain ⟨ℓ', κ', t'⟩ := x'
      rw [vF_inl_inl]
      refine ⟨(if ℓ' = ℓ ∧ κ' = κ ∧ t' = t then 1 else 0) -
        (if ℓ' = ℓ ∧ κ' = κ ∧ t' = 0 then 1 else 0), ?_⟩
      push_cast; split_ifs <;> simp
    | inr m => exact ⟨0, by simp [vF_inl_inr]⟩
  | inr m =>
    cases w with
    | inl x => exact ⟨0, by simp [vF_inr_inl]⟩
    | inr m' => exact ⟨if m' = m then 1 else 0, by rw [vF_inr_inr]; push_cast; split_ifs <;> simp⟩

theorem extF_R (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ) (hf : f ∈ Zpi _) :
    extF p k u g 𝓛 e f ∈ fibR p k u g := by
  refine ⟨((mem_fibSec p k u g 𝓛 e _).1 (extF_mem p k u g 𝓛 e f)).1, fun w => ?_⟩
  rw [extF_apply, isInt_iff]
  refine Subring.sum_mem _ fun y _ => Subring.mul_mem _ ?_ ?_
  · exact (isInt_iff _).1 ((mem_Zpi f).1 hf y)
  · exact (isInt_iff _).1 (vF_int p k u g y.1 w)

variable (l s : ℕ)

/-- `fibLatQ ∩ fibSec` in Y-coordinates -/
def MF (𝓛 : Finset (Line p k)) (e : Bool) : Submodule ℤ (YF p k u g 𝓛 e → ℝ) :=
  (fibLatQ p k l u g s).comap ((extF p k u g 𝓛 e).restrictScalars ℤ)

theorem mem_MF (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ) :
    f ∈ MF p k u g l s 𝓛 e ↔ extF p k u g 𝓛 e f ∈ fibLatQ p k l u g s := Iff.rfl

theorem MF_lat (𝓛 : Finset (Line p k)) (e : Bool) :
    ∃ _ : DiscreteTopology (MF p k u g l s 𝓛 e), IsZLattice ℝ (MF p k u g l s 𝓛 e) := by
  have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  refine sandwich (Zpi _) _ (p ^ k) hpk (fun f hf => ?_) (fun f hf => ?_)
  · rw [mem_MF, map_smul]
    have := fibR_le p k l u g s _ (extF_R p k u g 𝓛 e f hf)
    exact natsmul_mem _ this _
  · have h := fibLatQ_le p k l u g s _ hf
    rw [mem_Zpi]
    intro y
    obtain ⟨m, hm⟩ := h.2 y.1
    refine ⟨m, ?_⟩
    rw [← hm]
    push_cast
    simp [extF_Y]

/-! ### The scaling -/

theorem mem_fibLat (x : FibE p k u g) : x ∈ fibLat p k l u g s ↔
    ∃ v ∈ fibLatQ p k l u g s, ∀ y, x y = fibScale p k l u g s y * v y := by
  unfold fibLat
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, fun y => rfl⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    ext y
    rw [h]
    rfl

theorem fibScale_eq_of_vF_ne (y w : FibX p k u g) (h : vF p k u g y w ≠ 0) :
    fibScale p k l u g s w = fibScale p k l u g s y := by
  cases y with
  | inl x =>
    obtain ⟨ℓ, κ, t⟩ := x
    cases w with
    | inl x' =>
      obtain ⟨ℓ', κ', t'⟩ := x'
      rw [vF_inl_inl] at h
      by_cases h' : ℓ' = ℓ ∧ κ' = κ
      · obtain ⟨rfl, rfl⟩ := h'
        exact fibScale_inl p k l u g s _ _ _ _
      · have h1 : ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t' = t) := fun h'' => h' ⟨h''.1, h''.2.1⟩
        have h2 : ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t' = 0) := fun h'' => h' ⟨h''.1, h''.2.1⟩
        simp [h1, h2] at h
    | inr _ => exact absurd (vF_inl_inr p k u g _ _) h
  | inr m =>
    cases w with
    | inl _ => exact absurd (vF_inr_inl p k u g _ _) h
    | inr m' =>
      rw [vF_inr_inr] at h
      by_cases hm : m' = m
      · rw [hm]
      · simp [hm] at h

/-- `fibLat ∩ fibSec` in Y-coordinates -/
def MZF (𝓛 : Finset (Line p k)) (e : Bool) : Submodule ℤ (YF p k u g 𝓛 e → ℝ) :=
  (fibLat p k l u g s).comap ((extF p k u g 𝓛 e).restrictScalars ℤ)

theorem mem_MZF (𝓛 : Finset (Line p k)) (e : Bool) (f : YF p k u g 𝓛 e → ℝ) :
    f ∈ MZF p k u g l s 𝓛 e ↔
      diagEquiv (fun y : YF p k u g 𝓛 e => (fibScale p k l u g s y.1)⁻¹)
        (fun y => inv_ne_zero (fibScale_pos p k l u g s y.1).ne') f ∈ MF p k u g l s 𝓛 e := by
  show extF p k u g 𝓛 e f ∈ fibLat p k l u g s ↔ _
  rw [mem_fibLat, mem_MF]
  have hd : (diagEquiv (fun y : YF p k u g 𝓛 e => (fibScale p k l u g s y.1)⁻¹)
      (fun y => inv_ne_zero (fibScale_pos p k l u g s y.1).ne') f) =
      fun y => (fibScale p k l u g s y.1)⁻¹ * f y := rfl
  rw [hd]
  have key : ∀ w, extF p k u g 𝓛 e f w = fibScale p k l u g s w *
      extF p k u g 𝓛 e (fun y => (fibScale p k l u g s y.1)⁻¹ * f y) w := by
    intro w
    rw [extF_apply, extF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : vF p k u g y.1 w = 0
    · simp [h]
    · rw [fibScale_eq_of_vF_ne p k u g l s y.1 w h]
      have := (fibScale_pos p k l u g s y.1).ne'
      field_simp
  constructor
  · rintro ⟨v, hv, h⟩
    have : v = extF p k u g 𝓛 e (fun y => (fibScale p k l u g s y.1)⁻¹ * f y) := by
      ext w
      have h1 := h w
      rw [key w] at h1
      exact (mul_left_cancel₀ (fibScale_pos p k l u g s w).ne' h1).symm
    rw [← this]; exact hv
  · intro h
    exact ⟨_, h, key⟩


/-! ### Gram blocks and the decomposition of `Hfib` -/

/-- Gram determinant of one line copy -/
def detLineF (ℓ : Line p k) (κ : Fin u) : ℝ :=
  (Matrix.gram ℝ (fun t : {t : ZMod p // t ≠ 0} => vF p k u g (Sum.inl (ℓ, κ, t.1)))).det

theorem detLineF_pos (ℓ : Line p k) (κ : Fin u) : 0 < detLineF p k u g ℓ κ := by
  have hli := (vF_linIndep p k u g Finset.univ true).comp
    (fun t : {t : ZMod p // t ≠ 0} =>
      (⟨Sum.inl (ℓ, κ, t.1), Finset.mem_univ _, t.2⟩ : YF p k u g Finset.univ true))
    (fun a b h => by
      have := congrArg Subtype.val h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      exact Subtype.ext this.2.2)
  have h0 : detLineF p k u g ℓ κ ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.2 hli
  exact lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm h0)

/-- the per-point share of the Gram determinant -/
def ψF : FibX p k u g → ℝ
  | Sum.inl x => Real.log (detLineF p k u g x.1 x.2.1) /
      (2 * Fintype.card {t : ZMod p // t ≠ 0})
  | Sum.inr _ => 0

/-- block of a coordinate -/
def blkF : FibX p k u g → (Line p k × Fin u) ⊕ Fin (u * g)
  | Sum.inl x => Sum.inl (x.1, x.2.1)
  | Sum.inr m => Sum.inr m

theorem vF_supp (y w : FibX p k u g) (h : vF p k u g y w ≠ 0) : blkF p k u g w = blkF p k u g y := by
  cases y with
  | inl x =>
    obtain ⟨ℓ, κ, t⟩ := x
    cases w with
    | inl x' =>
      obtain ⟨ℓ', κ', t'⟩ := x'
      rw [vF_inl_inl] at h
      by_cases h' : ℓ' = ℓ ∧ κ' = κ
      · obtain ⟨rfl, rfl⟩ := h'; rfl
      · have h1 : ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t' = t) := fun h'' => h' ⟨h''.1, h''.2.1⟩
        have h2 : ¬ (ℓ' = ℓ ∧ κ' = κ ∧ t' = 0) := fun h'' => h' ⟨h''.1, h''.2.1⟩
        simp [h1, h2] at h
    | inr _ => exact absurd (vF_inl_inr p k u g _ _) h
  | inr m =>
    cases w with
    | inl _ => exact absurd (vF_inr_inl p k u g _ _) h
    | inr m' =>
      rw [vF_inr_inr] at h
      by_cases hm : m' = m
      · rw [hm]
      · simp [hm] at h

theorem inner_eq_sum (v w : FibE p k u g) : inner ℝ v w = ∑ z, v z * w z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem vF_orth (y y' : FibX p k u g) (h : blkF p k u g y ≠ blkF p k u g y') :
    inner ℝ (vF p k u g y) (vF p k u g y') = 0 := by
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_contra hz
  have h1 := vF_supp p k u g y z (left_ne_zero_of_mul hz)
  have h2 := vF_supp p k u g y' z (right_ne_zero_of_mul hz)
  exact h (h1.symm.trans h2)

theorem sum_fiber_const {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (β : ι → α)
    (G : ι → ℝ) (c : α → ℝ) (h : ∀ i, G i = c (β i)) :
    ∑ i, G i = ∑ a, (Fintype.card {i // β i = a} : ℝ) * c a := by
  rw [← Fintype.sum_fiberwise β G]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun (i : {i // β i = a}) _ => (h i.1).trans (by rw [i.2])]
  simp

theorem half_log_det_gram (𝓛 : Finset (Line p k)) (e : Bool) :
    Real.log (Matrix.gram ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1)).det / 2 =
      ∑ y : YF p k u g 𝓛 e, ψF p k u g y.1 := by
  classical
  set β : YF p k u g 𝓛 e → (Line p k × Fin u) ⊕ Fin (u * g) := fun y => blkF p k u g y.1
  rw [det_gram_blocks _ β (fun i j hij => vF_orth p k u g i.1 j.1 hij)]
  -- each block
  have hc0 : (Fintype.card {t : ZMod p // t ≠ 0} : ℝ) ≠ 0 := by
    have : 0 < Fintype.card {t : ZMod p // t ≠ 0} :=
      Fintype.card_pos_iff.2 ⟨⟨1, one_ne_zero⟩⟩
    exact_mod_cast this.ne'
  have hblk : ∀ a, (Fintype.card {i // β i = a} : ℝ) *
      (match a with
        | Sum.inl x => Real.log (detLineF p k u g x.1 x.2) / (2 * Fintype.card {t : ZMod p // t ≠ 0})
        | Sum.inr _ => 0) =
      Real.log (Matrix.gram ℝ (fun i : {i // β i = a} => vF p k u g i.1.1)).det / 2 ∧
      0 < (Matrix.gram ℝ (fun i : {i // β i = a} => vF p k u g i.1.1)).det := by
    intro a
    cases a with
    | inl x =>
      obtain ⟨ℓ, κ⟩ := x
      by_cases hl : ℓ ∈ 𝓛
      · let f : {t : ZMod p // t ≠ 0} → {i // β i = Sum.inl (ℓ, κ)} :=
          fun t => ⟨⟨Sum.inl (ℓ, κ, t.1), hl, t.2⟩, rfl⟩
        have hf : Function.Bijective f := by
          refine ⟨fun a b hab => ?_, fun y => ?_⟩
          · have := congrArg (fun z => z.1.1) hab
            simp only [f, Sum.inl.injEq, Prod.mk.injEq] at this
            exact Subtype.ext this.2.2
          · obtain ⟨⟨w, hw⟩, hβ⟩ := y
            cases w with
            | inl x' =>
              obtain ⟨ℓ', κ', t'⟩ := x'
              simp only [β, blkF, Sum.inl.injEq, Prod.mk.injEq] at hβ
              obtain ⟨rfl, rfl⟩ := hβ
              exact ⟨⟨t', hw.2⟩, rfl⟩
            | inr m => simp [β, blkF] at hβ
        let F := Equiv.ofBijective f hf
        have hcard : Fintype.card {i // β i = Sum.inl (ℓ, κ)} = Fintype.card {t : ZMod p // t ≠ 0} :=
          (Fintype.card_congr F).symm
        have hdet : (Matrix.gram ℝ (fun i : {i // β i = Sum.inl (ℓ, κ)} => vF p k u g i.1.1)).det =
            detLineF p k u g ℓ κ := by
          rw [← Matrix.det_submatrix_equiv_self F]
          rfl
        refine ⟨?_, by rw [hdet]; exact detLineF_pos p k u g ℓ κ⟩
        simp only
        rw [hcard, hdet]
        field_simp
      · have : IsEmpty {i // β i = Sum.inl (ℓ, κ)} := ⟨fun ⟨⟨w, hw⟩, hβ⟩ => by
          cases w with
          | inl x' =>
            simp only [β, blkF, Sum.inl.injEq, Prod.mk.injEq] at hβ
            exact hl (hβ.1 ▸ hw.1)
          | inr m => simp [β, blkF] at hβ⟩
        simp [Matrix.det_isEmpty]
    | inr m =>
      have hg1 : Matrix.gram ℝ (fun i : {i // β i = Sum.inr m} => vF p k u g i.1.1) = 1 := by
        ext i j
        obtain ⟨⟨wi, hwi⟩, hi⟩ := i
        obtain ⟨⟨wj, hwj⟩, hj⟩ := j
        cases wi with
        | inl _ => simp [β, blkF] at hi
        | inr mi =>
          cases wj with
          | inl _ => simp [β, blkF] at hj
          | inr mj =>
            simp only [β, blkF, Sum.inr.injEq] at hi hj
            subst hi; subst hj
            simp [Matrix.gram, vF, Matrix.one_apply]
      simp [hg1]
  rw [Real.log_prod (fun a _ => (hblk a).2.ne'), Finset.sum_div]
  rw [sum_fiber_const β (fun y => ψF p k u g y.1) (fun a => match a with
        | Sum.inl x => Real.log (detLineF p k u g x.1 x.2) / (2 * Fintype.card {t : ZMod p // t ≠ 0})
        | Sum.inr _ => 0) (fun y => by
          obtain ⟨w, hw⟩ := y
          cases w <;> rfl)]
  exact Finset.sum_congr rfl fun a _ => ((hblk a).1).symm

variable (l s : ℕ)

theorem Hfib_decomp (𝓛 : Finset (Line p k)) (e : Bool) :
    Hfib p k l u g s 𝓛 e = 2 * (∑ y : YF p k u g 𝓛 e,
      (ψF p k u g y.1 + Real.log (fibScale p k l u g s y.1)) +
      Real.log (ZLattice.covolume (MF p k u g l s 𝓛 e))) := by
  classical
  obtain ⟨_, _⟩ := MF_lat p k u g l s 𝓛 e
  set D := diagEquiv (fun y : YF p k u g 𝓛 e => (fibScale p k l u g s y.1)⁻¹)
    (fun y => inv_ne_zero (fibScale_pos p k l u g s y.1).ne') with hD
  have hMZ : MZF p k u g l s 𝓛 e = ZLattice.comap ℝ (MF p k u g l s 𝓛 e)
      D.toContinuousLinearEquiv.toLinearMap := by
    ext f; rw [mem_MZF]; rfl
  obtain ⟨_, _⟩ := zlat_of_eq hMZ
  set Φ := (φF p k u g 𝓛 e).toContinuousLinearEquiv
  set Lsec := (fibLat p k l u g s).comap ((fibSec p k u g 𝓛 e).subtype.restrictScalars ℤ)
  have hL : Lsec = ZLattice.comap ℝ (MZF p k u g l s 𝓛 e) Φ.symm.toLinearMap := by
    ext x
    show (x : FibE p k u g) ∈ fibLat p k l u g s ↔
      extF p k u g 𝓛 e ((φF p k u g 𝓛 e).symm x) ∈ fibLat p k l u g s
    rw [← φF_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨_, _⟩ := zlat_of_eq hL
  have hcov := covol_eq_covol_comap_mul MeasureTheory.volume Φ Lsec
  have hcomap : ZLattice.comap ℝ Lsec Φ.toLinearMap = MZF p k u g l s 𝓛 e := by
    ext f; rfl
  rw [hcomap] at hcov
  have hMZcov : ZLattice.covolume (MZF p k u g l s 𝓛 e) =
      ZLattice.covolume (MF p k u g l s 𝓛 e) * ∏ y : YF p k u g 𝓛 e, fibScale p k l u g s y.1 := by
    rw [covol_comap_equiv D (MF p k u g l s 𝓛 e) _ (mem_MZF p k u g l s 𝓛 e), hD, det_diagEquiv,
      Finset.prod_inv_distrib, abs_inv, div_inv_eq_mul,
      abs_of_pos (Finset.prod_pos fun y _ => fibScale_pos p k l u g s y.1)]
  have hgram : MeasureTheory.volume.real (fundamentalDomain ((Pi.basisFun ℝ _).map Φ.toLinearEquiv)) =
      √(Matrix.gram ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1)).det := by
    rw [volume_real_fd_eq_sqrt_det_gram]
    congr 2
    ext y y'
    simp only [Matrix.gram, Matrix.of_apply, Basis.map_apply, Pi.basisFun_apply,
      Submodule.coe_inner]
    show inner ℝ (extF p k u g 𝓛 e (Pi.single y 1)) (extF p k u g 𝓛 e (Pi.single y' 1)) = _
    rw [extF_single, extF_single]
  rw [hgram, hMZcov] at hcov
  unfold Hfib
  show 2 * Real.log (ZLattice.covolume Lsec) = _
  have hdet := (Matrix.posSemidef_gram ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1)).det_nonneg
  have hdet0 : (Matrix.gram ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.2 (vF_linIndep p k u g 𝓛 e)
  have hdpos : 0 < (Matrix.gram ℝ (fun y : YF p k u g 𝓛 e => vF p k u g y.1)).det :=
    lt_of_le_of_ne hdet (Ne.symm hdet0)
  have hMF := ZLattice.covolume_pos (MF p k u g l s 𝓛 e) MeasureTheory.volume
  have hprod : 0 < ∏ y : YF p k u g 𝓛 e, fibScale p k l u g s y.1 :=
    Finset.prod_pos fun y _ => fibScale_pos p k l u g s y.1
  rw [hcov, Real.log_mul (mul_pos hMF hprod).ne' (Real.sqrt_pos.2 hdpos).ne',
    Real.log_mul hMF.ne' hprod.ne', Real.log_sqrt hdet, half_log_det_gram,
    Real.log_prod (fun y _ => (fibScale_pos p k l u g s y.1).ne'), Finset.sum_add_distrib]
  ring

end LatFib
end SpherePack
