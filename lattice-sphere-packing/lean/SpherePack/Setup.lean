import SpherePack.Defs
import SpherePack.SetupDim

/-!
# The global component model (§2; beginning of §4)

Primes `p j` (`j : Fin n`), the group `G = ∏_j (ZMod p_j)^k`. A *component* chooses, for every prime,
the trivial character (`none`) or a line `ℓ` through the origin of the dual of `(ZMod p)^k`
(`some ℓ`, represented by its canonical vector, first non-zero coordinate `1`); `a` acts on the line
`ℓ` through the linear form `lin ℓ a = ∑ ℓ_i a_i`.

Given a multiplicity function `mult` on components, the space `V mult` consists of the functions on
`X = Σ i, Fin (mult i) × Pt` (`Pt = ∀ j, ZMod (p j)`) that are sum-zero in `t_j` for every `j` which is
non-trivial in `i`, and independent of `t_j` for every trivial `j`. The component `i` is
`ℚ^{mult i} ⊗ ⨂_{j non-trivial} (sum-zero functions on ZMod p_j)`, of dimension `a_i · mult i`,
`a_i = ∏_{j non-trivial} (p_j - 1)`; `G` acts on it by translating `t_j` by `lin (i j) (a j)`.
-/

open Module Real
noncomputable section
namespace SpherePack

/-- canonical representatives of the lines through the origin of `(ZMod q)^k`:
non-zero vectors whose first non-zero coordinate is `1` -/
def IsCanonical {q k : ℕ} (v : Fin k → ZMod q) : Prop :=
  ∃ i : Fin k, v i = 1 ∧ ∀ i' : Fin k, i' < i → v i' = 0

/-- lines through the origin of the dual of `(ZMod q)^k` -/
abbrev Line (q k : ℕ) := {v : Fin k → ZMod q // IsCanonical v}

instance (q k : ℕ) : DecidablePred (@IsCanonical q k) := fun _ => Classical.dec _

/-- the linear form of a line -/
def lin {q k : ℕ} (ℓ : Line q k) (a : Fin k → ZMod q) : ZMod q := ∑ i, ℓ.1 i * a i

/-- primes and the group dimension `k` -/
structure Config where
  n : ℕ
  p : Fin n → ℕ
  prime : ∀ j, (p j).Prime
  odd : ∀ j, p j ≠ 2
  inj : Function.Injective p
  k : ℕ
  one_le_k : 1 ≤ k

namespace Config
variable (c : Config)

instance (j : Fin c.n) : Fact (c.p j).Prime := ⟨c.prime j⟩

/-- component index -/
abbrev Comp := (j : Fin c.n) → Option (Line (c.p j) c.k)

def allTriv : c.Comp := fun _ => none

def trivSet (i : c.Comp) : Finset (Fin c.n) := Finset.univ.filter (fun j => i j = none)

/-- `a_i = ∏_{j non-trivial} (p_j - 1)` -/
def adim (i : c.Comp) : ℕ := ∏ j ∈ Finset.univ.filter (fun j => i j ≠ none), (c.p j - 1)

/-- `|G| = M = ∏ p_j^k` -/
def M : ℕ := ∏ j, c.p j ^ c.k

abbrev Pt := (j : Fin c.n) → ZMod (c.p j)
/-- the group `G = ∏_j (ZMod p_j)^k` (additive) -/
abbrev Grp := (j : Fin c.n) → Fin c.k → ZMod (c.p j)

/-- translation of component `i` by `a` -/
def shift (i : c.Comp) (a : c.Grp) : c.Pt := fun j =>
  match i j with
  | none => 0
  | some ℓ => lin ℓ (a j)

variable (mult : c.Comp → ℕ)

/-- coordinates -/
abbrev X := Σ i : c.Comp, Fin (mult i) × c.Pt

abbrev E := EuclideanSpace ℝ (c.X mult)

/-- the space `V` -/
def V : Submodule ℝ (c.E mult) where
  carrier := {F | ∀ (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt) (j : Fin c.n),
    (i j ≠ none → ∑ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = 0) ∧
    (i j = none → ∀ s : ZMod (c.p j), F ⟨i, κ, Function.update t j s⟩ = F ⟨i, κ, t⟩)}
  add_mem' := by
    intro F G hF hG i κ t j
    refine ⟨fun h => ?_, fun h s => ?_⟩
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, (hF i κ t j).1 h, (hG i κ t j).1 h,
        add_zero]
    · simp only [PiLp.add_apply, (hF i κ t j).2 h s, (hG i κ t j).2 h s]
  zero_mem' := by
    intro i κ t j
    simp
  smul_mem' := by
    intro a F hF i κ t j
    refine ⟨fun h => ?_, fun h s => ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, (hF i κ t j).1 h, mul_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul, (hF i κ t j).2 h s]

/-- projection of the ambient space onto the coordinates of component `i` -/
def cproj (i : c.Comp) : c.E mult →ₗ[ℝ] c.E mult where
  toFun F := WithLp.toLp 2 (fun x => if x.1 = i then F x else 0)
  map_add' F G := by
    ext x
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' a F := by
    ext x
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

/-- the component subspace `V_i` -/
def compSub (i : c.Comp) : Submodule ℝ (c.V mult) where
  carrier := {x | ∀ i', i' ≠ i → c.cproj mult i' (x : c.E mult) = 0}
  add_mem' := by
    intro x y hx hy i' hi'
    simp [hx i' hi', hy i' hi']
  zero_mem' := by
    intro i' _
    simp
  smul_mem' := by
    intro a x hx i' hi'
    simp [hx i' hi']

/-- `V_S = ⊕_{i ∈ S} V_i` -/
def VS (S : Finset c.Comp) : Submodule ℝ (c.V mult) where
  carrier := {x | ∀ i ∉ S, c.cproj mult i (x : c.E mult) = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by
    intro i _
    simp
  smul_mem' := by
    intro a x hx i hi
    simp [hx i hi]

/-- full-support vectors -/
def full : Set (c.V mult) := {x | ∀ i, c.cproj mult i (x : c.E mult) ≠ 0}

/-- the coordinate permutation by which `a` acts -/
def perm (a : c.Grp) : c.X mult ≃ c.X mult where
  toFun x := ⟨x.1, x.2.1, x.2.2 + c.shift x.1 a⟩
  invFun x := ⟨x.1, x.2.1, x.2.2 - c.shift x.1 a⟩
  left_inv := by
    rintro ⟨i, κ, t⟩
    simp
  right_inv := by
    rintro ⟨i, κ, t⟩
    simp

/-- the action on the ambient space: `(a • F)(x) = F (perm a⁻¹ x)` -/
def actE (a : c.Grp) : c.E mult ≃ₗᵢ[ℝ] c.E mult :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (c.perm mult a)

lemma lin_add {q k : ℕ} (ℓ : Line q k) (a a' : Fin k → ZMod q) :
    lin ℓ (a + a') = lin ℓ a + lin ℓ a' := by
  simp only [lin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma lin_zero {q k : ℕ} (ℓ : Line q k) : lin ℓ 0 = 0 := by
  simp [lin]

lemma shift_add (i : c.Comp) (a a' : c.Grp) : c.shift i (a + a') = c.shift i a + c.shift i a' := by
  funext j
  simp only [shift, Pi.add_apply]
  cases i j <;> simp [lin_add]

lemma shift_zero (i : c.Comp) : c.shift i 0 = 0 := by
  funext j
  simp only [shift, Pi.zero_apply]
  cases i j <;> simp [lin_zero]

lemma actE_apply (a : c.Grp) (F : c.E mult) (x : c.X mult) :
    c.actE mult a F x = F ((c.perm mult a).symm x) := rfl

lemma perm_symm_mk (a : c.Grp) (i : c.Comp) (κ : Fin (mult i)) (t : c.Pt) :
    (c.perm mult a).symm ⟨i, κ, t⟩ = ⟨i, κ, t - c.shift i a⟩ := rfl

lemma actE_mem (a : c.Grp) {F : c.E mult} (hF : F ∈ c.V mult) : c.actE mult a F ∈ c.V mult := by
  intro i κ t j
  have key : ∀ s : ZMod (c.p j), Function.update t j s - c.shift i a =
      Function.update (t - c.shift i a) j (s - c.shift i a j) := by
    intro s
    funext j'
    by_cases h : j' = j
    · subst h
      simp
    · simp [Function.update_of_ne h]
  simp only [actE_apply, perm_symm_mk, key]
  refine ⟨fun h => ?_, fun h s => ?_⟩
  · rw [← (hF i κ (t - c.shift i a) j).1 h]
    exact Fintype.sum_equiv (Equiv.subRight (c.shift i a j)) _ _ (fun s => rfl)
  · rw [(hF i κ (t - c.shift i a) j).2 h (s - c.shift i a j)]

lemma actE_add (a a' : c.Grp) (F : c.E mult) :
    c.actE mult (a + a') F = c.actE mult a (c.actE mult a' F) := by
  ext x
  rcases x with ⟨i, κ, t⟩
  simp only [actE_apply, perm_symm_mk, shift_add, sub_add_eq_sub_sub]

lemma actE_zero (F : c.E mult) : c.actE mult 0 F = F := by
  ext x
  rcases x with ⟨i, κ, t⟩
  simp only [actE_apply, perm_symm_mk, shift_zero, sub_zero]

/-- the action of one group element on `V` -/
def actVe (a : c.Grp) : c.V mult ≃ₗᵢ[ℝ] c.V mult where
  toFun x := ⟨c.actE mult a x, c.actE_mem mult a x.2⟩
  invFun x := ⟨c.actE mult (-a) x, c.actE_mem mult (-a) x.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' t x := by
    apply Subtype.ext
    simp
  left_inv x := by
    apply Subtype.ext
    simp only
    rw [← actE_add, neg_add_cancel, actE_zero]
  right_inv x := by
    apply Subtype.ext
    simp only
    rw [← actE_add, add_neg_cancel, actE_zero]
  norm_map' x := (c.actE mult a).norm_map x

/-- the action on `V` -/
def actV : Multiplicative c.Grp →* (c.V mult ≃ₗᵢ[ℝ] c.V mult) where
  toFun a := c.actVe mult (Multiplicative.toAdd a)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    exact c.actE_zero mult x
  map_mul' a a' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply Subtype.ext
    exact c.actE_add mult _ _ x

lemma actV_apply (a : Multiplicative c.Grp) (x : c.V mult) :
    ((c.actV mult a x : c.V mult) : c.E mult) = c.actE mult (Multiplicative.toAdd a) x := rfl

/-- integer points of `V` -/
def Zint : Submodule ℤ (c.V mult) where
  carrier := {x | ∀ y, ∃ m : ℤ, (x : c.E mult) y = m}
  add_mem' := by
    intro x x' hx hx' y
    obtain ⟨m, hm⟩ := hx y
    obtain ⟨m', hm'⟩ := hx' y
    exact ⟨m + m', by simp [hm, hm']⟩
  zero_mem' := by
    intro y
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro n x hx y
    obtain ⟨m, hm⟩ := hx y
    exact ⟨n * m, by simp [hm]⟩

instance instDecEqX : DecidableEq (c.X mult) := Classical.decEq _
instance instMeasureSpaceE : MeasureTheory.MeasureSpace (c.E mult) := measureSpaceOfInnerProductSpace
instance instMeasureSpaceV : MeasureTheory.MeasureSpace (c.V mult) := measureSpaceOfInnerProductSpace
instance instMeasureSpaceVS (S : Finset c.Comp) : MeasureTheory.MeasureSpace (c.VS mult S) :=
  measureSpaceOfInnerProductSpace

/-- covolume of the section `Γ ∩ V_S` as a lattice in `V_S` -/
def secCovol (Γ : Submodule ℤ (c.V mult)) (S : Finset c.Comp) : ℝ :=
  ZLattice.covolume (E := ↥(c.VS mult S)) (Γ.comap ((c.VS mult S).subtype.restrictScalars ℤ))
    MeasureTheory.volume

/-- `d_S = dim V_S = ∑_{i ∈ S} a_i · mult i` -/
def dS (S : Finset c.Comp) : ℕ := ∑ i ∈ S, c.adim i * mult i

/-- A lattice of rational type (proof of Lemma 2.1): `Γ = T(Γr)` with `Γr` a `G`-invariant lattice between
`N · Zint` and `N⁻¹ · Zint`, and `T` a `G`-equivariant automorphism preserving the components. -/
def IsRatLattice (Γ : Submodule ℤ (c.V mult)) : Prop :=
  ∃ (Γr : Submodule ℤ (c.V mult)) (N : ℕ) (T : c.V mult ≃ₗ[ℝ] c.V mult), 0 < N ∧
    (∀ x ∈ c.Zint mult, (N : ℝ) • x ∈ Γr) ∧ (∀ x ∈ Γr, (N : ℝ) • x ∈ c.Zint mult) ∧
    (∀ a x, x ∈ Γr → c.actV mult a x ∈ Γr) ∧
    (∀ a x, T (c.actV mult a x) = c.actV mult a (T x)) ∧
    (∀ i x, x ∈ c.compSub mult i → T x ∈ c.compSub mult i) ∧
    Γ = Γr.map (T.toLinearMap.restrictScalars ℤ)

/-- the space of one block of coordinates of component `i` -/
abbrev Wc (i : c.Comp) : Submodule ℝ (c.Pt → ℝ) := Dim.W c.p (fun j => i j = none)

/-- `V` splits into the blocks `(i, κ)` -/
def Vequiv : c.V mult ≃ₗ[ℝ] ((q : Σ i : c.Comp, Fin (mult i)) → c.Wc q.1) where
  toFun F q := ⟨fun t => (F : c.E mult) ⟨q.1, q.2, t⟩, fun t j => F.2 q.1 q.2 t j⟩
  map_add' F G := rfl
  map_smul' a F := rfl
  invFun G := ⟨WithLp.toLp 2 (fun x => (G ⟨x.1, x.2.1⟩ : c.Pt → ℝ) x.2.2),
      fun i κ t j => (G ⟨i, κ⟩).2 t j⟩
  left_inv F := by
    apply Subtype.ext
    ext x
    rcases x with ⟨i, κ, t⟩
    rfl
  right_inv G := by
    funext q
    rcases q with ⟨i, κ⟩
    rfl

lemma finrank_V : finrank ℝ (c.V mult) = c.dS mult Finset.univ := by
  rw [(c.Vequiv mult).finrank_eq, Module.finrank_pi_fintype]
  have hW : ∀ i : c.Comp, finrank ℝ (c.Wc i) = c.adim i := by
    intro i
    rw [Dim.finrank_W, adim, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i j = none <;> simp [h]
  simp only [hW, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, dS]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Config
end SpherePack
