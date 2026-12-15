import SpherePack.Setup
import SpherePack.SPAux28

/-!
# One prime: regular representations and the fibre lattice (§5, Proposition 5.3)

Component coordinates of the fibre of a prime `p` (group `A = (ZMod p)^k`): `u` copies of every line
`ℓ` (functions `f_{ℓ,κ}` on `ZMod p`, sum zero; the line acts by translation by `lin ℓ a`) and `u g` trivial
copies. A function `F` on a quotient `(ZMod p)^v` (dual subspace `D`) is written `F(x) = c + ∑_{ℓ ⊆ D} f_ℓ(ℓ(x))`
(`c` = mean, `f_ℓ` = fibre mean minus `c`), so `|F|² = p^v c² + p^{v-1} ∑ |f_ℓ|²`.

* `Λ(v, λ)`: `ℤ^{(ZMod p)^v}`, constant part scaled by `p^{λ/2}`, its complement by `p^{-λ/(2(p^v-1))}`;
  `Λ⁻(v)`: sum-zero integer functions scaled by `p^{-v/(2(p^v-1))}` (§5, before Lemma 5.2).
* fibre lattice (proof of Proposition 5.3; `l = 1` as in the proof of Proposition 7.2): layer `l = 1` (`g = 1`, `s = k`): `u` copies of `Λ(k, k-1/2)`; layer `l ≥ 2`:
  `h = ⌈u g/p^{k-s}⌉` copies are split along `(ZMod p)^s ⊕ 𝔽_{p^{k-s}}` into the graph subspaces
  `{(x, c·i(x))}` and the vertical one, `u g` of the graph subspaces get one trivial copy each with
  `Λ(s, s-1/4)`, all other pieces get `Λ⁻`, the `u - h` unsplit copies get `Λ⁻(k)`.

`fibLatQ` is the rational lattice (before the metric), `fibScale` the diagonal metric scaling (constant on
each line copy and each trivial copy), `Hfib = 2 log covol` of the sections of the scaled lattice.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SP

variable (p k : ℕ) [Fact p.Prime]

/-- fibre coordinates: line copies `(ℓ, κ, t)` and trivial copies -/
abbrev FibX (u g : ℕ) := (Line p k × Fin u × ZMod p) ⊕ Fin (u * g)
abbrev FibE (u g : ℕ) := EuclideanSpace ℝ (FibX p k u g)

instance (u g : ℕ) : DecidableEq (FibX p k u g) := Classical.decEq _

/-- the section subspace: lines in `𝓛` (all copies), trivial copies iff `e`, sum zero along `t` -/
def fibSec (u g : ℕ) (𝓛 : Finset (Line p k)) (e : Bool) : Submodule ℝ (FibE p k u g) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧
    (∀ ℓ ∉ 𝓛, ∀ κ t, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (e = false → ∀ m, x (Sum.inr m) = 0)}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ t => ?_, fun he m => ?_⟩
    · simp [Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ]
    · simp [hx2 ℓ hℓ κ t, hy2 ℓ hℓ κ t]
    · simp [hx3 he m, hy3 he m]
  zero_mem' := by
    refine ⟨fun ℓ κ => ?_, fun ℓ _ κ t => ?_, fun _ m => ?_⟩ <;> simp
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ t => ?_, fun he m => ?_⟩
    · simp [← Finset.mul_sum, hx1 ℓ κ]
    · simp [hx2 ℓ hℓ κ t]
    · simp [hx3 he m]

/-- reference lattice: integer points with sum zero along `t` -/
def fibR (u g : ℕ) : Submodule ℤ (FibE p k u g) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (∀ y, ∃ m : ℤ, x y = m)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_⟩
    · simp [Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ]
    · obtain ⟨a, ha⟩ := hx2 z; obtain ⟨b, hb⟩ := hy2 z
      exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := by
    refine ⟨fun ℓ κ => by simp, fun z => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_⟩
    · simp [← Finset.mul_sum, hx1 ℓ κ]
    · obtain ⟨a, ha⟩ := hx2 z
      exact ⟨c * a, by simp [ha]⟩

/-- the rational fibre lattice of the proof of Proposition 5.3 (layer `l`, `u` copies, growth `g`, graph dimension `s`) -/
def fibLatQ (l u g s : ℕ) : Submodule ℤ (FibE p k u g) := SPAux.fibLatQ' p k l u g s

/-- the metric scaling of §5 (before Lemma 5.2) transported to fibre coordinates -/
def fibScale (l u g s : ℕ) : FibX p k u g → ℝ := SPAux.fibScale' p k l u g s

/-- the scaled fibre lattice -/
def fibLat (l u g s : ℕ) : Submodule ℤ (FibE p k u g) :=
  (fibLatQ p k l u g s).map
    ((LinearMap.pi (fun y => (fibScale p k l u g s y) • LinearMap.proj y) :
        (FibX p k u g → ℝ) →ₗ[ℝ] (FibX p k u g → ℝ)).restrictScalars ℤ |>.comp
      (WithLp.linearEquiv 2 ℤ (FibX p k u g → ℝ)).toLinearMap |> fun f =>
        (WithLp.linearEquiv 2 ℤ (FibX p k u g → ℝ)).symm.toLinearMap.comp f)

/-- `H_{j,l}(𝓛, e) = 2 log covol (fibLat ∩ fibSec 𝓛 e)` -/
def Hfib (l u g s : ℕ) (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  2 * Real.log (ZLattice.covolume (E := ↥(fibSec p k u g 𝓛 e))
    ((fibLat p k l u g s).comap ((fibSec p k u g 𝓛 e).subtype.restrictScalars ℤ))
    MeasureTheory.volume)

/-- translation by `a` on the fibre coordinates -/
def fibTransl (u g : ℕ) (a : Fin k → ZMod p) : FibX p k u g ≃ FibX p k u g where
  toFun
    | Sum.inl (ℓ, κ, t) => Sum.inl (ℓ, κ, t + lin ℓ a)
    | Sum.inr m => Sum.inr m
  invFun
    | Sum.inl (ℓ, κ, t) => Sum.inl (ℓ, κ, t - lin ℓ a)
    | Sum.inr m => Sum.inr m
  left_inv := by
    intro y; rcases y with ⟨ℓ, κ, t⟩ | m <;> simp
  right_inv := by
    intro y; rcases y with ⟨ℓ, κ, t⟩ | m <;> simp

/-! ### Facts used by the global construction -/

lemma fibR_le (l u g s : ℕ) : ∀ x ∈ fibR p k u g, x ∈ fibLatQ p k l u g s :=
  SPAux.fibR_le' p k l u g s

lemma fibLatQ_le (l u g s : ℕ) : ∀ x ∈ fibLatQ p k l u g s, ((p : ℝ) ^ k) • x ∈ fibR p k u g :=
  SPAux.fibLatQ_le' p k l u g s

lemma fibLatQ_transl (l u g s : ℕ) (a : Fin k → ZMod p) (x : FibE p k u g)
    (hx : x ∈ fibLatQ p k l u g s) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u g a) x ∈ fibLatQ p k l u g s :=
  SPAux.fibLatQ_transl' p k l u g s a x hx

lemma fibScale_pos (l u g s : ℕ) (y : FibX p k u g) : 0 < fibScale p k l u g s y :=
  SPAux.fibScale_pos' p k l u g s y

lemma fibScale_inl (l u g s : ℕ) (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScale p k l u g s (Sum.inl (ℓ, κ, t)) = fibScale p k l u g s (Sum.inl (ℓ, κ, t')) :=
  SPAux.fibScale_inl' p k l u g s ℓ κ t t'

lemma Hfib_eq (l u g s : ℕ) (𝓛 : Finset (Line p k)) (e : Bool) :
    Hfib p k l u g s 𝓛 e =
      SPAux.HfibG p k u g (SPAux.fibLatQ' p k l u g s) (SPAux.fibScale' p k l u g s) 𝓛 e := rfl

/-! ### Proposition 5.3: the section bound (5.5) -/

/-- the right-hand side of (5.5) (`η = 1/4`; for `l = 1`, `u` times (5.4)) -/
def rhs9 (l u g s : ℕ) (Cerr : ℝ) (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  let A' : ℝ := (p : ℝ) ^ k - 1
  let t : ℝ := 𝓛.card / Fintype.card (Line p k)
  let Lp : ℝ := Real.log p
  let z : ℝ := if l = 1 then k + 1 / 4 else 2 * s - 1 / 4
  let ee : ℝ := if e then 1 else 0
  let E : ℝ := if l = 1 then 1 / 8 * u * Lp * t * (1 - t)
    else -Cerr * k * ((⌈(u * g : ℝ) / (p : ℝ) ^ (k - s)⌉₊ : ℝ) / u) * u * A' * Lp * min t (1 - t)
  u * A' * (t * Real.log (1 / t)) + u * g * Lp * (z * ee * (1 - t) + 1 / 4 * (1 - ee) * t) + E

/-- Lemmas 5.1, 5.2 and Proposition 5.3 (for `l = 1`, (5.4)). -/
theorem lemma3 : ∃ (p₀ : ℕ) (Cerr : ℝ), 0 ≤ Cerr ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p → 16 ≤ k →
    (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) → ∀ l u g s : ℕ, 1 ≤ l → 1 ≤ u →
    (l = 1 → g = 1 ∧ s = k) → (2 ≤ l → 2 ≤ s ∧ 2 * s ≤ k ∧ 1 ≤ g ∧
      (⌈(u * g : ℝ) / (p : ℝ) ^ (k - s)⌉₊ : ℝ) ≤ u) →
    (Hfib p k l u g s Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9 p k l u g s Cerr 𝓛 e ≤ Hfib p k l u g s 𝓛 e :=
  SPAux.lemma3A

end SP
end SpherePack
