import SpherePack.SetupX
import SpherePack.SPLem2
import SpherePack.Digit

/-!
# The fibre lattices of the proof of Proposition 7.2: shared definitions

Fibre of the prime `p` (group `(ZMod p)^k`) over a trivial set `I ∋ j`, `J = I \ {j}`, `l = |I|`: `u = u_J` copies of
every line and `v = u_I` trivial copies. Layer `l = 1`: `u` copies of `Λ(k, k-1/2)` (`v = u`). Front segment
(`2 ≤ l ≤ b_*`): `h = ⌈v/p^{k-s}⌉` copies split into graph subspaces (`(ZMod p)^s ⊕ 𝔽_{p^{k-s}}`), `v` of the graph
subspaces get one trivial copy each with `Λ(s, s - η)`, `η = δ L/log p`, the rest `Λ⁻`. Back segment (`l > b_*`):
`h = ⌈v/(k m_s)⌉` groups of `k` copies replaced by `J_*` of `Digit.digit_quotient`, glued to the `v` trivial
coordinates through `(ℤ/p^s)^v`, trivial part scaled by `p^{z/2}`; the bound for `t > 1/2` uses submodularity
of the section function and transitivity of `𝔽_P^×` on lines.
`L` below is the reference logarithm (`L ≤ log p`).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPX

variable (p k : ℕ) [Fact p.Prime]

/-- fibre coordinates: `u` copies of each line `(ℓ, κ, t)` and `v` trivial copies -/
abbrev FibX (u v : ℕ) := (Line p k × Fin u × ZMod p) ⊕ Fin v
abbrev FibE (u v : ℕ) := EuclideanSpace ℝ (FibX p k u v)

instance (u v : ℕ) : DecidableEq (FibX p k u v) := Classical.decEq _

/-- section subspace -/
def fibSec (u v : ℕ) (𝓛 : Finset (Line p k)) (e : Bool) : Submodule ℝ (FibE p k u v) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧
    (∀ ℓ ∉ 𝓛, ∀ κ t, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (e = false → ∀ m, x (Sum.inr m) = 0)}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ t => ?_, fun he m => ?_⟩
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ, add_zero]
    · simp only [PiLp.add_apply, hx2 ℓ hℓ κ t, hy2 ℓ hℓ κ t, add_zero]
    · simp only [PiLp.add_apply, hx3 he m, hy3 he m, add_zero]
  zero_mem' := by
    refine ⟨fun ℓ κ => ?_, fun ℓ _ κ t => ?_, fun _ m => ?_⟩ <;> simp
  smul_mem' := by
    rintro a x ⟨hx1, hx2, hx3⟩
    refine ⟨fun ℓ κ => ?_, fun ℓ hℓ κ t => ?_, fun he m => ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx1 ℓ κ, mul_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul, hx2 ℓ hℓ κ t, mul_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul, hx3 he m, mul_zero]

/-- reference lattice -/
def fibR (u v : ℕ) : Submodule ℤ (FibE p k u v) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (∀ y, ∃ m : ℤ, x y = m)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_⟩
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ, add_zero]
    · obtain ⟨m, hm⟩ := hx2 z
      obtain ⟨m', hm'⟩ := hy2 z
      exact ⟨m + m', by simp [hm, hm']⟩
  zero_mem' := by
    refine ⟨fun ℓ κ => by simp, fun z => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro a x ⟨hx1, hx2⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_⟩
    · simp only [PiLp.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, hx1 ℓ κ, mul_zero]
    · obtain ⟨m, hm⟩ := hx2 z
      exact ⟨a * m, by simp [hm]⟩

/-- fibre parameters: layer `l`, graph/digit dimension `s`, `δ`, `z`, reference log `L`, front segment? -/
structure FibPar where
  l : ℕ
  s : ℕ
  δ : ℝ
  z : ℝ
  L : ℝ
  front : Bool

/-- the scaled lattice of a rational fibre lattice `Λ` and a diagonal scaling `σ` -/
def scaled (u v : ℕ) (Λ : Submodule ℤ (FibE p k u v)) (σ : FibX p k u v → ℝ) : Submodule ℤ (FibE p k u v) :=
  Λ.map ((LinearMap.pi (fun y => (σ y) • LinearMap.proj y) :
        (FibX p k u v → ℝ) →ₗ[ℝ] (FibX p k u v → ℝ)).restrictScalars ℤ |>.comp
      (WithLp.linearEquiv 2 ℤ (FibX p k u v → ℝ)).toLinearMap |> fun f =>
        (WithLp.linearEquiv 2 ℤ (FibX p k u v → ℝ)).symm.toLinearMap.comp f)

/-- `2 log covol (Λ' ∩ fibSec 𝓛 e)` -/
def Hsec (u v : ℕ) (Λ' : Submodule ℤ (FibE p k u v)) (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  2 * Real.log (ZLattice.covolume (E := ↥(fibSec p k u v 𝓛 e))
    (Λ'.comap ((fibSec p k u v 𝓛 e).subtype.restrictScalars ℤ)) MeasureTheory.volume)

/-- translation by `a` -/
def fibTransl (u v : ℕ) (a : Fin k → ZMod p) : FibX p k u v ≃ FibX p k u v where
  toFun
    | Sum.inl (ℓ, κ, t) => Sum.inl (ℓ, κ, t + lin ℓ a)
    | Sum.inr m => Sum.inr m
  invFun
    | Sum.inl (ℓ, κ, t) => Sum.inl (ℓ, κ, t - lin ℓ a)
    | Sum.inr m => Sum.inr m
  left_inv := by
    intro y
    rcases y with ⟨ℓ, κ, t⟩ | m
    · simp
    · rfl
  right_inv := by
    intro y
    rcases y with ⟨ℓ, κ, t⟩ | m
    · simp
    · rfl

/-- the right-hand side of (4.4) with the coefficients of the proof of Proposition 7.2 (`a_{j,I} = zL`,
`b_{j,I} = δL`, `h_{j,J} = Cerr·β·L`; for `l = 1` the term `u L t(1-t)/8` of (5.4)) -/
def rhs9 (u v : ℕ) (fp : FibPar) (β Cerr : ℝ) (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  let A' : ℝ := (p : ℝ) ^ k - 1
  let t : ℝ := 𝓛.card / Fintype.card (Line p k)
  let ee : ℝ := if e then 1 else 0
  let E : ℝ := if fp.l = 1 then 1 / 8 * u * fp.L * t * (1 - t)
    else -Cerr * β * u * A' * fp.L * min t (1 - t)
  u * A' * (t * Real.log (1 / t)) + v * fp.L * (fp.z * ee * (1 - t) + fp.δ * (1 - ee) * t) + E

end SPX
end SpherePack
