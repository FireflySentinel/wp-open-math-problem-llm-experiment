import SpherePack.SPXBase
import SpherePack.SPXFAux28

/-!
# Lemma 3, layer `l = 1` and the front segment `2 ≤ l ≤ b_*` (graph subspaces, `Λ(s, s - δL/log p)`), §2.4 of the proof with explicit constants
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPX

variable (p k : ℕ) [Fact p.Prime]

/-- rational fibre lattice (layer 1 and front segment) -/
def fibLatQF (u v : ℕ) (fp : FibPar) : Submodule ℤ (FibE p k u v) := SPXFAux.fibLatQF' p k u v fp

/-- metric scaling (layer 1 and front segment) -/
def fibScaleF (u v : ℕ) (fp : FibPar) : FibX p k u v → ℝ := SPXFAux.fibScaleF' p k u v fp

lemma fibLatQF_sandwich (u v : ℕ) (fp : FibPar) :
    (∀ x ∈ fibR p k u v, ((p : ℝ) ^ k) • x ∈ fibLatQF p k u v fp) ∧
    (∀ x ∈ fibLatQF p k u v fp, ((p : ℝ) ^ k) • x ∈ fibR p k u v) :=
  SPXFAux.fibLatQF_sandwich' p k u v fp

lemma fibLatQF_transl (u v : ℕ) (fp : FibPar) (a : Fin k → ZMod p) (x : FibE p k u v)
    (hx : x ∈ fibLatQF p k u v fp) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ fibLatQF p k u v fp :=
  SPXFAux.fibLatQF_transl' p k u v fp a x hx

lemma fibScaleF_pos (u v : ℕ) (fp : FibPar) (y : FibX p k u v) : 0 < fibScaleF p k u v fp y :=
  SPXFAux.fibScaleF_pos' p k u v fp y

lemma fibScaleF_inl (u v : ℕ) (fp : FibPar) (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScaleF p k u v fp (Sum.inl (ℓ, κ, t)) = fibScaleF p k u v fp (Sum.inl (ℓ, κ, t')) :=
  SPXFAux.fibScaleF_inl' p k u v fp ℓ κ t t'

theorem lemma3F : ∃ (p₀ : ℕ) (Cerr : ℝ), 0 ≤ Cerr ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
    16 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ (u v : ℕ) (fp : FibPar) (β : ℝ), 1 ≤ u → 1 ≤ fp.l → 0 < fp.L → fp.L ≤ Real.log p →
    Real.log p ≤ 2 * fp.L →
    (fp.l = 1 → v = u ∧ fp.δ = 1 / 8 ∧ fp.z * fp.L ≤ (k + 1 / 4) * Real.log p) →
    (2 ≤ fp.l → 2 ≤ fp.s ∧ 2 * fp.s ≤ k ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 8 ∧
      fp.z * fp.L ≤ 2 * fp.s * Real.log p - fp.δ * fp.L ∧ fp.δ * fp.L ≤ Real.log p / 4 ∧ u ≤ v ∧
      0 < β ∧ β ≤ 1 ∧ (k : ℝ) * ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ ≤ 2 * β * u) →
    (Hsec p k u v (scaled p k u v (fibLatQF p k u v fp) (fibScaleF p k u v fp)) Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9 p k u v fp β Cerr 𝓛 e ≤
      Hsec p k u v (scaled p k u v (fibLatQF p k u v fp) (fibScaleF p k u v fp)) 𝓛 e :=
  SPXFAux.lemma3F'

end SPX
end SpherePack
