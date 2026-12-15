import SpherePack.SP

/-!
# Parameters for a common exponent `k` (cf. Lemma 7.1, §7.1, (7.9) and the proof of Lemma 8.2)

`T = log d`, `X = T^400`, `k = 2⌊(T/log X)^{1/3}/2⌋`, `X ≤ P ≤ X (log X)²`, primes `p_j ∈ [P, P(1+1/k)]` with
`T - 12kL ≤ ∑ k log p_j ≤ T - 10kL` (cf. (7.1), `L = log P`), `s_l` (cf. (7.5)), `U = ⌈T^8⌉`, `g_1 = 1`,
`g_l = ⌊P^{k-s_l}/T^4⌋`, `u_l = U g_1 ⋯ g_l` (cf. (7.9)), and the decomposition of the proof of Lemma 8.2
`d = ∑_{b=1}^n R_b C_b + R₀ U + R₋₁` with `R_n = ⌊d/C_n⌋`.
-/

open Module Real
noncomputable section
namespace SpherePack

/-- `s_1 = k`, `s_2 = k/2`, `s_l = ⌈s̄_{l-1}/2⌉ + 1` (`l ≥ 3`), `s̄` the prefix average
(cf. (7.5)). -/
def sSeq (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => k
  | 2 => k / 2
  | (l + 3) => ⌈((∑ h : Fin (l + 2), sSeq k (h.val + 1) : ℕ) : ℚ) / (2 * (l + 2))⌉₊ + 1
decreasing_by all_goals (simp_wf; omega)

/-- layer data: `U`, `g_l`, `s_l` -/
structure Layers where
  U : ℕ
  g : ℕ → ℕ
  s : ℕ → ℕ

/-- `u_l = U ∏_{h=1}^{l} g_h` -/
def Layers.u (Ly : Layers) (l : ℕ) : ℕ := Ly.U * ∏ h ∈ Finset.Icc 1 l, Ly.g h

namespace Config
variable (c : Config)

/-- the prefix of the first `b` primes -/
def pre (b : ℕ) (hb : b ≤ c.n) : Config where
  n := b
  p := fun j => c.p (Fin.castLE hb j)
  prime := fun j => c.prime _
  odd := fun j => c.odd _
  inj := fun _ _ h => Fin.castLE_injective hb (c.inj h)
  k := c.k
  one_le_k := c.one_le_k

/-- multiplicity of a one-copy lattice `Λ_b`: `u_{|I|}` -/
def multL (Ly : Layers) (i : c.Comp) : ℕ := Ly.u (c.trivSet i).card

/-- `C = dim Λ` (one copy) -/
def dimL (Ly : Layers) : ℕ := c.dS (c.multL Ly) Finset.univ

/-- `∑_j ∑_{fibres} (dimension of the other factors) · H_{j,l}(fibre section)` ((4.3)): the fibre of the
prime `j` over `i'` (`i' j = none`) has `l = |I(i')|` trivial coordinates (`j` included); its section is
the set of lines `ℓ` with `update i' j (some ℓ) ∈ S` and `e = [i' ∈ S]`. -/
def fiberSum (Hs : (j : Fin c.n) → ℕ → Finset (Line (c.p j) c.k) → Bool → ℝ) (S : Finset c.Comp) : ℝ :=
  ∑ j, ∑ i' ∈ Finset.univ.filter (fun i' : c.Comp => i' j = none),
    (c.adim i' : ℝ) * Hs j (c.trivSet i').card
      (Finset.univ.filter (fun ℓ => Function.update i' j (some ℓ) ∈ S)) (decide (i' ∈ S))

/-- restriction of a full-length index to the prefix `b` -/
def restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) : (c.pre b hb).Comp := fun j => i (Fin.castLE hb j)

/-- `i` is trivial at all primes `≥ b` -/
def TrivFrom (b : ℕ) (i : c.Comp) : Prop := ∀ j : Fin c.n, b ≤ j.val → i j = none

instance (b : ℕ) (i : c.Comp) : Decidable (c.TrivFrom b i) := by unfold TrivFrom; infer_instance

/-- multiplicities in `Γ = ⊕_{b=-1}^{n} Λ_b^{R_b}` (proof of Lemma 8.2): `Λ_b` (`1 ≤ b ≤ n`) contributes `R_b u_{|I ∩ [1,b]|}`
copies to every `i` trivial beyond `b`; `Λ₀ = ℤ^U` and `Λ₋₁ = ℤ` add `R₀ U + R₋₁` to the all-trivial index. -/
def multG (Ly : Layers) (R : ℕ → ℕ) (R0 Rm1 : ℕ) (i : c.Comp) : ℕ :=
  (∑ b ∈ Finset.Icc 1 c.n, if c.TrivFrom b i then R b * Ly.u ((Finset.univ.filter
      (fun j : Fin c.n => j.val < b ∧ i j = none)).card) else 0) +
    if i = c.allTriv then R0 * Ly.U + Rm1 else 0

/-- extension of a prefix index by trivial characters -/
def ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) : c.Comp :=
  fun j => if h : j.val < b then i ⟨j.val, h⟩ else none

/-- the prefix section `S_b = {i_b : ext i_b ∈ S}` -/
def secPre (b : ℕ) (hb : b ≤ c.n) (S : Finset c.Comp) : Finset (c.pre b hb).Comp :=
  Finset.univ.filter (fun i => c.ext b hb i ∈ S)

end Config

/-- the fibre section functions `H_{j,l}` for the layer data `Ly` -/
def HsL (c : Config) (Ly : Layers) (j : Fin c.n) (l : ℕ) (𝓛 : Finset (Line (c.p j) c.k)) (e : Bool) : ℝ :=
  SP.Hfib (c.p j) c.k l (Ly.u (l - 1)) (Ly.g l) (Ly.s l) 𝓛 e

/-- all parameters for dimension `d` -/
structure Params where
  c : Config
  T : ℝ
  P : ℝ
  Ly : Layers
  R : ℕ → ℕ
  R0 : ℕ
  Rm1 : ℕ

namespace Params
variable (Pm : Params)

def L : ℝ := Real.log Pm.P
def X : ℝ := Pm.T ^ (400 : ℕ)
/-- `C_b = dim Λ_b` -/
def Cb (b : ℕ) (hb : b ≤ Pm.c.n) : ℕ := (Pm.c.pre b hb).dimL Pm.Ly

/-- the parameter conditions (cf. Lemma 7.1) and the decomposition of the proof of Lemma 8.2 -/
def Good (d : ℕ) : Prop :=
  Pm.T = Real.log d ∧
  Pm.c.k = 2 * ⌊(Pm.T / Real.log Pm.X) ^ ((1 : ℝ) / 3) / 2⌋₊ ∧
  Pm.X ≤ Pm.P ∧ Pm.P ≤ Pm.X * Real.log Pm.X ^ 2 ∧
  1 ≤ Pm.c.n ∧
  (∀ j, Pm.P ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ Pm.P * (1 + 1 / Pm.c.k)) ∧
  (∑ j, (Pm.c.k : ℝ) * Real.log (Pm.c.p j) ≤ Pm.T - 10 * Pm.c.k * Pm.L) ∧
  (Pm.T - 12 * Pm.c.k * Pm.L ≤ ∑ j, (Pm.c.k : ℝ) * Real.log (Pm.c.p j)) ∧
  (∀ l, Pm.Ly.s l = sSeq Pm.c.k l) ∧
  Pm.Ly.U = ⌈Pm.T ^ (8 : ℕ)⌉₊ ∧ Pm.Ly.g 0 = 1 ∧ Pm.Ly.g 1 = 1 ∧
  (∀ l, 2 ≤ l → Pm.Ly.g l = ⌊Pm.P ^ ((Pm.c.k : ℝ) - Pm.Ly.s l) / Pm.T ^ (4 : ℕ)⌋₊) ∧
  d = (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
        Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) + Pm.R0 * Pm.Ly.U + Pm.Rm1 ∧
  Pm.R Pm.c.n = d / Pm.Cb Pm.c.n le_rfl ∧
  ((∑ b ∈ Finset.Ico 1 Pm.c.n, Pm.R b) + Pm.R0 + Pm.Rm1 : ℝ) ≤ 4 * Pm.c.n * Pm.P ^ Pm.c.k + Pm.Ly.U

/-- the multiplicity function of the final space -/
def mult (Pm : Params) : Pm.c.Comp → ℕ := Pm.c.multG Pm.Ly Pm.R Pm.R0 Pm.Rm1

end Params
end SpherePack
