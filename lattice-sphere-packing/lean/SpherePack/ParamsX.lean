import SpherePack.SetupX

/-!
# Parameters (Lemma 7.1, §7.1, (7.9), and the decomposition of the proof of Lemma 8.2)

`T = log d`, `H = log T`, `x_* = (2π/91)^{1/3}`, `X = C_X T^{2/3} H^{1/3} log H`, `w = 1/log H`; primes `p_j ∈ [X, 16X]`
with `log p_j ∈ [L, L + w]`; `B₀ = (T/L)^{1/3}`, `K = B₀/x_*`, `D = K L`, `Q = e^D`, `h_* = ⌊L/100⌋`, `E = 2 D_{h_*} L_+`
(`D_m = lcm(1..m)`), `k_j` = the largest multiple of `D_{h_*}` with `k_j L_j ≤ D`, `T - 11D ≤ ∑ k_j L_j ≤ T - 10D` (7.1).
Layers (§7 of the paper): `F_1 = K`, `δ_1 = 1/8`, `z_{1,j} = k_j L_j/L + 1/4`; front segment `2 ≤ l ≤ b_*` with
the explicit `F_l = (K + 3ϖ/L) P_l + 16 l` ((7.4), `ϖ = E`), `z_{l,j} = 2 s_{l,j} L_j/L - δ_l`, and back segment `l > b_*`,
`F_l = F_{l-1} + a_l` ((7.5)). Multiplicities (7.9): `u_I = U` (`|I| ≤ 1`), `u_I = U ⌊e^{-F_l L} ∏_{j∈I} A_j'⌋` (`|I| = l ≥ 2`).
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X

/-- `x_* = (2π/91)^{1/3}` -/
def xstar : ℝ := (2 * π / 91) ^ ((1 : ℝ) / 3)

/-- `C_* = 3 (169π/336)^{1/3}` -/
def Cstar : ℝ := 3 * (169 * π / 336) ^ ((1 : ℝ) / 3)

/-- `P_l = ∏_{i=2}^{l} 2i/(2i-1)` -/
def Pl (l : ℕ) : ℝ := ∏ i ∈ Finset.Icc 2 l, (2 * (i : ℝ)) / (2 * (i : ℝ) - 1)

/-- `D_m = lcm(1, …, m)` -/
def lcmUpTo (m : ℕ) : ℕ := (Finset.Icc 1 m).lcm id

/-- all parameters for one dimension `d` -/
structure PX where
  c : Config
  T : ℝ
  L : ℝ
  eps : ℝ
  CX : ℝ
  R : ℕ → ℕ
  R0 : ℕ
  Rm1 : ℕ

namespace PX
variable (Pm : PX)

def H : ℝ := Real.log Pm.T
def w : ℝ := 1 / Real.log Pm.H
def Lp : ℝ := Pm.L + Pm.w
def Xw : ℝ := Pm.CX * Pm.T ^ ((2 : ℝ) / 3) * Pm.H ^ ((1 : ℝ) / 3) * Real.log Pm.H
def B0 : ℝ := (Pm.T / Pm.L) ^ ((1 : ℝ) / 3)
def K : ℝ := Pm.B0 / xstar
def D : ℝ := Pm.K * Pm.L
def Q : ℝ := Real.exp Pm.D
def hstar : ℕ := ⌊Pm.L / 100⌋₊
def Dh : ℕ := lcmUpTo Pm.hstar
def E : ℝ := 2 * Pm.Dh * Pm.Lp
def bstar : ℕ := ⌈Pm.K ^ 2 / (Pm.hstar : ℝ) ^ 2⌉₊
def lam : ℝ := Real.log (Pm.K / Real.log Pm.K) / (2 * Pm.L)
def Lj (j : Fin Pm.c.n) : ℝ := Real.log (Pm.c.p j)
/-- `A_j' = p_j^{k_j} - 1` -/
def Aj (j : Fin Pm.c.n) : ℝ := (Pm.c.p j : ℝ) ^ (Pm.c.k j) - 1

/-- `K + 3ϖ/L` (`ϖ = E`) -/
def Kp : ℝ := Pm.K + 3 * Pm.E / Pm.L
/-- front segment (7.4): `F_l = (K + 3ϖ/L) P_l + 16 l` -/
def FF (l : ℕ) : ℝ := Pm.Kp * Pl l + 16 * l
/-- front segment, `β_l = exp(-4L - 2ϖ 1_{l=2})` -/
def betaF (l : ℕ) : ℝ := Real.exp (-(4 * Pm.L) - (if l = 2 then 2 * Pm.E else 0))
/-- front segment, `s_{l,j} = ⌈(F̄_l + 1) L/(2 L_j)⌉`, `F̄_l = F_l/l` -/
def sF (l : ℕ) (j : Fin Pm.c.n) : ℕ := ⌈(Pm.FF l / l + 1) * Pm.L / (2 * Pm.Lj j)⌉₊

/-- back segment, `s_l = ⌈ξ_{l-1}/2⌉`, `ξ_{l-1} = F_{l-1}/(l-1) + 10/L` -/
def sB (l : ℕ) (Fprev : ℝ) : ℕ := ⌈(Fprev / ((l : ℝ) - 1) + 10 / Pm.L) / 2⌉₊
/-- back segment, `δ_l = min(1, 2 s_l - f_{l-1})/16` -/
def deltaB (l : ℕ) (Fprev : ℝ) : ℝ := min 1 (2 * Pm.sB l Fprev - Fprev / ((l : ℝ) - 1)) / 16
/-- back segment, `β_l = ε (l-1) δ_{l-1} / n` -/
def betaB (l : ℕ) (δprev : ℝ) : ℝ := Pm.eps * ((l : ℝ) - 1) * δprev / Pm.c.n
/-- back segment, `a_l` -/
def aB (l : ℕ) (Fprev δprev : ℝ) : ℝ :=
  Pm.sB l Fprev * Pm.Lp / Pm.L + Pm.lam + Real.log (4 / Pm.betaB l δprev) / Pm.L

/-- `(F_l, δ_l)` -/
def layer : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (Pm.K, 1 / 8)
  | (l + 2) =>
    let prev := layer (l + 1)
    if l + 2 ≤ Pm.bstar then (Pm.FF (l + 2), 1 / 8)
    else (prev.1 + Pm.aB (l + 2) prev.1 prev.2, Pm.deltaB (l + 2) prev.1)

def F (l : ℕ) : ℝ := (Pm.layer l).1
def delta (l : ℕ) : ℝ := (Pm.layer l).2

/-- `β_l` (`l ≥ 2`) -/
def beta (l : ℕ) : ℝ := if l ≤ Pm.bstar then Pm.betaF l else Pm.betaB l (Pm.delta (l - 1))

/-- `s_{l,j}` (`l ≥ 2`) -/
def s (l : ℕ) (j : Fin Pm.c.n) : ℕ :=
  if l ≤ Pm.bstar then Pm.sF l j else Pm.sB l (Pm.F (l - 1))

/-- `z_{l,j}` -/
def z (l : ℕ) (j : Fin Pm.c.n) : ℝ :=
  if l = 1 then Pm.c.k j * Pm.Lj j / Pm.L + 1 / 4
  else if l ≤ Pm.bstar then 2 * (Pm.sF l j : ℝ) * Pm.Lj j / Pm.L - 1 / 8
  else 2 * Pm.sB l (Pm.F (l - 1)) - Pm.delta l

/-- `U = ⌈T^8 e^{4E}⌉ D_{⌈K⌉}` -/
def U : ℕ := ⌈Pm.T ^ (8 : ℕ) * Real.exp (4 * Pm.E)⌉₊ * lcmUpTo ⌈Pm.K⌉₊

/-- `u_I` (7.9) -/
def u (I : Finset (Fin Pm.c.n)) : ℕ :=
  if I.card ≤ 1 then Pm.U
  else Pm.U * ⌊Real.exp (-Pm.F I.card * Pm.L) * ∏ j ∈ I, Pm.Aj j⌋₊

end PX

namespace Config
variable (c : Config)

/-- the prefix of the first `b` primes -/
def pre (b : ℕ) (hb : b ≤ c.n) : Config where
  n := b
  p := fun j => c.p (Fin.castLE hb j)
  prime := fun j => c.prime _
  odd := fun j => c.odd _
  inj := fun _ _ h => Fin.castLE_injective hb (c.inj h)
  k := fun j => c.k (Fin.castLE hb j)
  one_le_k := fun j => c.one_le_k _

/-- the set of trivial coordinates of a prefix index, as a subset of the full index set -/
def trivFull (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) : Finset (Fin c.n) :=
  ((c.pre b hb).trivSet i).map (Fin.castLEEmb hb)

/-- extension of a prefix index by trivial characters -/
def ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) : c.Comp :=
  fun j => if h : j.val < b then i ⟨j.val, h⟩ else none

/-- the prefix section `S_b` -/
def secPre (b : ℕ) (hb : b ≤ c.n) (S : Finset c.Comp) : Finset (c.pre b hb).Comp :=
  Finset.univ.filter (fun i => c.ext b hb i ∈ S)

/-- `i` is trivial at all primes `≥ b` -/
def TrivFrom (b : ℕ) (i : c.Comp) : Prop := ∀ j : Fin c.n, b ≤ j.val → i j = none

instance (b : ℕ) (i : c.Comp) : Decidable (c.TrivFrom b i) := by unfold TrivFrom; infer_instance

/-- fibre sum `∑_j ∑_{fibres} (dim of the other factors) · H_{j,I}(fibre section)` ((4.3)): the fibre of the prime
`j` over `i'` (`i' j = none`) has trivial set `I = I(i')` (`j ∈ I`). -/
def fiberSum (Hs : (j : Fin c.n) → Finset (Fin c.n) → Finset (Line (c.p j) (c.k j)) → Bool → ℝ)
    (S : Finset c.Comp) : ℝ :=
  ∑ j, ∑ i' ∈ Finset.univ.filter (fun i' : c.Comp => i' j = none),
    (c.adim i' : ℝ) * Hs j (c.trivSet i')
      (Finset.univ.filter (fun ℓ => Function.update i' j (some ℓ) ∈ S)) (decide (i' ∈ S))

end Config

namespace PX
variable (Pm : PX)

/-- multiplicity of a prefix index in `Λ_b`: `u_{I}`, `I` its trivial set (as a subset of all primes) -/
def multPre (b : ℕ) (hb : b ≤ Pm.c.n) (i : (Pm.c.pre b hb).Comp) : ℕ := Pm.u (Pm.c.trivFull b hb i)

/-- `C_b = dim Λ_b` -/
def Cb (b : ℕ) (hb : b ≤ Pm.c.n) : ℕ := (Pm.c.pre b hb).dS (Pm.multPre b hb) Finset.univ

/-- multiplicities in `Γ = ⊕_{b=-1}^{n} Λ_b^{R_b}` -/
def mult (i : Pm.c.Comp) : ℕ :=
  (∑ b ∈ Finset.Icc 1 Pm.c.n, if Pm.c.TrivFrom b i then Pm.R b * Pm.u ((Finset.univ.filter
      (fun j : Fin Pm.c.n => j.val < b ∧ i j = none))) else 0) +
    if i = Pm.c.allTriv then Pm.R0 * Pm.U + Pm.Rm1 else 0

/-- the conditions of Lemma 7.1 and of the decomposition of the proof of Lemma 8.2 -/
def Good (d : ℕ) : Prop :=
  Pm.T = Real.log d ∧ 1 ≤ Pm.CX ∧ 0 < Pm.eps ∧ Pm.eps ≤ 1 / 16 ∧ 1 ≤ Pm.c.n ∧
  (∀ j, Pm.Xw ≤ Pm.c.p j ∧ (Pm.c.p j : ℝ) ≤ 16 * Pm.Xw ∧ Pm.L ≤ Pm.Lj j ∧ Pm.Lj j ≤ Pm.L + Pm.w) ∧
  (∀ j, Pm.c.k j = Pm.Dh * ⌊Pm.D / Pm.Lj j / Pm.Dh⌋₊) ∧
  (Pm.T - 11 * Pm.D ≤ ∑ j, (Pm.c.k j : ℝ) * Pm.Lj j) ∧
  (∑ j, (Pm.c.k j : ℝ) * Pm.Lj j ≤ Pm.T - 10 * Pm.D) ∧
  d = (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach,
        Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) + Pm.R0 * Pm.U + Pm.Rm1 ∧
  Pm.R Pm.c.n = d / Pm.Cb Pm.c.n le_rfl ∧
  ((∑ b ∈ Finset.Ico 1 Pm.c.n, Pm.R b) + Pm.R0 + Pm.Rm1 : ℝ) ≤ 4 * Pm.c.n * Pm.Q + Pm.U

end PX
end X
end SpherePack
