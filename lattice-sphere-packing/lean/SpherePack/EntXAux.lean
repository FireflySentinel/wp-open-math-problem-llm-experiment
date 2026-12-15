import SpherePack.ParamsX
import SpherePack.EntState
import SpherePack.EntLine

/-!
# (7.3) of Proposition 7.2 for one configuration, via Proposition 4.3, from abstract parameter bounds

For a configuration `c` (a prefix), state multiplicities `m I`, transfer coefficients `z l j`, `δ l`,
error weights `β l`, the fibre sum of any section functions dominating the right-hand side of (4.4) is at least
`C log(W/C) + (1/64) (L/Q) min(C, W - C)`, where `w_I = m_I ∏_{j ∉ I} A_j'`, `W = ∑ w_I`, `C = ∑ w_I θ_I`.
The hypotheses (`BlkHyp`) are the per-state forms of the weight ratios of Lemma 7.4 ((7.10), (7.11)) and of
(4.5), as verified in the proof of Proposition 7.2.
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack.X.EntXAux

open SpherePack.EntAux

variable (c : Config)

/-- the line sets of the configuration -/
abbrev LnC : Fin c.n → Type := fun j => Line (c.p j) (c.k j)

instance instNonemptyLnC (j : Fin c.n) : Nonempty (LnC c j) :=
  Fintype.card_pos_iff.1 (card_line_pos (c.p j) (c.k j) (c.one_le_k j))

/-- `A_j' = p_j^{k_j} - 1` -/
def Aj (j : Fin c.n) : ℝ := (c.p j : ℝ) ^ (c.k j) - 1

lemma Aj_eq (j : Fin c.n) : Aj c j = ((c.p j : ℝ) - 1) * St.NL (LnC c) j := by
  have h := card_line_mul (c.p j) (c.k j)
  have hp : 1 ≤ c.p j := (c.prime j).one_lt.le
  have hpk : 1 ≤ c.p j ^ c.k j := Nat.one_le_pow _ _ (by omega)
  have h' : ((Fintype.card (Line (c.p j) (c.k j)) * (c.p j - 1) : ℕ) : ℝ) =
      ((c.p j ^ c.k j - 1 : ℕ) : ℝ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hpk, Nat.cast_pow, Nat.cast_one] at h'
  unfold Aj St.NL
  linear_combination (-1 : ℝ) * h'

lemma Aj_pos (j : Fin c.n) : 0 < Aj c j := by
  unfold Aj
  have hp : (2:ℝ) ≤ c.p j := by exact_mod_cast (c.prime j).two_le
  have hk := c.one_le_k j
  have : (c.p j : ℝ) ≤ (c.p j : ℝ) ^ (c.k j) := le_self_pow₀ (by linarith) (by omega)
  linarith

/-- state weights -/
def wI (m : Finset (Fin c.n) → ℝ) (I : Finset (Fin c.n)) : ℝ := m I * ∏ j ∈ univ \ I, Aj c j

lemma prodA_pos (I : Finset (Fin c.n)) : 0 < ∏ j ∈ univ \ I, Aj c j :=
  Finset.prod_pos (fun j _ => Aj_pos c j)

lemma sdiff_insert_eq (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    univ \ J = insert j (univ \ insert j J) := by
  ext i
  simp only [mem_sdiff, mem_univ, true_and, mem_insert]
  by_cases h : i = j
  · subst h; simp [hj]
  · simp [h]

lemma prodA_insert (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) :
    ∏ i ∈ univ \ J, Aj c i = Aj c j * ∏ i ∈ univ \ insert j J, Aj c i := by
  rw [sdiff_insert_eq c J j hj, prod_insert (by simp)]

lemma wI_erase (m : Finset (Fin c.n) → ℝ) (I : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∈ I) :
    (∏ i ∈ univ \ I, Aj c i) * (m (I.erase j) * Aj c j) = wI c m (I.erase j) := by
  unfold wI
  have h := prodA_insert c (I.erase j) j (Finset.notMem_erase j I)
  rw [insert_erase hj] at h
  rw [h]; ring

lemma adim_eq (x : c.Comp) : (c.adim x : ℝ) = ∏ i ∈ univ \ St.trivS x, ((c.p i : ℝ) - 1) := by
  unfold Config.adim St.trivS
  rw [← Finset.filter_not, Nat.cast_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Nat.cast_sub (c.prime i).one_lt.le, Nat.cast_one]

/-- the fibre sum grouped by states -/
lemma fiberSum_eq (Hs : (j : Fin c.n) → Finset (Fin c.n) → Finset (Line (c.p j) (c.k j)) → Bool → ℝ)
    (S : Finset c.Comp) :
    c.fiberSum Hs S = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
      (∏ i ∈ univ \ I, Aj c i) * St.EI (LnC c) I (fun x =>
        Hs j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) := by
  have h := St.fibreSum_states (LnC c) (fun i => (c.p i : ℝ) - 1)
    (fun j I x => Hs j I (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S)))
  have e : ∀ i, ((c.p i : ℝ) - 1) * St.NL (LnC c) i = Aj c i := fun i => (Aj_eq c i).symm
  simp only [e] at h
  rw [← h]
  unfold Config.fiberSum
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [adim_eq]
  rfl

/-- dimensions grouped by states -/
lemma dS_eq (m : Finset (Fin c.n) → ℝ) (mult : c.Comp → ℕ)
    (hm : ∀ x, (mult x : ℝ) = m (St.trivS x)) (S : Finset c.Comp) :
    (c.dS mult S : ℝ) = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c m I * St.θ (LnC c) S I := by
  unfold Config.dS
  push_cast
  have h := St.sum_dims (LnC c) m (fun i => (c.p i : ℝ) - 1) S
  have e : ∀ i, ((c.p i : ℝ) - 1) * St.NL (LnC c) i = Aj c i := fun i => (Aj_eq c i).symm
  simp only [e] at h
  have h2 : ∑ x ∈ S, (c.adim x : ℝ) * (mult x : ℝ) =
      ∑ x ∈ S, m (St.trivS x) * ∏ j ∈ univ \ St.trivS x, ((c.p j : ℝ) - 1) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [adim_eq, hm]; ring
  rw [h2, h]
  rfl

/-! ### The right-hand side of (4.4) in abstract form -/

/-- right-hand side of (4.4) on the fibre `(j, I)` -/
def Rfib (m : Finset (Fin c.n) → ℝ) (z : ℕ → Fin c.n → ℝ) (δ β : ℕ → ℝ) (L Cerr : ℝ)
    (j : Fin c.n) (I : Finset (Fin c.n)) (𝓛 : Finset (Line (c.p j) (c.k j))) (e : Bool) : ℝ :=
  let t : ℝ := 𝓛.card / Fintype.card (Line (c.p j) (c.k j))
  let ee : ℝ := if e then 1 else 0
  m (I.erase j) * Aj c j * (t * Real.log (1 / t)) +
    m I * L * (z I.card j * ee * (1 - t) + δ I.card * (1 - ee) * t) +
    (if I.card = 1 then 1 / 8 * m (I.erase j) * L * t * (1 - t)
      else -Cerr * β I.card * m (I.erase j) * Aj c j * L * min t (1 - t))

/-- abstract hypotheses: the per-state forms of (7.10), (7.11) and (4.5) -/
structure BlkHyp (m : Finset (Fin c.n) → ℝ) (z : ℕ → Fin c.n → ℝ) (δ β : ℕ → ℝ)
    (L Q Cerr ρ₂ ρ Amin : ℝ) : Prop where
  m_pos : ∀ I, 0 < m I
  m_single : ∀ j, m {j} = m ∅
  A_le : ∀ j, Aj c j ≤ Q
  A_ge : ∀ j, Amin ≤ Aj c j
  Amin_pos : 0 < Amin
  z_nonneg : ∀ l, 1 ≤ l → l ≤ c.n → ∀ j, 0 ≤ z l j
  δ_nonneg : ∀ l, l ≤ c.n → 0 ≤ δ l
  β2_nonneg : 0 ≤ β 2
  β_nonneg : ∀ l, 2 ≤ l → l ≤ c.n → 0 ≤ β l
  Cerr_nonneg : 0 ≤ Cerr
  L_pos : 0 < L
  L_le_Q : L ≤ Q
  ρ₂_nonneg : 0 ≤ ρ₂
  ρ_nonneg : 0 ≤ ρ
  z15a : ∀ j, Real.log (2 * Aj c j) + δ 1 * L ≤ L * z 1 j
  z15b : ∀ I : Finset (Fin c.n), 2 ≤ I.card →
    Real.log (2 * m ∅ * (∏ j ∈ I, Aj c j) / m I) + δ I.card * I.card * L ≤ L * ∑ j ∈ I, z I.card j
  δL : ∀ l, 1 ≤ l → l ≤ c.n → 4 ≤ δ l * l * L
  rat2 : ∀ i j, i ≠ j → m (insert j {i}) ≤ ρ₂ * m {i} * Aj c j
  rat : ∀ J : Finset (Fin c.n), 2 ≤ J.card → ∀ j ∉ J, m (insert j J) ≤ ρ * m J * Aj c j
  lossT2 : ∀ j, ρ₂ * L * (z 2 j + δ 2) ≤ δ 1 * L / (4 * c.n)
  lossT : ∀ l, 3 ≤ l → l ≤ c.n → ∀ j, ρ * L * (z l j + δ l) ≤ δ (l - 1) * (l - 1 : ℕ) * L / (4 * c.n)
  lossE1 : ∀ l, 2 ≤ l → l ≤ c.n → Cerr * β l * c.n ≤ δ (l - 1) * (l - 1 : ℕ) / 8
  βl : ∀ l, 3 ≤ l → l ≤ c.n → β l * c.n ≤ (l - 1 : ℕ)
  nρ : c.n * ρ ≤ 1 / 4
  W1 : c.n / Amin ≤ 1 / 4
  W2 : 3 * c.n ^ 2 * ρ₂ / Amin ≤ 1 / 4
  E2 : 2 * Cerr * (β 2 * c.n * c.n + 3 * c.n ^ 2 * ρ₂) / Amin ≤ 1 / (16 * Q)

end SpherePack.X.EntXAux
