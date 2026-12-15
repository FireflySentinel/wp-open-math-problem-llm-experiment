import SpherePack.SPAux8
import SpherePack.SPAuxSpread
import SpherePack.SPXBase

/-!
# The fibre lattice of the proof of Proposition 5.3 (construction and structural facts)

Pieces of a copy `κ`: an unsplit copy is one piece (all lines, dimension `k`); a split copy is cut along
`𝔽_p^s ⊕ 𝔽_p^{k-s}` into the graph subspaces `{(y, φ_c y)}` (`c : Fin (p^{k-s})`, a spread) and the
vertical subspace. Each piece `pc` is the image of the dual of `𝔽_p^{vdim pc}` under a linear map `Jlin pc`
preserving canonical vectors; the lattice on the piece is `ℤ^{𝔽_p^{vdim pc}}` (with constant part on the
attached trivial copy, if any), written in the decomposition coordinates.
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

/-- `2 log covol` of a section of the scaled lattice -/
def HfibG (p k : ℕ) [Fact p.Prime] (u nt : ℕ) (L : Submodule ℤ (SPX.FibE p k u nt)) (sc : SPX.FibX p k u nt → ℝ)
    (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  2 * Real.log (ZLattice.covolume (E := ↥(SPX.fibSec p k u nt 𝓛 e))
    ((SPX.scaled p k u nt L sc).comap ((SPX.fibSec p k u nt 𝓛 e).subtype.restrictScalars ℤ))
    MeasureTheory.volume)

section Construction
variable (p k : ℕ) [hp : Fact p.Prime]

/-- the spread maps -/
def phiS (s n : ℕ) : Fin (p ^ n) → (Fin s → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
  if h : s ≤ n ∧ 1 ≤ n then Classical.choose (exists_spread p s n h.1 h.2) else fun _ => 0

lemma phiS_inj {s n : ℕ} (h1 : s ≤ n) (h2 : 1 ≤ n) {c c' : Fin (p ^ n)} (hc : c ≠ c') :
    Function.Injective (phiS p s n c - phiS p s n c') := by
  unfold phiS; rw [dif_pos ⟨h1, h2⟩]
  exact Classical.choose_spec (exists_spread p s n h1 h2) c c' hc

/-- piece labels: `none` = whole copy, `some none` = vertical, `some (some c)` = graph `c` -/
abbrev PL (s : ℕ) := Option (Option (Fin (p ^ (k - s))))

/-- dimension of a piece -/
def vdim (s : ℕ) : PL p k s → ℕ
  | none => k
  | some none => k - s
  | some (some _) => s

def Jvert (s : ℕ) : (Fin (k - s) → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) where
  toFun z i := if h : (i : ℕ) < s then 0 else z ⟨i - s, by have := i.2; omega⟩
  map_add' z z' := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c z := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def Jgraph (s : ℕ) (φ : (Fin s → ZMod p) →ₗ[ZMod p] (Fin (k - s) → ZMod p)) :
    (Fin s → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) where
  toFun y i := if h : (i : ℕ) < s then y ⟨i, h⟩ else φ y ⟨i - s, by have := i.2; omega⟩
  map_add' y y' := by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> simp
  map_smul' c y := by
    funext i; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]; split_ifs <;> simp

/-- the linear map of a piece -/
def Jlin (s : ℕ) : (pc : PL p k s) → (Fin (vdim p k s pc) → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p)
  | none => LinearMap.id
  | some none => Jvert p k s
  | some (some c) => Jgraph p k s (phiS p s (k - s) c)

lemma Jvert_apply (s : ℕ) (z : Fin (k - s) → ZMod p) (i : Fin k) :
    Jvert p k s z i = if h : (i : ℕ) < s then 0 else z ⟨i - s, by have := i.2; omega⟩ := rfl

lemma Jgraph_apply (s : ℕ) (φ : (Fin s → ZMod p) →ₗ[ZMod p] (Fin (k - s) → ZMod p))
    (y : Fin s → ZMod p) (i : Fin k) :
    Jgraph p k s φ y i = if h : (i : ℕ) < s then y ⟨i, h⟩ else φ y ⟨i - s, by have := i.2; omega⟩ :=
  rfl

lemma Jvert_canonical (s : ℕ) {z : Fin (k - s) → ZMod p} (hz : IsCanonical z) :
    IsCanonical (Jvert p k s z) := by
  obtain ⟨i, hi1, hi0⟩ := hz
  have hi : (i : ℕ) < k - s := i.2
  refine ⟨⟨s + i, by omega⟩, ?_, fun i' hi' => ?_⟩
  · rw [Jvert_apply, dif_neg (by simp)]
    convert hi1 using 2; ext; simp
  · rw [Jvert_apply]
    split_ifs with h
    · rfl
    · rw [Fin.lt_def] at hi'
      simp only at hi'
      exact hi0 _ (by rw [Fin.lt_def]; simp; omega)

lemma Jgraph_canonical (s : ℕ) (φ : (Fin s → ZMod p) →ₗ[ZMod p] (Fin (k - s) → ZMod p))
    {y : Fin s → ZMod p} (hy : IsCanonical y) (hsk : s ≤ k) : IsCanonical (Jgraph p k s φ y) := by
  obtain ⟨i, hi1, hi0⟩ := hy
  have hi : (i : ℕ) < s := i.2
  refine ⟨⟨i, by omega⟩, ?_, fun i' hi' => ?_⟩
  · rw [Jgraph_apply, dif_pos hi]; exact hi1
  · rw [Fin.lt_def] at hi'
    simp only at hi'
    rw [Jgraph_apply, dif_pos (by omega)]
    exact hi0 _ (by rw [Fin.lt_def]; simpa using hi')

lemma Jlin_canonical (s : ℕ) (hsk : s ≤ k) (pc : PL p k s) {y : Fin (vdim p k s pc) → ZMod p}
    (hy : IsCanonical y) : IsCanonical (Jlin p k s pc y) := by
  rcases pc with _ | _ | c
  · exact hy
  · exact Jvert_canonical p k s hy
  · exact Jgraph_canonical p k s _ hy hsk

/-- the line of `(ZMod p)^k` of a model line -/
def JL (s : ℕ) (hsk : s ≤ k) (pc : PL p k s) (ℓ' : Line p (vdim p k s pc)) : Line p k :=
  ⟨Jlin p k s pc ℓ'.1, Jlin_canonical p k s hsk pc ℓ'.2⟩

/-- the transpose: `dot y (qT a) = dot (J y) a` -/
def qT (s : ℕ) (pc : PL p k s) (a : Fin k → ZMod p) : Fin (vdim p k s pc) → ZMod p :=
  fun i => dot p k (Jlin p k s pc (Pi.single i 1)) a

lemma dot_qT (s : ℕ) (pc : PL p k s) (y : Fin (vdim p k s pc) → ZMod p) (a : Fin k → ZMod p) :
    dot p (vdim p k s pc) y (qT p k s pc a) = dot p k (Jlin p k s pc y) a := by
  have hy : y = ∑ i, y i • Pi.single i (1 : ZMod p) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp only [map_sum, map_smul, dot, qT]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma lin_eq_dot (ℓ : Line p k) (a : Fin k → ZMod p) : lin ℓ a = dot p k ℓ.1 a := rfl

/-- top and bottom parts of a vector of `(ZMod p)^k` -/
def topV (s : ℕ) (w : Fin k → ZMod p) : Fin s → ZMod p :=
  fun i => if h : (i : ℕ) < k then w ⟨i, h⟩ else 0
def botV (s : ℕ) (w : Fin k → ZMod p) : Fin (k - s) → ZMod p :=
  fun j => if h : s + (j : ℕ) < k then w ⟨s + j, h⟩ else 0

/-- the graph index of a line (`none`: vertical) -/
def gIdx (s : ℕ) (ℓ : Line p k) : Option (Fin (p ^ (k - s))) :=
  if h : ∃ c, topV p k s ℓ.1 ≠ 0 ∧ botV p k s ℓ.1 = phiS p s (k - s) c (topV p k s ℓ.1)
  then some (Classical.choose h) else none

variable (l u nt s : ℕ) [NeZero u] (η : ℝ)

/-- the number of split copies -/
def hcp : ℕ := if l = 1 then 0 else ⌈(nt : ℝ) / (p : ℝ) ^ (k - s)⌉₊

def isSplit (κ : Fin u) : Prop := (κ : ℕ) < hcp p k l nt s

/-- the piece of a line in a copy -/
def lab (κ : Fin u) (ℓ : Line p k) : PL p k s :=
  if (κ : ℕ) < hcp p k l nt s then some (gIdx p k s ℓ) else none

def valid (κ : Fin u) (pc : PL p k s) : Prop :=
  if (κ : ℕ) < hcp p k l nt s then pc ≠ none else pc = none

/-- the piece to which a trivial copy is attached -/
def attach (m : Fin (nt)) : Fin u × PL p k s :=
  if l = 1 then (⟨(m : ℕ) % u, Nat.mod_lt _ (NeZero.pos u)⟩, none)
  else (⟨((m : ℕ) / p ^ (k - s)) % u, Nat.mod_lt _ ((NeZero.pos u))⟩,
    some (some ⟨(m : ℕ) % p ^ (k - s), Nat.mod_lt _ (pow_pos hp.out.pos _)⟩))

def isAtt (κ : Fin u) (pc : PL p k s) : Prop := ∃ m, attach p k l u nt s m = (κ, pc)

/-- the trivial coordinate of a piece -/
def triv (κ : Fin u) (pc : PL p k s) (x : SPX.FibE p k u nt) : ℝ :=
  ∑ m, if attach p k l u nt s m = (κ, pc) then x (Sum.inr m) else 0

/-- the metric exponent `λ` -/
def lamL : ℝ := if l = 1 then (k : ℝ) - 1 / 2 else (s : ℝ) - η

open Classical in
/-- line scale of a piece -/
def sLine (κ : Fin u) (pc : PL p k s) : ℝ :=
  (p : ℝ) ^ ((((vdim p k s pc : ℝ) - 1) -
    (if isAtt p k l u nt s κ pc then lamL k l s η else (vdim p k s pc : ℝ)) /
      ((p : ℝ) ^ vdim p k s pc - 1)) / 2)

/-- trivial scale of a piece -/
def sTriv (pc : PL p k s) : ℝ :=
  (p : ℝ) ^ (((vdim p k s pc : ℝ) + lamL k l s η) / 2)

/-- the metric scaling -/
def fibScale' : SPX.FibX p k u nt → ℝ
  | Sum.inl (ℓ, κ, _) => sLine p k l u nt s η κ (lab p k l u nt s κ ℓ)
  | Sum.inr m => sTriv p k l s η (attach p k l u nt s m).2

lemma triv_add (κ : Fin u) (pc : PL p k s) (x y : SPX.FibE p k u nt) :
    triv p k l u nt s κ pc (x + y) = triv p k l u nt s κ pc x + triv p k l u nt s κ pc y := by
  simp only [triv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs <;> simp

lemma triv_smul (κ : Fin u) (pc : PL p k s) (c : ℝ) (x : SPX.FibE p k u nt) :
    triv p k l u nt s κ pc (c • x) = c * triv p k l u nt s κ pc x := by
  simp only [triv, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs <;> simp

open Classical in
/-- the rational fibre lattice -/
def fibLatQ' : Submodule ℤ (SPX.FibE p k u nt) where
  carrier := {x | (∀ ℓ κ, ∑ t : ZMod p, x (Sum.inl (ℓ, κ, t)) = 0) ∧
    (∀ y, ∃ m : ℤ, (p : ℝ) ^ k * x y = m) ∧
    ∀ κ pc, valid p k l u nt s κ pc → ∀ hsk : s ≤ k, ∀ y : Fin (vdim p k s pc) → ZMod p, ∃ m : ℤ,
      triv p k l u nt s κ pc x +
        ∑ ℓ' : Line p (vdim p k s pc), x (Sum.inl (JL p k s hsk pc ℓ', κ, dot p _ ℓ'.1 y)) = m}
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_, fun κ pc hv hsk w => ?_⟩
    · simp [Finset.sum_add_distrib, hx1 ℓ κ, hy1 ℓ κ]
    · obtain ⟨a, ha⟩ := hx2 z; obtain ⟨b, hb⟩ := hy2 z
      exact ⟨a + b, by simp only [PiLp.add_apply, mul_add, ha, hb]; push_cast; ring⟩
    · obtain ⟨a, ha⟩ := hx3 κ pc hv hsk w; obtain ⟨b, hb⟩ := hy3 κ pc hv hsk w
      refine ⟨a + b, ?_⟩
      rw [triv_add]
      simp only [PiLp.add_apply, Finset.sum_add_distrib]
      push_cast; rw [← ha, ← hb]; ring
  zero_mem' := by
    refine ⟨fun ℓ κ => by simp, fun z => ⟨0, by simp⟩, fun κ pc _ _ w => ⟨0, ?_⟩⟩
    simp [triv]
  smul_mem' := by
    rintro c x ⟨hx1, hx2, hx3⟩
    refine ⟨fun ℓ κ => ?_, fun z => ?_, fun κ pc hv hsk w => ?_⟩
    · simp [← Finset.mul_sum, hx1 ℓ κ]
    · obtain ⟨a, ha⟩ := hx2 z
      exact ⟨c * a, by simp only [PiLp.smul_apply, zsmul_eq_mul]; push_cast; rw [← ha]; ring⟩
    · obtain ⟨a, ha⟩ := hx3 κ pc hv hsk w
      refine ⟨c * a, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ c x, triv_smul]
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      push_cast; rw [← ha]; ring

end Construction

end SPXFAux
end SpherePack
