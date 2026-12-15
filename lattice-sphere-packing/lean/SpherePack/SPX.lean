import SpherePack.SPXF
import SpherePack.SPXB
import SpherePack.SPXAsm

/-!
# The fibre lattices of the proof of Proposition 7.2 ((5.4) for `l = 1`, Proposition 5.3, Proposition 6.1): assembly of `SPXF` and `SPXB`
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPX

variable (p k : ℕ) [Fact p.Prime]

/-- the rational fibre lattice: front construction for layer 1 and the front segment, back construction otherwise -/
def fibLatQ (u v : ℕ) (fp : FibPar) : Submodule ℤ (FibE p k u v) :=
  if fp.l = 1 ∨ fp.front = true then fibLatQF p k u v fp else fibLatQB p k u v fp

def fibScale (u v : ℕ) (fp : FibPar) : FibX p k u v → ℝ :=
  if fp.l = 1 ∨ fp.front = true then fibScaleF p k u v fp else fibScaleB p k u v fp

def fibLat (u v : ℕ) (fp : FibPar) : Submodule ℤ (FibE p k u v) :=
  scaled p k u v (fibLatQ p k u v fp) (fibScale p k u v fp)

def Hfib (u v : ℕ) (fp : FibPar) (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  Hsec p k u v (fibLat p k u v fp) 𝓛 e

lemma fibLatQ_sandwich (u v : ℕ) (fp : FibPar) :
    (∀ x ∈ fibR p k u v, ((p : ℝ) ^ k) • x ∈ fibLatQ p k u v fp) ∧
    (∀ x ∈ fibLatQ p k u v fp, ((p : ℝ) ^ k) • x ∈ fibR p k u v) := by
  unfold fibLatQ
  by_cases h : fp.l = 1 ∨ fp.front = true
  · simp only [h, ↓reduceIte]; exact fibLatQF_sandwich p k u v fp
  · simp only [h, ↓reduceIte]; exact fibLatQB_sandwich p k u v fp

lemma fibLatQ_transl (u v : ℕ) (fp : FibPar) (a : Fin k → ZMod p) (x : FibE p k u v)
    (hx : x ∈ fibLatQ p k u v fp) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ fibLatQ p k u v fp := by
  unfold fibLatQ at hx ⊢
  by_cases h : fp.l = 1 ∨ fp.front = true
  · simp only [h, ↓reduceIte] at hx ⊢; exact fibLatQF_transl p k u v fp a x hx
  · simp only [h, ↓reduceIte] at hx ⊢; exact fibLatQB_transl p k u v fp a x hx

lemma fibScale_pos (u v : ℕ) (fp : FibPar) (y : FibX p k u v) : 0 < fibScale p k u v fp y := by
  unfold fibScale
  by_cases h : fp.l = 1 ∨ fp.front = true
  · simp only [h, ↓reduceIte]; exact fibScaleF_pos p k u v fp y
  · simp only [h, ↓reduceIte]; exact fibScaleB_pos p k u v fp y

lemma fibScale_inl (u v : ℕ) (fp : FibPar) (ℓ : Line p k) (κ : Fin u) (t t' : ZMod p) :
    fibScale p k u v fp (Sum.inl (ℓ, κ, t)) = fibScale p k u v fp (Sum.inl (ℓ, κ, t')) := by
  unfold fibScale
  by_cases h : fp.l = 1 ∨ fp.front = true
  · simp only [h, ↓reduceIte]; exact fibScaleF_inl p k u v fp ℓ κ t t'
  · simp only [h, ↓reduceIte]; exact fibScaleB_inl p k u v fp ℓ κ t t'

/-- The local bound (4.4) for the fibre lattices of the proof of Proposition 7.2: (5.4) for `l = 1`,
Proposition 5.3 for `2 ≤ l ≤ b_*`, Proposition 6.1 for `l > b_*`. -/
theorem lemma3 : ∃ (p₀ k₀ : ℕ) (Cerr β₀ : ℝ), 0 ≤ Cerr ∧ 0 < β₀ ∧ ∀ (p k : ℕ) [Fact p.Prime], p₀ ≤ p →
    16 ≤ k → k₀ ≤ k → (k : ℝ) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ (u v : ℕ) (fp : FibPar) (β : ℝ), 1 ≤ u → 1 ≤ fp.l → 0 < fp.L → fp.L ≤ Real.log p →
    Real.log p ≤ 2 * fp.L →
    (fp.l = 1 → v = u ∧ fp.δ = 1 / 8 ∧ fp.z * fp.L ≤ (k + 1 / 4) * Real.log p) →
    (2 ≤ fp.l → fp.front = true → 2 ≤ fp.s ∧ 2 * fp.s ≤ k ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 8 ∧
      fp.z * fp.L ≤ 2 * fp.s * Real.log p - fp.δ * fp.L ∧ fp.δ * fp.L ≤ Real.log p / 4 ∧ u ≤ v ∧
      0 < β ∧ β ≤ 1 ∧ (k : ℝ) * ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ ≤ 2 * β * u) →
    (2 ≤ fp.l → fp.front = false → 2 ≤ fp.s ∧ (fp.s : ℝ) ≤ Real.log k / 10 ∧ fp.s ∣ k ∧ k ∣ v ∧
      fp.z = 2 * fp.s - fp.δ ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 16 ∧ u ≤ v ∧ 0 < β ∧ β ≤ β₀ ∧
      (v : ℝ) ≤ β * u * (p : ℝ) ^ (k - fp.s) * √(Real.log k / k) ∧ (k : ℝ) ≤ β * u) →
    (Hfib p k u v fp Finset.univ true = 0) ∧
    ∀ 𝓛 e, rhs9 p k u v fp β Cerr 𝓛 e ≤ Hfib p k u v fp 𝓛 e := by
  obtain ⟨pF, CF, hCF, hF⟩ := lemma3F
  obtain ⟨pB, kB, CB, βB, hCB, hβB, hB⟩ := lemma3B
  refine ⟨max pF pB, kB, max CF CB, βB, le_max_of_le_left hCF, hβB, ?_⟩
  intro p k _ hp hk hkk hkp u v fp β hu hl hL0 hLp hL2 h1 hfront hback
  by_cases h : fp.l = 1 ∨ fp.front = true
  · have hFF : 2 ≤ fp.l → 2 ≤ fp.s ∧ 2 * fp.s ≤ k ∧ 0 < fp.δ ∧ fp.δ ≤ 1 / 8 ∧
        fp.z * fp.L ≤ 2 * fp.s * Real.log p - fp.δ * fp.L ∧ fp.δ * fp.L ≤ Real.log p / 4 ∧
        u ≤ v ∧ 0 < β ∧ β ≤ 1 ∧ (k : ℝ) * ⌈(v : ℝ) / (p : ℝ) ^ (k - fp.s)⌉₊ ≤ 2 * β * u := by
      intro h2
      have hfr : fp.front = true := by
        rcases h with h | h
        · omega
        · exact h
      exact hfront h2 hfr
    obtain ⟨hzero, hineq⟩ :=
      hF p k (le_trans (le_max_left _ _) hp) hk hkp u v fp β hu hl hL0 hLp hL2 h1 hFF
    have hHfib : ∀ 𝓛 e, Hfib p k u v fp 𝓛 e =
        Hsec p k u v (scaled p k u v (fibLatQF p k u v fp) (fibScaleF p k u v fp)) 𝓛 e := by
      intro 𝓛 e
      simp only [Hfib, fibLat, fibLatQ, fibScale, h, ↓reduceIte]
    refine ⟨by rw [hHfib]; exact hzero, fun 𝓛 e => ?_⟩
    rw [hHfib]
    refine le_trans ?_ (hineq 𝓛 e)
    refine SPXAsm.rhs9_anti p k u v fp β CF (max CF CB) (le_max_left _ _) (fun hl1 => ?_)
      hL0.le 𝓛 e
    have h2 : 2 ≤ fp.l := by omega
    have hfr : fp.front = true := by
      rcases h with h | h
      · omega
      · exact h
    exact (hfront h2 hfr).2.2.2.2.2.2.2.1.le
  · have hl1 : fp.l ≠ 1 := fun h' => h (Or.inl h')
    have hfr : fp.front = false := by
      cases hf : fp.front
      · rfl
      · exact absurd (Or.inr hf) h
    have h2 : 2 ≤ fp.l := by omega
    have hcond := hback h2 hfr
    obtain ⟨hzero, hineq⟩ :=
      hB p k (le_trans (le_max_right _ _) hp) hk hkk hkp u v fp β hu hl hL0 hLp hL2 h2 hcond
    have hHfib : ∀ 𝓛 e, Hfib p k u v fp 𝓛 e =
        Hsec p k u v (scaled p k u v (fibLatQB p k u v fp) (fibScaleB p k u v fp)) 𝓛 e := by
      intro 𝓛 e
      simp only [Hfib, fibLat, fibLatQ, fibScale, h, ↓reduceIte]
    refine ⟨by rw [hHfib]; exact hzero, fun 𝓛 e => ?_⟩
    rw [hHfib]
    refine le_trans ?_ (hineq 𝓛 e)
    exact SPXAsm.rhs9_anti p k u v fp β CB (max CF CB) (le_max_right _ _)
      (fun _ => hcond.2.2.2.2.2.2.2.2.1.le) hL0.le 𝓛 e

end SPX
end SpherePack
