import SpherePack.SPAux19
import SpherePack.SPLem2
import SpherePack.SPAuxUnsplit

/-!
# Proposition 5.3: facts about the pieces of a section
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

/-- copy of `SP.rhs9` -/
def rhs9A (p k : ℕ) [Fact p.Prime] (l u g s : ℕ) (Cerr : ℝ) (𝓛 : Finset (Line p k)) (e : Bool) : ℝ :=
  let A' : ℝ := (p : ℝ) ^ k - 1
  let t : ℝ := 𝓛.card / Fintype.card (Line p k)
  let Lp : ℝ := Real.log p
  let z : ℝ := if l = 1 then k + 1 / 4 else 2 * s - 1 / 4
  let ee : ℝ := if e then 1 else 0
  let E : ℝ := if l = 1 then 1 / 8 * u * Lp * t * (1 - t)
    else -Cerr * k * ((⌈(u * g : ℝ) / (p : ℝ) ^ (k - s)⌉₊ : ℝ) / u) * u * A' * Lp * min t (1 - t)
  u * A' * (t * Real.log (1 / t)) + u * g * Lp * (z * ee * (1 - t) + 1 / 4 * (1 - ee) * t) + E

open Classical in
/-- lines of a piece inside `𝓛` -/
abbrev secLs (h : GoodL p k l u g s) (𝓛 : Finset (Line p k)) (σ : Fin u × PL p k s) :
    Finset (Line p (vdim p k s σ.2)) :=
  univ.filter (fun ℓ' => JL p k s h.hsk σ.2 ℓ' ∈ 𝓛)

open Classical in
lemma secS_eq (h : GoodL p k l u g s) (𝓛 : Finset (Line p k)) (e : Bool) (σ : Fin u × PL p k s) :
    secS p k l u g s h.hsk 𝓛 e σ = lineSet (secLs h 𝓛 σ) (e && decide (isAtt p k l u g s σ.1 σ.2)) := rfl

lemma card_line_pos (v : ℕ) (hv : 1 ≤ v) : (0 : ℝ) < Fintype.card (Line p v) := by
  have h := card_line_real (p := p) v
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have : (1 : ℝ) < (p : ℝ) ^ v := one_lt_pow₀ hp1 (by omega)
  by_contra hc
  push_neg at hc
  have : (Fintype.card (Line p v) : ℝ) * ((p : ℝ) - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
  linarith

/-- the line fraction of a set of lines equals the character fraction -/
lemma t_eq (v : ℕ) (hv : 1 ≤ v) (𝓛' : Finset (Line p v)) (e : Bool) :
    (((lineSet 𝓛' e).card : ℝ) - (if e then 1 else 0)) / ((p : ℝ) ^ v - 1) =
      𝓛'.card / Fintype.card (Line p v) := by
  have h := card_line_real (p := p) v
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hN := card_line_pos (p := p) v hv
  have hpv : (p : ℝ) ^ v - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) ^ v := one_lt_pow₀ hp1 (by omega); linarith
  rw [card_lineSet]
  rw [div_eq_div_iff hpv hN.ne', ← h]
  have hp1' : 1 ≤ p := hp.out.one_lt.le
  cases e <;> simp [Nat.cast_sub hp1'] <;> ring

lemma JL_none_bij (h : GoodL p k l u g s) (ℓ : Line p k) :
    ∃ ℓ' : Line p (vdim p k s none), JL p k s h.hsk none ℓ' = ℓ := ⟨⟨ℓ.1, ℓ.2⟩, rfl⟩

lemma card_secLs_none (h : GoodL p k l u g s) (𝓛 : Finset (Line p k)) (κ : Fin u) :
    (secLs h 𝓛 (κ, none)).card = 𝓛.card := by
  classical
  refine Finset.card_bij (fun ℓ' _ => JL p k s h.hsk none ℓ') (fun ℓ' hℓ' => (mem_filter.mp hℓ').2)
    (fun a _ b _ hab => JL_injective h.hsk _ hab) (fun ℓ hℓ => ?_)
  obtain ⟨ℓ', hℓ'⟩ := JL_none_bij h ℓ
  exact ⟨ℓ', mem_filter.mpr ⟨mem_univ _, hℓ' ▸ hℓ⟩, hℓ'⟩

lemma vdim_none : vdim p k s none = k := rfl

lemma secLs_univ (h : GoodL p k l u g s) (σ : Fin u × PL p k s) :
    secLs h (univ : Finset (Line p k)) σ = univ := by
  classical
  simp [secLs]

end SPAux
end SpherePack
