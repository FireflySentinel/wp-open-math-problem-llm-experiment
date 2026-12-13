module

public import Mathlib
public import GrahamPebbling.Main
public import GrahamPebbling.Sec3.Concrete
public import GrahamPebbling.Sec3.ToSec4
public import GrahamPebbling.Sec56.Main

@[expose] public section

/-!
# Final assembly
-/

namespace PebblingLean
open PebblingNumberConjecture

/-- What Sections 4–6 provide for the root s (the hypothesis of
Peb3.Concrete.pebblingNumber_H). -/
def RootSStatement (P : Params) : Prop :=
  ∀ C : Vtx P → ℕ, ∑ v, C v = 2 ^ P.D →
    ∑ v ∈ Finset.univ.erase Vtx.x, C v < 3 * Fintype.card (Vtx P) ^ 2 →
    (∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P.L - 2) → ∃ B, IsReachable (H P) C B ∧ 1 ≤ B Vtx.s

theorem final_of_rootS (hS : RootSStatement P0) :
    ¬ PebblingNumberConjectureStatement ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (D : ℕ), H.Connected ∧
      PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 ∧ PebblingNumber H = 2 ^ D ∧
      2 ^ (D + 1) < PebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ H) := by
  have hH : PebblingNumber (H P0) = 2 ^ P0.D := Peb3.Concrete.pebblingNumber_H P0 hS
  have hprod := prod_lower P0
  unfold Params.Q at hprod
  refine ⟨disproof_of_upper (by unfold Params.Q; exact hH.le), Vtx P0, inferInstance, inferInstance,
    H P0, P0.D, H_connected P0, pebblingNumber_K2, hH, ?_⟩
  rw [pow_succ]
  linarith

/-- **Main theorem.** Graham's pebbling conjecture fails, with G = K₂ and H = H P0:
π(K₂) = 2, π(H) = 2^D and π(K₂ □ H) > 2^(D+1). -/
theorem main_theorem :
    ¬ PebblingNumberConjectureStatement ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (D : ℕ), H.Connected ∧
      PebblingNumber (⊤ : SimpleGraph (Fin 2)) = 2 ∧ PebblingNumber H = 2 ^ D ∧
      2 ^ (D + 1) < PebblingNumber ((⊤ : SimpleGraph (Fin 2)) □ H) :=
  final_of_rootS (Peb3.Concrete.hS_P0 (fun Dt h => Pebbling.Sec56.Data.exists_good Dt h))

end PebblingLean
