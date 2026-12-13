module

public import Mathlib
public import GrahamPebbling.Sec4.Sec42

@[expose] public section

/-!
# §4: main statement

Given the §3.2 reduction (the source `x` carries `2^D - M` stones, the `M < 2^(D-L)` other stones
sit on level 1 or on the low lines at levels `2 … L-1`) and the §5–6 result (`Sec56Result`,
i.e. `Pebbling.Sec56.Data.exists_good`), the target `s` is reachable.
-/

namespace Sec4

open Finset HFacts

/-- a gate whose savings cover all helpers: §4.2 or (via §5–6) §4.3 -/
theorem sec4_gate (F : HFacts) (h : Helpers) (h56 : Sec56Result) :
    ∃ A I B, ValidGate A I B ∧ F.GrpG A I B (F.cfg h) h.total 0 := by
  by_cases hcase : 10 ^ 4 * Pebbling.Sec56.y ≤ (toData h).Xs.card ∨
      10 ^ 4 * Pebbling.Sec56.y ≤ (toData h).Vs.card ∨ 5 * Pebbling.Sec56.y ≤ (toData h).Z0
  · obtain ⟨A, I, Don, DR, hG⟩ := h56 (toData h) hcase
    obtain ⟨B, hv, hg⟩ := sec43 F h hG
    exact ⟨A, I, B, hv, hg⟩
  · push_neg at hcase
    obtain ⟨h1, h2, h3⟩ := hcase
    simp only [toData, y_eq] at h1 h2 h3
    exact sec42 F h h1 h2 h3

theorem sec4_main (F : HFacts) (h : Helpers) (C : F.V → ℕ)
    (hM : h.total < 2 ^ (DD - LL))
    (hC : Pi.single F.x (2 ^ DD - h.total) + F.cfg h ≤ C)
    (h56 : Sec56Result) :
    ∃ C', PebblingNumberConjecture.IsReachable F.G C C' ∧ 1 ≤ C' F.s := by
  obtain ⟨A, I, B, hv, hg⟩ := sec4_gate F h h56
  have hr := final_reach LL_le_DD (F.wl_x_g hv) (F.gate_s A I B hv) hM.le hg
  have hr2 : CanGet F.G C F.s 1 := hr.mono (by rw [add_comm]; exact hC) le_rfl
  obtain ⟨C', hR, h1⟩ := hr2
  exact ⟨C', hR.toFC, h1⟩

end Sec4
