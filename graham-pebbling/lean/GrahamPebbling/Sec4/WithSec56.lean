module

public import Mathlib
public import GrahamPebbling.Sec4.Main
public import GrahamPebbling.Sec56.Main

@[expose] public section

/-!
# §4 with the §5–6 result plugged in
-/

namespace Sec4

theorem sec56Result : Sec56Result := fun Dt h => Pebbling.Sec56.Data.exists_good Dt h

theorem sec4_reach (F : HFacts) (h : Helpers) (C : F.V → ℕ)
    (hM : h.total < 2 ^ (DD - LL))
    (hC : Pi.single F.x (2 ^ DD - h.total) + F.cfg h ≤ C) :
    ∃ C', PebblingNumberConjecture.IsReachable F.G C C' ∧ 1 ≤ C' F.s :=
  sec4_main F h C hM hC sec56Result

end Sec4
