module

public import GameColor.Sec3Setup
public import GameColor.Sec3End

@[expose] public section

/-!
# Bob wins with 102 colours (Sections 3–5)
-/

namespace GameColor

theorem bob_wins_102 : BobWinsGame (graph 50 100000 1000) 102 :=
  Sec3.bobWins_setup (fun _ _ _ hF => bob_wins_of_postSetup hF)

end GameColor
