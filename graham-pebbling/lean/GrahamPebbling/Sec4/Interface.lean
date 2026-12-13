module

public import Mathlib
public import GrahamPebbling.Sec4.Basic
public import GrahamPebbling.Sec4.Params
public import GrahamPebbling.Sec56.Defs

@[expose] public section

/-!
# Interface of §4 (COUNTEREXAMPLE.md §4.1–4.3)

* `HFacts`: the adjacency facts about the graph `H` that §4 uses (to be provided for the concrete `H`).
* `Helpers`: the non-source stones of a configuration, listed by label:
  level-1 vertices `P, R, Z` and the low vertical lines `u_p, u_v, k_{qp}` at levels `2 … L-1`.
* `sec4_main`: if the source `x` carries `2^D - M` stones and the `M < 2^(D-L)` helpers are as
  above, then `s` is reachable, given the §5–6 result in the form of `Sec56.Data.Good`.
-/

namespace Sec4

open Finset

structure HFacts where
  V : Type
  [dec : DecidableEq V]
  G : SimpleGraph V
  x : V
  s : V
  vP : Fin nn → V
  vR : Fin yy → V
  vZ : Fin zz → V
  /-- `uP p j`: the vertex `u_p` on level `j` (`2 ≤ j ≤ L-1`) -/
  uP : Fin nn → ℕ → V
  uZ : Fin zz → ℕ → V
  /-- `kk q p j`: the vertex `k_{qp}` on level `j` -/
  kk : Fin yy → Fin nn → ℕ → V
  /-- `gv A I B`: the vertex of the gate `(A, I, B)` on level `L` -/
  gv : Finset (Fin nn) → Finset (Fin yy) → Finset (Fin zz) → V
  adj_xP : ∀ p, G.Adj x (vP p)
  adj_xR : ∀ q, G.Adj x (vR q)
  adj_xZ : ∀ v, G.Adj x (vZ v)
  adj_PP : ∀ p, p ≠ pstar → G.Adj (vP p) (vP pstar)
  adj_ZP : ∀ v, G.Adj (vZ v) (vP pstar)
  adj_PuP : ∀ p, G.Adj (vP p) (uP p 2)
  adj_ZuZ : ∀ v, G.Adj (vZ v) (uZ v 2)
  adj_Rk : ∀ q p, G.Adj (vR q) (kk q p 2)
  adj_Pk : ∀ q p, G.Adj (vP p) (kk q p 2)
  adj_uP : ∀ p j, 2 ≤ j → j + 2 ≤ LL → G.Adj (uP p j) (uP p (j + 1))
  adj_uZ : ∀ v j, 2 ≤ j → j + 2 ≤ LL → G.Adj (uZ v j) (uZ v (j + 1))
  adj_kk : ∀ q p j, 2 ≤ j → j + 2 ≤ LL → G.Adj (kk q p j) (kk q p (j + 1))
  adj_uP_h : ∀ p j, p ≠ pstar → 2 ≤ j → j + 1 ≤ LL → G.Adj (uP p j) (uP pstar j)
  adj_uZ_h : ∀ v j, 2 ≤ j → j + 1 ≤ LL → G.Adj (uZ v j) (uP pstar j)
  adj_kk_h : ∀ q p j, 2 ≤ j → j + 1 ≤ LL → G.Adj (kk q p j) (uP pstar j)
  adj_gP : ∀ A I B, ValidGate A I B → ∀ p ∈ A, G.Adj (uP p (LL - 1)) (gv A I B)
  adj_gZ : ∀ A I B, ValidGate A I B → ∀ v ∈ B, G.Adj (uZ v (LL - 1)) (gv A I B)
  adj_gk : ∀ A I B, ValidGate A I B → ∀ q ∈ I, ∀ p ∈ A, G.Adj (kk q p (LL - 1)) (gv A I B)
  gate_s : ∀ A I B, ValidGate A I B → WL G (gv A I B) s (DD - LL)

attribute [instance] HFacts.dec

structure Helpers where
  hP : Fin nn → ℕ
  hR : Fin yy → ℕ
  hZ : Fin zz → ℕ
  huP : Fin nn → ℕ → ℕ
  huZ : Fin zz → ℕ → ℕ
  hk : Fin yy → Fin nn → ℕ → ℕ
  supp_uP : ∀ p j, huP p j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL
  supp_uZ : ∀ v j, huZ v j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL
  supp_kk : ∀ q p j, hk q p j ≠ 0 → 2 ≤ j ∧ j + 1 ≤ LL

/-- the number `M` of helpers -/
def Helpers.total (h : Helpers) : ℕ :=
  ∑ p, h.hP p + ∑ q, h.hR q + ∑ v, h.hZ v + ∑ p, ∑ j ∈ range LL, h.huP p j
    + ∑ v, ∑ j ∈ range LL, h.huZ v j + ∑ q, ∑ p, ∑ j ∈ range LL, h.hk q p j

/-- the helpers as a distribution on `H` -/
def HFacts.cfg (F : HFacts) (h : Helpers) : F.V → ℕ :=
  ∑ p, Pi.single (F.vP p) (h.hP p) + ∑ q, Pi.single (F.vR q) (h.hR q)
    + ∑ v, Pi.single (F.vZ v) (h.hZ v) + ∑ p, ∑ j ∈ range LL, Pi.single (F.uP p j) (h.huP p j)
    + ∑ v, ∑ j ∈ range LL, Pi.single (F.uZ v j) (h.huZ v j)
    + ∑ q, ∑ p, ∑ j ∈ range LL, Pi.single (F.kk q p j) (h.hk q p j)

/-- the statement that §5–6 provide (`Pebbling.Sec56.Data.exists_good`) -/
def Sec56Result : Prop :=
  ∀ Dt : Pebbling.Sec56.Data (Fin nn) (Fin yy),
    (10 ^ 4 * Pebbling.Sec56.y ≤ Dt.Xs.card ∨ 10 ^ 4 * Pebbling.Sec56.y ≤ Dt.Vs.card ∨
      5 * Pebbling.Sec56.y ≤ Dt.Z0) →
    ∃ A I Don DR, Dt.Good A I Don DR

end Sec4
