import Lander.Construction

/-!
# Radix-Indexed Cell Grouping and 792-Slot Bijection

This module packages:
- `pktFast`: depth-3 radix lookup equal to `pktFormula` on all 256 labels;
- `cellSpec`: the 576-cell grouping into 504 single-entry (`±2`) and 72 four-entry (`±1`) cells;
- `toCellRaw` / `toPacketRaw`: explicit mutual inverses realizing the 792-atom bijection
  between packet slots and cell slots.

All finite identities are verified directly by Lean's kernel via `decide` (no `native_decide`).
-/

namespace Lander

/-- Radix-indexed packet table (`s = 8 * shi + slo`). -/
def pktFast (τ : Fin 8) (shi : Fin 4) (slo : Fin 8) : Packet :=
  match τ.val with
  | 0 => match shi.val with
    | 0 => match slo.val with
      | 0 => .N 0 false 0
      | 1 => .N 0 false 1
      | 2 => .N 0 false 2
      | 3 => .N 0 true 3
      | 4 => .N 1 false 4
      | 5 => .N 1 false 5
      | 6 => .N 1 false 6
      | _ => .N 1 true 7
    | 1 => match slo.val with
      | 0 => .L 2 0 4 2
      | 1 => .L 2 0 4 4
      | 2 => .L 2 0 4 6
      | 3 => .L 0 0 0 1
      | 4 => .L 0 0 0 2
      | 5 => .L 0 0 0 3
      | 6 => .L 0 0 0 4
      | _ => .L 0 0 0 5
    | 2 => match slo.val with
      | 0 => .L 0 0 0 6
      | 1 => .L 0 0 0 7
      | 2 => .L 0 1 1 0
      | 3 => .L 0 1 2 0
      | 4 => .L 0 1 3 0
      | 5 => .L 0 1 4 0
      | 6 => .L 0 1 5 0
      | _ => .L 0 1 6 0
    | _ => match slo.val with
      | 0 => .L 0 1 7 0
      | 1 => .L 0 2 1 1
      | 2 => .L 0 2 2 2
      | 3 => .L 0 2 3 3
      | 4 => .L 0 2 4 4
      | 5 => .L 0 2 5 5
      | 6 => .L 0 2 6 6
      | _ => .L 0 2 7 7
  | 1 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 0 1 0
      | 1 => .Q 5 0 1 1 2
      | 2 => .Q 5 0 2 3 0
      | 3 => .Q 5 0 3 3 1
      | 4 => .Q 5 0 4 1 4
      | 5 => .Q 5 0 5 1 6
      | 6 => .Q 5 0 6 3 4
      | _ => .Q 5 0 7 3 5
    | 1 => match slo.val with
      | 0 => .Q 2 4 2 5 0
      | 1 => .Q 2 4 4 5 2
      | 2 => .Q 2 4 6 5 4
      | 3 => .Q 1 0 1 1 2
      | 4 => .Q 1 0 2 3 1
      | 5 => .Q 1 0 3 3 6
      | 6 => .Q 1 0 4 3 7
      | _ => .Q 1 0 5 5 1
    | 2 => match slo.val with
      | 0 => .Q 1 0 6 7 1
      | 1 => .Q 0 0 7 7 5
      | 2 => .Q 4 1 0 4 3
      | 3 => .Q 3 2 0 7 6
      | 4 => .Q 4 3 0 2 6
      | 5 => .Q 4 4 0 1 3
      | 6 => .Q 4 5 0 2 4
      | _ => .Q 4 6 0 5 1
    | _ => match slo.val with
      | 0 => .Q 4 7 0 4 2
      | 1 => .Q 7 1 1 4 3
      | 2 => .Q 6 2 2 7 6
      | 3 => .Q 7 3 3 2 6
      | 4 => .Q 7 4 4 1 3
      | 5 => .Q 7 5 5 2 4
      | 6 => .Q 7 6 6 5 1
      | _ => .Q 7 7 7 4 2
  | 2 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 0 6 0
      | 1 => .Q 8 0 1 6 0
      | 2 => .Q 5 0 2 6 1
      | 3 => .Q 8 0 3 6 1
      | 4 => .Q 5 0 4 6 2
      | 5 => .Q 8 0 5 6 2
      | 6 => .Q 5 0 6 6 3
      | _ => .Q 8 0 7 6 3
    | 1 => match slo.val with
      | 0 => .Q 2 4 2 7 0
      | 1 => .Q 2 4 4 7 1
      | 2 => .Q 2 4 6 7 4
      | 3 => .Q 1 0 1 2 3
      | 4 => .Q 0 0 2 2 4
      | 5 => .Q 0 0 3 7 4
      | 6 => .Q 0 0 4 3 7
      | _ => .Q 1 0 5 2 7
    | 2 => match slo.val with
      | 0 => .Q 0 0 6 6 7
      | 1 => .Q 1 0 7 7 5
      | 2 => .Q 3 1 0 7 2
      | 3 => .Q 4 2 0 5 4
      | 4 => .Q 4 3 0 1 5
      | 5 => .Q 4 4 0 6 7
      | 6 => .Q 3 5 0 2 4
      | _ => .Q 3 6 0 5 1
    | _ => match slo.val with
      | 0 => .Q 3 7 0 1 2
      | 1 => .Q 6 1 1 7 2
      | 2 => .Q 7 2 2 5 4
      | 3 => .Q 7 3 3 1 5
      | 4 => .Q 7 4 4 6 7
      | 5 => .Q 6 5 5 2 4
      | 6 => .Q 6 6 6 5 1
      | _ => .Q 6 7 7 1 2
  | 3 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 0 2 0
      | 1 => .Q 8 0 0 2 0
      | 2 => .Q 5 0 2 2 1
      | 3 => .Q 8 0 2 2 1
      | 4 => .Q 5 0 4 2 4
      | 5 => .Q 8 0 4 2 4
      | 6 => .Q 5 0 6 2 5
      | _ => .Q 8 0 6 2 5
    | 1 => match slo.val with
      | 0 => .Q 2 4 2 6 0
      | 1 => .Q 2 4 4 6 1
      | 2 => .Q 2 4 6 6 4
      | 3 => .Q 0 0 1 1 2
      | 4 => .Q 1 0 2 2 4
      | 5 => .Q 1 0 3 6 5
      | 6 => .Q 1 0 4 6 2
      | _ => .Q 0 0 5 2 7
    | 2 => match slo.val with
      | 0 => .Q 1 0 6 5 3
      | 1 => .Q 1 0 7 5 2
      | 2 => .Q 4 1 0 7 2
      | 3 => .Q 4 2 0 3 6
      | 4 => .Q 3 3 0 2 6
      | 5 => .Q 3 4 0 6 7
      | 6 => .Q 4 5 0 3 4
      | _ => .Q 4 6 0 4 7
    | _ => match slo.val with
      | 0 => .Q 4 7 0 1 2
      | 1 => .Q 7 1 1 7 2
      | 2 => .Q 7 2 2 3 6
      | 3 => .Q 6 3 3 2 6
      | 4 => .Q 6 4 4 6 7
      | 5 => .Q 7 5 5 3 4
      | 6 => .Q 7 6 6 4 7
      | _ => .Q 7 7 7 1 2
  | 4 => match shi.val with
    | 0 => match slo.val with
      | 0 => .L 2 0 4 0
      | 1 => .Q 2 4 0 1 0
      | 2 => .Q 2 4 0 2 0
      | 3 => .Q 2 4 0 3 0
      | 4 => .L 2 0 4 1
      | 5 => .Q 2 4 1 1 1
      | 6 => .Q 2 4 1 2 1
      | _ => .Q 2 4 1 3 1
    | 1 => match slo.val with
      | 0 => .L 2 0 4 3
      | 1 => .L 2 0 4 5
      | 2 => .L 2 0 4 7
      | 3 => .Q 0 0 1 4 5
      | 4 => .Q 0 0 2 4 6
      | 5 => .Q 0 0 3 6 5
      | 6 => .Q 0 0 4 6 2
      | _ => .Q 0 0 5 5 1
    | 2 => match slo.val with
      | 0 => .Q 0 0 6 7 1
      | 1 => .Q 0 0 7 5 2
      | 2 => .Q 3 1 0 6 3
      | 3 => .Q 3 2 0 5 4
      | 4 => .Q 3 3 0 7 5
      | 5 => .Q 3 4 0 1 3
      | 6 => .Q 3 5 0 3 4
      | _ => .Q 3 6 0 2 1
    | _ => match slo.val with
      | 0 => .Q 3 7 0 3 5
      | 1 => .Q 6 1 1 6 3
      | 2 => .Q 6 2 2 5 4
      | 3 => .Q 6 3 3 7 5
      | 4 => .Q 6 4 4 1 3
      | 5 => .Q 6 5 5 3 4
      | 6 => .Q 6 6 6 2 1
      | _ => .Q 6 7 7 3 5
  | 5 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 8 0 0 1 0
      | 1 => .Q 8 0 1 1 2
      | 2 => .Q 8 0 2 3 0
      | 3 => .Q 8 0 3 3 1
      | 4 => .Q 8 0 4 1 4
      | 5 => .Q 8 0 5 1 6
      | 6 => .Q 8 0 6 3 4
      | _ => .Q 8 0 7 3 5
    | 1 => match slo.val with
      | 0 => .Q 2 4 3 2 2
      | 1 => .Q 2 4 5 2 3
      | 2 => .Q 2 4 7 5 6
      | 3 => .Q 1 0 1 4 5
      | 4 => .Q 1 0 2 4 6
      | 5 => .L 1 0 0 3
      | 6 => .Q 1 0 4 4 3
      | _ => .Q 1 0 5 1 4
    | 2 => match slo.val with
      | 0 => .Q 1 0 6 6 7
      | 1 => .Q 0 0 7 1 6
      | 2 => .L 1 1 1 0
      | 3 => .Q 3 2 0 3 6
      | 4 => .Q 4 3 0 7 5
      | 5 => .Q 4 4 0 5 7
      | 6 => .Q 4 5 0 6 1
      | _ => .Q 4 6 0 2 1
    | _ => match slo.val with
      | 0 => .Q 4 7 0 3 5
      | 1 => .L 1 2 1 1
      | 2 => .Q 6 2 2 3 6
      | 3 => .Q 7 3 3 7 5
      | 4 => .Q 7 4 4 5 7
      | 5 => .Q 7 5 5 6 1
      | 6 => .Q 7 6 6 2 1
      | _ => .Q 7 7 7 3 5
  | 6 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 1 5 0
      | 1 => .Q 8 0 0 5 0
      | 2 => .Q 5 0 3 5 1
      | 3 => .Q 8 0 2 5 1
      | 4 => .Q 5 0 5 5 2
      | 5 => .Q 8 0 4 5 2
      | 6 => .Q 5 0 7 5 3
      | _ => .Q 8 0 6 5 3
    | 1 => match slo.val with
      | 0 => .Q 2 4 3 1 2
      | 1 => .Q 2 4 5 1 3
      | 2 => .Q 2 4 7 7 5
      | 3 => .L 1 0 0 1
      | 4 => .Q 0 0 2 3 1
      | 5 => .Q 0 0 3 3 6
      | 6 => .Q 0 0 4 4 3
      | _ => .L 1 0 0 5
    | 2 => match slo.val with
      | 0 => .Q 0 0 6 5 3
      | 1 => .L 1 0 0 7
      | 2 => .Q 3 1 0 4 3
      | 3 => .Q 4 2 0 7 6
      | 4 => .L 1 1 3 0
      | 5 => .L 1 1 4 0
      | 6 => .Q 3 5 0 6 1
      | _ => .Q 3 6 0 4 7
    | _ => match slo.val with
      | 0 => .Q 3 7 0 4 2
      | 1 => .Q 6 1 1 4 3
      | 2 => .Q 7 2 2 7 6
      | 3 => .L 1 2 3 3
      | 4 => .L 1 2 4 4
      | 5 => .Q 6 5 5 6 1
      | 6 => .Q 6 6 6 4 7
      | _ => .Q 6 7 7 4 2
  | _ => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 1 7 0
      | 1 => .Q 8 0 1 7 0
      | 2 => .Q 5 0 3 7 1
      | 3 => .Q 8 0 3 7 1
      | 4 => .Q 5 0 5 7 2
      | 5 => .Q 8 0 5 7 2
      | 6 => .Q 5 0 7 7 3
      | _ => .Q 8 0 7 7 3
    | 1 => match slo.val with
      | 0 => .Q 2 4 3 3 2
      | 1 => .Q 2 4 5 3 3
      | 2 => .Q 2 4 7 6 5
      | 3 => .Q 0 0 1 2 3
      | 4 => .L 1 0 0 2
      | 5 => .Q 1 0 3 7 4
      | 6 => .L 1 0 0 4
      | _ => .Q 0 0 5 1 4
    | 2 => match slo.val with
      | 0 => .L 1 0 0 6
      | 1 => .Q 1 0 7 1 6
      | 2 => .Q 4 1 0 6 3
      | 3 => .L 1 1 2 0
      | 4 => .Q 3 3 0 1 5
      | 5 => .Q 3 4 0 5 7
      | 6 => .L 1 1 5 0
      | _ => .L 1 1 6 0
    | _ => match slo.val with
      | 0 => .L 1 1 7 0
      | 1 => .Q 7 1 1 6 3
      | 2 => .L 1 2 2 2
      | 3 => .Q 6 3 3 1 5
      | 4 => .Q 6 4 4 5 7
      | 5 => .L 1 2 5 5
      | 6 => .L 1 2 6 6
      | _ => .L 1 2 7 7

/-- Grouping of all 792 atoms across the 576 coset cells `(r, u, b)`. -/
def cellSpec (r : Fin 9) (u b : Fin 8) : CellData :=
  match r.val with
  | 0 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (0, 1) false (0, 2) false (0, 3) true
      | 1 => .four (0, 11) false (3, 11) true (4, 11) true (7, 11) true
      | 2 => .four (0, 12) false (2, 12) true (4, 12) true (6, 12) true
      | 3 => .four (0, 13) false (2, 13) true (4, 13) true (6, 13) true
      | 4 => .four (0, 14) false (2, 14) true (4, 14) true (6, 14) true
      | 5 => .four (0, 15) false (3, 15) true (4, 15) true (7, 15) true
      | 6 => .four (0, 16) false (2, 16) true (4, 16) true (6, 16) true
      | _ => .four (0, 17) false (1, 17) true (4, 17) true (5, 17) true
    | 1 => match b.val with
      | 0 => .one (0, 18) true
      | 1 => .one (0, 25) true
      | 2 => .one (3, 11) false
      | 3 => .one (3, 11) false
      | 4 => .one (7, 15) false
      | 5 => .one (7, 15) true
      | 6 => .one (5, 17) false
      | _ => .one (5, 17) true
    | 2 => match b.val with
      | 0 => .one (0, 19) true
      | 1 => .one (7, 11) false
      | 2 => .one (0, 26) true
      | 3 => .one (7, 11) false
      | 4 => .one (2, 12) false
      | 5 => .one (3, 15) false
      | 6 => .one (2, 12) true
      | _ => .one (3, 15) false
    | 3 => match b.val with
      | 0 => .one (0, 20) true
      | 1 => .one (6, 12) false
      | 2 => .one (6, 12) true
      | 3 => .one (0, 27) true
      | 4 => .one (2, 14) false
      | 5 => .one (6, 13) false
      | 6 => .one (6, 13) false
      | _ => .one (2, 14) false
    | 4 => match b.val with
      | 0 => .one (0, 21) true
      | 1 => .one (4, 11) false
      | 2 => .one (4, 12) false
      | 3 => .one (6, 14) false
      | 4 => .one (0, 28) true
      | 5 => .one (4, 11) false
      | 6 => .one (4, 12) false
      | _ => .one (6, 14) false
    | 5 => match b.val with
      | 0 => .one (0, 22) true
      | 1 => .one (4, 15) false
      | 2 => .one (4, 17) false
      | 3 => .one (6, 16) false
      | 4 => .one (4, 15) true
      | 5 => .one (0, 29) true
      | 6 => .one (6, 16) true
      | _ => .one (4, 17) true
    | 6 => match b.val with
      | 0 => .one (0, 23) true
      | 1 => .one (2, 16) true
      | 2 => .one (4, 14) false
      | 3 => .one (4, 13) false
      | 4 => .one (4, 14) true
      | 5 => .one (4, 13) false
      | 6 => .one (0, 30) true
      | _ => .one (2, 16) false
    | _ => match b.val with
      | 0 => .one (0, 24) true
      | 1 => .one (4, 16) false
      | 2 => .one (1, 17) true
      | 3 => .one (2, 13) true
      | 4 => .one (2, 13) false
      | 5 => .one (1, 17) false
      | 6 => .one (4, 16) true
      | _ => .one (0, 31) true
  | 1 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 4) false (0, 5) false (0, 6) false (0, 7) true
      | 1 => .four (1, 11) true (2, 11) true (5, 11) true (6, 11) false
      | 2 => .four (1, 12) true (3, 12) true (5, 12) true (7, 12) false
      | 3 => .four (1, 13) true (3, 13) true (5, 13) false (7, 13) true
      | 4 => .four (1, 14) true (3, 14) true (5, 14) true (7, 14) false
      | 5 => .four (1, 15) true (2, 15) true (5, 15) true (6, 15) false
      | 6 => .four (1, 16) true (3, 16) true (5, 16) true (7, 16) false
      | _ => .four (2, 17) true (3, 17) true (6, 17) false (7, 17) true
    | 1 => match b.val with
      | 0 => .one (5, 18) true
      | 1 => .one (5, 25) true
      | 2 => .one (1, 11) false
      | 3 => .one (1, 11) true
      | 4 => .one (5, 15) false
      | 5 => .one (5, 15) true
      | 6 => .one (7, 17) false
      | _ => .one (7, 17) true
    | 2 => match b.val with
      | 0 => .one (7, 19) true
      | 1 => .one (2, 11) false
      | 2 => .one (7, 26) true
      | 3 => .one (2, 11) false
      | 4 => .one (3, 12) false
      | 5 => .one (2, 15) false
      | 6 => .one (3, 12) true
      | _ => .one (2, 15) false
    | 3 => match b.val with
      | 0 => .one (6, 20) true
      | 1 => .one (1, 12) false
      | 2 => .one (1, 12) false
      | 3 => .one (6, 27) true
      | 4 => .one (1, 14) false
      | 5 => .one (1, 13) true
      | 6 => .one (1, 13) false
      | _ => .one (1, 14) false
    | 4 => match b.val with
      | 0 => .one (6, 21) true
      | 1 => .one (5, 11) false
      | 2 => .one (5, 12) false
      | 3 => .one (5, 14) false
      | 4 => .one (6, 28) true
      | 5 => .one (5, 11) false
      | 6 => .one (5, 12) false
      | _ => .one (5, 14) false
    | 5 => match b.val with
      | 0 => .one (7, 22) true
      | 1 => .one (1, 15) false
      | 2 => .one (3, 17) false
      | 3 => .one (3, 16) false
      | 4 => .one (1, 15) true
      | 5 => .one (7, 29) true
      | 6 => .one (3, 16) false
      | _ => .one (3, 17) true
    | 6 => match b.val with
      | 0 => .one (7, 23) true
      | 1 => .one (5, 16) false
      | 2 => .one (3, 14) false
      | 3 => .one (3, 13) true
      | 4 => .one (3, 14) false
      | 5 => .one (3, 13) false
      | 6 => .one (7, 30) true
      | _ => .one (5, 16) false
    | _ => match b.val with
      | 0 => .one (7, 24) true
      | 1 => .one (1, 16) false
      | 2 => .one (2, 17) true
      | 3 => .one (7, 13) false
      | 4 => .one (7, 13) false
      | 5 => .one (2, 17) false
      | 6 => .one (1, 16) false
      | _ => .one (7, 31) true
  | 2 => match u.val with
    | 0 => match b.val with
      | 0 => .one (0, 0) true
      | 1 => .one (0, 1) true
      | 2 => .one (0, 2) true
      | 3 => .one (0, 3) true
      | 4 => .one (0, 4) true
      | 5 => .one (0, 5) true
      | 6 => .one (0, 6) true
      | _ => .one (0, 7) true
    | 1 => match b.val with
      | 0 => .one (4, 1) false
      | 1 => .one (4, 5) false
      | 2 => .one (6, 8) false
      | 3 => .one (6, 9) false
      | 4 => .one (4, 5) true
      | 5 => .one (4, 1) true
      | 6 => .one (6, 9) true
      | _ => .one (6, 8) true
    | 2 => match b.val with
      | 0 => .one (4, 2) false
      | 1 => .one (4, 6) false
      | 2 => .one (5, 8) false
      | 3 => .one (5, 9) false
      | 4 => .one (5, 8) false
      | 5 => .one (5, 9) false
      | 6 => .one (4, 2) true
      | _ => .one (4, 6) true
    | 3 => match b.val with
      | 0 => .one (4, 3) false
      | 1 => .one (4, 7) false
      | 2 => .one (7, 8) false
      | 3 => .one (7, 9) false
      | 4 => .one (7, 9) true
      | 5 => .one (7, 8) true
      | 6 => .one (4, 7) true
      | _ => .one (4, 3) true
    | 4 => match b.val with
      | 0 => .four (4, 0) false (4, 1) true (4, 2) true (4, 3) true
      | 1 => .four (4, 4) false (4, 5) true (4, 6) true (4, 7) true
      | 2 => .four (0, 8) false (1, 8) true (2, 8) true (3, 8) true
      | 3 => .four (4, 8) false (5, 8) true (6, 8) true (7, 8) true
      | 4 => .four (0, 9) false (1, 9) true (2, 9) true (3, 9) true
      | 5 => .four (4, 9) false (5, 9) true (6, 9) true (7, 9) true
      | 6 => .four (0, 10) false (1, 10) true (2, 10) true (3, 10) true
      | _ => .four (4, 10) false (5, 10) true (6, 10) true (7, 10) true
    | 5 => match b.val with
      | 0 => .one (1, 8) false
      | 1 => .one (1, 8) false
      | 2 => .one (1, 9) false
      | 3 => .one (1, 9) false
      | 4 => .one (1, 10) false
      | 5 => .one (1, 10) false
      | 6 => .one (5, 10) false
      | _ => .one (5, 10) true
    | 6 => match b.val with
      | 0 => .one (3, 8) false
      | 1 => .one (3, 9) false
      | 2 => .one (3, 8) true
      | 3 => .one (3, 9) true
      | 4 => .one (3, 10) false
      | 5 => .one (7, 10) false
      | 6 => .one (3, 10) true
      | _ => .one (7, 10) true
    | _ => match b.val with
      | 0 => .one (2, 8) false
      | 1 => .one (2, 9) false
      | 2 => .one (2, 9) false
      | 3 => .one (2, 8) true
      | 4 => .one (2, 10) false
      | 5 => .one (6, 10) false
      | 6 => .one (6, 10) true
      | _ => .one (2, 10) true
  | 3 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (0, 1) false (0, 2) false (0, 3) true
      | 1 => .one (0, 11) true
      | 2 => .one (0, 12) true
      | 3 => .one (0, 13) true
      | 4 => .one (0, 14) true
      | 5 => .one (0, 15) true
      | 6 => .one (0, 16) true
      | _ => .one (0, 17) true
    | 1 => match b.val with
      | 0 => .four (0, 18) false (2, 18) true (4, 18) true (6, 18) true
      | 1 => .one (0, 25) true
      | 2 => .one (2, 24) false
      | 3 => .one (4, 21) false
      | 4 => .one (2, 24) true
      | 5 => .one (7, 20) false
      | 6 => .one (4, 21) true
      | _ => .one (7, 20) true
    | 2 => match b.val with
      | 0 => .four (0, 19) false (1, 19) true (4, 19) true (5, 19) true
      | 1 => .one (4, 23) false
      | 2 => .one (0, 26) true
      | 3 => .one (2, 22) false
      | 4 => .one (2, 22) false
      | 5 => .one (4, 23) true
      | 6 => .one (3, 20) false
      | _ => .one (3, 20) false
    | 3 => match b.val with
      | 0 => .four (0, 20) false (3, 20) true (4, 20) true (7, 20) true
      | 1 => .one (4, 24) true
      | 2 => .one (4, 22) true
      | 3 => .one (0, 27) true
      | 4 => .one (4, 22) false
      | 5 => .one (4, 24) false
      | 6 => .one (5, 19) false
      | _ => .one (5, 19) true
    | 4 => match b.val with
      | 0 => .four (0, 21) false (3, 21) true (4, 21) true (7, 21) true
      | 1 => .one (6, 24) true
      | 2 => .one (6, 24) false
      | 3 => .one (6, 18) false
      | 4 => .one (0, 28) true
      | 5 => .one (6, 23) false
      | 6 => .one (6, 18) true
      | _ => .one (6, 23) false
    | 5 => match b.val with
      | 0 => .four (0, 22) false (2, 22) true (4, 22) true (6, 22) true
      | 1 => .one (2, 23) false
      | 2 => .one (2, 23) true
      | 3 => .one (4, 19) false
      | 4 => .one (4, 19) false
      | 5 => .one (0, 29) true
      | 6 => .one (7, 21) false
      | _ => .one (7, 21) false
    | 6 => match b.val with
      | 0 => .four (0, 23) false (2, 23) true (4, 23) true (6, 23) true
      | 1 => .one (6, 22) false
      | 2 => .one (6, 22) false
      | 3 => .one (4, 18) false
      | 4 => .one (4, 18) false
      | 5 => .one (3, 21) true
      | 6 => .one (0, 30) true
      | _ => .one (3, 21) false
    | _ => match b.val with
      | 0 => .four (0, 24) false (2, 24) true (4, 24) true (6, 24) true
      | 1 => .one (4, 20) false
      | 2 => .one (2, 18) false
      | 3 => .one (1, 19) false
      | 4 => .one (2, 18) false
      | 5 => .one (4, 20) false
      | 6 => .one (1, 19) false
      | _ => .one (0, 31) true
  | 4 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 4) false (0, 5) false (0, 6) false (0, 7) true
      | 1 => .one (6, 11) true
      | 2 => .one (7, 12) true
      | 3 => .one (5, 13) true
      | 4 => .one (7, 14) true
      | 5 => .one (6, 15) true
      | 6 => .one (7, 16) true
      | _ => .one (6, 17) true
    | 1 => match b.val with
      | 0 => .four (1, 18) true (3, 18) true (5, 18) false (7, 18) true
      | 1 => .one (5, 25) true
      | 2 => .one (3, 24) false
      | 3 => .one (1, 21) false
      | 4 => .one (3, 24) true
      | 5 => .one (2, 20) false
      | 6 => .one (1, 21) false
      | _ => .one (2, 20) true
    | 2 => match b.val with
      | 0 => .four (2, 19) true (3, 19) true (6, 19) true (7, 19) false
      | 1 => .one (5, 23) false
      | 2 => .one (7, 26) true
      | 3 => .one (1, 22) true
      | 4 => .one (1, 22) false
      | 5 => .one (5, 23) false
      | 6 => .one (1, 20) false
      | _ => .one (1, 20) true
    | 3 => match b.val with
      | 0 => .four (1, 20) true (2, 20) true (5, 20) true (6, 20) false
      | 1 => .one (5, 24) false
      | 2 => .one (3, 22) false
      | 3 => .one (6, 27) true
      | 4 => .one (3, 22) false
      | 5 => .one (5, 24) false
      | 6 => .one (3, 19) false
      | _ => .one (3, 19) true
    | 4 => match b.val with
      | 0 => .four (1, 21) true (2, 21) true (5, 21) true (6, 21) false
      | 1 => .one (1, 24) true
      | 2 => .one (1, 24) false
      | 3 => .one (1, 18) false
      | 4 => .one (6, 28) true
      | 5 => .one (3, 23) false
      | 6 => .one (1, 18) true
      | _ => .one (3, 23) false
    | 5 => match b.val with
      | 0 => .four (1, 22) true (3, 22) true (5, 22) true (7, 22) false
      | 1 => .one (1, 23) false
      | 2 => .one (1, 23) false
      | 3 => .one (2, 19) true
      | 4 => .one (2, 19) false
      | 5 => .one (7, 29) true
      | 6 => .one (5, 21) true
      | _ => .one (5, 21) false
    | 6 => match b.val with
      | 0 => .four (1, 23) true (3, 23) true (5, 23) true (7, 23) false
      | 1 => .one (5, 22) false
      | 2 => .one (5, 22) true
      | 3 => .one (7, 18) false
      | 4 => .one (7, 18) true
      | 5 => .one (2, 21) false
      | 6 => .one (7, 30) true
      | _ => .one (2, 21) false
    | _ => match b.val with
      | 0 => .four (1, 24) true (3, 24) true (5, 24) true (7, 24) false
      | 1 => .one (5, 20) true
      | 2 => .one (3, 18) false
      | 3 => .one (6, 19) true
      | 4 => .one (3, 18) false
      | 5 => .one (5, 20) false
      | 6 => .one (6, 19) false
      | _ => .one (7, 31) true
  | 5 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (1, 0) true (2, 0) true (3, 0) true
      | 1 => .four (0, 1) false (1, 1) true (6, 0) true (7, 0) true
      | 2 => .four (0, 2) false (1, 2) true (2, 2) true (3, 2) true
      | 3 => .four (0, 3) false (1, 3) true (6, 2) true (7, 2) true
      | 4 => .four (0, 4) false (1, 4) true (2, 4) true (3, 4) true
      | 5 => .four (0, 5) false (1, 5) true (6, 4) true (7, 4) true
      | 6 => .four (0, 6) false (1, 6) true (2, 6) true (3, 6) true
      | _ => .four (0, 7) false (1, 7) true (6, 6) true (7, 6) true
    | 1 => match b.val with
      | 0 => .one (1, 0) false
      | 1 => .one (1, 0) false
      | 2 => .one (1, 1) false
      | 3 => .one (1, 1) true
      | 4 => .one (1, 4) false
      | 5 => .one (1, 4) false
      | 6 => .one (1, 5) false
      | _ => .one (1, 5) true
    | 2 => match b.val with
      | 0 => .one (3, 0) false
      | 1 => .one (3, 2) false
      | 2 => .one (3, 0) false
      | 3 => .one (3, 2) false
      | 4 => .one (3, 4) false
      | 5 => .one (3, 6) false
      | 6 => .one (3, 4) false
      | _ => .one (3, 6) false
    | 3 => match b.val with
      | 0 => .one (1, 2) false
      | 1 => .one (1, 3) false
      | 2 => .one (1, 3) true
      | 3 => .one (1, 2) false
      | 4 => .one (1, 6) false
      | 5 => .one (1, 7) false
      | 6 => .one (1, 7) true
      | _ => .one (1, 6) false
    | 4 => match b.val with
      | 0 => .one (4, 0) true
      | 1 => .one (4, 4) true
      | 2 => .one (0, 8) true
      | 3 => .one (4, 8) true
      | 4 => .one (0, 9) true
      | 5 => .one (4, 9) true
      | 6 => .one (0, 10) true
      | _ => .one (4, 10) true
    | 5 => match b.val with
      | 0 => .one (6, 0) false
      | 1 => .one (6, 2) false
      | 2 => .one (6, 4) false
      | 3 => .one (6, 6) false
      | 4 => .one (6, 2) true
      | 5 => .one (6, 0) false
      | 6 => .one (6, 6) true
      | _ => .one (6, 4) false
    | 6 => match b.val with
      | 0 => .one (2, 0) false
      | 1 => .one (2, 2) false
      | 2 => .one (2, 4) false
      | 3 => .one (2, 6) false
      | 4 => .one (2, 4) false
      | 5 => .one (2, 6) true
      | 6 => .one (2, 0) false
      | _ => .one (2, 2) true
    | _ => match b.val with
      | 0 => .one (7, 0) false
      | 1 => .one (7, 2) false
      | 2 => .one (7, 4) false
      | 3 => .one (7, 6) false
      | 4 => .one (7, 6) true
      | 5 => .one (7, 4) false
      | 6 => .one (7, 2) false
      | _ => .one (7, 0) true
  | 6 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (0, 1) false (0, 2) false (0, 3) true
      | 1 => .one (0, 11) true
      | 2 => .one (0, 12) true
      | 3 => .one (0, 13) true
      | 4 => .one (0, 14) true
      | 5 => .one (0, 15) true
      | 6 => .one (0, 16) true
      | _ => .one (0, 17) true
    | 1 => match b.val with
      | 0 => .one (0, 18) true
      | 1 => .four (0, 25) false (2, 25) true (4, 25) true (6, 25) true
      | 2 => .one (2, 31) false
      | 3 => .one (4, 28) false
      | 4 => .one (2, 31) false
      | 5 => .one (7, 27) false
      | 6 => .one (4, 28) false
      | _ => .one (7, 27) true
    | 2 => match b.val with
      | 0 => .one (0, 19) true
      | 1 => .one (4, 30) false
      | 2 => .four (0, 26) false (1, 26) true (4, 26) true (5, 26) true
      | 3 => .one (2, 29) false
      | 4 => .one (2, 29) false
      | 5 => .one (4, 30) false
      | 6 => .one (3, 27) false
      | _ => .one (3, 27) false
    | 3 => match b.val with
      | 0 => .one (0, 20) true
      | 1 => .one (4, 31) false
      | 2 => .one (4, 29) false
      | 3 => .four (0, 27) false (3, 27) true (4, 27) true (7, 27) true
      | 4 => .one (4, 29) false
      | 5 => .one (4, 31) false
      | 6 => .one (5, 26) false
      | _ => .one (5, 26) true
    | 4 => match b.val with
      | 0 => .one (0, 21) true
      | 1 => .one (6, 31) true
      | 2 => .one (6, 31) false
      | 3 => .one (6, 25) false
      | 4 => .four (0, 28) false (3, 28) true (4, 28) true (7, 28) true
      | 5 => .one (6, 30) false
      | 6 => .one (6, 25) true
      | _ => .one (6, 30) false
    | 5 => match b.val with
      | 0 => .one (0, 22) true
      | 1 => .one (2, 30) false
      | 2 => .one (2, 30) false
      | 3 => .one (4, 26) false
      | 4 => .one (4, 26) false
      | 5 => .four (0, 29) false (2, 29) true (4, 29) true (6, 29) true
      | 6 => .one (7, 28) true
      | _ => .one (7, 28) false
    | 6 => match b.val with
      | 0 => .one (0, 23) true
      | 1 => .one (6, 29) false
      | 2 => .one (6, 29) true
      | 3 => .one (4, 25) false
      | 4 => .one (4, 25) false
      | 5 => .one (3, 28) true
      | 6 => .four (0, 30) false (2, 30) true (4, 30) true (6, 30) true
      | _ => .one (3, 28) false
    | _ => match b.val with
      | 0 => .one (0, 24) true
      | 1 => .one (4, 27) false
      | 2 => .one (2, 25) false
      | 3 => .one (1, 26) false
      | 4 => .one (2, 25) false
      | 5 => .one (4, 27) false
      | 6 => .one (1, 26) false
      | _ => .four (0, 31) false (2, 31) true (4, 31) true (6, 31) true
  | 7 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 4) false (0, 5) false (0, 6) false (0, 7) true
      | 1 => .one (6, 11) true
      | 2 => .one (7, 12) true
      | 3 => .one (5, 13) true
      | 4 => .one (7, 14) true
      | 5 => .one (6, 15) true
      | 6 => .one (7, 16) true
      | _ => .one (6, 17) true
    | 1 => match b.val with
      | 0 => .one (5, 18) true
      | 1 => .four (1, 25) true (3, 25) true (5, 25) false (7, 25) true
      | 2 => .one (3, 31) false
      | 3 => .one (1, 28) false
      | 4 => .one (3, 31) true
      | 5 => .one (2, 27) false
      | 6 => .one (1, 28) false
      | _ => .one (2, 27) false
    | 2 => match b.val with
      | 0 => .one (7, 19) true
      | 1 => .one (5, 30) false
      | 2 => .four (2, 26) true (3, 26) true (6, 26) true (7, 26) false
      | 3 => .one (1, 29) false
      | 4 => .one (1, 29) false
      | 5 => .one (5, 30) true
      | 6 => .one (1, 27) false
      | _ => .one (1, 27) false
    | 3 => match b.val with
      | 0 => .one (6, 20) true
      | 1 => .one (5, 31) false
      | 2 => .one (3, 29) true
      | 3 => .four (1, 27) true (2, 27) true (5, 27) true (6, 27) false
      | 4 => .one (3, 29) false
      | 5 => .one (5, 31) false
      | 6 => .one (3, 26) false
      | _ => .one (3, 26) false
    | 4 => match b.val with
      | 0 => .one (6, 21) true
      | 1 => .one (1, 31) false
      | 2 => .one (1, 31) false
      | 3 => .one (1, 25) false
      | 4 => .four (1, 28) true (2, 28) true (5, 28) true (6, 28) false
      | 5 => .one (3, 30) true
      | 6 => .one (1, 25) false
      | _ => .one (3, 30) false
    | 5 => match b.val with
      | 0 => .one (7, 22) true
      | 1 => .one (1, 30) false
      | 2 => .one (1, 30) false
      | 3 => .one (2, 26) false
      | 4 => .one (2, 26) false
      | 5 => .four (1, 29) true (3, 29) true (5, 29) true (7, 29) false
      | 6 => .one (5, 28) false
      | _ => .one (5, 28) false
    | 6 => match b.val with
      | 0 => .one (7, 23) true
      | 1 => .one (5, 29) false
      | 2 => .one (5, 29) true
      | 3 => .one (7, 25) false
      | 4 => .one (7, 25) false
      | 5 => .one (2, 28) false
      | 6 => .four (1, 30) true (3, 30) true (5, 30) true (7, 30) false
      | _ => .one (2, 28) false
    | _ => match b.val with
      | 0 => .one (7, 24) true
      | 1 => .one (5, 27) false
      | 2 => .one (3, 25) false
      | 3 => .one (6, 26) false
      | 4 => .one (3, 25) true
      | 5 => .one (5, 27) false
      | 6 => .one (6, 26) false
      | _ => .four (1, 31) true (3, 31) true (5, 31) true (7, 31) false
  | _ => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (3, 1) true (5, 0) true (6, 1) true
      | 1 => .four (0, 1) false (2, 1) true (5, 1) true (7, 1) true
      | 2 => .four (0, 2) false (3, 3) true (5, 2) true (6, 3) true
      | 3 => .four (0, 3) false (2, 3) true (5, 3) true (7, 3) true
      | 4 => .four (0, 4) false (3, 5) true (5, 4) true (6, 5) true
      | 5 => .four (0, 5) false (2, 5) true (5, 5) true (7, 5) true
      | 6 => .four (0, 6) false (3, 7) true (5, 6) true (6, 7) true
      | _ => .four (0, 7) false (2, 7) true (5, 7) true (7, 7) true
    | 1 => match b.val with
      | 0 => .one (5, 0) false
      | 1 => .one (5, 0) false
      | 2 => .one (5, 1) false
      | 3 => .one (5, 1) true
      | 4 => .one (5, 4) false
      | 5 => .one (5, 4) false
      | 6 => .one (5, 5) false
      | _ => .one (5, 5) true
    | 2 => match b.val with
      | 0 => .one (3, 1) false
      | 1 => .one (3, 3) false
      | 2 => .one (3, 1) false
      | 3 => .one (3, 3) false
      | 4 => .one (3, 5) false
      | 5 => .one (3, 7) false
      | 6 => .one (3, 5) false
      | _ => .one (3, 7) false
    | 3 => match b.val with
      | 0 => .one (5, 2) false
      | 1 => .one (5, 3) false
      | 2 => .one (5, 3) true
      | 3 => .one (5, 2) false
      | 4 => .one (5, 6) false
      | 5 => .one (5, 7) false
      | 6 => .one (5, 7) true
      | _ => .one (5, 6) false
    | 4 => match b.val with
      | 0 => .one (4, 0) true
      | 1 => .one (4, 4) true
      | 2 => .one (0, 8) true
      | 3 => .one (4, 8) true
      | 4 => .one (0, 9) true
      | 5 => .one (4, 9) true
      | 6 => .one (0, 10) true
      | _ => .one (4, 10) true
    | 5 => match b.val with
      | 0 => .one (6, 1) false
      | 1 => .one (6, 3) false
      | 2 => .one (6, 5) false
      | 3 => .one (6, 7) false
      | 4 => .one (6, 3) true
      | 5 => .one (6, 1) false
      | 6 => .one (6, 7) true
      | _ => .one (6, 5) false
    | 6 => match b.val with
      | 0 => .one (2, 1) false
      | 1 => .one (2, 3) false
      | 2 => .one (2, 5) false
      | 3 => .one (2, 7) false
      | 4 => .one (2, 5) false
      | 5 => .one (2, 7) true
      | 6 => .one (2, 1) false
      | _ => .one (2, 3) true
    | _ => match b.val with
      | 0 => .one (7, 1) false
      | 1 => .one (7, 3) false
      | 2 => .one (7, 5) false
      | 3 => .one (7, 7) false
      | 4 => .one (7, 7) true
      | 5 => .one (7, 5) false
      | 6 => .one (7, 3) false
      | _ => .one (7, 1) true

/-- Forward map from packet slots `(τ, 8*shi+slo, k)` to cell slots `((r, u, b), j)`. -/
def toCellRaw (τ : Fin 8) (shi : Fin 4) (slo : Fin 8) (k : Fin 6) : Cell × Fin 4 :=
  match τ.val with
  | 0 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 0), 0) | 1 => ((3, 0, 0), 0) | 2 => ((6, 0, 0), 0) | 3 => ((2, 0, 0), 0) | 4 => ((5, 0, 0), 0) | _ => ((8, 0, 0), 0)
      | 1 => match k.val with | 0 => ((0, 0, 0), 1) | 1 => ((3, 0, 0), 1) | 2 => ((6, 0, 0), 1) | 3 => ((2, 0, 1), 0) | 4 => ((5, 0, 1), 0) | _ => ((8, 0, 1), 0)
      | 2 => match k.val with | 0 => ((0, 0, 0), 2) | 1 => ((3, 0, 0), 2) | 2 => ((6, 0, 0), 2) | 3 => ((2, 0, 2), 0) | 4 => ((5, 0, 2), 0) | _ => ((8, 0, 2), 0)
      | 3 => match k.val with | 0 => ((0, 0, 0), 3) | 1 => ((3, 0, 0), 3) | 2 => ((6, 0, 0), 3) | 3 => ((2, 0, 3), 0) | 4 => ((5, 0, 3), 0) | _ => ((8, 0, 3), 0)
      | 4 => match k.val with | 0 => ((1, 0, 0), 0) | 1 => ((4, 0, 0), 0) | 2 => ((7, 0, 0), 0) | 3 => ((2, 0, 4), 0) | 4 => ((5, 0, 4), 0) | _ => ((8, 0, 4), 0)
      | 5 => match k.val with | 0 => ((1, 0, 0), 1) | 1 => ((4, 0, 0), 1) | 2 => ((7, 0, 0), 1) | 3 => ((2, 0, 5), 0) | 4 => ((5, 0, 5), 0) | _ => ((8, 0, 5), 0)
      | 6 => match k.val with | 0 => ((1, 0, 0), 2) | 1 => ((4, 0, 0), 2) | 2 => ((7, 0, 0), 2) | 3 => ((2, 0, 6), 0) | 4 => ((5, 0, 6), 0) | _ => ((8, 0, 6), 0)
      | _ => match k.val with | 0 => ((1, 0, 0), 3) | 1 => ((4, 0, 0), 3) | 2 => ((7, 0, 0), 3) | 3 => ((2, 0, 7), 0) | 4 => ((5, 0, 7), 0) | _ => ((8, 0, 7), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 0) | 1 => ((5, 4, 2), 0) | _ => ((8, 4, 2), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 0) | 1 => ((5, 4, 4), 0) | _ => ((8, 4, 4), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 0) | 1 => ((5, 4, 6), 0) | _ => ((8, 4, 6), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 0) | 1 => ((3, 0, 1), 0) | _ => ((6, 0, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 0) | 1 => ((3, 0, 2), 0) | _ => ((6, 0, 2), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 0) | 1 => ((3, 0, 3), 0) | _ => ((6, 0, 3), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 0) | 1 => ((3, 0, 4), 0) | _ => ((6, 0, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 0) | 1 => ((3, 0, 5), 0) | _ => ((6, 0, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 0) | 1 => ((3, 0, 6), 0) | _ => ((6, 0, 6), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 0) | 1 => ((3, 0, 7), 0) | _ => ((6, 0, 7), 0)
      | 2 => match k.val with | 0 => ((0, 1, 0), 0) | 1 => ((3, 1, 0), 0) | _ => ((6, 1, 0), 0)
      | 3 => match k.val with | 0 => ((0, 2, 0), 0) | 1 => ((3, 2, 0), 0) | _ => ((6, 2, 0), 0)
      | 4 => match k.val with | 0 => ((0, 3, 0), 0) | 1 => ((3, 3, 0), 0) | _ => ((6, 3, 0), 0)
      | 5 => match k.val with | 0 => ((0, 4, 0), 0) | 1 => ((3, 4, 0), 0) | _ => ((6, 4, 0), 0)
      | 6 => match k.val with | 0 => ((0, 5, 0), 0) | 1 => ((3, 5, 0), 0) | _ => ((6, 5, 0), 0)
      | _ => match k.val with | 0 => ((0, 6, 0), 0) | 1 => ((3, 6, 0), 0) | _ => ((6, 6, 0), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((0, 7, 0), 0) | 1 => ((3, 7, 0), 0) | _ => ((6, 7, 0), 0)
      | 1 => match k.val with | 0 => ((0, 1, 1), 0) | 1 => ((3, 1, 1), 0) | _ => ((6, 1, 1), 0)
      | 2 => match k.val with | 0 => ((0, 2, 2), 0) | 1 => ((3, 2, 2), 0) | _ => ((6, 2, 2), 0)
      | 3 => match k.val with | 0 => ((0, 3, 3), 0) | 1 => ((3, 3, 3), 0) | _ => ((6, 3, 3), 0)
      | 4 => match k.val with | 0 => ((0, 4, 4), 0) | 1 => ((3, 4, 4), 0) | _ => ((6, 4, 4), 0)
      | 5 => match k.val with | 0 => ((0, 5, 5), 0) | 1 => ((3, 5, 5), 0) | _ => ((6, 5, 5), 0)
      | 6 => match k.val with | 0 => ((0, 6, 6), 0) | 1 => ((3, 6, 6), 0) | _ => ((6, 6, 6), 0)
      | _ => match k.val with | 0 => ((0, 7, 7), 0) | 1 => ((3, 7, 7), 0) | _ => ((6, 7, 7), 0)
  | 1 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 0), 1) | 1 => ((5, 1, 0), 0) | _ => ((5, 1, 1), 0)
      | 1 => match k.val with | 0 => ((5, 0, 1), 1) | 1 => ((5, 1, 2), 0) | _ => ((5, 1, 3), 0)
      | 2 => match k.val with | 0 => ((5, 0, 2), 1) | 1 => ((5, 3, 0), 0) | _ => ((5, 3, 3), 0)
      | 3 => match k.val with | 0 => ((5, 0, 3), 1) | 1 => ((5, 3, 1), 0) | _ => ((5, 3, 2), 0)
      | 4 => match k.val with | 0 => ((5, 0, 4), 1) | 1 => ((5, 1, 4), 0) | _ => ((5, 1, 5), 0)
      | 5 => match k.val with | 0 => ((5, 0, 5), 1) | 1 => ((5, 1, 6), 0) | _ => ((5, 1, 7), 0)
      | 6 => match k.val with | 0 => ((5, 0, 6), 1) | 1 => ((5, 3, 4), 0) | _ => ((5, 3, 7), 0)
      | _ => match k.val with | 0 => ((5, 0, 7), 1) | 1 => ((5, 3, 5), 0) | _ => ((5, 3, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 1) | 1 => ((2, 5, 0), 0) | _ => ((2, 5, 1), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 1) | 1 => ((2, 5, 2), 0) | _ => ((2, 5, 3), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 1) | 1 => ((2, 5, 4), 0) | _ => ((2, 5, 5), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 0) | 1 => ((1, 1, 2), 0) | _ => ((1, 1, 3), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 0) | 1 => ((1, 3, 1), 0) | _ => ((1, 3, 2), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 0) | 1 => ((1, 3, 6), 0) | _ => ((1, 3, 5), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 0) | 1 => ((1, 3, 7), 0) | _ => ((1, 3, 4), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 0) | 1 => ((1, 5, 1), 0) | _ => ((1, 5, 4), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 0) | 1 => ((1, 7, 1), 0) | _ => ((1, 7, 6), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 1) | 1 => ((0, 7, 5), 0) | _ => ((0, 7, 2), 0)
      | 2 => match k.val with | 0 => ((4, 1, 0), 0) | 1 => ((4, 4, 3), 0) | _ => ((4, 4, 6), 0)
      | 3 => match k.val with | 0 => ((3, 2, 0), 1) | 1 => ((3, 7, 6), 0) | _ => ((3, 7, 3), 0)
      | 4 => match k.val with | 0 => ((4, 3, 0), 0) | 1 => ((4, 2, 6), 0) | _ => ((4, 2, 7), 0)
      | 5 => match k.val with | 0 => ((4, 4, 0), 0) | 1 => ((4, 1, 3), 0) | _ => ((4, 1, 6), 0)
      | 6 => match k.val with | 0 => ((4, 5, 0), 0) | 1 => ((4, 2, 4), 0) | _ => ((4, 2, 3), 0)
      | _ => match k.val with | 0 => ((4, 6, 0), 0) | 1 => ((4, 5, 1), 0) | _ => ((4, 5, 2), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((4, 7, 0), 0) | 1 => ((4, 4, 2), 0) | _ => ((4, 4, 1), 0)
      | 1 => match k.val with | 0 => ((7, 1, 1), 0) | 1 => ((7, 4, 3), 0) | _ => ((7, 4, 6), 0)
      | 2 => match k.val with | 0 => ((6, 2, 2), 1) | 1 => ((6, 7, 6), 0) | _ => ((6, 7, 3), 0)
      | 3 => match k.val with | 0 => ((7, 3, 3), 0) | 1 => ((7, 2, 6), 0) | _ => ((7, 2, 7), 0)
      | 4 => match k.val with | 0 => ((7, 4, 4), 0) | 1 => ((7, 1, 3), 0) | _ => ((7, 1, 6), 0)
      | 5 => match k.val with | 0 => ((7, 5, 5), 0) | 1 => ((7, 2, 4), 0) | _ => ((7, 2, 3), 0)
      | 6 => match k.val with | 0 => ((7, 6, 6), 0) | 1 => ((7, 5, 1), 0) | _ => ((7, 5, 2), 0)
      | _ => match k.val with | 0 => ((7, 7, 7), 0) | 1 => ((7, 4, 2), 0) | _ => ((7, 4, 1), 0)
  | 2 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 0), 2) | 1 => ((5, 6, 0), 0) | _ => ((5, 6, 6), 0)
      | 1 => match k.val with | 0 => ((8, 0, 1), 1) | 1 => ((8, 6, 0), 0) | _ => ((8, 6, 6), 0)
      | 2 => match k.val with | 0 => ((5, 0, 2), 2) | 1 => ((5, 6, 1), 0) | _ => ((5, 6, 7), 0)
      | 3 => match k.val with | 0 => ((8, 0, 3), 1) | 1 => ((8, 6, 1), 0) | _ => ((8, 6, 7), 0)
      | 4 => match k.val with | 0 => ((5, 0, 4), 2) | 1 => ((5, 6, 2), 0) | _ => ((5, 6, 4), 0)
      | 5 => match k.val with | 0 => ((8, 0, 5), 1) | 1 => ((8, 6, 2), 0) | _ => ((8, 6, 4), 0)
      | 6 => match k.val with | 0 => ((5, 0, 6), 2) | 1 => ((5, 6, 3), 0) | _ => ((5, 6, 5), 0)
      | _ => match k.val with | 0 => ((8, 0, 7), 1) | 1 => ((8, 6, 3), 0) | _ => ((8, 6, 5), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 2) | 1 => ((2, 7, 0), 0) | _ => ((2, 7, 3), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 2) | 1 => ((2, 7, 1), 0) | _ => ((2, 7, 2), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 2) | 1 => ((2, 7, 4), 0) | _ => ((2, 7, 7), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 1) | 1 => ((1, 2, 3), 0) | _ => ((1, 2, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 1) | 1 => ((0, 2, 4), 0) | _ => ((0, 2, 6), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 1) | 1 => ((0, 7, 4), 0) | _ => ((0, 7, 3), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 1) | 1 => ((0, 3, 7), 0) | _ => ((0, 3, 4), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 1) | 1 => ((1, 2, 7), 0) | _ => ((1, 2, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 1) | 1 => ((0, 6, 7), 0) | _ => ((0, 6, 1), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 0) | 1 => ((1, 7, 5), 0) | _ => ((1, 7, 2), 0)
      | 2 => match k.val with | 0 => ((3, 1, 0), 1) | 1 => ((3, 7, 2), 0) | _ => ((3, 7, 4), 0)
      | 3 => match k.val with | 0 => ((4, 2, 0), 0) | 1 => ((4, 5, 4), 0) | _ => ((4, 5, 3), 0)
      | 4 => match k.val with | 0 => ((4, 3, 0), 1) | 1 => ((4, 1, 5), 0) | _ => ((4, 1, 7), 0)
      | 5 => match k.val with | 0 => ((4, 4, 0), 1) | 1 => ((4, 6, 7), 0) | _ => ((4, 6, 5), 0)
      | 6 => match k.val with | 0 => ((3, 5, 0), 1) | 1 => ((3, 2, 4), 0) | _ => ((3, 2, 3), 0)
      | _ => match k.val with | 0 => ((3, 6, 0), 1) | 1 => ((3, 5, 1), 0) | _ => ((3, 5, 2), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((3, 7, 0), 1) | 1 => ((3, 1, 2), 0) | _ => ((3, 1, 4), 0)
      | 1 => match k.val with | 0 => ((6, 1, 1), 1) | 1 => ((6, 7, 2), 0) | _ => ((6, 7, 4), 0)
      | 2 => match k.val with | 0 => ((7, 2, 2), 0) | 1 => ((7, 5, 4), 0) | _ => ((7, 5, 3), 0)
      | 3 => match k.val with | 0 => ((7, 3, 3), 1) | 1 => ((7, 1, 5), 0) | _ => ((7, 1, 7), 0)
      | 4 => match k.val with | 0 => ((7, 4, 4), 1) | 1 => ((7, 6, 7), 0) | _ => ((7, 6, 5), 0)
      | 5 => match k.val with | 0 => ((6, 5, 5), 1) | 1 => ((6, 2, 4), 0) | _ => ((6, 2, 3), 0)
      | 6 => match k.val with | 0 => ((6, 6, 6), 1) | 1 => ((6, 5, 1), 0) | _ => ((6, 5, 2), 0)
      | _ => match k.val with | 0 => ((6, 7, 7), 1) | 1 => ((6, 1, 2), 0) | _ => ((6, 1, 4), 0)
  | 3 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 0), 3) | 1 => ((5, 2, 0), 0) | _ => ((5, 2, 2), 0)
      | 1 => match k.val with | 0 => ((8, 0, 0), 1) | 1 => ((8, 2, 0), 0) | _ => ((8, 2, 2), 0)
      | 2 => match k.val with | 0 => ((5, 0, 2), 3) | 1 => ((5, 2, 1), 0) | _ => ((5, 2, 3), 0)
      | 3 => match k.val with | 0 => ((8, 0, 2), 1) | 1 => ((8, 2, 1), 0) | _ => ((8, 2, 3), 0)
      | 4 => match k.val with | 0 => ((5, 0, 4), 3) | 1 => ((5, 2, 4), 0) | _ => ((5, 2, 6), 0)
      | 5 => match k.val with | 0 => ((8, 0, 4), 1) | 1 => ((8, 2, 4), 0) | _ => ((8, 2, 6), 0)
      | 6 => match k.val with | 0 => ((5, 0, 6), 3) | 1 => ((5, 2, 5), 0) | _ => ((5, 2, 7), 0)
      | _ => match k.val with | 0 => ((8, 0, 6), 1) | 1 => ((8, 2, 5), 0) | _ => ((8, 2, 7), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 3) | 1 => ((2, 6, 0), 0) | _ => ((2, 6, 2), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 3) | 1 => ((2, 6, 1), 0) | _ => ((2, 6, 3), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 3) | 1 => ((2, 6, 4), 0) | _ => ((2, 6, 6), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 1) | 1 => ((0, 1, 2), 0) | _ => ((0, 1, 3), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 1) | 1 => ((1, 2, 4), 0) | _ => ((1, 2, 6), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 1) | 1 => ((1, 6, 5), 0) | _ => ((1, 6, 3), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 1) | 1 => ((1, 6, 2), 0) | _ => ((1, 6, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 1) | 1 => ((0, 2, 7), 0) | _ => ((0, 2, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 1) | 1 => ((1, 5, 3), 0) | _ => ((1, 5, 6), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 1) | 1 => ((1, 5, 2), 0) | _ => ((1, 5, 7), 0)
      | 2 => match k.val with | 0 => ((4, 1, 0), 1) | 1 => ((4, 7, 2), 0) | _ => ((4, 7, 4), 0)
      | 3 => match k.val with | 0 => ((4, 2, 0), 1) | 1 => ((4, 3, 6), 0) | _ => ((4, 3, 7), 0)
      | 4 => match k.val with | 0 => ((3, 3, 0), 1) | 1 => ((3, 2, 6), 0) | _ => ((3, 2, 7), 0)
      | 5 => match k.val with | 0 => ((3, 4, 0), 1) | 1 => ((3, 6, 7), 0) | _ => ((3, 6, 5), 0)
      | 6 => match k.val with | 0 => ((4, 5, 0), 1) | 1 => ((4, 3, 4), 0) | _ => ((4, 3, 2), 0)
      | _ => match k.val with | 0 => ((4, 6, 0), 1) | 1 => ((4, 4, 7), 0) | _ => ((4, 4, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((4, 7, 0), 1) | 1 => ((4, 1, 2), 0) | _ => ((4, 1, 4), 0)
      | 1 => match k.val with | 0 => ((7, 1, 1), 1) | 1 => ((7, 7, 2), 0) | _ => ((7, 7, 4), 0)
      | 2 => match k.val with | 0 => ((7, 2, 2), 1) | 1 => ((7, 3, 6), 0) | _ => ((7, 3, 7), 0)
      | 3 => match k.val with | 0 => ((6, 3, 3), 1) | 1 => ((6, 2, 6), 0) | _ => ((6, 2, 7), 0)
      | 4 => match k.val with | 0 => ((6, 4, 4), 1) | 1 => ((6, 6, 7), 0) | _ => ((6, 6, 5), 0)
      | 5 => match k.val with | 0 => ((7, 5, 5), 1) | 1 => ((7, 3, 4), 0) | _ => ((7, 3, 2), 0)
      | 6 => match k.val with | 0 => ((7, 6, 6), 1) | 1 => ((7, 4, 7), 0) | _ => ((7, 4, 5), 0)
      | _ => match k.val with | 0 => ((7, 7, 7), 1) | 1 => ((7, 1, 2), 0) | _ => ((7, 1, 4), 0)
  | 4 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 0), 0) | 1 => ((5, 4, 0), 0) | _ => ((8, 4, 0), 0)
      | 1 => match k.val with | 0 => ((2, 4, 0), 1) | 1 => ((2, 1, 0), 0) | _ => ((2, 1, 5), 0)
      | 2 => match k.val with | 0 => ((2, 4, 0), 2) | 1 => ((2, 2, 0), 0) | _ => ((2, 2, 6), 0)
      | 3 => match k.val with | 0 => ((2, 4, 0), 3) | 1 => ((2, 3, 0), 0) | _ => ((2, 3, 7), 0)
      | 4 => match k.val with | 0 => ((2, 4, 1), 0) | 1 => ((5, 4, 1), 0) | _ => ((8, 4, 1), 0)
      | 5 => match k.val with | 0 => ((2, 4, 1), 1) | 1 => ((2, 1, 1), 0) | _ => ((2, 1, 4), 0)
      | 6 => match k.val with | 0 => ((2, 4, 1), 2) | 1 => ((2, 2, 1), 0) | _ => ((2, 2, 7), 0)
      | _ => match k.val with | 0 => ((2, 4, 1), 3) | 1 => ((2, 3, 1), 0) | _ => ((2, 3, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 0) | 1 => ((5, 4, 3), 0) | _ => ((8, 4, 3), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 0) | 1 => ((5, 4, 5), 0) | _ => ((8, 4, 5), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 0) | 1 => ((5, 4, 7), 0) | _ => ((8, 4, 7), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 2) | 1 => ((0, 4, 5), 0) | _ => ((0, 4, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 2) | 1 => ((0, 4, 6), 0) | _ => ((0, 4, 2), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 2) | 1 => ((0, 6, 5), 0) | _ => ((0, 6, 3), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 2) | 1 => ((0, 6, 2), 0) | _ => ((0, 6, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 2) | 1 => ((0, 5, 1), 0) | _ => ((0, 5, 4), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 2) | 1 => ((0, 7, 1), 0) | _ => ((0, 7, 6), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 2) | 1 => ((0, 5, 2), 0) | _ => ((0, 5, 7), 0)
      | 2 => match k.val with | 0 => ((3, 1, 0), 2) | 1 => ((3, 6, 3), 0) | _ => ((3, 6, 4), 0)
      | 3 => match k.val with | 0 => ((3, 2, 0), 2) | 1 => ((3, 5, 4), 0) | _ => ((3, 5, 3), 0)
      | 4 => match k.val with | 0 => ((3, 3, 0), 2) | 1 => ((3, 7, 5), 0) | _ => ((3, 7, 1), 0)
      | 5 => match k.val with | 0 => ((3, 4, 0), 2) | 1 => ((3, 1, 3), 0) | _ => ((3, 1, 6), 0)
      | 6 => match k.val with | 0 => ((3, 5, 0), 2) | 1 => ((3, 3, 4), 0) | _ => ((3, 3, 2), 0)
      | _ => match k.val with | 0 => ((3, 6, 0), 2) | 1 => ((3, 2, 1), 0) | _ => ((3, 2, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((3, 7, 0), 2) | 1 => ((3, 3, 5), 0) | _ => ((3, 3, 1), 0)
      | 1 => match k.val with | 0 => ((6, 1, 1), 2) | 1 => ((6, 6, 3), 0) | _ => ((6, 6, 4), 0)
      | 2 => match k.val with | 0 => ((6, 2, 2), 2) | 1 => ((6, 5, 4), 0) | _ => ((6, 5, 3), 0)
      | 3 => match k.val with | 0 => ((6, 3, 3), 2) | 1 => ((6, 7, 5), 0) | _ => ((6, 7, 1), 0)
      | 4 => match k.val with | 0 => ((6, 4, 4), 2) | 1 => ((6, 1, 3), 0) | _ => ((6, 1, 6), 0)
      | 5 => match k.val with | 0 => ((6, 5, 5), 2) | 1 => ((6, 3, 4), 0) | _ => ((6, 3, 2), 0)
      | 6 => match k.val with | 0 => ((6, 6, 6), 2) | 1 => ((6, 2, 1), 0) | _ => ((6, 2, 5), 0)
      | _ => match k.val with | 0 => ((6, 7, 7), 2) | 1 => ((6, 3, 5), 0) | _ => ((6, 3, 1), 0)
  | 5 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((8, 0, 0), 2) | 1 => ((8, 1, 0), 0) | _ => ((8, 1, 1), 0)
      | 1 => match k.val with | 0 => ((8, 0, 1), 2) | 1 => ((8, 1, 2), 0) | _ => ((8, 1, 3), 0)
      | 2 => match k.val with | 0 => ((8, 0, 2), 2) | 1 => ((8, 3, 0), 0) | _ => ((8, 3, 3), 0)
      | 3 => match k.val with | 0 => ((8, 0, 3), 2) | 1 => ((8, 3, 1), 0) | _ => ((8, 3, 2), 0)
      | 4 => match k.val with | 0 => ((8, 0, 4), 2) | 1 => ((8, 1, 4), 0) | _ => ((8, 1, 5), 0)
      | 5 => match k.val with | 0 => ((8, 0, 5), 2) | 1 => ((8, 1, 6), 0) | _ => ((8, 1, 7), 0)
      | 6 => match k.val with | 0 => ((8, 0, 6), 2) | 1 => ((8, 3, 4), 0) | _ => ((8, 3, 7), 0)
      | _ => match k.val with | 0 => ((8, 0, 7), 2) | 1 => ((8, 3, 5), 0) | _ => ((8, 3, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 1) | 1 => ((2, 2, 2), 0) | _ => ((2, 2, 4), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 1) | 1 => ((2, 2, 3), 0) | _ => ((2, 2, 5), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 1) | 1 => ((2, 5, 6), 0) | _ => ((2, 5, 7), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 2) | 1 => ((1, 4, 5), 0) | _ => ((1, 4, 1), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 2) | 1 => ((1, 4, 6), 0) | _ => ((1, 4, 2), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 2) | 1 => ((4, 0, 3), 0) | _ => ((7, 0, 3), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 2) | 1 => ((1, 4, 3), 0) | _ => ((1, 4, 7), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 2) | 1 => ((1, 1, 4), 0) | _ => ((1, 1, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 2) | 1 => ((1, 6, 7), 0) | _ => ((1, 6, 1), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 3) | 1 => ((0, 1, 6), 0) | _ => ((0, 1, 7), 0)
      | 2 => match k.val with | 0 => ((1, 1, 0), 0) | 1 => ((4, 1, 0), 2) | _ => ((7, 1, 0), 0)
      | 3 => match k.val with | 0 => ((3, 2, 0), 3) | 1 => ((3, 3, 6), 0) | _ => ((3, 3, 7), 0)
      | 4 => match k.val with | 0 => ((4, 3, 0), 2) | 1 => ((4, 7, 5), 0) | _ => ((4, 7, 1), 0)
      | 5 => match k.val with | 0 => ((4, 4, 0), 2) | 1 => ((4, 5, 7), 0) | _ => ((4, 5, 6), 0)
      | 6 => match k.val with | 0 => ((4, 5, 0), 2) | 1 => ((4, 6, 1), 0) | _ => ((4, 6, 2), 0)
      | _ => match k.val with | 0 => ((4, 6, 0), 2) | 1 => ((4, 2, 1), 0) | _ => ((4, 2, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((4, 7, 0), 2) | 1 => ((4, 3, 5), 0) | _ => ((4, 3, 1), 0)
      | 1 => match k.val with | 0 => ((1, 1, 1), 0) | 1 => ((4, 1, 1), 0) | _ => ((7, 1, 1), 2)
      | 2 => match k.val with | 0 => ((6, 2, 2), 3) | 1 => ((6, 3, 6), 0) | _ => ((6, 3, 7), 0)
      | 3 => match k.val with | 0 => ((7, 3, 3), 2) | 1 => ((7, 7, 5), 0) | _ => ((7, 7, 1), 0)
      | 4 => match k.val with | 0 => ((7, 4, 4), 2) | 1 => ((7, 5, 7), 0) | _ => ((7, 5, 6), 0)
      | 5 => match k.val with | 0 => ((7, 5, 5), 2) | 1 => ((7, 6, 1), 0) | _ => ((7, 6, 2), 0)
      | 6 => match k.val with | 0 => ((7, 6, 6), 2) | 1 => ((7, 2, 1), 0) | _ => ((7, 2, 5), 0)
      | _ => match k.val with | 0 => ((7, 7, 7), 2) | 1 => ((7, 3, 5), 0) | _ => ((7, 3, 1), 0)
  | 6 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 1), 2) | 1 => ((5, 5, 0), 0) | _ => ((5, 5, 5), 0)
      | 1 => match k.val with | 0 => ((8, 0, 0), 3) | 1 => ((8, 5, 0), 0) | _ => ((8, 5, 5), 0)
      | 2 => match k.val with | 0 => ((5, 0, 3), 2) | 1 => ((5, 5, 1), 0) | _ => ((5, 5, 4), 0)
      | 3 => match k.val with | 0 => ((8, 0, 2), 3) | 1 => ((8, 5, 1), 0) | _ => ((8, 5, 4), 0)
      | 4 => match k.val with | 0 => ((5, 0, 5), 2) | 1 => ((5, 5, 2), 0) | _ => ((5, 5, 7), 0)
      | 5 => match k.val with | 0 => ((8, 0, 4), 3) | 1 => ((8, 5, 2), 0) | _ => ((8, 5, 7), 0)
      | 6 => match k.val with | 0 => ((5, 0, 7), 2) | 1 => ((5, 5, 3), 0) | _ => ((5, 5, 6), 0)
      | _ => match k.val with | 0 => ((8, 0, 6), 3) | 1 => ((8, 5, 3), 0) | _ => ((8, 5, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 2) | 1 => ((2, 1, 2), 0) | _ => ((2, 1, 7), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 2) | 1 => ((2, 1, 3), 0) | _ => ((2, 1, 6), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 2) | 1 => ((2, 7, 5), 0) | _ => ((2, 7, 6), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 3) | 1 => ((4, 0, 1), 0) | _ => ((7, 0, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 3) | 1 => ((0, 3, 1), 0) | _ => ((0, 3, 2), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 3) | 1 => ((0, 3, 6), 0) | _ => ((0, 3, 5), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 3) | 1 => ((0, 4, 3), 0) | _ => ((0, 4, 7), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 3) | 1 => ((4, 0, 5), 0) | _ => ((7, 0, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 3) | 1 => ((0, 5, 3), 0) | _ => ((0, 5, 6), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 2) | 1 => ((4, 0, 7), 0) | _ => ((7, 0, 7), 0)
      | 2 => match k.val with | 0 => ((3, 1, 0), 3) | 1 => ((3, 4, 3), 0) | _ => ((3, 4, 6), 0)
      | 3 => match k.val with | 0 => ((4, 2, 0), 2) | 1 => ((4, 7, 6), 0) | _ => ((4, 7, 3), 0)
      | 4 => match k.val with | 0 => ((1, 3, 0), 0) | 1 => ((4, 3, 0), 3) | _ => ((7, 3, 0), 0)
      | 5 => match k.val with | 0 => ((1, 4, 0), 0) | 1 => ((4, 4, 0), 3) | _ => ((7, 4, 0), 0)
      | 6 => match k.val with | 0 => ((3, 5, 0), 3) | 1 => ((3, 6, 1), 0) | _ => ((3, 6, 2), 0)
      | _ => match k.val with | 0 => ((3, 6, 0), 3) | 1 => ((3, 4, 7), 0) | _ => ((3, 4, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((3, 7, 0), 3) | 1 => ((3, 4, 2), 0) | _ => ((3, 4, 1), 0)
      | 1 => match k.val with | 0 => ((6, 1, 1), 3) | 1 => ((6, 4, 3), 0) | _ => ((6, 4, 6), 0)
      | 2 => match k.val with | 0 => ((7, 2, 2), 2) | 1 => ((7, 7, 6), 0) | _ => ((7, 7, 3), 0)
      | 3 => match k.val with | 0 => ((1, 3, 3), 0) | 1 => ((4, 3, 3), 0) | _ => ((7, 3, 3), 3)
      | 4 => match k.val with | 0 => ((1, 4, 4), 0) | 1 => ((4, 4, 4), 0) | _ => ((7, 4, 4), 3)
      | 5 => match k.val with | 0 => ((6, 5, 5), 3) | 1 => ((6, 6, 1), 0) | _ => ((6, 6, 2), 0)
      | 6 => match k.val with | 0 => ((6, 6, 6), 3) | 1 => ((6, 4, 7), 0) | _ => ((6, 4, 5), 0)
      | _ => match k.val with | 0 => ((6, 7, 7), 3) | 1 => ((6, 4, 2), 0) | _ => ((6, 4, 1), 0)
  | _ => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 1), 3) | 1 => ((5, 7, 0), 0) | _ => ((5, 7, 7), 0)
      | 1 => match k.val with | 0 => ((8, 0, 1), 3) | 1 => ((8, 7, 0), 0) | _ => ((8, 7, 7), 0)
      | 2 => match k.val with | 0 => ((5, 0, 3), 3) | 1 => ((5, 7, 1), 0) | _ => ((5, 7, 6), 0)
      | 3 => match k.val with | 0 => ((8, 0, 3), 3) | 1 => ((8, 7, 1), 0) | _ => ((8, 7, 6), 0)
      | 4 => match k.val with | 0 => ((5, 0, 5), 3) | 1 => ((5, 7, 2), 0) | _ => ((5, 7, 5), 0)
      | 5 => match k.val with | 0 => ((8, 0, 5), 3) | 1 => ((8, 7, 2), 0) | _ => ((8, 7, 5), 0)
      | 6 => match k.val with | 0 => ((5, 0, 7), 3) | 1 => ((5, 7, 3), 0) | _ => ((5, 7, 4), 0)
      | _ => match k.val with | 0 => ((8, 0, 7), 3) | 1 => ((8, 7, 3), 0) | _ => ((8, 7, 4), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 3) | 1 => ((2, 3, 2), 0) | _ => ((2, 3, 5), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 3) | 1 => ((2, 3, 3), 0) | _ => ((2, 3, 4), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 3) | 1 => ((2, 6, 5), 0) | _ => ((2, 6, 7), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 3) | 1 => ((0, 2, 3), 0) | _ => ((0, 2, 1), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 3) | 1 => ((4, 0, 2), 0) | _ => ((7, 0, 2), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 3) | 1 => ((1, 7, 4), 0) | _ => ((1, 7, 3), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 3) | 1 => ((4, 0, 4), 0) | _ => ((7, 0, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 3) | 1 => ((0, 1, 4), 0) | _ => ((0, 1, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 3) | 1 => ((4, 0, 6), 0) | _ => ((7, 0, 6), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 3) | 1 => ((1, 1, 6), 0) | _ => ((1, 1, 7), 0)
      | 2 => match k.val with | 0 => ((4, 1, 0), 3) | 1 => ((4, 6, 3), 0) | _ => ((4, 6, 4), 0)
      | 3 => match k.val with | 0 => ((1, 2, 0), 0) | 1 => ((4, 2, 0), 3) | _ => ((7, 2, 0), 0)
      | 4 => match k.val with | 0 => ((3, 3, 0), 3) | 1 => ((3, 1, 5), 0) | _ => ((3, 1, 7), 0)
      | 5 => match k.val with | 0 => ((3, 4, 0), 3) | 1 => ((3, 5, 7), 0) | _ => ((3, 5, 6), 0)
      | 6 => match k.val with | 0 => ((1, 5, 0), 0) | 1 => ((4, 5, 0), 3) | _ => ((7, 5, 0), 0)
      | _ => match k.val with | 0 => ((1, 6, 0), 0) | 1 => ((4, 6, 0), 3) | _ => ((7, 6, 0), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((1, 7, 0), 0) | 1 => ((4, 7, 0), 3) | _ => ((7, 7, 0), 0)
      | 1 => match k.val with | 0 => ((7, 1, 1), 3) | 1 => ((7, 6, 3), 0) | _ => ((7, 6, 4), 0)
      | 2 => match k.val with | 0 => ((1, 2, 2), 0) | 1 => ((4, 2, 2), 0) | _ => ((7, 2, 2), 3)
      | 3 => match k.val with | 0 => ((6, 3, 3), 3) | 1 => ((6, 1, 5), 0) | _ => ((6, 1, 7), 0)
      | 4 => match k.val with | 0 => ((6, 4, 4), 3) | 1 => ((6, 5, 7), 0) | _ => ((6, 5, 6), 0)
      | 5 => match k.val with | 0 => ((1, 5, 5), 0) | 1 => ((4, 5, 5), 0) | _ => ((7, 5, 5), 3)
      | 6 => match k.val with | 0 => ((1, 6, 6), 0) | 1 => ((4, 6, 6), 0) | _ => ((7, 6, 6), 3)
      | _ => match k.val with | 0 => ((1, 7, 7), 0) | 1 => ((4, 7, 7), 0) | _ => ((7, 7, 7), 3)

/-- Inverse map from cell slots `((r, u, b), j)` to packet slots `((τ, s), k)`. -/
def toPacketRaw (r : Fin 9) (u b : Fin 8) (j : Fin 4) : Label × Fin 6 :=
  match r.val with
  | 0 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 0) | 1 => ((0, 1), 0) | 2 => ((0, 2), 0) | _ => ((0, 3), 0)
      | 1 => match j.val with | 0 => ((0, 11), 0) | 1 => ((3, 11), 0) | 2 => ((4, 11), 0) | _ => ((7, 11), 0)
      | 2 => match j.val with | 0 => ((0, 12), 0) | 1 => ((2, 12), 0) | 2 => ((4, 12), 0) | _ => ((6, 12), 0)
      | 3 => match j.val with | 0 => ((0, 13), 0) | 1 => ((2, 13), 0) | 2 => ((4, 13), 0) | _ => ((6, 13), 0)
      | 4 => match j.val with | 0 => ((0, 14), 0) | 1 => ((2, 14), 0) | 2 => ((4, 14), 0) | _ => ((6, 14), 0)
      | 5 => match j.val with | 0 => ((0, 15), 0) | 1 => ((3, 15), 0) | 2 => ((4, 15), 0) | _ => ((7, 15), 0)
      | 6 => match j.val with | 0 => ((0, 16), 0) | 1 => ((2, 16), 0) | 2 => ((4, 16), 0) | _ => ((6, 16), 0)
      | _ => match j.val with | 0 => ((0, 17), 0) | 1 => ((1, 17), 0) | 2 => ((4, 17), 0) | _ => ((5, 17), 0)
    | 1 => match b.val with
      | 0 => ((0, 18), 0)
      | 1 => ((0, 25), 0)
      | 2 => ((3, 11), 1)
      | 3 => ((3, 11), 2)
      | 4 => ((7, 15), 1)
      | 5 => ((7, 15), 2)
      | 6 => ((5, 17), 1)
      | _ => ((5, 17), 2)
    | 2 => match b.val with
      | 0 => ((0, 19), 0)
      | 1 => ((7, 11), 2)
      | 2 => ((0, 26), 0)
      | 3 => ((7, 11), 1)
      | 4 => ((2, 12), 1)
      | 5 => ((3, 15), 2)
      | 6 => ((2, 12), 2)
      | _ => ((3, 15), 1)
    | 3 => match b.val with
      | 0 => ((0, 20), 0)
      | 1 => ((6, 12), 1)
      | 2 => ((6, 12), 2)
      | 3 => ((0, 27), 0)
      | 4 => ((2, 14), 2)
      | 5 => ((6, 13), 2)
      | 6 => ((6, 13), 1)
      | _ => ((2, 14), 1)
    | 4 => match b.val with
      | 0 => ((0, 21), 0)
      | 1 => ((4, 11), 2)
      | 2 => ((4, 12), 2)
      | 3 => ((6, 14), 1)
      | 4 => ((0, 28), 0)
      | 5 => ((4, 11), 1)
      | 6 => ((4, 12), 1)
      | _ => ((6, 14), 2)
    | 5 => match b.val with
      | 0 => ((0, 22), 0)
      | 1 => ((4, 15), 1)
      | 2 => ((4, 17), 1)
      | 3 => ((6, 16), 1)
      | 4 => ((4, 15), 2)
      | 5 => ((0, 29), 0)
      | 6 => ((6, 16), 2)
      | _ => ((4, 17), 2)
    | 6 => match b.val with
      | 0 => ((0, 23), 0)
      | 1 => ((2, 16), 2)
      | 2 => ((4, 14), 1)
      | 3 => ((4, 13), 2)
      | 4 => ((4, 14), 2)
      | 5 => ((4, 13), 1)
      | 6 => ((0, 30), 0)
      | _ => ((2, 16), 1)
    | _ => match b.val with
      | 0 => ((0, 24), 0)
      | 1 => ((4, 16), 1)
      | 2 => ((1, 17), 2)
      | 3 => ((2, 13), 2)
      | 4 => ((2, 13), 1)
      | 5 => ((1, 17), 1)
      | 6 => ((4, 16), 2)
      | _ => ((0, 31), 0)
  | 1 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 4), 0) | 1 => ((0, 5), 0) | 2 => ((0, 6), 0) | _ => ((0, 7), 0)
      | 1 => match j.val with | 0 => ((1, 11), 0) | 1 => ((2, 11), 0) | 2 => ((5, 11), 0) | _ => ((6, 11), 0)
      | 2 => match j.val with | 0 => ((1, 12), 0) | 1 => ((3, 12), 0) | 2 => ((5, 12), 0) | _ => ((7, 12), 0)
      | 3 => match j.val with | 0 => ((1, 13), 0) | 1 => ((3, 13), 0) | 2 => ((5, 13), 0) | _ => ((7, 13), 0)
      | 4 => match j.val with | 0 => ((1, 14), 0) | 1 => ((3, 14), 0) | 2 => ((5, 14), 0) | _ => ((7, 14), 0)
      | 5 => match j.val with | 0 => ((1, 15), 0) | 1 => ((2, 15), 0) | 2 => ((5, 15), 0) | _ => ((6, 15), 0)
      | 6 => match j.val with | 0 => ((1, 16), 0) | 1 => ((3, 16), 0) | 2 => ((5, 16), 0) | _ => ((7, 16), 0)
      | _ => match j.val with | 0 => ((2, 17), 0) | 1 => ((3, 17), 0) | 2 => ((6, 17), 0) | _ => ((7, 17), 0)
    | 1 => match b.val with
      | 0 => ((5, 18), 0)
      | 1 => ((5, 25), 0)
      | 2 => ((1, 11), 1)
      | 3 => ((1, 11), 2)
      | 4 => ((5, 15), 1)
      | 5 => ((5, 15), 2)
      | 6 => ((7, 17), 1)
      | _ => ((7, 17), 2)
    | 2 => match b.val with
      | 0 => ((7, 19), 0)
      | 1 => ((2, 11), 2)
      | 2 => ((7, 26), 0)
      | 3 => ((2, 11), 1)
      | 4 => ((3, 12), 1)
      | 5 => ((2, 15), 2)
      | 6 => ((3, 12), 2)
      | _ => ((2, 15), 1)
    | 3 => match b.val with
      | 0 => ((6, 20), 0)
      | 1 => ((1, 12), 1)
      | 2 => ((1, 12), 2)
      | 3 => ((6, 27), 0)
      | 4 => ((1, 14), 2)
      | 5 => ((1, 13), 2)
      | 6 => ((1, 13), 1)
      | _ => ((1, 14), 1)
    | 4 => match b.val with
      | 0 => ((6, 21), 0)
      | 1 => ((5, 11), 2)
      | 2 => ((5, 12), 2)
      | 3 => ((5, 14), 1)
      | 4 => ((6, 28), 0)
      | 5 => ((5, 11), 1)
      | 6 => ((5, 12), 1)
      | _ => ((5, 14), 2)
    | 5 => match b.val with
      | 0 => ((7, 22), 0)
      | 1 => ((1, 15), 1)
      | 2 => ((3, 17), 1)
      | 3 => ((3, 16), 1)
      | 4 => ((1, 15), 2)
      | 5 => ((7, 29), 0)
      | 6 => ((3, 16), 2)
      | _ => ((3, 17), 2)
    | 6 => match b.val with
      | 0 => ((7, 23), 0)
      | 1 => ((5, 16), 2)
      | 2 => ((3, 14), 1)
      | 3 => ((3, 13), 2)
      | 4 => ((3, 14), 2)
      | 5 => ((3, 13), 1)
      | 6 => ((7, 30), 0)
      | _ => ((5, 16), 1)
    | _ => match b.val with
      | 0 => ((7, 24), 0)
      | 1 => ((1, 16), 1)
      | 2 => ((2, 17), 2)
      | 3 => ((7, 13), 2)
      | 4 => ((7, 13), 1)
      | 5 => ((2, 17), 1)
      | 6 => ((1, 16), 2)
      | _ => ((7, 31), 0)
  | 2 => match u.val with
    | 0 => match b.val with
      | 0 => ((0, 0), 3)
      | 1 => ((0, 1), 3)
      | 2 => ((0, 2), 3)
      | 3 => ((0, 3), 3)
      | 4 => ((0, 4), 3)
      | 5 => ((0, 5), 3)
      | 6 => ((0, 6), 3)
      | _ => ((0, 7), 3)
    | 1 => match b.val with
      | 0 => ((4, 1), 1)
      | 1 => ((4, 5), 1)
      | 2 => ((6, 8), 1)
      | 3 => ((6, 9), 1)
      | 4 => ((4, 5), 2)
      | 5 => ((4, 1), 2)
      | 6 => ((6, 9), 2)
      | _ => ((6, 8), 2)
    | 2 => match b.val with
      | 0 => ((4, 2), 1)
      | 1 => ((4, 6), 1)
      | 2 => ((5, 8), 1)
      | 3 => ((5, 9), 1)
      | 4 => ((5, 8), 2)
      | 5 => ((5, 9), 2)
      | 6 => ((4, 2), 2)
      | _ => ((4, 6), 2)
    | 3 => match b.val with
      | 0 => ((4, 3), 1)
      | 1 => ((4, 7), 1)
      | 2 => ((7, 8), 1)
      | 3 => ((7, 9), 1)
      | 4 => ((7, 9), 2)
      | 5 => ((7, 8), 2)
      | 6 => ((4, 7), 2)
      | _ => ((4, 3), 2)
    | 4 => match b.val with
      | 0 => match j.val with | 0 => ((4, 0), 0) | 1 => ((4, 1), 0) | 2 => ((4, 2), 0) | _ => ((4, 3), 0)
      | 1 => match j.val with | 0 => ((4, 4), 0) | 1 => ((4, 5), 0) | 2 => ((4, 6), 0) | _ => ((4, 7), 0)
      | 2 => match j.val with | 0 => ((0, 8), 0) | 1 => ((1, 8), 0) | 2 => ((2, 8), 0) | _ => ((3, 8), 0)
      | 3 => match j.val with | 0 => ((4, 8), 0) | 1 => ((5, 8), 0) | 2 => ((6, 8), 0) | _ => ((7, 8), 0)
      | 4 => match j.val with | 0 => ((0, 9), 0) | 1 => ((1, 9), 0) | 2 => ((2, 9), 0) | _ => ((3, 9), 0)
      | 5 => match j.val with | 0 => ((4, 9), 0) | 1 => ((5, 9), 0) | 2 => ((6, 9), 0) | _ => ((7, 9), 0)
      | 6 => match j.val with | 0 => ((0, 10), 0) | 1 => ((1, 10), 0) | 2 => ((2, 10), 0) | _ => ((3, 10), 0)
      | _ => match j.val with | 0 => ((4, 10), 0) | 1 => ((5, 10), 0) | 2 => ((6, 10), 0) | _ => ((7, 10), 0)
    | 5 => match b.val with
      | 0 => ((1, 8), 1)
      | 1 => ((1, 8), 2)
      | 2 => ((1, 9), 1)
      | 3 => ((1, 9), 2)
      | 4 => ((1, 10), 1)
      | 5 => ((1, 10), 2)
      | 6 => ((5, 10), 1)
      | _ => ((5, 10), 2)
    | 6 => match b.val with
      | 0 => ((3, 8), 1)
      | 1 => ((3, 9), 1)
      | 2 => ((3, 8), 2)
      | 3 => ((3, 9), 2)
      | 4 => ((3, 10), 1)
      | 5 => ((7, 10), 1)
      | 6 => ((3, 10), 2)
      | _ => ((7, 10), 2)
    | _ => match b.val with
      | 0 => ((2, 8), 1)
      | 1 => ((2, 9), 1)
      | 2 => ((2, 9), 2)
      | 3 => ((2, 8), 2)
      | 4 => ((2, 10), 1)
      | 5 => ((6, 10), 1)
      | 6 => ((6, 10), 2)
      | _ => ((2, 10), 2)
  | 3 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 1) | 1 => ((0, 1), 1) | 2 => ((0, 2), 1) | _ => ((0, 3), 1)
      | 1 => ((0, 11), 1)
      | 2 => ((0, 12), 1)
      | 3 => ((0, 13), 1)
      | 4 => ((0, 14), 1)
      | 5 => ((0, 15), 1)
      | 6 => ((0, 16), 1)
      | _ => ((0, 17), 1)
    | 1 => match b.val with
      | 0 => match j.val with | 0 => ((0, 18), 1) | 1 => ((2, 18), 0) | 2 => ((4, 18), 0) | _ => ((6, 18), 0)
      | 1 => ((0, 25), 1)
      | 2 => ((2, 24), 1)
      | 3 => ((4, 21), 1)
      | 4 => ((2, 24), 2)
      | 5 => ((7, 20), 1)
      | 6 => ((4, 21), 2)
      | _ => ((7, 20), 2)
    | 2 => match b.val with
      | 0 => match j.val with | 0 => ((0, 19), 1) | 1 => ((1, 19), 0) | 2 => ((4, 19), 0) | _ => ((5, 19), 0)
      | 1 => ((4, 23), 1)
      | 2 => ((0, 26), 1)
      | 3 => ((2, 22), 2)
      | 4 => ((2, 22), 1)
      | 5 => ((4, 23), 2)
      | 6 => ((3, 20), 1)
      | _ => ((3, 20), 2)
    | 3 => match b.val with
      | 0 => match j.val with | 0 => ((0, 20), 1) | 1 => ((3, 20), 0) | 2 => ((4, 20), 0) | _ => ((7, 20), 0)
      | 1 => ((4, 24), 2)
      | 2 => ((4, 22), 2)
      | 3 => ((0, 27), 1)
      | 4 => ((4, 22), 1)
      | 5 => ((4, 24), 1)
      | 6 => ((5, 19), 1)
      | _ => ((5, 19), 2)
    | 4 => match b.val with
      | 0 => match j.val with | 0 => ((0, 21), 1) | 1 => ((3, 21), 0) | 2 => ((4, 21), 0) | _ => ((7, 21), 0)
      | 1 => ((6, 24), 2)
      | 2 => ((6, 24), 1)
      | 3 => ((6, 18), 1)
      | 4 => ((0, 28), 1)
      | 5 => ((6, 23), 2)
      | 6 => ((6, 18), 2)
      | _ => ((6, 23), 1)
    | 5 => match b.val with
      | 0 => match j.val with | 0 => ((0, 22), 1) | 1 => ((2, 22), 0) | 2 => ((4, 22), 0) | _ => ((6, 22), 0)
      | 1 => ((2, 23), 1)
      | 2 => ((2, 23), 2)
      | 3 => ((4, 19), 2)
      | 4 => ((4, 19), 1)
      | 5 => ((0, 29), 1)
      | 6 => ((7, 21), 2)
      | _ => ((7, 21), 1)
    | 6 => match b.val with
      | 0 => match j.val with | 0 => ((0, 23), 1) | 1 => ((2, 23), 0) | 2 => ((4, 23), 0) | _ => ((6, 23), 0)
      | 1 => ((6, 22), 1)
      | 2 => ((6, 22), 2)
      | 3 => ((4, 18), 1)
      | 4 => ((4, 18), 2)
      | 5 => ((3, 21), 2)
      | 6 => ((0, 30), 1)
      | _ => ((3, 21), 1)
    | _ => match b.val with
      | 0 => match j.val with | 0 => ((0, 24), 1) | 1 => ((2, 24), 0) | 2 => ((4, 24), 0) | _ => ((6, 24), 0)
      | 1 => ((4, 20), 2)
      | 2 => ((2, 18), 1)
      | 3 => ((1, 19), 2)
      | 4 => ((2, 18), 2)
      | 5 => ((4, 20), 1)
      | 6 => ((1, 19), 1)
      | _ => ((0, 31), 1)
  | 4 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 4), 1) | 1 => ((0, 5), 1) | 2 => ((0, 6), 1) | _ => ((0, 7), 1)
      | 1 => ((6, 11), 1)
      | 2 => ((7, 12), 1)
      | 3 => ((5, 13), 1)
      | 4 => ((7, 14), 1)
      | 5 => ((6, 15), 1)
      | 6 => ((7, 16), 1)
      | _ => ((6, 17), 1)
    | 1 => match b.val with
      | 0 => match j.val with | 0 => ((1, 18), 0) | 1 => ((3, 18), 0) | 2 => ((5, 18), 1) | _ => ((7, 18), 0)
      | 1 => ((5, 25), 1)
      | 2 => ((3, 24), 1)
      | 3 => ((1, 21), 1)
      | 4 => ((3, 24), 2)
      | 5 => ((2, 20), 1)
      | 6 => ((1, 21), 2)
      | _ => ((2, 20), 2)
    | 2 => match b.val with
      | 0 => match j.val with | 0 => ((2, 19), 0) | 1 => ((3, 19), 0) | 2 => ((6, 19), 0) | _ => ((7, 19), 1)
      | 1 => ((5, 23), 1)
      | 2 => ((7, 26), 1)
      | 3 => ((1, 22), 2)
      | 4 => ((1, 22), 1)
      | 5 => ((5, 23), 2)
      | 6 => ((1, 20), 1)
      | _ => ((1, 20), 2)
    | 3 => match b.val with
      | 0 => match j.val with | 0 => ((1, 20), 0) | 1 => ((2, 20), 0) | 2 => ((5, 20), 0) | _ => ((6, 20), 1)
      | 1 => ((5, 24), 2)
      | 2 => ((3, 22), 2)
      | 3 => ((6, 27), 1)
      | 4 => ((3, 22), 1)
      | 5 => ((5, 24), 1)
      | 6 => ((3, 19), 1)
      | _ => ((3, 19), 2)
    | 4 => match b.val with
      | 0 => match j.val with | 0 => ((1, 21), 0) | 1 => ((2, 21), 0) | 2 => ((5, 21), 0) | _ => ((6, 21), 1)
      | 1 => ((1, 24), 2)
      | 2 => ((1, 24), 1)
      | 3 => ((1, 18), 1)
      | 4 => ((6, 28), 1)
      | 5 => ((3, 23), 2)
      | 6 => ((1, 18), 2)
      | _ => ((3, 23), 1)
    | 5 => match b.val with
      | 0 => match j.val with | 0 => ((1, 22), 0) | 1 => ((3, 22), 0) | 2 => ((5, 22), 0) | _ => ((7, 22), 1)
      | 1 => ((1, 23), 1)
      | 2 => ((1, 23), 2)
      | 3 => ((2, 19), 2)
      | 4 => ((2, 19), 1)
      | 5 => ((7, 29), 1)
      | 6 => ((5, 21), 2)
      | _ => ((5, 21), 1)
    | 6 => match b.val with
      | 0 => match j.val with | 0 => ((1, 23), 0) | 1 => ((3, 23), 0) | 2 => ((5, 23), 0) | _ => ((7, 23), 1)
      | 1 => ((5, 22), 1)
      | 2 => ((5, 22), 2)
      | 3 => ((7, 18), 1)
      | 4 => ((7, 18), 2)
      | 5 => ((2, 21), 2)
      | 6 => ((7, 30), 1)
      | _ => ((2, 21), 1)
    | _ => match b.val with
      | 0 => match j.val with | 0 => ((1, 24), 0) | 1 => ((3, 24), 0) | 2 => ((5, 24), 0) | _ => ((7, 24), 1)
      | 1 => ((5, 20), 2)
      | 2 => ((3, 18), 1)
      | 3 => ((6, 19), 2)
      | 4 => ((3, 18), 2)
      | 5 => ((5, 20), 1)
      | 6 => ((6, 19), 1)
      | _ => ((7, 31), 1)
  | 5 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 4) | 1 => ((1, 0), 0) | 2 => ((2, 0), 0) | _ => ((3, 0), 0)
      | 1 => match j.val with | 0 => ((0, 1), 4) | 1 => ((1, 1), 0) | 2 => ((6, 0), 0) | _ => ((7, 0), 0)
      | 2 => match j.val with | 0 => ((0, 2), 4) | 1 => ((1, 2), 0) | 2 => ((2, 2), 0) | _ => ((3, 2), 0)
      | 3 => match j.val with | 0 => ((0, 3), 4) | 1 => ((1, 3), 0) | 2 => ((6, 2), 0) | _ => ((7, 2), 0)
      | 4 => match j.val with | 0 => ((0, 4), 4) | 1 => ((1, 4), 0) | 2 => ((2, 4), 0) | _ => ((3, 4), 0)
      | 5 => match j.val with | 0 => ((0, 5), 4) | 1 => ((1, 5), 0) | 2 => ((6, 4), 0) | _ => ((7, 4), 0)
      | 6 => match j.val with | 0 => ((0, 6), 4) | 1 => ((1, 6), 0) | 2 => ((2, 6), 0) | _ => ((3, 6), 0)
      | _ => match j.val with | 0 => ((0, 7), 4) | 1 => ((1, 7), 0) | 2 => ((6, 6), 0) | _ => ((7, 6), 0)
    | 1 => match b.val with
      | 0 => ((1, 0), 1)
      | 1 => ((1, 0), 2)
      | 2 => ((1, 1), 1)
      | 3 => ((1, 1), 2)
      | 4 => ((1, 4), 1)
      | 5 => ((1, 4), 2)
      | 6 => ((1, 5), 1)
      | _ => ((1, 5), 2)
    | 2 => match b.val with
      | 0 => ((3, 0), 1)
      | 1 => ((3, 2), 1)
      | 2 => ((3, 0), 2)
      | 3 => ((3, 2), 2)
      | 4 => ((3, 4), 1)
      | 5 => ((3, 6), 1)
      | 6 => ((3, 4), 2)
      | _ => ((3, 6), 2)
    | 3 => match b.val with
      | 0 => ((1, 2), 1)
      | 1 => ((1, 3), 1)
      | 2 => ((1, 3), 2)
      | 3 => ((1, 2), 2)
      | 4 => ((1, 6), 1)
      | 5 => ((1, 7), 1)
      | 6 => ((1, 7), 2)
      | _ => ((1, 6), 2)
    | 4 => match b.val with
      | 0 => ((4, 0), 1)
      | 1 => ((4, 4), 1)
      | 2 => ((0, 8), 1)
      | 3 => ((4, 8), 1)
      | 4 => ((0, 9), 1)
      | 5 => ((4, 9), 1)
      | 6 => ((0, 10), 1)
      | _ => ((4, 10), 1)
    | 5 => match b.val with
      | 0 => ((6, 0), 1)
      | 1 => ((6, 2), 1)
      | 2 => ((6, 4), 1)
      | 3 => ((6, 6), 1)
      | 4 => ((6, 2), 2)
      | 5 => ((6, 0), 2)
      | 6 => ((6, 6), 2)
      | _ => ((6, 4), 2)
    | 6 => match b.val with
      | 0 => ((2, 0), 1)
      | 1 => ((2, 2), 1)
      | 2 => ((2, 4), 1)
      | 3 => ((2, 6), 1)
      | 4 => ((2, 4), 2)
      | 5 => ((2, 6), 2)
      | 6 => ((2, 0), 2)
      | _ => ((2, 2), 2)
    | _ => match b.val with
      | 0 => ((7, 0), 1)
      | 1 => ((7, 2), 1)
      | 2 => ((7, 4), 1)
      | 3 => ((7, 6), 1)
      | 4 => ((7, 6), 2)
      | 5 => ((7, 4), 2)
      | 6 => ((7, 2), 2)
      | _ => ((7, 0), 2)
  | 6 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 2) | 1 => ((0, 1), 2) | 2 => ((0, 2), 2) | _ => ((0, 3), 2)
      | 1 => ((0, 11), 2)
      | 2 => ((0, 12), 2)
      | 3 => ((0, 13), 2)
      | 4 => ((0, 14), 2)
      | 5 => ((0, 15), 2)
      | 6 => ((0, 16), 2)
      | _ => ((0, 17), 2)
    | 1 => match b.val with
      | 0 => ((0, 18), 2)
      | 1 => match j.val with | 0 => ((0, 25), 2) | 1 => ((2, 25), 0) | 2 => ((4, 25), 0) | _ => ((6, 25), 0)
      | 2 => ((2, 31), 1)
      | 3 => ((4, 28), 1)
      | 4 => ((2, 31), 2)
      | 5 => ((7, 27), 1)
      | 6 => ((4, 28), 2)
      | _ => ((7, 27), 2)
    | 2 => match b.val with
      | 0 => ((0, 19), 2)
      | 1 => ((4, 30), 1)
      | 2 => match j.val with | 0 => ((0, 26), 2) | 1 => ((1, 26), 0) | 2 => ((4, 26), 0) | _ => ((5, 26), 0)
      | 3 => ((2, 29), 2)
      | 4 => ((2, 29), 1)
      | 5 => ((4, 30), 2)
      | 6 => ((3, 27), 1)
      | _ => ((3, 27), 2)
    | 3 => match b.val with
      | 0 => ((0, 20), 2)
      | 1 => ((4, 31), 2)
      | 2 => ((4, 29), 2)
      | 3 => match j.val with | 0 => ((0, 27), 2) | 1 => ((3, 27), 0) | 2 => ((4, 27), 0) | _ => ((7, 27), 0)
      | 4 => ((4, 29), 1)
      | 5 => ((4, 31), 1)
      | 6 => ((5, 26), 1)
      | _ => ((5, 26), 2)
    | 4 => match b.val with
      | 0 => ((0, 21), 2)
      | 1 => ((6, 31), 2)
      | 2 => ((6, 31), 1)
      | 3 => ((6, 25), 1)
      | 4 => match j.val with | 0 => ((0, 28), 2) | 1 => ((3, 28), 0) | 2 => ((4, 28), 0) | _ => ((7, 28), 0)
      | 5 => ((6, 30), 2)
      | 6 => ((6, 25), 2)
      | _ => ((6, 30), 1)
    | 5 => match b.val with
      | 0 => ((0, 22), 2)
      | 1 => ((2, 30), 1)
      | 2 => ((2, 30), 2)
      | 3 => ((4, 26), 2)
      | 4 => ((4, 26), 1)
      | 5 => match j.val with | 0 => ((0, 29), 2) | 1 => ((2, 29), 0) | 2 => ((4, 29), 0) | _ => ((6, 29), 0)
      | 6 => ((7, 28), 2)
      | _ => ((7, 28), 1)
    | 6 => match b.val with
      | 0 => ((0, 23), 2)
      | 1 => ((6, 29), 1)
      | 2 => ((6, 29), 2)
      | 3 => ((4, 25), 1)
      | 4 => ((4, 25), 2)
      | 5 => ((3, 28), 2)
      | 6 => match j.val with | 0 => ((0, 30), 2) | 1 => ((2, 30), 0) | 2 => ((4, 30), 0) | _ => ((6, 30), 0)
      | _ => ((3, 28), 1)
    | _ => match b.val with
      | 0 => ((0, 24), 2)
      | 1 => ((4, 27), 2)
      | 2 => ((2, 25), 1)
      | 3 => ((1, 26), 2)
      | 4 => ((2, 25), 2)
      | 5 => ((4, 27), 1)
      | 6 => ((1, 26), 1)
      | _ => match j.val with | 0 => ((0, 31), 2) | 1 => ((2, 31), 0) | 2 => ((4, 31), 0) | _ => ((6, 31), 0)
  | 7 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 4), 2) | 1 => ((0, 5), 2) | 2 => ((0, 6), 2) | _ => ((0, 7), 2)
      | 1 => ((6, 11), 2)
      | 2 => ((7, 12), 2)
      | 3 => ((5, 13), 2)
      | 4 => ((7, 14), 2)
      | 5 => ((6, 15), 2)
      | 6 => ((7, 16), 2)
      | _ => ((6, 17), 2)
    | 1 => match b.val with
      | 0 => ((5, 18), 2)
      | 1 => match j.val with | 0 => ((1, 25), 0) | 1 => ((3, 25), 0) | 2 => ((5, 25), 2) | _ => ((7, 25), 0)
      | 2 => ((3, 31), 1)
      | 3 => ((1, 28), 1)
      | 4 => ((3, 31), 2)
      | 5 => ((2, 27), 1)
      | 6 => ((1, 28), 2)
      | _ => ((2, 27), 2)
    | 2 => match b.val with
      | 0 => ((7, 19), 2)
      | 1 => ((5, 30), 1)
      | 2 => match j.val with | 0 => ((2, 26), 0) | 1 => ((3, 26), 0) | 2 => ((6, 26), 0) | _ => ((7, 26), 2)
      | 3 => ((1, 29), 2)
      | 4 => ((1, 29), 1)
      | 5 => ((5, 30), 2)
      | 6 => ((1, 27), 1)
      | _ => ((1, 27), 2)
    | 3 => match b.val with
      | 0 => ((6, 20), 2)
      | 1 => ((5, 31), 2)
      | 2 => ((3, 29), 2)
      | 3 => match j.val with | 0 => ((1, 27), 0) | 1 => ((2, 27), 0) | 2 => ((5, 27), 0) | _ => ((6, 27), 2)
      | 4 => ((3, 29), 1)
      | 5 => ((5, 31), 1)
      | 6 => ((3, 26), 1)
      | _ => ((3, 26), 2)
    | 4 => match b.val with
      | 0 => ((6, 21), 2)
      | 1 => ((1, 31), 2)
      | 2 => ((1, 31), 1)
      | 3 => ((1, 25), 1)
      | 4 => match j.val with | 0 => ((1, 28), 0) | 1 => ((2, 28), 0) | 2 => ((5, 28), 0) | _ => ((6, 28), 2)
      | 5 => ((3, 30), 2)
      | 6 => ((1, 25), 2)
      | _ => ((3, 30), 1)
    | 5 => match b.val with
      | 0 => ((7, 22), 2)
      | 1 => ((1, 30), 1)
      | 2 => ((1, 30), 2)
      | 3 => ((2, 26), 2)
      | 4 => ((2, 26), 1)
      | 5 => match j.val with | 0 => ((1, 29), 0) | 1 => ((3, 29), 0) | 2 => ((5, 29), 0) | _ => ((7, 29), 2)
      | 6 => ((5, 28), 2)
      | _ => ((5, 28), 1)
    | 6 => match b.val with
      | 0 => ((7, 23), 2)
      | 1 => ((5, 29), 1)
      | 2 => ((5, 29), 2)
      | 3 => ((7, 25), 1)
      | 4 => ((7, 25), 2)
      | 5 => ((2, 28), 2)
      | 6 => match j.val with | 0 => ((1, 30), 0) | 1 => ((3, 30), 0) | 2 => ((5, 30), 0) | _ => ((7, 30), 2)
      | _ => ((2, 28), 1)
    | _ => match b.val with
      | 0 => ((7, 24), 2)
      | 1 => ((5, 27), 2)
      | 2 => ((3, 25), 1)
      | 3 => ((6, 26), 2)
      | 4 => ((3, 25), 2)
      | 5 => ((5, 27), 1)
      | 6 => ((6, 26), 1)
      | _ => match j.val with | 0 => ((1, 31), 0) | 1 => ((3, 31), 0) | 2 => ((5, 31), 0) | _ => ((7, 31), 2)
  | _ => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 5) | 1 => ((3, 1), 0) | 2 => ((5, 0), 0) | _ => ((6, 1), 0)
      | 1 => match j.val with | 0 => ((0, 1), 5) | 1 => ((2, 1), 0) | 2 => ((5, 1), 0) | _ => ((7, 1), 0)
      | 2 => match j.val with | 0 => ((0, 2), 5) | 1 => ((3, 3), 0) | 2 => ((5, 2), 0) | _ => ((6, 3), 0)
      | 3 => match j.val with | 0 => ((0, 3), 5) | 1 => ((2, 3), 0) | 2 => ((5, 3), 0) | _ => ((7, 3), 0)
      | 4 => match j.val with | 0 => ((0, 4), 5) | 1 => ((3, 5), 0) | 2 => ((5, 4), 0) | _ => ((6, 5), 0)
      | 5 => match j.val with | 0 => ((0, 5), 5) | 1 => ((2, 5), 0) | 2 => ((5, 5), 0) | _ => ((7, 5), 0)
      | 6 => match j.val with | 0 => ((0, 6), 5) | 1 => ((3, 7), 0) | 2 => ((5, 6), 0) | _ => ((6, 7), 0)
      | _ => match j.val with | 0 => ((0, 7), 5) | 1 => ((2, 7), 0) | 2 => ((5, 7), 0) | _ => ((7, 7), 0)
    | 1 => match b.val with
      | 0 => ((5, 0), 1)
      | 1 => ((5, 0), 2)
      | 2 => ((5, 1), 1)
      | 3 => ((5, 1), 2)
      | 4 => ((5, 4), 1)
      | 5 => ((5, 4), 2)
      | 6 => ((5, 5), 1)
      | _ => ((5, 5), 2)
    | 2 => match b.val with
      | 0 => ((3, 1), 1)
      | 1 => ((3, 3), 1)
      | 2 => ((3, 1), 2)
      | 3 => ((3, 3), 2)
      | 4 => ((3, 5), 1)
      | 5 => ((3, 7), 1)
      | 6 => ((3, 5), 2)
      | _ => ((3, 7), 2)
    | 3 => match b.val with
      | 0 => ((5, 2), 1)
      | 1 => ((5, 3), 1)
      | 2 => ((5, 3), 2)
      | 3 => ((5, 2), 2)
      | 4 => ((5, 6), 1)
      | 5 => ((5, 7), 1)
      | 6 => ((5, 7), 2)
      | _ => ((5, 6), 2)
    | 4 => match b.val with
      | 0 => ((4, 0), 2)
      | 1 => ((4, 4), 2)
      | 2 => ((0, 8), 2)
      | 3 => ((4, 8), 2)
      | 4 => ((0, 9), 2)
      | 5 => ((4, 9), 2)
      | 6 => ((0, 10), 2)
      | _ => ((4, 10), 2)
    | 5 => match b.val with
      | 0 => ((6, 1), 1)
      | 1 => ((6, 3), 1)
      | 2 => ((6, 5), 1)
      | 3 => ((6, 7), 1)
      | 4 => ((6, 3), 2)
      | 5 => ((6, 1), 2)
      | 6 => ((6, 7), 2)
      | _ => ((6, 5), 2)
    | 6 => match b.val with
      | 0 => ((2, 1), 1)
      | 1 => ((2, 3), 1)
      | 2 => ((2, 5), 1)
      | 3 => ((2, 7), 1)
      | 4 => ((2, 5), 2)
      | 5 => ((2, 7), 2)
      | 6 => ((2, 1), 2)
      | _ => ((2, 3), 2)
    | _ => match b.val with
      | 0 => ((7, 1), 1)
      | 1 => ((7, 3), 1)
      | 2 => ((7, 5), 1)
      | 3 => ((7, 7), 1)
      | 4 => ((7, 7), 2)
      | 5 => ((7, 5), 2)
      | 6 => ((7, 3), 2)
      | _ => ((7, 1), 2)

def mkS (shi : Fin 4) (slo : Fin 8) : Fin 32 :=
  ⟨8 * shi.val + slo.val, by omega⟩

def sHi (s : Fin 32) : Fin 4 := ⟨s.val / 8, by omega⟩
def sLo (s : Fin 32) : Fin 8 := ⟨s.val % 8, by omega⟩

lemma mkS_sHi_sLo (s : Fin 32) : mkS (sHi s) (sLo s) = s := by
  ext; simp [mkS, sHi, sLo]; omega

/-- `pktFast` agrees with the Section 3–4 closed-form `pktFormula` on all 256 labels. -/
theorem pktFast_eq_formula : ∀ (τ : Fin 8) (shi : Fin 4) (slo : Fin 8),
    pktFast τ shi slo = pktFormula (τ, mkS shi slo) := by
  decide

theorem pkt_eq_formula (μ : Label) : pktFast μ.1 (sHi μ.2) (sLo μ.2) = pktFormula μ := by
  simpa [mkS_sHi_sLo] using pktFast_eq_formula μ.1 (sHi μ.2) (sLo μ.2)

/-- Every packet satisfies its Section 2 validity condition (for `Q`: `τ · (u ⊕ w) = 1`). -/
theorem pktFast_valid : ∀ (τ : Fin 8) (shi : Fin 4) (slo : Fin 8),
    packetValid (τ, mkS shi slo) (pktFast τ shi slo) = true := by
  decide

theorem pktFormula_valid (μ : Label) : packetValid μ (pktFormula μ) = true := by
  rw [← pkt_eq_formula μ]
  simpa [mkS_sHi_sLo] using pktFast_valid μ.1 (sHi μ.2) (sLo μ.2)

/-- Every one of the 576 cells satisfies the Section 2 pointwise `±2` condition. -/
theorem cellSpec_valid : ∀ (r : Fin 9) (u b : Fin 8),
    cellValid (cellSpec r u b) = true := by
  decide

/-- Forward bijection checks (bounds, left inverse, atom equality) for each `τ : Fin 8`. -/
def checkPktTau (τ : Fin 8) : Bool :=
  (List.finRange 4).all fun shi =>
    (List.finRange 8).all fun slo =>
      let s := mkS shi slo
      let p := pktFast τ shi slo
      (List.finRange (packetArity p)).all fun k =>
        let (c, j) := toCellRaw τ shi slo ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le p)⟩
        let d := cellSpec c.1 c.2.1 c.2.2
        if hj : j.val < cellArity d then
          let (μ', k') := toPacketRaw c.1 c.2.1 c.2.2 j
          (μ' == (τ, s)) && (k'.val == k.val) &&
          (packetAtom (τ, s) p k == cellAtom c d ⟨j.val, hj⟩)
        else false

private theorem checkPktTau_0 : checkPktTau 0 = true := by decide
private theorem checkPktTau_1 : checkPktTau 1 = true := by decide
private theorem checkPktTau_2 : checkPktTau 2 = true := by decide
private theorem checkPktTau_3 : checkPktTau 3 = true := by decide
private theorem checkPktTau_4 : checkPktTau 4 = true := by decide
private theorem checkPktTau_5 : checkPktTau 5 = true := by decide
private theorem checkPktTau_6 : checkPktTau 6 = true := by decide
private theorem checkPktTau_7 : checkPktTau 7 = true := by decide

theorem checkPktTau_all : ∀ τ : Fin 8, checkPktTau τ = true := by
  intro τ; fin_cases τ
  · exact checkPktTau_0
  · exact checkPktTau_1
  · exact checkPktTau_2
  · exact checkPktTau_3
  · exact checkPktTau_4
  · exact checkPktTau_5
  · exact checkPktTau_6
  · exact checkPktTau_7

/-- Backward bijection checks (bounds, right inverse) for each `r : Fin 9`. -/
def checkCellRow (r : Fin 9) : Bool :=
  (List.finRange 8).all fun u =>
    (List.finRange 8).all fun b =>
      let d := cellSpec r u b
      (List.finRange (cellArity d)).all fun j =>
        let (μ, k) := toPacketRaw r u b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (cellArity_le d)⟩
        let p := pktFast μ.1 (sHi μ.2) (sLo μ.2)
        if _hk : k.val < packetArity p then
          let (c', j') := toCellRaw μ.1 (sHi μ.2) (sLo μ.2) k
          (c' == (r, u, b)) && (j'.val == j.val)
        else false

private theorem checkCellRow_0 : checkCellRow 0 = true := by decide
private theorem checkCellRow_1 : checkCellRow 1 = true := by decide
private theorem checkCellRow_2 : checkCellRow 2 = true := by decide
private theorem checkCellRow_3 : checkCellRow 3 = true := by decide
private theorem checkCellRow_4 : checkCellRow 4 = true := by decide
private theorem checkCellRow_5 : checkCellRow 5 = true := by decide
private theorem checkCellRow_6 : checkCellRow 6 = true := by decide
private theorem checkCellRow_7 : checkCellRow 7 = true := by decide
private theorem checkCellRow_8 : checkCellRow 8 = true := by decide

theorem checkCellRow_all : ∀ r : Fin 9, checkCellRow r = true := by
  intro r; fin_cases r
  · exact checkCellRow_0
  · exact checkCellRow_1
  · exact checkCellRow_2
  · exact checkCellRow_3
  · exact checkCellRow_4
  · exact checkCellRow_5
  · exact checkCellRow_6
  · exact checkCellRow_7
  · exact checkCellRow_8

end Lander
