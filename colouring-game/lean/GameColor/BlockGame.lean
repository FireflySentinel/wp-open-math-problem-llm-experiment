module

public import Mathlib

@[expose] public section

/-!
块内博弈：列表着色，Alice 可停一手（对应她走到块外），`b = true` 时轮到 Bob。
`BWin Adj Λ f b` 表示从局面 `f` 出发 Bob 能保证出现一个未染且无色可用的点。
-/

namespace GameColor

universe u v

inductive BWin {V : Type u} {C : Type v} [DecidableEq V] (Adj : V → V → Prop) (Λ : V → Finset C) :
    (V → Option C) → Bool → Prop
  | dead {f : V → Option C} {b : Bool} (v : V) : f v = none →
      (∀ c ∈ Λ v, ∃ w, Adj v w ∧ f w = some c) → BWin Adj Λ f b
  | bob {f : V → Option C} (v : V) (c : C) : f v = none → c ∈ Λ v →
      (∀ w, Adj v w → f w ≠ some c) →
      BWin Adj Λ (Function.update f v (some c)) false → BWin Adj Λ f true
  | alice {f : V → Option C} : BWin Adj Λ f true →
      (∀ v c, f v = none → c ∈ Λ v → (∀ w, Adj v w → f w ≠ some c) →
        BWin Adj Λ (Function.update f v (some c)) true) → BWin Adj Λ f false

end GameColor
