module

public import Mathlib

@[expose] public section

/-!
# (13) 的抽象陈述

第 4.1 节：骨架路径 π（有限个，J 条）各给出整数 2^{a_π} ∏_{s ∈ I_π} (2^{w_s} + 1)，
总和为 2^n − 1；所有普通段的宽度两两至少相差一倍。取一串宽度依次翻倍的普通段
run 0, …, run (L−1)，则每条路径沿这串读出的 0、1 序列的交替次数小于 (10 P₀)^{2J+10}，
P₀ = 1000 (J + 1)。

这里只给陈述（一个命题），证明另行给出。
-/

namespace Scholz.Alt13

/-- (13)。 -/
def Statement : Prop :=
  ∀ (ι S : Type) [Fintype ι] [DecidableEq S] (a : ι → ℕ) (I : ι → Finset S) (w : S → ℕ) (n : ℕ),
    (∀ s, 1 ≤ w s) →
    (∀ s s', s ≠ s' → 2 * w s ≤ w s' ∨ 2 * w s' ≤ w s) →
    (∑ π, 2 ^ a π * ∏ s ∈ I π, (2 ^ w s + 1) = 2 ^ n - 1) →
    ∀ (L : ℕ) (run : ℕ → S), (∀ k, k + 1 < L → w (run (k + 1)) = 2 * w (run k)) →
    ∀ π, ((Finset.range (L - 1)).filter
        (fun k => ¬ ((run k ∈ I π) ↔ (run (k + 1) ∈ I π)))).card <
      (10 * (1000 * (Fintype.card ι + 1))) ^ (2 * Fintype.card ι + 10)

end Scholz.Alt13
