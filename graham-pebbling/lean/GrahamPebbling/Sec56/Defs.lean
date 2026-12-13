module

public import Mathlib

@[expose] public section

/-!
# 第 5、6 节：选行引理 (6) 与各情形下门的构造

本文件只陈述第 4.3 节末留给第 5、6 节的抽象问题：
在第 4.3 节的消去之后，给定 P 上的三类位置（普通 X、有标记 V、空 U）、
行集 R 中标记数至少为 2 的行集 J 及其 k_{qp} 标记、双石行集 H2 与 Z_0，
选出符合门的定义且满足 (5) 的 A ⊆ P、I ⊆ R，以及捐给双石行的普通位置 Don 与接受的行 DR。
-/

open Finset

namespace Pebbling.Sec56

/-! ## 第 1 节的常数 -/

def m : ℕ := 20
def t : ℕ := 10
def y : ℕ := 10 ^ 20
def n : ℕ := 10 ^ 9 * y
def b : ℕ := y - m
def r : ℕ := n + b
/-- c = 0.36 y -/
def c : ℕ := 36 * 10 ^ 18
/-- c' = b - 1 - c -/
def c' : ℕ := b - 1 - c

/-- 第 4.3 节末的数据。列（P 的元素）取值于 α，行（R 的元素）取值于 β。
`Mk` 是 J 中各行的 k_{qp} 标记，记作 (q, p)。空位置 U 取为 P 中除普通、有标记位置外的其余位置。 -/
structure Data (α β : Type*) where
  P : Finset α
  R : Finset β
  pstar : α
  Xs : Finset α
  Vs : Finset α
  J : Finset β
  H2 : Finset β
  Mk : Finset (β × α)
  Z0 : ℕ
  card_P : P.card = n
  card_R : R.card = y
  pstar_mem : pstar ∈ P
  Xs_sub : Xs ⊆ P
  Vs_sub : Vs ⊆ P
  XV_disj : Disjoint Xs Vs
  J_sub : J ⊆ R
  H2_sub : H2 ⊆ R
  H2_J : Disjoint H2 J
  Mk_sub : Mk ⊆ J ×ˢ P
  J_two : ∀ q ∈ J, ∃ p₁ p₂, p₁ ≠ p₂ ∧ (q, p₁) ∈ Mk ∧ (q, p₂) ∈ Mk

namespace Data

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

/-- 空位置 U -/
def Us : Finset α := D.P \ (D.Xs ∪ D.Vs)

/-- 行 q 的标记数 k_q -/
def kq (q : β) : ℕ := (D.Mk.filter (fun x => x.1 = q)).card

/-- E = K - l -/
def E : ℤ := (D.Mk.card : ℤ) - D.J.card

/-- 门 (A, I, ·) 连同捐出的普通位置 Don 与接受捐助的双石行 DR 满足门的定义中与 B 无关的条件、
选 B 的前提，以及不等式 (5)。其中
d = |Don|，e = |(X \ A) \ Don|，f = |V \ A|，w = |A ∩ U|，i₀ = |I ∩ H2|，
κ = #{(q,p) ∈ Mk : q ∈ I, p ∈ A}。 -/
def Good (A : Finset α) (I : Finset β) (Don : Finset α) (DR : Finset β) : Prop :=
  A ⊆ D.P ∧ I ⊆ D.R ∧ D.pstar ∈ A ∧
  Don ⊆ D.Xs \ A ∧ DR ⊆ D.H2 \ I ∧ DR.card = Don.card ∧
  A.card + 3 * I.card ≤ r - 1 ∧
  (5 * y ≤ D.Z0 ∨ y + m ≤ A.card) ∧
  ((I.card ≤ c ∧ A.card + I.card + t ≤ n) ∨
    (A.card ≤ (n - m - 1) / 2 ∧ (I.card ≤ c' ∨ A.card + I.card ≤ b + t))) ∧
  (D.H2.card : ℤ) + D.E ≤
    (m : ℤ) - 2 + 2 * D.Vs.card + Don.card - ((D.Xs \ A) \ Don).card
      - 4 * (D.Vs \ A).card + 4 * (I ∩ D.H2).card
      + 4 * (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ A)).card
      - 3 * I.card - (A ∩ D.Us).card

end Data

end Pebbling.Sec56
