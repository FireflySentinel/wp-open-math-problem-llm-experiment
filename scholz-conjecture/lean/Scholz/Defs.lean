module

public import Mathlib

@[expose] public section

/-!
# Scholz 猜想反例：共用定义

本文件只放定义和陈述，供第 1–12 节各文件共用。

* `IsAdditionChain`、`additionChainLength`：加法链与 ℓ(n)，放在根命名空间，与
  formal-conjectures 的 `FormalConjecturesForMathlib/NumberTheory/AdditionChain.lean` 定义相同。
* `Scholz` 命名空间：第 1 节的常数 C、q、D₀、E、Dᵢ、T，射影平面 PG(2,q) 的点、线与关联，
  字母及其下标，指数 α、β，以及 c、n、K。
* `Scholz.LowerBound`：第 2–12 节合起来要证的命题 ℓ(2ⁿ−1) > n−1+c+K（以链的形式陈述）。
-/

/-- 加法链：从 1 开始、严格递增、除 1 以外每项是链中两项（可以相同）之和。 -/
def IsAdditionChain (c : List ℕ) : Prop :=
  c.head? = some 1 ∧
  c.Pairwise (· < ·) ∧
  ∀ x ∈ c, x ≠ 1 → ∃ y ∈ c, ∃ z ∈ c, x = y + z

instance (c : List ℕ) : Decidable (IsAdditionChain c) := by
  unfold IsAdditionChain; infer_instance

/-- ℓ(n)：以 n 结尾的加法链的最少步数（项数减一）。 -/
noncomputable def additionChainLength (n : ℕ) : ℕ :=
  sInf { r | ∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some n ∧ c.length = r + 1 }

namespace Scholz

/-! ## 大常数 -/

/-- C = 2^(10^6)。 -/
irreducible_def C : ℕ := 2 ^ (10 ^ 6)

/-- q 为 (2^(C²))! + 1 的最小素因子。 -/
irreducible_def q : ℕ := Nat.minFac ((2 ^ (C ^ 2)).factorial + 1)

theorem q_prime : q.Prime := by
  rw [q_def]
  exact Nat.minFac_prime (by have := Nat.factorial_pos (2 ^ (C ^ 2)); omega)

instance : Fact q.Prime := ⟨q_prime⟩

instance : NeZero q := ⟨q_prime.ne_zero⟩

/-- D₀ = 2^(2^(q^10))。 -/
irreducible_def D0 : ℕ := 2 ^ 2 ^ (q ^ 10)

/-- E(x) = 2^(x^20)。 -/
def E (x : ℕ) : ℕ := 2 ^ (x ^ 20)

/-- D_i：D_0 = D₀，D_{i+1} = E^{∘20}(D_i)。 -/
def D (i : ℕ) : ℕ := (E^[20])^[i] D0

theorem D_zero : D 0 = D0 := rfl

theorem D_succ (i : ℕ) : D (i + 1) = E^[20] (D i) :=
  Function.iterate_succ_apply' _ _ _

/-- T = D_{D₀+20}。 -/
irreducible_def T : ℕ := D (D0 + 20)

/-! ## 射影平面 PG(2,q)

点和线都用 𝔽_q³ 中首个非零坐标为 1 的向量表示（点是一维子空间的代表，线是法向量）。
点 P 在线 L 上当且仅当二者点积为 0。 -/

/-- 𝔽_q³。 -/
abbrev V3 := Fin 3 → ZMod q

/-- 首个非零坐标为 1。 -/
def IsNormalized (x : V3) : Prop :=
  ∃ i : Fin 3, x i = 1 ∧ ∀ j : Fin 3, j < i → x j = 0

instance : DecidablePred IsNormalized := fun x => by
  unfold IsNormalized; infer_instance

/-- 点。 -/
@[ext] structure Pt where
  vec : V3
  norm : IsNormalized vec
deriving DecidableEq

/-- 线（以归一的法向量表示）。 -/
@[ext] structure Ln where
  vec : V3
  norm : IsNormalized vec
deriving DecidableEq

/-- 点与归一向量的对应。 -/
def Pt.equivSubtype : Pt ≃ {x : V3 // IsNormalized x} where
  toFun P := ⟨P.vec, P.norm⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 线与归一向量的对应。 -/
def Ln.equivSubtype : Ln ≃ {x : V3 // IsNormalized x} where
  toFun L := ⟨L.vec, L.norm⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Pt := Fintype.ofEquiv _ Pt.equivSubtype.symm
instance : Fintype Ln := Fintype.ofEquiv _ Ln.equivSubtype.symm

/-- 关联：点 P 在线 L 上。 -/
def Inc (P : Pt) (L : Ln) : Prop := P.vec ⬝ᵥ L.vec = 0

instance : DecidableRel Inc := fun P L => by unfold Inc; infer_instance

/-! ## 字母与下标

坐标取 0,…,q−1，按字典序给点（线）排序，再按附标 1,…,q² 排序。
`code x = x₀ q² + x₁ q + x₂` 的大小次序就是字典序。 -/

/-- 字典序编码。 -/
def code (x : V3) : ℕ := (x 0).val * q ^ 2 + (x 1).val * q + (x 2).val

/-- 点在字典序中的名次（从 0 起）。 -/
def Pt.rank (P : Pt) : ℕ := (Finset.univ.filter fun P' : Pt => code P'.vec < code P.vec).card

/-- 线在字典序中的名次（从 0 起）。 -/
def Ln.rank (L : Ln) : ℕ := (Finset.univ.filter fun L' : Ln => code L'.vec < code L.vec).card

/-- 点侧字母：点连同附标（附标 t : Fin (q²) 对应论文中的 t+1）。 -/
abbrev PLab := Pt × Fin (q ^ 2)

/-- 线侧字母。 -/
abbrev LLab := Ln × Fin (q ^ 2)

/-- 点侧字母的下标 i ∈ [1, m]。 -/
def pIdx (a : PLab) : ℕ := a.1.rank * q ^ 2 + a.2.val + 1

/-- 线侧字母的下标 j ∈ [1, m]。 -/
def lIdx (b : LLab) : ℕ := b.1.rank * q ^ 2 + b.2.val + 1

/-- v = q² + q + 1。 -/
def v : ℕ := q ^ 2 + q + 1

/-- m = v q²：每侧的字母数。 -/
def m : ℕ := v * q ^ 2

/-- α_i = T^i。 -/
def alpha (a : PLab) : ℕ := T ^ pIdx a

/-- β_j = T^(m+j)。 -/
def beta (b : LLab) : ℕ := T ^ (m + lIdx b)

/-- c = T^(2m+1)。 -/
def c : ℕ := T ^ (2 * m + 1)

/-- K = v(q²−1) + vq + m。 -/
def K : ℕ := v * (q ^ 2 - 1) + v * q + m

/-- 关联的字母对 i ∼ j。 -/
def IncPairs : Finset (PLab × LLab) := Finset.univ.filter fun p => Inc p.1.1 p.2.1

/-- n = 2^c + Σ_{i∼j} 2^(α_i+β_j)。 -/
def n : ℕ := 2 ^ c + ∑ p ∈ IncPairs, 2 ^ (alpha p.1 + beta p.2)

/-- 第 2–12 节合起来要证的命题：任何以 2ⁿ−1 结尾的加法链步数都大于 n−1+c+K。 -/
def LowerBound : Prop :=
  ∀ ch : List ℕ, IsAdditionChain ch → ch.getLast? = some (2 ^ n - 1) →
    n - 1 + c + K < ch.length - 1

end Scholz
