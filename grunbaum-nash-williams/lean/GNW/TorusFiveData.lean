module

public import GNW.TorusFamily
public import GNW.Statement

@[expose] public section

/-!
# `five_hamiltonian` 的全部假设（打包）

`FiveData ρ τ`：GNW/TorusFive.lean 中 `five_hamiltonian` 的全部假设。第 5 节的各个子块都以它为输入：

* `FiveData.coverRowGraph`（GNW/TorusFiveRows.lean）：普覆实例 `Five.RowGraph`；
* `FiveData.shortArc`（GNW/TorusFiveShort*.lean）：反设没有 Hamilton 圈时短弧性质成立；
* `FiveData.hamiltonian_of_rewiring`（GNW/TorusFiveDisc*.lean）：由改接点得 Hamilton 圈；
* 合成在 GNW/TorusFive.lean。
-/

namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `five_hamiltonian` 的全部假设。 -/
structure FiveData (ρ : G.RotationSystem) (τ : ρ.toCMap.TorusCoords) where
  h4 : G.IsKVertexConnected 4
  hnp : ¬ G.IsPlanar
  hT : ρ.toCMap.IsTorus
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  A : Finset G.Dart
  B : Finset G.Dart
  hA : ρ.toCMap.IsFamily A
  hB : ρ.toCMap.IsFamily B
  hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v
  a : ℤ × ℤ
  b : ℤ × ℤ
  ha : Lattice.Primitive a
  hb : Lattice.Primitive b
  hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a
  hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b
  k : ℕ
  ℓ : ℕ
  hk : (ρ.toCMap.famCycles A).card = k
  hℓ : (ρ.toCMap.famCycles B).card = ℓ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  n : ℕ
  S : ρ.toCMap.VFCurve n
  hS : S.IsSimple
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S)
  hd : τ.cls A - τ.cls B = τ.curveCls S
  hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S)
  hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
    τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B
  T : ℤ × ℤ
  hTΓ : det T (τ.curveCls S) = 1
  hσk : (k : ℤ) ≤ det (τ.cls A) T
  hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T
  n' : ℕ
  S' : ρ.toCMap.VFCurve n'
  hS' : S'.IsSimple
  hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S')
  hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0
  hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
    a₀ ≤ n + 1 - k

end GNW.CMap.TorusCoords
