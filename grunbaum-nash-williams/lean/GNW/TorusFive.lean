module

public import GNW.TorusSpan
public import GNW.TorusFiveMain
public import GNW.TorusFiveShortTwo
public import GNW.TorusFiveDiscMain

@[expose] public section

/-!
# `d = 1`：局部折返、短弧与两次一格改接（PROOF.md 4.2 与第 5 节）

接口由 br-gnw-lean-d 定下，证明由子任务补齐。
-/

namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **PROOF.md 4.2 与第 5 节**（`d = 1`）。`A`（`k` 个类为 `a` 的圈，生成）与 `B`（`ℓ` 个类为 `b` 的圈）在紧围线
`S` 的方向上都取到所有圈组的最大值 `N = n + 1`，`cls A − cls B = cls S`，取到这个最大值的圈组的类只有这两个；
`T` 满足 `det T (cls S) = 1`，`σ = det (cls A) T` 满足 PROOF.md (6)：`k ≤ σ`、`k + ℓ − 1 ≤ N − σ`；
`A` 的另一条紧围线 `S'` 给出 PROOF.md (4) 的短截弧。则 `G` 有 Hamilton 圈。 -/
theorem five_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    {a b : ℤ × ℤ} (ha : Lattice.Primitive a) (hb : Lattice.Primitive b)
    (hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a) (hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b)
    {k ℓ : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hℓ : (ρ.toCMap.famCycles B).card = ℓ)
    (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    (hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S))
    (hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) (hσk : (k : ℤ) ≤ det (τ.cls A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  let F : FiveData ρ τ :=
    { h4 := h4
      hnp := hnp
      hT := hT
      hτ := hτ
      hZ := hZ
      A := A
      B := B
      hA := hA
      hB := hB
      hAspan := hAspan
      a := a
      b := b
      ha := ha
      hb := hb
      hcA := hcA
      hcB := hcB
      k := k
      ℓ := ℓ
      hk := hk
      hℓ := hℓ
      hk2 := hk2
      hℓ2 := hℓ2
      n := n
      S := S
      hS := hS
      hSA := hSA
      hSB := hSB
      hd := hd
      hmax := hmax
      hedge := hedge
      T := T
      hTΓ := hTΓ
      hσk := hσk
      hβ := hβ
      n' := n'
      S' := S'
      hS' := hS'
      hS'A := hS'A
      hδ := hδ
      hshort := hshort }
  exact F.hamiltonian_of_parts F.shortArc (fun hPQ => F.hamiltonian_of_rewiring hPQ)

end GNW.CMap.TorusCoords
