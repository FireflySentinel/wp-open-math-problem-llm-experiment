module

public import GNW.TorusFiveRowsCore
public import GNW.TorusFiveSeven
public import GNW.TorusFiveData

@[expose] public section

/-!
# 第 5 节：`five_hamiltonian` 假设下的普覆行图 `FiveData.coverRowGraph`

* `fiveRowGraph`：对一般的环面地图 `M` 写出，`St = rowSetup …`（`St.A = A`、`St.Y = Γ`、`St.p = a`
  在定义上成立），(7) 与类为 `Γ` 的闭途径由 `GNW/TorusFiveSeven.lean` 的 `walkCls_seven`、
  `exists_simple_walkCls_eq_of_det` 给出，`N ≥ kℓ` 由 `kℓ_le_N` 给出。
* `FiveData.setup`、`FiveData.coverRowGraph`：代入 `M = ρ.toCMap`、`Γ = τ.curveCls S`。

具体对应（全部是定义上的等式，见 `FiveData.coverRowGraph_*`）：

* `X = {q : G.Dart × ℤ × ℤ // q.1 ∈ A}`：`(o, z)` 是普覆半边，`A` 半边 `o` 的尾在位置 `z`、头在
  `z + ω o`；普覆顶点 `u = (vert o, z)`（`o` 为 `u` 处的 `A` 出半边）的 `u⁺ = (o, z)`，
  `u⁻ = (rowPrev o, z − ω (rowPrev o))`；
* `add (o, z) w = (o, z + w)`；`next (o, z) = (rowNext o, z + ω o)`；
* `row (o, z) = F.setup.lev o z = F.setup.H (σ⁻¹ o, z)`，`F.setup.H q = frH hτ hA (cornerFace q)`；
* `arc g h ↔ ∃ x, IsArc A x ∧ x.src = inl g.1.1 ∧ x.tgt = inl h.1.1 ∧ h.1.2 = g.1.2 + arcCls x`；
* `Acls = τ.cls A`，`Γ = τ.curveCls S`，`T`、`k`、`ℓ` 为 `F` 的同名字段。
-/

open Equiv Function

namespace GNW.CMap.TorusCoords

section General

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- **`five_hamiltonian` 假设下的普覆行图**（一般环面地图）。 -/
noncomputable def fiveRowGraph (hτ : τ.IsGood) {A B : Finset D} (hA : M.IsFamily A)
    (hB : M.IsFamily B) (hspan : ∀ v : M.Vertex, ∃ d ∈ A, M.vert d = v) {a b : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hcB : ∀ C ∈ M.famCycles B, τ.cls C = b) {k ℓ : ℕ} (hk : (M.famCycles A).card = k)
    (hℓ : (M.famCycles B).card = ℓ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ) {Γ : ℤ × ℤ}
    (hN : 0 < det (τ.cls A) Γ) (hSB : det (τ.cls B) Γ = det (τ.cls A) Γ)
    (hd : τ.cls A - τ.cls B = Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    {T : ℤ × ℤ} (hTΓ : det T Γ = 1) (hσk : (k : ℤ) ≤ det (τ.cls A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls A) Γ - det (τ.cls A) T) : GNW.Five.RowGraph :=
  (rowSetup hτ hA ha hcA hN hmax).coverRowGraph hspan T hTΓ k ℓ hk2 hℓ2 hσk hβ
    (kℓ_le_N (XA := τ.cls A) (XB := τ.cls B) (a := a) (b := b)
      (by rw [cls_eq_card_smul hA hcA, hk]) (by rw [cls_eq_card_smul hB hcB, hℓ]) hd hTΓ hSB hN)
    (fun _ hW => walkCls_seven τ hA hmax hedge hd hW)
    ((exists_simple_walkCls_eq_of_det τ hA hB hTΓ hmax hedge hd).imp
      fun _ hW => ⟨hW.1.toIsClosedWalk, hW.2⟩)

end General

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- `N = n + 1 > 0`。 -/
lemma N_pos : 0 < det (τ.cls F.A) (τ.curveCls F.S) := by
  rw [← F.hSA]; omega

/-- PROOF.md (6) 的第二式，`n + 1` 写成 `det (cls A) Γ`。 -/
lemma hβ' : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S) - det (τ.cls F.A) F.T := by
  have h := F.hSA
  push_cast at h
  rw [← h]
  exact F.hβ

/-- 方向 `Γ = τ.curveCls S` 的 `TightSetup`：`A`、`Y`、`p` 就是 `F.A`、`τ.curveCls F.S`、`F.a`。 -/
noncomputable def setup : τ.TightSetup := rowSetup F.hτ F.hA F.ha F.hcA F.N_pos F.hmax

/-- **普覆行图**（PROOF.md 5.1）。 -/
noncomputable def coverRowGraph : GNW.Five.RowGraph :=
  fiveRowGraph F.hτ F.hA F.hB F.hAspan F.ha F.hcA F.hcB F.hk F.hℓ F.hk2 F.hℓ2 F.N_pos F.hSB F.hd
    F.hmax F.hedge F.hTΓ F.hσk F.hβ'

lemma setup_A : F.setup.A = F.A := rfl
lemma setup_Y : F.setup.Y = τ.curveCls F.S := rfl
lemma setup_p : F.setup.p = F.a := rfl
lemma setup_H (q : G.Dart × ℤ × ℤ) : F.setup.H q = frH F.hτ F.hA (τ.cover.cornerFace q) := rfl
lemma setup_lev (o : G.Dart) (z : ℤ × ℤ) : F.setup.lev o z = F.setup.H (ρ.toCMap.σ.symm o, z) :=
  rfl

lemma coverRowGraph_X : F.coverRowGraph.X = {q : G.Dart × ℤ × ℤ // q.1 ∈ F.A} := rfl
lemma coverRowGraph_X' : F.coverRowGraph.X = F.setup.Gap := rfl
lemma coverRowGraph_add : F.coverRowGraph.add = F.setup.gAdd := rfl
lemma coverRowGraph_next : F.coverRowGraph.next = F.setup.gNext := rfl
lemma coverRowGraph_row : F.coverRowGraph.row = F.setup.gRow := rfl
lemma coverRowGraph_arc : F.coverRowGraph.arc = F.setup.gArc := rfl
lemma coverRowGraph_Acls : F.coverRowGraph.Acls = τ.cls F.A := rfl
lemma coverRowGraph_Γ : F.coverRowGraph.Γ = τ.curveCls F.S := rfl
lemma coverRowGraph_T : F.coverRowGraph.T = F.T := rfl
lemma coverRowGraph_k : F.coverRowGraph.k = F.k := rfl
lemma coverRowGraph_ℓ : F.coverRowGraph.ℓ = F.ℓ := rfl

/-- 间隙的具体值。 -/
lemma add_val (g : F.setup.Gap) (w : ℤ × ℤ) :
    (F.coverRowGraph.add g w : F.setup.Gap).1 = (g.1.1, g.1.2 + w) := rfl

lemma next_val (g : F.setup.Gap) :
    (F.coverRowGraph.next g : F.setup.Gap).1 =
      (ρ.toCMap.rowNext F.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl

lemma row_val (g : F.setup.Gap) : F.coverRowGraph.row g = F.setup.lev g.1.1 g.1.2 := rfl

lemma arc_iff (g h : F.setup.Gap) :
    F.coverRowGraph.arc g h ↔ ∃ x : ρ.toCMap.Arc, ρ.toCMap.IsArc F.A x ∧
      x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧ h.1.2 = g.1.2 + ρ.toCMap.arcCls τ.ω x :=
  Iff.rfl

end FiveData

end GNW.CMap.TorusCoords
