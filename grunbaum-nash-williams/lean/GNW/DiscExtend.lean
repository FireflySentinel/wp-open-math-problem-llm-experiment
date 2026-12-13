module

public import GNW.DiscExtendGlue

@[expose] public section

/-!
# 2.2 沿下一条路延伸

定义（`ExtData`、`Lset`、`old`、接边、分组、`KeepOK`、`StartOK`、`EndOK` 等）在 `GNW.DiscExtendDefs`。
证明分在以下文件：
* `GNW.DiscExtendBasic`：`Q` 上的旋转、旧图、锚点与同组的基本事实；
* `GNW.DiscExtendSep`：圈的两侧给出的分隔（组内连续、只接 `Q` 的部分不跨过接边、起点侧/终点侧）；
* `GNW.DiscExtendLocal`：每段的局部图上用 Ozeki 定理；
* `GNW.DiscExtendPiece`：分点、各段的区域与锚点；
* `GNW.DiscExtendGlue`：拼接、新接线与全局验证（`ExtData.main`）。
-/

open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

variable {π' : Pairing m} (P' : E.old.Linkage π')

/-- PROOF.md 2.2“保留一个点”的判据：从第 `k0` 点起的第一条接边的旧端已选或其旧遗漏分支只有一个附着点，
则可以保留该点（没有这样的接边时也可以）。 -/
theorem keepOK_of_first (hT : P'.IsTutte) (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) (k0 : ℕ)
    (hk0 : k0 < E.Q.length) (h : ∀ k w, E.First k0 k w → ¬ E.TwoAnchor P' w) : E.KeepOK P' k0 :=
  E.keepOK_of_first' P' k0 h

/-- **2.2 沿下一条路延伸。** 旧接线 `P'` 是 Tutte 接线且控制朝 `Q` 的一段，则可加回一条从 `a` 到 `b` 的路，
保留旧路不动，得到 Tutte 接线并控制新路外侧（第 `m` 段）。新路只用 `Q` 的点、旧图以外的点，
以及旧图中与 `Q` 相邻的旧遗漏分支的点。可选：保留 `Q` 的第 `k0` 点；再控制起点侧或终点侧外沿。 -/
theorem extend (hT : P'.IsTutte) (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩)
    (keep : Option ℕ) (hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0)
    (wantS wantE : Prop) (hS : wantS → E.StartOK P') (hE : wantE → E.EndOK P')
    (hcS : wantS → ∀ k0 ∈ keep, ∀ k w, E.First 0 k w → ¬ E.StrictIn P' w k0)
    (hcE : wantE → ∀ k0 ∈ keep, ∀ k w, E.Last k w → ¬ E.StrictIn P' w k0)
    (hcSE : wantS → wantE → ∀ k w k' w', E.First 0 k w → E.Last k' w' → ¬ E.SameGroup P' w w') :
    ∃ L : E.D.Linkage π'.extendLast,
      (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
      (∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q)) ∧
      L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
      (∀ k0 ∈ keep, E.qi k0 ∈ L.path ⟨m, by omega⟩) ∧
      (wantS → L.Ctrl ⟨m - 1, by have := E.hm; omega⟩) ∧ (wantE → L.Ctrl ⟨m + 1, by omega⟩) :=
  ExtData.main (E := E) (P' := P') ⟨hT, hC, keep, hkeep, wantS, wantE, hS, hE, hcS, hcE, hcSE⟩

end ExtData

end GNW
