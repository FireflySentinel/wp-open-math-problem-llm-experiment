module

public import GNW.Statement
public import GNW.PlanarTutte
public import GNW.TorusMain
public import GNW.EmbeddingBridge

@[expose] public section

/-!
# 整条定理的合成

* 平面情形：`GNW.planarCase`，由 b 的 Tutte 定理 `GNW.tutte_hamiltonian` 给出。
* 环面情形：d 的 `GNW.torusCase : GNW.TorusCase`（在 GNW/TorusMain.lean 完成后接上）。
* 合成：`GNW.grunbaumNashWilliams_of_cases`（Statement.lean）。
-/

namespace GNW

universe u

/-- 平面情形（Tutte 定理）。 -/
theorem planarCase : PlanarCase.{u} := fun _ _ _ G _ h4 hp => tutte_hamiltonian G h4 hp

/-- 由环面情形得到整条定理。 -/
theorem grunbaumNashWilliams_of_torusCase (hT : TorusCase.{u}) : GrunbaumNashWilliams.{u} :=
  grunbaumNashWilliams_of_cases planarCase hT

/-- **定理（Grünbaum–Nash-Williams，环面情形）。** 有限四顶点连通、能画在环面上的简单图有 Hamilton 圈。 -/
theorem grunbaum_nash_williams {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : G.IsKVertexConnected 4) (hT : G.IsToroidal) : G.IsHamiltonian :=
  grunbaumNashWilliams_of_torusCase torusCase V G h4 hT

/-- 字面意义的版本：有限四顶点连通、在环面 `ℝ²/ℤ²` 上有无交叉画法的简单图有 Hamilton 圈。 -/
theorem grunbaum_nash_williams_top {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : G.IsKVertexConnected 4) (hd : HasTorusDrawing G) :
    G.IsHamiltonian :=
  grunbaum_nash_williams G h4 (torusDrawingBridge V G hd)

end GNW
