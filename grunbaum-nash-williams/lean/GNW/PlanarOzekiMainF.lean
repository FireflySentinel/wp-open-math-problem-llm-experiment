module

public import GNW.PlanarOzekiFin
public import GNW.PlanarOzekiStep1G
public import GNW.PlanarOzMDefs

@[expose] public section

/-!
# Ozeki 定理 2 (I) 的 2 连通情形：由 \`ozStep1_reduce\` 与 \`OzStep1.ozeki_fin\` 拼成

\`ozStep1_reduce\`（GNW/PlanarOzekiStep1G.lean）把 2 连通情形化成对 \`OzStep1\` 数据拼路（hfin），
\`OzStep1.ozeki_fin\`（GNW/PlanarOzekiFin.lean）证明 hfin。所有者：b 主会话。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- Ozeki 定理 2 (I) 的 2 连通情形（与 \`ozeki_I_twoConnected\` 同签名）。 -/
theorem ozeki_I_twoConnected_F
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozStep1_reduce (fun Q hQ _ X => X.ozeki_fin (fun Q' hQ' => hIH Q' (hQ ▸ hQ')))
    (fun Q h => (hIH Q h).1) h2 h0 hx hy hyf hxy hab hpath

end PGraph

end GNW
