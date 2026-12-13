module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib

@[expose] public section

/-!
# 由连通的 2-正则生成子图得到 Hamilton 圈

粘回以后得到的是原图的一个生成子图 `H`，每个顶点在 `H` 中恰有两个邻点。若 `H` 连通，
它就是一条 Hamilton 圈。
-/

namespace GNW

open SimpleGraph

theorem isHamiltonian_of_twoRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (hHG : H ≤ G) (h2 : ∀ v, (H.neighborSet v).ncard = 2)
    (hconn : H.Connected) : G.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : H.IsCycles := fun w _ => h2 w
  have hn : (H.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [h2 v]; norm_num
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hn
  refine ⟨v, p.mapLe hHG, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨hp.mapLe hHG, fun w => ?_⟩
  have hw : w ∈ (H.connectedComponentMk v).supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hconn.preconnected w v
  rw [← hverts, Walk.mem_verts_toSubgraph] at hw
  simpa [Walk.mapLe, Walk.support_map] using hw

end GNW
