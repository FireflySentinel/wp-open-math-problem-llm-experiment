module

public import GNW.DiscPG
public import GNW.DiscBridgeList

@[expose] public section

/-!
# CMap 盘与 PGraph 盘的相容（DiscPublic 的转换层）

`K.Compat PD`：PGraph 盘 `PD : PDisc M.Vertex K.n` 的顶点是 `M` 的全部顶点，相邻就是 `M.Adj`，
中心与端点与 `K` 相同。DiscPublic 用 `CMap.toPGraph` 造出这样的 `PD`；
转换层（GNW/DiscBridgeA.lean、GNW/DiscBridgeB.lean）只用这些相容条件。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- PGraph 盘 `PD` 与 CMap 盘 `K` 相容。 -/
structure Compat (K : Disc M) (PD : PDisc M.Vertex K.n) : Prop where
  adj : ∀ v w, PD.Γ.adj v w ↔ M.Adj v w
  mem : ∀ v, v ∈ PD.Γ.verts
  ω_eq : PD.ω = K.ω
  t_eq : ∀ i, PD.t i = K.t i

namespace Bridge

variable (K : Disc M)

omit [Fintype D] [DecidableEq D] in
theorem head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [CMap.head]

omit [Fintype D] [DecidableEq D] in
theorem vert_α (d : D) : M.vert (M.α d) = M.head d := rfl

omit [Fintype D] [DecidableEq D] in
theorem vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vert_σ, ih]

theorem vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by
  simp [Disc.tDart, Disc.ω, vert_σ_pow]

theorem t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart K i)

theorem t_inj : Function.Injective K.t := fun i j h => K.term_inj i j h

omit [Fintype D] [DecidableEq D] in
/-- 对 `α` 封闭的半边集上，可达关系对称。 -/
theorem freach_symm {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, head_α d⟩ ih

include K in
/-- 在 `v` 处、头落在 `W` 中的半边与 `W` 一一对应（`W` 中各点都与 `v` 相邻；用到没有重边）。 -/
theorem card_darts_to {v : M.Vertex} (W : Finset M.Vertex) (hW : ∀ w ∈ W, M.Adj v w) :
    (Finset.univ.filter fun d => M.vert d = v ∧ M.head d ∈ W).card = W.card := by
  refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
  · intro d hd
    exact (Finset.mem_filter.1 hd).2.2
  · intro d₁ h₁ d₂ h₂ h
    rw [Finset.mem_filter] at h₁ h₂
    exact K.noMulti _ _ (h₁.2.1.trans h₂.2.1.symm) h
  · intro w hw
    obtain ⟨d, hd, hdw⟩ := hW w hw
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hdw ▸ hw⟩, hdw⟩

end Bridge

end Disc

end GNW
