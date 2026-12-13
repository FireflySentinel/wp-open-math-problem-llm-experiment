module

public import GNW.DiscTools

@[expose] public section

/-!
# 2.2 沿下一条路延伸：定义（陈述层的定义部分，由 GNW.DiscExtend 导入）

盘 `D` 有 `m + 2` 个端点。`Q` 是从 `a = t m` 到 `b = t (m+1)` 的简单路，朝第 `m` 段盘边一侧为空：
半边 `(a, ω)` 所在的面恰为 `a, ω, b, Q 的倒序`（`ExtData.facial`）。
删去 `Q` 后含其余端点 `t 0, …, t (m-1)` 的分支的并是旧图 `Lset`，旧盘 `old` 是它加 `ω` 的子盘，
旧盘中朝 `Q` 的盘边段是最后一段 `m - 1`（从 `t (m-1)` 到 `t 0`）。

接边：`Q` 的第 `k` 点 `qi k` 到旧图点 `w` 的边。沿 `Q` 排列，同一点处按绕序：在 `qi k` 处从 `prev k`
（`Q` 上前一点；`k = 0` 时为 `ω`）开始按旋转数到 `w` 的步数 `aIdx k w`。

分组（相对旧接线 `P'`）：旧端 `w` 的锚点集 `anchors w`：`w` 已选时是 `{w}`，否则是 `w` 所在旧遗漏分支的附着点。
锚点集同为单点 `{r}` 的接边同组；有两个及以上附着点的旧遗漏分支各自成组。
-/

open Classical

namespace GNW

/-- 在末尾加一对 `m ↔ m+1`。 -/
def Pairing.extendLast {m : ℕ} (P : Pairing m) : Pairing (m + 2) where
  π i := if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
    else if (i : ℕ) = m then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩
  invol i := by
    apply Fin.ext
    by_cases h : (i : ℕ) < m
    · have h2 : ((Fin.castLE (by omega) (P.π ⟨i, h⟩) : Fin (m + 2)) : ℕ) < m := by
        simp only [Fin.coe_castLE]; exact (P.π _).isLt
      simp only [h, dif_pos, h2]
      simp only [Fin.coe_castLE, Fin.eta, P.invol]
    · have hi := i.isLt
      by_cases h' : (i : ℕ) = m
      · simp [h']
      · have e : (i : ℕ) = m + 1 := by omega
        simp [e]

lemma Pairing.extendLast_lt {m : ℕ} (P : Pairing m) (i : Fin m) :
    P.extendLast.π (Fin.castLE (by omega) i) = Fin.castLE (by omega) (P.π i) := by
  apply Fin.ext
  simp [Pairing.extendLast, i.isLt]

lemma Pairing.extendLast_m {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  apply Fin.ext
  simp [Pairing.extendLast]

lemma Pairing.extendLast_m1 {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by
  apply Fin.ext
  simp [Pairing.extendLast]

/-- 2.2 的输入。 -/
structure ExtData (V : Type*) (m : ℕ) where
  D : PDisc V (m + 2)
  Q : List V
  hm : 1 ≤ m
  hQ : D.Γ.IsPathFT Q (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)
  hQω : D.ω ∉ Q
  hQt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Q
  facial : (∀ k < Q.length, D.Γ.faceSeq (D.t ⟨m, by omega⟩) D.ω (k + 2) = Q.reverse.getD k D.ω) ∧
    D.Γ.dartSeq (D.t ⟨m, by omega⟩) D.ω (Q.length + 1) = (D.t ⟨m, by omega⟩, D.ω)

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

/-- 旧图的点：不在 `Q` 上、在避开 `ω` 与 `Q` 的盘图中连到前 `m` 个端点之一的点。 -/
noncomputable def Lset : Finset V :=
  E.D.Γ.verts.filter fun x => x ≠ E.D.ω ∧ x ∉ E.Q ∧
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x

/-- 旧盘的点集。 -/
noncomputable def W : Finset V := insert E.D.ω E.Lset

lemma W_sub : E.W ⊆ E.D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact E.D.ω_mem
  · exact (Finset.mem_filter.1 hx).1

lemma ω_mem_W : E.D.ω ∈ E.W := Finset.mem_insert_self _ _

lemma t_mem_W (i : Fin (m + 2)) : E.D.t i ∈ E.W ↔ (i : ℕ) < m := by
  have hne : E.D.t i ≠ E.D.ω := fun h => E.D.Γ.adj_ne (E.D.t_adj i) h.symm
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd h hne
    · have hQ := (Finset.mem_filter.1 h).2.2.1
      by_contra hlt
      have hi := i.isLt
      rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
      · have : i = ⟨m, by omega⟩ := Fin.ext e
        rw [this] at hQ
        exact hQ (E.hQ.first_mem)
      · have : i = ⟨m + 1, by omega⟩ := Fin.ext e
        rw [this] at hQ
        exact hQ (E.hQ.last_mem)
  · intro h
    refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨E.D.Γ.adj_mem' (E.D.t_adj i), hne,
      E.hQt i h, i, h, Relation.ReflTransGen.refl⟩)

/-- 旧盘。 -/
noncomputable def old : PDisc V m :=
  E.D.sub E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W

/-- `Q` 的第 `k` 点。 -/
def qi (k : ℕ) : V := E.Q.getD k E.D.ω

/-- `Q` 上第 `k` 点的前一点（`k = 0` 时为 `ω`）。 -/
def prev (k : ℕ) : V := if k = 0 then E.D.ω else E.qi (k - 1)

/-- 接边 `(qi k, w)`：`w` 在旧图中。 -/
def AttEdge (k : ℕ) (w : V) : Prop := k < E.Q.length ∧ w ∈ E.Lset ∧ E.D.Γ.adj (E.qi k) w

/-- 同一点处接边的绕序：从 `prev k` 起按旋转数到 `w` 的步数。 -/
noncomputable def aIdx (k : ℕ) (w : V) : ℕ :=
  if h : ∃ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w then Nat.find h else 0

/-- 接边的先后。 -/
def AttLt (k : ℕ) (w : V) (k' : ℕ) (w' : V) : Prop :=
  k < k' ∨ (k = k' ∧ E.aIdx k w < E.aIdx k' w')

/-- 从第 `k0` 点起（含）沿 `Q` 遇到的第一条接边。 -/
def First (k0 k : ℕ) (w : V) : Prop :=
  E.AttEdge k w ∧ k0 ≤ k ∧ ∀ k' w', E.AttEdge k' w' → k0 ≤ k' → ¬ E.AttLt k' w' k w

/-- 最后一条接边。 -/
def Last (k : ℕ) (w : V) : Prop :=
  E.AttEdge k w ∧ ∀ k' w', E.AttEdge k' w' → ¬ E.AttLt k w k' w'

variable {π' : Pairing m} (P' : E.old.Linkage π')

/-- 旧端 `w` 的锚点集。 -/
noncomputable def anchors (w : V) : Finset V :=
  if w ∈ P'.sel then {w} else E.old.Γ.att P'.S w

/-- 同组。 -/
def SameGroup (w w' : V) : Prop :=
  (∃ r, E.anchors P' w = {r} ∧ E.anchors P' w' = {r}) ∨
  (w ∉ P'.sel ∧ w' ∉ P'.sel ∧ 2 ≤ (E.anchors P' w).card ∧
    E.old.Γ.comp P'.S w = E.old.Γ.comp P'.S w')

/-- 有两个锚点的组（旧端在一个有两个附着点的旧遗漏分支中）。 -/
def TwoAnchor (w : V) : Prop := w ∉ P'.sel ∧ 2 ≤ (E.old.Γ.att P'.S w).card

/-- `Q` 的第 `k0` 点严格落在 `w` 所在组的区间内部。 -/
def StrictIn (w : V) (k0 : ℕ) : Prop :=
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k < k0) ∧
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k0 < k)

/-- 可以保留第 `k0` 点：它不严格落在任何两锚点组的区间内部。 -/
def KeepOK (k0 : ℕ) : Prop :=
  ∀ k w, E.AttEdge k w → E.TwoAnchor P' w → ¬ E.StrictIn P' w k0

/-- 可以再控制起点侧外沿（第 `m-1` 段）：旧图连通，第一条接边的旧端已选或其旧遗漏分支只有一个附着点。 -/
def StartOK : Prop :=
  E.D.Γ.ConnOn (E.Lset : Set V) ∧ ∀ k w, E.First 0 k w → ¬ E.TwoAnchor P' w

/-- 可以再控制终点侧外沿（第 `m+1` 段）。 -/
def EndOK : Prop :=
  E.D.Γ.ConnOn (E.Lset : Set V) ∧ ∀ k w, E.Last k w → ¬ E.TwoAnchor P' w

end ExtData

end GNW
