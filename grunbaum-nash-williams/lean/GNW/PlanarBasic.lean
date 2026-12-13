module

public import Mathlib

@[expose] public section

/-!
# 平面图：固定顶点类型上的旋转系统与 Jordan 性质

平面部分（Tutte 路、Thomas–Yu 引理、Tutte 定理）以及盘内的接线都在这里的 \`GNW.PGraph V\` 上做。
所有图都在同一个顶点类型 \`V\` 上，删点、删边、在面内加边都只改数据，不换类型，
所以子图之间的路径直接搬用。

* \`verts\`：顶点集（有限）；
* \`adj\`：相邻（简单图：对称、无环；边的端点在 \`verts\` 中）；
* \`rot v u\`：绕 \`v\` 在邻点 \`u\` 之后的下一个邻点；\`rot v\` 在 \`v\` 的邻点上是单个轮换；
* 面置换：半边 \`(u, v)\` 的后继是 \`(v, rot v u)\`（与 \`CMap\` 的 \`φ = σ * α\` 同向），面是它的轨道；
* \`jordan\`：每个偶度边集 \`E\` 都有两侧函数 \`s\`：在每个面上取常值，且穿过半边 \`(u,v)\` 时
  \`s\` 改变当且仅当这条边在 \`E\` 中。对连通地图，这等价于 Euler 示性数为 2
  （面边界张成整个圈空间）。这一性质在删边、删点、面内加边下都直接保持。
-/

open Classical

namespace GNW

/-- 平面图（见文件说明）。 -/
structure PGraph (V : Type*) where
  /-- 顶点集。 -/
  verts : Finset V
  /-- 相邻关系。 -/
  adj : V → V → Prop
  adj_symm : ∀ {u v}, adj u v → adj v u
  adj_irrefl : ∀ v, ¬ adj v v
  adj_mem : ∀ {u v}, adj u v → u ∈ verts
  /-- 旋转：绕 \`v\` 在邻点 \`u\` 之后的邻点。 -/
  rot : V → V → V
  rot_adj : ∀ {v u}, adj v u → adj v (rot v u)
  rot_inj : ∀ {v u w}, adj v u → adj v w → rot v u = rot v w → u = w
  rot_orbit : ∀ {v u w}, adj v u → adj v w → ∃ n, (rot v)^[n] u = w
  /-- Jordan 性质：每个偶度边集都有在面上取常值、恰在该边集处翻转的两侧函数。 -/
  jordan : ∀ E : V → V → Prop, (∀ {u v}, E u v → E v u) → (∀ {u v}, E u v → adj u v) →
    (∀ v, Even (verts.filter (fun u => E v u)).card) →
    ∃ s : V → V → Bool, (∀ {u v}, adj u v → s v (rot v u) = s u v) ∧
      (∀ {u v}, adj u v → (s u v ≠ s v u ↔ E u v))

/-- 顶点表 \`l\` 经过边 \`ab\`（作为相邻的两项）。 -/
def UsesEdge {V : Type*} (l : List V) (a b : V) : Prop := [a, b] <:+: l ∨ [b, a] <:+: l

/-- 圈（顶点表，首尾相接）经过边 \`ab\`：作为相邻两项，或是首尾那条闭合边。 -/
def CycleUsesEdge {V : Type*} (l : List V) (a b : V) : Prop :=
  UsesEdge l a b ∨ (l.head? = some a ∧ l.getLast? = some b) ∨ (l.head? = some b ∧ l.getLast? = some a)

namespace PGraph

variable {V : Type*} (P : PGraph V)

lemma adj_mem' {u v : V} (h : P.adj u v) : v ∈ P.verts := P.adj_mem (P.adj_symm h)

lemma adj_ne {u v : V} (h : P.adj u v) : u ≠ v := fun e => P.adj_irrefl u (e ▸ h)

lemma rot_iterate_adj {v u : V} (h : P.adj v u) (n : ℕ) : P.adj v ((P.rot v)^[n] u) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.rot_adj ih

/-- 在 \`v\` 处，邻点 \`u\` 绕一圈回到自身。 -/
lemma rot_period {v u : V} (h : P.adj v u) : ∃ n, 0 < n ∧ (P.rot v)^[n] u = u := by
  obtain ⟨m, hm⟩ := P.rot_orbit (P.rot_adj h) h
  exact ⟨m + 1, Nat.succ_pos _, by rw [Function.iterate_succ_apply]; exact hm⟩

lemma rot_iterate_inj {v u w : V} (hu : P.adj v u) (hw : P.adj v w) (n : ℕ)
    (h : (P.rot v)^[n] u = (P.rot v)^[n] w) : u = w := by
  induction n generalizing u w with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact P.rot_inj hu hw (ih (P.rot_adj hu) (P.rot_adj hw) h)

/-! ## 路、分支、附着点、Tutte 集 -/

/-- 在顶点集 \`A\` 内相邻。 -/
def adjIn (A : Set V) (a b : V) : Prop := P.adj a b ∧ a ∈ A ∧ b ∈ A

/-- 在 \`A\` 内可达。 -/
def ReachIn (A : Set V) : V → V → Prop := Relation.ReflTransGen (P.adjIn A)

/-- \`G - S\` 中 \`u\` 所在分支的顶点集。 -/
noncomputable def comp (S : Finset V) (u : V) : Finset V :=
  (P.verts \ S).filter (fun w => P.ReachIn (↑(P.verts \ S)) u w)

/-- \`G - S\` 中 \`u\` 所在分支在 \`S\` 上的附着点（该分支在 \`S\` 中的邻点）。 -/
noncomputable def att (S : Finset V) (u : V) : Finset V :=
  S.filter (fun p => ∃ w ∈ P.comp S u, P.adj w p)

/-- Tutte 集：\`G - S\` 的每个分支至多 3 个附着点。 -/
def IsTutte (S : Finset V) : Prop := ∀ u ∈ P.verts \ S, (P.att S u).card ≤ 3

/-- \`S\` 控制顶点集 \`X\`：含 \`X\` 中某点的 \`G - S\` 分支至多 2 个附着点。 -/
def Controls (S : Finset V) (X : Set V) : Prop :=
  ∀ u ∈ P.verts \ S, (∃ w ∈ P.comp S u, w ∈ X) → (P.att S u).card ≤ 2

/-- 简单路：非空顶点表，相邻两项相邻，无重复，点都在图中。 -/
def IsPath (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain P.adj ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ P.verts

/-- 从 \`x\` 到 \`y\` 的简单路。 -/
def IsPathFT (l : List V) (x y : V) : Prop :=
  P.IsPath l ∧ l.head? = some x ∧ l.getLast? = some y

/-- 圈：首尾相邻的简单路，至少三点。 -/
def IsCycle (l : List V) : Prop :=
  P.IsPath l ∧ 3 ≤ l.length ∧ ∃ a b, l.head? = some a ∧ l.getLast? = some b ∧ P.adj b a

/-! ## 面 -/

/-- 从半边 \`(u, v)\` 出发沿面置换走 \`n\` 步得到的半边。 -/
def dartSeq (u v : V) : ℕ → V × V
  | 0 => (u, v)
  | n + 1 => ((dartSeq u v n).2, P.rot (dartSeq u v n).2 (dartSeq u v n).1)

/-- 半边 \`(u, v)\` 所在面的边界游走上的第 \`n\` 个顶点（第 0 个是 \`u\`，第 1 个是 \`v\`）。 -/
def faceSeq (u v : V) (n : ℕ) : V := (P.dartSeq u v n).1

/-- 顶点 \`x\` 在半边 \`(u, v)\` 所在的面上。 -/
def OnFace (u v x : V) : Prop := ∃ n, P.faceSeq u v n = x

/-- 半边 \`(a, b)\` 在半边 \`(u, v)\` 所在的面上（同一面置换轨道）。 -/
def DartOnFace (u v a b : V) : Prop := ∃ n, P.dartSeq u v n = (a, b)

/-! ## 子图 -/

/-- 子图的数据：保留的顶点集 \`W\` 与保留的边 \`K\`。 -/
structure SubData where
  W : Finset V
  K : V → V → Prop
  K_symm : ∀ {u v}, K u v → K v u
  K_adj : ∀ {u v}, K u v → P.adj u v
  K_mem : ∀ {u v}, K u v → u ∈ W
  W_sub : W ⊆ P.verts

/-- 子图上诱导的旋转：沿原旋转跳到下一个保留的邻点。 -/
noncomputable def subRot (K : V → V → Prop) (v u : V) : V :=
  if h : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) then (P.rot v)^[Nat.find h] u else u

section subRot

variable {P} {K : V → V → Prop} (hK : ∀ {u v}, K u v → P.adj u v)
include hK

lemma subRot_exists {v u : V} (h : K v u) : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := by
  obtain ⟨n, hn, hnu⟩ := P.rot_period (hK h)
  exact ⟨n, hn, by rwa [hnu]⟩

lemma subRot_eq {v u : V} (h : K v u) :
    P.subRot K v u = (P.rot v)^[Nat.find (subRot_exists hK h)] u := by
  unfold subRot; rw [dif_pos (subRot_exists hK h)]

lemma subRot_K {v u : V} (h : K v u) : K v (P.subRot K v u) := by
  rw [subRot_eq hK h]; exact (Nat.find_spec (subRot_exists hK h)).2

lemma subRot_inj {v u w : V} (hu : K v u) (hw : K v w) (h : P.subRot K v u = P.subRot K v w) :
    u = w := by
  rw [subRot_eq hK hu, subRot_eq hK hw] at h
  set a := Nat.find (subRot_exists hK hu) with ha
  set b := Nat.find (subRot_exists hK hw) with hb
  have ha0 : 0 < a := (Nat.find_spec (subRot_exists hK hu)).1
  have hb0 : 0 < b := (Nat.find_spec (subRot_exists hK hw)).1
  -- 一般情形：\`a ≤ b\`
  have key : ∀ {u w : V} (hu : K v u) (hw : K v w) (a b : ℕ), 0 < a →
      (∀ m, m < b → ¬ (0 < m ∧ K v ((P.rot v)^[m] w))) → a ≤ b →
      (P.rot v)^[a] u = (P.rot v)^[b] w → u = w := by
    intro u w hu hw a b ha0 hbmin hab h
    have h' : (P.rot v)^[a] u = (P.rot v)^[a] ((P.rot v)^[b - a] w) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab]; exact h
    have hu' := P.rot_iterate_inj (hK hu) (P.rot_iterate_adj (hK hw) _) a h'
    by_cases hba : b - a = 0
    · rw [hba] at hu'; simpa using hu'
    · exfalso
      exact hbmin (b - a) (by omega) ⟨by omega, hu' ▸ hu⟩
  rcases le_total a b with hab | hab
  · exact key hu hw a b ha0 (fun m hm => Nat.find_min (subRot_exists hK hw) hm) hab h
  · exact (key hw hu b a hb0 (fun m hm => Nat.find_min (subRot_exists hK hu) hm) hab h.symm).symm

lemma subRot_orbit {v u w : V} (hu : K v u) (hw : K v w) :
    ∃ n, (P.subRot K v)^[n] u = w := by
  obtain ⟨m, hm⟩ := P.rot_orbit (hK hu) (hK hw)
  induction m using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact ⟨0, by simpa [h0] using hm⟩
    · have hk : Nat.find (subRot_exists hK hu) ≤ m :=
        Nat.find_min' (subRot_exists hK hu) ⟨hpos, hm ▸ hw⟩
      have hk0 : 0 < Nat.find (subRot_exists hK hu) := (Nat.find_spec (subRot_exists hK hu)).1
      have h2 : (P.rot v)^[m - Nat.find (subRot_exists hK hu)] (P.subRot K v u) = w := by
        rw [subRot_eq hK hu, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]; exact hm
      obtain ⟨n, hn⟩ := ih _ (by omega) (subRot_K hK hu) h2
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

/-- 两侧函数沿诱导旋转仍在面上取常值（跳过的边都不在 \`E\` 中）。 -/
lemma subRot_side (E : V → V → Prop) (hE : ∀ {u v}, E u v → K u v) (s : V → V → Bool)
    (hface : ∀ {u v}, P.adj u v → s v (P.rot v u) = s u v)
    (hflip : ∀ {u v}, P.adj u v → (s u v ≠ s v u ↔ E u v)) {u v : V} (huv : K u v)
    (hvu : K v u) : s v (P.subRot K v u) = s u v := by
  rw [subRot_eq hK hvu]
  have key : ∀ j, 0 < j → j ≤ Nat.find (subRot_exists hK hvu) →
      s v ((P.rot v)^[j] u) = s u v := by
    intro j hj0 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simpa using hface (hK huv)
      · have hjlt : j < Nat.find (subRot_exists hK hvu) := by omega
        have hnot := Nat.find_min (subRot_exists hK hvu) hjlt
        have hw : P.adj v ((P.rot v)^[j] u) := P.rot_iterate_adj (hK hvu) j
        have hnE : ¬ E v ((P.rot v)^[j] u) := fun he => hnot ⟨hpos, hE he⟩
        have hsym : s v ((P.rot v)^[j] u) = s ((P.rot v)^[j] u) v := by
          by_contra hne; exact hnE ((hflip hw).1 hne)
        rw [Function.iterate_succ_apply', hface (P.adj_symm hw), ← hsym]
        exact ih hpos (by omega)
  exact key _ (Nat.find_spec (subRot_exists hK hvu)).1 le_rfl

end subRot

/-- 子图：保留 \`D.W\` 中的顶点与 \`D.K\` 中的边，旋转为诱导旋转。 -/
noncomputable def restrict (D : P.SubData) : PGraph V where
  verts := D.W
  adj := D.K
  adj_symm := D.K_symm
  adj_irrefl v h := P.adj_irrefl v (D.K_adj h)
  adj_mem := D.K_mem
  rot := P.subRot D.K
  rot_adj := fun h => subRot_K D.K_adj h
  rot_inj := fun hu hw h => subRot_inj D.K_adj hu hw h
  rot_orbit := fun hu hw => subRot_orbit D.K_adj hu hw
  jordan := by
    intro E hEs hEK hEv
    have hEadj : ∀ {u v}, E u v → P.adj u v := fun h => D.K_adj (hEK h)
    have hev : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
      intro v
      have : P.verts.filter (fun u => E v u) = D.W.filter (fun u => E v u) := by
        ext u; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨-, h⟩; exact ⟨D.K_mem (D.K_symm (hEK h)), h⟩
        · rintro ⟨-, h⟩; exact ⟨P.adj_mem' (hEadj h), h⟩
      rw [this]; exact hEv v
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hev
    exact ⟨s, fun h => subRot_side D.K_adj E hEK s hface hflip h (D.K_symm h),
      fun h => hflip (D.K_adj h)⟩

@[simp] lemma restrict_verts (D : P.SubData) : (P.restrict D).verts = D.W := rfl
@[simp] lemma restrict_adj (D : P.SubData) : (P.restrict D).adj = D.K := rfl
@[simp] lemma restrict_rot (D : P.SubData) : (P.restrict D).rot = P.subRot D.K := rfl

/-- 删去顶点集 \`Z\`。 -/
noncomputable def deleteVerts (Z : Finset V) : PGraph V := P.restrict
  { W := P.verts \ Z
    K := fun u v => P.adj u v ∧ u ∉ Z ∧ v ∉ Z
    K_symm := fun ⟨h, hu, hv⟩ => ⟨P.adj_symm h, hv, hu⟩
    K_adj := fun h => h.1
    K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨P.adj_mem h, hu⟩
    W_sub := Finset.sdiff_subset }

/-- 删去边 \`ab\`。 -/
noncomputable def deleteEdge (a b : V) : PGraph V := P.restrict
  { W := P.verts
    K := fun u v => P.adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
    K_symm := fun ⟨h, hn⟩ => ⟨P.adj_symm h, fun h' => hn (by tauto)⟩
    K_adj := fun h => h.1
    K_mem := fun h => P.adj_mem h.1
    W_sub := subset_rfl }

/-! ## 镜像（反转定向） -/

/-- 旋转的逆：绕 \`v\` 在邻点 \`u\` 之前的邻点。 -/
noncomputable def rotInv (v u : V) : V :=
  if h : ∃ w, P.adj v w ∧ P.rot v w = u then Classical.choose h else u

lemma rotInv_spec {v u : V} (h : P.adj v u) : P.adj v (P.rotInv v u) ∧ P.rot v (P.rotInv v u) = u := by
  have hex : ∃ w, P.adj v w ∧ P.rot v w = u := by
    obtain ⟨n, hn, hnu⟩ := P.rot_period h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨(P.rot v)^[m] u, P.rot_iterate_adj h m, by rw [← Function.iterate_succ_apply' (P.rot v) m u]; exact hnu⟩
  unfold rotInv; rw [dif_pos hex]; exact Classical.choose_spec hex

lemma rot_rotInv {v u : V} (h : P.adj v u) : P.rot v (P.rotInv v u) = u := (P.rotInv_spec h).2

lemma rotInv_rot {v u : V} (h : P.adj v u) : P.rotInv v (P.rot v u) = u :=
  P.rot_inj (P.rotInv_spec (P.rot_adj h)).1 h (P.rot_rotInv (P.rot_adj h))

lemma rotInv_adj {v u : V} (h : P.adj v u) : P.adj v (P.rotInv v u) := (P.rotInv_spec h).1

/-! ## 连通性与面圈 -/

/-- 连通：任两顶点在图中可达。 -/
def Connected : Prop := ∀ u ∈ P.verts, ∀ v ∈ P.verts, P.ReachIn ↑P.verts u v

/-- 2 连通：至少 3 点、连通，且删去任一点后仍连通。 -/
def TwoConnected : Prop :=
  3 ≤ P.verts.card ∧ P.Connected ∧ ∀ z ∈ P.verts, (P.deleteVerts {z}).Connected

/-- 半边 \`(u, v)\` 所在的面是长 \`n\` 的圈：走 \`n\` 步回到 \`(u, v)\`，且这 \`n\` 个顶点两两不同。 -/
def IsFaceCycle (u v : V) (n : ℕ) : Prop :=
  P.adj u v ∧ 3 ≤ n ∧ P.dartSeq u v n = (u, v) ∧
    ∀ i j, i < n → j < n → P.faceSeq u v i = P.faceSeq u v j → i = j

/-- 面游走第 \`i\` 到 \`j\` 项一段的顶点集。 -/
def faceSeg (u0 v0 : V) (i j : ℕ) : Set V := {w | ∃ t, i ≤ t ∧ t ≤ j ∧ P.faceSeq u0 v0 t = w}

/-- 面游走的第 \`i\` 到 \`j\` 项两两不同（这一段是一条路）。 -/
def SegInj (u0 v0 : V) (i j : ℕ) : Prop :=
  ∀ s t, i ≤ s → s ≤ j → i ≤ t → t ≤ j → P.faceSeq u0 v0 s = P.faceSeq u0 v0 t → s = t

end PGraph

end GNW
