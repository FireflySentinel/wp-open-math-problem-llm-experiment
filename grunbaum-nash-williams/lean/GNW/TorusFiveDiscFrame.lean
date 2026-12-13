module

public import GNW.TorusFiveAbstract
public import GNW.PlanarBasic

@[expose] public section

/-!
# 5.5 用的普覆接口与行内位置

`RowGraph` 的间隙 `u` 同时代表它的尾点（顶点 `u` 的出间隙 `u⁺` 就是 `u`，入间隙 `u⁻ = prv u`）。

* `CoverFrame Rg G`：普覆的图结构（`adj u w` 当且仅当 `u ≠ w` 且有弧 `u⁻ → w⁺`）、有限子图的平面性
  （任一连通有限边集给出 `PGraph`）、行内平移 `w₀`（每个间隙向右若干步就是它的 `w₀` 平移）、
  到 `G` 的投影（平移不变、局部是双射）。具体实例在 GNW/TorusFiveDiscConcrete.lean。
* 行内位置 `dist g h`：同一行时 `next ^ dist g h` 把 `g` 送到 `h`。
-/

open Classical

namespace GNW.Five

open GNW

universe u

namespace RowGraph

variable {Rg : RowGraph.{u}}

/-- 前一个间隙。 -/
def prv (Rg : RowGraph.{u}) (g : Rg.X) : Rg.X := Rg.next.symm g

@[simp] lemma next_prv (g : Rg.X) : Rg.next (Rg.prv g) = g := Equiv.apply_symm_apply _ _

@[simp] lemma prv_next (g : Rg.X) : Rg.prv (Rg.next g) = g := Equiv.symm_apply_apply _ _

lemma row_prv (g : Rg.X) : Rg.row (Rg.prv g) = Rg.row g := by
  rw [← Rg.row_next (Rg.prv g), next_prv]

lemma prv_eq_zpow (g : Rg.X) : Rg.prv g = (Rg.next ^ (-1 : ℤ)) g := by
  rw [zpow_neg, zpow_one]; rfl

lemma next_eq_zpow (g : Rg.X) : Rg.next g = (Rg.next ^ (1 : ℤ)) g := by
  rw [zpow_one]

/-! ### 行内位置 -/

lemma zpow_add_apply (a b : ℤ) (g : Rg.X) :
    (Rg.next ^ (a + b)) g = (Rg.next ^ a) ((Rg.next ^ b) g) := by
  rw [zpow_add, Equiv.Perm.mul_apply]

lemma row_zpow' (j : ℤ) (g : Rg.X) : Rg.row ((Rg.next ^ j) g) = Rg.row g := GNW.Five.Rew.row_zpow j g

lemma zpow_inj {g : Rg.X} {a b : ℤ} (h : (Rg.next ^ a) g = (Rg.next ^ b) g) : a = b := by
  by_contra hne
  apply Rg.next_pow_ne g (-b + a) (by omega)
  rw [zpow_add_apply, h, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

lemma zpow_add_shift (k : ℤ) (g : Rg.X) (w : ℤ × ℤ) :
    (Rg.next ^ k) (Rg.add g w) = Rg.add ((Rg.next ^ k) g) w := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact GNW.Five.Rew.pow_shift n g w
  · set x := (Rg.next ^ (-(n : ℤ))) g with hx
    have h1 : (Rg.next ^ (n : ℤ)) x = g := by
      rw [hx, ← zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h2 : (Rg.next ^ (n : ℤ)) (Rg.add x w) = Rg.add g w := by
      rw [zpow_natCast, GNW.Five.Rew.pow_shift, ← zpow_natCast, h1]
    rw [← h2, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- 同一行中 `g` 到 `h` 的位移。 -/
noncomputable def dist (g h : Rg.X) : ℤ :=
  if hh : ∃ k : ℤ, (Rg.next ^ k) g = h then Classical.choose hh else 0

lemma dist_spec {g h : Rg.X} (hr : Rg.row g = Rg.row h) : (Rg.next ^ Rg.dist g h) g = h := by
  have hh := Rg.same_row g h hr
  unfold dist
  rw [dif_pos hh]
  exact Classical.choose_spec hh

lemma dist_eq {g h : Rg.X} {k : ℤ} (hk : (Rg.next ^ k) g = h) : Rg.dist g h = k := by
  have hr : Rg.row g = Rg.row h := by rw [← hk, row_zpow']
  exact zpow_inj ((dist_spec hr).trans hk.symm)

lemma dist_self (g : Rg.X) : Rg.dist g g = 0 := dist_eq (by simp)

lemma dist_zpow (g : Rg.X) (k : ℤ) : Rg.dist g ((Rg.next ^ k) g) = k := dist_eq rfl

lemma dist_next (g : Rg.X) : Rg.dist g (Rg.next g) = 1 := dist_eq (by rw [zpow_one])

lemma dist_prv (g : Rg.X) : Rg.dist g (Rg.prv g) = -1 := dist_eq (by rw [prv_eq_zpow])

lemma dist_add {g h h' : Rg.X} (h1 : Rg.row g = Rg.row h) (h2 : Rg.row h = Rg.row h') :
    Rg.dist g h' = Rg.dist g h + Rg.dist h h' := by
  apply dist_eq
  rw [add_comm, zpow_add_apply, dist_spec h1, dist_spec h2]

lemma dist_antisymm {g h : Rg.X} (hr : Rg.row g = Rg.row h) : Rg.dist h g = -Rg.dist g h := by
  have := dist_add hr hr.symm
  rw [dist_self] at this
  omega

lemma eq_of_dist {g h : Rg.X} (hr : Rg.row g = Rg.row h) (hd : Rg.dist g h = 0) : g = h := by
  rw [← dist_spec hr, hd, zpow_zero, Equiv.Perm.one_apply]

lemma reach_of_dist {g h : Rg.X} (hr : Rg.row g = Rg.row h) (hd : 0 ≤ Rg.dist g h) :
    Rg.Reach g h := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hd
  apply GNW.Five.Rew.reach_of_pow (n := n)
  rw [← zpow_natCast, ← hn, dist_spec hr]

lemma dist_shift {g h : Rg.X} (w : ℤ × ℤ) (hr : Rg.row g = Rg.row h) :
    Rg.dist (Rg.add g w) (Rg.add h w) = Rg.dist g h := by
  apply dist_eq
  rw [zpow_add_shift, dist_spec hr]

end RowGraph

/-- **普覆接口**（见文件说明）。 -/
structure CoverFrame (Rg : RowGraph.{u}) {V0 : Type*} (G : SimpleGraph V0) where
  /-- 普覆中的相邻（顶点用出间隙表示）。 -/
  adj : Rg.X → Rg.X → Prop
  adj_iff : ∀ u w, adj u w ↔ u ≠ w ∧ Rg.arc (Rg.prv u) w
  adj_symm : ∀ u w, adj u w → adj w u
  adj_next : ∀ u, adj u (Rg.next u)
  /-- 连通有限边集给出平面图。 -/
  planar : ∀ (S : Finset Rg.X) (E : Rg.X → Rg.X → Prop), (∀ u w, E u w → adj u w) →
    (∀ u w, E u w → E w u) → (∀ u w, E u w → u ∈ S) →
    (∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen E u w) → (∃ u w, E u w) →
    ∃ Q : PGraph Rg.X, Q.verts = S ∧ ∀ u w, Q.adj u w ↔ E u w
  /-- 行内平移：每个间隙向右若干步就是它的 `w₀` 平移。 -/
  w₀ : ℤ × ℤ
  shift : ∀ g, ∃ L : ℕ, 0 < L ∧ (Rg.next ^ L) g = Rg.add g w₀
  /-- 到 `G` 的投影。 -/
  proj : Rg.X → V0
  proj_add : ∀ g w, proj (Rg.add g w) = proj g
  proj_eq : ∀ g h, proj g = proj h → ∃ w, h = Rg.add g w
  proj_adj : ∀ u w, adj u w → G.Adj (proj u) (proj w)
  lift_adj : ∀ u y, G.Adj (proj u) y → ∃ w, adj u w ∧ proj w = y
  lift_inj : ∀ u w w', adj u w → adj u w' → proj w = proj w' → w = w'
  proj_surj : ∀ y, ∃ u, proj u = y
  /-- 行号在平移下的变化是 `k` 的倍数，且能取到 `k`。 -/
  Acls_dvd : ∀ w, (Rg.k : ℤ) ∣ det Rg.Acls w
  shiftk : ∃ w, det Rg.Acls w = Rg.k

end GNW.Five
