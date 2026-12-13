module

public import GNW.DiscPeel
public import GNW.DiscRotate

@[expose] public section

/-!
# 引理 1 的公共定义与工具（PROOF.md 2.3）

* `Lemma1At V n`：引理 1 对 `n` 个端点的盘成立（同时控制叶区所对的盘边段）。
* `PDisc.inner`：盘图 `Γ - ω`。`S` 含 `ω` 与全部端点时，`Γ` 与 `Γ - ω` 中的分支、附着点相同。
* `PDisc.seg_onFace_inner`：盘边各段上露出的（与端点相连的）点都在 `Γ - ω` 的同一个面上。
-/

open Classical

namespace GNW

/-- 配对由其对合决定。 -/
lemma Pairing.ext' {n : ℕ} {P Q : Pairing n} (h : ∀ i, P.π i = Q.π i) : P = Q := by
  obtain ⟨π, hπ⟩ := P
  obtain ⟨π', hπ'⟩ := Q
  have : π = π' := funext h
  subst this
  rfl

namespace PDisc

variable {V : Type*}

/-- 引理 1 对 `n` 个端点的盘成立。 -/
def Lemma1At (V : Type*) (n : ℕ) : Prop :=
  ∀ (D : PDisc V n) (P : Pairing n), P.NonCrossing → P.leaves.card ≤ 3 → D.Linkage P →
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves

/-- 引理 1 对 `n` 个端点、没有游离分支的盘成立。 -/
def Lemma1AtFree (V : Type*) (n : ℕ) : Prop :=
  ∀ (D : PDisc V n) (P : Pairing n), D.NoFree → P.NonCrossing → P.leaves.card ≤ 3 →
    D.Linkage P → ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves

variable {n : ℕ}

/-- 盘图 `Γ - ω`。 -/
noncomputable def inner (D : PDisc V n) : PGraph V := D.Γ.deleteVerts {D.ω}

lemma mem_inner_verts (D : PDisc V n) {x : V} : x ∈ D.inner.verts ↔ x ∈ D.Γ.verts ∧ x ≠ D.ω := by
  show x ∈ D.Γ.verts \ {D.ω} ↔ _
  rw [Finset.mem_sdiff, Finset.mem_singleton]

lemma inner_inducedIn (D : PDisc V n) : D.inner.InducedIn D.Γ :=
  PGraph.inducedIn_deleteVerts D.Γ {D.ω}

/-- `S` 含 `ω` 与全部端点（`ω` 的全部邻点）时，`Γ` 与 `Γ - ω` 中的分支、附着点相同。 -/
lemma comp_att_inner (D : PDisc V n) {S : Finset V} (hωS : D.ω ∈ S) (ht : ∀ i, D.t i ∈ S)
    (u : V) : D.Γ.comp S u = D.inner.comp S u ∧ D.Γ.att S u = D.inner.att S u := by
  by_cases hu : u ∈ D.inner.verts
  · have hcomp : ∀ w ∈ D.Γ.comp S u, w ∈ D.inner.verts := by
      intro w hw
      rw [D.mem_inner_verts]
      exact ⟨D.Γ.mem_verts_of_mem_comp hw, fun h => D.Γ.not_mem_of_mem_comp hw (h ▸ hωS)⟩
    obtain ⟨h1, h2⟩ := D.inner_inducedIn.comp_att_eq hu hcomp
    refine ⟨h1.symm, ?_⟩
    rw [h2]
    symm
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨-, w, hw, hwp⟩ := (D.Γ.mem_att).1 hp
    rw [D.mem_inner_verts]
    refine ⟨D.Γ.adj_mem' hwp, ?_⟩
    rintro rfl
    obtain ⟨i, hi⟩ := D.t_all w (D.Γ.adj_symm hwp)
    exact D.Γ.not_mem_of_mem_comp hw (hi ▸ ht i)
  · have h1 : u ∉ D.Γ.verts \ S := by
      intro h
      rw [Finset.mem_sdiff] at h
      apply hu
      rw [D.mem_inner_verts]
      exact ⟨h.1, fun e => h.2 (e ▸ hωS)⟩
    have h2 : u ∉ D.inner.verts \ S := fun h => hu (Finset.mem_sdiff.1 h).1
    rw [D.Γ.comp_eq_empty h1, D.Γ.att_eq_empty h1, D.inner.comp_eq_empty h2,
      D.inner.att_eq_empty h2]
    exact ⟨rfl, rfl⟩

/-- 绕 `ω` 走：从 `(t i, ω)` 出发，经被删去的 `ω` 的边，可到每个 `(t (i+d), ω)`。 -/
private lemma merged_around_ω (D : PDisc V n) (SD : D.Γ.SubData) (hK : ∀ v, ¬ SD.K D.ω v)
    (i : Fin n) (d : ℕ) :
    D.Γ.Merged SD (D.t i) D.ω (D.tN (Fin.pos i) (i.val + d)) D.ω := by
  induction d with
  | zero => rw [Nat.add_zero, D.tN_val]; exact PGraph.Merged.base
  | succ d ih =>
    have h1 := PGraph.Merged.step ih
    rw [D.rot_tN] at h1
    rw [← Nat.add_assoc]
    exact PGraph.Merged.cross h1 (hK _)

/-- 盘边各段上露出的点在 `Γ - ω` 的同一个面上：这个面是半边 `(t i, rot (t i) ω)` 所在的面。
条件：`t i` 有 `ω` 以外的邻点；`x` 有 `ω` 以外的邻点，且在 `Γ - ω` 中与 `t i` 相连。 -/
lemma seg_onFace_inner (D : PDisc V n) (i : Fin n) (hi : ∃ w, D.Γ.adj (D.t i) w ∧ w ≠ D.ω)
    {j : Fin n} {x : V} (hx : x ∈ D.seg j) (hxdeg : ∃ w, D.Γ.adj x w ∧ w ≠ D.ω)
    (hconn : D.inner.ReachIn ↑D.inner.verts (D.t i) x) :
    D.inner.adj (D.t i) (D.Γ.rot (D.t i) D.ω) ∧
      D.inner.OnFace (D.t i) (D.Γ.rot (D.t i) D.ω) x := by
  have hn : 0 < n := Fin.pos i
  have hilt := i.isLt
  have hjlt := j.isLt
  let SD : D.Γ.SubData :=
    { W := D.Γ.verts \ {D.ω}
      K := fun u v => D.Γ.adj u v ∧ u ∉ ({D.ω} : Finset V) ∧ v ∉ ({D.ω} : Finset V)
      K_symm := fun ⟨h, hu, hv⟩ => ⟨D.Γ.adj_symm h, hv, hu⟩
      K_adj := fun h => h.1
      K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩
      W_sub := Finset.sdiff_subset }
  have hK : ∀ v, ¬ SD.K D.ω v := fun v h => h.2.1 (Finset.mem_singleton_self _)
  have hti : D.t i ≠ D.ω := (D.Γ.adj_ne (D.t_adj i)).symm
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  have hrω : D.Γ.rot (D.t i) D.ω ≠ D.ω := by
    intro hre
    obtain ⟨w, hw, hwω⟩ := hi
    obtain ⟨k, hk⟩ := D.Γ.rot_orbit h0 hw
    apply hwω
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hre
  have hm1 : D.Γ.Merged SD (D.t i) D.ω (D.t i) (D.Γ.rot (D.t i) D.ω) := by
    have h := merged_around_ω D SD hK i (n - 1)
    have h2 := PGraph.Merged.step h
    rw [D.rot_tN, show i.val + (n - 1) + 1 = i.val + n by omega,
      D.tN_eq_of_mod hn (show (i.val + n) % n = i.val % n by simp), D.tN_val] at h2
    exact PGraph.Merged.step h2
  have hmj : D.Γ.Merged SD (D.t i) D.ω (D.t j) D.ω := by
    have h := merged_around_ω D SD hK i (j.val + n - i.val)
    rwa [show i.val + (j.val + n - i.val) = j.val + n by omega,
      D.tN_eq_of_mod hn (show (j.val + n) % n = j.val % n by simp), D.tN_val] at h
  obtain ⟨hxω, hxf⟩ := hx
  have hj0 : D.Γ.adj (D.t j) D.ω := D.Γ.adj_symm (D.t_adj j)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged SD hj0 hxf
  have hux := PGraph.merged_trans SD hmj hu
  obtain ⟨w, hxw, hwω⟩ := hxdeg
  have hab : SD.K (D.t i) (D.Γ.rot (D.t i) D.ω) :=
    ⟨D.Γ.rot_adj h0, by simpa using hti, by simpa using hrω⟩
  refine ⟨hab, ?_⟩
  exact D.Γ.merged_onFace SD h0 hab hm1 hux
    (Finset.mem_sdiff.2 ⟨D.Γ.adj_mem hxw, by simpa using hxω⟩)
    ⟨w, hxw, by simpa using hxω, by simpa using hwω⟩ hconn

end PDisc

end GNW
