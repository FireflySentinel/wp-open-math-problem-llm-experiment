module

public import GNW.DiscExtend
public import GNW.DiscOuterCore

@[expose] public section

/-!
# 叶区的简单外边界路（PROOF.md 2.3、2.4 中“取简单外边界路，暂取下外侧悬挂部分”）

叶 `(m, m+1)` 有见证路 `Wp`（从 `t m` 到 `t (m+1)`）。取第 `m` 段盘边一侧的简单外边界路 `Q`，
外侧只在一点接到 `Q` 上的悬挂部分记为 `Pd`。去掉 `Pd` 后 `Q` 朝第 `m` 段一侧为空（得到 `ExtData`）。
`Q` 与 `Pd` 都在 `Wp` 朝第 `m` 段的一侧（或在 `Wp` 上），所以与其他见证路不交。

构造在 `GNW.DiscOuterCore`（`OuterP.outerCore`）：在 `Wp` 朝第 `m` 段一侧（含 `Wp`）的
`t m`–`t (m+1)` 路中取朝该段一侧严格内部最小者。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 盘中没有游离分支：每个盘点都在避开 `ω` 的盘图中连到某个端点。 -/
def NoFree {n : ℕ} (D : PDisc V n) : Prop :=
  ∀ x ∈ D.Γ.verts, x ≠ D.ω → ∃ i, D.ReachOff ∅ (D.t i) x

private lemma finRotate_m {m : ℕ} : finRotate (m + 2) ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  rw [Ne, Fin.ext_iff]
  simp

/-- **简单外边界路**。 -/
theorem outerPath {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) {Wp : List V}
    (hW : D.Γ.IsPathFT Wp (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)) (hWω : D.ω ∉ Wp)
    (hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Wp) :
    ∃ (Pd : Finset V) (E : ExtData V m),
      -- 去掉悬挂部分后的盘
      E.D.Γ = D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) ∧
      E.D.ω = D.ω ∧ E.D.t = D.t ∧
      -- 悬挂部分：盘点，不是端点，不在 `Q` 上；每个悬挂分支只在一个根接到 `Q`
      (∀ x ∈ Pd, x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ∉ E.Q) ∧
      (∀ i, D.t i ∉ Pd) ∧
      (∀ x ∈ Pd, ∃ r ∈ E.Q, ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
        y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = r) ∧
      -- `Q` 与 `Pd` 在 `Wp` 朝第 `m` 段的一侧
      (∀ x, (x ∈ E.Q ∨ x ∈ Pd) → x ∈ Wp ∨
        ∀ i : Fin (m + 2), (i : ℕ) < m → ¬ D.ReachOff {z | z ∈ Wp} (D.t i) x) ∧
      -- 第 `m` 段上露出的点恰是 `Q` 与露出的悬挂点
      (∀ x ∈ E.Q, x ∈ D.seg ⟨m, by omega⟩) ∧
      (∀ x ∈ D.seg ⟨m, by omega⟩, x ∈ E.Q ∨ x ∈ Pd) := by
  set a := D.t ⟨m, by omega⟩ with ha_def
  set b := D.t ⟨m + 1, by omega⟩ with hb_def
  have hωa : D.Γ.adj D.ω a := D.t_adj _
  have hωb : D.Γ.adj D.ω b := D.t_adj _
  have hab : a ≠ b := fun h => by
    have := D.t_inj h
    simp [Fin.ext_iff] at this
  have hrot : D.Γ.rot D.ω a = b := by
    rw [ha_def, D.t_rot, finRotate_m]
  have hfree' : OuterP.Free D.Γ D.ω := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hfree x hx hxω
    refine ⟨D.t i, D.t_adj i, D.Γ.reachIn_mono ?_ hi⟩
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    exact ⟨hz.1, hz.2.1⟩
  -- 端点的刻画
  have hterm : ∀ w, D.Γ.adj D.ω w → w ≠ a → w ≠ b → ∃ i : Fin (m + 2), (i : ℕ) < m ∧ D.t i = w := by
    intro w hw hwa hwb
    obtain ⟨i, rfl⟩ := D.t_all w hw
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    have hi2 := i.isLt
    rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · exact hwa (by rw [ha_def]; congr 1; exact Fin.ext e)
    · exact hwb (by rw [hb_def]; congr 1; exact Fin.ext e)
  have hWt' : ∀ w, D.Γ.adj D.ω w → w ≠ a → w ≠ b → w ∉ Wp := by
    intro w hw hwa hwb
    obtain ⟨i, hi, rfl⟩ := hterm w hw hwa hwb
    exact hWt i hi
  obtain ⟨Q, Pd, hQ, hQω, hside, hPd, hPdt, hroot, hQface, hface, hfac1, hfac2⟩ :=
    OuterP.outerCore hfree' hrot hωa hωb hab hW hWω hWt'
  have hta : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ≠ a := by
    intro i hi h
    have := D.t_inj h
    rw [Fin.ext_iff] at this
    simp at this
    omega
  have htb : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ≠ b := by
    intro i hi h
    have := D.t_inj h
    rw [Fin.ext_iff] at this
    simp at this
    omega
  have hωPd : D.ω ∉ Pd := fun h => (hPd _ h).2.1 rfl
  have htPd : ∀ i, D.t i ∉ Pd := fun i => hPdt _ (D.t_adj i)
  let D' : PDisc V (m + 2) :=
    { Γ := D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)
      ω := D.ω
      t := D.t
      ω_mem := Finset.mem_sdiff.2 ⟨D.ω_mem, hωPd⟩
      t_adj := fun i => ⟨D.t_adj i, Finset.mem_sdiff.2 ⟨D.ω_mem, hωPd⟩,
        Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' (D.t_adj i), htPd i⟩⟩
      t_all := fun v h => D.t_all v h.1
      t_inj := D.t_inj
      t_rot := fun i => by
        show D.Γ.subRot (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset).K D.ω (D.t i) = _
        rw [OuterP.subRot_eq_rot D.Γ _ (by
          rw [D.t_rot]
          exact ⟨D.t_adj _, Finset.mem_sdiff.2 ⟨D.ω_mem, hωPd⟩,
            Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' (D.t_adj _), htPd _⟩⟩)]
        exact D.t_rot i }
  have hQD' : D'.Γ.IsPathFT Q (D'.t ⟨m, by omega⟩) (D'.t ⟨m + 1, by omega⟩) := by
    have hp : (D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)).IsPath Q := by
      rw [PGraph.restrict_isPath_iff]
      refine ⟨hQ.1, fun x hx => ?_, fun u v huv => ?_⟩
      · exact Finset.mem_sdiff.2 ⟨hQ.mem_verts hx, fun h => (hPd _ h).2.2 hx⟩
      · have hu : u ∈ Q := huv.subset (by simp)
        have hv : v ∈ Q := huv.subset (by simp)
        exact ⟨hQ.isPath.adj_of_usesEdge (Or.inl huv),
          Finset.mem_sdiff.2 ⟨hQ.mem_verts hu, fun h => (hPd _ h).2.2 hu⟩,
          Finset.mem_sdiff.2 ⟨hQ.mem_verts hv, fun h => (hPd _ h).2.2 hv⟩⟩
    exact ⟨hp, hQ.2.1, hQ.2.2⟩
  have hQt : ∀ i : Fin (m + 2), (i : ℕ) < m → D'.t i ∉ Q := by
    intro i hi hiQ
    rcases hside _ (Or.inl hiQ) with h | h
    · exact hWt i hi h
    · exact h (D.t i) (D.t_adj i) (hta i hi) (htb i hi) (Relation.ReflTransGen.refl)
  let E : ExtData V m :=
    { D := D', Q := Q, hm := hm, hQ := hQD', hQω := hQω, hQt := hQt
      facial := ⟨hfac1, hfac2⟩ }
  refine ⟨Pd, E, rfl, rfl, rfl, hPd, htPd, hroot, ?_, ?_, ?_⟩
  · intro x hx
    rcases hside x hx with h | h
    · exact Or.inl h
    · exact Or.inr fun i hi => h (D.t i) (D.t_adj i) (hta i hi) (htb i hi)
  · intro x hx
    exact ⟨fun h => hQω (h ▸ hx), hQface x hx⟩
  · intro x hx
    exact hface x hx.2 hx.1

end PDisc

end GNW
