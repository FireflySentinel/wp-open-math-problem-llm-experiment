module

public import GNW.EmbeddingPGraph
public import GNW.DiscBridgeBase
public import GNW.DiscPairing

@[expose] public section

/-!
# CMap 盘 → PGraph 盘

`K.toPDisc : PDisc M.Vertex K.n`：`Γ = M.toPGraph`（`M` 简单、球面），中心与端点不变；
`K.compat_toPDisc : K.Compat K.toPDisc`。旋转条件 `t_rot` 由 `σ^n x0 = x0`（`Bridge.pow_n_x0`）得到。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

namespace Bridge

theorem tDart_inj : Function.Injective K.tDart := fun i j h => t_inj K (by simp [Disc.t, h])

theorem n_pos' : 0 < K.n := by
  rw [← K.deg_ω]
  exact Finset.card_pos.2 ⟨K.x0, by simp⟩

/-- `ω` 处的每个半边都是某个 `tDart i`。 -/
theorem exists_tDart' {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [Disc.ω] using vert_tDart K i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ (tDart_inj K)]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [Disc.ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩

theorem pow_n_x0 : (M.σ ^ K.n) K.x0 = K.x0 := by
  have hv : M.vert ((M.σ ^ K.n) K.x0) = K.ω := by simp [Disc.ω, vert_σ_pow]
  obtain ⟨i, hi⟩ := exists_tDart' K hv
  have hlt := i.isLt
  have h2 : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
    apply (M.σ ^ (i : ℕ)).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact hi.symm
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by simp [Disc.tDart, h0]
    rw [← hi, this]
  · exfalso
    have : K.tDart ⟨K.n - i, by omega⟩ = K.tDart ⟨0, n_pos' K⟩ := by
      simp [Disc.tDart, h2]
    have := congrArg Fin.val (tDart_inj K this)
    simp at this
    omega

theorem pow_mod_x0 (k : ℕ) : (M.σ ^ (k % K.n)) K.x0 = (M.σ ^ k) K.x0 := by
  have h : ∀ m : ℕ, (M.σ ^ (K.n * m)) K.x0 = K.x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_n_x0, ih]
  conv_rhs => rw [← Nat.mod_add_div k K.n, pow_add, Equiv.Perm.mul_apply, h]

/-- 配对由各点的像决定。 -/
theorem pairing_eq {n : ℕ} {P Q : Pairing n} (h : ∀ j, (P.π j : ℕ) = Q.π j) : P = Q := by
  cases P
  cases Q
  congr 1
  funext j
  exact Fin.ext (h j)

end Bridge

/-- 盘所在的地图是简单地图。 -/
theorem isSimple (K : Disc M) : M.IsSimple := ⟨K.noLoop, K.noMulti⟩

/-- 盘的 PGraph 版：`Γ = M.toPGraph`，中心与端点不变。 -/
noncomputable def toPDisc : PDisc M.Vertex K.n where
  Γ := M.toPGraph K.isSimple K.sphere
  ω := K.ω
  t := K.t
  ω_mem := Finset.mem_univ _
  t_adj i := show M.Adj K.ω (K.t i) from ⟨K.tDart i, Bridge.vert_tDart K i, rfl⟩
  t_all v h := by
    obtain ⟨d, hd, rfl⟩ := (show M.Adj K.ω v from h)
    obtain ⟨i, rfl⟩ := Bridge.exists_tDart' K hd
    exact ⟨i, rfl⟩
  t_inj := Bridge.t_inj K
  t_rot i := by
    show M.pRot K.ω (M.head (K.tDart i)) = K.t (finRotate K.n i)
    have h := K.isSimple.pRot_dart (K.tDart i)
    rw [Bridge.vert_tDart] at h
    rw [h]
    simp only [Disc.t, Disc.tDart]
    rw [Pairing.val_finRotate, Bridge.pow_mod_x0, pow_succ', Equiv.Perm.mul_apply]

theorem compat_toPDisc : K.Compat K.toPDisc :=
  ⟨fun _ _ => Iff.rfl, fun _ => Finset.mem_univ _, rfl, fun _ => rfl⟩

end Disc

end GNW
