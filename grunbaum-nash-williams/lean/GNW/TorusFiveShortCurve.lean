module

public import GNW.TorusFiveShortSep

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第四块：由逐行的点与握手造闭曲线及其提升

* `FsHs G c z c' z'`：位置 `z` 处的角 `c` 与位置 `z'` 处的角 `c'` 在同一个普覆面里（环面上同面，且
  `z - G (σ c) = z' - G (σ c')`）。
* `fs_curve_of_rows`：逐行给出点（`A` 出半边 `o r`、位置 `z r`、进角 `ci r`、出角 `co r`），按周期
  `m + 1` 重复（位置加 `Yc`），相邻两行出角与进角握手，则有一条 `m + 1` 个顶点、类为 `Yc` 的闭曲线，
  这些点就是它的一个提升。
* `fsExt`、`fsExtZ`：把一个周期内的数据按周期延拓。
* `FsLift.hs`：提升上相邻两点握手。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- 两个普覆角在同一个普覆面里。 -/
def FsHs (M : CMap D) (G : D → ℤ × ℤ) (c : D) (z : ℤ × ℤ) (c' : D) (z' : ℤ × ℤ) : Prop :=
  M.cornerFace c = M.cornerFace c' ∧ z - G (M.σ c) = z' - G (M.σ c')

lemma FsHs.shift {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (w : ℤ × ℤ) : FsHs M G c (z + w) c' (z' + w) :=
  ⟨h.1, by rw [add_sub_right_comm, h.2, add_sub_right_comm]⟩

/-! ## 周期 -/

lemma fs_per_int {α : Type*} (f : ℤ → α) (p : ℤ) (hf : ∀ r, f (r + p) = f r) :
    ∀ q r, f (r + q * p) = f r := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    exact this.symm

lemma fs_per_int_add (f : ℤ → ℤ × ℤ) (p : ℤ) (Y : ℤ × ℤ) (hf : ∀ r, f (r + p) = f r + Y) :
    ∀ q r, f (r + q * p) = f r + q • Y := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih, add_smul, one_smul, add_assoc]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    rw [sub_smul, one_smul]
    have h2 : f (r + (-(q : ℤ) - 1) * p) = f r + -(q : ℤ) • Y - Y := by rw [this]; abel
    rw [h2]; abel

lemma fs_fin_succ_val {m : ℕ} (j : Fin (m + 1)) :
    (((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = (j : ℤ) + 1 ∨
      ((((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = 0 ∧ (j : ℤ) + 1 = (m : ℤ) + 1) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · right
    refine ⟨rfl, ?_⟩
    rw [h, Fin.val_last]
  · left
    simp

/-! ## 由逐行的点造闭曲线 -/

/-- **由逐行的点与握手造闭曲线及其提升。** -/
theorem fs_curve_of_rows (U : τ.TightSetup) (m : ℕ) (Yc : ℤ × ℤ) (r₀ : ℤ)
    (o : ℤ → D) (z : ℤ → ℤ × ℤ) (ci co : ℤ → D)
    (hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r)
    (hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc)
    (hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r)
    (hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r)
    (hmem : ∀ r, o r ∈ U.A) (hrow : ∀ r, U.lev (o r) (z r) = r)
    (hvi : ∀ r, M.vert (ci r) = M.vert (o r)) (hvo : ∀ r, M.vert (co r) = M.vert (o r))
    (hne : ∀ r, ci r ≠ co r)
    (hhs : ∀ r, FsHs M U.G (co r) (z r) (ci (r + 1)) (z (r + 1))) :
    ∃ S : M.VFCurve m, ∃ Λ : U.FsLift S, τ.curveCls S = Yc ∧ (∀ r, Λ.o r = o r) ∧
      (∀ r, Λ.pos r = z r) ∧ (∀ r, S.inC (Λ.idx r) = ci r ∧ S.outC (Λ.idx r) = co r) := by
  have hpi' := fs_per_int ci _ hpi
  have hpc' := fs_per_int co _ hpc
  have hpo' := fs_per_int o _ hpo
  have hpz' := fs_per_int_add z _ Yc hpz
  -- 下一个下标处的进角
  have hnext : ∀ j : Fin (m + 1), ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)) =
      ci (r₀ + (j : ℤ) + 1) := by
    intro j
    rcases fs_fin_succ_val j with h | ⟨h1, h2⟩
    · rw [h, add_assoc]
    · rw [h1, add_zero, add_assoc, h2]
      have := hpi r₀
      exact this.symm
  let S : M.VFCurve m :=
    { inC := fun j => ci (r₀ + (j : ℤ))
      outC := fun j => co (r₀ + (j : ℤ))
      same_vertex := fun j => (M.vert_eq_iff _ _).1 ((hvi _).trans (hvo _).symm)
      ne := fun j => hne _
      same_face := fun j => by
        show M.cornerFace (co (r₀ + (j : ℤ))) = M.cornerFace (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))
        rw [hnext]
        exact (hhs _).1 }
  have hseg : ∀ j : Fin (m + 1), τ.segDisp S j = z (r₀ + (j : ℤ) + 1) - z (r₀ + (j : ℤ)) := by
    intro j
    have e1 : τ.segDisp S j = U.G (M.σ (S.inC (j + 1))) - U.G (M.σ (S.outC j)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen j, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))) - U.G (M.σ (co (r₀ + (j : ℤ)))) = _
    rw [hnext]
    have h := (hhs (r₀ + (j : ℤ))).2
    calc U.G (M.σ (ci (r₀ + (j : ℤ) + 1))) - U.G (M.σ (co (r₀ + (j : ℤ))))
        = (z (r₀ + (j : ℤ)) - U.G (M.σ (co (r₀ + (j : ℤ))))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by abel
      _ = (z (r₀ + (j : ℤ) + 1) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by rw [h]
      _ = _ := by abel
  -- 下标的分解
  have hdec : ∀ r : ℤ, r = r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ) + ((r - r₀) / ((m : ℤ) + 1)) *
      ((m : ℤ) + 1) := by
    intro r
    have := fs_sIdx_decomp m (r - r₀)
    linarith
  let Λ : U.FsLift S :=
    { idx := fun r => sIdx m (r - r₀)
      pos := z
      o := o
      o_mem := hmem
      o_vert := fun r => by
        show M.vert (o r) = M.vert (ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)))
        rw [hvi]
        conv_lhs => rw [hdec r]
        rw [hpo']
      idx_succ := fun r => by
        show sIdx m (r + 1 - r₀) = sIdx m (r - r₀) + 1
        rw [show r + 1 - r₀ = (r - r₀) + 1 by ring, fs_sIdx_succ]
      pos_succ := fun r => by
        show z (r + 1) = z r + τ.segDisp S (sIdx m (r - r₀))
        rw [hseg]
        set q := (r - r₀) / ((m : ℤ) + 1)
        set j := ((sIdx m (r - r₀) : ℕ) : ℤ)
        have e1 : r = r₀ + j + q * ((m : ℤ) + 1) := hdec r
        have e2 : r + 1 = r₀ + j + 1 + q * ((m : ℤ) + 1) := by linarith
        rw [e2, hpz', e1, hpz']
        abel
      row := hrow }
  refine ⟨S, Λ, ?_, fun r => rfl, fun r => rfl, fun r => ⟨?_, ?_⟩⟩
  · rw [show τ.curveCls S = ∑ j, τ.segDisp S j from rfl, Finset.sum_congr rfl fun j _ => hseg j,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => z (r₀ + (k : ℤ) + 1) - z (r₀ + (k : ℤ))) (m + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => z (r₀ + (k : ℤ))) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h2
    rw [h2, add_assoc, hpz r₀]
    abel
  · show ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = ci r
    conv_rhs => rw [hdec r]
    rw [hpi']
  · show co (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = co r
    conv_rhs => rw [hdec r]
    rw [hpc']

/-! ## 周期延拓 -/

/-- 一个周期（`[r₀, r₀ + β)`）内的数据按周期延拓。 -/
def fsExt {α : Type*} (β : ℤ) (r₀ : ℤ) (f : ℤ → α) (r : ℤ) : α := f (r₀ + (r - r₀) % β)

/-- 位置按周期延拓（每过一个周期加 `Yc`）。 -/
def fsExtZ (β : ℤ) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) : ℤ × ℤ :=
  f (r₀ + (r - r₀) % β) + ((r - r₀) / β) • Yc

lemma fsExt_per {α : Type*} {β : ℤ} (r₀ : ℤ) (f : ℤ → α) (r : ℤ) :
    fsExt β r₀ f (r + β) = fsExt β r₀ f r := by
  unfold fsExt
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right]

lemma fsExtZ_per {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) :
    fsExtZ β r₀ Yc f (r + β) = fsExtZ β r₀ Yc f r + Yc := by
  unfold fsExtZ
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hβ.ne', add_smul, one_smul, add_assoc]

lemma fsExt_base {α : Type*} {β : ℤ} {r₀ : ℤ} (f : ℤ → α) {r : ℤ} (h1 : r₀ ≤ r) (h2 : r < r₀ + β) :
    fsExt β r₀ f r = f r := by
  unfold fsExt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1
  ring

lemma fsExtZ_base {β : ℤ} {r₀ : ℤ} (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) {r : ℤ} (h1 : r₀ ≤ r)
    (h2 : r < r₀ + β) : fsExtZ β r₀ Yc f r = f r := by
  unfold fsExtZ
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_smul, add_zero]
  congr 1
  ring

/-- 一个周期内相邻两行握手、末行与下一周期首行握手，则延拓后处处握手。 -/
lemma fsExt_hs {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (G : D → ℤ × ℤ) (z : ℤ → ℤ × ℤ)
    (ci co : ℤ → D)
    (hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β → FsHs M G (co r) (z r) (ci (r + 1)) (z (r + 1)))
    (hwrap : FsHs M G (co (r₀ + β - 1)) (z (r₀ + β - 1)) (ci r₀) (z r₀ + Yc)) (r : ℤ) :
    FsHs M G (fsExt β r₀ co r) (fsExtZ β r₀ Yc z r) (fsExt β r₀ ci (r + 1))
      (fsExtZ β r₀ Yc z (r + 1)) := by
  unfold fsExt fsExtZ
  set j := (r - r₀) % β with hj
  set q := (r - r₀) / β with hq
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hβ.ne'
  have hjβ : j < β := Int.emod_lt_of_pos _ hβ
  have hdec : r - r₀ = j + q * β := by
    have := Int.emod_add_mul_ediv (r - r₀) β
    rw [← hj, ← hq] at this
    linarith [mul_comm β q]
  by_cases hlast : j + 1 < β
  · have e1 : (r + 1 - r₀) % β = j + 1 := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (r + 1 - r₀) / β = q := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_ediv_right _ _ hβ.ne',
        Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show r₀ + (j + 1) = r₀ + j + 1 by ring]
    exact (hbase (r₀ + j) (by omega) (by omega)).shift _
  · have hjl : j = β - 1 := by omega
    have e1 : (r + 1 - r₀) % β = 0 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (r + 1 - r₀) / β = q + 1 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hβ.ne']
    rw [e1, e2, add_zero, hjl, add_smul, one_smul, ← add_assoc,
      show r₀ + (β - 1) = r₀ + β - 1 by ring]
    have := hwrap.shift (q • Yc)
    rw [add_right_comm] at this
    exact this

/-! ## 提升上相邻两点握手、提升的周期 -/

lemma fs_segDisp_eq (U : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
  unfold TorusCoords.segDisp
  rw [← S.pow_segLen i, potential_pow U.hG]
  abel

lemma fs_ofNat_succ (n t : ℕ) : Fin.ofNat (n + 1) (t + 1) = Fin.ofNat (n + 1) t + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.add_mod t 1 (n + 1)

namespace FsLift

variable {U : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} (Λ : U.FsLift S)

/-- 提升上相邻两点：出角与下一点的进角握手。 -/
lemma hs (r : ℤ) :
    FsHs M U.G (S.outC (Λ.idx r)) (Λ.pos r) (S.inC (Λ.idx (r + 1))) (Λ.pos (r + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Λ.idx_succ]; exact S.same_face _
  · rw [Λ.pos_succ, fs_segDisp_eq U S, Λ.idx_succ]
    abel

lemma idx_add (r : ℤ) : ∀ t : ℕ, Λ.idx (r + t) = Λ.idx r + Fin.ofNat (n + 1) t
  | 0 => by
    have e : Fin.ofNat (n + 1) 0 = 0 := Fin.ext (by simp)
    simp [e]
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.idx_succ, idx_add r t, fs_ofNat_succ, add_assoc]

lemma idx_period (r : ℤ) : Λ.idx (r + ((n : ℤ) + 1)) = Λ.idx r := by
  have h := Λ.idx_add r (n + 1)
  have e : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp)
  rw [e, add_zero] at h
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]

lemma pos_add (r : ℤ) : ∀ t : ℕ, Λ.pos (r + t) =
    Λ.pos r + ∑ j ∈ Finset.range t, τ.segDisp S (Λ.idx (r + j))
  | 0 => by simp
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.pos_succ, pos_add r t, Finset.sum_range_succ, add_assoc]

lemma pos_period (r : ℤ) : Λ.pos (r + ((n : ℤ) + 1)) = Λ.pos r + τ.curveCls S := by
  have h := Λ.pos_add r (n + 1)
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]
  congr 1
  show ∑ j ∈ Finset.range (n + 1), τ.segDisp S (Λ.idx (r + j)) = ∑ i, τ.segDisp S i
  rw [Finset.sum_range (fun j => τ.segDisp S (Λ.idx (r + j)))]
  have e : ∀ j : Fin (n + 1), Λ.idx (r + ((j : ℕ) : ℤ)) = Λ.idx r + j := fun j => by
    rw [Λ.idx_add r j]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addLeft (Λ.idx r)) (fun i => τ.segDisp S i)

lemma o_period (r : ℤ) :
    Λ.o (r + ((n : ℤ) + 1)) = Λ.o r := by
  apply U.hA.out_unique (Λ.o_mem _) (Λ.o_mem _)
  rw [Λ.o_vert, Λ.o_vert, Λ.idx_period]

end FsLift

end GNW.CMap.TorusCoords.TightSetup
