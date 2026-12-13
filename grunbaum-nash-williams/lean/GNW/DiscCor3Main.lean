module

public import GNW.DiscCor3Arith
public import GNW.DiscCor3Skip

@[expose] public section

/-!
# 推论 3 的证明（PROOF.md 2.4）

无略过点的强形式 `Cor3S V K`：`K` 对平行列中第 `s` 到第 `e` 对改成折返，两套见证在段外相同，
则新配对有 Tutte 接线，控制最外段（第 `2K-1` 段，`q_1, p_1` 之间）与最内段（第 `K-1` 段，`p_K, q_K` 之间），
且二者没有共同露出的遗漏分支。对 `K` 归纳：

* `s = 1`、`e = K`：引理 2（`lemma2_aux`、`noCommon`）。
* `s ≥ 2`：旋转一位使最外一对 `q_1, p_1` 落在末尾，取简单外边界路（`outerPath'`），两套见证都限制到旧盘，
  对旧盘归纳，用 2.2 加回（`ExtData.extend`），最内段由 `ctrl_far` 与 `sep_of_noCommon` 保持，接回悬挂部分
  （`OuterSpec.lift`），新的最外段与最内段被加回的路隔开（`noCommon_of_path`），再旋转回来。
* `s = 1`、`e < K`：旋转 `K` 位内外对调，化为上一种情形。

最后处理两头的略过点（`skip_restrict`、`skip_lift`）与游离分支（`reduceFree`）。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

/-- 无略过点的强形式。 -/
def Cor3S (V : Type*) (K : ℕ) : Prop :=
  ∀ (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (D : PDisc V (2 * K)), D.NoFree →
    ∀ (Lp : D.Linkage (Pairing.direct K)) (Lf : D.Linkage (sfold K s e hs hse heK)),
      (∀ j : Fin (2 * K), ¬ InBlock K 0 s e j → Lp.path j = Lf.path j) →
      ∃ L : D.Linkage (sfold K s e hs hse heK), L.IsTutte ∧
        L.Ctrl ⟨2 * K - 1, by omega⟩ ∧ L.Ctrl ⟨K - 1, by omega⟩ ∧
        NoCommon L ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩

lemma noCommon_comm {n : ℕ} {D : PDisc V n} {P : Pairing n} {L : D.Linkage P} {a b : Fin n}
    (h : NoCommon L a b) : NoCommon L b a :=
  fun u hu h1 h2 => h u hu h2 h1

/-- 引理 2 作底：`s = 1`、`e = K`。 -/
theorem cor3S_full (K : ℕ) (hK : 2 ≤ K) (D : PDisc V (2 * K))
    (Lp : D.Linkage (Pairing.direct K)) (Lf : D.Linkage (sfold K 1 K le_rfl (by omega) le_rfl)) :
    ∃ L : D.Linkage (sfold K 1 K le_rfl (by omega) le_rfl), L.IsTutte ∧
      L.Ctrl ⟨2 * K - 1, by omega⟩ ∧ L.Ctrl ⟨K - 1, by omega⟩ ∧
      NoCommon L ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  let Lf' : D.Linkage (Pairing.fold (j + 2) (by omega)) :=
    Lf.congrP (fun i => (sfold_full_π (j + 2) hK i).symm)
  obtain ⟨L, hT, hC1, hC2⟩ := lemma2_aux j D Lp Lf'
  have hNC : NoCommon L ⟨2 * (j + 2) - 1, by omega⟩ ⟨j + 2 - 1, by omega⟩ :=
    noCommon (by omega) D Lp L hT
  have h' : ∀ i, (sfold (j + 2) 1 (j + 2) le_rfl (by omega) le_rfl).π i =
      (Pairing.fold (j + 2) (by omega)).π i := fun i => sfold_full_π (j + 2) hK i
  refine ⟨L.congrP h', (L.congrP_isTutte h').2 hT, (L.congrP_ctrl h' _).2 hC1,
    (L.congrP_ctrl h' _).2 hC2, (L.congrP_noCommon h' _ _).2 hNC⟩

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

/-- 旋转后第 `i` 个端点的下标值。 -/
lemma c3_rot_val {n : ℕ} (k : Fin n) (i : Fin n) :
    (((finRotate n ^ (k : ℕ)) i : Fin n) : ℕ) = ((i : ℕ) + k) % n :=
  Pairing.val_rot _ i

lemma c3_rot_symm_eq {n : ℕ} (k : Fin n) {x y : Fin n} (h : ((y : ℕ) + k) % n = x) :
    (finRotate n ^ (k : ℕ)).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [c3_rot_val]; exact h.symm

/-- 剥最外一对：`s ≥ 2`。 -/
theorem cor3S_outer (K' : ℕ) (ih : Cor3S V K') (s e : ℕ) (hs : 2 ≤ s) (hse : s < e)
    (heK : e ≤ K' + 1) (D : PDisc V (2 * (K' + 1))) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.direct (K' + 1)))
    (Lf : D.Linkage (sfold (K' + 1) s e (by omega) hse heK))
    (hsame : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (sfold (K' + 1) s e (by omega) hse heK), L.IsTutte ∧
      L.Ctrl ⟨2 * (K' + 1) - 1, by omega⟩ ∧ L.Ctrl ⟨K' + 1 - 1, by omega⟩ ∧
      NoCommon L ⟨2 * (K' + 1) - 1, by omega⟩ ⟨K' + 1 - 1, by omega⟩ := by
  have hK' : 2 ≤ K' := by omega
  have hm : 1 ≤ 2 * K' := by omega
  set r : Fin (2 * (K' + 1)) := ⟨1, by omega⟩ with hr
  set ρ := finRotate (2 * (K' + 1)) ^ ((r : Fin (2 * (K' + 1))) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * (K' + 1)), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + 1) % (2 * (K' + 1)) :=
    fun i => c3_rot_val r i
  let Dr : PDisc V (2 * K' + 2) := D.rotate r
  have hfr : Dr.NoFree := noFree_rotate D r hfree
  -- 两套见证旋转后写成 `extendLast` 的形式
  let Pp : Pairing (2 * K') := Pairing.direct K'
  let Pf : Pairing (2 * K') := sfold K' (s - 1) (e - 1) (by omega) (by omega) (by omega)
  have hPp : ∀ i, Pp.extendLast.π i = ((Pairing.direct (K' + 1)).rotate r).π i :=
    fun i => (rot1_direct_π K' (by omega) i).symm
  have hPf : ∀ i, Pf.extendLast.π i = ((sfold (K' + 1) s e (by omega) hse heK).rotate r).π i :=
    fun i => (rot1_sfold_π K' s e hs hse heK i).symm
  let Lpr : Dr.Linkage Pp.extendLast := (Lp.rotate r).congrP hPp
  let Lfr : Dr.Linkage Pf.extendLast := (Lf.rotate r).congrP hPf
  have hLpr : ∀ i, Lpr.path i = Lp.path (ρ i) := fun i => rfl
  have hLfr : ∀ i, Lfr.path i = Lf.path (ρ i) := fun i => rfl
  -- 叶路
  have hleaf : Lpr.path ⟨2 * K', by omega⟩ = Lfr.path ⟨2 * K', by omega⟩ := by
    rw [hLpr, hLfr]
    apply hsame
    have hv : ((ρ ⟨2 * K', by omega⟩ : Fin _) : ℕ) = 2 * (K' + 1) - 1 := by
      rw [hρv]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv]
    exact (outer_notInBlock (K' + 1) s e hs hse heK).1
  have hW : Dr.Γ.IsPathFT (Lpr.path ⟨2 * K', by omega⟩) (Dr.t ⟨2 * K', by omega⟩)
      (Dr.t ⟨2 * K' + 1, by omega⟩) := by
    have h := Lpr.isPath ⟨2 * K', by omega⟩
    rwa [Pairing.extendLast_m] at h
  obtain ⟨Pd, E, hO, hSide⟩ := outerPath' (m := 2 * K') hm Dr hfr hW (Lpr.avoid _)
    (Linkage.leaf_avoid_t Lpr)
  have hSide' : OuterSide Dr Pd E (Lfr.path ⟨2 * K', by omega⟩) := by rw [← hleaf]; exact hSide
  obtain ⟨P0, hP0⟩ := hO.restrictOld Lpr hSide
  obtain ⟨F0, hF0⟩ := hO.restrictOld Lfr hSide'
  have hsame0 : ∀ j : Fin (2 * K'), ¬ InBlock K' 0 (s - 1) (e - 1) j → P0.path j = F0.path j := by
    intro j hj
    rw [hP0, hF0, hLpr, hLfr]
    apply hsame
    have hv : ((ρ (Fin.castLE (by omega) j) : Fin _) : ℕ) = ((j : ℕ) + 1) % (2 * K' + 2) := by
      rw [hρv]; rfl
    rw [hv, rot1_inBlock K' s e hs hse heK j j.isLt]
    exact hj
  obtain ⟨P', hT, hC1, hC2, hNC⟩ :=
    ih (s - 1) (e - 1) (by omega) (by omega) (by omega) E.old E.noFree_old P0 F0 hsame0
  -- 2.2 加回最外一对
  have hC1' : P'.Ctrl ⟨2 * K' - 1, by have := E.hm; omega⟩ := hC1
  obtain ⟨L, hsameL, hnew, hLT, hLC, -, -, -⟩ :=
    E.extend P' hT hC1' none (fun k0 hk0 => by simp at hk0) False False (fun h => h.elim)
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  -- 最内段保持受控
  have hdir : (Pairing.direct K').π ⟨K' - 1, by omega⟩ = ⟨K', by omega⟩ := by
    apply Fin.ext; rw [direct_val]; simp only; omega
  have hR : E.old.Γ.IsPathFT (P0.path ⟨K' - 1, by omega⟩) (E.old.t ⟨K' - 1, by omega⟩)
      (E.old.t ⟨K', by omega⟩) := by
    have h := P0.isPath ⟨K' - 1, by omega⟩
    rwa [hdir] at h
  have hsep := sep_of_noCommon E P' ⟨K' - 1, by omega⟩ (by simp only; omega) hNC
    (a := ⟨K' - 1, by omega⟩) (b := ⟨K', by omega⟩) le_rfl (by simp only [Fin.mk_lt_mk]; omega)
    hR (P0.avoid _)
  have hLB : L.Ctrl (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) :=
    E.ctrl_far P' L hsameL hnew ⟨K' - 1, by omega⟩ (by simp only; omega) hC2 hsep
  -- 接回悬挂部分
  obtain ⟨L2, hpath2, -, hTut, hctrl, -⟩ := hO.lift hfr L
  have hL2T : L2.IsTutte := hTut hLT
  have hL2A : L2.Ctrl ⟨2 * K', by omega⟩ := hctrl _ hLC
  have hL2B : L2.Ctrl (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) := hctrl _ hLB
  have hL2N : NoCommon L2 ⟨2 * K', by omega⟩
      (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) := by
    have hp : Dr.Γ.IsPathFT (L2.path ⟨2 * K', by omega⟩) (Dr.t ⟨2 * K', by omega⟩)
        (Dr.t ⟨2 * K' + 1, by omega⟩) := by
      have h := L2.isPath ⟨2 * K', by omega⟩
      rwa [Pairing.extendLast_m] at h
    exact noCommon_of_path L2 ⟨2 * K', by omega⟩ (by simp only [Fin.mk_lt_mk]; omega) hp
      ⟨le_rfl, by simp only [Fin.mk_lt_mk]; omega⟩
      (Or.inr (by simp only [Fin.lt_def, Fin.coe_castLE]; omega))
  -- 旋转回来
  have ht : ∀ i, D.t i = Dr.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((sfold (K' + 1) s e (by omega) hse heK).π i) =
      Pf.extendLast.π (ρ.symm i) := by
    intro i
    rw [hPf, Pairing.rotate_π, Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * (K' + 1) - 1, by omega⟩ = ⟨2 * K', by omega⟩ :=
    c3_rot_symm_eq r (by
      show (2 * K' + 1) % (2 * (K' + 1)) = 2 * (K' + 1) - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have eB : ρ.symm ⟨K' + 1 - 1, by omega⟩ =
      Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K')) :=
    c3_rot_symm_eq r (by
      show (K' - 1 + 1) % (2 * (K' + 1)) = K' + 1 - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨L2.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L2.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hL2T, ?_, ?_, ?_⟩
  · exact (L2.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hL2A)
  · exact (L2.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eB]; exact hL2B)
  · exact (L2.relabel_noCommon (D₂ := D) rfl rfl ρ.symm ht hP _ _).2
      (by rw [eA, eB]; exact hL2N)

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

/-- 内外对调：`s = 1`、`e < (K' + 1)`，旋转 `(K' + 1)` 位化为 `s' = (K' + 1)+1-e ≥ 2`。 -/
theorem cor3S_inner (K' : ℕ) (ih : Cor3S V K') (e : ℕ) (hse : 1 < e) (he : e < K' + 1)
    (D : PDisc V (2 * (K' + 1))) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.direct (K' + 1)))
    (Lf : D.Linkage (sfold (K' + 1) 1 e le_rfl hse he.le))
    (hsame : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 1 e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (sfold (K' + 1) 1 e le_rfl hse he.le), L.IsTutte ∧
      L.Ctrl ⟨2 * (K' + 1) - 1, by omega⟩ ∧ L.Ctrl ⟨K' + 1 - 1, by omega⟩ ∧
      NoCommon L ⟨2 * (K' + 1) - 1, by omega⟩ ⟨K' + 1 - 1, by omega⟩ := by
  set r : Fin (2 * (K' + 1)) := ⟨(K' + 1), by omega⟩ with hr
  set ρ := finRotate (2 * (K' + 1)) ^ ((r : Fin (2 * (K' + 1))) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * (K' + 1)), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + (K' + 1)) % (2 * (K' + 1)) :=
    fun i => c3_rot_val r i
  let DK : PDisc V (2 * (K' + 1)) := D.rotate r
  have hfK : DK.NoFree := noFree_rotate D r hfree
  have hs' : 2 ≤ (K' + 1) + 1 - e := by omega
  have hPp : ∀ i, (Pairing.direct (K' + 1)).π i = ((Pairing.direct (K' + 1)).rotate r).π i :=
    fun i => (rotK_direct_π (K' + 1) (by omega) i).symm
  have hPf : ∀ i, (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)).π i =
      ((sfold (K' + 1) 1 e le_rfl hse he.le).rotate r).π i :=
    fun i => (rotK_sfold_π (K' + 1) 1 e le_rfl hse he.le i).symm
  let LpK : DK.Linkage (Pairing.direct (K' + 1)) := (Lp.rotate r).congrP hPp
  let LfK : DK.Linkage (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)) :=
    (Lf.rotate r).congrP hPf
  have hsameK : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) j →
      LpK.path j = LfK.path j := by
    intro j hj
    show Lp.path (ρ j) = Lf.path (ρ j)
    apply hsame
    rw [hρv, rotK_inBlock (K' + 1) 1 e le_rfl hse he.le j j.isLt]
    exact hj
  obtain ⟨L, hT, hC1, hC2, hNC⟩ :=
    cor3S_outer K' ih ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) hs' (by omega) (by omega) DK hfK LpK LfK hsameK
  have ht : ∀ i, D.t i = DK.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((sfold (K' + 1) 1 e le_rfl hse he.le).π i) =
      (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)).π (ρ.symm i) := by
    intro i
    rw [hPf, Pairing.rotate_π, Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * (K' + 1) - 1, by omega⟩ = ⟨(K' + 1) - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show ((K' + 1) - 1 + (K' + 1)) % (2 * (K' + 1)) = 2 * (K' + 1) - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have eB : ρ.symm ⟨(K' + 1) - 1, by omega⟩ = ⟨2 * (K' + 1) - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show (2 * (K' + 1) - 1 + (K' + 1)) % (2 * (K' + 1)) = (K' + 1) - 1
      rw [show 2 * (K' + 1) - 1 + (K' + 1) = ((K' + 1) - 1) + 2 * (K' + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])
  refine ⟨L.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hT, ?_, ?_, ?_⟩
  · exact (L.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hC2)
  · exact (L.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eB]; exact hC1)
  · exact (L.relabel_noCommon (D₂ := D) rfl rfl ρ.symm ht hP _ _).2
      (by rw [eA, eB]; exact noCommon_comm hNC)

/-- **无略过点的推论 3（强形式）**。 -/
theorem cor3S_all : ∀ K, Cor3S V K := by
  intro K
  induction K with
  | zero => intro s e hs hse heK; omega
  | succ K' ih =>
    intro s e hs hse heK D hfree Lp Lf hsame
    by_cases h2 : 2 ≤ s
    · exact cor3S_outer K' ih s e h2 hse heK D hfree Lp Lf hsame
    · obtain rfl : s = 1 := by omega
      by_cases hek : e = K' + 1
      · subst hek
        exact cor3S_full (K' + 1) (by omega) D Lp Lf
      · exact cor3S_inner K' ih e hse (by omega) D hfree Lp Lf hsame

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

open C3

/-- 无 `s_T` 的中间形式：Tutte，且控制最外段（第 `2K+e1-1` 段，`q_1, p_1` 之间）。 -/
def Cor3T (V : Type*) (K e1 : ℕ) : Prop :=
  ∀ (s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (D : PDisc V (2 * K + e1)), D.NoFree →
    ∀ (Lp : D.Linkage (Pairing.strip K e1 0 he1 (Nat.zero_le 1)))
      (Lf : D.Linkage (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK)),
      (∀ j : Fin (2 * K + e1), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) →
      ∃ L : D.Linkage (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK), L.IsTutte ∧
        L.Ctrl ⟨2 * K + e1 - 1, by omega⟩

theorem cor3T_zero (K : ℕ) : Cor3T V K 0 := by
  intro s e he1 hs hse heK D hfree Lp Lf hsame
  have h' : ∀ i, (Pairing.direct K).π i = (Pairing.strip K 0 0 he1 (Nat.zero_le 1)).π i :=
    fun i => (strip00_π K i).symm
  obtain ⟨L, hT, hC1, -, -⟩ := cor3S_all K s e hs hse heK D hfree (Lp.congrP h') Lf hsame
  exact ⟨L, hT, Linkage.ctrl_cast L (by simp) hC1⟩

theorem cor3T_one (K : ℕ) : Cor3T V K 1 := by
  intro s e he1 hs hse heK D hfree Lp Lf hsame
  have hK : 2 ≤ K := by omega
  have hm : 0 < 2 * K := by omega
  set r : Fin (2 * K + 1) := ⟨K + 1, by omega⟩ with hr
  set ρ := finRotate (2 * K + 1) ^ ((r : Fin (2 * K + 1)) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * K + 1), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + (K + 1)) % (2 * K + 1) :=
    fun i => c3_rot_val r i
  let DB : PDisc V (2 * K + 1) := D.rotate r
  have hfB : DB.NoFree := noFree_rotate D r hfree
  let Pp := (Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate r
  let Pf := (Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate r
  have h1p : Pp.π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := strip_sB K (by omega)
  have h1f : Pf.π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := sfold_sB K s e hs hse heK
  obtain ⟨Lp0, hLp0⟩ := skip_restrict hm DB Pp h1p (Lp.rotate r)
  obtain ⟨Lf0, hLf0⟩ := skip_restrict hm DB Pf h1f (Lf.rotate r)
  have hPp : ∀ i, (Pairing.direct K).π i = (Pp.dropSelf h1p).π i :=
    fun i => (strip_dropB_π K (by omega) i).symm
  have hPf : ∀ i, (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π i =
      (Pf.dropSelf h1f).π i := fun i => (sfold_dropB_π K s e hs hse heK i).symm
  have hsame' : ∀ j : Fin (2 * K), ¬ InBlock K 0 (K + 1 - e) (K + 1 - s) j →
      (Lp0.congrP hPp).path j = (Lf0.congrP hPf).path j := by
    intro j hj
    rw [Linkage.congrP_path, Linkage.congrP_path, hLp0, hLf0]
    show Lp.path (ρ ⟨j, by omega⟩) = Lf.path (ρ ⟨j, by omega⟩)
    apply hsame
    rw [hρv]
    exact fun h => hj ((rotB_inBlock K s e hs hse heK j j.isLt).1 h)
  obtain ⟨L'', hT, hC1, hC2, hNC⟩ := cor3S_all K (K + 1 - e) (K + 1 - s) (by omega) (by omega)
    (by omega) (DB.skipDisc hm) (skipDisc_noFree hm DB) (Lp0.congrP hPp) (Lf0.congrP hPf) hsame'
  have hPf' : ∀ i, (Pf.dropSelf h1f).π i =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π i :=
    fun i => (hPf i).symm
  let L3 := L''.congrP hPf'
  have hT3 : L3.IsTutte := (L''.congrP_isTutte hPf').2 hT
  have hC13 : L3.Ctrl ⟨2 * K - 1, by omega⟩ := (L''.congrP_ctrl hPf' _).2 hC1
  have hC23 : L3.Ctrl ⟨K - 1, by omega⟩ := (L''.congrP_ctrl hPf' _).2 hC2
  have hNC3 : NoCommon L3 ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩ :=
    (L''.congrP_noCommon hPf' _ _).2 hNC
  obtain ⟨L4, hT4, -, hfar⟩ := skip_lift hm DB Pf h1f L3 hT3 hC13
  have hC4 : L4.Ctrl ⟨K - 1, by omega⟩ :=
    hfar ⟨K - 1, by omega⟩ (by simp only; omega) hC23 hNC3
  have ht : ∀ i, D.t i = DB.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).π i) =
      Pf.π (ρ.symm i) := by
    intro i
    show _ = (finRotate (2 * K + 1) ^ ((r : Fin (2 * K + 1)) : ℕ)).symm _
    rw [Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * K + 1 - 1, by omega⟩ = ⟨K - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show (K - 1 + (K + 1)) % (2 * K + 1) = 2 * K + 1 - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨L4.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L4.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hT4, ?_⟩
  exact (L4.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hC4)

theorem cor3T_all (K e1 : ℕ) (he1 : e1 ≤ 1) : Cor3T V K e1 := by
  obtain rfl | rfl : e1 = 0 ∨ e1 = 1 := by omega
  · exact cor3T_zero K
  · exact cor3T_one K

/-- 没有游离分支时的推论 3。 -/
theorem cor3_noFree {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2)) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  obtain rfl | rfl : e2 = 0 ∨ e2 = 1 := by omega
  · obtain ⟨L, hT, -⟩ := cor3T_all K e1 he1 s e he1 hs hse heK D hfree Lp Lf hsame
    exact ⟨L, hT⟩
  · have hm : 0 < 2 * K + e1 := by omega
    have h1p := strip_sT K e1 he1
    have h1f := sfold_sT K e1 s e he1 hs hse heK
    obtain ⟨Lp0, hLp0⟩ := skip_restrict hm D _ h1p Lp
    obtain ⟨Lf0, hLf0⟩ := skip_restrict hm D _ h1f Lf
    have hPp : ∀ i, (Pairing.strip K e1 0 he1 (Nat.zero_le 1)).π i =
        ((Pairing.strip K e1 1 he1 le_rfl).dropSelf h1p).π i :=
      fun i => (strip_dropT_π K e1 he1 i).symm
    have hPf : ∀ i, (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π i =
        ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf h1f).π i :=
      fun i => (sfold_dropT_π K e1 s e he1 hs hse heK i).symm
    have hsame' : ∀ j : Fin (2 * K + e1), ¬ InBlock K e1 s e j →
        (Lp0.congrP hPp).path j = (Lf0.congrP hPf).path j := by
      intro j hj
      rw [Linkage.congrP_path, Linkage.congrP_path, hLp0, hLf0]
      exact hsame _ hj
    obtain ⟨L'', hT, hC⟩ := cor3T_all K e1 he1 s e he1 hs hse heK (D.skipDisc hm)
      (skipDisc_noFree hm D) (Lp0.congrP hPp) (Lf0.congrP hPf) hsame'
    have hPf' : ∀ i, ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf h1f).π i =
        (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π i := fun i => (hPf i).symm
    obtain ⟨L, hLT, -, -⟩ := skip_lift hm D _ h1f (L''.congrP hPf')
      ((L''.congrP_isTutte hPf').2 hT) ((L''.congrP_ctrl hPf' _).2 hC)
    exact ⟨L, hLT⟩

/-- **推论 3**（`GNW/DiscLemma2.lean` 中 `PDisc.cor3` 的证明）。 -/
theorem cor3_main {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  obtain ⟨D', hfree', -, -, -, hdown, hup⟩ := reduceFree (by omega) D
  obtain ⟨Lp', hLp'⟩ := hdown Lp
  obtain ⟨Lf', hLf'⟩ := hdown Lf
  obtain ⟨L', hT'⟩ := cor3_noFree he1 he2 hs hse heK D' hfree' Lp' Lf' (fun j hj => by
    rw [hLp', hLf']; exact hsame j hj)
  obtain ⟨L, -, hT, -⟩ := hup L'
  exact ⟨L, hT hT'⟩

end PDisc

end GNW
