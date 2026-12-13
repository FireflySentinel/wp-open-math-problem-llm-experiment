module

public import GNW.DiscL2Util
public import GNW.DiscL2GeoA
public import GNW.DiscL2GeoB
public import GNW.DiscL2GeoC
public import GNW.DiscBase2

@[expose] public section

/-!
# 引理 2 的归纳（PROOF.md 2.4）

`L2Step V j`：第 `j` 层（`i = j + 2` 对）的带标记归纳命题。给定盘 `K`（延伸友好次序）、它的外边界路分解
`(Pd, E)`、平行见证 `Lp`、辅助路族 `A`（最后一条紧，终点 `z`）、可选标记 `v`（位置不晚于 `z`），
则有平行 Tutte 接线，控制 `D`（第 `2j+2` 段）与 `T`（`tIdx j` 段），且标记已选或只有一个附着点。

归纳一步（`l2step_succ`）：旧盘旋转一位得到下一层的盘，对它取外边界路，传递标记（`marker_transfer`），
用归纳假设，旋转回来，用 2.2（`ExtData.extend`）保留标记加回外路，`T` 由 `ExtData.ctrl_far` 保持，
最后接回悬挂部分（`OuterSpec.lift`）。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

/-! ## 算术 -/

lemma direct_val (k : ℕ) (x : Fin (2 * k)) : ((Pairing.direct k).π x : ℕ) = 2 * k - 1 - x := rfl

lemma parP_val (j : ℕ) (x : Fin (2 * j + 2 + 2)) :
    ((parP j).π x : ℕ) = if (x : ℕ) < 2 * j + 2 then 2 * j + 1 - x
      else if (x : ℕ) = 2 * j + 2 then 2 * j + 3 else 2 * j + 2 := by
  have hx := x.isLt
  simp only [parP, Pairing.extendLast]
  by_cases h1 : (x : ℕ) < 2 * (j + 1)
  · rw [dif_pos h1, if_pos (by omega)]
    simp only [Fin.coe_castLE]
    show 2 * (j + 1) - 1 - (x : ℕ) = _
    omega
  · rw [dif_neg h1]
    by_cases h2 : (x : ℕ) = 2 * (j + 1)
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]
      show 2 * (j + 1) + 1 = _
      omega
    · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]
      show 2 * (j + 1) = _
      omega

lemma rot1_val {n : ℕ} (h : 1 < n) (x : Fin n) :
    ((finRotate n ^ ((⟨1, h⟩ : Fin n) : ℕ)) x : ℕ) = (x + 1) % n :=
  Pairing.val_rot 1 x

/-- 平行配对在旋转一位下：第 `j` 层与第 `j + 1` 层旧盘的直连配对对应。 -/
lemma parP_rot1 (j : ℕ) (i : Fin (2 * (j + 1) + 2)) :
    (finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)) ((parP j).π i) =
      (Pairing.direct (j + 2)).π
        ((finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)) i) := by
  apply Fin.ext
  rw [rot1_val, direct_val, rot1_val, parP_val]
  have hi := i.isLt
  split_ifs with h1 h2
  · rw [Nat.mod_eq_of_lt (show 2 * j + 1 - (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega),
      Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega)]
    omega
  · rw [show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega)]
    omega
  · rw [show (i : ℕ) + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show 2 * j + 2 + 1 < 2 * (j + 1) + 2 by omega)]
    omega

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 第 `j` 层的带标记归纳命题。 -/
def L2Step (V : Type*) (j : ℕ) : Prop :=
  ∀ (K : PDisc V (2 * j + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * j + 2)),
    K.NoFree → OuterSpec K Pd E →
    ∀ (Lp : K.Linkage (parP j)), OuterSide K Pd E (Lp.path ⟨2 * j + 2, by omega⟩) →
    ∀ (A : ℕ → List V) (z : V), AFam j K A z →
    ∀ (v : Option V), (∀ x ∈ v, Marker K Pd E z x) →
    ∃ L : K.Linkage (parP j), L.IsTutte ∧ L.Ctrl ⟨2 * j + 2, by omega⟩ ∧ L.Ctrl (tIdx j) ∧
      ∀ x ∈ v, x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1

lemma Linkage.mem_sel_of_mem {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {x : V}
    {i : Fin n} (h : x ∈ L.path i) : x ∈ L.sel :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, List.mem_toFinset.2 h⟩

lemma Linkage.not_mem_path_of_not_sel {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
    {x : V} (h : x ∉ L.sel) (i : Fin n) : x ∉ L.path i := fun hx => h (L.mem_sel_of_mem hx)

/-- 旧盘的第 `0` 条路把 `c` 段（`c < 2j+3`）与 `Q` 一侧隔开。 -/
lemma sep_of_first_path (j : ℕ) (E : ExtData V (2 * (j + 1) + 2))
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (c : ℕ) (hc : c < 2 * j + 3) :
    ∀ x ∈ E.D.seg ⟨c, by omega⟩, x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨2 * (j + 1) + 2, by omega⟩) := by
  intro x hx hxs hr
  have hP0 := P'.isPath ⟨0, by omega⟩
  have hP0' : E.D.Γ.IsPathFT (P'.path ⟨0, by omega⟩) (E.D.t ⟨0, by omega⟩)
      (E.D.t ⟨2 * j + 3, by omega⟩) := by
    have h1 := PGraph.IsPathFT.of_restrict hP0
    have e : E.old.t ((Pairing.direct (j + 2)).π ⟨0, by omega⟩) = E.D.t ⟨2 * j + 3, by omega⟩ := by
      show E.D.t (Fin.castLE _ _) = _
      congr 1
      all_goals first | rfl | (apply Fin.ext; simp only [Fin.coe_castLE, direct_val] <;> omega)
    rw [e] at h1
    exact h1
  have hω : E.D.ω ∉ P'.path ⟨0, by omega⟩ := P'.avoid _
  have hyP : E.D.t ⟨2 * (j + 1) + 2, by omega⟩ ∉ P'.path ⟨0, by omega⟩ := by
    intro h
    have hW : E.D.t ⟨2 * (j + 1) + 2, by omega⟩ ∈ E.W := (P'.isPath _).mem_verts h
    have := (E.t_mem_W _).1 hW
    simp at this
  refine seg_separate E.D (a := ⟨0, by omega⟩) (c := ⟨2 * j + 3, by omega⟩)
    (Fin.mk_lt_mk.2 (by omega)) hP0' hω (j := ⟨c, by omega⟩) (j' := ⟨2 * (j + 1) + 2, by omega⟩)
    ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl (Fin.mk_le_mk.2 (by omega)))
    hx (E.D.t_mem_seg _) (P'.not_mem_path_of_not_sel hxs _) hyP ?_
  refine PGraph.reachIn_mono _ ?_ hr
  intro y hy
  exact ⟨hy.1, hy.2.1, fun h => hy.2.2 (P'.mem_sel_of_mem h)⟩

/-- 一步的后半：旧盘上已有接线 `P'`（Tutte、控制朝 `Q` 一段与 `T`），用 2.2 加回外路（可保留一点），
`T` 仍受控，接回悬挂部分。 -/
lemma step_tail (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (hT : P'.IsTutte)
    (hC : P'.Ctrl ⟨2 * j + 3, by omega⟩) (hCT : P'.Ctrl ⟨j, by omega⟩)
    (keep : Option ℕ) (hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0) :
    ∃ L : K.Linkage (parP (j + 1)), L.IsTutte ∧ L.Ctrl ⟨2 * (j + 1) + 2, by omega⟩ ∧
      L.Ctrl (tIdx (j + 1)) ∧
      ∀ k0 ∈ keep, ∀ x, PosOf K Pd E x k0 → x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1 := by
  have hC' : P'.Ctrl ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    have e : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e]; exact hC
  obtain ⟨L, hsame, hnew, hLT, hLC, hLkeep, -, -⟩ :=
    E.extend P' hT hC' keep hkeep False False (fun h => h.elim) (fun h => h.elim)
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  have hLCT : L.Ctrl (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2))) :=
    E.ctrl_far P' L hsame hnew ⟨j, by omega⟩ (by simp; omega) hCT
      (sep_of_first_path j E P' j (by omega))
  obtain ⟨L', -, -, hTut, hctrl, hmark⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, hctrl _ hLC, ?_, ?_⟩
  · have e : tIdx (j + 1) = Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2)) := by
      apply Fin.ext; simp [tIdx]
    rw [e]; exact hctrl _ hLCT
  · intro k0 hk0 x hx
    exact hmark x k0 hx (L.mem_sel_of_mem (hLkeep k0 hk0))

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

lemma aSrc_succ {j l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    (aSrc j l + 1) % (2 * (j + 1) + 2) = aSrc (j + 1) l := by
  unfold aSrc
  rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma aTgt_succ {j l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    (aTgt j l + 1) % (2 * (j + 1) + 2) = aTgt (j + 1) l := by
  unfold aTgt
  by_cases hl : l ≤ j
  · rw [if_pos hl, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg hl, if_pos (by omega), show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self]
    omega

section rot

variable (j : ℕ) (E : ExtData V (2 * (j + 1) + 2))

/-- 旋转一位的置换。 -/
abbrev r1 : Equiv.Perm (Fin (2 * (j + 1) + 2)) :=
  finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)

lemma r1_val (x : Fin (2 * (j + 1) + 2)) : (r1 j x : ℕ) = (x + 1) % (2 * (j + 1) + 2) :=
  rot1_val (by omega) x

lemma r1_symm_eq {x y : Fin (2 * (j + 1) + 2)} (h : ((y : ℕ) + 1) % (2 * (j + 1) + 2) = x) :
    (r1 j).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [r1_val]; exact h.symm

/-- 下一层的盘的端点。 -/
lemma rotOld_t {K : PDisc V (2 * (j + 1) + 2 + 2)} (hEt : E.D.t = K.t) (x : ℕ)
    (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2)
    (e : (x + 1) % (2 * (j + 1) + 2) = b) :
    (E.old.rotate ⟨1, by omega⟩).t ⟨x, hx⟩ = K.t ⟨b, hb⟩ := by
  show E.D.t (Fin.castLE _ (r1 j ⟨x, hx⟩)) = K.t ⟨b, hb⟩
  rw [hEt]; congr 1; apply Fin.ext; simp only [Fin.coe_castLE]; rw [r1_val]; exact e

lemma rotOld_seg (x : ℕ) (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2)
    (e : (x + 1) % (2 * (j + 1) + 2) = b) :
    (E.old.rotate ⟨1, by omega⟩).seg ⟨x, hx⟩ = E.old.seg ⟨b, hb⟩ := by
  show E.old.seg (r1 j ⟨x, hx⟩) = _
  congr 1; apply Fin.ext; rw [r1_val]; exact e

/-- 旧盘上的平行见证旋转成下一层的平行见证。 -/
noncomputable def rotFwd (P0 : E.old.Linkage (Pairing.direct (j + 2))) :
    (E.old.rotate ⟨1, by omega⟩).Linkage (parP j) :=
  P0.relabel rfl rfl (r1 j) (fun _ => rfl) (parP_rot1 j)

lemma rotFwd_path (P0 : E.old.Linkage (Pairing.direct (j + 2))) (i : Fin (2 * (j + 1) + 2)) :
    (rotFwd j E P0).path i = P0.path (r1 j i) := rfl

/-- 下一层的结果旋转回旧盘。 -/
lemma rotBack (L' : (E.old.rotate ⟨1, by omega⟩).Linkage (parP j)) (hT : L'.IsTutte)
    (hC : L'.Ctrl ⟨2 * j + 2, by omega⟩) (hCT : L'.Ctrl (tIdx j)) :
    ∃ P' : E.old.Linkage (Pairing.direct (j + 2)), P'.IsTutte ∧ P'.Ctrl ⟨2 * j + 3, by omega⟩ ∧
      P'.Ctrl ⟨j, by omega⟩ ∧ P'.sel = L'.sel ∧ P'.S = L'.S := by
  have ht : ∀ i, E.old.t i = (E.old.rotate ⟨1, by omega⟩).t ((r1 j).symm i) := by
    intro i
    show E.old.t i = E.old.t ((r1 j) ((r1 j).symm i))
    rw [Equiv.apply_symm_apply]
  have hP : ∀ i, (r1 j).symm ((Pairing.direct (j + 2)).π i) = (parP j).π ((r1 j).symm i) := by
    intro i
    rw [Equiv.symm_apply_eq, parP_rot1, Equiv.apply_symm_apply]
  refine ⟨L'.relabel (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) rfl rfl (r1 j).symm ht hP,
    (L'.relabel_isTutte _ _ _ _ _).2 hT, ?_, ?_, L'.relabel_sel _ _ _ _ _, L'.relabel_S _ _ _ _ _⟩
  · refine (Linkage.relabel_ctrl (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) L' rfl rfl (r1 j).symm ht hP ⟨2 * j + 3, by omega⟩).2 ?_
    rw [r1_symm_eq j (y := ⟨2 * j + 2, by omega⟩) (by
      show (2 * j + 2 + 1) % (2 * (j + 1) + 2) = 2 * j + 3
      rw [Nat.mod_eq_of_lt (by omega)])]
    exact hC
  · refine (Linkage.relabel_ctrl (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) L' rfl rfl (r1 j).symm ht hP ⟨j, by omega⟩).2 ?_
    by_cases hj : j = 0
    · subst hj
      rw [r1_symm_eq 0 (y := ⟨3, by omega⟩) (by show (3 + 1) % 4 = 0; rfl)]
      exact hCT
    · rw [r1_symm_eq j (y := ⟨j - 1, by omega⟩) (by
        show (j - 1 + 1) % (2 * (j + 1) + 2) = j
        rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      have e : tIdx j = ⟨j - 1, by omega⟩ := by unfold tIdx; rw [if_neg hj]
      rw [← e]; exact hCT

end rot

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

lemma Linkage.ctrl_cast {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {i i' : Fin n}
    (h : (i : ℕ) = i') (hc : L.Ctrl i) : L.Ctrl i' := by
  obtain rfl : i = i' := Fin.ext h
  exact hc

/-- 下一层的辅助路族：前 `j + 1` 条照搬，第 `j + 2` 条截成紧前缀。 -/
lemma nextFam (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V)
    (hA : AFam (j + 1) K A z) :
    ∃ A'' z'', A'' <+: A (j + 2) ∧ E.old.Γ.IsPathFT A'' (K.t ⟨2 * j + 2, by omega⟩) z'' ∧
      z'' ∈ E.old.seg ⟨2 * j + 3, by omega⟩ ∧
      (∀ x ∈ A'', x ∈ E.old.seg ⟨2 * j + 3, by omega⟩ → x = z'') ∧
      AFam j (E.old.rotate ⟨1, by omega⟩) (fun l => if l = j + 2 then A'' else A l) z'' := by
  have hAj2 : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := hA.full (j + 2) (by omega) (by omega)
    have e1 : (⟨aSrc (j + 1) (j + 2), aSrc_lt (by omega)⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by show aSrc (j + 1) (j + 2) = 2 * j + 2; unfold aSrc; omega)
    have e2 : (⟨aTgt (j + 1) (j + 2), aTgt_lt _ _⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * (j + 1) + 2 + 1, by omega⟩ := Fin.ext (by
          show aTgt (j + 1) (j + 2) = 2 * (j + 1) + 2 + 1
          unfold aTgt; split_ifs <;> omega)
    rw [e1, e2] at h; exact h
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht''⟩ :=
    hO.tightPrefix (a := ⟨2 * j + 2, by omega⟩) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
      (hA.avoid (j + 2) (by omega) (by omega))
  have eseg : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * j + 3; omega)
  rw [eseg] at hz''seg ht''
  refine ⟨A'', z'', hpre, hA''p, hz''seg, ht'', ?_⟩
  have hAold : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 1), E.old.Γ.IsPathFT (A l)
      (K.t ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩) (K.t ⟨aTgt (j + 1) l, aTgt_lt _ _⟩) :=
    fun l h1 h2 =>
      (hO.toOld_of_sep (a := ⟨2 * j + 2, by omega⟩) (s := ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩)
        (Fin.mk_lt_mk.2 (by unfold aSrc; omega)) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
        (hA.avoid _ (by omega) (by omega)) (hA.full l h1 (by omega)) (hA.avoid l h1 (by omega))
        (hA.disj (j + 2) l (by omega) (by omega) h1 (by omega) (by omega))).2
  have hseg1 : (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ = E.old.seg ⟨2 * j + 3, by omega⟩ :=
    rotOld_seg j E (2 * j + 2) _ (2 * j + 3) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l h1 h2
    have hl : l ≠ j + 2 := by omega
    simp only [hl, ↓reduceIte]
    rw [rotOld_t j E hO.ht (aSrc j l) _ (aSrc (j + 1) l) (aSrc_lt (by omega)) (aSrc_succ h1 h2),
      rotOld_t j E hO.ht (aTgt j l) _ (aTgt (j + 1) l) (aTgt_lt _ _) (aTgt_succ h1 h2)]
    exact hAold l h1 h2
  · simp only [↓reduceIte]
    rw [rotOld_t j E hO.ht (2 * j + 1) _ (2 * j + 2) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])]
    exact hA''p
  · rw [hseg1]; exact hz''seg
  · intro x hx hxs
    simp only [↓reduceIte] at hx
    rw [hseg1] at hxs
    exact ht'' x hx hxs
  · intro l h1 h2
    by_cases hl : l = j + 2
    · simp only [hl, ↓reduceIte]
      show E.D.ω ∉ A''
      rw [hO.hω]
      exact fun h => hA.avoid (j + 2) (by omega) (by omega) (hpre.subset h)
    · simp only [hl, ↓reduceIte]
      show E.D.ω ∉ A l
      rw [hO.hω]
      exact hA.avoid l h1 (by omega)
  · intro l l' h1 h2 h1' h2' hll'
    by_cases hl : l = j + 2 <;> by_cases hl' : l' = j + 2
    · exact absurd (hl.trans hl'.symm) hll'
    · simp only [hl, hl', ↓reduceIte]
      have hd := hA.disj (j + 2) l' (by omega) (by omega) h1' (by omega) (by omega)
      exact fun x hx1 hx2 => hd (hpre.subset hx1) hx2
    · simp only [hl, hl', ↓reduceIte]
      have hd := hA.disj l (j + 2) h1 (by omega) (by omega) (by omega) (by omega)
      exact fun x hx1 hx2 => hd hx1 (hpre.subset hx2)
    · simp only [hl, hl', ↓reduceIte]
      exact hA.disj l l' h1 (by omega) h1' (by omega) hll'

/-- **归纳一步**。 -/
theorem l2step_succ (j : ℕ) (ih : L2Step V j) : L2Step V (j + 1) := by
  intro K Pd E hfree hO Lp hside A z hA v hv
  have hK'free : (E.old.rotate ⟨1, by omega⟩).NoFree := noFree_rotate _ _ E.noFree_old
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct (j + 2)) Lp hside
  have hπ : (parP j).π ⟨2 * j + 2, by omega⟩ = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT ((rotFwd j E P0).path ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 + 1, by omega⟩) := by
    have h := (rotFwd j E P0).isPath ⟨2 * j + 2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd', E', hO', hside'⟩ := outerPath' (m := 2 * j + 2) (by omega)
    (E.old.rotate ⟨1, by omega⟩) hK'free hW ((rotFwd j E P0).avoid _)
    (fun i hi => (rotFwd j E P0).leaf_avoid_t (π' := Pairing.direct (j + 1)) i hi)
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht'', hA'⟩ := nextFam j K Pd E hO A z hA
  rcases v with _ | x
  · obtain ⟨L', hT', hC', hCT', -⟩ :=
      ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' none (by simp)
    obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
    obtain ⟨L, h1, h2, h3, -⟩ := step_tail j K Pd E hfree hO P' hPT hPC hPCT none (by simp)
    exact ⟨L, h1, h2, h3, by simp⟩
  · obtain ⟨k0, iz, hiz, hz, hk0, hpos⟩ := hv x rfl
    by_cases hF : ∃ ku u, E.First k0 ku u
    · obtain ⟨ku, u, hFu⟩ := hF
      have hmk := marker_transfer j K Pd E hfree hO A z hA hiz hz hk0 hFu Pd' E' hO' A'' z''
        hpre hA''p hz''seg ht''
      obtain ⟨L', hT', hC', hCT', hu⟩ :=
        ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' (some u) (by simpa using hmk)
      obtain ⟨P', hPT, hPC, hPCT, hsel, hS⟩ := rotBack j E L' hT' hC' hCT'
      have hkeep : k0 < E.Q.length ∧ E.KeepOK P' k0 := by
        refine ⟨hpos.1, E.keepOK_of_first P' hPT (P'.ctrl_cast (by simp; omega) hPC) k0 hpos.1 ?_⟩
        intro k w hw
        obtain ⟨-, rfl⟩ := E.first_unique' hw hFu
        rintro ⟨hns, hcard⟩
        rcases hu w rfl with h | h
        · exact hns (hsel ▸ h)
        · have h' : (E.old.Γ.att L'.S w).card ≤ 1 := h
          rw [hS] at hcard
          omega
      obtain ⟨L, h1, h2, h3, h4⟩ :=
        step_tail j K Pd E hfree hO P' hPT hPC hPCT (some k0) (by simpa using hkeep)
      refine ⟨L, h1, h2, h3, ?_⟩
      intro y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h4 k0 rfl _ hpos
    · obtain ⟨L', hT', hC', hCT', -⟩ :=
        ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' none (by simp)
      obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
      have hkeep : k0 < E.Q.length ∧ E.KeepOK P' k0 :=
        ⟨hpos.1, E.keepOK_of_first P' hPT (P'.ctrl_cast (by simp; omega) hPC) k0 hpos.1
          (fun k w hw => absurd ⟨k, w, hw⟩ hF)⟩
      obtain ⟨L, h1, h2, h3, h4⟩ :=
        step_tail j K Pd E hfree hO P' hPT hPC hPCT (some k0) (by simpa using hkeep)
      refine ⟨L, h1, h2, h3, ?_⟩
      intro y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h4 k0 rfl _ hpos

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 旧盘中避开 `ω` 的路给出盘中避开 `Q` 的可达。 -/
lemma reachOff_of_oldPath {m : ℕ} (E : ExtData V m) {l : List V} {x y : V}
    (hl : E.old.Γ.IsPathFT l x y) (hω : E.D.ω ∉ l) : E.D.ReachOff {z | z ∈ E.Q} x y := by
  refine (PGraph.IsPathFT.of_restrict hl).reachIn ?_
  intro w hw
  have hW : w ∈ E.W := hl.mem_verts hw
  have hwω : w ≠ E.D.ω := fun h => hω (h ▸ hw)
  rcases Finset.mem_insert.1 hW with h | h
  · exact absurd h hwω
  · have h' := Finset.mem_filter.1 h
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩

lemma fin2_one : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl

/-- `i = 2` 一层的后半（PROOF.md 2.4「当 i = 2 时，在 L 中取从 a_1 到 b_1 的路，控制整个 D'。指定 u（若有），
还指定最后一条接边的 L 端」）：两点版本的 Tutte 路，再用 2.2 保留标记、控制 `T`。 -/
lemma base_tail (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    (P0 : E.old.Linkage (Pairing.direct 1)) (keep : Option ℕ)
    (hkm : ∀ k0 ∈ keep, ∃ iz, iz < E.Q.length ∧ E.qi iz = z ∧ k0 ≤ iz ∧ k0 < E.Q.length) :
    ∃ L : K.Linkage (parP 0), L.IsTutte ∧ L.Ctrl ⟨2 * 0 + 2, by omega⟩ ∧ L.Ctrl (tIdx 0) ∧
      ∀ k0 ∈ keep, ∀ x, PosOf K Pd E x k0 → x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1 := by
  have hseg1 : ∀ k w, E.AttEdge k w → w ∈ E.old.seg 1 := fun k w h => E.attEdge_mem_oldSeg h
  have ht0 : E.old.t 0 ∈ E.old.seg 1 := by
    have h := E.old.t_succ_mem_seg 1
    have e : finRotate 2 (1 : Fin 2) = 0 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rw [e] at h; exact h
  obtain ⟨u1, hu1, hu1F⟩ : ∃ u1 ∈ E.old.seg 1, ∀ k0 ∈ keep, ∀ ku u, E.First k0 ku u → u = u1 := by
    rcases keep with _ | k0
    · exact ⟨E.old.t 0, ht0, by simp⟩
    · by_cases h : ∃ ku u, E.First k0 ku u
      · obtain ⟨ku, u, hu⟩ := h
        refine ⟨u, hseg1 _ _ hu.1, fun k0' hk0' ku' u' hu' => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hk0'
        subst hk0'
        exact (E.first_unique' hu' hu).2
      · refine ⟨E.old.t 0, ht0, fun k0' hk0' ku u hu => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hk0'
        subst hk0'
        exact absurd ⟨ku, u, hu⟩ h
  obtain ⟨w', hw', hw'L⟩ : ∃ w' ∈ E.old.seg 1, ∀ kL w, E.Last kL w → w = w' := by
    by_cases h : ∃ kL w, E.Last kL w
    · obtain ⟨kL, w, hw⟩ := h
      exact ⟨w, hseg1 _ _ hw.1, fun kL' w'' hw'' => (E.last_unique hw'' hw).2⟩
    · exact ⟨E.old.t 0, ht0, fun kL w hw => absurd ⟨kL, w, hw⟩ h⟩
  obtain ⟨P', hPT, hPC, hst1, hst2⟩ :=
    E.old.base2 (π := Pairing.direct 1) (Fin.ext rfl) P0 u1 w' hu1 hw'
  have hstat : ∀ x, (x ∈ P'.sel ∨ (E.old.Γ.att P'.S x).card ≤ 1) → ¬ E.TwoAnchor P' x :=
    fun x h ⟨h1, h2⟩ => h.elim h1 (by omega)
  have hC1 : P'.Ctrl ⟨2 * 0 + 2 - 1, by omega⟩ := hPC
  have hkeep' : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0 := by
    intro k0 hk0
    obtain ⟨iz, -, -, -, hlt⟩ := hkm k0 hk0
    refine ⟨hlt, E.keepOK_of_first P' hPT hC1 k0 hlt ?_⟩
    intro k w hw
    rw [hu1F k0 hk0 k w hw]
    exact hstat _ hst1
  have hconn : E.D.Γ.ConnOn (E.Lset : Set V) := by
    apply E.connOn_of_reach
    intro s hs
    have hs' : (s : ℕ) = 0 ∨ (s : ℕ) = 1 := by omega
    rcases hs' with h | h
    · have e : s = ⟨0, by omega⟩ := Fin.ext h
      rw [e]; exact PGraph.reachIn_refl _ _ _
    · have e : s = ⟨1, by omega⟩ := Fin.ext h
      rw [e]
      have hp := P0.isPath 0
      exact reachOff_of_oldPath E hp (P0.avoid 0)
  have hEnd : E.EndOK P' := ⟨hconn, fun k w hw => by rw [hw'L k w hw]; exact hstat _ hst2⟩
  obtain ⟨L, hsame, hnew, hLT, hLC, hLkeep, -, hLE⟩ :=
    E.extend P' hPT hC1 keep hkeep' False True (fun h => h.elim) (fun _ => hEnd)
      (fun h => h.elim)
      (fun _ k0 hk0 k w hw => by
        obtain ⟨iz, hiz, hz, hk0', -⟩ := hkm k0 hk0
        have e := hw'L k w hw
        subst e
        exact core_hcE K Pd E hfree hO A z hA P' hiz hz hk0' hw hst2)
      (fun h => h.elim)
  obtain ⟨L', -, -, hTut, hctrl, hmark⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, hctrl _ hLC, hctrl _ (hLE trivial), ?_⟩
  intro k0 hk0 x hx
  exact hmark x k0 hx (L.mem_sel_of_mem (hLkeep k0 hk0))

/-- **归纳起点**（`i = 2`）。 -/
theorem l2step_zero : L2Step V 0 := by
  intro K Pd E hfree hO Lp hside A z hA v hv
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct 1) Lp hside
  rcases v with _ | x
  · obtain ⟨L, h1, h2, h3, -⟩ := base_tail K Pd E hfree hO A z hA P0 none (by simp)
    exact ⟨L, h1, h2, h3, by simp⟩
  · obtain ⟨k0, iz, hiz, hz, hk0, hpos⟩ := hv x rfl
    obtain ⟨L, h1, h2, h3, h4⟩ := base_tail K Pd E hfree hO A z hA P0 (some k0)
      (by simpa using ⟨iz, hiz, hz, hk0, hpos.1⟩)
    refine ⟨L, h1, h2, h3, ?_⟩
    intro y hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact h4 k0 rfl _ hpos

theorem l2step_all (j : ℕ) : L2Step V j := by
  induction j with
  | zero => exact l2step_zero
  | succ j ih => exact l2step_succ j ih

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 最后一层的命题：控制 `B`（第 `2j+1` 段）与 `T`。 -/
def L2Final (V : Type*) (j : ℕ) : Prop :=
  ∀ (K : PDisc V (2 * j + 2 + 2)), K.NoFree → ∀ (Lp : K.Linkage (parP j)) (A : ℕ → List V) (z : V),
    AFam j K A z →
    ∃ L : K.Linkage (parP j), L.IsTutte ∧ L.Ctrl ⟨2 * j + 1, by omega⟩ ∧ L.Ctrl (tIdx j)

/-- 最后一层的旧图连通：旧见证与辅助路把各对连起来（PROOF.md「保留下来的辅助路在这些见证的编号间连了
`1, 2` 以及 `j-1, j+1`，已经连通」）。 -/
lemma final_conn (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V)
    (hA : AFam (j + 1) K A z) (P0 : E.old.Linkage (Pairing.direct (j + 2))) :
    E.D.Γ.ConnOn (E.Lset : Set V) := by
  set R : ℕ → ℕ → Prop := fun x y => ∀ (hx : x < 2 * (j + 1) + 2 + 2) (hy : y < 2 * (j + 1) + 2 + 2),
    E.D.ReachOff {w | w ∈ E.Q} (E.D.t ⟨x, hx⟩) (E.D.t ⟨y, hy⟩) with hR
  have Rsymm : ∀ x y, R x y → R y x := fun x y h hx hy => PGraph.reachIn_symm _ (h hy hx)
  have Rtrans : ∀ x y w, y < 2 * (j + 1) + 2 + 2 → R x y → R y w → R x w :=
    fun x y w hy h1 h2 hx hw => PGraph.reachIn_trans _ (h1 hx hy) (h2 hy hw)
  have Rrefl : ∀ x, R x x := fun x hx _ => PGraph.reachIn_refl _ _ _
  -- 旧见证
  have Rpair : ∀ x, x < 2 * (j + 1) + 2 → R x (2 * j + 3 - x) := by
    intro x hx h1 h2
    have hp := P0.isPath ⟨x, hx⟩
    have e1 : E.old.t ⟨x, hx⟩ = E.D.t ⟨x, h1⟩ := rfl
    have e2 : E.old.t ((Pairing.direct (j + 2)).π ⟨x, hx⟩) = E.D.t ⟨2 * j + 3 - x, h2⟩ := by
      show E.D.t (Fin.castLE _ _) = _
      congr 1
      all_goals first | rfl | (apply Fin.ext; simp only [Fin.coe_castLE, direct_val] <;> omega)
    rw [e1, e2] at hp
    exact reachOff_of_oldPath E hp (P0.avoid _)
  -- 辅助路
  have hAj2 : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := hA.full (j + 2) (by omega) (by omega)
    have e1 : (⟨aSrc (j + 1) (j + 2), aSrc_lt (by omega)⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by show aSrc (j + 1) (j + 2) = 2 * j + 2; unfold aSrc; omega)
    have e2 : (⟨aTgt (j + 1) (j + 2), aTgt_lt _ _⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * (j + 1) + 2 + 1, by omega⟩ := Fin.ext (by
          show aTgt (j + 1) (j + 2) = 2 * (j + 1) + 2 + 1
          unfold aTgt; split_ifs <;> omega)
    rw [e1, e2] at h; exact h
  have RA : ∀ l, 1 ≤ l → l ≤ j + 1 → R (aSrc (j + 1) l) (aTgt (j + 1) l) := by
    intro l h1 h2 hx hy
    have hp := (hO.toOld_of_sep (a := ⟨2 * j + 2, by omega⟩) (s := ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩)
        (Fin.mk_lt_mk.2 (by unfold aSrc; omega)) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
        (hA.avoid _ (by omega) (by omega)) (hA.full l h1 (by omega)) (hA.avoid l h1 (by omega))
        (hA.disj (j + 2) l (by omega) (by omega) h1 (by omega) (by omega))).2
    rw [← hO.ht] at hp
    refine reachOff_of_oldPath E hp ?_
    rw [hO.hω]; exact hA.avoid l h1 (by omega)
  -- 从 `j + 1` 出发到每个 `p ≤ j + 1`
  have Rdown : ∀ d p, j + 1 - p = d → p ≤ j + 1 → R (j + 1) p := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hpd hp
      rcases Nat.lt_or_ge d 2 with hd | hd
      · rcases (show d = 0 ∨ d = 1 by omega) with h0 | h1
        · have : p = j + 1 := by omega
          subst this; exact Rrefl _
        · rw [show p = j by omega]
          have h := RA 1 le_rfl (by omega)
          have e1 : aSrc (j + 1) 1 = j + 1 := by unfold aSrc; omega
          have e2 : aTgt (j + 1) 1 = j := by unfold aTgt; rw [if_pos (by omega)]; omega
          rw [e1, e2] at h; exact h
      · -- 用 `A_d` 与一对旧见证
        have h := RA d (by omega) (by omega)
        have e1 : aSrc (j + 1) d = 2 * j + 1 - p := by unfold aSrc; omega
        have e2 : aTgt (j + 1) d = p := by unfold aTgt; rw [if_pos (by omega)]; omega
        rw [e1, e2] at h
        have hpair := Rpair (2 * j + 1 - p) (by omega)
        rw [show 2 * j + 3 - (2 * j + 1 - p) = p + 2 by omega] at hpair
        have hup := ih (d - 2) (by omega) (p + 2) (by omega) (by omega)
        exact Rtrans _ _ _ (by omega) hup (Rtrans _ _ _ (by omega) (Rsymm _ _ hpair) h)
  apply E.connOn_of_reach
  intro s hs
  have hs' : (s : ℕ) < 2 * (j + 1) + 2 := hs
  have h0 : R 0 (s : ℕ) := by
    have hj0 : R 0 (j + 1) := Rsymm _ _ (Rdown (j + 1) 0 (by omega) (by omega))
    rcases Nat.lt_or_ge (s : ℕ) (j + 2) with hsl | hsl
    · exact Rtrans _ _ _ (by omega) hj0 (Rdown (j + 1 - s) s rfl (by omega))
    · have hq := Rdown (j + 1 - (2 * j + 3 - s)) (2 * j + 3 - s) rfl (by omega)
      have hpair := Rpair (2 * j + 3 - s) (by omega)
      rw [show 2 * j + 3 - (2 * j + 3 - s) = (s : ℕ) by omega] at hpair
      exact Rtrans _ _ _ (by omega) hj0 (Rtrans _ _ _ (by omega) hq hpair)
  exact h0 (by omega) s.isLt

end PDisc

end GNW

namespace GNW

namespace PDisc

variable {V : Type*}

/-- 最后一层的后半：加回外路时用起点侧的特殊处理控制 `B`，`T` 仍受控，接回悬挂部分。 -/
lemma final_tail (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (hT : P'.IsTutte)
    (hC : P'.Ctrl ⟨2 * j + 3, by omega⟩) (hCT : P'.Ctrl ⟨j, by omega⟩) (hS : E.StartOK P') :
    ∃ L : K.Linkage (parP (j + 1)), L.IsTutte ∧ L.Ctrl ⟨2 * (j + 1) + 1, by omega⟩ ∧
      L.Ctrl (tIdx (j + 1)) := by
  have hC' : P'.Ctrl ⟨2 * (j + 1) + 2 - 1, by omega⟩ := P'.ctrl_cast (by simp; omega) hC
  obtain ⟨L, hsame, hnew, hLT, -, -, hLS, -⟩ :=
    E.extend P' hT hC' none (by simp) True False (fun _ => hS) (fun h => h.elim)
      (fun _ k0 hk0 => by simp at hk0) (fun h => h.elim) (fun _ h => h.elim)
  have hLCT : L.Ctrl (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2))) :=
    E.ctrl_far P' L hsame hnew ⟨j, by omega⟩ (by simp; omega) hCT
      (sep_of_first_path j E P' j (by omega))
  obtain ⟨L', -, -, hTut, hctrl, -⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, L'.ctrl_cast (by simp only [] <;> omega) (hctrl _ (hLS trivial)), ?_⟩
  have e : tIdx (j + 1) = Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2)) := by
    apply Fin.ext; simp [tIdx]
  rw [e]; exact hctrl _ hLCT

/-- 最后一层 `k ≥ 3`。 -/
theorem l2final_succ (j : ℕ) : L2Final V (j + 1) := by
  intro K hfree Lp A z hA
  have hπ : (parP (j + 1)).π ⟨2 * (j + 1) + 2, by omega⟩ = ⟨2 * (j + 1) + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW : K.Γ.IsPathFT (Lp.path ⟨2 * (j + 1) + 2, by omega⟩) (K.t ⟨2 * (j + 1) + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := Lp.isPath ⟨2 * (j + 1) + 2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd, E, hO, hside⟩ := outerPath' (m := 2 * (j + 1) + 2) (by omega) K hfree hW
    (Lp.avoid _) (fun i hi => Lp.leaf_avoid_t (π' := Pairing.direct (j + 2)) i hi)
  obtain ⟨iz, hiz, hz⟩ := hO.tight_end (a := ⟨2 * (j + 1) + 1, by omega⟩)
    (by show 2 * (j + 1) + 1 < 2 * (j + 1) + 2; omega) hA.tight
    (hA.avoid _ (by omega) (by omega)) hA.zseg hA.tight'
  have hK'free : (E.old.rotate ⟨1, by omega⟩).NoFree := noFree_rotate _ _ E.noFree_old
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct (j + 2)) Lp hside
  have hπ' : (parP j).π ⟨2 * j + 2, by omega⟩ = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW' : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT ((rotFwd j E P0).path ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 + 1, by omega⟩) := by
    have h := (rotFwd j E P0).isPath ⟨2 * j + 2, by omega⟩
    rw [hπ'] at h; exact h
  obtain ⟨Pd', E', hO', hside'⟩ := outerPath' (m := 2 * j + 2) (by omega)
    (E.old.rotate ⟨1, by omega⟩) hK'free hW' ((rotFwd j E P0).avoid _)
    (fun i hi => (rotFwd j E P0).leaf_avoid_t (π' := Pairing.direct (j + 1)) i hi)
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht'', hA'⟩ := nextFam j K Pd E hO A z hA
  have hconn := final_conn j K Pd E hO A z hA P0
  by_cases hF : ∃ ku u, E.First 0 ku u
  · obtain ⟨ku, u, hFu⟩ := hF
    have hmk := marker_transfer j K Pd E hfree hO A z hA hiz hz (Nat.zero_le _) hFu Pd' E' hO'
      A'' z'' hpre hA''p hz''seg ht''
    obtain ⟨L', hT', hC', hCT', hu⟩ := l2step_all j _ Pd' E' hK'free hO' (rotFwd j E P0) hside'
      _ z'' hA' (some u) (by simpa using hmk)
    obtain ⟨P', hPT, hPC, hPCT, hsel, hS⟩ := rotBack j E L' hT' hC' hCT'
    refine final_tail j K Pd E hfree hO P' hPT hPC hPCT ⟨hconn, ?_⟩
    intro k w hw
    obtain ⟨-, rfl⟩ := E.first_unique' hw hFu
    rintro ⟨hns, hcard⟩
    rcases hu w rfl with h | h
    · exact hns (hsel ▸ h)
    · have h' : (E.old.Γ.att L'.S w).card ≤ 1 := h
      rw [hS] at hcard
      omega
  · obtain ⟨L', hT', hC', hCT', -⟩ := l2step_all j _ Pd' E' hK'free hO' (rotFwd j E P0) hside'
      _ z'' hA' none (by simp)
    obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
    exact final_tail j K Pd E hfree hO P' hPT hPC hPCT
      ⟨hconn, fun k w hw => absurd ⟨k, w, hw⟩ hF⟩

/-- 最后一层 `k = 2`。 -/
theorem l2final_zero : L2Final V 0 := by
  intro K hfree Lp A z hA
  have hπ : (parP 0).π ⟨2, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by rw [parP_val]; simp)
  have hW : K.Γ.IsPathFT (Lp.path ⟨2 * 0 + 2, by omega⟩) (K.t ⟨2 * 0 + 2, by omega⟩)
      (K.t ⟨2 * 0 + 2 + 1, by omega⟩) := by
    have h := Lp.isPath ⟨2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd, E, hO, hside⟩ := outerPath' (m := 2 * 0 + 2) (by omega) K hfree hW
    (Lp.avoid _) (fun i hi => Lp.leaf_avoid_t (π' := Pairing.direct 1) i hi)
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct 1) Lp hside
  have hseg1 : ∀ k w, E.AttEdge k w → w ∈ E.old.seg 1 := fun k w h => E.attEdge_mem_oldSeg h
  have ht0 : E.old.t 0 ∈ E.old.seg 1 := by
    have h := E.old.t_succ_mem_seg 1
    have e : finRotate 2 (1 : Fin 2) = 0 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rw [e] at h; exact h
  obtain ⟨u1, hu1, hu1F⟩ : ∃ u1 ∈ E.old.seg 1, ∀ ku u, E.First 0 ku u → u = u1 := by
    by_cases h : ∃ ku u, E.First 0 ku u
    · obtain ⟨ku, u, hu⟩ := h
      exact ⟨u, hseg1 _ _ hu.1, fun ku' u' hu' => (E.first_unique' hu' hu).2⟩
    · exact ⟨E.old.t 0, ht0, fun ku u hu => absurd ⟨ku, u, hu⟩ h⟩
  obtain ⟨w', hw', hw'L⟩ : ∃ w' ∈ E.old.seg 1, ∀ kL w, E.Last kL w → w = w' := by
    by_cases h : ∃ kL w, E.Last kL w
    · obtain ⟨kL, w, hw⟩ := h
      exact ⟨w, hseg1 _ _ hw.1, fun kL' w'' hw'' => (E.last_unique hw'' hw).2⟩
    · exact ⟨E.old.t 0, ht0, fun kL w hw => absurd ⟨kL, w, hw⟩ h⟩
  obtain ⟨P', hPT, hPC, hst1, hst2⟩ :=
    E.old.base2 (π := Pairing.direct 1) (Fin.ext rfl) P0 u1 w' hu1 hw'
  have hstat : ∀ x, (x ∈ P'.sel ∨ (E.old.Γ.att P'.S x).card ≤ 1) → ¬ E.TwoAnchor P' x :=
    fun x h ⟨h1, h2⟩ => h.elim h1 (by omega)
  have hC1 : P'.Ctrl ⟨2 * 0 + 2 - 1, by omega⟩ := hPC
  have hconn : E.D.Γ.ConnOn (E.Lset : Set V) := by
    apply E.connOn_of_reach
    intro s hs
    have hs' : (s : ℕ) = 0 ∨ (s : ℕ) = 1 := by omega
    rcases hs' with h | h
    · have e : s = ⟨0, by omega⟩ := Fin.ext h
      rw [e]; exact PGraph.reachIn_refl _ _ _
    · have e : s = ⟨1, by omega⟩ := Fin.ext h
      rw [e]
      exact reachOff_of_oldPath E (P0.isPath 0) (P0.avoid 0)
  have hStart : E.StartOK P' := ⟨hconn, fun k w hw => by rw [hu1F k w hw]; exact hstat _ hst1⟩
  have hEnd : E.EndOK P' := ⟨hconn, fun k w hw => by rw [hw'L k w hw]; exact hstat _ hst2⟩
  obtain ⟨L, -, -, hLT, -, -, hLS, hLE⟩ :=
    E.extend P' hPT hC1 none (by simp) True True (fun _ => hStart) (fun _ => hEnd)
      (fun _ k0 hk0 => by simp at hk0) (fun _ k0 hk0 => by simp at hk0)
      (fun _ _ k w k' w'' hF hL => by
        have e1 := hu1F k w hF
        have e2 := hw'L k' w'' hL
        subst e1 e2
        exact core_hcSE K Pd E hfree hO A z hA P' hF hst1 hL hst2)
  obtain ⟨L', -, -, hTut, hctrl, -⟩ := hO.lift hfree L
  exact ⟨L', hTut hLT, hctrl _ (hLS trivial), hctrl _ (hLE trivial)⟩

theorem l2final_all (j : ℕ) : L2Final V j := by
  cases j with
  | zero => exact l2final_zero
  | succ j => exact l2final_succ j

end PDisc

end GNW
