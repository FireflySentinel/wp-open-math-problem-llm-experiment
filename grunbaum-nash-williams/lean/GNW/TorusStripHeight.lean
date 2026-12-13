module

public import GNW.TorusStripWalk
public import GNW.TorusDigraph

@[expose] public section

/-!
# 条带上的面高与 `f`、`g`、`h`（PROOF.md 3.2 的表、6.1）

用法（第 6 节、4.2、第 5 节都可用）：

* `InStrip X`：条带面 `X` 在条带 0 中（从 `L[0]` 可达）。`sshift w X`：平移。
* `IsHeight C ψ`：`ψ` 是平衡圈组 `C` 在普覆面上的面高（`exists_height` 的两条性质）。
  `PosCross S C`：`C` 在 `S` 的每个经过点正向穿过一次（紧围线时由 `tight_local` 得到）。
* 表：`IsHeight.lGap_succ`（`ψ L[k+1] = ψ L[k] + 1`），`IsHeight.rGap`（`ψ R_T[k] = ψ L[k] + [cls C, T]`），
  `IsHeight.sLip`（圈组的面高在条带上 1-Lipschitz）。规范化后 `h_A (L[i]) = i`、`h_A (R[j]) = j`、
  `h_B (L[i]) = i`、`h_B (R[j]) = j + d`（`T = a` 是 `A` 的圈的类）。
* `fL X = min_k (k + sdist L[k] X)`，`gR T X = min_k (k + 1 + sdist R_T[k] X)`，`hR T X = min (fL X) (gR T X)`。
  下界由任一在条带上 1-Lipschitz、在间隙上取给定值的函数给出（`fL_ge`、`gR_ge`）。
  `fL_lGap`、`gR_rGap`：在己侧间隙上取标号；`fL_lip`、`gR_lip`：1-Lipschitz；
  `fL_descent`、`gR_descent`：不在己侧间隙上的面有严格降一的邻面；`fL_shift`、`gR_shift`：按 `curveCls S`
  平移加 `n + 1`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)

/-! ## 条带 0 与平移 -/

/-- 条带 0：从 `L[0]` 可达的条带面。 -/
def InStrip (X : τ.SFace S) : Prop := (τ.stripGraph S).Reachable (τ.lGap S 0) X

/-- 条带面的平移。 -/
def sshift (w : ℤ × ℤ) (X : τ.SFace S) : τ.SFace S := (τ.shiftFace w X.1, X.2)

/-- 普覆面高（`exists_height` 的两条性质）。 -/
structure IsHeight (C : Finset D) (ψ : τ.cover.Face → ℤ) : Prop where
  rot : ∀ p : D × ℤ × ℤ, ψ (τ.cover.cornerFace (M.σ p.1, p.2)) =
    ψ (τ.cover.cornerFace p) + M.flow C (M.σ p.1)
  shift : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), ψ (τ.shiftFace w F) = ψ F + det (τ.cls C) w

/-- `C` 在 `S` 的每个经过点正向穿过一次。 -/
def PosCross (C : Finset D) : Prop := ∀ i, ∑ d ∈ S.sector i, M.flow C d = 1

/-! ## 辅助：普覆的面、平移、下标 -/

section Aux

variable {τ S}

lemma strip_cover_face_φ_pow (j : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ j) p) = τ.cover.face p :=
  (τ.cover.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma strip_cover_φ_pow (j : ℕ) (d : D) (z : ℤ × ℤ) :
    (τ.cover.φ ^ j) (d, z) = ((M.φ ^ j) d, z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply]
    refine Prod.ext ?_ ?_
    · show M.φ ((M.φ ^ j) d) = (M.φ ^ (j + 1)) d
      rw [pow_succ', Perm.mul_apply]
    · show z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d) + τ.ω ((M.φ ^ j) d) =
        z + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.φ ^ t) d)
      rw [Finset.sum_range_succ, add_assoc]

lemma strip_cover_α_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.cover.α (shift w p) = shift w (τ.cover.α p) := by
  refine Prod.ext rfl ?_
  show p.2 + w + τ.ω p.1 = p.2 + τ.ω p.1 + w
  abel

lemma strip_sface_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.sface S (shift w p) = τ.sshift S w (τ.sface S p) := rfl

lemma strip_shiftFace_neg (w : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace (-w) (τ.shiftFace w F) = F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w + -w = p.2
  abel

lemma strip_shiftFace_injective (w : ℤ × ℤ) : Injective (τ.shiftFace w) := fun F G h => by
  rw [← strip_shiftFace_neg w F, h, strip_shiftFace_neg]

lemma strip_sshift_neg (w : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S (-w) (τ.sshift S w X) = X :=
  Prod.ext (strip_shiftFace_neg w X.1) rfl

/-- 置换下不变的函数在同一轨道上取值相同（任意值域）。 -/
lemma strip_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y :=
  strip_sameCycle_invariant hv h

/-- 普覆的面投影到原面。 -/
lemma strip_cover_face_proj {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) :
    M.face p.1 = M.face q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1)
    (fun r => by simp only [cover_φ_apply]; exact M.face_φ r.1)
    ((τ.cover.face_eq_iff _ _).1 h)

/-- 普覆的面上 `z - G d` 不变（`G` 是面势）。 -/
lemma strip_cover_face_inv {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) : p.2 - G p.1 = q.2 - G q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1)
    (fun r => by simp only [cover_φ_apply, hG]; abel) ((τ.cover.face_eq_iff _ _).1 h)

lemma sIdx_eq_iff {k l : ℤ} : sIdx n k = sIdx n l ↔ k % ((n : ℤ) + 1) = l % ((n : ℤ) + 1) := by
  rw [Fin.ext_iff, ← sIdx_val, ← sIdx_val, Nat.cast_inj]

lemma sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  rw [sIdx_eq_iff]
  have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
  rwa [one_mul] at this

lemma sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', ← Nat.cast_inj (R := ℤ), sIdx_val]
  push_cast
  rw [sIdx_val]
  exact Int.add_emod k 1 _

lemma sIdx_fin (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma emod_succ_cases (k : ℤ) :
    ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) ∧
        (k + 1) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) + 1 ∧ k % ((n : ℤ) + 1) + 1 < (n : ℤ) + 1) ∨
      ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 ∧ (k + 1) % ((n : ℤ) + 1) = 0 ∧
        k % ((n : ℤ) + 1) + 1 = (n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  have hr1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ hN
  have hqr : k % ((n : ℤ) + 1) + ((n : ℤ) + 1) * (k / ((n : ℤ) + 1)) = k :=
    Int.emod_add_mul_ediv k _
  rcases lt_or_eq_of_le (show k % ((n : ℤ) + 1) + 1 ≤ (n : ℤ) + 1 by omega) with hlt | heq
  · left
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := k % ((n : ℤ) + 1) + 1)
      (q := k / ((n : ℤ) + 1)) hN).2 ⟨by linear_combination hqr, by omega, hlt⟩
    exact ⟨h1, h2, hlt⟩
  · right
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := 0)
      (q := k / ((n : ℤ) + 1) + 1) hN).2 ⟨by linear_combination hqr - heq, le_refl _, hN⟩
    exact ⟨h1, h2, heq⟩

end Aux

variable {τ S}

lemma IsHeight.add_const {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (c : ℤ) :
    τ.IsHeight C (fun F => ψ F + c) :=
  ⟨fun p => by simp only [h.rot p]; ring, fun F w => by simp only [h.shift F w]; ring⟩

variable (τ S)

lemma sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  unfold sPos
  rcases emod_succ_cases (n := n) k with ⟨h1, h2, hlt⟩ | ⟨h1, h2, heq⟩
  · have e : sIdx n (((k % ((n : ℤ) + 1)).toNat : ℕ) : ℤ) = sIdx n k := by
      rw [Int.toNat_of_nonneg hr0, sIdx_eq_iff, Int.emod_emod]
    rw [h1, h2, show (k % ((n : ℤ) + 1) + 1).toNat = (k % ((n : ℤ) + 1)).toNat + 1 by omega,
      Finset.sum_range_succ, e]
    abel
  · have hn : (k % ((n : ℤ) + 1)).toNat = n := by omega
    have e : sIdx n k = sIdx n ((n : ℕ) : ℤ) := by
      rw [sIdx_eq_iff, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (n : ℤ)) (by omega)]
      omega
    rw [h1, h2, hn, e]
    simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero, add_smul, one_smul]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n]
    unfold curveCls
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) (n + 1)]
    simp only [sIdx_fin]

lemma sPos_add (k : ℤ) : τ.sPos S (k + (n + 1)) = τ.sPos S k + τ.curveCls S := by
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  unfold sPos
  have h1 : (k + ((n : ℤ) + 1)) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 := by
    have := Int.add_mul_ediv_right k 1 hN
    rwa [one_mul] at this
  have h2 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h1, h2, add_smul, one_smul]
  abel

/-! ## 平移是条带图的自同构 -/

section Shift

variable {τ S}

lemma stripGraph_adj_sshift_of (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) := by
  obtain ⟨hne, p, q, hpq, hX, hY⟩ := h
  refine ⟨fun h' => hne ?_, shift w p, shift w q, ⟨?_, hpq.2⟩, ?_, ?_⟩
  · rw [← strip_sshift_neg w X, h', strip_sshift_neg]
  · show p.2 + w = q.2 + w
    rw [hpq.1]
  · rcases hX with rfl | rfl
    · exact Or.inl (strip_sface_shift w p).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]
  · rcases hY with rfl | rfl
    · exact Or.inl (strip_sface_shift w q).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]

/-- 平移作为条带图的同态。 -/
def sshiftHom (w : ℤ × ℤ) : τ.stripGraph S →g τ.stripGraph S where
  toFun := τ.sshift S w
  map_rel' h := stripGraph_adj_sshift_of w h

lemma sshiftHom_apply (w : ℤ × ℤ) (X : τ.SFace S) :
    sshiftHom (τ := τ) (S := S) w X = τ.sshift S w X := rfl

lemma Reachable.sshift (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
  have := h.map (sshiftHom (τ := τ) (S := S) w)
  simpa only [sshiftHom_apply] using this

lemma sdist_sshift_le (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) ≤ τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  unfold sdist
  rw [← hp]
  have := SimpleGraph.dist_le (p.map (sshiftHom (τ := τ) (S := S) w))
  rw [SimpleGraph.Walk.length_map] at this
  simpa only [sshiftHom_apply] using this

end Shift

variable {τ S}

lemma stripGraph_adj_sshift (w : ℤ × ℤ) {X Y : τ.SFace S} :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) ↔ (τ.stripGraph S).Adj X Y := by
  refine ⟨fun h => ?_, stripGraph_adj_sshift_of w⟩
  have := stripGraph_adj_sshift_of (-w) h
  rwa [strip_sshift_neg, strip_sshift_neg] at this

lemma sdist_sshift (w : ℤ × ℤ) (X Y : τ.SFace S) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) = τ.sdist S X Y := by
  by_cases h : (τ.stripGraph S).Reachable X Y
  · apply le_antisymm (sdist_sshift_le w h)
    have := sdist_sshift_le (-w) (Reachable.sshift w h)
    rwa [strip_sshift_neg, strip_sshift_neg] at this
  · have h' : ¬ (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
      intro h'
      apply h
      have := Reachable.sshift (-w) h'
      rwa [strip_sshift_neg, strip_sshift_neg] at this
    unfold sdist
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h']

lemma lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.cut.cornerFace (S.outC 0) := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = _
  rw [CMap.cornerFace_eq, VFCurve.cut_α, CMap.face_eq_iff]
  exact VFCurve.cut_sameCycle_outC hS _ _

lemma rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.cut.cornerFace (S.inC 0) := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = _
  rw [← VFCurve.cut_cornerFace_inC_eq_face hS]
  exact VFCurve.cut_cornerFace_inC hS _ _

lemma rGap_fst (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).1 = τ.shiftFace T (τ.lGap S k).1 := by
  show τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k + T) =
    τ.shiftFace T (τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)))
  rw [shiftFace_face, ← strip_cover_α_shift, τ.cover.face_α_eq_face_σ]
  rfl

lemma lGap_add (k : ℤ) : τ.lGap S (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.lGap S k) := by
  unfold lGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift, ← strip_cover_α_shift]
  rfl

lemma rGap_add (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S T (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.rGap S T k) := by
  unfold rGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift]
  show τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + τ.curveCls S + T) =
    τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T + τ.curveCls S)
  rw [add_right_comm]

/-! ## 相邻间隙 -/

/-- `L[k]` 的普覆面：也是第 `k+1` 个经过点处 `σ (inC)` 左侧的面。 -/
lemma lGap_fst_eq (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  have e1 : (τ.lGap S k).1 = τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k) := by
    show τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) = _
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  have e2 : (τ.cover.φ ^ S.segLen (sIdx n k)) (M.σ (S.outC (sIdx n k)), τ.sPos S k) =
      (M.σ (S.inC (sIdx n k + 1)), τ.sPos S k + τ.segDisp S (sIdx n k)) := by
    rw [strip_cover_φ_pow, S.pow_segLen]
    rfl
  rw [e1, sPos_succ, sIdx_succ, ← e2, strip_cover_face_φ_pow]

lemma lGap_witness (hS : S.IsSimple) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.lGap S k) p ∧ τ.SAt S (τ.lGap S (k + 1)) q := by
  refine ⟨(M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)),
    (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)), ⟨rfl, ?_⟩, Or.inl ?_, Or.inr rfl⟩
  · have h : S.cut.σ.SameCycle (S.outC (sIdx n (k + 1))) (S.cut.σ (S.outC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rw [VFCurve.cut_σ_outC hS] at h
    exact h.symm
  · refine Prod.ext (lGap_fst_eq k) ?_
    rw [lGap_snd hS]
    show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
    rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
    exact VFCurve.cut_cornerFace_outC hS _ _

lemma rGap_witness (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.rGap S T k) p ∧ τ.SAt S (τ.rGap S T (k + 1)) q := by
  refine ⟨(S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T),
    (M.σ (S.outC (sIdx n (k + 1))), τ.sPos S (k + 1) + T), ⟨rfl, ?_⟩, Or.inr ?_, Or.inl rfl⟩
  · have h : S.cut.σ.SameCycle (S.inC (sIdx n (k + 1))) (S.cut.σ (S.inC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rwa [VFCurve.cut_σ_inC hS] at h
  · refine Prod.ext ?_ ?_
    · rw [rGap_fst, lGap_fst_eq]
      show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
        τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
      rw [τ.cover.face_α_eq_face_σ]
      rfl
    · rw [rGap_snd hS]
      exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)

/-- `n = 0` 且 `curveCls S = 0` 以外，相邻两个 `L` 间隙的普覆面不同。 -/
lemma lGap_fst_ne (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.lGap S k).1 ≠ (τ.lGap S (k + 1)).1 := by
  intro h
  have h' : τ.cover.face (M.α (S.outC (sIdx n k)), τ.sPos S k + τ.ω (S.outC (sIdx n k))) =
      τ.cover.face (M.α (S.outC (sIdx n (k + 1))),
        τ.sPos S (k + 1) + τ.ω (S.outC (sIdx n (k + 1)))) := h
  have hf := strip_cover_face_proj h'
  dsimp only at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hi := hS.2 hf
  have hn : n = 0 := by
    have hm := sIdx_eq_iff.1 hi
    rcases emod_succ_cases (n := n) k with ⟨-, h2, -⟩ | ⟨-, h2, heq⟩
    · omega
    · omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hz := strip_cover_face_inv hG h'
  dsimp only at hz
  rw [← hi, sPos_succ] at hz
  have hseg : τ.segDisp S (sIdx n k) = 0 := by linear_combination -hz
  apply hΓ
  have hall : ∀ i : Fin (n + 1), i = sIdx n k := fun i =>
    Fin.ext (by have := i.isLt; have := (sIdx n k).isLt; omega)
  unfold curveCls
  rw [Finset.sum_eq_single (sIdx n k) (fun i _ hi' => absurd (hall i) hi')
    (fun h0 => absurd (Finset.mem_univ _) h0)]
  exact hseg

/-- 相邻两个 `L` 间隙在第 `k+1` 个经过点的 `L` 份处相邻。 -/
lemma lGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.lGap S k) (τ.lGap S (k + 1)) :=
  ⟨fun h => lGap_fst_ne hS hΓ k (congrArg Prod.fst h), lGap_witness hS k⟩

lemma rGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  refine ⟨fun h => ?_, rGap_witness hS T k⟩
  have h1 := congrArg Prod.fst h
  rw [rGap_fst, rGap_fst] at h1
  exact lGap_fst_ne hS hΓ k (strip_shiftFace_injective T h1)

lemma lGap_reach_succ (hS : S.IsSimple) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.lGap S k) (τ.lGap S (k + 1)) := by
  by_cases h : τ.lGap S k = τ.lGap S (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, lGap_witness hS k⟩

lemma rGap_reach_succ (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  by_cases h : τ.rGap S T k = τ.rGap S T (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, rGap_witness hS T k⟩

lemma inStrip_lGap (hS : S.IsSimple) (k : ℤ) : τ.InStrip S (τ.lGap S k) := by
  unfold InStrip
  induction k using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih => exact ih.trans (lGap_reach_succ hS _)
  | pred i ih =>
    have h := lGap_reach_succ (τ := τ) hS (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact ih.trans h.symm

lemma InStrip.of_adj {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    τ.InStrip S Y :=
  SimpleGraph.Reachable.trans hX h.reachable

lemma InStrip.sshift_curveCls (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.InStrip S (τ.sshift S (τ.curveCls S) X) := by
  have h1 := Reachable.sshift (τ.curveCls S) hX
  rw [← lGap_add] at h1
  exact SimpleGraph.Reachable.trans (inStrip_lGap hS _) h1

/-! ## 面高的表 -/

lemma IsHeight.lGap_succ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S (k + 1)).1 = ψ (τ.lGap S k).1 + 1 := by
  have e1 : (τ.lGap S k).1 = τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    lGap_fst_eq k
  have e2 : (τ.lGap S (k + 1)).1 =
      τ.cover.cornerFace (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    (τ.cover.cornerFace_eq _).symm
  rw [e1, e2, ← S.pow_sectorLen (sIdx n (k + 1))]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen (sIdx n (k + 1))) (S.inC (sIdx n (k + 1))),
      τ.sPos S (k + 1))) = ψ (τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1))) +
      ∑ j ∈ Finset.range (S.sectorLen (sIdx n (k + 1))),
        M.flow C ((M.σ ^ (j + 1)) (S.inC (sIdx n (k + 1)))) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, τ.sPos S (k + 1))))
      (h := M.flow C) (fun c => hC.rot (c, τ.sPos S (k + 1))) _ _
  rw [hP, ← S.sum_sector (M.flow C) (sIdx n (k + 1)), hpos (sIdx n (k + 1))]

lemma IsHeight.rGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (T : ℤ × ℤ)
    (k : ℤ) : ψ (τ.rGap S T k).1 = ψ (τ.lGap S k).1 + det (τ.cls C) T := by
  rw [rGap_fst, hC.shift]

/-- 圈组的流量沿一个顶点的部分和的绝对值至多一。 -/
lemma strip_abs_flow_partial {C : Finset D} (hC : M.IsFamily C) {P : D → ℤ}
    (hP : ∀ c, P (M.σ c) = P c + M.flow C (M.σ c)) {c c' : D} (h : M.vert c = M.vert c') :
    |P c' - P c| ≤ 1 := by
  classical
  have hex : ∃ t : ℕ, (M.σ ^ t) c = c' := ((M.vert_eq_iff _ _).1 h).exists_nat_pow_eq
  have ht : (M.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (M.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' hP (Nat.find hex) c
  rw [ht] at hpot
  have hinj : Set.InjOn (fun j => (M.σ ^ (j + 1)) c) (Finset.range (Nat.find hex) : Set ℕ) := by
    have key : ∀ a b, a < b → b < Nat.find hex → (M.σ ^ (a + 1)) c = (M.σ ^ (b + 1)) c → False := by
      intro a b hab hb heq
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have h1 : (M.σ ^ (p + 1)) c = c := by
        have : (M.σ ^ (a + 1)) ((M.σ ^ (p + 1)) c) = (M.σ ^ (a + 1)) c := by
          rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
        exact (M.σ ^ (a + 1)).injective this
      have h2 : (M.σ ^ (Nat.find hex - (p + 1))) c = c' := by
        have : (M.σ ^ Nat.find hex) c = (M.σ ^ (Nat.find hex - (p + 1))) ((M.σ ^ (p + 1)) c) := by
          rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
        rw [h1] at this; rw [← this]; exact ht
      exact hmin _ (by omega) h2
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b hlt hb hab
    · exact key b a hlt ha hab.symm
  set T := (Finset.range (Nat.find hex)).image (fun j => (M.σ ^ (j + 1)) c) with hT
  have hsum : ∑ j ∈ Finset.range (Nat.find hex), M.flow C ((M.σ ^ (j + 1)) c) =
      ∑ d ∈ T, M.flow C d := (Finset.sum_image hinj).symm
  have hTv : ∀ d ∈ T, M.vert d = M.vert c := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hflow : ∑ d ∈ T, M.flow C d =
      ((T.filter (· ∈ C)).card : ℤ) - (T.filter (fun d => M.α d ∈ C)).card := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (T.filter (· ∈ C)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hC.out_le (M.vert c))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hTv d hd.1⟩
  have h2 : (T.filter (fun d => M.α d ∈ C)).card ≤ 1 := by
    rw [← Finset.card_image_of_injective _ M.α.injective]
    refine le_trans (Finset.card_le_card ?_) (hC.in_le (M.vert c))
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hd.2, ?_⟩
    show M.vert (M.α (M.α d)) = M.vert c
    rw [M.α_α']
    exact hTv d hd.1
  rw [hpot, add_sub_cancel_left, hsum, hflow, abs_le]
  constructor <;> omega

/-- 在条带顶点处的条带面是该顶点某个角的普覆面。 -/
lemma strip_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · rw [← M.vert_σ (M.σ.symm p.1), Equiv.apply_symm_apply]
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply]
      simp
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩

/-- 圈组的面高在条带上 1-Lipschitz。 -/
lemma IsHeight.sLip {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hCf : M.IsFamily C) : τ.SLip S ψ := by
  intro X Y hXY
  obtain ⟨-, p, q, hpq, hX, hY⟩ := hXY
  obtain ⟨c, hc, hcX⟩ := strip_sAt_corner hX
  obtain ⟨c', hc', hcY⟩ := strip_sAt_corner hY
  have hv : M.vert p.1 = M.vert q.1 :=
    strip_sameCycle_inv (VFCurve.strip_vert_cut_σ (S := S)) hpq.2
  rw [hcX, hcY, ← hpq.1, abs_sub_comm]
  exact strip_abs_flow_partial (P := fun x => ψ (τ.cover.cornerFace (x, p.2))) hCf
    (fun x => hC.rot (x, p.2)) (hc.trans (hv.trans hc'.symm))

/-! ## `f`、`g`、`h` -/

variable (τ S)

/-- `f X = min_k (k + D(L[k], X))`。 -/
noncomputable def fL (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + τ.sdist S (τ.lGap S k) X}

/-- `g X = min_k (k + 1 + D(R_T[k], X))`。 -/
noncomputable def gR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + 1 + τ.sdist S (τ.rGap S T k) X}

/-- `h = min (f, g)`。 -/
noncomputable def hR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ := min (τ.fL S X) (τ.gR S T X)

/-- 一般的 `min_k (a k + D(G k, X))`（`fL`、`gR` 的共同形式）。 -/
noncomputable def mdist (a : ℤ → ℤ) (G : ℤ → τ.SFace S) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}

variable {τ S}

/-! ### 一般的 `mdist` -/

section MDist

lemma SLip.abs_le_length {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (p : (τ.stripGraph S).Walk X Y) : |χ X.1 - χ Y.1| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons U V W h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    have h1 := hχ U V h
    calc |χ U.1 - χ W.1| ≤ |χ U.1 - χ V.1| + |χ V.1 - χ W.1| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

lemma SLip.le_dist {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (hr : (τ.stripGraph S).Reachable X Y) : χ Y.1 ≤ χ X.1 + τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h := hχ.abs_le_length p
  rw [hp] at h
  have := (abs_le.1 h).1
  unfold sdist
  linarith

variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG

theorem mdist_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.mdist S a G X = a k + τ.sdist S (G k) X) ∧
      ∀ k, τ.mdist S a G X ≤ a k + τ.sdist S (G k) X := by
  have hbdd : BddBelow {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X} := by
    refine ⟨χ X.1, ?_⟩
    rintro v ⟨k, rfl⟩
    have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
    rw [hχG k] at this
    exact this
  have hne : {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}.Nonempty := ⟨_, 0, rfl⟩
  exact ⟨Int.csInf_mem hne hbdd, fun k => csInf_le hbdd ⟨k, rfl⟩⟩

theorem mdist_ge {X : τ.SFace S} (hX : τ.InStrip S X) : χ X.1 ≤ τ.mdist S a G X := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  rw [hk]
  have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
  rw [hχG k] at this
  exact this

theorem mdist_G (k : ℤ) : τ.mdist S a G (G k) = a k := by
  apply le_antisymm
  · have := (mdist_spec hG hχ hχG (hG k)).2 k
    simpa [sdist] using this
  · have := mdist_ge hG hχ hχG (hG k)
    rwa [hχG k] at this

theorem mdist_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.mdist S a G X - τ.mdist S a G Y| ≤ 1 := by
  have key : ∀ {U V : τ.SFace S}, τ.InStrip S U → (τ.stripGraph S).Adj U V →
      τ.mdist S a G V ≤ τ.mdist S a G U + 1 := by
    intro U V hU hUV
    obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hU
    have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hU hUV)).2 k
    have h2 : τ.sdist S (G k) V ≤ τ.sdist S (G k) U + 1 := by
      have := hUV.reachable.dist_triangle_right (G k)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hUV] at this
      exact this
    have h2' : (τ.sdist S (G k) V : ℤ) ≤ τ.sdist S (G k) U + 1 := by exact_mod_cast h2
    rw [hk]
    linarith
  rw [abs_le]
  constructor <;> linarith [key hX h, key (InStrip.of_adj hX h) h.symm]

theorem mdist_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ G k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.mdist S a G Y = τ.mdist S a G X - 1 := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  have hr : (τ.stripGraph S).Reachable X (G k) := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hX) (hG k)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (hne k) p
  refine ⟨Y, hXY, le_antisymm ?_ ?_⟩
  · have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hX hXY)).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have h2' : (τ.sdist S (G k) Y : ℤ) ≤ p'.length := by exact_mod_cast h2
    rw [hk, h3]
    push_cast
    linarith
  · have := mdist_lip hG hχ hχG hX hXY
    rw [abs_le] at this
    linarith [this.2]

theorem mdist_shift (c : ℤ × ℤ) (N : ℤ) (hGs : ∀ k, G (k + N) = τ.sshift S c (G k))
    (has : ∀ k, a (k + N) = a k + N) {X : τ.SFace S} (hX : τ.InStrip S X)
    (hX' : τ.InStrip S (τ.sshift S c X)) :
    τ.mdist S a G (τ.sshift S c X) = τ.mdist S a G X + N := by
  obtain ⟨⟨k, hk⟩, hle⟩ := mdist_spec hG hχ hχG hX
  obtain ⟨⟨k', hk'⟩, hle'⟩ := mdist_spec hG hχ hχG hX'
  apply le_antisymm
  · have := hle' (k + N)
    rw [hGs, sdist_sshift, has] at this
    rw [hk]
    linarith
  · have := hle (k' - N)
    have e1 := hGs (k' - N)
    rw [sub_add_cancel] at e1
    have e2 := has (k' - N)
    rw [sub_add_cancel] at e2
    rw [hk', e1, sdist_sshift, e2]
    linarith

end MDist

section F

variable (hS : S.IsSimple) {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ)
  (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
include hS hψ hψL

theorem fL_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.fL S X = k + τ.sdist S (τ.lGap S k) X) ∧
      ∀ k, τ.fL S X ≤ k + τ.sdist S (τ.lGap S k) X :=
  mdist_spec (a := fun k => k) (inStrip_lGap hS) hψ hψL hX

/-- 下界：任一在条带上 1-Lipschitz、在 `L[k]` 上取 `k` 的函数都不超过 `f`。 -/
theorem fL_ge {X : τ.SFace S} (hX : τ.InStrip S X) : ψ X.1 ≤ τ.fL S X :=
  mdist_ge (a := fun k => k) (inStrip_lGap hS) hψ hψL hX

theorem fL_lGap (k : ℤ) : τ.fL S (τ.lGap S k) = k :=
  mdist_G (a := fun k => k) (inStrip_lGap hS) hψ hψL k

theorem fL_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.fL S X - τ.fL S Y| ≤ 1 :=
  mdist_lip (a := fun k => k) (inStrip_lGap hS) hψ hψL hX h

theorem fL_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.lGap S k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.fL S Y = τ.fL S X - 1 :=
  mdist_descent (a := fun k => k) (inStrip_lGap hS) hψ hψL hX hne

theorem fL_shift {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.fL S (τ.sshift S (τ.curveCls S) X) = τ.fL S X + (n + 1) :=
  mdist_shift (a := fun k => k) (inStrip_lGap hS) hψ hψL (τ.curveCls S) ((n : ℤ) + 1)
    lGap_add (fun _ => rfl) hX (InStrip.sshift_curveCls hS hX)

end F

section G

variable (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
  {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
include hS hR0 hφ hφR

lemma strip_sLip_add_one : τ.SLip S (fun F => φ F + 1) := fun X Y h => by
  show |φ X.1 + 1 - (φ Y.1 + 1)| ≤ 1
  rw [show φ X.1 + 1 - (φ Y.1 + 1) = φ X.1 - φ Y.1 by ring]
  exact hφ X Y h

lemma strip_rGap_add_one : ∀ k, (fun F => φ F + 1) (τ.rGap S T k).1 = (fun k : ℤ => k + 1) k :=
  fun k => by
    show φ (τ.rGap S T k).1 + 1 = k + 1
    rw [hφR]

theorem gR_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.gR S T X = k + 1 + τ.sdist S (τ.rGap S T k) X) ∧
      ∀ k, τ.gR S T X ≤ k + 1 + τ.sdist S (τ.rGap S T k) X :=
  mdist_spec (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX

theorem gR_ge {X : τ.SFace S} (hX : τ.InStrip S X) : φ X.1 + 1 ≤ τ.gR S T X :=
  mdist_ge (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX

theorem gR_rGap (k : ℤ) : τ.gR S T (τ.rGap S T k) = k + 1 :=
  mdist_G (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) k

theorem gR_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.gR S T X - τ.gR S T Y| ≤ 1 :=
  mdist_lip (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX h

theorem gR_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.rGap S T k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.gR S T Y = τ.gR S T X - 1 :=
  mdist_descent (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX hne

theorem gR_shift (hT : det T (τ.curveCls S) = 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.gR S T (τ.sshift S (τ.curveCls S) X) = τ.gR S T X + (n + 1) :=
  mdist_shift (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) (τ.curveCls S) ((n : ℤ) + 1) (rGap_add T)
    (fun k => by ring) hX (InStrip.sshift_curveCls hS hX)

end G

/-- `h` 的上界由 `f`、`g` 的下界给出：在条带上 1-Lipschitz、`L[k]` 上取 `k`、`R_T[k]` 上取 `k + 1` 的函数
不超过 `h`。 -/
theorem le_hR (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) (hχL : ∀ k, χ (τ.lGap S k).1 = k)
    (hχR : ∀ k, χ (τ.rGap S T k).1 = k + 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    χ X.1 ≤ τ.hR S T X := by
  have hφ : τ.SLip S (fun F => χ F - 1) := fun X Y h => by
    show |χ X.1 - 1 - (χ Y.1 - 1)| ≤ 1
    rw [show χ X.1 - 1 - (χ Y.1 - 1) = χ X.1 - χ Y.1 by ring]
    exact hχ X Y h
  have hφR : ∀ k, (fun F => χ F - 1) (τ.rGap S T k).1 = k := fun k => by
    show χ (τ.rGap S T k).1 - 1 = k
    rw [hχR]
    ring
  have h1 := fL_ge hS hχ hχL hX
  have h2 := gR_ge hS hR0 hφ hφR hX
  unfold hR
  refine le_min h1 ?_
  have : χ X.1 - 1 + 1 ≤ τ.gR S T X := h2
  linarith

/-- `L` 间隙上 `f = k < g`：用一个在两侧间隙上都取 `k` 的 1-Lipschitz 函数（如 `h_A`）。 -/
theorem fL_lt_gR_lGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφL : ∀ k, φ (τ.lGap S k).1 = k)
    (hφR : ∀ k, φ (τ.rGap S T k).1 = k) (k : ℤ) :
    τ.fL S (τ.lGap S k) = k ∧ k + 1 ≤ τ.gR S T (τ.lGap S k) := by
  refine ⟨fL_lGap hS hφ hφL k, ?_⟩
  have := gR_ge hS hR0 hφ hφR (inStrip_lGap hS k)
  rwa [hφL] at this

/-- `R` 间隙上 `g = k + 1 < f`：用一个 `L[k]` 上取 `k`、`R[k]` 上不小于 `k + 2` 的 1-Lipschitz 函数
（如 `d ≥ 2` 时的 `h_B`）。 -/
theorem gR_lt_fL_rGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    (hψR : ∀ k, k + 2 ≤ ψ (τ.rGap S T k).1) (k : ℤ) :
    τ.gR S T (τ.rGap S T k) = k + 1 ∧ k + 2 ≤ τ.fL S (τ.rGap S T k) := by
  refine ⟨gR_rGap hS hR0 hφ hφR k, ?_⟩
  exact le_trans (hψR k) (fL_ge hS hψ hψL (hR0 k))

end GNW.CMap.TorusCoords
