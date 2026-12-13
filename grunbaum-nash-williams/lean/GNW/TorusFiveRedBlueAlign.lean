module

public import GNW.TorusFiveRedBlueLift
public import GNW.TorusFiveRedBlueCyl

@[expose] public section

/-!
# 盘的段与条带间隙的对齐（PROOF.md (3)：真区里 `p_i`、`q_i` 是 `L_i`、`R_i`）

`A`、`B` 是 `S` 的紧圈组，`cls A − cls B = cls S`，`det T (cls S) = 1`，`CA` 带 `APos A`，`CD` 是它的盘。

* `CylDisc.copy_flow`：端点 `j` 那一份上 `A` 的流量之和：高份 `1`、低份 `−1`、混合份 `0`（`copyVal`）。
* `CylDisc.height_step`、`height_gap`：段的提升上 `ψ_A` 逐个端点增加该份的流量和，于是 `ψ_A (λ (gap j)) = κ + stripVal j`。
* `CylDisc.exists_align`：取提升使之落在条带 0，则真区里 `gap (i−1) ↦ L[c+i]`、
  `gap (2Kk+e1−1−j) ↦ R_T[c+j−σ]`（`σ = [cls A, T]`）。`L` 侧用 `InStripD.eq_shift`；`R` 侧的平移 `T'` 由
  `ψ_A − ψ_B − g` 在条带 0 上为常数（GNW/TorusFiveRedBlueCyl.lean）与洞差 `g hOut − g hIn = 1` 得 `det T' Γ = 1`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-! ## 下标、位置与间隙 -/

namespace TorusCoords

variable {τ : M.TorusCoords}

lemma rba_sIdx_add_mul (k t : ℤ) : sIdx n (k + t * (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + t * (n + 1))
  have h2 := sIdx_val n k
  rw [Int.add_mul_emod_self_right] at h1
  exact_mod_cast h1.trans h2.symm

lemma rba_sIdx_fin (q : Fin (n + 1)) : sIdx n (q.val : ℤ) = q := by
  apply Fin.ext
  have h1 := sIdx_val n (q.val : ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by have := q.isLt; omega)] at h1
  exact_mod_cast h1

lemma rba_sPos_add_mul (k t : ℤ) :
    τ.sPos S (k + t * (n + 1)) = τ.sPos S k + t • τ.curveCls S := by
  unfold sPos
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hN, add_smul]
  abel

lemma rba_lGap_of_pos (k t : ℤ) :
    τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k + t • τ.curveCls S)) =
      τ.lGap S (k + t * (n + 1)) := by
  unfold lGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul]

lemma rba_rGap_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq, shiftFace_face]
    show τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = _
    rw [← τ.cover.cornerFace_eq]
    rfl
  · rw [rGap_snd hS]
    show S.cut.face (M.α (S.inC (sIdx n (k + 1)))) = S.cut.cornerFace (S.inC 0)
    rw [← VFCurve.cut_cornerFace_inC hS (sIdx n (k + 1)) 0]
    exact (S.cut.cornerFace_eq _).symm

lemma rba_rGap_shift (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S (T + t • τ.curveCls S) k = τ.rGap S T (k + t * (n + 1)) := by
  unfold rGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul,
    show τ.sPos S k + (T + t • τ.curveCls S) = τ.sPos S k + t • τ.curveCls S + T by abel]

lemma rba_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S k).1 = ψ (τ.lGap S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hC.lGap_succ hS hpos, ih]; ring
  | pred k ih =>
    have h := hC.lGap_succ hS hpos (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at h
    linarith

lemma rba_decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h

end TorusCoords

/-! ## 端点那一份上的流量 -/

/-- 端点 `j` 那一份上 `A` 的流量之和：高份 `1`，混合份 `0`，低份 `−1`。 -/
def copyVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then 1 else if j < Kk + e1 then 0 else if j < 2 * Kk + e1 then -1 else 0

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma hHL {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)

theorem copy_flow {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), M.flow A y =
      copyVal CD.Kk CD.e1 j.val := by
  classical
  have hsplit : CA.Split (CD.c (-j)) := CD.term_split _
  -- `A` 在该原顶点的出边 `dp` 与入边 `e`
  obtain ⟨dp, hdpA, hdpv⟩ : ∃ dp ∈ A, M.vert dp = M.vert (CD.c (-j)) := by
    rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
    · obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
      exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans hi.symm⟩
    · have hvk : M.vert (CD.c (-j)) = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq hk
      by_cases hS0 : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hS0
        obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
        exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans (hi.symm.trans hvk.symm)⟩
      · push Not at hS0
        obtain ⟨d, hdA, hdv⟩ := hpos.2.2 k hS0
        exact ⟨d, hdA, VFCurve.vert_eq_of_cut_vert_eq (hdv.trans hk.symm)⟩
  obtain ⟨e, heA, hev⟩ : ∃ e ∈ A, M.head e = M.vert (CD.c (-j)) :=
    (hA.exists_head_iff _).2 ⟨dp, hdpA, hdpv⟩
  have hHdp : CA.High dp :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 dp hdpA hi,
     fun k hk => hpos.1 k dp hdpA hk⟩
  have hLe : CA.Low (M.α e) :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e heA hi,
     fun k hk => hpos.2.1 k e heA hk⟩
  have hsdp : CA.Split dp := (CA.split_iff_of_vert_eq hdpv).2 hsplit
  have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq hev).2 hsplit
  -- 流量逐点
  have hflow : ∀ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
      M.flow A y = (if y = dp then 1 else 0) - (if y = M.α e then 1 else 0) := by
    intro y hy
    have hyv : M.vert y = M.vert (CD.c (-j)) :=
      CA.vert_eq_of_disc_vert_eq (Finset.mem_filter.1 hy).2
    unfold CMap.flow
    congr 1
    · by_cases h : y = dp
      · rw [ite_eq_left (h ▸ hdpA), ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right]
        intro hyA
        exact h (hA.out_unique hyA hdpA (hyv.trans hdpv.symm))
    · by_cases h : y = M.α e
      · rw [ite_eq_left (by rw [h, M.α_α']; exact heA), ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right]
        intro hyA
        apply h
        have := hA.in_unique hyA heA (by
          show M.vert (M.α (M.α y)) = M.head e
          rw [M.α_α', hyv, hev])
        rw [← this, M.α_α']
  rw [Finset.sum_congr rfl hflow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold copyVal
  by_cases h1 : j.val < CD.Kk
  · rw [ite_eq_left h1, ite_eq_left (CD.high_all j h1 dp hdpv hHdp), ite_eq_right]
    · norm_num
    · intro hin
      exact hHL hse (CD.high j h1 _ hin) hLe
  rw [ite_eq_right h1]
  by_cases h2 : j.val < CD.Kk + CD.e1
  · rw [ite_eq_left h2, ite_eq_right, ite_eq_right]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).1 hHdp
  rw [ite_eq_right h2]
  by_cases h3 : j.val < 2 * CD.Kk + CD.e1
  · rw [ite_eq_left h3, ite_eq_right, ite_eq_left (CD.low_all j (by omega) h3 (M.α e) hev hLe)]
    · norm_num
    · intro hin
      exact hHL hsdp hHdp (CD.low j (by omega) h3 _ hin)
  · rw [ite_eq_right h3, ite_eq_right, ite_eq_right]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).1 hHdp

/-! ## 段的提升上的面高 -/

variable {τ : M.TorusCoords}

/-- 一份上 `disc.σ` 是置换，求和不变。 -/
lemma sum_copy_σ (j : Fin (CD.m' + 1)) (f : D → ℤ) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f (CA.disc.σ y) =
      ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f y := by
  refine Finset.sum_nbij' (CA.disc.σ) (CA.disc.σ.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [CA.disc.vert_σ]; exact ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := CA.disc.vert_σ (CA.disc.σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]; exact ha
  · intro a _; simp
  · intro a _; simp

/-- **段的提升上 `ψ` 逐个端点增加该份的流量和**。 -/
theorem height_step (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {A : Finset D}
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) (j : Fin (CD.m' + 1)) :
    ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 =
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (j - 1 : Fin (CD.m' + 1)))).1 +
        ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
          M.flow A y := by
  classical
  have hcv := CD.hcv
  rw [CD.faceLift_gap' L hS hMs hZ j, CD.faceLift_gap L hS hMs hZ (j - 1),
    show -(j - 1) - 1 = -j by rw [neg_sub, sub_sub_cancel_left]]
  set z := L.P (CA.disc.vert (CD.c (-j))) with hz
  set x₀ := CA.disc.σ (CD.c (-j)) with hx₀
  have hpt0 : L.pt x₀ = (x₀, z) := by
    show (x₀, L.P (CA.disc.vert x₀)) = (x₀, z)
    rw [hx₀, CA.disc.vert_σ]
  have hptc : L.pt (CD.c (-j)) = (CD.c (-j), z) := rfl
  rw [hpt0, hptc]
  show ψ (τ.cover.face (τ.cover.α (CD.c (-j), z))) = ψ (τ.cover.face (x₀, z)) + _
  rw [← τ.cover.cornerFace_eq]
  -- `H y = ψ (cornerFace (y, z))`
  set H : D → ℤ := fun y => ψ (τ.cover.cornerFace (y, z)) with hH
  have hHσ : ∀ y, H (M.σ y) = H y + M.flow A (M.σ y) := fun y => hψ.rot (y, z)
  set C := Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))) with hC
  have hcC : CD.c (-j) ∈ C := by simp [hC]
  have hterm : ∀ y ∈ C, y ≠ CD.c (-j) →
      H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y) = 0 := by
    intro y hy hne
    have hnot : ∀ i, CD.c i ≠ y := by
      intro i hi
      apply hne
      have h1 : CA.disc.vert (CD.c i) = CA.disc.vert (CD.c (-j)) := by
        rw [hi]; exact (Finset.mem_filter.1 hy).2
      have := hcv h1
      rw [← hi, this]
    rw [CD.disc_σ_eq hS hnot, hHσ]
    ring
  have hsum := Finset.sum_eq_single_of_mem (CD.c (-j)) hcC hterm
  have e1 : ∑ y ∈ C, (H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y)) =
      -∑ y ∈ C, M.flow A y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, CD.sum_copy_σ j H, CD.sum_copy_σ j]
    ring
  rw [e1] at hsum
  have hx0 : H x₀ = ψ (τ.cover.face (x₀, z)) + M.flow A x₀ := by
    show ψ (τ.cover.face (τ.cover.σ (x₀, z))) = _
    rw [TorusCoords.cover_σ_apply]
    exact TorusCoords.rbc_face_σ hψ x₀ z
  show H (CD.c (-j)) = _
  rw [← hx₀] at hsum
  linarith

/-- 第 `j` 段的段值。 -/
lemma stripVal_step {Kk e1 e2 m' : ℕ} (hn : m' + 1 = 2 * Kk + e1 + e2) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (_hK : 1 ≤ Kk) {t : ℕ} (ht : t + 1 ≤ m') :
    stripVal Kk e1 (t + 1) = stripVal Kk e1 t + copyVal Kk e1 (t + 1) := by
  unfold stripVal copyVal
  split_ifs <;> push_cast <;> omega

/-- **段的提升上 `ψ_A = κ + stripVal`**。 -/
theorem height_gap {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) :
    ∃ κ : ℤ, ∀ j : Fin (CD.m' + 1),
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 = κ + stripVal CD.Kk CD.e1 j.val := by
  have hK : 1 ≤ CD.Kk := by rw [CD.Kk_eq hS]; omega
  refine ⟨ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (0 : Fin (CD.m' + 1)))).1 - 1, fun j => ?_⟩
  obtain ⟨t, ht⟩ := j
  induction t with
  | zero =>
    show _ = _ + stripVal CD.Kk CD.e1 0
    rw [show stripVal CD.Kk CD.e1 0 = 1 by unfold stripVal; rw [ite_eq_left (by omega)]; rfl]
    have : (⟨0, ht⟩ : Fin (CD.m' + 1)) = 0 := rfl
    rw [this]; ring
  | succ t ih =>
    have ih' := ih (by omega)
    have hstep := CD.height_step hS hMs hZ hψ L ⟨t + 1, ht⟩
    have hprev : (⟨t + 1, ht⟩ : Fin (CD.m' + 1)) - 1 = ⟨t, by omega⟩ := by
      apply Fin.ext
      rw [Fin.coe_sub_one, ite_eq_right (by intro h; simp [Fin.ext_iff] at h)]
      simp
    rw [hprev, ih', CD.copy_flow hτ hA hSN hpos] at hstep
    rw [hstep]
    show _ = _ + stripVal CD.Kk CD.e1 (t + 1)
    rw [stripVal_step CD.hn CD.he1 CD.he2 hK (by have := CD.hn; omega)]
    ring

/-! ## 对齐 -/

/-- **真区的对齐**：取落在条带 0 的提升，`gap (i−1) ↦ L[c+i]`，`gap (2Kk+e1−1−j) ↦ R_T[c+j−σ]`。 -/
theorem exists_align (hτ : τ.IsGood) (hZc : τ.ZeroClassBd) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    (hpos : CA.APos A) :
    ∃ (L : CA.DPos τ) (c : ℤ),
      (∀ (i : ℕ) (hi : i - 1 < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨i - 1, hi⟩ : Fin (CD.m' + 1))) = τ.lGap S (c + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1),
        CD.Kk < n + 1 + (j + 1) → j + 1 ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
          τ.rGap S T (c + j - det (τ.cls A) T)) := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  have hbL : CA.bL = S.hIn :=
    rbc_bL hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd) one_pos CA hpos
  obtain ⟨-, -, -, -, hE3'⟩ := CD.order hS
  obtain ⟨r₀, r₁, hE⟩ := hE3' hbL
  -- 提升，落在条带 0
  obtain ⟨L₀⟩ := CA.exists_dPos CD hZ τ
  set d₀ := S.outC (sIdx n 0) with hd₀
  set L := L₀.shift (τ.sPos S 0 - L₀.P (CA.disc.vert d₀)) with hL
  have hL0 : L.pt d₀ = (d₀, τ.sPos S 0) := by
    rw [hL, CylArc.DPos.shift_pt]
    congr 1; abel
  have hbase : τ.InStripD S (L.pt d₀) := by
    have h0 : τ.InStripD S (τ.sBase S) := Relation.ReflTransGen.refl
    have h := h0.α
    rw [TorusCoords.sBase, τ.cover.α_α] at h
    rw [hL0]; exact h
  have hall : ∀ d, τ.InStripD S (L.pt d) := L.inStripD_pt hZ hbase
  -- 面高
  obtain ⟨ψA, hψA1, hψA2⟩ := TorusCoords.exists_height hτ A hA.balanced
  obtain ⟨ψB, hψB1, hψB2⟩ := TorusCoords.exists_height hτ B hB.balanced
  have hψA : τ.IsHeight A ψA := ⟨hψA1, hψA2⟩
  have hψB : τ.IsHeight B ψB := ⟨hψB1, hψB2⟩
  have hpA : TorusCoords.PosCross S A := fun i => hb_sum_sector hτ hA hSN i
  have hpB : TorusCoords.PosCross S B := fun i => hb_sum_sector hτ hB hSNB i
  obtain ⟨κ, hκ⟩ := CD.height_gap hτ hS hMs hZ hA hSN hpos hψA L
  -- `A − B` 的圆柱面势与条带 0 上的常数
  obtain ⟨g, hg, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd)
  have hconst : ∀ p, τ.InStripD S p →
      TorusCoords.rbcG (S := S) ψA ψB g p = TorusCoords.rbcG (S := S) ψA ψB g (τ.sBase S) :=
    fun p hp => TorusCoords.rbcG_cylReach hS hψA hψB hpA hpB hg hp
  have hdet : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
    rw [hB', GNW.det_sub_right, GNW.det_self, zero_sub, ← hSN]
    push_cast
    omega
  set c := κ - ψA (τ.lGap S 0).1 with hc
  have hKk := CD.Kk_eq hS
  refine ⟨L, c, ?_, ?_⟩
  · -- `L` 侧
    intro i hi h1 h2
    have hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE i hi hi' h1 h2).1
    set q : Fin (n + 1) := ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    rw [CD.faceLift_gap' L hS hMs hZ, he]
    have hp : τ.InStripD S (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ)) := by
      have h0 : τ.InStripD S (τ.cover.α (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ))) :=
        TorusCoords.sr_cylReach_lgap (τ := τ) hS (τ.sPos_succ S) (q.val : ℤ)
      have h := h0.α
      rwa [τ.cover.α_α] at h
    obtain ⟨t, ht⟩ := TorusCoords.InStripD.eq_shift hτ hZc hS hA.balanced hB.balanced hdet hTΓ
      hp (hall (S.outC q)) (by rw [TorusCoords.rba_sIdx_fin]; rfl)
    have hpt : L.pt (S.outC q) =
        (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ) + t • τ.curveCls S) := by
      rw [TorusCoords.rba_sIdx_fin]
      exact Prod.ext rfl ht
    rw [hpt, TorusCoords.rba_lGap_of_pos]
    congr 1
    -- 面高定出下标
    have hh := hκ ⟨i - 1, hi⟩
    rw [CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_lGap_of_pos,
      TorusCoords.rba_height_lGap hψA hS hpA] at hh
    have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
      unfold stripVal
      rw [ite_eq_left (by omega)]
      omega
    rw [hsv] at hh
    linarith
  · -- `R` 侧
    intro j hj h1 h2
    have hj1 : j + 1 - 1 < CD.m' + 1 := by have := CD.hn; omega
    have hj2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE (j + 1) hj1 hj2 h1 h2).2
    have hJ : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1)) =
        ⟨2 * CD.Kk + CD.e1 - (j + 1), hj2⟩ := Fin.ext (by simp only; omega)
    set q : Fin (n + 1) := ⟨(r₁ + (j + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    set k : ℤ := (q.val : ℤ) with hk
    set T' : ℤ × ℤ := (L.pt (S.inC q)).2 - τ.sPos S k with hT'
    have hpt : L.pt (S.inC q) = (S.inC (sIdx n ((k - 1) + 1)), τ.sPos S ((k - 1) + 1) + T') := by
      rw [sub_add_cancel, hk, TorusCoords.rba_sIdx_fin]
      refine Prod.ext rfl ?_
      show (L.pt (S.inC q)).2 = τ.sPos S k + ((L.pt (S.inC q)).2 - τ.sPos S k)
      abel
    have hgapR : CD.faceLift L hS
        ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
        τ.rGap S T' (k - 1) := by
      rw [hJ, CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_rGap_inC hS]
    -- `det T' Γ = 1`
    have hR0 : τ.InStripD S (τ.cover.α (L.pt (S.inC q))) := (hall _).α
    have hG := hconst _ hR0
    have hGsface : ∀ p : D × ℤ × ℤ, TorusCoords.rbcG (S := S) ψA ψB g p =
        ψA (τ.sface S p).1 - ψB (τ.sface S p).1 - g (τ.sface S p).2 := fun _ => rfl
    rw [hGsface, hGsface] at hG
    have hRface : τ.sface S (τ.cover.α (L.pt (S.inC q))) = τ.rGap S T' (k - 1) := by
      rw [hpt, TorusCoords.rba_rGap_inC hS]
    have hbaseface : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl
    rw [hRface, hbaseface, TorusCoords.rGap_snd hS, TorusCoords.lGap_snd hS] at hG
    rw [hψA.rGap, hψB.rGap, TorusCoords.rba_height_lGap hψA hS hpA,
      TorusCoords.rba_height_lGap hψB hS hpB] at hG
    have hgd' : g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = 1 := hgd
    have hdetAB : det (τ.cls A) T' - det (τ.cls B) T' = det (τ.curveCls S) T' := by
      rw [← hd]; unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hT'1 : det T' (τ.curveCls S) = 1 := by
      have : det (τ.curveCls S) T' = -det T' (τ.curveCls S) := by unfold det; ring
      linarith
    -- `T' = T + t • Γ`
    have hT'eq : T' = T + det T (T' - T) • τ.curveCls S := by
      have h0 : det (T' - T) (τ.curveCls S) = 0 := by
        have : det (T' - T) (τ.curveCls S) = det T' (τ.curveCls S) - det T (τ.curveCls S) := by
          unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [this, hT'1, hTΓ, sub_self]
      have := TorusCoords.rba_decomp hTΓ (T' - T)
      rw [h0, zero_smul, zero_add] at this
      rw [← this]; abel
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift]
    congr 1
    -- 面高定出下标
    have hh := hκ ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift, hψA.rGap, TorusCoords.rba_height_lGap hψA hS hpA]
      at hh
    have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
      unfold stripVal
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    rw [hsv] at hh
    linarith

end CylDisc

end GNW.CMap
