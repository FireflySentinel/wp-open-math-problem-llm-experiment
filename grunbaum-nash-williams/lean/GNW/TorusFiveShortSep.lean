module

public import GNW.TorusFiveShortCross
public import GNW.TorusTight
public import GNW.TorusTightStrip
public import GNW.TorusTightRows
public import GNW.TorusCylBasic
public import GNW.TorusStrip

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第二块：分界集的紧围线

* `fs_exists_curve_lift`：任一 `TightSetup` 的各层分界点由带上的握手连成一条闭曲线（类为 `Y`、恰过
  `det (cls A) Y` 个点），并给出它逐行的提升（第 `r` 行的点就是第 `r` 层分界点）。
* `FsSep`：与 `Five.RowGraph.IsSep` 同样的条件，写在 `TightSetup` 的间隙上。
* `fsSepSetup`：由分界集 `R` 的 `T` 阶梯 `f g = max {j | g - jT ∈ R} + 1` 造势，得到新的 `TightSetup`，
  它的分界点恰是 `R` 的分界点。
* `FsSep.exists_curve`：分界集 `R` 有一条简单、与 `A` 横截的紧围线及其提升 `Λ`，`Λ.Right g ↔ g ∈ R`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 下标模 `n + 1` -/

lemma fs_sIdx_succ (n : ℕ) (r : ℤ) : sIdx n (r + 1) = sIdx n r + 1 := by
  apply Fin.ext
  have h0 := sIdx_val n r
  have h1 := sIdx_val n (r + 1)
  rw [Fin.val_add_one]
  split_ifs with h
  · have hv : ((sIdx n r : ℕ) : ℤ) = n := by rw [h, Fin.val_last]
    have e : (r + 1) % ((n : ℤ) + 1) = 0 := by
      rw [← Int.emod_add_emod, ← h0, hv]
      exact Int.emod_self
    omega
  · have hlt : (sIdx n r : ℕ) < n := by
      have h2 := (sIdx n r).isLt
      have h3 : (sIdx n r : ℕ) ≠ n := fun h' => h (Fin.ext (by rw [h', Fin.val_last]))
      omega
    have e : (r + 1) % ((n : ℤ) + 1) = r % ((n : ℤ) + 1) + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

lemma fs_sIdx_decomp (n : ℕ) (r : ℤ) :
    r = ((sIdx n r : ℕ) : ℤ) + (r / ((n : ℤ) + 1)) * ((n : ℤ) + 1) := by
  rw [sIdx_val]
  have := Int.emod_add_mul_ediv r ((n : ℤ) + 1)
  linarith [mul_comm ((n : ℤ) + 1) (r / ((n : ℤ) + 1))]

private lemma fs_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma fs_det_smul_right (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-! ## 分界点连成的闭曲线及其提升 -/

/-- 各层分界点由带上的握手连成闭曲线，第 `r` 行的提升点是第 `r` 层分界点。 -/
theorem fs_exists_curve_lift (U : τ.TightSetup) :
    ∃ n, ∃ S : M.VFCurve n, ∃ Λ : U.FsLift S, τ.curveCls S = U.Y ∧
      ((n + 1 : ℕ) : ℤ) = det (τ.cls U.A) U.Y ∧ (∀ r, U.IsX (Λ.o r) (Λ.pos r)) ∧
      (∀ r, Λ.idx r = sIdx n r) ∧ (∀ r, U.H (S.outC (Λ.idx r), Λ.pos r) = r + 1) := by
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, U.IsX q.1 q.2 ∧ U.lev q.1 q.2 = v :=
    fun v => (U.existsUnique_X v).exists
  choose q hqX hqL using hX
  set N : ℤ := det (τ.cls U.A) U.Y with hNdef
  -- 周期
  have hper : ∀ s t : ℤ, q (s + t * N) = ((q s).1, (q s).2 + t • U.Y) := by
    intro s t
    refine (U.existsUnique_X (s + t * N)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · obtain ⟨hoA, hlo, hhi⟩ := hqX s
      refine ⟨hoA, ?_, ?_⟩
      · show U.lo ((q s).1, (q s).2 + t • U.Y) ≤ 0
        rw [U.lo_shift, fs_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
      · show 0 < U.hi ((q s).1, (q s).2 + t • U.Y)
        rw [U.hi_shift, fs_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
    · show U.lev (q s).1 ((q s).2 + t • U.Y) = s + t * N
      rw [U.lev_shift, fs_det_smul_right, hqL s, hNdef]
  -- 带上的握手
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => U.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  -- 顶点数
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le U.hN.le
  have hm1 : 1 ≤ m := by have := U.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hNn : N = (n : ℤ) + 1 := by rw [hNdef, hm]; push_cast; ring
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + U.Y) := by
    have e := hper 0 1
    rw [one_mul, zero_add, one_smul, hNn] at e
    exact e
  -- 进入角
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      U.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [U.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      rw [← hNdef, hNn] at h4
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  -- 每段的位移
  have hterm : ∀ s : ℤ, U.G (M.σ (c' s)) - U.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc U.G (M.σ (c' s)) - U.G (M.σ (c s))
        = ((q s).2 - U.G (M.σ (c s))) - ((q s).2 - U.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - U.G (M.σ (c' s))) - ((q s).2 - U.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  -- 曲线
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  have hseg : ∀ i : Fin (n + 1),
      τ.segDisp S i = (q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2 := by
    intro i
    have e1 : τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen i, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - U.G (M.σ (c ((i : ℕ) : ℤ))) = _
    rw [add_sub_cancel_right]
    exact hterm _
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  -- 提升
  have hdec : ∀ r : ℤ, q r = ((q ((sIdx n r : ℕ) : ℤ)).1,
      (q ((sIdx n r : ℕ) : ℤ)).2 + (r / ((n : ℤ) + 1)) • U.Y) := by
    intro r
    have e := hper ((sIdx n r : ℕ) : ℤ) (r / ((n : ℤ) + 1))
    rw [hNn, ← fs_sIdx_decomp] at e
    exact e
  have hdec1 : ∀ r : ℤ, q (r + 1) = ((q (((sIdx n r : ℕ) : ℤ) + 1)).1,
      (q (((sIdx n r : ℕ) : ℤ) + 1)).2 + (r / ((n : ℤ) + 1)) • U.Y) := by
    intro r
    have e := hper (((sIdx n r : ℕ) : ℤ) + 1) (r / ((n : ℤ) + 1))
    have e2 : ((sIdx n r : ℕ) : ℤ) + 1 + r / ((n : ℤ) + 1) * N = r + 1 := by
      rw [hNn]; have := fs_sIdx_decomp n r; linarith
    rw [e2] at e
    exact e
  let Λ : U.FsLift S :=
    { idx := sIdx n
      pos := fun r => (q r).2
      o := fun r => (q r).1
      o_mem := fun r => (hqX r).1
      o_vert := fun r => by
        show M.vert (q r).1 = M.vert (c' (((sIdx n r - 1 : Fin (n + 1)) : ℕ) : ℤ))
        rw [(hin (sIdx n r)).1, hdec r]
      idx_succ := fs_sIdx_succ n
      pos_succ := fun r => by
        show (q (r + 1)).2 = (q r).2 + τ.segDisp S (sIdx n r)
        rw [hseg, hdec1 r, hdec r]
        dsimp only
        abel
      row := hqL }
  refine ⟨n, S, Λ, ?_, hm.symm, fun r => hqX r, fun r => rfl, fun r => ?_⟩
  swap
  · show U.H (c (((sIdx n r : ℕ) : ℤ)), (q r).2) = r + 1
    rw [hdec r, U.H_shift, hcH, fs_det_smul_right, ← hNdef, hNn]
    have := fs_sIdx_decomp n r
    linarith
  rw [τ.curveCls_eq_sumG S U.hG]
  calc ∑ i : Fin (n + 1), (U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show U.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - U.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = U.Y := by rw [hqN]; exact add_sub_cancel_left _ _

/-! ## 分界集与它的 `T` 阶梯 -/

/-- 分界集（与 `Five.RowGraph.IsSep` 同样的条件）。 -/
structure FsSep (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) : Prop where
  closed : ∀ g h, g ∈ R → St.gArc g h → h ∈ R
  periodic : ∀ g, g ∈ R ↔ St.gAdd g St.Y ∈ R
  shiftT : ∀ g, g ∈ R → St.gAdd g T ∈ R
  strictT : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∈ R ∧ St.gAdd ((St.gNext ^ k) g) (-T) ∉ R
  row_in : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∈ R
  row_out : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∉ R

lemma fs_basis {T Y : ℤ × ℤ} (hT : det T Y = 1) (w : ℤ × ℤ) :
    w = det w Y • T + det T w • Y := by
  simp only [det] at hT ⊢
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-w.1) * hT
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-w.2) * hT

lemma fs_primitive {T Y : ℤ × ℤ} (hT : det T Y = 1) : Lattice.Primitive Y := by
  unfold Lattice.Primitive
  rw [← Int.isCoprime_iff_gcd_eq_one]
  refine ⟨-T.2, T.1, ?_⟩
  simp only [det] at hT
  linear_combination hT

variable {St : τ.TightSetup} {T : ℤ × ℤ} {R : Set St.Gap}

/-- `T` 阶梯：`g - jT ∈ R` 的 `j`。 -/
def fsJ (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) (g : St.Gap) : Set ℤ :=
  {j | St.gAdd g (-(j • T)) ∈ R}

/-- 阶梯函数 `f g = max {j | g - jT ∈ R} + 1`。 -/
noncomputable def fsF (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) (g : St.Gap) : ℤ :=
  sSup (fsJ St T R g) + 1

lemma fs_next_period (g : St.Gap) (c : ℕ) :
    (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)) g = St.gAdd g ((c : ℤ) • St.p) := by
  apply Subtype.ext
  rw [St.gNext_pow_val]
  exact St.rowsPf_nx_period_mul g.2 c g.1.2

lemma fs_add_neg_period (g : St.Gap) (c : ℕ) :
    St.gAdd g (-((c : ℤ) • St.p)) =
      (St.gNext ^ (-((c * minimalPeriod (M.rowNext St.A) g.1.1 : ℕ) : ℤ))) g := by
  set x := St.gAdd g (-((c : ℤ) • St.p)) with hx
  have h : (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)) x = g := by
    have h1 := fs_next_period x c
    have e : x.1.1 = g.1.1 := rfl
    rw [e] at h1
    rw [h1, hx, St.gAdd_add, neg_add_cancel, St.gAdd_zero]
  apply (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)).injective
  rw [h, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]

namespace FsSep

variable (hR : St.FsSep T R)
include hR

lemma next_mem {g : St.Gap} (hg : g ∈ R) : St.gNext g ∈ R := hR.closed _ _ hg (St.gArc_next g)

lemma pow_mem {g : St.Gap} (hg : g ∈ R) : ∀ n : ℕ, (St.gNext ^ n) g ∈ R
  | 0 => by rw [pow_zero, Perm.one_apply]; exact hg
  | n + 1 => by rw [pow_succ', Perm.mul_apply]; exact hR.next_mem (pow_mem hg n)

lemma zpow_mono {g : St.Gap} {k k' : ℤ} (hk : (St.gNext ^ k) g ∈ R) (hkk : k ≤ k') :
    (St.gNext ^ k') g ∈ R := by
  have e : (St.gNext ^ k') g = (St.gNext ^ (k' - k).toNat) ((St.gNext ^ k) g) := by
    rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' - k by omega), sub_add_cancel]
  rw [e]
  exact hR.pow_mem hk _

lemma mem_add_Y (g : St.Gap) (c : ℤ) : St.gAdd g (c • St.Y) ∈ R ↔ g ∈ R := by
  induction c using Int.induction_on with
  | zero => rw [zero_smul, St.gAdd_zero]
  | succ c ih =>
    rw [add_smul, one_smul, ← St.gAdd_add, ← hR.periodic]
    exact ih
  | pred c ih =>
    rw [hR.periodic, St.gAdd_add,
      show (-(c : ℤ) - 1) • St.Y + St.Y = -(c : ℤ) • St.Y by rw [sub_smul, one_smul, sub_add_cancel]]
    exact ih

lemma mem_add_T {g : St.Gap} (hg : g ∈ R) : ∀ n : ℕ, St.gAdd g ((n : ℤ) • T) ∈ R
  | 0 => by rw [Nat.cast_zero, zero_smul, St.gAdd_zero]; exact hg
  | n + 1 => by
    rw [Nat.cast_succ, add_smul, one_smul, ← St.gAdd_add]
    exact hR.shiftT _ (mem_add_T hg n)

lemma J_down {g : St.Gap} {i j : ℤ} (hj : j ∈ fsJ St T R g) (hij : i ≤ j) : i ∈ fsJ St T R g := by
  have h := hR.mem_add_T hj (j - i).toNat
  rw [St.gAdd_add, Int.toNat_of_nonneg (show (0 : ℤ) ≤ j - i by omega)] at h
  show St.gAdd g (-(i • T)) ∈ R
  have e : -(j • T) + (j - i) • T = -(i • T) := by rw [sub_smul]; abel
  rw [← e]
  exact h

/-- `N • T = k • p + σ • Y`。 -/
lemma NT_eq (hT : det T St.Y = 1) :
    det (τ.cls St.A) St.Y • T = (St.rowsPf_k : ℤ) • St.p + det (τ.cls St.A) T • St.Y := by
  have h := fs_basis hT (τ.cls St.A)
  have hk : τ.cls St.A = (St.rowsPf_k : ℤ) • St.p := by rw [St.rowsPf_cls, natCast_zsmul]
  have e : det T (τ.cls St.A) = -det (τ.cls St.A) T := by simp only [det]; ring
  rw [e, neg_smul] at h
  rw [← hk]
  nth_rewrite 2 [h]
  abel

lemma mem_add_cN (hT : det T St.Y = 1) (g : St.Gap) (c : ℤ) :
    St.gAdd g ((c * det (τ.cls St.A) St.Y) • T) ∈ R ↔
      St.gAdd g ((c * St.rowsPf_k) • St.p) ∈ R := by
  have e : (c * det (τ.cls St.A) St.Y) • T =
      (c * St.rowsPf_k) • St.p + (c * det (τ.cls St.A) T) • St.Y := by
    rw [mul_smul, hR.NT_eq hT, smul_add, mul_smul, mul_smul]
  rw [e, ← St.gAdd_add, hR.mem_add_Y]

lemma J_nonempty (hT : det T St.Y = 1) (g : St.Gap) : (fsJ St T R g).Nonempty := by
  obtain ⟨k₀, hk₀⟩ := hR.row_in g
  set L := minimalPeriod (M.rowNext St.A) g.1.1 with hL
  have hLpos : 0 < L := St.rowsPf_L_pos g.2
  have hkpos := St.rowsPf_k_pos
  set c : ℕ := k₀.toNat with hc
  have h1 : (St.gNext ^ (((c * St.rowsPf_k) * L : ℕ) : ℤ)) g ∈ R := by
    refine hR.zpow_mono hk₀ ?_
    have : (k₀ : ℤ) ≤ c := by omega
    have h2 : (c : ℤ) ≤ ((c * St.rowsPf_k * L : ℕ) : ℤ) := by
      push_cast
      have : (1 : ℤ) ≤ St.rowsPf_k * L := by
        have : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
        nlinarith
      nlinarith
    omega
  rw [zpow_natCast, fs_next_period] at h1
  refine ⟨-((c : ℤ) * det (τ.cls St.A) St.Y), ?_⟩
  show St.gAdd g (-(-((c : ℤ) * det (τ.cls St.A) St.Y) • T)) ∈ R
  rw [neg_smul, neg_neg, hR.mem_add_cN hT]
  push_cast at h1
  exact h1

lemma J_bdd (hT : det T St.Y = 1) (g : St.Gap) : BddAbove (fsJ St T R g) := by
  obtain ⟨k₁, hk₁⟩ := hR.row_out g
  set L := minimalPeriod (M.rowNext St.A) g.1.1 with hL
  have hLpos : 0 < L := St.rowsPf_L_pos g.2
  have hkpos := St.rowsPf_k_pos
  set c : ℕ := (-k₁).toNat with hc
  refine ⟨(c : ℤ) * det (τ.cls St.A) St.Y, fun j hj => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := hR.J_down hj hlt.le
  have h2 : St.gAdd g (-(((c * St.rowsPf_k : ℕ) : ℤ) • St.p)) ∈ R := by
    have h3 : St.gAdd g ((-(c : ℤ) * det (τ.cls St.A) St.Y) • T) ∈ R := by
      have : (-(c : ℤ) * det (τ.cls St.A) St.Y) • T =
          -(((c : ℤ) * det (τ.cls St.A) St.Y) • T) := by rw [neg_mul, neg_smul]
      rw [this]; exact h1
    rw [hR.mem_add_cN hT] at h3
    have : (-(c : ℤ) * St.rowsPf_k) • St.p = -(((c * St.rowsPf_k : ℕ) : ℤ) • St.p) := by
      push_cast; rw [neg_mul, neg_smul]
    rw [this] at h3
    exact h3
  rw [fs_add_neg_period] at h2
  apply hk₁
  refine hR.zpow_mono h2 ?_
  have : (-k₁ : ℤ) ≤ c := by omega
  have h4 : (c : ℤ) ≤ ((c * St.rowsPf_k * L : ℕ) : ℤ) := by
    push_cast
    have : (1 : ℤ) ≤ St.rowsPf_k * L := by
      have : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
      nlinarith
    nlinarith
  rw [← hL]
  omega

lemma sSup_mem (hT : det T St.Y = 1) (g : St.Gap) : sSup (fsJ St T R g) ∈ fsJ St T R g :=
  Int.csSup_mem (hR.J_nonempty hT g) (hR.J_bdd hT g)

lemma le_sSup (hT : det T St.Y = 1) {g : St.Gap} {j : ℤ} (hj : j ∈ fsJ St T R g) :
    j ≤ sSup (fsJ St T R g) :=
  le_csSup (hR.J_bdd hT g) hj

lemma fsF_pos_iff (hT : det T St.Y = 1) (g : St.Gap) : 0 < fsF St T R g ↔ g ∈ R := by
  unfold fsF
  constructor
  · intro h
    have h0 := hR.J_down (hR.sSup_mem hT g) (show (0 : ℤ) ≤ sSup (fsJ St T R g) by omega)
    simpa [fsJ, St.gAdd_zero] using h0
  · intro hg
    have h0 : (0 : ℤ) ∈ fsJ St T R g := by simpa [fsJ, St.gAdd_zero] using hg
    have := hR.le_sSup hT h0
    omega

lemma J_add (hT : det T St.Y = 1) (g : St.Gap) (w : ℤ × ℤ) (j : ℤ) :
    j ∈ fsJ St T R (St.gAdd g w) ↔ j - det w St.Y ∈ fsJ St T R g := by
  show St.gAdd (St.gAdd g w) (-(j • T)) ∈ R ↔ St.gAdd g (-((j - det w St.Y) • T)) ∈ R
  have e : w + -(j • T) = -((j - det w St.Y) • T) + det T w • St.Y := by
    conv_lhs => rw [fs_basis hT w]
    rw [sub_smul]
    abel
  rw [St.gAdd_add, e, ← St.gAdd_add, hR.mem_add_Y]

lemma fsF_add (hT : det T St.Y = 1) (g : St.Gap) (w : ℤ × ℤ) :
    fsF St T R (St.gAdd g w) = fsF St T R g + det w St.Y := by
  unfold fsF
  have h1 := hR.sSup_mem hT (St.gAdd g w)
  have h2 := hR.sSup_mem hT g
  have a := hR.le_sSup hT ((hR.J_add hT g w _).1 h1)
  have b := hR.le_sSup hT (g := St.gAdd g w) (j := sSup (fsJ St T R g) + det w St.Y)
    ((hR.J_add hT g w _).2 (by rw [add_sub_cancel_right]; exact h2))
  omega

lemma fsF_mono (hT : det T St.Y = 1) {g h : St.Gap} (hgh : St.gArc g h) :
    fsF St T R g ≤ fsF St T R h := by
  unfold fsF
  have : fsJ St T R g ⊆ fsJ St T R h := fun j hj =>
    hR.closed _ _ hj (St.gArc_add g h _ hgh)
  have := csSup_le_csSup (hR.J_bdd hT h) (hR.J_nonempty hT g) this
  omega

end FsSep

/-! ## 由分界集造 `TightSetup` -/

/-- 分界集给出的势。 -/
noncomputable def fsP (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) : M.Node → ℤ
  | Sum.inl o => if ho : o ∈ St.A then fsF St T R ⟨(o, 0), ho⟩ else 0
  | Sum.inr _ => 0

lemma fsP_inl {o : D} (ho : o ∈ St.A) : fsP St T R (Sum.inl o) = fsF St T R ⟨(o, 0), ho⟩ := by
  simp [fsP, ho]

lemma fsP_spec (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) (hR : St.FsSep T R)
    (hT : det T St.Y = 1) (x : M.Arc) (hx : M.IsArc St.A x) :
    fsP St T R x.src ≤ fsP St T R x.tgt + det (M.arcCls τ.ω x) St.Y := by
  obtain ⟨d, hd, hs⟩ := St.isArc_src hspan hx
  obtain ⟨d', hd', ht⟩ := St.isArc_tgt hspan hx
  rw [hs, ht, fsP_inl hd, fsP_inl hd']
  have harc : St.gArc ⟨(d, 0), hd⟩ ⟨(d', 0 + M.arcCls τ.ω x), hd'⟩ := ⟨x, hx, hs, ht, rfl⟩
  have h1 := hR.fsF_mono hT harc
  have h2 := hR.fsF_add hT ⟨(d', 0), hd'⟩ (M.arcCls τ.ω x)
  have e : St.gAdd ⟨(d', 0), hd'⟩ (M.arcCls τ.ω x) = ⟨(d', 0 + M.arcCls τ.ω x), hd'⟩ := rfl
  rw [e] at h2
  omega

/-- 分界集给出的 `TightSetup`：只换势。 -/
noncomputable def fsSepSetup (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hR : St.FsSep T R) (hT : det T St.Y = 1) : τ.TightSetup :=
  { St with P := fsP St T R, hP := fsP_spec hspan hR hT }

section SepSetup

variable (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) (hR : St.FsSep T R)
  (hT : det T St.Y = 1)

lemma fsSepSetup_hi {o : D} (ho : o ∈ St.A) (z : ℤ × ℤ) :
    (fsSepSetup hspan hR hT).hi (o, z) = fsF St T R ⟨(o, z), ho⟩ := by
  rw [(fsSepSetup hspan hR hT).hi_of_mem ho]
  show fsP St T R (Sum.inl o) + det z St.Y = _
  rw [fsP_inl ho, ← hR.fsF_add hT]
  show fsF St T R ⟨(o, 0 + z), ho⟩ = _
  rw [zero_add]

lemma fsSepSetup_lo {o : D} (ho : o ∈ St.A) (z : ℤ × ℤ) :
    (fsSepSetup hspan hR hT).lo (o, z) = fsF St T R (St.gNext.symm ⟨(o, z), ho⟩) := by
  rw [(fsSepSetup hspan hR hT).lo_of_mem ho]
  have hp : M.rowPrev St.A o ∈ St.A := St.hA.rowPrev_mem ho
  show fsP St T R (Sum.inl (M.rowPrev St.A o)) + det (z - τ.ω (M.rowPrev St.A o)) St.Y = _
  rw [fsP_inl hp, ← hR.fsF_add hT]
  show fsF St T R ⟨(M.rowPrev St.A o, 0 + (z - τ.ω (M.rowPrev St.A o))), hp⟩ = _
  rw [zero_add]
  rfl

lemma fsSepSetup_isX {o : D} {z : ℤ × ℤ} (hx : (fsSepSetup hspan hR hT).IsX o z) :
    ∃ ho : o ∈ St.A, (⟨(o, z), ho⟩ : St.Gap) ∈ R ∧ St.gNext.symm ⟨(o, z), ho⟩ ∉ R := by
  obtain ⟨ho, hlo, hhi⟩ := hx
  refine ⟨ho, ?_, ?_⟩
  · rw [← hR.fsF_pos_iff hT, ← fsSepSetup_hi hspan hR hT ho]; exact hhi
  · rw [← hR.fsF_pos_iff hT, ← fsSepSetup_lo hspan hR hT ho]; omega

end SepSetup

/-- **分界集的紧围线**：`R` 有一条简单、与 `A` 横截的紧围线 `S` 及其提升 `Λ`，`Λ.Right g ↔ g ∈ R`。 -/
theorem FsSep.exists_curve (hτ : τ.IsGood) (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    {B : Finset D} (hB : M.IsFamily B) (hBY : det (τ.cls B) St.Y = det (τ.cls St.A) St.Y)
    (hne : τ.cls B ≠ τ.cls St.A) (hR : St.FsSep T R) (hT : det T St.Y = 1) :
    ∃ n, ∃ S : M.VFCurve n, ∃ Λ : St.FsLift S, S.IsSimple ∧ St.FsTransverse S ∧
      τ.curveCls S = St.Y ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y ∧
      (∀ g, Λ.Right g ↔ g ∈ R) ∧ (∀ r, Λ.idx r = sIdx n r) ∧
      (∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1) := by
  set U := fsSepSetup hspan hR hT with hU
  obtain ⟨n, S, Λ', hcls, hn, hX, hidx, hHo⟩ := fs_exists_curve_lift U
  have hcls' : τ.curveCls S = St.Y := hcls
  have hn' : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y := hn
  let Λ : St.FsLift S :=
    { idx := Λ'.idx, pos := Λ'.pos, o := Λ'.o, o_mem := Λ'.o_mem, o_vert := Λ'.o_vert,
      idx_succ := Λ'.idx_succ, pos_succ := Λ'.pos_succ, row := Λ'.row }
  have hsepR : ∀ r, Λ.sep r ∈ R ∧ St.gNext.symm (Λ.sep r) ∉ R := by
    intro r
    obtain ⟨ho, h1, h2⟩ := fsSepSetup_isX hspan hR hT (hX r)
    exact ⟨h1, h2⟩
  refine ⟨n, S, Λ, ?_, fun i => ?_, hcls', hn', fun g => ⟨?_, ?_⟩, hidx, hHo⟩
  · refine isSimple_of_card τ (fs_primitive hT) (fun m S' => det_cls_curveCls_le hτ St.hA S')
      (fun m S' => det_cls_curveCls_le hτ hB S') hBY hne S hcls' hn'
  · have h := tight_local hτ St.hA S (by rw [hcls']; exact hn') i
    exact ⟨h.2.1, h.2.2⟩
  · rintro ⟨m, hm⟩
    rw [← hm]
    exact hR.pow_mem (hsepR _).1 m
  · intro hg
    set r := St.gRow g with hr
    obtain ⟨k, hk⟩ := St.gSame_row (Λ.sep r) g (Λ.sep_row _)
    by_cases hk0 : 0 ≤ k
    · refine ⟨k.toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
      exact hk
    · exfalso
      apply (hsepR r).2
      have e : St.gNext.symm (Λ.sep r) = (St.gNext ^ ((-k - 1).toNat : ℕ)) g := by
        rw [← hk, ← Perm.mul_apply, ← zpow_natCast,
          Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k - 1 by omega), ← zpow_add]
        rw [show -k - 1 + k = -1 by ring, zpow_neg, zpow_one]
        rfl
      rw [e]
      exact hR.pow_mem hg _

end GNW.CMap.TorusCoords.TightSetup
