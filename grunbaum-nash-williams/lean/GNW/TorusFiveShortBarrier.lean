module

public import GNW.TorusFiveShortCurve
public import GNW.TorusFiveShortSimple

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第五块：蓝弧作分界

`S` 是分界集 `R` 的紧围线，`Λ` 是它的提升（`Λ.Right = R`）。一道“栅栏” `FsBarrier`：第 `v+1, …, u` 行
各一个点（`A` 出半边 `w r`、位置 `wz r`、低侧角 `cl r`、高侧角 `ch r`），相邻两行握手，第 `u` 行与 `S` 的第
`u+1` 行握手（在 `S` 的那一段所在面 `L[u]`），第 `v+1` 行与 `S + T` 的第 `v` 行握手（在 `R[v]`）。这就是
PROOF.md 4.2 的蓝区间 `[v+1, u]` 对应的面步行经过的顶点。

把栅栏反向接上 `S` 的第 `u+1, …, v+N−σ` 个点，得一条类为 `Γ − T`、恰过 `β = N − σ` 个点的闭曲线；由
`fs_isSimple_of_card` 它简单，由 `tight_local` 它与 `A` 横截。它的提升在第 `u+1 … v+β` 行就是 `S`，在第
`u+1−β … v` 行就是 `S + T`。由 `FsLift.right_closed`，从 `R` 中第 `u+1 … v+β` 行的间隙沿弧走到第
`u+1−β … v` 行，必在 `R + T` 中（`FsBarrier.reach_shift`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-- 栅栏（蓝区间 `[v+1, u]` 的面步行经过的点）。 -/
structure FsBarrier (St : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (Λ : St.FsLift S)
    (T : ℤ × ℤ) where
  u : ℤ
  v : ℤ
  hvu : v < u
  hlen : u - v < det (τ.cls St.A) (St.Y - T)
  w : ℤ → D
  wz : ℤ → ℤ × ℤ
  cl : ℤ → D
  ch : ℤ → D
  w_mem : ∀ r, v < r → r ≤ u → w r ∈ St.A
  w_row : ∀ r, v < r → r ≤ u → St.lev (w r) (wz r) = r
  cl_vert : ∀ r, v < r → r ≤ u → M.vert (cl r) = M.vert (w r)
  ch_vert : ∀ r, v < r → r ≤ u → M.vert (ch r) = M.vert (w r)
  ne : ∀ r, v < r → r ≤ u → cl r ≠ ch r
  link : ∀ r, v < r → r < u → FsHs M St.G (ch r) (wz r) (cl (r + 1)) (wz (r + 1))
  top : FsHs M St.G (ch u) (wz u) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
  bot : FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T)))
    (Λ.pos (v - det (τ.cls St.A) T) + T) (cl (v + 1)) (wz (v + 1))

namespace FsBarrier

variable {St : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} {Λ : St.FsLift S} {T : ℤ × ℤ}
  (Br : St.FsBarrier S Λ T)

/-- 一个周期内的点（第 `v+1 … v+β` 行）。 -/
noncomputable def bo (r : ℤ) : D := if r ≤ Br.u then Br.w r else Λ.o r
noncomputable def bz (r : ℤ) : ℤ × ℤ := if r ≤ Br.u then Br.wz r else Λ.pos r
noncomputable def bci (r : ℤ) : D := if r ≤ Br.u then Br.cl r else S.inC (Λ.idx r)
noncomputable def bco (r : ℤ) : D := if r ≤ Br.u then Br.ch r else S.outC (Λ.idx r)

lemma fs_ext_decomp {β : ℤ} (hβ : 0 < β) (r₀ r : ℤ) :
    r = (r₀ + (r - r₀) % β) + ((r - r₀) / β) * β ∧ r₀ ≤ r₀ + (r - r₀) % β ∧
      r₀ + (r - r₀) % β < r₀ + β := by
  have h1 := Int.emod_add_mul_ediv (r - r₀) β
  have h2 := Int.emod_nonneg (r - r₀) hβ.ne'
  have h3 := Int.emod_lt_of_pos (r - r₀) hβ
  refine ⟨?_, by omega, by omega⟩
  linarith [mul_comm β ((r - r₀) / β)]

variable (hτ : τ.IsGood) (hcS : τ.curveCls S = St.Y)
  (hnS : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y)
  {B : Finset D} (hB : M.IsFamily B) (hAB : τ.cls St.A - τ.cls B = St.Y)
  (hT : det T St.Y = 1) (hσ : 0 ≤ det (τ.cls St.A) T)
include hτ hcS hnS hB hAB hT hσ

/-- 栅栏接上 `S` 的闭曲线及其提升：第 `u+1 … v+β` 行是 `S`，第 `u+1−β … v` 行是 `S + T`。 -/
theorem exists_curve :
    ∃ m, ∃ S₂ : M.VFCurve m, ∃ Λ₂ : St.FsLift S₂, S₂.IsSimple ∧ St.FsTransverse S₂ ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) → Λ₂.sep r = Λ.sep r) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        Λ₂.sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) T)) T) ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx r) ∧ S₂.outC (Λ₂.idx r) = S.outC (Λ.idx r)) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx (r - det (τ.cls St.A) T)) ∧
        S₂.outC (Λ₂.idx r) = S.outC (Λ.idx (r - det (τ.cls St.A) T))) := by
  set β := det (τ.cls St.A) (St.Y - T) with hβdef
  set σ := det (τ.cls St.A) T with hσdef
  set N := det (τ.cls St.A) St.Y with hNdef
  have hβN : β = N - σ := by rw [hβdef, det_sub_right]
  have hβpos : 0 < β := by have := Br.hvu; have := Br.hlen; omega
  set r₀ := Br.v + 1 with hr₀
  set Yc := St.Y - T with hYc
  -- 基本区间里的性质
  have base : ∀ r, r₀ ≤ r → r < r₀ + β →
      Br.bo r ∈ St.A ∧ St.lev (Br.bo r) (Br.bz r) = r ∧
      M.vert (Br.bci r) = M.vert (Br.bo r) ∧ M.vert (Br.bco r) = M.vert (Br.bo r) ∧
      Br.bci r ≠ Br.bco r := by
    intro r h1 h2
    by_cases hu : r ≤ Br.u
    · simp only [bo, bz, bci, bco, if_pos hu]
      have hv : Br.v < r := by omega
      exact ⟨Br.w_mem r hv hu, Br.w_row r hv hu, Br.cl_vert r hv hu, Br.ch_vert r hv hu,
        Br.ne r hv hu⟩
    · simp only [bo, bz, bci, bco, if_neg hu]
      exact ⟨Λ.o_mem r, Λ.row r, (Λ.o_vert r).symm, (S.fsVert_outC _).trans (Λ.o_vert r).symm,
        S.ne _⟩
  -- 延拓
  let o := fsExt β r₀ Br.bo
  let z := fsExtZ β r₀ Yc Br.bz
  let ci := fsExt β r₀ Br.bci
  let co := fsExt β r₀ Br.bco
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = β := ⟨(β - 1).toNat, by omega⟩
  have hgen : ∀ r, ∃ r', r₀ ≤ r' ∧ r' < r₀ + β ∧ ∃ q : ℤ, r = r' + q * β ∧
      o r = Br.bo r' ∧ z r = Br.bz r' + q • Yc ∧ ci r = Br.bci r' ∧ co r = Br.bco r' := by
    intro r
    obtain ⟨h1, h2, h3⟩ := fs_ext_decomp hβpos r₀ r
    exact ⟨_, h2, h3, _, h1, rfl, rfl, rfl, rfl⟩
  have hlevYc : ∀ (d : D) (x : ℤ × ℤ) (q : ℤ), St.lev d (x + q • Yc) = St.lev d x + q * β := by
    intro d x q
    rw [St.lev_shift]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hβdef, hYc]
    ring
  have hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc := fun r => by
    rw [hm]; exact fsExtZ_per hβpos r₀ Yc _ r
  have hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hmem : ∀ r, o r ∈ St.A := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -⟩ := hgen r
    rw [ho]; exact (base r' h1 h2).1
  have hrow : ∀ r, St.lev (o r) (z r) = r := fun r => by
    obtain ⟨r', h1, h2, q, hr, ho, hz, -⟩ := hgen r
    rw [ho, hz, hlevYc, (base r' h1 h2).2.1, hr]
  have hvi : ∀ r, M.vert (ci r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, hi, -⟩ := hgen r
    rw [ho, hi]; exact (base r' h1 h2).2.2.1
  have hvo : ∀ r, M.vert (co r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, -, hc⟩ := hgen r
    rw [ho, hc]; exact (base r' h1 h2).2.2.2.1
  have hne : ∀ r, ci r ≠ co r := fun r => by
    obtain ⟨r', h1, h2, q, -, -, -, hi, hc⟩ := hgen r
    rw [hi, hc]; exact (base r' h1 h2).2.2.2.2
  -- 握手
  have hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β →
      FsHs M St.G (Br.bco r) (Br.bz r) (Br.bci (r + 1)) (Br.bz (r + 1)) := by
    intro r h1 h2
    by_cases hu : r + 1 ≤ Br.u
    · have hu' : r ≤ Br.u := by omega
      simp only [bco, bz, bci, if_pos hu, if_pos hu']
      exact Br.link r (by omega) (by omega)
    · by_cases hu' : r ≤ Br.u
      · have hru : r = Br.u := by omega
        simp only [bco, bz, bci, if_neg hu, if_pos hu']
        rw [hru]
        exact Br.top
      · simp only [bco, bz, bci, if_neg hu, if_neg hu']
        exact Λ.hs r
  have hwrap : FsHs M St.G (Br.bco (r₀ + β - 1)) (Br.bz (r₀ + β - 1)) (Br.bci r₀)
      (Br.bz r₀ + Yc) := by
    have hu1 : ¬ (r₀ + β - 1 ≤ Br.u) := by have := Br.hlen; omega
    have hu2 : r₀ ≤ Br.u := by have := Br.hvu; omega
    simp only [bco, bz, bci, if_neg hu1, if_pos hu2]
    have e1 : r₀ + β - 1 = (Br.v - σ) + ((n : ℤ) + 1) := by push_cast at hnS; omega
    rw [e1, Λ.idx_period, Λ.pos_period, hcS]
    have := Br.bot.shift Yc
    rw [hYc, add_assoc, add_sub_cancel] at this
    exact this
  have hhs : ∀ r, FsHs M St.G (co r) (z r) (ci (r + 1)) (z (r + 1)) :=
    fsExt_hs hβpos r₀ Yc St.G Br.bz Br.bci Br.bco hbase hwrap
  obtain ⟨S₂, Λ₂, hcls, hΛo, hΛpos, hcorn⟩ := fs_curve_of_rows St m Yc r₀ o z ci co hpo hpz hpi hpc
    hmem hrow hvi hvo hne hhs
  have hn₂ : (((m + 1 : ℕ)) : ℤ) = det (τ.cls St.A) (τ.curveCls S₂) := by
    rw [hcls]; push_cast; rw [hm]
  refine ⟨m, S₂, Λ₂, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · -- 简单
    have hTY : det T Yc = 1 := by rw [hYc, det_sub_right, det_self, sub_zero]; exact hT
    have hΔ : det (τ.cls St.A - τ.cls B) Yc = 1 := by
      rw [hAB, hYc, det_sub_right, det_self, zero_sub]
      have : det St.Y T = -det T St.Y := by simp only [det]; ring
      rw [this, hT]; ring
    refine fs_isSimple_of_card τ (fs_primitive hTY)
      (fun k S' => det_cls_curveCls_le hτ St.hA S') (fun k S' => det_cls_curveCls_le hτ hB S')
      (by rw [hAB]; exact fs_primitive hT) hΔ ?_ S₂ hcls ?_
    · rw [hAB]; show β ≤ N; omega
    · rw [← hcls]; exact hn₂
  · have h := tight_local hτ St.hA S₂ hn₂ i
    exact ⟨h.2.1, h.2.2⟩
  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o r, Λ.pos r)
    rw [hΛo, hΛpos]
    show (fsExt β r₀ Br.bo r, fsExtZ β r₀ Yc Br.bz r) = _
    rw [fsExt_base _ hr1 hr2, fsExtZ_base _ _ hr1 hr2]
    simp only [bo, bz, if_neg hu]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have eo : o r = Λ.o (r + β) := by
      have := hpo r
      rw [hm] at this
      rw [← this]
      show fsExt β r₀ Br.bo (r + β) = _
      rw [fsExt_base _ hr1 hr2]
      simp only [bo, if_neg hu]
    have ez : z r = Λ.pos (r + β) - Yc := by
      have := hpz r
      rw [hm] at this
      rw [eq_sub_iff_add_eq, ← this]
      show fsExtZ β r₀ Yc Br.bz (r + β) = _
      rw [fsExtZ_base _ _ hr1 hr2]
      simp only [bz, if_neg hu]
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o (r - σ), Λ.pos (r - σ) + T)
    rw [hΛo, hΛpos, eo, ez, e1, Λ.o_period, Λ.pos_period, hcS, hYc]
    congr 1
    abel

  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    rw [(hcorn r).1, (hcorn r).2]
    show fsExt β r₀ Br.bci r = _ ∧ fsExt β r₀ Br.bco r = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu, and_self]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    have ei : ci r = ci (r + β) := by have := hpi r; rw [hm] at this; exact this.symm
    have eo : co r = co (r + β) := by have := hpc r; rw [hm] at this; exact this.symm
    rw [(hcorn r).1, (hcorn r).2, ei, eo]
    show fsExt β r₀ Br.bci (r + β) = _ ∧ fsExt β r₀ Br.bco (r + β) = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu]
    rw [e1, Λ.idx_period]
    exact ⟨rfl, rfl⟩

/-- **蓝弧的作用**：`R` 中第 `u+1 … v+β` 行的间隙沿弧走到第 `u+1−β … v` 行，必在 `R + T` 中。 -/
theorem reach_shift
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    {g h : St.Gap} (hg : Λ.Right g)
    (hg1 : Br.u < St.gRow g) (hg2 : St.gRow g ≤ Br.v + det (τ.cls St.A) (St.Y - T))
    (hgh : Relation.ReflTransGen St.gArc g h)
    (hh1 : Br.u - det (τ.cls St.A) (St.Y - T) < St.gRow h) (hh2 : St.gRow h ≤ Br.v) :
    Λ.Right (St.gAdd h (-T)) := by
  obtain ⟨m, S₂, Λ₂, hS₂, htr₂, hsame, hshift, -, -⟩ :=
    Br.exists_curve hτ hcS hnS hB hAB hT hσ
  have hg₂ : Λ₂.Right g := by
    obtain ⟨k, hk⟩ := hg
    exact ⟨k, by rw [hsame _ hg1 hg2]; exact hk⟩
  have key : ∀ x, Relation.ReflTransGen St.gArc g x → Λ₂.Right x := by
    intro x hx
    induction hx with
    | refl => exact hg₂
    | tail _ hbc ih => exact Λ₂.right_closed hS₂ htr₂ (hcross m S₂) ih hbc
  obtain ⟨k, hk⟩ := key h hgh
  rw [hshift _ hh1 hh2] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd h (-T)) = St.gRow h - det (τ.cls St.A) T := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  have e : ∀ (x : St.Gap) (w : ℤ × ℤ) (j : ℕ),
      ((St.gNext ^ j) (St.gAdd x w)).1 = (((St.gNext ^ j) x).1.1, ((St.gNext ^ j) x).1.2 + w) := by
    intro x w j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [St.fsNext_pow_succ_val, St.fsNext_pow_succ_val, ih]
      refine Prod.ext rfl ?_
      show ((St.gNext ^ j) x).1.2 + w + τ.ω ((St.gNext ^ j) x).1.1 =
        ((St.gNext ^ j) x).1.2 + τ.ω ((St.gNext ^ j) x).1.1 + w
      abel
  apply Subtype.ext
  simp only [St.gAdd_val, e, add_neg_cancel_right, Prod.mk.eta]

end FsBarrier

end GNW.CMap.TorusCoords.TightSetup
