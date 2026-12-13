module

public import GNW.TorusFiveBlueArcStrip

@[expose] public section

/-!
# PROOF.md 4.2 的蓝弧：投影成圆柱中的截弧

`BStrip.exists_cylArc`：把截取后的蓝弧（条带中，面 `Z 0..m+1`、顶点 `V 0..m`，`ψ` 每过一个顶点升一）投影成圆柱
`S.cut` 中从 `hIn` 到 `hOut` 的截弧 `CylArc`，`A` 在弧的每个顶点处正向穿过（`APos`）。

* 角的选取（`PSpec`、`OSpec`）：第 `k` 个顶点的进角 `P k`、出角 `O k` 与 `V k` 同一条带顶点。`V k` 是 `S` 的 `R` 份时
  （只能 `k = 0`）`P k` 取切口角 `inC i`，否则取非切口角、`scf (P k) = Z k`；`V k` 是 `L` 份时（只能 `k = m`）`O k`
  取切口角 `outC i`，否则取非切口角、`ccf (O k) = Z (k+1)`（`exists_noncut`：内部面不在洞里，`Z 0` 在 `hIn`、
  `Z (m+1)` 在 `hOut`）。
* `sector_sum`：圆柱扇区上 `A` 的流量和，`R` 份处为 `0`，其余为 `1`（`cut_sectorOf_*` 化为原图扇区，σ 势取
  `c ↦ ψ (cover.cornerFace (c, z))`，`rcopy_vals`、`lcopy_vals`）。流量和为 `1` 给出 `APos` 的三条
  （`of_flow_sum_one`）；`R` 份处 `A` 的出边都在 `S` 的扇区里（`tight_local`），弧的扇区里没有，流量和为 `0`
  给出入边一条（`of_flow_sum_zero`）。
* 简单：投影相同的面、顶点相差 `Γ` 的整数倍平移，`ψ` 差 `t (n + 1)`，而弧上 `ψ` 的跨度小于 `n + 1`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace BlueCtx

variable {τ : M.TorusCoords} {C : BlueCtx τ}

/-- `a = b + t N`、`|a - b| < N` 则 `a = b`。 -/
lemma eq_of_eq_add_mul {a b t N : ℤ} (hN : 0 < N) (h : a = b + t * N) (hab : |a - b| < N) :
    a = b := by
  rw [abs_lt] at hab
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have : t * N ≤ -N := by nlinarith
    linarith
  · subst ht; simpa using h
  · have : N ≤ t * N := by nlinarith
    linarith

lemma hIn_ne_hOut (C : BlueCtx τ) : C.S.hIn ≠ C.S.hOut :=
  VFCurve.cut_cornerFace_inC_ne_outC C.hS 0 0

namespace BStrip

variable (B : C.BStrip)

lemma inStrip : ∀ k ≤ B.m + 1, τ.InStrip C.S (B.Z k) :=
  C.inStrip_chain B.inStrip0 fun k hk => ⟨B.atL k hk, B.atR k hk⟩

lemma inStripD {k : ℕ} (hk : k ≤ B.m) : τ.InStripD C.S (B.V k) :=
  AtV.inStripD C.hS (B.inStrip k (by omega)) (B.atL k hk)

lemma up_succ {k : ℕ} (hk : k ≤ B.m) : C.ψ (B.Z (k + 1)).1 = C.ψ (B.Z k).1 + 1 := by
  rw [B.up k (by omega), B.up (k + 1) (by omega)]; push_cast; ring

/-- 内部面投影两两不同。 -/
lemma face_inj {k k' : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ B.m) (hk1' : 1 ≤ k') (hk' : k' ≤ B.m)
    (h : (B.Z k).2 = (B.Z k').2) : k = k' := by
  obtain ⟨t, ht⟩ := C.face_shift (B.inStrip k (by omega)) (B.inStrip k' (by omega)) h
    (B.hole k hk1 hk).1 (B.hole k hk1 hk).2
  have e := congrArg (fun X : τ.SFace C.S => C.ψ X.1) ht
  simp only [C.ψ_sshift, B.up k (by omega), B.up k' (by omega)] at e
  have hm := B.hm
  have : (k' : ℤ) = k := by
    refine eq_of_eq_add_mul (N := (C.n : ℤ) + 1) (t := t) (by positivity) (by linarith) ?_
    rw [abs_lt]; constructor <;> omega
  exact_mod_cast this.symm

/-- 顶点投影两两不同。 -/
lemma vert_inj {k k' : ℕ} (hk : k ≤ B.m) (hk' : k' ≤ B.m)
    (h : C.S.cut.vert (B.V k).1 = C.S.cut.vert (B.V k').1) : k = k' := by
  obtain ⟨t, ht⟩ := C.vert_shift (B.inStripD hk) (B.inStripD hk') h
  have h1 : τ.AtV C.S (τ.sshift C.S (t • τ.curveCls C.S) (B.Z k)) (B.V k') :=
    ((B.atL k hk).translate _).congr ht
  have h2 : τ.AtV C.S (τ.sshift C.S (t • τ.curveCls C.S) (B.Z (k + 1))) (B.V k') :=
    ((B.atR k hk).translate _).congr ht
  have e2 := C.ψ_atV h2 (B.atL k' hk')
  have e3 := C.ψ_atV h1 (B.atR k' hk')
  rw [C.ψ_sshift, B.up (k + 1) (by omega), B.up k' (by omega)] at e2
  rw [C.ψ_sshift, B.up k (by omega), B.up (k' + 1) (by omega)] at e3
  rw [abs_le] at e2 e3
  push_cast at e2 e3
  have hm := B.hm
  have : (k' : ℤ) = k := by
    refine eq_of_eq_add_mul (N := (C.n : ℤ) + 1) (t := t) (by positivity)
      (by linarith [e2.2, e3.1]) ?_
    rw [abs_lt]; constructor <;> omega
  exact_mod_cast this.symm

/-! ## 角的选取 -/

/-- `V k` 是 `S` 的第 `i` 个顶点的 `R` 份。 -/
def RC (k : ℕ) (i : Fin (C.n + 1)) : Prop :=
  M.vert (B.V k).1 = C.S.vertex i ∧ (B.V k).1 ∉ C.S.sector i

/-- 进角的规定。 -/
def PSpec (k : ℕ) (P : D × ℤ × ℤ) : Prop :=
  SameSV C.S (B.V k) P ∧ ((∃ i, B.RC k i ∧ P.1 = C.S.inC i) ∨
    ((∀ i, ¬ B.RC k i) ∧ (∀ j, P.1 ≠ C.S.inC j ∧ P.1 ≠ C.S.outC j) ∧ τ.scf C.S P = B.Z k))

/-- 出角的规定。 -/
def OSpec (k : ℕ) (O : D × ℤ × ℤ) : Prop :=
  SameSV C.S (B.V k) O ∧ ((∃ i, (B.V k).1 ∈ C.S.sector i ∧ O.1 = C.S.outC i) ∨
    ((∀ i, (B.V k).1 ∉ C.S.sector i) ∧ (∀ j, O.1 ≠ C.S.inC j ∧ O.1 ≠ C.S.outC j) ∧
      τ.ccf C.S O = B.Z (k + 1)))

lemma exists_P {k : ℕ} (hk : k ≤ B.m) : ∃ P, B.PSpec k P := by
  by_cases h : ∃ i, B.RC k i
  · obtain ⟨i, hi⟩ := h
    exact ⟨(C.S.inC i, (B.V k).2), C.sameSV_inC hi.1 hi.2, Or.inl ⟨i, hi, rfl⟩⟩
  · have hn : ∀ i, ¬ B.RC k i := fun i hi => h ⟨i, hi⟩
    have hnc0 : ∀ q : D × ℤ × ℤ, SameSV C.S (B.V k) q → C.S.cut.cornerFace q.1 = (B.Z k).2 →
        ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j := by
      intro q hq hc j
      refine ⟨fun hj => hn j (C.inC_corner hq hj), fun hj => ?_⟩
      rw [hj, VFCurve.cut_cornerFace_outC C.hS j 0] at hc
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact C.hIn_ne_hOut (B.start.symm.trans hc.symm)
      · exact (B.hole k hk0 hk).2 hc.symm
    obtain ⟨q, hq, hnc, hscf, -⟩ := C.exists_noncut (B.atL k hk) hnc0
    exact ⟨q, hq, Or.inr ⟨hn, hnc, hscf⟩⟩

lemma exists_O {k : ℕ} (hk : k ≤ B.m) : ∃ O, B.OSpec k O := by
  by_cases h : ∃ i, (B.V k).1 ∈ C.S.sector i
  · obtain ⟨i, hi⟩ := h
    exact ⟨(C.S.outC i, (B.V k).2), C.sameSV_outC hi, Or.inl ⟨i, hi, rfl⟩⟩
  · have hn : ∀ i, (B.V k).1 ∉ C.S.sector i := fun i hi => h ⟨i, hi⟩
    have hnc0 : ∀ q : D × ℤ × ℤ, SameSV C.S (B.V k) q →
        C.S.cut.cornerFace q.1 = (B.Z (k + 1)).2 → ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j := by
      intro q hq hc j
      refine ⟨fun hj => ?_, fun hj => hn j (C.outC_corner hq hj)⟩
      rw [hj, VFCurve.cut_cornerFace_inC C.hS j 0] at hc
      rcases Nat.lt_or_ge k B.m with hkm | hkm
      · exact (B.hole (k + 1) (by omega) (by omega)).1 hc.symm
      · have hkm' : k = B.m := by omega
        rw [hkm'] at hc
        exact C.hIn_ne_hOut (hc.trans B.stop)
    obtain ⟨q, hq, hnc, -, hccf⟩ := C.exists_noncut (B.atR k hk) hnc0
    exact ⟨q, hq, Or.inr ⟨hn, hnc, hccf⟩⟩

lemma exists_PO : ∃ P O : ℕ → D × ℤ × ℤ, ∀ k ≤ B.m, B.PSpec k (P k) ∧ B.OSpec k (O k) := by
  have h : ∀ k, ∃ PO : (D × ℤ × ℤ) × (D × ℤ × ℤ), k ≤ B.m → B.PSpec k PO.1 ∧ B.OSpec k PO.2 := by
    intro k
    by_cases hk : k ≤ B.m
    · obtain ⟨P, hP⟩ := B.exists_P hk
      obtain ⟨O, hO⟩ := B.exists_O hk
      exact ⟨(P, O), fun _ => ⟨hP, hO⟩⟩
    · exact ⟨(B.V 0, B.V 0), fun h => absurd h hk⟩
  choose PO hPO using h
  exact ⟨fun k => (PO k).1, fun k => (PO k).2, fun k hk => hPO k hk⟩

/-! ## 扇区上的流量 -/

/-- `R` 份与 `L` 份不同时成立。 -/
lemma not_rc_of_mem {k : ℕ} {i i' : Fin (C.n + 1)} (hi : B.RC k i)
    (hi' : (B.V k).1 ∈ C.S.sector i') : False := by
  have hv : C.S.vertex i' = C.S.vertex i := (VFCurve.mem_sector_vert hi').symm.trans hi.1
  have hii : i' = i := C.hS.1 hv
  exact hi.2 (hii ▸ hi')

open Classical in
/-- 圆柱扇区上 `A` 的流量和：`R` 份处为 `0`，其余为 `1`。 -/
lemma sector_sum {k : ℕ} (hk : k ≤ B.m) {P O : D × ℤ × ℤ} (hP : B.PSpec k P)
    (hO : B.OSpec k O) :
    ∑ d ∈ C.S.cut.sectorOf P.1 O.1, M.flow C.A d = if ∃ i, B.RC k i then 0 else 1 := by
  obtain ⟨hPv, hP'⟩ := hP
  obtain ⟨hOv, hO'⟩ := hO
  set z := (B.V k).2 with hz
  have hPz : P = (P.1, z) := Prod.ext rfl hPv.1.symm
  have hOz : O = (O.1, z) := Prod.ext rfl hOv.1.symm
  have hψZ := B.up_succ hk
  let G : D → ℤ := fun c => C.ψ (τ.cover.cornerFace (c, z))
  have hG : ∀ c, G (M.σ c) = G c + M.flow C.A (M.σ c) := fun c => C.hψ.rot (c, z)
  have hPO : M.vert P.1 = M.vert O.1 := hPv.vert.symm.trans hOv.vert
  rcases hP' with ⟨i, hi, hPi⟩ | ⟨hnR, hPnc, hPs⟩
  · -- `R` 份
    rw [if_pos ⟨i, hi⟩]
    rcases hO' with ⟨i', hi', -⟩ | ⟨-, -, hOc⟩
    · exact (B.not_rc_of_mem hi hi').elim
    have hOv' : M.vert O.1 = C.S.vertex i ∧ O.1 ∉ C.S.sector i :=
      C.inC_corner (hOv.symm.trans (C.sameSV_inC hi.1 hi.2)) rfl
    rw [hPi, VFCurve.cut_sectorOf_inC_left C.hS i hOv'.1 hOv'.2,
      M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 ((VFCurve.vert_outC C.S i).trans hOv'.1.symm))]
    show C.ψ (τ.cover.cornerFace (O.1, z)) - C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = 0
    have e1 : τ.cover.cornerFace (O.1, z) = (B.Z (k + 1)).1 := by
      rw [← hOc, ccf_fst, ← hOz]
    have e2 : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (B.Z (k + 1)).1 := by
      rw [← C.scf_inC_fst]
      exact (C.rcopy_vals hi.1 hi.2 (B.atL k hk) (B.atR k hk) hψZ).1
    rw [e1, e2]; ring
  · -- 非 `R` 份
    rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]
    have hPfst : τ.cover.cornerFace (P.1, z) = (B.Z k).1 := by
      rw [← hPs, scf_eq_ccf hPnc, ccf_fst, ← hPz]
    rcases hO' with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
    · -- `L` 份
      have hPsec : P.1 ∈ C.S.sector i :=
        C.outC_corner (u := P) (q := (C.S.outC i, z)) (hPv.symm.trans (C.sameSV_outC hi)) rfl
      have hPv' : M.vert P.1 = M.vert (C.S.outC i) :=
        (VFCurve.mem_sector_vert hPsec).trans (VFCurve.vert_outC C.S i).symm
      rw [hOi, VFCurve.cut_sectorOf_outC_right C.hS i hPsec (hPnc i).2,
        M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 hPv')]
      show C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (P.1, z)) = 1
      have e : τ.cover.cornerFace (C.S.outC i, z) = (τ.ccf C.S (C.S.outC i, z)).1 :=
        (ccf_fst _).symm
      rw [hPfst, e, (C.lcopy_vals hi (B.atL k hk) (B.atR k hk) hψZ).2, hψZ]; ring
    · -- 不在 `S` 上
      have hnS : ∀ i, M.vert P.1 ≠ C.S.vertex i := by
        intro i hi
        have hvi : M.vert (B.V k).1 = C.S.vertex i := hPv.vert.trans hi
        by_cases hs : (B.V k).1 ∈ C.S.sector i
        · exact hnL i hs
        · exact hnR i ⟨hvi, hs⟩
      rw [VFCurve.cut_sectorOf_of_not hnS hPO,
        M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 hPO)]
      show C.ψ (τ.cover.cornerFace (O.1, z)) - C.ψ (τ.cover.cornerFace (P.1, z)) = 1
      have hOfst : τ.cover.cornerFace (O.1, z) = (B.Z (k + 1)).1 := by
        rw [← hOc, ccf_fst, ← hOz]
      rw [hPfst, hOfst, hψZ]; ring

/-! ## 截弧 -/

variable {B} {P O : ℕ → D × ℤ × ℤ} (hPO : ∀ k ≤ B.m, B.PSpec k (P k) ∧ B.OSpec k (O k))
include hPO

lemma P_rc {k : ℕ} (hk : k ≤ B.m) {i : Fin (C.n + 1)} (hi : B.RC k i) : (P k).1 = C.S.inC i := by
  rcases (hPO k hk).1.2 with ⟨i', hi', hPi'⟩ | ⟨hnR, -, -⟩
  · have : i' = i := C.hS.1 (hi'.1.symm.trans hi.1)
    rw [hPi', this]
  · exact (hnR i hi).elim

lemma O_lc {k : ℕ} (hk : k ≤ B.m) {i : Fin (C.n + 1)} (hi : (B.V k).1 ∈ C.S.sector i) :
    (O k).1 = C.S.outC i := by
  rcases (hPO k hk).2.2 with ⟨i', hi', hOi'⟩ | ⟨hnL, -, -⟩
  · have : i' = i := C.hS.1 ((VFCurve.mem_sector_vert hi').symm.trans (VFCurve.mem_sector_vert hi))
    rw [hOi', this]
  · exact (hnL i hi).elim

lemma P_cf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : C.S.cut.cornerFace (P k).1 = (B.Z k).2 := by
  rcases (hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← hPs, scf_snd]

lemma P0_cf : C.S.cut.cornerFace (P 0).1 = C.S.hIn := by
  rcases (hPO 0 (Nat.zero_le _)).1.2 with ⟨i, -, hPi⟩ | ⟨-, -, hPs⟩
  · rw [hPi]; exact VFCurve.cut_cornerFace_inC C.hS i 0
  · rw [← B.start, ← hPs, scf_snd]

lemma O_cf {k : ℕ} (hk : k < B.m) : C.S.cut.cornerFace (O k).1 = (B.Z (k + 1)).2 := by
  rcases (hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← hOc, ccf_snd]

lemma Om_cf : C.S.cut.cornerFace (O B.m).1 = C.S.hOut := by
  rcases (hPO B.m le_rfl).2.2 with ⟨i, -, hOi⟩ | ⟨-, -, hOc⟩
  · rw [hOi]; exact VFCurve.cut_cornerFace_outC C.hS i 0
  · rw [← B.stop, ← hOc, ccf_snd]

lemma PO_ne {k : ℕ} (hk : k ≤ B.m) : (P k).1 ≠ (O k).1 := by
  obtain ⟨⟨hPv, hP'⟩, ⟨hOv, hO'⟩⟩ := hPO k hk
  rcases hP' with ⟨i, -, hPi⟩ | ⟨-, hPnc, hPs⟩
  · rcases hO' with ⟨i', -, hOi'⟩ | ⟨-, hOnc, -⟩
    · rw [hPi, hOi']; exact VFCurve.inC_ne_outC C.hS i i'
    · rw [hPi]; exact fun h => (hOnc i).1 h.symm
  · rcases hO' with ⟨i', -, hOi'⟩ | ⟨-, -, hOc⟩
    · rw [hOi']; exact (hPnc i').2
    · intro h
      have hPO : P k = O k := Prod.ext h (hPv.1.symm.trans hOv.1)
      have e : B.Z k = B.Z (k + 1) := by
        rw [← hPs, scf_eq_ccf hPnc, hPO, hOc]
      have := B.up_succ hk
      rw [← e] at this
      omega

lemma same_vertex {k : ℕ} (hk : k ≤ B.m) : C.S.cut.σ.SameCycle (P k).1 (O k).1 :=
  (hPO k hk).1.1.2.symm.trans (hPO k hk).2.1.2

/-- 圆柱中的弧。 -/
noncomputable def arc : C.S.cut.VFArc C.S.hIn C.S.hOut B.m where
  inC k := (P k).1
  outC k := (O k).1
  same_vertex k := same_vertex hPO k.is_le
  ne k := PO_ne hPO k.is_le
  start := by
    show C.S.cut.cornerFace (P ((0 : Fin (B.m + 1)) : ℕ)).1 = C.S.hIn
    rw [Fin.val_zero]; exact P0_cf hPO
  stop := by
    show C.S.cut.cornerFace (O ((Fin.last B.m) : ℕ)).1 = C.S.hOut
    rw [Fin.val_last]; exact Om_cf hPO
  same_face i := by
    show C.S.cut.cornerFace (O (i.castSucc : ℕ)).1 = C.S.cut.cornerFace (P (i.succ : ℕ)).1
    rw [Fin.coe_castSucc, Fin.val_succ, O_cf hPO i.isLt, P_cf hPO (by omega) (by omega)]

lemma arc_inC (k : Fin (B.m + 1)) : (arc hPO).inC k = (P k).1 := rfl

lemma arc_outC (k : Fin (B.m + 1)) : (arc hPO).outC k = (O k).1 := rfl

lemma arc_vertex (k : Fin (B.m + 1)) : (arc hPO).vertex k = C.S.cut.vert (B.V k).1 :=
  ((hPO k k.is_le).1.1.cut_vert).symm

lemma arc_innerFace (k : Fin B.m) : (arc hPO).innerFace k = (B.Z (k + 1)).2 := by
  show C.S.cut.cornerFace (O (k.castSucc : ℕ)).1 = _
  rw [Fin.coe_castSucc, O_cf hPO k.isLt]

lemma arc_simple : (arc hPO).IsSimple := by
  refine ⟨fun k k' h => ?_, fun i j h => ?_, fun i => ⟨?_, ?_⟩, C.hIn_ne_hOut⟩
  · rw [arc_vertex, arc_vertex] at h
    exact Fin.ext (B.vert_inj k.is_le k'.is_le h)
  · rw [arc_innerFace, arc_innerFace] at h
    have := B.face_inj (by omega) (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) h
    exact Fin.ext (by omega)
  · rw [arc_innerFace]; exact (B.hole _ (by omega) (by have := i.isLt; omega)).1
  · rw [arc_innerFace]; exact (B.hole _ (by omega) (by have := i.isLt; omega)).2

/-- 圆柱中的截弧。 -/
noncomputable def cylArc : CylArc C.S where
  m := B.m
  bL := C.S.hIn
  bR := C.S.hOut
  arc := arc hPO
  simple := arc_simple hPO
  holes := Or.inr ⟨rfl, rfl⟩
  inner k hk0 hkm i hi := by
    rw [arc_inC] at hi
    have hv : M.vert (B.V k).1 = C.S.vertex i := (hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have := B.lcopym k k.is_le i hs
      omega
    · have := B.rcopy0 k k.is_le i hv hs
      omega
  start i hi := by
    have hP0 : (arc hPO).inC 0 = (P 0).1 := by rw [arc_inC, Fin.val_zero]
    rw [hP0] at hi ⊢
    have hv : M.vert (B.V 0).1 = C.S.vertex i := (hPO 0 (Nat.zero_le _)).1.1.vert.trans hi
    by_cases hs : (B.V 0).1 ∈ C.S.sector i
    · have hm0 : 0 = B.m := B.lcopym 0 (Nat.zero_le _) i hs
      refine Or.inr (Or.inr ⟨hm0.symm, Or.inr ?_⟩)
      rw [arc_outC, Fin.val_last, ← hm0]
      exact O_lc hPO (Nat.zero_le _) hs
    · exact Or.inl (P_rc hPO (Nat.zero_le _) ⟨hv, hs⟩)
  stop i hi := by
    have hOm : (arc hPO).outC (Fin.last B.m) = (O B.m).1 := by rw [arc_outC, Fin.val_last]
    rw [hOm] at hi ⊢
    have hv : M.vert (B.V B.m).1 = C.S.vertex i := (hPO B.m le_rfl).2.1.vert.trans hi
    by_cases hs : (B.V B.m).1 ∈ C.S.sector i
    · exact Or.inr (Or.inl (O_lc hPO le_rfl hs))
    · have hm0 : B.m = 0 := B.rcopy0 B.m le_rfl i hv hs
      refine Or.inr (Or.inr ⟨hm0, Or.inl ?_⟩)
      rw [arc_inC, Fin.val_zero]
      have hv0 : B.RC 0 i := by rw [hm0] at hv hs; exact ⟨hv, hs⟩
      exact P_rc hPO (Nat.zero_le _) hv0

lemma cylArc_sector (k : Fin ((cylArc hPO).m + 1)) :
    (cylArc hPO).sector k = C.S.cut.sectorOf (P k).1 (O k).1 := rfl

open Classical in
/-- `A` 在截弧的每个顶点处正向穿过。 -/
theorem cylArc_apos : (cylArc hPO).APos C.A := by
  have key : ∀ k : Fin (B.m + 1),
      (∀ d ∈ C.S.cut.sectorOf (P k).1 (O k).1, M.vert d = M.vert (P k).1) ∧
      ∑ d ∈ C.S.cut.sectorOf (P k).1 (O k).1, M.flow C.A d =
        if ∃ i, B.RC k i then 0 else 1 := fun k =>
    ⟨fun d hd => VFCurve.vert_eq_of_cut_vert_eq (C.S.cut.vert_of_mem_sectorOf hd),
      B.sector_sum k.is_le (hPO k k.is_le).1 (hPO k k.is_le).2⟩
  -- `R` 份处 `A` 的出边都不和 `inC i` 同在圆柱的一份里
  have hRA : ∀ (k : Fin (B.m + 1)) (i : Fin (C.n + 1)), B.RC k i → ∀ d ∈ C.A,
      C.S.cut.vert d = C.S.cut.vert (P k).1 → False := by
    intro k i hi d hd hdv
    rw [P_rc hPO k.is_le hi] at hdv
    obtain ⟨hdv', hds⟩ := (VFCurve.cut_vert_eq_inC_iff C.hS i d).1 hdv
    exact hds ((tight_local C.hτ C.hA C.S C.hSA i).2.1 d hd hdv')
  refine ⟨fun k d hd hdv => ?_, fun k e he hev => ?_, fun k hk => ?_⟩
  · -- 出边在扇区里
    change C.S.cut.vert d = C.S.cut.vert (P k).1 at hdv
    rw [cylArc_sector]
    obtain ⟨hK, hsum⟩ := key k
    by_cases hR : ∃ i, B.RC k i
    · obtain ⟨i, hi⟩ := hR
      exact (hRA k i hi d hd hdv).elim
    · rw [if_neg hR] at hsum
      exact (C.hA.of_flow_sum_one hK hsum).1 d hd (VFCurve.vert_eq_of_cut_vert_eq hdv)
  · -- 入边反向不在扇区里
    change C.S.cut.vert (M.α e) = C.S.cut.vert (P k).1 at hev
    rw [cylArc_sector]
    obtain ⟨hK, hsum⟩ := key k
    by_cases hR : ∃ i, B.RC k i
    · obtain ⟨i, hi⟩ := hR
      rw [if_pos ⟨i, hi⟩] at hsum
      refine of_flow_sum_zero (fun d hd hdA => ?_) hsum e he
      exact hRA k i hi d hdA (C.S.cut.vert_of_mem_sectorOf hd)
    · rw [if_neg hR] at hsum
      exact (C.hA.of_flow_sum_one hK hsum).2 e he (VFCurve.vert_eq_of_cut_vert_eq hev)
  · -- 不在 `S` 上的顶点有 `A` 的出边
    change ∀ i, M.vert (P k).1 ≠ C.S.vertex i at hk
    obtain ⟨-, hsum⟩ := key k
    have hR : ¬ ∃ i, B.RC k i := by
      rintro ⟨i, hi⟩
      exact hk i ((hPO k k.is_le).1.1.vert.symm.trans hi.1)
    rw [if_neg hR, flow_sum_eq_card_sub] at hsum
    obtain ⟨d, hd⟩ : ((C.S.cut.sectorOf (P k).1 (O k).1).filter (· ∈ C.A)).Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.2, C.S.cut.vert_of_mem_sectorOf hd.1⟩

end BStrip

end BlueCtx

end GNW.CMap.TorusCoords
