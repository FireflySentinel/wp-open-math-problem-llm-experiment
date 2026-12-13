module

public import GNW.TorusSixArcHole

@[expose] public section

/-!
# 第 6.2 节：条带中的截弧投影到圆柱（GNW/TorusSixArc.lean 用）

`StripArc.exists_cylArc`：把 `StripArc` 变成圆柱 `S.cut` 中的 `CylArc`（`bL = hOut`、`bR = hIn`），第 `0..p` 个顶点
处升、第 `p+1..m` 个顶点处降。

* 角的选取：第 `k` 个顶点取 `P k`、`O k`（与 `V k` 同一条带顶点），`scf (P k) = Z k`、`ccf (O k) = Z (k+1)`；
  `arc.inC k = (P k).1`、`arc.outC k = (O k).1`。不在 `S` 上的顶点处 `scf = ccf`（`scf_eq_ccf`），由 `AtV.cases`
  直接取。起点是 `L` 份时取 `P 0 = (outC i, ·)`（`lcopy_vals` 与 `up 0` 给出 `Z 0 = scf (outC i, ·)`），
  终点是 `R` 份时取 `O m = (inC i, ·)`（`rcopy_vals` 与 `down m`）；`Z 1`、`Z m` 不在洞里，故另一个角不是切口角。
* `sum_flow_sector`：同一条带顶点处 `P`、`O`（顶点不在 `S` 上；或 `P` 是 `L` 份的切口角 `outC i`；或 `O` 是 `R` 份的
  切口角 `inC i`），圆柱扇区 `S.cut.sectorOf P.1 O.1` 上 `Q` 的流量和是 `hQ (ccf O) - hQ (scf P)`
  （`cut_sectorOf_of_not`、`cut_sectorOf_outC_left`、`cut_sectorOf_inC_right`、`sum_sectorOf_eq`，σ 势取
  `d ↦ hQ (cover.cornerFace (d, z))`，`IsHeight.rot`）。
* 流量和为 `1` 给出 `QUp`，为 `-1` 给出 `QDown`（`flow_sum_eq_card_sub`、`IsFamily.card_filter_out_le`、
  `IsFamily.card_filter_in_le`；扇区里的半边同在一个原顶点，`vert_of_mem_sectorOf`）。
* 简单性：`vert_inj`、`face_inj`、`hole`；`CylArc.inner`、`start`、`stop` 由 `inner`、`startS`、`stopS`。
* 辅助：`proj_lGap_snd`、`proj_rGap_snd`（间隙的圆柱面是洞）、`proj_corner`、`proj_corner_of_not`（不在洞里的面、
  不在 `S` 上的顶点处的面是某个非切口角的 `scf = ccf`）、`proj_up`、`proj_down`（流量和 `±1` 给出出边、入边）、
  `StripArc.proj_snd_ne`（相邻两面圆柱面不同）、`StripArc.proj_corners`（每个顶点处的两个角）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 辅助：洞、非切口角、扇区上的流量和 -/

section ProjAux

variable {n : ℕ} {S : M.VFCurve n}

/-- `L` 间隙的圆柱面是洞 `hOut`。 -/
lemma proj_lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.hOut := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = S.cut.cornerFace (S.outC 0)
  rw [← VFCurve.cut_cornerFace_outC hS (sIdx n k) 0, CMap.cornerFace_eq, VFCurve.cut_α]

/-- `R` 间隙的圆柱面是洞 `hIn`。 -/
lemma proj_rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.hIn := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = S.cut.cornerFace (S.inC 0)
  rw [← VFCurve.cut_cornerFace_inC hS (sIdx n k) 0, VFCurve.cut_cornerFace_inC_eq_face hS]

/-- 不在洞里的面在它所在的条带顶点处是某个非切口角 `q` 的面，`scf q = ccf q`。 -/
lemma proj_corner (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ}
    (hX : X.2 ≠ S.hOut ∧ X.2 ≠ S.hIn) (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ τ.scf S q = X ∧ τ.ccf S q = X := by
  obtain ⟨q, hq, hXq⟩ := h.cases
  have h2 : X.2 = S.cut.cornerFace q.1 := by
    rcases hXq with rfl | rfl
    · exact scf_snd q
    · exact ccf_snd q
  have hnc : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i := fun i =>
    ⟨fun hqi => hX.2 (by rw [h2, hqi]; exact VFCurve.cut_cornerFace_inC hS i 0),
      fun hqo => hX.1 (by rw [h2, hqo]; exact VFCurve.cut_cornerFace_outC hS i 0)⟩
  have he : τ.scf S q = τ.ccf S q := scf_eq_ccf hnc
  rcases hXq with rfl | rfl
  · exact ⟨q, hq, rfl, he.symm⟩
  · exact ⟨q, hq, he, rfl⟩

/-- 不在 `S` 上的条带顶点处的面是某个角 `q` 的面，`scf q = ccf q`。 -/
lemma proj_corner_of_not (X : τ.SFace S) {u : D × ℤ × ℤ} (hu : ∀ i, M.vert u.1 ≠ S.vertex i)
    (h : τ.AtV S X u) : ∃ q, SameSV S u q ∧ τ.scf S q = X ∧ τ.ccf S q = X := by
  obtain ⟨q, hq, hXq⟩ := h.cases
  have hqv : ∀ i, M.vert q.1 ≠ S.vertex i := fun i => by rw [← hq.vert]; exact hu i
  have he : τ.scf S q = τ.ccf S q := scf_eq_ccf (VFCurve.not_corner_of_vert_ne_all hqv)
  rcases hXq with rfl | rfl
  · exact ⟨q, hq, rfl, he.symm⟩
  · exact ⟨q, hq, he, rfl⟩

end ProjAux

/-- 一个顶点处的半边集上圈组流量和为 `1`：有出边在里面，入边反向都不在里面。 -/
lemma proj_up {Q K : Finset D} (hQ : M.IsFamily Q) {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v)
    (h : ∑ d ∈ K, M.flow Q d = 1) : (∃ o ∈ Q, o ∈ K) ∧ ∀ e ∈ Q, M.α e ∉ K := by
  rw [flow_sum_eq_card_sub] at h
  have h1 := hQ.card_filter_out_le hK
  have hb : (K.filter fun d => M.α d ∈ Q).card = 0 := by omega
  obtain ⟨o, ho⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter (· ∈ Q)).card)
  rw [Finset.mem_filter] at ho
  refine ⟨⟨o, ho.2, ho.1⟩, fun e he hαe => ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
  exact hb hαe (by rw [M.α_α']; exact he)

/-- 一个顶点处的半边集上圈组流量和为 `-1`：出边都不在里面，有入边反向在里面。 -/
lemma proj_down {Q K : Finset D} (hQ : M.IsFamily Q) {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v)
    (h : ∑ d ∈ K, M.flow Q d = -1) : (∀ o ∈ Q, o ∉ K) ∧ ∃ e ∈ Q, M.α e ∈ K := by
  rw [flow_sum_eq_card_sub] at h
  have h2 := hQ.card_filter_in_le hK
  have ha : (K.filter (· ∈ Q)).card = 0 := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter fun d => M.α d ∈ Q).card)
  rw [Finset.mem_filter] at hd
  refine ⟨fun o ho hoK => ?_, ⟨M.α d, hd.2, by rw [M.α_α']; exact hd.1⟩⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha
  exact ha hoK ho

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

/-- 同一条带顶点处两角之间圆柱扇区上 `Q` 的流量和。 -/
theorem sum_flow_sector {P O : D × ℤ × ℤ} (hPO : SameSV E.S P O)
    (h : (∀ i, M.vert P.1 ≠ E.S.vertex i) ∨
      (∃ i, P.1 = E.S.outC i ∧ O.1 ∈ E.S.sector i) ∨
      (∃ i, O.1 = E.S.inC i ∧ M.vert P.1 = E.S.vertex i ∧ P.1 ∉ E.S.sector i ∧ P.1 ≠ E.S.inC i)) :
    ∑ d ∈ E.S.cut.sectorOf P.1 O.1, M.flow C.Q d =
      C.hQ (τ.ccf E.S O).1 - C.hQ (τ.scf E.S P).1 := by
  have hv : M.vert P.1 = M.vert O.1 := hPO.vert
  have hrot : ∀ c, C.hQ (τ.cover.cornerFace (M.σ c, P.2)) =
      C.hQ (τ.cover.cornerFace (c, P.2)) + M.flow C.Q (M.σ c) := fun c => C.hQh.rot (c, P.2)
  have hsum : ∀ {x y : D}, M.σ.SameCycle x y → ∑ d ∈ M.sectorOf x y, M.flow C.Q d =
      C.hQ (τ.cover.cornerFace (y, P.2)) - C.hQ (τ.cover.cornerFace (x, P.2)) := fun hxy =>
    M.sum_sectorOf_eq (f := M.flow C.Q) (Q := fun c => C.hQ (τ.cover.cornerFace (c, P.2))) hrot hxy
  have hO : (τ.ccf E.S O).1 = τ.cover.cornerFace (O.1, P.2) := by
    rw [ccf_fst]
    exact congrArg τ.cover.cornerFace (Prod.ext rfl hPO.1.symm)
  have hP : ∀ c, E.S.cut.σ P.1 = M.σ c → (τ.scf E.S P).1 = τ.cover.cornerFace (c, P.2) := by
    intro c hc
    show τ.cover.face (E.S.cut.σ P.1, P.2) = τ.cover.face (M.σ c, P.2)
    rw [hc]
  rw [hO]
  rcases h with hnot | ⟨i, hpo, ho⟩ | ⟨i, hoi, hpv, hps, hpi⟩
  · rw [VFCurve.cut_sectorOf_of_not hnot hv, hsum ((M.vert_eq_iff _ _).1 hv),
      hP P.1 (VFCurve.cut_σ_of_ne (VFCurve.not_corner_of_vert_ne_all hnot))]
  · have hc : E.S.cut.σ P.1 = M.σ (E.S.inC i) := by rw [hpo]; exact VFCurve.cut_σ_outC E.hS i
    rw [hpo, VFCurve.cut_sectorOf_outC_left E.hS i ho,
      hsum ((M.vert_eq_iff (E.S.inC i) O.1).1 (VFCurve.mem_sector_vert ho).symm), hP _ hc]
  · have hc : E.S.cut.σ P.1 = M.σ P.1 :=
      VFCurve.cut_σ_of_ne (VFCurve.not_corner_of_inC_part E.hS hpv hps hpi)
    rw [hoi, VFCurve.cut_sectorOf_inC_right E.hS i hpv hps hpi,
      hsum ((M.vert_eq_iff P.1 (E.S.inC i)).1 hpv), hP _ hc]

end ArcCtx

namespace StripArc

variable {C : E.ArcCtx}

lemma proj_one_le (A : E.StripArc C) : 1 ≤ A.m := by
  have := A.hp
  omega

/-- 相邻两面的圆柱面不同（`Z 0`、`Z (m+1)` 在洞里，内部面不在洞里且两两不同）。 -/
lemma proj_snd_ne (A : E.StripArc C) {k : ℕ} (hk : k ≤ A.m) : (A.Z k).2 ≠ (A.Z (k + 1)).2 := by
  intro h
  have hm1 := A.proj_one_le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨j, hj⟩ := A.start
    have h1 : (A.Z 1).2 = E.S.hOut := by
      rw [show (A.Z 1).2 = (A.Z 0).2 from h.symm, hj, proj_lGap_snd E.hS]
    exact (A.hole 1 le_rfl hm1).1 h1
  · rcases Nat.lt_or_ge k A.m with hkm | hkm
    · have := A.face_inj k (k + 1) hk0 hk (by omega) (by omega) h
      omega
    · obtain rfl : k = A.m := le_antisymm hk hkm
      obtain ⟨j, hj⟩ := A.stop
      have h1 : (A.Z A.m).2 = E.S.hIn := by rw [h, hj, proj_rGap_snd E.hS]
      exact (A.hole A.m hm1 le_rfl).2 h1

/-- 第 `k` 个顶点处的两个角：`scf P = Z k`、`ccf O = Z (k+1)`，扇区上的流量和是 `hQ` 之差；起点在 `S` 上时
`P` 是洞角 `outC i`，终点在 `S` 上时 `O` 是洞角 `inC i`。 -/
lemma proj_corners (A : E.StripArc C) {k : ℕ} (hk : k ≤ A.m) :
    ∃ P O : D × ℤ × ℤ, SameSV E.S (A.V k) P ∧ SameSV E.S (A.V k) O ∧
      τ.scf E.S P = A.Z k ∧ τ.ccf E.S O = A.Z (k + 1) ∧
      ∑ d ∈ E.S.cut.sectorOf P.1 O.1, M.flow C.Q d = C.hQ (A.Z (k + 1)).1 - C.hQ (A.Z k).1 ∧
      (k = 0 → ∀ i, M.vert P.1 = E.S.vertex i → P.1 = E.S.outC i) ∧
      (k = A.m → ∀ i, M.vert O.1 = E.S.vertex i → O.1 = E.S.inC i) := by
  have hm1 := A.proj_one_le
  by_cases hv : ∀ i, M.vert (A.V k).1 ≠ E.S.vertex i
  · -- 顶点不在 `S` 上
    obtain ⟨P, hP, hPZ, -⟩ := proj_corner_of_not (A.Z k) hv (A.atL k hk)
    obtain ⟨O, hO, -, hOZ⟩ := proj_corner_of_not (A.Z (k + 1)) hv (A.atR k hk)
    have hPv : ∀ i, M.vert P.1 ≠ E.S.vertex i := fun i => by rw [← hP.vert]; exact hv i
    refine ⟨P, O, hP, hO, hPZ, hOZ, ?_, fun _ i hi => absurd hi (hPv i),
      fun _ i hi => absurd (hO.vert.trans hi) (hv i)⟩
    have := C.sum_flow_sector (hP.symm.trans hO) (Or.inl hPv)
    rw [hOZ, hPZ] at this
    exact this
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  have hk0m : k = 0 ∨ k = A.m := by
    by_contra hc
    push Not at hc
    exact A.inner k (Nat.pos_of_ne_zero hc.1) (lt_of_le_of_ne hk hc.2) i hi
  rcases hk0m with rfl | rfl
  · -- 起点在 `S` 上：`L` 份，`P` 取洞角 `outC i`
    have hsec := A.startS i hi
    have hr : τ.InStripD E.S (A.V 0) :=
      AtV.inStripD E.hS (A.inStrip 0 (Nat.zero_le _)) (A.atL 0 (Nat.zero_le _))
    have hP : SameSV E.S (A.V 0) (E.S.outC i, (A.V 0).2) :=
      sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i _).2 hsec)
    obtain ⟨O, hO, -, hOZ⟩ := proj_corner E.hS (A.hole 1 le_rfl hm1) (A.atR 0 (Nat.zero_le _))
    obtain ⟨k0, hs0, -, hvals⟩ := C.lcopy_vals hr hsec
    obtain ⟨j, hj⟩ := A.start
    have h0 := (hvals (A.Z 0) (A.atL 0 (Nat.zero_le _))).2.2
    have h1 := (hvals (A.Z 1) (A.atR 0 (Nat.zero_le _))).2.2
    have hup : C.hQ (A.Z 1).1 = C.hQ (A.Z 0).1 + 1 := A.up 0 (Nat.zero_le _)
    have hZ0 : C.hQ (A.Z 0).1 = j := by rw [hj]; exact C.hQL j
    have hjk : j = k0 := by omega
    have hPZ : τ.scf E.S (E.S.outC i, (A.V 0).2) = A.Z 0 := by rw [hs0, hj, hjk]
    have hOs : O.1 ∈ E.S.sector i :=
      (VFCurve.cut_vert_eq_outC_iff E.hS i _).1
        (hO.cut_vert.symm.trans ((VFCurve.cut_vert_eq_outC_iff E.hS i _).2 hsec))
    refine ⟨(E.S.outC i, (A.V 0).2), O, hP, hO, hPZ, hOZ, ?_, fun _ i' hi' => ?_,
      fun h => absurd h (by omega)⟩
    · have := C.sum_flow_sector (hP.symm.trans hO) (Or.inr (Or.inl ⟨i, rfl, hOs⟩))
      rw [hOZ, hPZ] at this
      exact this
    · have : i = i' := E.hS.1 ((VFCurve.vert_outC E.S i).symm.trans hi')
      subst this
      rfl
  · -- 终点在 `S` 上：`R` 份，`O` 取洞角 `inC i`
    have hsec := A.stopS i hi
    have hr : τ.InStripD E.S (A.V A.m) :=
      AtV.inStripD E.hS (A.inStrip A.m (Nat.le_succ _)) (A.atL A.m le_rfl)
    have hcut : E.S.cut.vert (A.V A.m).1 = E.S.cut.vert (E.S.inC i) :=
      (VFCurve.cut_vert_eq_inC_iff E.hS i _).2 ⟨hi, hsec⟩
    have hO : SameSV E.S (A.V A.m) (E.S.inC i, (A.V A.m).2) := sameSV_of_cut_vert rfl hcut
    obtain ⟨P, hP, hPZ, -⟩ := proj_corner E.hS (A.hole A.m hm1 le_rfl) (A.atL A.m le_rfl)
    obtain ⟨k0, -, hc0, hvals⟩ := C.rcopy_vals hr hi hsec
    obtain ⟨j, hj⟩ := A.stop
    have h0 := (hvals (A.Z A.m) (A.atL A.m le_rfl)).2.2
    have h1 := (hvals (A.Z (A.m + 1)) (A.atR A.m le_rfl)).2.2
    have hdn := A.down A.m A.hp le_rfl
    have hZ : C.hQ (A.Z (A.m + 1)).1 = j + 1 := by rw [hj]; exact C.hQR j
    have hjk : j = k0 := by omega
    have hOZ : τ.ccf E.S (E.S.inC i, (A.V A.m).2) = A.Z (A.m + 1) := by rw [hc0, hj, hjk]
    have hPc := (VFCurve.cut_vert_eq_inC_iff E.hS i P.1).1 (hP.cut_vert.symm.trans hcut)
    have hPi : P.1 ≠ E.S.inC i := by
      intro h
      apply (A.hole A.m hm1 le_rfl).2
      rw [← hPZ, scf_snd, h]
      exact VFCurve.cut_cornerFace_inC E.hS i 0
    refine ⟨P, (E.S.inC i, (A.V A.m).2), hP, hO, hPZ, hOZ, ?_, fun h => absurd h.symm (by omega),
      fun _ i' hi' => ?_⟩
    · have := C.sum_flow_sector (hP.symm.trans hO) (Or.inr (Or.inr ⟨i, rfl, hPc.1, hPc.2, hPi⟩))
      rw [hOZ, hPZ] at this
      exact this
    · have : i = i' := E.hS.1 (show E.S.vertex i = E.S.vertex i' from hi')
      subst this
      rfl

/-- **投影成圆柱中的截弧**。 -/
theorem exists_cylArc (A : E.StripArc C) :
    ∃ CA : CylArc E.S, CA.bL = E.S.hOut ∧ CA.bR = E.S.hIn ∧
      ∃ p : ℕ, p < CA.m ∧ (∀ k : Fin (CA.m + 1), k.val ≤ p → CA.QUp C.Q k) ∧
        ∀ k : Fin (CA.m + 1), p < k.val → CA.QDown C.Q k := by
  have hm1 := A.proj_one_le
  choose P O hP hO hPZ hOZ hsum hstart hstop using
    fun k : Fin (A.m + 1) => A.proj_corners (Nat.lt_succ_iff.1 k.2)
  have hin : ∀ k : Fin (A.m + 1), E.S.cut.cornerFace (P k).1 = (A.Z k).2 := fun k => by
    rw [← hPZ k]
    exact (scf_snd _).symm
  have hout : ∀ k : Fin (A.m + 1), E.S.cut.cornerFace (O k).1 = (A.Z (k + 1)).2 := fun k => by
    rw [← hOZ k]
    exact (ccf_snd _).symm
  have hZ0 : (A.Z 0).2 = E.S.hOut := by
    obtain ⟨j, hj⟩ := A.start
    rw [hj, proj_lGap_snd E.hS]
  have hZm : (A.Z (A.m + 1)).2 = E.S.hIn := by
    obtain ⟨j, hj⟩ := A.stop
    rw [hj, proj_rGap_snd E.hS]
  have hinner : ∀ i : Fin A.m, E.S.cut.cornerFace (O i.castSucc).1 = (A.Z (i + 1)).2 :=
    fun i => hout i.castSucc
  let arc : E.S.cut.VFArc E.S.hOut E.S.hIn A.m :=
    { inC := fun k => (P k).1
      outC := fun k => (O k).1
      same_vertex := fun k => ((hP k).symm.trans (hO k)).2
      ne := fun k h => A.proj_snd_ne (Nat.lt_succ_iff.1 k.2)
        ((hin k).symm.trans ((congrArg E.S.cut.cornerFace h).trans (hout k)))
      start := (hin 0).trans hZ0
      stop := (hout (Fin.last A.m)).trans hZm
      same_face := fun i => (hinner i).trans (hin i.succ).symm }
  have hsimple : arc.IsSimple := by
    refine ⟨fun k k' h => ?_, fun i i' h => ?_, fun i => ?_, ?_⟩
    · apply Fin.ext
      exact A.vert_inj k k' (Nat.lt_succ_iff.1 k.2) (Nat.lt_succ_iff.1 k'.2)
        ((hP k).cut_vert.trans (h.trans (hP k').cut_vert.symm))
    · apply Fin.ext
      have hi := i.2
      have hi' := i'.2
      have := A.face_inj (i + 1) (i' + 1) (by omega) (by omega) (by omega) (by omega)
        ((hinner i).symm.trans (h.trans (hinner i')))
      omega
    · have hi := i.2
      have := A.hole (i + 1) (by omega) (by omega)
      exact ⟨fun h => this.1 ((hinner i).symm.trans h), fun h => this.2 ((hinner i).symm.trans h)⟩
    · exact fun h => VFCurve.cut_cornerFace_inC_ne_outC E.hS 0 0 h.symm
  refine ⟨⟨A.m, E.S.hOut, E.S.hIn, arc, hsimple, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩, rfl, rfl, A.p,
    A.hp, ?_, ?_⟩
  · intro k hk0 hkm i h
    exact A.inner k hk0 hkm i ((hP k).vert.trans h)
  · intro i h
    exact Or.inr (Or.inl (hstart 0 rfl i h))
  · intro i h
    exact Or.inl (hstop (Fin.last A.m) rfl i h)
  · intro k hk
    have hs : ∑ d ∈ E.S.cut.sectorOf (P k).1 (O k).1, M.flow C.Q d = 1 := by
      rw [hsum k, A.up k hk]
      ring
    exact proj_up C.hQf (fun d hd => VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_of_mem_sectorOf hd))
      hs
  · intro k hk
    have hs : ∑ d ∈ E.S.cut.sectorOf (P k).1 (O k).1, M.flow C.Q d = -1 := by
      rw [hsum k, A.down k hk (Nat.lt_succ_iff.1 k.2)]
      ring
    exact proj_down C.hQf
      (fun d hd => VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_of_mem_sectorOf hd)) hs

end StripArc

end SixData

end GNW.CMap.TorusCoords
