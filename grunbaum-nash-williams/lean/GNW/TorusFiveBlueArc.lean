module

public import GNW.TorusFiveBlueArcProj
public import GNW.TorusFoldArc
public import GNW.TorusFiveData

@[expose] public section

/-!
# PROOF.md 4.2：蓝区间给出下降截弧（事实 1 的前半）

紧围线 `S`（简单，`n + 1 = [cls A, Γ]`），`A` 的规范化面高 `ψ`（`ψ L[k] = k`，于是 `ψ R_T[j] = j + σ`，
`σ = [cls A, T]`）。蓝区间 `[v + 1, u]`：条带中从 `L[u]` 到 `R_T[v − σ]`（`ψ = v`）、长至多 `u − v < n + 1` 的面步行。

`exists_blueArc`：得到 `BlueArc A ψ T S u v`，即圆柱 `S.cut` 中从 `hIn` 到 `hOut` 的简单截弧 `CA`，`A` 在弧的每个
顶点处正向穿过（`APos`，4.1 `fold_core` 所需），连同它在条带中的位置：

* 弧倒着走原步行截下的一段：面 `Z 0..m+1`、顶点 `V 0..m`（`m = CA.m`），`ψ (Z k) = c + k`，
  `Z 0 = R_T[c − σ]`（`ψ = c`）、`Z (m+1) = L[c + m + 1]`，`v ≤ c`、`c + m + 1 ≤ u`。
* 弧的第 `k` 个顶点在圆柱中就是条带顶点 `V k`：`(CA.arc.inC k, (V k).2)`、`(CA.arc.outC k, (V k).2)` 都与 `V k`
  同一条带顶点；`k ≥ 1` 时 `scf (inC k, ·) = Z k`，`k < m` 时 `ccf (outC k, ·) = Z (k+1)`。
* PROOF.md 3.3 的 `v0`、`u0`（`v ≤ c ≤ v0 ≤ u0 ≤ c + m + 1 ≤ u`，`a0 = u0 − v0`）：
  弧起点若在 `S` 上，则是 `R_{v0}` 的 `R` 份（`v0 = c + 1`，进角是切口角 `inC`，位置 `sPos (v0 − σ) + T`），
  否则 `v0 = c`、起点所在洞面是 `Z 0 = R[v0]`；弧终点若在 `S` 上，则是 `L_{u0+1}` 的 `L` 份（`u0 = c + m`，
  出角是切口角 `outC`，位置 `sPos (u0 + 1)`），否则 `u0 = c + m + 1`、终点所在洞面是 `L[u0]`。
* 弧的起角、终角在原图中所在的 `S` 的面（`CylArc.pL`、`CylArc.pR` 的取值）：第 `c − σ`、第 `c + m + 1` 个。

`FiveData.exists_blueArc`：`five_hamiltonian` 设定下的版本（`B` 取 `F.B`，`T` 取 `F.T`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 蓝区间给出的下降截弧及其在条带中的位置（PROOF.md 4.2）。 -/
structure BlueArc {τ : M.TorusCoords} (A : Finset D) (ψ : τ.cover.Face → ℤ) (T : ℤ × ℤ) {n : ℕ}
    (S : M.VFCurve n) (u v : ℤ) where
  CA : CylArc S
  Z : ℕ → τ.SFace S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  v0 : ℤ
  u0 : ℤ
  apos : CA.APos A
  bL : CA.bL = S.hIn
  bR : CA.bR = S.hOut
  v_le_c : v ≤ c
  c_le_v0 : c ≤ v0
  v0_le_u0 : v0 ≤ u0
  u0_le : u0 ≤ c + CA.m + 1
  le_u : c + CA.m + 1 ≤ u
  a0_eq : (CA.a0 : ℤ) = u0 - v0
  inStrip : ∀ k ≤ CA.m + 1, τ.InStrip S (Z k)
  ψZ : ∀ k ≤ CA.m + 1, ψ (Z k).1 = c + k
  Z0 : Z 0 = τ.rGap S T (c - det (τ.cls A) T)
  Zm : Z (CA.m + 1) = τ.lGap S (c + CA.m + 1)
  atL : ∀ k ≤ CA.m, τ.AtV S (Z k) (V k)
  atR : ∀ k ≤ CA.m, τ.AtV S (Z (k + 1)) (V k)
  inC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.inC k, (V k).2)
  outC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.outC k, (V k).2)
  inC_scf : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → τ.scf S (CA.arc.inC k, (V k).2) = Z k
  outC_ccf : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m →
    τ.ccf S (CA.arc.outC k, (V k).2) = Z ((k : ℕ) + 1)
  start : (v0 = c + 1 ∧ (CA.arc.inC 0, (V 0).2) = (S.inC (sIdx n (v0 - det (τ.cls A) T)),
      τ.sPos S (v0 - det (τ.cls A) T) + T)) ∨
    (v0 = c ∧ τ.scf S (CA.arc.inC 0, (V 0).2) = Z 0)
  stop : (u0 = c + CA.m ∧ (CA.arc.outC (Fin.last CA.m), (V CA.m).2) =
      (S.outC (sIdx n (u0 + 1)), τ.sPos S (u0 + 1))) ∨
    (u0 = c + CA.m + 1 ∧ τ.ccf S (CA.arc.outC (Fin.last CA.m), (V CA.m).2) = Z (CA.m + 1))
  pL : M.cornerFace (CA.arc.inC 0) = S.face (sIdx n (c - det (τ.cls A) T))
  pR : M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face (sIdx n (c + CA.m + 1))
  inC_nc : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → ∀ i, CA.arc.inC k ≠ S.inC i ∧ CA.arc.inC k ≠ S.outC i
  outC_nc : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m → ∀ i,
    CA.arc.outC k ≠ S.inC i ∧ CA.arc.outC k ≠ S.outC i
  start_nc : v0 = c → ∀ i, CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i
  stop_nc : u0 = c + CA.m + 1 → ∀ i,
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i

namespace BlueCtx

variable {τ : M.TorusCoords} (C : BlueCtx τ)

lemma rGap_eq_ccf (k : ℤ) : τ.rGap C.S C.T k =
    τ.ccf C.S (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift C.T (M.σ (C.S.inC (sIdx C.n (k + 1))), τ.sPos C.S (k + 1))) =
      τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd C.hS]
    exact (VFCurve.cut_cornerFace_inC C.hS 0 _).trans (C.S.cut.cornerFace_eq _)

lemma lGap_eq_ccf (k : ℤ) : τ.lGap C.S k = τ.ccf C.S (C.S.outC (sIdx C.n k), τ.sPos C.S k) := rfl

lemma ccf_inC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.inC i, z) = τ.ccf C.S (C.S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.inC i, z)) = τ.cover.face (τ.cover.α (C.S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := C.hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩

lemma ccf_outC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.outC i, z) = τ.ccf C.S (C.S.outC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.outC i, z)) =
      τ.cover.face (τ.cover.α (C.S.outC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hii : i = i' := C.hS.2 hf
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩

namespace BStrip

variable {C} (B : C.BStrip)

lemma Z0_eq : B.Z 0 = τ.rGap C.S C.T (B.c - det (τ.cls C.A) C.T) := by
  obtain ⟨j, hj⟩ := C.rGap_of_hIn (B.inStrip 0 (by omega)) B.start
  have h := B.up 0 (by omega)
  rw [hj, C.ψ_rGap] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith

lemma Zm_eq : B.Z (B.m + 1) = τ.lGap C.S (B.c + B.m + 1) := by
  obtain ⟨j, hj⟩ := C.lGap_of_hOut (B.inStrip (B.m + 1) le_rfl) B.stop
  have h := B.up (B.m + 1) le_rfl
  rw [hj, C.hψL] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith

/-! ## 选定的角与截弧 -/

/-- 选定的进角。 -/
noncomputable def P (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_P hk) else B.V 0

/-- 选定的出角。 -/
noncomputable def O (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_O hk) else B.V 0

lemma hPO : ∀ k ≤ B.m, B.PSpec k (B.P k) ∧ B.OSpec k (B.O k) := by
  intro k hk
  refine ⟨?_, ?_⟩
  · unfold P; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_P hk)
  · unfold O; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_O hk)

/-- 投影得到的截弧。 -/
noncomputable def toCylArc : CylArc C.S := cylArc B.hPO

lemma P_eq {k : ℕ} (hk : k ≤ B.m) : B.P k = ((B.P k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).1.1.1.symm

lemma O_eq {k : ℕ} (hk : k ≤ B.m) : B.O k = ((B.O k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).2.1.1.symm

lemma P_scf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : τ.scf C.S ((B.P k).1, (B.V k).2) = B.Z k := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← B.P_eq hk]; exact hPs

lemma O_ccf {k : ℕ} (hk : k < B.m) :
    τ.ccf C.S ((B.O k).1, (B.V k).2) = B.Z (k + 1) := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← B.O_eq hk.le]; exact hOc

/-! ## `v0`、`u0` -/

open Classical in
/-- PROOF.md 3.3 的 `v0`：弧起点（`R` 侧）的标号。 -/
noncomputable def v0 : ℤ := B.c + if ∃ i, B.RC 0 i then 1 else 0

open Classical in
/-- PROOF.md 3.3 的 `u0`：弧终点（`L` 侧）的标号。 -/
noncomputable def u0 : ℤ := B.c + B.m + 1 - if ∃ i, (B.V B.m).1 ∈ C.S.sector i then 1 else 0

lemma one_le_m (h0 : ∃ i, B.RC 0 i) (hm : ∃ i, (B.V B.m).1 ∈ C.S.sector i) : 1 ≤ B.m := by
  by_contra h
  have hm0 : B.m = 0 := by omega
  obtain ⟨i, hi⟩ := h0
  obtain ⟨i', hi'⟩ := hm
  rw [hm0] at hi'
  exact B.not_rc_of_mem hi hi'

lemma c_le_v0 : B.c ≤ B.v0 := by
  unfold v0; split_ifs <;> omega

lemma v0_le_u0 : B.v0 ≤ B.u0 := by
  unfold v0 u0
  split_ifs with h0 hm hm
  · have := B.one_le_m ‹_› ‹_›
    omega
  all_goals omega

lemma u0_le : B.u0 ≤ B.c + B.m + 1 := by
  unfold u0; split_ifs <;> omega

lemma start_eq :
    (B.v0 = B.c + 1 ∧ ((B.P 0).1, (B.V 0).2) = (C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)),
      τ.sPos C.S (B.v0 - det (τ.cls C.A) C.T) + C.T)) ∨
    (B.v0 = B.c ∧ τ.scf C.S ((B.P 0).1, (B.V 0).2) = B.Z 0) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, hPi⟩ | ⟨hnR, -, hPs⟩
  · left
    have hv0 : B.v0 = B.c + 1 := by
      unfold v0; rw [if_pos ⟨i, hi⟩]
    refine ⟨hv0, ?_⟩
    have hsv := C.sameSV_inC hi.1 hi.2
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (B.V 0).2)) (B.V 0) := (atV_ccf _).congr hsv.symm
    have hψ := (C.rcopy_vals hi.1 hi.2 (B.atL 0 (Nat.zero_le _)) (B.atR 0 (Nat.zero_le _))
      (B.up_succ (Nat.zero_le _))).2
    obtain ⟨j, hj⟩ := C.rGap_of_hIn (AtV.inStrip C.hS (B.inStripD (Nat.zero_le _)) hat)
      (C.ccf_inC_snd _ i)
    have hj' : j = B.c - det (τ.cls C.A) C.T := by
      rw [hj, C.ψ_rGap, B.up 0 (by omega)] at hψ
      push_cast at hψ
      linarith
    rw [C.rGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_inC_inj hj
    rw [hPi, h1, h2, hj', hv0, show B.c + 1 - det (τ.cls C.A) C.T =
      B.c - det (τ.cls C.A) C.T + 1 by ring]
  · right
    have hv0 : B.v0 = B.c := by
      unfold v0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]; ring
    refine ⟨hv0, ?_⟩
    rw [← B.P_eq (Nat.zero_le _)]; exact hPs

lemma stop_eq :
    (B.u0 = B.c + B.m ∧ ((B.O B.m).1, (B.V B.m).2) =
      (C.S.outC (sIdx C.n (B.u0 + 1)), τ.sPos C.S (B.u0 + 1))) ∨
    (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O B.m).1, (B.V B.m).2) = B.Z (B.m + 1)) := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
  · left
    have hu0 : B.u0 = B.c + B.m := by
      unfold u0; rw [if_pos ⟨i, hi⟩]; ring
    refine ⟨hu0, ?_⟩
    have hsv := C.sameSV_outC hi
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (B.V B.m).2)) (B.V B.m) :=
      (atV_ccf _).congr hsv.symm
    have hψ := (C.lcopy_vals hi (B.atL B.m le_rfl) (B.atR B.m le_rfl) (B.up_succ le_rfl)).2
    obtain ⟨j, hj⟩ := C.lGap_of_hOut (AtV.inStrip C.hS (B.inStripD le_rfl) hat)
      (C.ccf_outC_snd _ i)
    have hj' : j = B.c + B.m + 1 := by
      rw [hj, C.hψL, B.up (B.m + 1) le_rfl] at hψ
      push_cast at hψ
      linarith
    rw [C.lGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_outC_inj hj
    rw [hOi, h1, h2, hj', hu0]
  · right
    have hu0 : B.u0 = B.c + B.m + 1 := by
      unfold u0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnL i hi)]; ring
    refine ⟨hu0, ?_⟩
    rw [← B.O_eq le_rfl]; exact hOc

/-- 弧上不在 `S` 上的顶点数是 `u0 − v0`。 -/
lemma a0_eq : (B.toCylArc.a0 : ℤ) = B.u0 - B.v0 := by
  classical
  set F := Finset.univ.filter fun k : Fin (B.m + 1) => ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hF
  set G := Finset.univ.filter fun k : Fin (B.m + 1) => ¬ ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hG
  have hsum : F.card + G.card = B.m + 1 := by
    rw [hF, hG, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have ha0 : B.toCylArc.a0 = F.card := rfl
  have h0G : (∃ i, B.RC 0 i) → (0 : Fin (B.m + 1)) ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, not_forall,
      not_not]
    exact ⟨i, (B.hPO 0 (Nat.zero_le _)).1.1.vert.symm.trans hi.1⟩
  have hmG : (∃ i, (B.V B.m).1 ∈ C.S.sector i) → Fin.last B.m ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, not_forall,
      not_not]
    exact ⟨i, (B.hPO B.m le_rfl).1.1.vert.symm.trans (VFCurve.mem_sector_vert hi)⟩
  -- `S` 上的顶点只能是起点的 `R` 份或终点的 `L` 份
  have hGsub : ∀ k ∈ G, ((k : ℕ) = 0 ∧ ∃ i, B.RC 0 i) ∨
      ((k : ℕ) = B.m ∧ ∃ i, (B.V B.m).1 ∈ C.S.sector i) := by
    intro k hk
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hk
    obtain ⟨i, hi⟩ := hk
    have hv : M.vert (B.V k).1 = C.S.vertex i := (B.hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have hkm := B.lcopym k k.is_le i hs
      refine Or.inr ⟨hkm, i, ?_⟩
      rw [← hkm]; exact hs
    · have hk0 := B.rcopy0 k k.is_le i hv hs
      refine Or.inl ⟨hk0, i, ?_⟩
      rw [← hk0]; exact ⟨hv, hs⟩
  have hne : B.m ≠ 0 → (0 : Fin (B.m + 1)) ≠ Fin.last B.m := by
    intro hm0 h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  rw [ha0]
  unfold v0 u0
  split_ifs with hm h0 h0
  · have h1 := B.one_le_m h0 hm
    have hsub : ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) ⊆ G := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0G h0
      · exact hmG hm
    have hsub' : G ⊆ ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨hxm, -⟩
      · exact Or.inl (Fin.ext (by rw [hx0, Fin.val_zero]))
      · exact Or.inr (Fin.ext (by rw [hxm, Fin.val_last]))
    have h2 : G.card = 2 := by
      rw [Finset.Subset.antisymm hsub' hsub, Finset.card_pair (hne (by omega))]
    omega
  · have hsub' : G ⊆ {Fin.last B.m} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨hxm, -⟩
      · exact absurd h0' h0
      · exact Fin.ext (by rw [hxm, Fin.val_last])
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨_, hmG hm⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hsub' : G ⊆ {0} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨-, hm'⟩
      · exact Fin.ext (by rw [hx0, Fin.val_zero])
      · exact absurd hm' hm
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨0, h0G h0⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hG0 : G = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨-, hm'⟩
      · exact h0 h0'
      · exact hm hm'
    rw [hG0, Finset.card_empty] at hsum
    omega

lemma a0_le : (B.toCylArc.a0 : ℤ) ≤ B.u0 - B.v0 := B.a0_eq.le

/-- 弧的起角所在的 `S` 的面：`R[c]` 那一个。 -/
lemma pL_eq : M.cornerFace (B.P 0).1 = C.S.face (sIdx C.n (B.c - det (τ.cls C.A) C.T)) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, hPs⟩
  · rcases B.start_eq with ⟨hv0, he⟩ | ⟨hv0, -⟩
    · have h1 : (B.P 0).1 = C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)) :=
        congrArg Prod.fst he
      rw [h1, M.cornerFace_eq, VFCurve.face_α_inC, hv0,
        show B.c + 1 - det (τ.cls C.A) C.T = B.c - det (τ.cls C.A) C.T + 1 by ring, sIdx_succ,
        add_sub_cancel_right]
    · unfold v0 at hv0
      rw [if_pos ⟨i, hi⟩] at hv0
      omega
  · have h : τ.cover.face (M.σ (B.P 0).1, (B.P 0).2) =
        τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (B.c - det (τ.cls C.A) C.T + 1)),
          τ.sPos C.S (B.c - det (τ.cls C.A) C.T + 1) + C.T)) := by
      have := congrArg Prod.fst (hPs.trans (B.Z0_eq.trans (C.rGap_eq_ccf _)))
      rw [scf_fst, VFCurve.cut_σ_of_ne hPnc] at this
      exact this
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_inC, sIdx_succ, add_sub_cancel_right] at hf
    exact hf

/-- 弧的终角所在的 `S` 的面：`L[c + m + 1]` 那一个。 -/
lemma pR_eq : M.cornerFace (B.O B.m).1 = C.S.face (sIdx C.n (B.c + B.m + 1)) := by
  rcases B.stop_eq with ⟨hu0, he⟩ | ⟨-, he⟩
  · have h1 : (B.O B.m).1 = C.S.outC (sIdx C.n (B.u0 + 1)) := congrArg Prod.fst he
    rw [h1, hu0]
    rfl
  · have h : τ.cover.face (τ.cover.α ((B.O B.m).1, (B.V B.m).2)) =
        τ.cover.face (τ.cover.α (C.S.outC (sIdx C.n (B.c + B.m + 1)),
          τ.sPos C.S (B.c + B.m + 1))) :=
      congrArg Prod.fst (he.trans (B.Zm_eq.trans (C.lGap_eq_ccf _)))
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_outC] at hf
    rw [M.cornerFace_eq]
    exact hf

lemma P_nc {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) :
    ∀ i, (B.P k).1 ≠ C.S.inC i ∧ (B.P k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · exact hPnc

lemma P0_nc (hv : B.v0 = B.c) : ∀ i, (B.P 0).1 ≠ C.S.inC i ∧ (B.P 0).1 ≠ C.S.outC i := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · unfold v0 at hv
    rw [if_pos ⟨i, hi⟩] at hv
    omega
  · exact hPnc

lemma O_nc {k : ℕ} (hk : k < B.m) : ∀ i, (B.O k).1 ≠ C.S.inC i ∧ (B.O k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · have := B.lcopym k hk.le i hi
    omega
  · exact hOnc

lemma Om_nc (hu : B.u0 = B.c + B.m + 1) :
    ∀ i, (B.O B.m).1 ≠ C.S.inC i ∧ (B.O B.m).1 ≠ C.S.outC i := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · unfold u0 at hu
    rw [if_pos ⟨i, hi⟩] at hu
    omega
  · exact hOnc

/-- 汇总成 `BlueArc`。 -/
noncomputable def toBlueArc {u v : ℤ} (hv : v ≤ B.c) (hu : B.c + B.m + 1 ≤ u) :
    BlueArc C.A C.ψ C.T C.S u v where
  CA := B.toCylArc
  Z := B.Z
  V := B.V
  c := B.c
  v0 := B.v0
  u0 := B.u0
  apos := cylArc_apos B.hPO
  bL := rfl
  bR := rfl
  v_le_c := hv
  c_le_v0 := B.c_le_v0
  v0_le_u0 := B.v0_le_u0
  u0_le := B.u0_le
  le_u := hu
  a0_eq := B.a0_eq
  inStrip := B.inStrip
  ψZ := B.up
  Z0 := B.Z0_eq
  Zm := B.Zm_eq
  atL := B.atL
  atR := B.atR
  inC_sv k := (B.P_eq k.is_le).symm ▸ (B.hPO k k.is_le).1.1
  outC_sv k := (B.O_eq k.is_le).symm ▸ (B.hPO k k.is_le).2.1
  inC_scf k hk := B.P_scf k.is_le hk
  outC_ccf k hk := B.O_ccf hk
  start := by
    show (B.v0 = B.c + 1 ∧ ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1, (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) =
      _) ∨ (B.v0 = B.c ∧ τ.scf C.S ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1,
        (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) = B.Z ((0 : Fin (B.m + 1)) : ℕ))
    rw [Fin.val_zero]
    exact B.start_eq
  stop := by
    show (B.u0 = B.c + B.m ∧ ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) = _) ∨
      (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) =
        B.Z (B.m + 1))
    rw [Fin.val_last]
    exact B.stop_eq
  pL := by
    show M.cornerFace (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 = _
    rw [Fin.val_zero]
    exact B.pL_eq
  pR := by
    show M.cornerFace (B.O ((Fin.last B.m) : ℕ)).1 = _
    rw [Fin.val_last]
    exact B.pR_eq
  inC_nc k hk := B.P_nc k.is_le hk
  outC_nc k hk := B.O_nc hk
  start_nc h := by
    show ∀ i, (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.inC i ∧
      (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_zero]
    exact B.P0_nc h
  stop_nc h := by
    show ∀ i, (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.inC i ∧
      (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_last]
    exact B.Om_nc h

end BStrip

/-- 蓝区间的步行给出 `BlueArc`。 -/
theorem nonempty_blueArc {u v : ℤ} (huv : v < u) (hlen : u - v ≤ C.n)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : Nonempty (BlueArc C.A C.ψ C.T C.S u v) := by
  obtain ⟨B, hv, hu⟩ := C.exists_bStrip hlen (C.cand_of_walk huv p hp)
  exact ⟨B.toBlueArc hv hu⟩

end BlueCtx

/-- 一个 `R_T` 间隙在条带 0 中，则全部在。 -/
lemma inStrip_rGap_all {τ : M.TorusCoords} {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    {T : ℤ × ℤ} {k0 : ℤ} (h0 : τ.InStrip S (τ.rGap S T k0)) (k : ℤ) :
    τ.InStrip S (τ.rGap S T k) := by
  have key : ∀ d : ℤ, τ.InStrip S (τ.rGap S T (k0 + d)) := by
    intro d
    induction d using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      rw [← add_assoc]
      exact SimpleGraph.Reachable.trans ih (rGap_reach_succ hS T _)
    | pred i ih =>
      have h := rGap_reach_succ (τ := τ) hS T (k0 + (-(i : ℤ) - 1))
      rw [show k0 + (-(i : ℤ) - 1) + 1 = k0 + -(i : ℤ) by ring] at h
      exact SimpleGraph.Reachable.trans ih h.symm
  simpa using key (k - k0)

/-- **PROOF.md 4.2：蓝区间给出下降截弧**。`ψ` 是 `A` 的面高，`ψ L[k] = k`；步行从 `L[u]` 到
`R_T[v − σ]`（`σ = [cls A, T]`），长至多 `u − v`，`0 < u − v < n + 1`。`B` 是任一平衡圈组，`[cls A, cls B] ≠ 0`
（只用来说条带 0 中投影相同的面、顶点相差 `Γ` 的整数倍）。 -/
theorem exists_blueArc {τ : M.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.Balanced B)
    (hAB : det (τ.cls A) (τ.cls B) ≠ 0)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {T : ℤ × ℤ} (hT : det T (τ.curveCls S) = 1)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n + 1)
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc A ψ T S u v) := by
  have hR : ∀ k, τ.InStrip S (τ.rGap S T k) :=
    inStrip_rGap_all hS (SimpleGraph.Reachable.trans (inStrip_lGap hS u) p.reachable)
  let C : BlueCtx τ := ⟨hτ, hZ, n, S, hS, A, hA, hSA, B, hB, hAB, T, hT, hR, ψ, hψ, hψL⟩
  exact C.nonempty_blueArc huv (show u - v ≤ (n : ℤ) by omega) p hp

/-! ## `five_hamiltonian` 的设定 -/

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

/-- `[cls A, cls B] = −(n + 1) ≠ 0`。 -/
lemma det_A_B_ne : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd, sub_sub_cancel]
  rw [hB, det_sub_right, det_self, ← F.hSA]
  push_cast
  omega

/-- **`five_hamiltonian` 设定下的蓝弧**：紧围线 `S0`（简单，类同 `F.S`，过 `N` 个顶点），`T = F.T`。 -/
theorem exists_blueArc {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight F.A ψ) (hψL : ∀ k, ψ (τ.lGap S0 k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n0 + 1)
    (p : (τ.stripGraph S0).Walk (τ.lGap S0 u) (τ.rGap S0 F.T (v - det (τ.cls F.A) F.T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc F.A ψ F.T S0 u v) :=
  TorusCoords.exists_blueArc F.hτ F.hZ F.hA F.hB.balanced F.det_A_B_ne S0 hS0
    (by rw [hS0Γ]; exact hS0N) (by rw [hS0Γ]; exact F.hTΓ) hψ hψL huv hlen p hp

end FiveData

end GNW.CMap.TorusCoords
