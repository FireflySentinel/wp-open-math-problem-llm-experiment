module

public import GNW.TorusFiveBlueArc
public import GNW.TorusFiveRedBlueLift

@[expose] public section

/-!
# PROOF.md 4.2 事实 1：蓝弧的盘编号对到条带标号

`BA : BlueArc A ψ T S u v`（GNW/TorusFiveBlueArc.lean），`CD : CylDisc BA.CA`，盘 `K = CD.K hMs hZ`。

* `align`：有盘的顶点势 `L`（GNW/TorusFiveRedBlueLift.lean 的 `DPos`），使真区（`Kk − N < i ≤ N`）里 `p_i` 之后的段
  `K.gap ⟨i − 1⟩` 提升为 `L[v0 + i]`，`q_j` 之后的段 `K.gap ⟨2Kk + e1 − 1 − j⟩`（`j < N`）提升为
  `R[v0 + j] = rGap T (v0 + j − σ)`（`σ = [cls A, T]`），即 PROOF.md (3) 的编号 `v0 + 1, …, u0 + N`。
* `Kk_eq`：`Kk = N + (u0 − v0)`。
* `hdist`：若条带中 `L[v0 + i]` 到 `R[v0 + j]` 的面步行都长于 `j − i + 1`，则盘中对应两段的面距至少 `j − i + 2`
  （4.1 `fold_core` 的 `hdist`）。

证法：弧从 `hIn` 出发（`oL = false`），盘边的切口角序列 `w` 是 `arc.outC 0..m`、`hOut` 上的 `outC (pR − t)`、
`arc.inC m..0`、`hIn` 上的 `inC (pL + 1 + t)`，端点 `t j = w (eS + j)`。同一段的两种提升（`faceLift_gap`、
`faceLift_gap'`）给出相邻切口角提升位置的关系（`gap_rel`）。取 `L` 使 `arc.outC 0` 的提升在 `V 0` 处，沿弧的
`outC` 一侧（`arc_chain`）、再沿 `hOut` 一侧（`p_chain`）、沿 `hIn` 一侧倒着（`q_chain`）逐段递推；`pR`、`pL`、
`eS`、`eE` 由 `BlueArc` 的字段算出，弧的角除两端外都不是 `S` 的切口角（`outC_ne_arc`、`inC_ne_arc`）。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 小引理 -/

lemma bal_mod {N e i : ℕ} (he : e ≤ N) (hi : i < N) :
    (e + (i + N - e) % N) % N = i ∧ (e + (i + N - e) % N + 1) % N = (i + 1) % N := by
  constructor
  · rw [Nat.add_mod_mod, show e + (i + N - e) = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show e + (i + N - e) % N + 1 = (e + 1) + (i + N - e) % N by ring, Nat.add_mod_mod,
      show e + 1 + (i + N - e) = (i + 1) + N by omega, Nat.add_mod_right]

lemma bal_natCast_ne_zero {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) : (t : Fin (n + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
  omega

variable {n : ℕ} {S : M.VFCurve n}

lemma bal_sface_snd {x : D} {z z' : ℤ × ℤ} (h : τ.sface S (x, z) = τ.sface S (x, z')) : z = z' :=
  congrArg Prod.snd (sr_eq_of_cover_face_eq (congrArg Prod.fst h) rfl)

lemma bal_lGap_eq (hS : S.IsSimple) (k : ℤ) :
    τ.lGap S k = τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  refine Prod.ext (lGap_fst_eq k) ?_
  rw [lGap_snd hS]
  show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
  rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
  exact VFCurve.cut_cornerFace_outC hS _ _

lemma bal_rGap_eq_ccf (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : τ.rGap S T k =
    τ.ccf S (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
      τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd hS]
    exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)

lemma bal_ccf_inC_inj (hS : S.IsSimple) {i i' : Fin (n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf S (S.inC i, z) = τ.ccf S (S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (S.inC i, z)) = τ.cover.face (τ.cover.α (S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩

/-- `sface (σ (inC x), z) = L[k]` 给出 `x = sIdx (k+1)`、`z = sPos (k+1)`。 -/
lemma bal_lGap_inv (hS : S.IsSimple) {x : Fin (n + 1)} {z : ℤ × ℤ} {k : ℤ}
    (h : τ.lGap S k = τ.sface S (M.σ (S.inC x), z)) :
    x = sIdx n (k + 1) ∧ z = τ.sPos S (k + 1) := by
  rw [bal_lGap_eq hS] at h
  have h1 : τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) =
      τ.cover.face (M.σ (S.inC x), z) := congrArg Prod.fst h
  have hf : M.cornerFace (S.inC (sIdx n (k + 1))) = M.cornerFace (S.inC x) :=
    strip_cover_face_proj h1
  rw [M.cornerFace_eq, M.cornerFace_eq, VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hx : sIdx n (k + 1) = x := by
    have := hS.2 hf
    simpa using this
  subst hx
  exact ⟨rfl, (bal_sface_snd h).symm⟩

namespace BlueArc

variable {A : Finset D} {ψ : τ.cover.Face → ℤ} {T : ℤ × ℤ} {u v : ℤ} (BA : BlueArc A ψ T S u v)

/-! ## 弧的端点数据 -/

lemma oL_eq (hS : S.IsSimple) : BA.CA.oL = false :=
  BA.CA.oL_eq_of_bL hS (o := false) BA.bL

lemma eS_eq : (BA.CA.eS : ℤ) = BA.v0 - BA.c := by
  rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
  · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) := congrArg Prod.fst he
    rw [BA.CA.eS_eq_one_of ⟨_, Or.inl h1⟩, hv]
    push_cast; ring
  · have h0 : BA.CA.eS = 0 := by
      unfold CylArc.eS
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.start_nc hv i).1 hi
      · exact (BA.start_nc hv i).2 hi
    rw [h0, hv]; simp

lemma eE_eq : (BA.CA.eE : ℤ) = BA.c + BA.CA.m + 1 - BA.u0 := by
  rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
  · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
      congrArg Prod.fst he
    rw [BA.CA.eE_eq_one_of ⟨_, Or.inr h1⟩, hu]
    push_cast; ring
  · have h0 : BA.CA.eE = 0 := by
      unfold CylArc.eE
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.stop_nc hu i).1 hi
      · exact (BA.stop_nc hu i).2 hi
    rw [h0, hu]; ring

lemma pR_eq' (hS : S.IsSimple) : BA.CA.pR = sIdx n (BA.c + BA.CA.m + 1) :=
  (hS.2 ((BA.CA.cornerFace_outC_last hS).symm.trans BA.pR))

lemma pL_eq' (hS : S.IsSimple) : BA.CA.pL = sIdx n (BA.c - det (τ.cls A) T) :=
  (hS.2 ((BA.CA.cornerFace_inC_zero hS).symm.trans BA.pL))

/-- `S` 的 `outC` 角不是弧的角，除非是弧终点的切口角 `outC (sIdx (c + m + 1))`。 -/
lemma outC_ne_arc (hS : S.IsSimple) {x : Fin (n + 1)}
    (hx : BA.u0 = BA.c + BA.CA.m → x ≠ sIdx n (BA.c + BA.CA.m + 1)) :
    ∀ k, S.outC x ≠ BA.CA.arc.inC k ∧ S.outC x ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨-, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h1.symm.trans h.symm)
      · exact (BA.start_nc hv x).2 h.symm
    · exact (BA.inC_nc k hk x).2 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk x).2 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        apply hx hu
        have := VFCurve.outC_injective hS (h.trans h1)
        rw [this, hu]
      · exact (BA.stop_nc hu x).2 h.symm

/-- `S` 的 `inC` 角不是弧的角，除非是弧起点的切口角 `inC (sIdx (v0 − σ))`。 -/
lemma inC_ne_arc (hS : S.IsSimple) {y : Fin (n + 1)}
    (hy : BA.v0 = BA.c + 1 → y ≠ sIdx n (BA.v0 - det (τ.cls A) T)) :
    ∀ k, S.inC y ≠ BA.CA.arc.inC k ∧ S.inC y ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact hy hv (VFCurve.inC_injective hS (h.trans h1))
      · exact (BA.start_nc hv y).1 h.symm
    · exact (BA.inC_nc k hk y).1 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk y).1 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨-, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h.trans h1)
      · exact (BA.stop_nc hu y).1 h.symm

/-! ## 盘边端点的编号 -/

lemma eS_le_N : BA.CA.eS ≤ BA.CA.N := by
  have := BA.CA.eS_le; have := BA.CA.two_le_N; omega

lemma pt_σ (L : BA.CA.DPos τ) (x : D) :
    L.pt (BA.CA.disc.σ x) = (BA.CA.disc.σ x, (L.pt x).2) :=
  Prod.ext rfl (L.pt_of_vert (BA.CA.disc.vert_σ x))

variable (CD : CylDisc BA.CA)
include CD

/-- `w` 中位置 `s` 的端点编号：`c (−tix s) = w s`。 -/
noncomputable def tix (s : ℕ) : Fin (CD.m' + 1) :=
  ⟨(s + BA.CA.N - BA.CA.eS) % BA.CA.N, by
    rw [CD.hN]; exact Nat.mod_lt _ (by have := BA.CA.two_le_N; omega)⟩

lemma tix_val (s : ℕ) : (BA.tix CD s : ℕ) = (s + BA.CA.N - BA.CA.eS) % BA.CA.N := rfl

lemma c_tix (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) : CD.c (-BA.tix CD s) = BA.CA.w s := by
  rw [CD.c_eq]
  show BA.CA.w ((BA.CA.r0 + (BA.tix CD s : ℕ)) % BA.CA.N) = _
  rw [BA.tix_val, BA.CA.r0_false (BA.oL_eq hS), (bal_mod (BA.eS_le_N) hs).1]

lemma c_tix_succ (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) :
    CD.c (-(BA.tix CD s + 1)) = BA.CA.w ((s + 1) % BA.CA.N) := by
  rw [CD.c_eq]
  have hv : ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ) =
      ((s + BA.CA.N - BA.CA.eS) % BA.CA.N + 1) % BA.CA.N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, BA.tix_val, CD.hN]
  show BA.CA.w ((BA.CA.r0 + ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ)) % BA.CA.N) = _
  rw [hv, BA.CA.r0_false (BA.oL_eq hS), Nat.add_mod_mod, ← add_assoc,
    (bal_mod (BA.eS_le_N) hs).2]

/-- 同一段的两种提升：`w s` 之后的段。 -/
lemma gap_rel (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) =
      τ.sface S (L.pt (BA.CA.disc.σ (BA.CA.w ((s + 1) % BA.CA.N)))) := by
  have h := CD.faceLift_gap' L hS hMs hZ (BA.tix CD s)
  have h2 := CD.faceLift_gap L hS hMs hZ (BA.tix CD s)
  rw [h, ← neg_add', BA.c_tix CD hS hs, BA.c_tix_succ CD hS hs] at h2
  exact h2

lemma gap_lift (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    CD.faceLift L hS ((CD.K hMs hZ).gap (BA.tix CD s)) =
      τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) := by
  rw [CD.faceLift_gap' L hS hMs hZ, BA.c_tix CD hS hs]

/-! ## 沿盘边递推 -/

/-- 沿弧的 `outC` 一侧：`arc.outC 0` 的提升在 `V 0` 处，则每个 `arc.outC k` 的提升在 `V k` 处。 -/
lemma arc_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2)) :
    ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2) := by
  have hN := BA.CA.arith
  intro k
  induction k using Fin.induction with
  | zero => simpa using h0
  | succ i ih =>
    have hi := i.isLt
    have hs : (i : ℕ) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [Nat.mod_eq_of_lt (by omega), BA.CA.w_outC_fin (k := i.castSucc) (by simp),
      BA.CA.w_outC_fin (k := i.succ) (by simp), ih, BA.pt_σ,
      VFArc.cut_σ_outC BA.CA.simple] at hrel
    have e1 : τ.sface S (τ.cover.α (BA.CA.arc.outC i.castSucc, (BA.V (i.castSucc : ℕ)).2)) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.outC_ccf i.castSucc (by rw [Fin.coe_castSucc]; exact hi)
      rw [Fin.coe_castSucc] at this
      exact this
    have e2 : τ.sface S (S.cut.σ (BA.CA.arc.inC i.succ), (BA.V (i.succ : ℕ)).2) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.inC_scf i.succ (by simp)
      rw [Fin.val_succ] at this
      rw [Fin.val_succ]
      exact this
    have hz := bal_sface_snd ((e2.trans e1.symm).trans hrel)
    exact Prod.ext rfl hz.symm

/-- 沿 `hOut` 一侧：`w (m + d)` 之后的段提升为 `L[c + m + d + 1]`。 -/
lemma p_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ d : ℕ, d ≤ BA.CA.lenR → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.m + d)))) =
      τ.lGap S (BA.c + BA.CA.m + d + 1) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, BA.CA.w_outC_fin (k := Fin.last BA.CA.m) (by simp), hL, Fin.val_last]
    rcases BA.stop with ⟨hu, he⟩ | ⟨-, he⟩
    · rw [he]
      show τ.lGap S (BA.u0 + 1) = _
      rw [hu]; push_cast; ring_nf
    · rw [show τ.sface S (τ.cover.α (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2)) =
        τ.ccf S (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2) from rfl, he, BA.Zm]
      push_cast; ring_nf
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hs : BA.CA.m + d < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [ih', Nat.mod_eq_of_lt (by omega)] at hrel
    -- `w (m + d + 1)` 是 `hOut` 上的切口角
    set t := BA.CA.m + BA.CA.lenR - (BA.CA.m + d + 1) + BA.CA.eE with ht
    have hw : BA.CA.w (BA.CA.m + d + 1) = S.outC (BA.CA.pR - (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeR (by omega) (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.outC_ne_arc hS (x := BA.CA.pR - (t : Fin (n + 1))) (by
      intro hu hx
      have heE : BA.CA.eE = 1 := by have := BA.eE_eq; rw [hu] at this; omega
      rw [BA.pR_eq' hS] at hx
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 := sub_eq_self.1 hx
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        M.σ (S.inC (BA.CA.pR - (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        S.cut.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_outC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    obtain ⟨hx, hz⟩ := bal_lGap_inv hS hrel
    rw [show BA.CA.m + (d + 1) = BA.CA.m + d + 1 by omega, hw]
    show τ.sface S (τ.cover.α (S.outC (BA.CA.pR - (t : Fin (n + 1))),
      (L.pt (S.outC (BA.CA.pR - (t : Fin (n + 1))))).2)) = _
    rw [hz, hx, show BA.c + ↑BA.CA.m + ↑(d + 1) + 1 = BA.c + ↑BA.CA.m + ↑d + 1 + 1 by
      push_cast; ring]
    rfl

/-- 沿 `hIn` 一侧倒着：`w (N − 1 − j)` 之后的段提升为 `R[v0 + j]`。 -/
lemma q_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ j : ℕ, j ≤ n → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.N - 1 - j)))) =
      τ.rGap S T (BA.v0 + j - det (τ.cls A) T) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  have heS := BA.eS_eq
  intro j
  induction j with
  | zero =>
    intro _
    have hs : BA.CA.N - 1 - 0 < BA.CA.N := by omega
    rw [BA.gap_rel CD hS hMs hZ L hs, show (BA.CA.N - 1 - 0 + 1) % BA.CA.N = 0 by
      rw [show BA.CA.N - 1 - 0 + 1 = BA.CA.N by omega, Nat.mod_self],
      BA.CA.w_outC_fin (k := 0) (by simp), BA.pt_σ, VFArc.cut_σ_outC BA.CA.simple, hL 0,
      Fin.val_zero]
    show τ.scf S (BA.CA.arc.inC 0, (BA.V 0).2) = _
    rcases BA.start with ⟨hv, he⟩ | ⟨hv, he⟩
    · rw [he]
      show τ.sface S (S.cut.σ (S.inC _), _) = _
      rw [VFCurve.cut_σ_inC hS, show BA.v0 + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.v0 - det (τ.cls A) T by push_cast; ring]
      rfl
    · rw [he, BA.Z0, hv, show BA.c + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.c - det (τ.cls A) T by push_cast; ring]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs : BA.CA.N - 1 - (j + 1) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [show (BA.CA.N - 1 - (j + 1) + 1) % BA.CA.N = BA.CA.N - 1 - j by
      rw [Nat.mod_eq_of_lt (by omega)]; omega] at hrel
    -- `w (N − 1 − j)` 是 `hIn` 上的切口角
    set t := BA.CA.N - 1 - (BA.CA.N - 1 - j) + BA.CA.eS with ht
    have hw : BA.CA.w (BA.CA.N - 1 - j) = S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeL (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.inC_ne_arc hS (y := BA.CA.pL + 1 + (t : Fin (n + 1))) (by
      intro hv hy
      have heS1' : BA.CA.eS = 1 := by rw [hv] at heS; omega
      rw [BA.pL_eq' hS, hv, show BA.c + 1 - det (τ.cls A) T = BA.c - det (τ.cls A) T + 1 by ring,
        sIdx_succ] at hy
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 :=
        add_left_cancel (a := sIdx n (BA.c - det (τ.cls A) T) + 1) (by rw [add_zero]; exact hy)
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        M.σ (S.outC (BA.CA.pL + 1 + (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        S.cut.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_inC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    rw [hw] at ih'
    have ih'' : τ.ccf S (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))),
        (L.pt (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))))).2) =
        τ.ccf S (S.inC (sIdx n (BA.v0 + j - det (τ.cls A) T + 1)),
          τ.sPos S (BA.v0 + j - det (τ.cls A) T + 1) + T) := by
      rw [← bal_rGap_eq_ccf hS]; exact ih'
    obtain ⟨hy, hz⟩ := bal_ccf_inC_inj hS ih''
    rw [hrel, hz, hy, show BA.v0 + ((j + 1 : ℕ) : ℤ) - det (τ.cls A) T =
      BA.v0 + j - det (τ.cls A) T + 1 by push_cast; ring]
    rfl

/-! ## 对齐 -/

/-- `Kk = N + (u0 − v0)`。 -/
theorem Kk_eq (hS : S.IsSimple) : (CD.Kk : ℤ) = n + 1 + (BA.u0 - BA.v0) := by
  rw [CD.Kk_eq hS]
  push_cast
  rw [BA.a0_eq]

/-- **盘的真区编号对到条带标号**：`p_i` 之后的段是 `L[v0 + i]`，`q_j` 之后的段是 `R[v0 + j]`。 -/
theorem align (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) :
    ∃ L : BA.CA.DPos τ,
      (∀ (i : ℕ) (hi : i - 1 < (CD.K hMs hZ).n), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = τ.lGap S (BA.v0 + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), j < n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          τ.rGap S T (BA.v0 + j - det (τ.cls A) T)) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hNeq := BA.CA.N_eq
  have hm1 := CylDisc.fo_eS_eE hS BA.CA
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hNm := CD.hN
  have heS := BA.eS_eq
  -- 规范化的提升
  obtain ⟨L0⟩ := BA.CA.exists_dPos CD hZ τ
  set L := L0.shift ((BA.V 0).2 - L0.P (BA.CA.disc.vert (BA.CA.arc.outC 0))) with hLdef
  have h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2) := by
    rw [hLdef, CylArc.DPos.shift_pt]
    congr 1
    abel
  have hL := BA.arc_chain CD hS hMs hZ L h0
  refine ⟨L, fun i hi hlo hhi => ?_, fun j hj hjN => ?_⟩
  · have hiK : i - 1 < CD.m' + 1 := hi
    have hi1 : 1 ≤ i := by omega
    have hidx : (⟨i - 1, hi⟩ : Fin ((CD.K hMs hZ).n)) = BA.tix CD (BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m)) := by
      apply Fin.ext
      show i - 1 = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m) + BA.CA.N - BA.CA.eS =
        (i - 1) + BA.CA.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega),
      BA.p_chain CD hS hMs hZ L hL _ (by omega)]
    congr 1
    have : ((BA.CA.eS + i - 1 - BA.CA.m : ℕ) : ℤ) = BA.CA.eS + i - 1 - BA.CA.m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    linarith
  · have hidx : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin ((CD.K hMs hZ).n)) =
        BA.tix CD (BA.CA.N - 1 - j) := by
      apply Fin.ext
      show 2 * CD.Kk + CD.e1 - 1 - j = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.N - 1 - j + BA.CA.N - BA.CA.eS =
        (BA.CA.N - 1 - j - BA.CA.eS) + BA.CA.N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega), BA.q_chain CD hS hMs hZ L hL j (by omega)]

/-- **4.1 `fold_core` 的 `hdist`**：若条带中 `L[v0 + i]` 到 `R[v0 + j]` 的面步行都长于 `j − i + 1`，
则盘中 `p_i`、`q_j` 之后两段的面距至少 `j − i + 2`。 -/
theorem hdist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {s e : ℕ}
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < e →
      ∀ p : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i)) (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)),
        (j : ℤ) - i + 2 ≤ p.length) :
    ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
        ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
  obtain ⟨L, hp, hq⟩ := BA.align CD hS hMs hZ
  intro i j hi hj hsi hij hje
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS hMs hZ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
    ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
  have h1 := hred i j hsi hij hje
    (w.copy (hp i hi (by omega) (by omega)) (hq j hj (by omega)))
  rw [SimpleGraph.Walk.length_copy] at h1
  have h2 : (w.length : ℤ) ≤ ((CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
      ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) : ℤ) := by exact_mod_cast hw
  linarith

end BlueArc

end GNW.CMap.TorusCoords
