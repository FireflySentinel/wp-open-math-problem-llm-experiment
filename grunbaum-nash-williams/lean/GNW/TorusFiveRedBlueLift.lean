module

public import GNW.TorusFold
public import GNW.TorusStripReach

@[expose] public section

/-!
# 盘到条带的提升（PROOF.md 4.1：「盘中的面步行可原样放回条带中」）

`CA : CylArc S`，`CD : CylDisc CA`，盘 `K = CD.K`（`CA.disc` 加中心点）。

* `CylArc.DPos`：盘 `CA.disc`（球面）上 `τ.ω` 的顶点势 `P`（`ω d = P (head d) − P (vert d)`），
  由 `IsSphere.exists_vertexPotential₂` 得到（`exists_dPos`）：非 `B` 的盘面就是原来的面，`B` 上之和由总和为零。
  半边 `d` 提升为普覆半边 `pt d = (d, P (vert d))`；`cover.α (pt d) = pt (α d)`，同一盘顶点的提升在同一条带顶点。
  盘连通，故一个提升在条带 0 中则全部在（`inStripD_pt`）。
* `CylDisc.faceLift`：`K` 的面 ↦ 条带面。`inl d ↦ sface (pt d)`，中心点处的半边取相邻 `inl` 半边的值。
  切口角都是端点（`CylDisc.order` 的 (E2)），不经过端点角时盘的 `σ` 就是原来的 `σ`，所以沿面一致。
* `faceLift_adj`：`K.faceGraph` 中相邻（同一个非 `ω` 顶点）的两面，提升相等或在条带中相邻；
  `exists_strip_walk`：盘中长 `ℓ` 的面步行给出条带中长至多 `ℓ` 的面步行。
* `faceLift_gap`、`faceLift_gap'`：第 `j` 段 `K.gap j` 的提升是 `sface (pt (σ_disc (c (-j-1))))`，
  也是 `sface (cover.α (pt (c (-j))))`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

/-! ## 半边之和 -/

lemma rbl_sum_ω (τ : M.TorusCoords) : ∑ d, τ.ω d = 0 := by
  have h : ∑ d, τ.ω d = ∑ d, τ.ω (M.α d) := (Equiv.sum_comp M.α _).symm
  simp only [τ.ω_α, Finset.sum_neg_distrib] at h
  ext
  · have := congrArg Prod.fst h
    simp only [Prod.fst_neg] at this
    simp only [Prod.fst_zero]
    linarith
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    simp only [Prod.snd_zero]
    linarith

namespace CylArc

variable (CA : CylArc S)

/-- 盘 `CA.disc` 上 `τ.ω` 的顶点势。 -/
structure DPos (τ : M.TorusCoords) where
  P : CA.disc.Vertex → ℤ × ℤ
  hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)

variable {CA}

namespace DPos

variable {τ : M.TorusCoords} (L : CA.DPos τ)

/-- 半边的提升。 -/
def pt (d : D) : D × ℤ × ℤ := (d, L.P (CA.disc.vert d))

lemma pt_fst (d : D) : (L.pt d).1 = d := rfl

lemma P_head (d : D) : L.P (CA.disc.vert (M.α d)) = L.P (CA.disc.vert d) + τ.ω d := by
  have h := L.hP d
  have e : CA.disc.head d = CA.disc.vert (M.α d) := rfl
  rw [e] at h
  rw [h]; abel

lemma cover_α_pt (d : D) : τ.cover.α (L.pt d) = L.pt (M.α d) := by
  rw [τ.cover_α_apply]
  simp only [pt]
  rw [L.P_head]

lemma pt_of_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : (L.pt d).2 = (L.pt d').2 := by
  simp only [pt, h]

lemma sameSV {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') :
    TorusCoords.SameSV S (L.pt d) (L.pt d') :=
  ⟨L.pt_of_vert h, S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc)
    ((CA.disc.vert_eq_iff _ _).1 h)⟩

/-- 平移整个提升。 -/
def shift (w : ℤ × ℤ) : CA.DPos τ where
  P v := L.P v + w
  hP d := by rw [L.hP d]; abel

lemma shift_pt (w : ℤ × ℤ) (d : D) : (L.shift w).pt d = (d, L.P (CA.disc.vert d) + w) := rfl

/-- 盘连通：一个提升在条带 0 中则全部在。 -/
theorem inStripD_pt (hZ : S.cut.IsSphere) {d₀ : D} (h₀ : τ.InStripD S (L.pt d₀)) (d : D) :
    τ.InStripD S (L.pt d) := by
  have hc := (CA.disc_isSphere hZ).1 d₀ d
  induction hc with
  | refl => exact h₀
  | tail _ hxy ih =>
    rename_i x y _
    rcases hxy with rfl | rfl
    · exact ih.cylReach (TorusCoords.cylReach_of_sameSV (L.sameSV (CA.disc.vert_σ x).symm))
    · have := ih.α
      rwa [L.cover_α_pt] at this

end DPos

/-- 盘上有顶点势。 -/
theorem exists_dPos (CD : CylDisc CA) (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    Nonempty (CA.DPos τ) := by
  classical
  have hF : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective F
    have hz : CA.disc.face z ≠ CD.B := hFB
    have e : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hz w
    show ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z), τ.ω d = 0
    rw [e]
    exact τ.ω_face (M.face z)
  have hall : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      have : Fintype CA.disc.Face := Fintype.ofFinite _
      have h1 := Finset.sum_fiberwise (Finset.univ : Finset D) CA.disc.face τ.ω
      rw [rbl_sum_ω τ, Finset.sum_eq_single CD.B (fun F _ hFne => hF F hFne)
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      exact h1
    · exact hF F hFB
  obtain ⟨P, hP⟩ := (CA.disc_isSphere hZ).exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hall
  exact ⟨⟨P, hP⟩⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

/-- 切口角都是端点。 -/
lemma cutCorner_mem (hS : S.IsSimple) {x : D}
    (hx : (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k) :
    ∃ j, CD.c j = x := by
  obtain ⟨-, hE2, hE2', -, -⟩ := CD.order hS
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact (hE2' i).1
  · exact (hE2' i).2
  · exact (hE2 k).1
  · exact (hE2 k).2

/-- 不是端点角时，圆柱的 `σ` 是原来的 `σ`。 -/
lemma cut_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : S.cut.σ x = M.σ x :=
  VFCurve.cut_σ_of_ne fun i =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inr h⟩); hx j hj⟩

/-- 不是端点角时，盘的 `σ` 是原来的 `σ`。 -/
lemma disc_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : CA.disc.σ x = M.σ x := by
  have h1 : CA.disc.σ x = S.cut.σ x := VFArc.cut_σ_of_ne (A := CA.arc) fun k =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inr h⟩); hx j hj⟩
  rw [h1, CD.cut_σ_eq hS hx]

variable {τ : M.TorusCoords} (L : CA.DPos τ)

/-- 沿盘面走一步（不经过端点角），提升的条带面不变。 -/
lemma sface_pt_φ (hS : S.IsSimple) {x : D} (hx : ∀ j, x ≠ M.α (CD.c j)) :
    τ.sface S (L.pt (CA.disc.φ x)) = τ.sface S (L.pt x) := by
  have hαx : ∀ j, CD.c j ≠ M.α x := fun j h => hx j (by rw [h, M.α_α'])
  have h1 : CA.disc.σ (M.α x) = M.σ (M.α x) := CD.disc_σ_eq hS hαx
  have h2 : S.cut.σ (M.α x) = M.σ (M.α x) := CD.cut_σ_eq hS hαx
  have hφ : CA.disc.φ x = M.φ x := by
    rw [φ_apply, φ_apply]
    exact h1
  have hpt : L.pt (CA.disc.φ x) = τ.cover.φ (L.pt x) := by
    rw [τ.cover_φ_apply]
    simp only [CylArc.DPos.pt]
    rw [hφ]
    congr 1
    have e : CA.disc.vert (M.φ x) = CA.disc.vert (M.α x) := by
      rw [← hφ, φ_apply]
      exact CA.disc.vert_σ _
    rw [e, L.P_head]
  rw [hpt]
  show (τ.cover.face (τ.cover.φ (L.pt x)), S.cut.face (τ.cover.φ (L.pt x)).1) =
    (τ.cover.face (L.pt x), S.cut.face (L.pt x).1)
  rw [τ.cover.face_φ]
  congr 1
  have e : (τ.cover.φ (L.pt x)).1 = S.cut.φ x := by
    rw [τ.cover_φ_apply, φ_apply]
    show M.φ x = S.cut.σ (M.α x)
    rw [h2]; rfl
  rw [e, S.cut.face_φ]
  rfl

/-- 沿盘面走到第一个端点角，提升的条带面不变。 -/
lemma sface_pt_firstHitAt (hS : S.IsSimple) {x : D} {j : Fin (CD.m' + 1)} {nn : ℕ}
    (h : CA.disc.FirstHitAt CD.c x j nn) :
    τ.sface S (L.pt (M.α (CD.c j))) = τ.sface S (L.pt x) := by
  obtain ⟨hend, hmin⟩ := h
  have key : ∀ k ≤ nn, τ.sface S (L.pt ((CA.disc.φ ^ k) x)) = τ.sface S (L.pt x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, CD.sface_pt_φ L hS (fun j' => hmin k (by omega) j')]
      exact ih (by omega)
  have := key nn le_rfl
  rw [hend] at this
  exact this

/-- `K` 的半边 ↦ 条带面（中心点处的半边取相邻 `inl` 半边的值）。 -/
noncomputable def liftD : D ⊕ (Fin (CD.m' + 1) × Bool) → τ.SFace S
  | Sum.inl d => τ.sface S (L.pt d)
  | Sum.inr (i, false) => τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1))))
  | Sum.inr (i, true) => τ.sface S (L.pt (CA.disc.σ (CD.c i)))

lemma liftD_φ (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.liftD L ((CA.disc.addApex CD.m' CD.c).φ y) = CD.liftD L y := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = M.α (CD.c i)
    · obtain ⟨i, rfl⟩ := hd
      rw [show M.α (CD.c i) = CA.disc.α (CD.c i) from rfl, addApex_φ_inl_αc CA.disc hc i]
      show τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1)))) = τ.sface S (L.pt (M.α (CD.c i)))
      obtain ⟨nn, hnn⟩ := CD.hseg (i - 1)
      rw [sub_add_cancel] at hnn
      exact (CD.sface_pt_firstHitAt L hS hnn).symm
    · push Not at hd
      rw [addApex_φ_inl_of CA.disc (fun i h => hd i h)]
      exact CD.sface_pt_φ L hS hd
  · rw [addApex_φ_inr_false CA.disc]
    rfl
  · rw [addApex_φ_inr_true CA.disc hc]
    rfl

/-- `K` 的面的提升。 -/
noncomputable def faceLift (hS : S.IsSimple) : (CA.disc.addApex CD.m' CD.c).Face → τ.SFace S :=
  Quotient.lift (CD.liftD L) (fun _ _ hab => TorusCoords.strip_sameCycle_inv (CD.liftD_φ L hS) hab)

lemma faceLift_face (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).face y) = CD.liftD L y := rfl

/-- 非 `ω` 顶点处的角：提升的面在该顶点的某个提升半边处。 -/
lemma faceLift_corner (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool))
    (hy : (CA.disc.addApex CD.m' CD.c).vert y ≠ CA.disc.apexVertex CD.m' CD.c) :
    ∃ x : D, (CA.disc.addApex CD.m' CD.c).vert y = CA.disc.apexIncl CD.c (CA.disc.vert x) ∧
      τ.SAt S (CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace y)) (L.pt x) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · refine ⟨d, addApex_vert_inl CA.disc hc d, Or.inr ?_⟩
    rw [cornerFace_eq, addApex_α_inl, faceLift_face]
    show τ.sface S (L.pt (M.α d)) = τ.sface S (τ.cover.α (L.pt d))
    rw [L.cover_α_pt]
  · refine ⟨CA.disc.σ (CD.c i), ?_, Or.inl ?_⟩
    · rw [addApex_vert_inr_false CA.disc hc, addApex_vert_inl CA.disc hc, CA.disc.vert_σ]
    · rw [cornerFace, addApex_σ_inr_false CA.disc hc, faceLift_face]
      rfl
  · exact absurd (addApex_vert_inr_true CA.disc i) hy

/-- **提升是面图的同态**（相邻的两面提升相等或相邻）。 -/
theorem faceLift_adj (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (h : (CD.K hMs hZ).faceGraph.Adj F F') :
    CD.faceLift L hS F = CD.faceLift L hS F' ∨
      (τ.stripGraph S).Adj (CD.faceLift L hS F) (CD.faceLift L hS F') := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  obtain ⟨-, c₁, c₂, hv, hω, rfl, rfl⟩ := h
  have hω₁ : (CA.disc.addApex CD.m' CD.c).vert c₁ ≠ CA.disc.apexVertex CD.m' CD.c := hω
  have hω₂ : (CA.disc.addApex CD.m' CD.c).vert c₂ ≠ CA.disc.apexVertex CD.m' CD.c := by
    rw [← hv]; exact hω
  obtain ⟨x₁, hx₁, hX₁⟩ := CD.faceLift_corner L hS c₁ hω₁
  obtain ⟨x₂, hx₂, hX₂⟩ := CD.faceLift_corner L hS c₂ hω₂
  have hxx : CA.disc.vert x₁ = CA.disc.vert x₂ :=
    CA.disc.apexIncl_injective hc (hx₁.symm.trans (hv.trans hx₂))
  by_cases heq : CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₁) =
      CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₂)
  · exact Or.inl heq
  · exact Or.inr ⟨heq, L.pt x₁, L.pt x₂, L.sameSV hxx, hX₁, hX₂⟩

/-- **盘中的面步行放回条带**。 -/
theorem exists_strip_walk (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (w : (CD.K hMs hZ).faceGraph.Walk F F') :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons hadj _ ih =>
    obtain ⟨w', hw'⟩ := ih
    rcases CD.faceLift_adj L hS hMs hZ hadj with heq | hadj'
    · refine ⟨w'.copy heq.symm rfl, ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega
    · refine ⟨SimpleGraph.Walk.cons hadj' w', ?_⟩
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
      omega

/-- 盘中面距是条带中面步行长度的上界。 -/
theorem exists_strip_walk_faceDist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F F' : (CA.disc.addApex CD.m' CD.c).Face) :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ (CD.K hMs hZ).faceDist F F' := by
  obtain ⟨w, hw⟩ := (CD.K hMs hZ).faceGraph_connected.exists_walk_length_eq_dist F F'
  obtain ⟨w', hw'⟩ := CD.exists_strip_walk L hS hMs hZ w
  exact ⟨w', hw'.trans (le_of_eq hw)⟩

/-- 第 `j` 段的提升（用 `σ_disc (c (-j-1))` 表示）。 -/
theorem faceLift_gap (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (L.pt (CA.disc.σ (CD.c (-j - 1)))) := by
  show CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace
    ((CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg).tDart j)) = _
  rw [apexDisc_cornerFace_tDart, faceLift_face]
  rfl

/-- 第 `j` 段的提升（用 `cover.α (pt (c (-j)))` 表示）。 -/
theorem faceLift_gap' (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (τ.cover.α (L.pt (CD.c (-j)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (CD.K hMs hZ).gap j = (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) :=
    apexDisc_cornerFace_tDart CA.disc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have e2 : (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-j)))) := by
    have h1 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inr (-j, false))
    rw [addApex_φ_inr_false CA.disc] at h1
    have h2 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inl (M.α (CD.c (-j))))
    rw [show M.α (CD.c (-j)) = CA.disc.α (CD.c (-j)) from rfl, addApex_φ_inl_αc CA.disc hc] at h2
    rw [h1]
    exact h2
  rw [e1, e2, faceLift_face]
  show τ.sface S (L.pt (M.α (CD.c (-j)))) = _
  rw [L.cover_α_pt]

end CylDisc

end GNW.CMap
