module

public import GNW.TorusFiveShortBarrier

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第六块：条带面步行给出栅栏

`S` 是紧围线、`Λ` 是它的提升（`Λ.idx = sIdx n`，`Λ.pos = sPos + z₀`）。条带（GNW/TorusStrip.lean）中从
`L[u]`（`lGap u`）到 `R[v]`（`rGap T (v − σ)`）长至多 `u − v` 的面步行，每一步在一个条带顶点处从一个面
走到另一个面。面高 `h_A` 每步至多变一，两端相差 `u − v`，所以步长恰为 `u − v`、每步降一；第 `t` 步所在的
顶点在第 `u − t` 行，它在前一面的角是高侧角、在后一面的角是低侧角。这些顶点连同握手就是栅栏
（`fs_barrier_of_walk`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 普覆面与握手 -/

lemma fs_cover_phi_zpow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    ∀ (i : ℤ) (d : D) (z : ℤ × ℤ),
      (τ.cover.φ ^ i) (d, z) = ((M.φ ^ i) d, z + (G ((M.φ ^ i) d) - G d)) := by
  intro i
  induction i using Int.induction_on with
  | zero => intro d z; simp
  | succ i ih =>
    intro d z
    rw [zpow_add_one, Perm.mul_apply, cover_φ_apply, ih, zpow_add_one, Perm.mul_apply, hG]
    refine Prod.ext rfl ?_
    simp only
    abel
  | pred i ih =>
    intro d z
    have hinv : (τ.cover.φ)⁻¹ (d, z) = (M.φ⁻¹ d, z - τ.ω (M.φ⁻¹ d)) := by
      rw [Perm.inv_eq_iff_eq, cover_φ_apply]
      refine Prod.ext ?_ ?_
      · exact (Equiv.apply_symm_apply M.φ d).symm
      · show z = z - τ.ω (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d); abel
    rw [zpow_sub_one, Perm.mul_apply, hinv, ih, zpow_sub_one, Perm.mul_apply]
    have hG' : G d = G (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d) := by
      have h0 := hG (M.φ⁻¹ d)
      rwa [show M.φ (M.φ⁻¹ d) = d from Equiv.apply_symm_apply M.φ d] at h0
    refine Prod.ext rfl ?_
    simp only
    rw [hG']
    abel

lemma fs_cover_face_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {d d' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.face (d, z) = τ.cover.face (d', z')) :
    M.face d = M.face d' ∧ z - G d = z' - G d' := by
  obtain ⟨i, hi⟩ := ((τ.cover.face_eq_iff _ _).1 h)
  rw [fs_cover_phi_zpow hG] at hi
  have h1 : (M.φ ^ i) d = d' := congrArg Prod.fst hi
  have h2 : z + (G ((M.φ ^ i) d) - G d) = z' := congrArg Prod.snd hi
  refine ⟨(M.face_eq_iff _ _).2 ⟨i, h1⟩, ?_⟩
  rw [← h2, h1]
  abel

lemma fs_hs_of_cornerFace {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {c c' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.cornerFace (c, z) = τ.cover.cornerFace (c', z')) :
    FsHs M G c z c' z' :=
  fs_cover_face_eq hG h

lemma FsHs.symm {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z') :
    FsHs M G c' z' c z := ⟨h.1.symm, h.2.symm⟩

lemma FsHs.trans {G : D → ℤ × ℤ} {c c' c'' : D} {z z' z'' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (h' : FsHs M G c' z' c'' z'') : FsHs M G c z c'' z'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma FsHs.H_eq (U : τ.TightSetup) {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M U.G c z c' z') :
    U.H (c, z) = U.H (c', z') :=
  U.H_face c z c' z' h.1 h.2

/-! ## 条带的角 -/

variable {n : ℕ} {S : M.VFCurve n}

lemma fs_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · have := M.vert_σ (M.σ.symm p.1)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply, Equiv.apply_symm_apply]
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩

lemma fs_sameSV_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 h.2)

lemma fs_lGap_fst (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k) :=
  (τ.cover.cornerFace_eq _).symm

lemma fs_rGap_fst (T : ℤ × ℤ) (k : ℤ) :
    (τ.rGap S T k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k + T) := rfl

/-! ## `sPos` 的递推 -/

lemma fs_sPos_zero : τ.sPos S 0 = 0 := by
  simp [TorusCoords.sPos]

lemma fs_sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hNpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  obtain ⟨a, q, ha0, haN, hdec, hka, hkq⟩ : ∃ a q : ℤ, 0 ≤ a ∧ a < (n : ℤ) + 1 ∧
      k = a + q * ((n : ℤ) + 1) ∧ k % ((n : ℤ) + 1) = a ∧ k / ((n : ℤ) + 1) = q :=
    ⟨k % ((n : ℤ) + 1), k / ((n : ℤ) + 1), Int.emod_nonneg _ hNpos.ne',
      Int.emod_lt_of_pos _ hNpos,
      by have := Int.emod_add_mul_ediv k ((n : ℤ) + 1)
         linarith [mul_comm ((n : ℤ) + 1) (k / ((n : ℤ) + 1))], rfl, rfl⟩
  have hidx : sIdx n k = sIdx n (a.toNat : ℤ) := by
    apply Fin.ext
    simp only [sIdx]
    rw [hka, Int.toNat_of_nonneg ha0, Int.emod_eq_of_lt ha0 haN]
  unfold TorusCoords.sPos
  rw [hka, hkq]
  by_cases hlast : a + 1 < (n : ℤ) + 1
  · have e1 : (k + 1) % ((n : ℤ) + 1) = a + 1 := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith,
        Int.add_mul_ediv_right _ _ hNpos.ne', Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show (a + 1).toNat = a.toNat + 1 by omega, Finset.sum_range_succ, hidx, add_assoc]
  · have e1 : (k + 1) % ((n : ℤ) + 1) = 0 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q + 1 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hNpos.ne']
    rw [e1, e2, show (0 : ℤ).toNat = 0 from rfl, Finset.sum_range_zero, add_zero, add_smul,
      one_smul, add_assoc, hidx]
    congr 1
    have hat : a.toNat = n := by omega
    rw [hat, ← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n,
      Finset.sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ)))]
    show ∑ i, τ.segDisp S i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Fin.ext
    simp only [sIdx]
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
    simp

lemma FsLift.pos_eq_sPos {U : τ.TightSetup} (Λ : U.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r) :
    ∀ r, Λ.pos r = τ.sPos S r + Λ.pos 0 := by
  intro r
  induction r using Int.induction_on with
  | zero => rw [fs_sPos_zero, zero_add]
  | succ i ih => rw [Λ.pos_succ, fs_sPos_succ, ih, hidx]; abel
  | pred i ih =>
    have h1 := Λ.pos_succ (-(i : ℤ) - 1)
    have h2 := fs_sPos_succ (τ := τ) (S := S) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2, hidx] at h1
    set x := -(i : ℤ) - 1
    set sg := τ.segDisp S (sIdx n x)
    calc Λ.pos x = (Λ.pos x + sg) - sg := by abel
      _ = (τ.sPos S x + sg + Λ.pos 0) - sg := by rw [h1]
      _ = τ.sPos S x + Λ.pos 0 := by abel

/-! ## 主定理 -/

variable (St : τ.TightSetup)

/-- **条带面步行给出栅栏。** -/
theorem fs_barrier_of_walk (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (Λ : St.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r)
    (hHo : ∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1)
    (T : ℤ × ℤ) {u v : ℤ} (hvu : v < u) (hlen : u - v < det (τ.cls St.A) (St.Y - T))
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls St.A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    ∃ Br : St.FsBarrier S Λ T, Br.u = u ∧ Br.v = v := by
  classical
  set z₀ := Λ.pos 0 with hz₀
  have hpos : ∀ r, Λ.pos r = τ.sPos S r + z₀ := Λ.pos_eq_sPos hidx
  set L := p.length with hL
  -- 每一步的顶点与两个角
  have hstep : ∀ t : ℕ, ∃ (z : ℤ × ℤ) (c c' : D), t < L →
      M.vert c = M.vert c' ∧ (p.getVert t).1 = τ.cover.cornerFace (c, z) ∧
        (p.getVert (t + 1)).1 = τ.cover.cornerFace (c', z) := by
    intro t
    by_cases ht : t < L
    · obtain ⟨-, q₁, q₂, hsv, hX, hY⟩ := p.adj_getVert_succ ht
      obtain ⟨c, hc, hcX⟩ := fs_sAt_corner hX
      obtain ⟨c', hc', hcY⟩ := fs_sAt_corner hY
      refine ⟨q₁.2, c, c', fun _ => ⟨?_, hcX, ?_⟩⟩
      · rw [hc, hc', fs_sameSV_vert hsv]
      · rw [hcY, hsv.1]
    · exact ⟨0, S.inC 0, S.inC 0, fun h => absurd h ht⟩
  choose z c c' hzc using hstep
  -- 高的平移
  have hHsh : ∀ (d : D) (x : ℤ × ℤ), St.H (d, x + z₀) = St.H (d, x) + det (τ.cls St.A) z₀ :=
    fun d x => St.H_shift d x z₀
  set c₀ := det (τ.cls St.A) z₀ with hc₀
  -- 两端的高
  have hstart : ∀ (d : D) (x : ℤ × ℤ), (p.getVert 0).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = u + 1 - c₀ := by
    intro d x h
    rw [p.getVert_zero, fs_lGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo u
    rw [hpos u, hidx u, hHsh] at e
    linarith
  have hend : ∀ (d : D) (x : ℤ × ℤ), (p.getVert L).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = v + 1 - c₀ := by
    intro d x h
    rw [hL, p.getVert_length, fs_rGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo (v - det (τ.cls St.A) T)
    rw [hpos (v - det (τ.cls St.A) T), hidx (v - det (τ.cls St.A) T), hHsh] at e
    rw [St.H_shift]
    linarith
  -- 同一顶点两角的高相差至多一
  have hvert : ∀ t, t < L → St.H (c' t, z t) ≤ St.H (c t, z t) + 1 ∧
      St.H (c t, z t) ≤ St.H (c' t, z t) + 1 := by
    intro t ht
    obtain ⟨o, ho, hov⟩ := hspan (M.vert (c t))
    have h1 := St.H_bound ho hov.symm (z t)
    have h2 := St.H_bound ho (((hzc t ht).1).symm.trans hov.symm) (z t)
    omega
  -- 相邻两步在同一个面里
  have hlink : ∀ t, t + 1 < L → FsHs M St.G (c' t) (z t) (c (t + 1)) (z (t + 1)) := by
    intro t ht
    exact fs_hs_of_cornerFace St.hG (((hzc t (by omega)).2.2).symm.trans (hzc (t + 1) ht).2.1)
  -- 步数与各步的高
  have hL1 : 1 ≤ L := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    have hX : (p.getVert L).1 = τ.cover.cornerFace (S.outC (sIdx n u), τ.sPos S u) := by
      rw [hL, h0', p.getVert_zero, fs_lGap_fst]
    have h1 := hstart _ _ (by rw [p.getVert_zero, fs_lGap_fst])
    have h2 := hend _ _ hX
    omega
  have hfwd : ∀ t, t < L → u + 1 - t - c₀ ≤ St.H (c t, z t) := by
    intro t
    induction t with
    | zero => intro _; have := hstart _ _ (hzc 0 (by omega)).2.1; push_cast; omega
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := (hvert t (by omega)).2
      have h3 := (hlink t ht).H_eq St
      push_cast at h1 ⊢
      omega
  have hlast : St.H (c' (L - 1), z (L - 1)) = v + 1 - c₀ := by
    apply hend
    have := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega] at this
    exact this
  have hp' : (L : ℤ) ≤ u - v := hp
  have hLeq : (L : ℤ) = u - v := by
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have h1 := hfwd L' (by omega)
    have h2 := (hvert L' (by omega)).2
    have h3 : St.H (c' L', z L') = v + 1 - c₀ := by
      rw [show L' = L - 1 by omega]; exact hlast
    have h4 : (L : ℤ) = (L' : ℤ) + 1 := by exact_mod_cast hL'
    omega
  have hbwd : ∀ s, s < L → St.H (c (L - 1 - s), z (L - 1 - s)) ≤ v + 2 + s - c₀ ∧
      St.H (c' (L - 1 - s), z (L - 1 - s)) ≤ v + 1 + s - c₀ := by
    intro s
    induction s with
    | zero =>
      intro _
      have h2 := (hvert (L - 1) (by omega)).2
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      exact ⟨by omega, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1a, h1b⟩ := ih (by omega)
      have h3 := (hlink (L - 1 - (s + 1)) (by omega)).H_eq St
      rw [show L - 1 - (s + 1) + 1 = L - 1 - s by omega] at h3
      have h2 := (hvert (L - 1 - (s + 1)) (by omega)).2
      push_cast
      constructor <;> omega
  have hH : ∀ t, t < L → St.H (c t, z t) = u + 1 - t - c₀ ∧
      St.H (c' t, z t) = u - t - c₀ := by
    intro t ht
    have h1 := hfwd t ht
    have h2 := hbwd (L - 1 - t) (by omega)
    rw [show L - 1 - (L - 1 - t) = t by omega] at h2
    have h3 := (hvert t ht).1
    have h4 := (hvert t ht).2
    have : ((L - 1 - t : ℕ) : ℤ) = (L : ℤ) - 1 - t := by omega
    rw [this] at h2
    constructor <;> omega
  -- 栅栏
  let aO : D → D := fun d => Classical.choose (hspan (M.vert d))
  have haO : ∀ d, aO d ∈ St.A ∧ M.vert (aO d) = M.vert d := fun d =>
    Classical.choose_spec (hspan (M.vert d))
  let ti : ℤ → ℕ := fun r => (u - r).toNat
  have hti : ∀ r, v < r → r ≤ u → ti r < L ∧ ((ti r : ℕ) : ℤ) = u - r := by
    intro r h1 h2
    exact ⟨by simp only [ti]; omega, by simp only [ti]; omega⟩
  refine ⟨{
    u := u
    v := v
    hvu := hvu
    hlen := hlen
    w := fun r => aO (c (ti r))
    wz := fun r => z (ti r) + z₀
    cl := fun r => c' (ti r)
    ch := fun r => c (ti r)
    w_mem := fun r _ _ => (haO _).1
    w_row := fun r h1 h2 => ?_
    cl_vert := fun r h1 h2 => ?_
    ch_vert := fun r h1 h2 => (haO _).2.symm
    ne := fun r h1 h2 => ?_
    link := fun r h1 h2 => ?_
    top := ?_
    bot := ?_ }, rfl, rfl⟩
  · -- 行号
    obtain ⟨ht, htv⟩ := hti r h1 h2
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have b1 := St.H_bound (haO (c (ti r))).1 (haO (c (ti r))).2.symm (z (ti r) + z₀)
    have b2 := St.H_bound (haO (c (ti r))).1
      (((hzc (ti r) ht).1).symm.trans (haO (c (ti r))).2.symm) (z (ti r) + z₀)
    rw [hHsh] at b1 b2
    show St.lev (aO (c (ti r))) (z (ti r) + z₀) = r
    omega
  · obtain ⟨ht, -⟩ := hti r h1 h2
    exact ((hzc (ti r) ht).1.symm).trans (haO _).2.symm
  · obtain ⟨ht, -⟩ := hti r h1 h2
    intro hcc
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have hcc' : c' (ti r) = c (ti r) := hcc
    rw [hcc'] at hB
    omega
  · obtain ⟨ht, htv⟩ := hti r h1 (by omega)
    obtain ⟨ht', htv'⟩ := hti (r + 1) (by omega) h2
    have e : ti r = ti (r + 1) + 1 := by omega
    have h := hlink (ti (r + 1)) (by omega)
    rw [← e] at h
    exact (h.symm.shift z₀)
  · -- 上端：`L[u]`
    obtain ⟨ht, htv⟩ := hti u hvu le_rfl
    have e0 : ti u = 0 := by simp only [ti]; omega
    show FsHs M St.G (c (ti u)) (z (ti u) + z₀) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
    rw [e0]
    have h1 : FsHs M St.G (c 0) (z 0) (S.outC (sIdx n u)) (τ.sPos S u) := by
      have := (hzc 0 (by omega)).2.1
      rw [p.getVert_zero, fs_lGap_fst] at this
      exact fs_hs_of_cornerFace St.hG this.symm
    have h2 := h1.shift z₀
    rw [← hpos u, ← hidx u] at h2
    exact h2.trans (Λ.hs u)
  · -- 下端：`R[v]`
    obtain ⟨ht, htv⟩ := hti (v + 1) (by omega) (by omega)
    have e0 : ti (v + 1) = L - 1 := by simp only [ti]; omega
    show FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T))) (Λ.pos (v - det (τ.cls St.A) T) + T) (c' (ti (v + 1)))
      (z (ti (v + 1)) + z₀)
    rw [e0]
    have h1 := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega, p.getVert_length, fs_rGap_fst] at h1
    have h2 := (fs_hs_of_cornerFace St.hG h1).shift z₀
    rw [hidx, hpos]
    rw [show τ.sPos S (v - det (τ.cls St.A) T) + z₀ + T = τ.sPos S (v - det (τ.cls St.A) T) + T + z₀ by abel]
    exact h2

end GNW.CMap.TorusCoords.TightSetup
