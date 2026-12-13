module

public import GNW.TorusFoldSetup
public import GNW.TorusFoldHB
public import GNW.TorusFoldConn
public import GNW.TorusSpanCyc
public import GNW.TorusMirror

@[expose] public section

/-!
# 一次折返合并全部圈（PROOF.md 4.1，`|d| ≥ 2` 的情形）

接口由 br-gnw-lean-d 定下。证明：沿 `S` 切成圆柱，取 `S'` 在圆柱中满足 (2) 的截弧，切成盘 `K`
（GNW/TorusCyl*.lean）；`A` 在盘中是平行配对的接线，面高段值为 `c0 + stripVal`；由 (4) 真区
`a0 < i ≤ N` 至少有 `k` 个槽，取其中前 `k` 个作段 `[a0+1, a0+k]`；`B` 的面高给出跨两侧的距离界
（`d ≥ 2`）；盘上折返（GNW/TorusFoldDisc.lean）与 2.5 给出覆盖全盘的折返接线；每个 `A` 圈在段内恰有一槽，
粘回后是一个圈（GNW/TorusFoldGlue.lean）。
-/

namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **4.1 的核心引理**（4.2 也用）：任一带 `APos` 的截弧 `CA` 及其盘 `CD`；段 `[s, e]`（`k` 个槽，
`e + 1 = s + k`）落在真区 `Kk − N < i ≤ N` 里；盘内跨两侧的距离条件（`s ≤ i ≤ j < e` 时 `p_i` 之后的段与
`q_j` 之后的段面距至少 `j − i + 2`）成立。则 `G` 有 Hamilton 圈。 -/
theorem fold_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (CA : CylArc S) (hpos : CA.APos A) (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < (CD.K ρ.toCMap_isSimple hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K ρ.toCMap_isSimple hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K ρ.toCMap_isSimple hZ).faceDist ((CD.K ρ.toCMap_isSimple hZ).gap ⟨i - 1, hi⟩)
        ((CD.K ρ.toCMap_isSimple hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)) :
    G.IsHamiltonian := by
  classical
  have hMs := ρ.toCMap_isSimple
  set K := CD.K hMs hZ with hKdef
  have hn : K.n = 2 * CD.Kk + CD.e1 + CD.e2 := CD.hn
  obtain ⟨f, c0, hfL, -, hfgap, hFf, hFlink⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  -- 盘上折返与 2.5
  set P' := CD.foldPairing s e hs hse heK with hP'def
  obtain ⟨F'', hF'', hT''⟩ := K.exists_fold_tutte CD.he1 CD.he2 hs hse heK hn CD.pairing P'
    (fun j => rfl) (fun j => rfl) (CD.AK A) hFlink f hfL c0 hfgap hFf hdist
  have hfix : ∀ j, P'.π j = j ↔ CD.pairing.π j = j := by
    intro j
    have hj := j.isLt
    have h1 := CD.hn
    have h2 := CD.he1
    have h3 := CD.he2
    simp only [hP'def, CylDisc.foldPairing, CylDisc.pairing, Fin.ext_iff]
    unfold stripFoldNat stripNat
    split_ifs <;> omega
  have hspan := CD.spans' h4 hnp ρ hZ P' hfix F'' hF'' hT''
  -- 粘回
  exact CD.isHamiltonian_of_spanning h4 ρ hZ P' hfix F'' hF'' hspan
    (CD.fold_conn_core hT hMs hZ hτ hS hA hcyc hk hSA hpos hFlink hs hse heK hek hs0 heN)

/-- 4.1 的主体：`d ≥ 2`、`k ≥ 2`。 -/
theorem fold_hamiltonian_pos (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ d)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  have hMs := ρ.toCMap_isSimple
  -- 截弧与 (4)
  obtain ⟨CA, hpos, hCA⟩ := exists_cylArc_short hT hτ hA S hS hSA S' hS' hS'A hδ
  have ha0 : (CA.a0 : ℤ) ≤ n + 1 - k := hshort _ (by positivity) hCA
  have hak : CA.a0 + k ≤ n + 1 := by omega
  -- 圆柱与盘
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hKk := CD.Kk_eq hS
  set K := CD.K hMs hZ with hKdef
  -- `B` 的面高给出跨两侧的距离界
  obtain ⟨f, c0, -, hfstep, hfgap, -, -⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  obtain ⟨φ, hφL, hφgap⟩ :=
    CD.heightB_core hMs hZ hτ hS hA hB hSA hSB hd (by omega) hpos f c0 hfstep hfgap
  have hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * CD.Kk + CD.e1 - 1 - j < K.n),
      CA.a0 + 1 ≤ i → i ≤ j → j < CA.a0 + k →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
    intro i j hi hj h1 h2 h3
    have e := hφgap i j hi hj (by omega) (by omega) (by omega) (by omega)
    have hle := hφL.abs_sub_le_faceDist (K.gap ⟨i - 1, hi⟩)
      (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
    rw [e] at hle
    have : (j : ℤ) - i + d ≤ |(i : ℤ) - j - d| := by
      rw [abs_sub_comm]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
    linarith
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA CA hpos CD hZ (s := CA.a0 + 1)
    (e := CA.a0 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdist

/-- `k = 1`：3.3 的生成圈组只有一个圈。 -/
theorem fold_hamiltonian_one (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    (hk : (ρ.toCMap.famCycles A).card = 1)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    G.IsHamiltonian := by
  obtain ⟨A', hA', hspan, -, hcard, -⟩ :=
    exists_spanning_family h4 hnp ρ hT hτ hA ha.ne_zero hcyc S hS hSA S' hS' hS'A hδ
  exact isHamiltonian_of_spanning_cyc h4 ρ hA' hspan (hcard.trans hk)

/-- `d ≤ −2`：在镜像地图上用 `d ≥ 2` 的情形。 -/
theorem fold_hamiltonian_neg (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : d ≤ -2)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  -- 镜像地图上用反向圈组：`A ↦ α(A)`、`S ↦ S.reverse`，`d ↦ −d`
  have hdm : ∀ x y : ℤ × ℤ, det (Lattice.mirror (-x)) (Lattice.mirror y) = det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show (-x1) * (-y2) - (-(-x2)) * y1 = x1 * y2 - x2 * y1
    ring
  have hmm : ∀ x y : ℤ × ℤ, det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show x1 * (-y2) - (-x2) * y1 = -(x1 * y2 - x2 * y1)
    ring
  have hT' : ρ.reverse.toCMap.IsTorus := by
    rw [SimpleGraph.RotationSystem.reverse_toCMap]
    exact (CMap.reverse_isTorus_iff ρ.toCMap).2 hT
  have hA' : ρ.reverse.toCMap.IsFamily (A.image ρ.toCMap.α) :=
    (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 hA.reverse
  have hB' : ρ.reverse.toCMap.IsFamily (B.image ρ.toCMap.α) :=
    (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 hB.reverse
  have hclsA : τ.mirror.cls (A.image ρ.toCMap.α) = Lattice.mirror (-τ.cls A) := by
    rw [τ.mirror_cls, cls_reverse hA]
  have hclsB : τ.mirror.cls (B.image ρ.toCMap.α) = Lattice.mirror (-τ.cls B) := by
    rw [τ.mirror_cls, cls_reverse hB]
  have hcS := τ.mirror_curveCls S
  have hcS' := τ.mirror_curveCls S'
  have hcyc' : ∀ C ∈ ρ.reverse.toCMap.famCycles (A.image ρ.toCMap.α),
      τ.mirror.cls C = Lattice.mirror (-a) := by
    intro C hC
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, hA.famCycles_reverse,
      Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    rw [τ.mirror_cls, cls_reverse (hA.mem_famCycles hC0).1.isFamily, hcyc C0 hC0]
  have hk' : (ρ.reverse.toCMap.famCycles (A.image ρ.toCMap.α)).card = k := by
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, hA.famCycles_reverse,
      Finset.card_image_of_injective _ (Finset.image_injective ρ.toCMap.α.injective), hk]
  have hSr : S.reverse.IsSimple := (CMap.VFCurve.reverse_isSimple_iff S).2 hS
  have hS'r : S'.reverse.IsSimple := (CMap.VFCurve.reverse_isSimple_iff S').2 hS'
  have hSA' : ((n + 1 : ℕ) : ℤ) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) := by
    rw [hclsA, hcS, hdm]; exact hSA
  have hSB' : det (τ.mirror.cls (B.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) := by
    rw [hclsA, hclsB, hcS, hdm, hdm]; exact hSB
  have hd' : τ.mirror.cls (A.image ρ.toCMap.α) - τ.mirror.cls (B.image ρ.toCMap.α) =
      (-d) • τ.mirror.curveCls S.reverse := by
    rw [hclsA, hclsB, hcS, ← map_sub, ← map_zsmul]
    congr 1
    rw [neg_smul, ← hd]; abel
  have hS'A' : ((n' + 1 : ℕ) : ℤ) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S'.reverse) := by
    rw [hclsA, hcS', hdm]; exact hS'A
  have hδ' : det (τ.mirror.curveCls S'.reverse) (τ.mirror.curveCls S.reverse) ≠ 0 := by
    rw [hcS', hcS, hmm]; exact neg_ne_zero.2 hδ
  have hshort' : ∀ a₀ : ℤ, 0 ≤ a₀ →
      a₀ * |det (τ.mirror.curveCls S'.reverse) (τ.mirror.curveCls S.reverse)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k := by
    intro a₀ h0 h
    rw [hcS', hcS, hmm, abs_neg] at h
    exact hshort a₀ h0 h
  exact fold_hamiltonian_pos h4 hnp ρ.reverse hT' (τ := τ.mirror) hτ.mirror hA' hB' hcyc' hk' hk2
    S.reverse hSr hSA' hSB' hd' (by linarith) S'.reverse hS'r hS'A' hδ' hshort'

/-- **PROOF.md 4.1**（`|d| ≥ 2`）：两端圈组 `A`、`B` 都被紧围线 `S` 在每个顶点正向穿过，`cls A − cls B = d • cls S`，
`|d| ≥ 2`；`A` 的另一条紧围线 `S'` 给出足够短的下降截弧。则 `G` 有 Hamilton 圈。 -/
theorem fold_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ |d|)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  -- `k ≥ 1`：否则 `cls A = 0`
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : τ.cls A = 0 := by
      rw [cls_eq_sum_famCycles hA, Finset.card_eq_zero.1 hk, Finset.sum_empty]
    rw [h0, det_zero_left] at hSA
    omega
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have : k = 1 := by omega
    subst this
    exact fold_hamiltonian_one h4 hnp ρ hT hτ hA ha hcyc hk S hS hSA S' hS' hS'A hδ
  rcases le_or_gt 0 d with hd0 | hd0
  · exact fold_hamiltonian_pos h4 hnp ρ hT hτ hA hB hcyc hk hk2 S hS hSA hSB hd
      (by rw [abs_of_nonneg hd0] at hd2; exact hd2) S' hS' hS'A hδ hshort
  · exact fold_hamiltonian_neg h4 hnp ρ hT hτ hA hB ha hcyc hk hk2 S hS hSA hSB hd
      (by rw [abs_of_neg hd0] at hd2; linarith) S' hS' hS'A hδ hshort

end GNW.CMap.TorusCoords
