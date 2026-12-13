module

public import GNW.PlanarOzeki
public import GNW.PlanarTYFinal
public import GNW.PlanarThomasYuShim

@[expose] public section

/-!
# Thomas–Yu (2.6)、(2.7)

R. Thomas, X. Yu, *4-connected projective-planar graphs are Hamiltonian*，(2.4)–(2.7)。
外圈是半边 `(u0, v0)` 所在的长 `n` 的面圈，`u0 = faceSeq 0`；"顺时针"指 `faceSeq` 的方向。

(2.6)：`e = f` 时直接用 Ozeki (I)；否则删去 `S = c_i..c_j`，在 `G - S` 中用 Ozeki (I) 取
`c_0` 到 `c_{j+1}` 过 `f` 的路 `T`（GNW/PlanarTYFinal.lean 的 `ty_step1`），沿 `S` 分组接上各组的路
（GNW/PlanarTYGroup.lean、GNW/PlanarTYTile.lean），核对见 `fin_tutte_controls`。
(2.7)：把外圈起点移到 `e₁` 的一端，对另两条边用 (2.6)，再补回 `e₁`。所有者：b 组 Y。
-/

open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

/-- 第一步：`0 < i ≤ j < k < n` 时，在 `G - S`（`S = c_i..c_j`）中取过 `f = c_k c_{k+1}` 的路 `T`。 -/
theorem ty_step1 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k : ℕ} (hi : 0 < i)
    (hij : i ≤ j) (hjk : j < k) (hk : k < n) :
    ∃ X : P.TYSet, X.u0 = u0 ∧ X.v0 = v0 ∧ X.n = n ∧ X.i = i ∧ X.j = j ∧
      UsesEdge X.T (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) ∧ X.Ex = ∅ := by
  have hn3 := hC.three_le
  set S : Finset V := (P.segList u0 v0 i j).toFinset with hSdef
  have hSmem : ∀ z, z ∈ S ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ P.faceSeq u0 v0 t = z := by
    intro z; rw [hSdef, List.mem_toFinset, P.mem_segList]
  have hnotS : ∀ t, t < n → (t < i ∨ j < t) → P.faceSeq u0 v0 t ∉ S := by
    intro t ht hti hS
    obtain ⟨s, hs1, hs2, hst⟩ := (hSmem _).1 hS
    have := hC.seq_inj (by omega) ht hst
    omega
  have hnotS' : ∀ t, j < t → t ≤ n → P.faceSeq u0 v0 t ∉ S := by
    intro t h1 h2
    rcases Nat.lt_or_ge t n with h | h
    · exact hnotS t h (Or.inr h1)
    · have : t = n := by omega
      subst this; rw [hC.seq_n]; exact hnotS 0 (by omega) (Or.inl hi)
  set D := P.tyDelD S with hD
  have hK : ∀ m, j + 1 ≤ m → m < n → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) :=
    fun m h1 h2 => ⟨hC.adj_seq m, hnotS' m (by omega) h2.le, hnotS' (m + 1) (by omega) (by omega)⟩
  have hfs : ∀ t, j + 1 + t ≤ n → (P.deleteVerts S).faceSeq (P.faceSeq u0 v0 (j + 1))
      (P.faceSeq u0 v0 (j + 1 + 1)) t = P.faceSeq u0 v0 (j + 1 + t) :=
    P.tyf_restrict_faceSeq_seg D u0 v0 hK
  have hds : ∀ t, j + 1 + t < n → (P.deleteVerts S).dartSeq (P.faceSeq u0 v0 (j + 1))
      (P.faceSeq u0 v0 (j + 1 + 1)) t =
        (P.faceSeq u0 v0 (j + 1 + t), P.faceSeq u0 v0 (j + 1 + t + 1)) :=
    P.tyf_restrict_dartSeq_seg D u0 v0 hK
  have h0 : (P.deleteVerts S).adj (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1)) :=
    hK (j + 1) le_rfl (by omega)
  have hx : (P.deleteVerts S).OnFace (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1))
      (P.faceSeq u0 v0 0) := by
    refine ⟨n - (j + 1), ?_⟩
    rw [hfs _ (by omega), show j + 1 + (n - (j + 1)) = n by omega, hC.seq_n]
  have hcj1 : P.faceSeq u0 v0 (j + 1) ∉ S := hnotS' _ (by omega) (by omega)
  have hy : P.faceSeq u0 v0 (j + 1) ∈ (P.deleteVerts S).verts :=
    Finset.mem_sdiff.2 ⟨hC.seq_mem _, hcj1⟩
  have hxy : P.faceSeq u0 v0 0 ≠ P.faceSeq u0 v0 (j + 1) :=
    hC.seq_ne (by omega) (by omega) (by omega)
  have hab : (P.deleteVerts S).DartOnFace (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1))
      (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) := by
    refine ⟨k - (j + 1), ?_⟩
    rw [hds _ (by omega), show j + 1 + (k - (j + 1)) = k by omega]
  have hseg := segList_isPathFT hC (a := j + 1) (b := n) (by omega) (by omega)
  have hpathG : (P.deleteVerts S).IsPathFT (P.segList u0 v0 (j + 1) n).reverse
      (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 (j + 1)) := by
    rw [P.deleteVerts_isPathFT_iff]
    refine ⟨?_, ?_⟩
    · have := hseg.reverse; rwa [hC.seq_n] at this
    · intro z hz
      rw [List.mem_reverse, P.mem_segList] at hz
      obtain ⟨t, h1, h2, rfl⟩ := hz
      exact hnotS' t (by omega) h2
  have huse : UsesEdge (P.segList u0 v0 (j + 1) n).reverse (P.faceSeq u0 v0 k)
      (P.faceSeq u0 v0 (k + 1)) :=
    (segList_usesEdge hC (by omega) (by omega)).reverse
  obtain ⟨T, hTp, hTe, hTt, hTc⟩ :=
    (P.deleteVerts S).ozeki_I' h0 hx hy ⟨0, rfl⟩ hxy hab ⟨_, hpathG, huse⟩
  obtain ⟨hT, hTS⟩ := (P.deleteVerts_isPathFT_iff S).1 hTp
  have hverts : (P.deleteVerts S).verts = P.verts \ S := rfl
  have hw' : ∀ w ∈ P.verts \ (S ∪ T.toFinset), w ∈ (P.deleteVerts S).verts \ T.toFinset := by
    intro w hw
    rw [hverts]
    simp only [Finset.mem_sdiff, Finset.mem_union] at hw ⊢
    tauto
  have hT1 : ∀ w ∈ P.verts \ (S ∪ T.toFinset), (P.att (S ∪ T.toFinset) w \ S).card ≤ 3 := by
    intro w hw
    have := hTt w (hw' w hw)
    rwa [P.tyf_deleteVerts_att] at this
  have hT2 : ∀ w ∈ P.verts \ (S ∪ T.toFinset),
      (∃ z ∈ P.comp (S ∪ T.toFinset) w, (∃ s ∈ S, P.adj z s) ∨
        (∃ t, j + 1 < t ∧ t < n ∧ z = P.faceSeq u0 v0 t)) →
      (P.att (S ∪ T.toFinset) w \ S).card ≤ 2 := by
    rintro w hw ⟨z, hz, hcase⟩
    rw [← P.tyf_deleteVerts_att]
    rcases ((P.deleteVerts S).att T.toFinset w).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, Finset.card_empty]; omega
    apply hTc w (hw' w hw)
    have hz' : z ∈ (P.deleteVerts S).comp T.toFinset w := by rw [P.tyf_deleteVerts_comp]; exact hz
    refine ⟨z, hz', ?_⟩
    show (P.deleteVerts S).OnFace _ _ z
    rcases hcase with ⟨s, hs, hzs⟩ | ⟨t, ht1, ht2, rfl⟩
    · obtain ⟨y, hy1, hy2, rfl⟩ := (hSmem s).1 hs
      have hzR := Finset.mem_sdiff.1 (P.comp_subset _ _ hz)
      have hzW : z ∈ D.W := Finset.mem_sdiff.2 ⟨hzR.1, fun h => hzR.2 (Finset.mem_union_left _ h)⟩
      obtain ⟨hpT, w1, hw1, hw1p⟩ := (P.deleteVerts S).mem_att.1 hp
      have hcompv : ∀ x ∈ (P.deleteVerts S).comp T.toFinset w, x ∈ (P.deleteVerts S).verts :=
        fun x hx => (Finset.mem_sdiff.1 ((P.deleteVerts S).comp_subset _ _ hx)).1
      have hr1 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts z w1 :=
        (P.deleteVerts S).reachIn_mono (fun x hx => hcompv x hx)
          ((P.deleteVerts S).reachIn_of_mem_comp hz' hw1)
      have hr2 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts w1 p :=
        (P.deleteVerts S).reachIn_of_adj hw1p (hcompv w1 hw1)
          ((P.deleteVerts S).adj_mem' hw1p)
      obtain ⟨T1, T2, -, -, hp2⟩ := hTp.exists_split (List.mem_toFinset.1 hpT)
      have hr3 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts p (P.faceSeq u0 v0 (j + 1)) :=
        hp2.reachIn (fun x hx => hp2.mem_verts hx)
      have hreach := (P.deleteVerts S).reachIn_trans hr1 ((P.deleteVerts S).reachIn_trans hr2 hr3)
      have hzT : z ≠ P.faceSeq u0 v0 (j + 1) := by
        intro h
        apply hzR.2
        rw [h]
        exact Finset.mem_union_right _ (List.mem_toFinset.2 hT.last_mem)
      have hdeg : ∃ w', D.K z w' := by
        unfold ReachIn at hreach
        rcases Relation.ReflTransGen.cases_head hreach with h | ⟨b, hb, -⟩
        · exact absurd h hzT
        · exact ⟨b, hb.1⟩
      have hm1 : P.Merged D u0 v0 (P.faceSeq u0 v0 (y - 1)) (P.faceSeq u0 v0 y) := by
        have h := P.merged_dartSeq D u0 v0 (y - 1)
        change P.Merged D u0 v0 (P.faceSeq u0 v0 (y - 1)) (P.faceSeq u0 v0 (y - 1 + 1)) at h
        rwa [show y - 1 + 1 = y by omega] at h
      have hm2 := P.tyf_merged_around D hm1 (fun h => (Finset.mem_sdiff.1 h).2 hs) hC.1 (P.adj_symm hzs)
      exact P.merged_onFace D hC.1 (hK (j + 1) le_rfl (by omega))
        (P.merged_dartSeq D u0 v0 (j + 1)) hm2 hzW hdeg ((P.deleteVerts S).reachIn_symm hreach)
    · refine ⟨t - (j + 1), ?_⟩
      rw [hfs _ (by omega)]
      congr 1; omega
  exact ⟨⟨u0, v0, n, i, j, T, hC, hi, hij, by omega, hT, hTS, hT1, hT2, ∅⟩, rfl, rfl, rfl, rfl,
    rfl, hTe, rfl⟩

/-- (2.6)：\`u = faceSeq 0\`、\`v = faceSeq i\`，两条边 \`e = (faceSeq j, faceSeq (j+1))\`、
\`f = (faceSeq k, faceSeq (k+1))\`，\`i ≤ j ≤ k < n\`（即 \`u, v, e, f\` 按顺时针排列）。
则有过 \`e\`、\`f\` 的 \`u\`–\`v\` 路，是 Tutte 集，并控制顺时针段 \`vCu\`（第 \`i\` 到第 \`n\` 项）。 -/
theorem thomasYu_2_6 (h2 : P.TwoConnected) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    {i j k : ℕ} (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    ∃ l, P.IsPathFT l u0 (P.faceSeq u0 v0 i) ∧
      UsesEdge l (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 (j + 1)) ∧
      UsesEdge l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) ∧
      P.IsTutte l.toFinset ∧ P.Controls l.toFinset (P.faceSeg u0 v0 i n) := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
  · have hn3 := hC.three_le
    have hseg := segList_isPathFT hC (a := i) (b := n) (by omega) (by omega)
    have hp : P.IsPathFT (P.segList u0 v0 i n).reverse u0 (P.faceSeq u0 v0 i) := by
      have h := hseg.reverse
      rw [hC.seq_n] at h
      exact h
    have hu : UsesEdge (P.segList u0 v0 i n).reverse (P.faceSeq u0 v0 j)
        (P.faceSeq u0 v0 (j + 1)) :=
      (segList_usesEdge hC (by omega) (by omega)).reverse
    obtain ⟨l, hl, hle, hlt, hlc⟩ := P.ozeki_I' hC.1 ⟨0, rfl⟩ (hC.seq_mem i) ⟨i, rfl⟩
      (hC.seq_ne_zero hi (by omega)).symm ⟨j, rfl⟩ ⟨_, hp, hu⟩
    refine ⟨l, hl, hle, hle, hlt, hlc.mono ?_⟩
    rintro z ⟨t, -, -, rfl⟩
    exact ⟨t, rfl⟩
  · obtain ⟨X, rfl, rfl, rfl, rfl, rfl, hTf, hEx⟩ := P.ty_step1 hC hi hij hjk' hk
    have hJ : X.GrpOK := by
      intro m hm him hg
      refine X.grp_path_exists hm him hg ⟨?_, ?_⟩ ?_
      · intro u0 v0 z₁ z₂ i j h0 hij hseg hz₁ hz₂ hq₁ hq₂
        exact ozeki_IIb' _ h0 hij hseg hz₁ hz₂ hq₁ hq₂
      · intro u0 v0 x y h0 hx hy hyf hxy hr
        exact ozeki_I0' _ h0 hx hy hyf hxy hr
      · intro z _ hz; rw [hEx] at hz; exact absurd hz (Set.notMem_empty z)
    obtain ⟨ht, hc⟩ := X.fin_tutte_controls hJ
    exact ⟨X.L, X.L_path hJ, X.L_usesEdge hJ, hTf.append_right _, ht, hc⟩

/-- (2.7)：过三条外边、控制整个外圈的 Tutte 圈。 -/
theorem thomasYu_2_7 (h2 : P.TwoConnected) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    {j₁ j₂ j₃ : ℕ} (h₁ : j₁ < n) (h₂ : j₂ < n) (h₃ : j₃ < n) :
    ∃ l, P.IsCycle l ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₂) (P.faceSeq u0 v0 (j₂ + 1)) ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₃) (P.faceSeq u0 v0 (j₃ + 1)) ∧
      P.IsTutte l.toFinset ∧ P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  have hn3 := hC.three_le
  have hC' := hC.shift j₁
  -- 新外圈 `c' t = c (j₁ + t)`
  have rel : ∀ s, s < n → ∃ r, r < n ∧
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r = P.faceSeq u0 v0 s ∧
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1) =
        P.faceSeq u0 v0 (s + 1) ∧ (r = 0 → s = j₁) := by
    intro s hs
    rcases Nat.lt_or_ge s j₁ with h | h
    · refine ⟨s + n - j₁, by omega, ?_, ?_, fun h0 => by omega⟩
      · rw [tyf_faceSeq_shift, show j₁ + (s + n - j₁) = s + n by omega, hC.seq_add_n]
      · rw [tyf_faceSeq_shift, show j₁ + (s + n - j₁ + 1) = (s + 1) + n by omega, hC.seq_add_n]
    · refine ⟨s - j₁, by omega, ?_, ?_, fun h0 => by omega⟩
      · rw [tyf_faceSeq_shift]; congr 1; omega
      · rw [tyf_faceSeq_shift]; congr 1; omega
  obtain ⟨r₂, hr₂, hc₂, hc₂', hz₂⟩ := rel j₂ h₂
  obtain ⟨r₃, hr₃, hc₃, hc₃', hz₃⟩ := rel j₃ h₃
  set s₂ := if r₂ = 0 then 1 else r₂ with hs₂
  set s₃ := if r₃ = 0 then 1 else r₃ with hs₃
  have hs₂1 : 1 ≤ s₂ ∧ s₂ < n := by rw [hs₂]; split_ifs <;> omega
  have hs₃1 : 1 ≤ s₃ ∧ s₃ < n := by rw [hs₃]; split_ifs <;> omega
  obtain ⟨l, hl, hl1, hl2, hlt, hlc⟩ := thomasYu_2_6 P h2 hC' (i := 1) (j := min s₂ s₃)
    (k := max s₂ s₃) one_pos (by omega) (by omega) (by omega)
  -- `l` 经过 `s₂`、`s₃` 两条边
  have huse : ∀ s, (s = s₂ ∨ s = s₃) → UsesEdge l
      (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) s)
      (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (s + 1)) := by
    rintro s (rfl | rfl)
    · rcases le_total s₂ s₃ with h | h
      · rw [min_eq_left h] at hl1; exact hl1
      · rw [max_eq_left h] at hl2; exact hl2
    · rcases le_total s₂ s₃ with h | h
      · rw [max_eq_right h] at hl2; exact hl2
      · rw [min_eq_right h] at hl1; exact hl1
  -- 是圈
  have hhead : l.head? = some (P.faceSeq u0 v0 j₁) := hl.2.1
  have hlast : l.getLast? = some (P.faceSeq u0 v0 (j₁ + 1)) := hl.2.2
  have hne : P.faceSeq u0 v0 j₁ ≠ P.faceSeq u0 v0 (j₁ + 1) := by
    have := hC'.seq_ne_zero (s := 1) one_pos (by omega)
    exact fun h => this h.symm
  have hlen2 := hl.two_le_length hne
  have hlen : 3 ≤ l.length := by
    by_contra hlt3
    have hl2' : l.length = 2 := by omega
    have hu := huse s₂ (Or.inl rfl)
    obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := by
      match l, hl2' with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have e0 : P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) 0 = P.faceSeq u0 v0 j₁ :=
      rfl
    have e1 : P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) 1 =
        P.faceSeq u0 v0 (j₁ + 1) := rfl
    rcases hu with h | h
    · have h' := h.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h'
      rw [← e0] at h'
      have := hC'.seq_inj (by omega) (by omega) h'.1
      omega
    · have h' := h.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h'
      rw [← e0, ← e1] at h'
      have a1 := h'.2
      have a2 := h'.1
      have hs1 : s₂ = 1 := hC'.seq_inj (by omega) (by omega) a1
      rw [hs1] at a2
      have := hC'.seq_inj (by omega) (by omega) a2
      omega
  have hcyc : P.IsCycle l :=
    ⟨hl.1, hlen, _, _, hhead, hlast, P.adj_symm (hC.adj_seq j₁)⟩
  -- 三条边
  have hcu1 : CycleUsesEdge l (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) :=
    Or.inr (Or.inl ⟨hhead, hlast⟩)
  have hcuk : ∀ s r, r < n →
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r = P.faceSeq u0 v0 s →
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1) =
        P.faceSeq u0 v0 (s + 1) → (r = 0 → s = j₁) →
      (r = 0 ∨ UsesEdge l (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r)
        (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1))) →
      CycleUsesEdge l (P.faceSeq u0 v0 s) (P.faceSeq u0 v0 (s + 1)) := by
    intro s r _ hc hc' hz h
    rcases h with h | h
    · rw [hz h]; exact hcu1
    · rw [← hc, ← hc']; exact Or.inl h
  have hcu2 := hcuk j₂ r₂ hr₂ hc₂ hc₂' hz₂ (by
    by_cases h : r₂ = 0
    · exact Or.inl h
    · right; have e : s₂ = r₂ := by rw [hs₂, if_neg h]
      rw [← e]; exact huse s₂ (Or.inl rfl))
  have hcu3 := hcuk j₃ r₃ hr₃ hc₃ hc₃' hz₃ (by
    by_cases h : r₃ = 0
    · exact Or.inl h
    · right; have e : s₃ = r₃ := by rw [hs₃, if_neg h]
      rw [← e]; exact huse s₃ (Or.inr rfl))
  refine ⟨l, hcyc, hcu1, hcu2, hcu3, hlt, hlc.mono ?_⟩
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (hC.onFace_iff z).1 hz
  obtain ⟨r, hr, hcr, -, -⟩ := rel s hs
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · refine ⟨n, by omega, le_rfl, ?_⟩
    rw [hC'.seq_n, ← hcr, h0]
  · exact ⟨r, hpos, hr.le, hcr⟩

end PGraph

end GNW
