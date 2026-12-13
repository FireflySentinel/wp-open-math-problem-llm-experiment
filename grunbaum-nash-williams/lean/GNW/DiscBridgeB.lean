module

public import GNW.DiscBridgeBase

@[expose] public section

/-!
# 路族接线 → 边集接线

`PD.Linkage P` 的各条路上相邻两点之间的半边组成 `edgesOf L`。在相容的盘（`K.Compat PD`）上，
它是 `K` 上同配对的边集接线，选中点就是路经过的点，Tutte 性质对应。
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

/-- 路族接线给出的边集：在某条路上相邻的两点之间的半边。 -/
noncomputable def edgesOf {n : ℕ} {PD : PDisc M.Vertex n} {P : Pairing n} (L : PD.Linkage P) :
    Finset D :=
  Finset.univ.filter fun d => ∃ i, UsesEdge (L.path i) (M.vert d) (M.head d)

variable {K : Disc M} {PD : PDisc M.Vertex K.n}

namespace BridgeB

theorem mem_edgesOf {P : Pairing K.n} (L : PD.Linkage P) (d : D) :
    d ∈ edgesOf L ↔ ∃ i, UsesEdge (L.path i) (M.vert d) (M.head d) := by
  unfold edgesOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `v` 在第 `i` 条路上时，别的路经过 `v` 的边也是第 `i` 条路的边。 -/
theorem usesEdge_of_mem {P : Pairing K.n} (L : PD.Linkage P) {i j : Fin K.n} {v w : M.Vertex}
    (hv : v ∈ L.path i) (h : UsesEdge (L.path j) v w) : UsesEdge (L.path i) v w := by
  by_cases hji : j = i
  · rwa [hji] at h
  by_cases hjπ : j = P.π i
  · rw [hjπ, L.symm] at h
    exact usesEdge_reverse.1 h
  · exact absurd h.mem_left (fun hvj => L.disj i j hji hjπ hv hvj)

theorem head?_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).head? = some (K.t i) := by
  rw [(L.isPath i).2.1, hc.t_eq]

theorem getLast?_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).getLast? = some (K.t (P.π i)) := by
  rw [(L.isPath i).2.2, hc.t_eq]

theorem t_mem_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    K.t i ∈ L.path i := by
  have h := (L.isPath i).first_mem
  rwa [hc.t_eq] at h

theorem t_π_mem_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    K.t (P.π i) ∈ L.path i := by
  have h := (L.isPath i).last_mem
  rwa [hc.t_eq] at h

/-- 路上的点的度就是它在这条路上的邻点个数。 -/
theorem degIn_of_mem (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) {i : Fin K.n}
    {v : M.Vertex} (hv : v ∈ L.path i) :
    M.degIn (edgesOf L) v = (PathList.nbr (L.path i) v).card := by
  have hW : ∀ w ∈ PathList.nbr (L.path i) v, M.Adj v w := fun w hw =>
    (hc.adj v w).1 ((L.isPath i).1.adj_of_usesEdge (PathList.mem_nbr.1 hw))
  rw [← Bridge.card_darts_to K _ hW]
  unfold CMap.degIn
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgesOf, PathList.mem_nbr]
  constructor
  · rintro ⟨⟨j, hj⟩, hdv⟩
    rw [hdv] at hj
    exact ⟨hdv, usesEdge_of_mem L hv hj⟩
  · rintro ⟨hdv, hw⟩
    rw [← hdv] at hw
    exact ⟨⟨i, hw⟩, hdv⟩

/-- 不在任何路上的点度为零。 -/
theorem degIn_of_not_mem {P : Pairing K.n} (L : PD.Linkage P) {v : M.Vertex}
    (hv : ∀ i, v ∉ L.path i) : M.degIn (edgesOf L) v = 0 := by
  unfold CMap.degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd hdv
  obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
  exact hv i (hdv ▸ hi.mem_left)

/-- 路是沿 `edgesOf L` 走的链。 -/
theorem isChain_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).IsChain (fun a b => ∃ d ∈ edgesOf L, M.vert d = a ∧ M.head d = b) :=
  (List.isChain_isInfix (L.path i)).imp fun a b hab => by
    obtain ⟨d, hda, hdb⟩ := (hc.adj a b).1 ((L.isPath i).1.adj_of_usesEdge (Or.inl hab))
    exact ⟨d, (mem_edgesOf L d).2 ⟨i, by rw [hda, hdb]; exact Or.inl hab⟩, hda, hdb⟩

/-- 第 `i` 个端点沿 `edgesOf L` 可达第 `i` 条路上每一点。 -/
theorem freach_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n)
    {y : M.Vertex} (hy : y ∈ L.path i) : M.FReach (edgesOf L) (K.t i) y :=
  PathList.reach_of_mem (isChain_path hc L i) (head?_path hc L i) hy

theorem α_mem {P : Pairing K.n} (L : PD.Linkage P) : ∀ d ∈ edgesOf L, M.α d ∈ edgesOf L := by
  intro d hd
  obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
  exact (mem_edgesOf L _).2 ⟨i, by rw [Bridge.vert_α, Bridge.head_α]; exact hi.symm⟩

/-- `PGraph` 的 `\`、`insert` 用经典判定；这里给出同一实例下的成员刻画。 -/
theorem mem_sdiff_cl {V : Type*} {s t : Finset V} {a : V} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t :=
  Finset.mem_sdiff

theorem mem_insert_cl {V : Type*} {s : Finset V} {a b : V} : a ∈ insert b s ↔ a = b ∨ a ∈ s :=
  Finset.mem_insert

theorem mem_sel_iff {P : Pairing K.n} (L : PD.Linkage P) (v : M.Vertex) :
    v ∈ L.sel ↔ ∃ i, v ∈ L.path i := by
  unfold PDisc.Linkage.sel
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]

end BridgeB

open BridgeB in
theorem isLinkage_edgesOf (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) :
    K.IsLinkage P (edgesOf L) where
  α_mem := α_mem L
  avoid := by
    intro d hd hω
    obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
    apply L.avoid i
    rw [hc.ω_eq, ← hω]
    exact hi.mem_left
  deg_le := by
    intro v
    by_cases hv : ∃ i, v ∈ L.path i
    · obtain ⟨i, hi⟩ := hv
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi]
      split_ifs <;> omega
    · push_neg at hv
      rw [degIn_of_not_mem L hv]
      omega
  deg_t := by
    intro i
    rw [degIn_of_mem hc L (t_mem_path hc L i),
      PathList.card_nbr (L.isPath i).1.nodup (t_mem_path hc L i),
      head?_path hc L i, getLast?_path hc L i]
    by_cases h : P.π i = i
    · simp [h]
    · have h' : K.t (P.π i) ≠ K.t i := fun e => h (Bridge.t_inj K e)
      simp [h, h']
  deg_ne_one := by
    intro v hvt
    by_cases hv : ∃ i, v ∈ L.path i
    · obtain ⟨i, hi⟩ := hv
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi,
        head?_path hc L i, getLast?_path hc L i]
      have h1 : ¬ some (K.t i) = some v := fun e => hvt i (Option.some.inj e).symm
      have h2 : ¬ some (K.t (P.π i)) = some v := fun e => hvt (P.π i) (Option.some.inj e).symm
      rw [if_neg h1, if_neg h2]
      omega
    · push_neg at hv
      rw [degIn_of_not_mem L hv]
      omega
  conn := fun i => freach_path hc L i (t_π_mem_path hc L i)
  noCycle := by
    intro d hd
    obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
    exact ⟨i, Bridge.freach_symm (α_mem L) (freach_path hc L i hi.mem_left)⟩

open BridgeB in
theorem sel_edgesOf_iff (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (v : M.Vertex) :
    K.Sel (edgesOf L) v ↔ v ∈ L.sel := by
  rw [mem_sel_iff]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · by_contra hn
      push_neg at hn
      exact h (degIn_of_not_mem L hn)
    · exact ⟨i, t_mem_path hc L i⟩
  · rintro ⟨i, hi⟩
    by_cases hvt : v = K.t i
    · exact Or.inr ⟨i, hvt⟩
    · left
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi, head?_path hc L i]
      have h1 : ¬ some (K.t i) = some v := fun e => hvt (Option.some.inj e).symm
      rw [if_neg h1]
      omega

theorem isTutte_edgesOf (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P)
    (hT : L.IsTutte) : K.IsTutte (edgesOf L) := by
  intro v hvω hvs
  have hS : ∀ u, ¬ K.Sel (edgesOf L) u → u ≠ K.ω → u ∈ PD.Γ.verts ∧ u ∉ L.S := by
    intro u hu huω
    refine ⟨hc.mem u, ?_⟩
    unfold PDisc.Linkage.S
    rw [BridgeB.mem_insert_cl, hc.ω_eq, ← sel_edgesOf_iff hc L]
    rintro (h | h)
    · exact huω h
    · exact hu h
  have hcomp : ∀ w, K.SameComp (edgesOf L) v w → w ∈ PD.Γ.comp L.S v := by
    intro w hw
    unfold Disc.SameComp at hw
    induction hw with
    | refl => exact PD.Γ.mem_comp_self (BridgeB.mem_sdiff_cl.2 (hS v hvs hvω))
    | tail _ hst ih =>
      obtain ⟨d, ⟨-, hd2⟩, rfl, rfl, -, hnc⟩ := hst
      exact PD.Γ.mem_comp_of_adj ih ((hc.adj _ _).2 ⟨d, rfl, rfl⟩) (hS _ hnc hd2).2
  have hsub : K.attach (edgesOf L) v ⊆ ↑(PD.Γ.att L.S v) := by
    rintro u ⟨hu, w, d, hw, -, hdw, hdu⟩
    rw [Finset.mem_coe, PGraph.mem_att]
    refine ⟨?_, w, hcomp w hw, (hc.adj _ _).2 ⟨d, hdw, hdu⟩⟩
    unfold PDisc.Linkage.S
    exact BridgeB.mem_insert_cl.2 (Or.inr ((sel_edgesOf_iff hc L u).1 hu))
  calc (K.attach (edgesOf L) v).ncard
      ≤ (↑(PD.Γ.att L.S v) : Set M.Vertex).ncard := Set.ncard_le_ncard hsub
    _ = (PD.Γ.att L.S v).card := Set.ncard_coe_finset _
    _ ≤ 3 := hT v (BridgeB.mem_sdiff_cl.2 (hS v hvs hvω))

end Disc

end GNW
