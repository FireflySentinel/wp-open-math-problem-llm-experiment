module

public import GNW.DiscCor3
public import GNW.DiscLemma1Step

@[expose] public section

/-!
# 推论 3：去掉与加回末位略过点

末位端点 `t m` 自配（略过点）。去掉它得到子盘 `D.skipDisc`（GNW/DiscLemma1Step.lean），
接线可以限制过去；反过来子盘上的 Tutte 接线若控制最后一段（`t m` 原来所在的那一段），
加回 `t m` 作单点路仍是 Tutte 接线；子盘中与最后一段没有共同露出的受控段在原盘中仍受控。
证明可直接照 `lemma1_selfPeel_last` 的做法（`skip_comp_att_in`、`skip_att_out`、`skip_seg`）。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

private lemma sk_t_ne_ω {n : ℕ} (D : PDisc V n) (i : Fin n) : D.t i ≠ D.ω := fun h =>
  D.Γ.adj_irrefl D.ω (by have := D.t_adj i; rw [h] at this; exact this)

/-- 子盘没有游离分支。 -/
theorem skipDisc_noFree {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) : (D.skipDisc hm).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi, hr⟩ := D.skipR_hcon x hx hxω
  refine ⟨⟨i, hi⟩, ?_⟩
  have ht : (D.skipDisc hm).t ⟨i, hi⟩ = D.t i := congrArg D.t (Fin.ext rfl)
  rw [ht]
  have h2 := (D.skipDisc_inducedIn hm).reachIn_of hr (fun z hz => hz.1)
  refine (D.skipDisc hm).Γ.reachIn_mono ?_ h2
  intro z hz
  exact ⟨hz.1, hz.2, fun h => h⟩

/-- 末位自配时，接线的前 `m` 条路都在 `skipR` 中。 -/
private lemma sk_path_R {m : ℕ} (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L : D.Linkage P) :
    ∀ i : Fin (m + 1), (i : ℕ) < m → ∀ z ∈ L.path i, z ∈ D.skipR := by
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  intro i hi z hz
  have hP := L.isPath i
  have hsm : D.t (Fin.last m) ∈ L.path (Fin.last m) := (L.isPath (Fin.last m)).first_mem
  have hne1 : Fin.last m ≠ i := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_last] at this
    omega
  have hne2 : Fin.last m ≠ P.π i := fun e => by
    have h3 := congrArg P.π e
    rw [h1', P.invol] at h3
    exact hne1 h3
  have hsnot : ∀ y ∈ L.path i, y ≠ D.t (Fin.last m) := fun y hy hys =>
    L.disj i (Fin.last m) hne1 hne2 hy (by rw [hys]; exact hsm)
  obtain ⟨l1, l2, hsplit, hpre, -⟩ := hP.exists_split hz
  have hsub : ∀ y ∈ l1 ++ [z], y ∈ L.path i := by
    intro y hy
    rw [hsplit]
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · rw [List.mem_singleton] at hy
      rw [hy]
      simp
  have hA : ∀ y ∈ l1 ++ [z], y ∈ D.skipA := fun y hy =>
    D.mem_skipA.2 ⟨hP.mem_verts (hsub y hy),
      fun e => L.avoid i (by rw [← e]; exact hsub y hy), hsnot y (hsub y hy)⟩
  exact D.mem_skipR.2 ⟨hP.mem_verts hz, fun e => L.avoid i (by rw [← e]; exact hz),
    hsnot z hz, i, hi, hpre.reachIn hA⟩

/-- 接线限制到去掉末位略过点的子盘。 -/
theorem skip_restrict {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L : D.Linkage P) :
    ∃ L0 : (D.skipDisc hm).Linkage (P.dropSelf h1), ∀ j : Fin m, L0.path j = L.path ⟨j, by omega⟩ := by
  have hind := D.skipDisc_inducedIn hm
  have hLR := sk_path_R D P h1 L
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  refine ⟨
    { path := fun j => L.path ⟨j, by omega⟩
      isPath := fun j => by
        refine hind.isPathFT_of ?_
          (fun z hz => D.mem_skipDisc_of_mem hm (hLR ⟨j, by omega⟩ j.isLt z hz))
        have h := L.isPath ⟨j, by omega⟩
        have e : P.π ⟨j, by omega⟩ = Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π j) :=
          Fin.ext (hπv j).symm
        rw [e] at h
        exact h
      symm := fun j => by
        have e : (⟨((P.dropSelf h1).π j : ℕ), by omega⟩ : Fin (m + 1)) = P.π ⟨j, by omega⟩ :=
          Fin.ext (hπv j)
        show L.path ⟨((P.dropSelf h1).π j : ℕ), by omega⟩ = (L.path ⟨j, by omega⟩).reverse
        rw [e]
        exact L.symm _
      avoid := fun j => L.avoid _
      disj := fun i j hji hjπ => L.disj ⟨i, by omega⟩ ⟨j, by omega⟩
        (fun e => hji (Fin.ext (Fin.mk.inj e)))
        (fun e => hjπ (Fin.ext (by
          have h3 : (j : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := congrArg Fin.val e
          rw [hπv]
          exact h3))) }, fun j => rfl⟩

/-- 加回末位略过点。 -/
theorem skip_lift {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L'' : (D.skipDisc hm).Linkage (P.dropSelf h1))
    (hT : L''.IsTutte) (hC : L''.Ctrl ⟨m - 1, by omega⟩) :
    ∃ L : D.Linkage P, L.IsTutte ∧ (∀ j : Fin m, L.path ⟨j, by omega⟩ = L''.path j) ∧
      ∀ c : Fin m, (c : ℕ) + 1 < m → L''.Ctrl c → NoCommon L'' ⟨m - 1, by omega⟩ c →
        L.Ctrl ⟨c, by omega⟩ := by
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  have hind := D.skipDisc_inducedIn hm
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  have hTW : L''.S ⊆ D.skipW := by
    intro x hx
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] at hx
    rcases hx with hx | ⟨j, hj⟩
    · rw [hx]; exact D.ω_mem_skipW
    · exact (L''.isPath j).mem_verts hj
  have hωT : D.ω ∈ L''.S := by
    show D.ω ∈ insert D.ω L''.sel
    exact Finset.mem_insert_self _ _
  -- 新接线：前 `m` 条用 `L''` 的路，第 `m` 条是单点 `[t m]`
  obtain ⟨L', hL'⟩ : ∃ L' : D.Linkage P, ∀ i, L'.path i =
      if h : (i : ℕ) < m then L''.path ⟨i, h⟩ else [D.t (Fin.last m)] := by
    refine ⟨{ path := fun i => if h : (i : ℕ) < m then L''.path ⟨i, h⟩ else [D.t (Fin.last m)]
              isPath := ?_, symm := ?_, avoid := ?_, disj := ?_ }, fun _ => rfl⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        have h := hind.isPathFT (L''.isPath ⟨i, hi⟩)
        have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, hi⟩) = P.π i :=
          Fin.ext (hπv ⟨i, hi⟩)
        rw [show (D.skipDisc hm).t ((P.dropSelf h1).π ⟨i, hi⟩) = D.t (P.π i)
          from congrArg D.t e] at h
        exact h
      · rw [dif_neg hi]
        have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        exact PGraph.isPathFT_singleton (D.Γ.adj_mem' (D.t_adj _))
    · intro i
      by_cases hi : (i : ℕ) < m
      · have hπi : ((P.π i : Fin (m + 1)) : ℕ) < m := by
          have h3 := ((P.dropSelf h1).π ⟨i, hi⟩).isLt
          rw [hπv] at h3
          exact h3
        rw [dif_pos hi, dif_pos hπi]
        have e : (⟨(P.π i : ℕ), hπi⟩ : Fin m) = (P.dropSelf h1).π ⟨i, hi⟩ :=
          Fin.ext (hπv ⟨i, hi⟩).symm
        rw [e]
        exact L''.symm _
      · have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        simp
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        exact L''.avoid _
      · rw [dif_neg hi]
        simp only [List.mem_singleton]
        exact (sk_t_ne_ω D _).symm
    · intro i j hji hjπ
      have hil := i.isLt
      have hjl := j.isLt
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj]
        refine L''.disj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hji (Fin.ext (Fin.mk.inj e)))
          (fun e => hjπ (Fin.ext ?_))
        have h3 := congrArg Fin.val e
        change (j : ℕ) = ((P.dropSelf h1).π ⟨i, hi⟩ : ℕ) at h3
        rw [hπv] at h3
        exact h3
      · rw [dif_pos hi, dif_neg hj]
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((L''.isPath _).mem_verts hx)
      · rw [dif_neg hi, dif_pos hj]
        intro x hx' hx
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((L''.isPath _).mem_verts hx)
      · exfalso
        exact hji (Fin.ext (by omega))
  have hS : L'.S = insert (D.t (Fin.last m)) L''.S := by
    ext x
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset, hL', skipDisc_ω]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inr (Or.inl h)
      · by_cases him : (i : ℕ) < m
        · rw [dif_pos him] at hi
          exact Or.inr (Or.inr ⟨_, hi⟩)
        · rw [dif_neg him, List.mem_singleton] at hi
          exact Or.inl hi
    · rintro (h | h | ⟨j, hj⟩)
      · refine Or.inr ⟨Fin.last m, ?_⟩
        rw [dif_neg (show ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m by simp), h]
        exact List.mem_singleton_self _
      · exact Or.inl h
      · refine Or.inr ⟨⟨j, by omega⟩, ?_⟩
        rw [dif_pos j.isLt]
        exact hj
  refine ⟨L', ?_, ?_, ?_⟩
  · -- Tutte
    show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    have hu' := Finset.mem_sdiff.1 hu
    by_cases huR : u ∈ D.skipR
    · obtain ⟨hc, hsub, hsub'⟩ := D.skip_comp_att_in hm hTW hωT huR
      have huT : u ∈ (D.skipDisc hm).Γ.verts \ L''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm huR,
          fun h => hu'.2 (Finset.mem_insert_of_mem h)⟩
      by_cases hsa : D.t (Fin.last m) ∈ D.Γ.att (insert (D.t (Fin.last m)) L''.S) u
      · obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          huR w hw
        have h2' : ((D.skipDisc hm).Γ.att L''.S u).card ≤ 2 :=
          hC u huT ⟨w, by rw [hc]; exact hw, D.skip_seg hm hwR hws⟩
        calc (D.Γ.att (insert (D.t (Fin.last m)) L''.S) u).card
            ≤ (insert (D.t (Fin.last m)) ((D.skipDisc hm).Γ.att L''.S u)).card :=
              Finset.card_le_card hsub
          _ ≤ ((D.skipDisc hm).Γ.att L''.S u).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by omega
      · exact le_trans (Finset.card_le_card (hsub' hsa)) (hT u huT)
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT huR)) (by simp)
  · -- 前 `m` 条路不变
    intro j
    rw [hL']
    exact dif_pos j.isLt
  · -- 与最后一段没有共同露出的受控段仍受控
    intro c hc1 hCc hNC
    show D.Γ.Controls L'.S (D.seg ⟨c, by omega⟩)
    rw [hS, PGraph.controls_iff]
    intro x hx hxS
    have hxS' := Finset.mem_sdiff.1 hxS
    by_cases hxR : x ∈ D.skipR
    · obtain ⟨hcomp, -, hsub'⟩ := D.skip_comp_att_in hm hTW hωT hxR
      have hxT : x ∈ (D.skipDisc hm).Γ.verts \ L''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm hxR,
          fun h => hxS'.2 (Finset.mem_insert_of_mem h)⟩
      have hxseg : x ∈ (D.skipDisc hm).seg c :=
        D.sub_seg_lt D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t
          D.skipR_hcon (Finset.mem_insert_of_mem hxR) ⟨c, by omega⟩ hc1 hx
      have hsa : D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) L''.S) x := by
        intro hsa
        obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          hxR w hw
        exact hNC x hxT ⟨w, by rw [hcomp]; exact hw, D.skip_seg hm hwR hws⟩
          ⟨x, (D.skipDisc hm).Γ.mem_comp_self hxT, hxseg⟩
      calc (D.Γ.att (insert (D.t (Fin.last m)) L''.S) x).card
          ≤ ((D.skipDisc hm).Γ.att L''.S x).card := Finset.card_le_card (hsub' hsa)
        _ ≤ 2 := (PGraph.controls_iff _).1 hCc x hxseg hxT
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT hxR)) (by simp)

end PDisc

end GNW
