module

public import GNW.TorusFiveDiscWConcrete

@[expose] public section

/-!
# PROOF.md 5.5：盘接线的路投影回原盘与 `G`

`JD : JDisc Fr JR`，劈开后的盘 `D' = JD.D.splitEnd j p hp`，接线 `L : D'.Linkage Q`，配对不把两份配在一起
（`Q.π (castSucc j) ≠ succ j`）。对每个端点 `i`，`l i = (L.path i).map splitProj`：

* `wp_isPathFT`：`l i` 是原盘中从 `D.t (splitIdx j i)` 到 `D.t (splitIdx j (Q.π i))` 的简单路；
* `wp_ne_ω`：不经过 `ω`；`wp_mem_R`：各点在 `Sh.R` 中；
* `wp_inner`：除两端外各点是行段内点；
* `wp_chainG`：`(l i).map Fr.proj` 是 `G` 中的链；
* `wp_term_mem`：接线的路上出现的端点只有它自己的两端。
-/

open Classical

namespace GNW.Five

open GNW

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

/-- 接线的路上出现的端点只有它自己的两端。 -/
lemma wp_term_mem {V : Type*} {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
    (i k : Fin n) (h : D.t k ∈ L.path i) : k = i ∨ k = P.π i := by
  by_contra hc
  push Not at hc
  have hd := L.disj i k hc.1 hc.2
  have hk : D.t k ∈ L.path k := List.mem_of_mem_head? (L.isPath k).2.1
  exact hd h hk

/-- 接线经过的点：`ω` 或某条路上的点。 -/
lemma wp_mem_S {V : Type*} {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {x : V}
    (hx : x ∈ L.S) : x = D.ω ∨ ∃ i, x ∈ L.path i := by
  unfold PDisc.Linkage.S at hx
  rcases Finset.mem_insert.1 hx with h | h
  · exact Or.inl h
  · unfold PDisc.Linkage.sel at h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Or.inr ⟨i, List.mem_toFinset.1 hi⟩

/-- 两端相同的简单路只有一个点。 -/
lemma wl_single {V : Type*} {l : List V} {x : V} (hn : l.Nodup) (hh : l.head? = some x)
    (hl : l.getLast? = some x) : l = [x] := by
  cases l with
  | nil => simp at hh
  | cons y rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => rfl
    | cons z rest' =>
      exfalso
      rw [List.getLast?_cons_cons] at hl
      exact (List.nodup_cons.1 hn).1 (List.mem_of_mem_getLast? hl)

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)

/-- 盘上不是 `ω`、不是端点的点是行段内点。 -/
lemma wp_inner_of {v : Rg.X} (hv : v ∈ JD.D.Γ.verts) (hω : v ≠ JD.D.ω)
    (hterm : ∀ k, JD.D.t k ≠ v) : JR.Inner v := by
  have hterm' : ∀ x, (∃ j < JD.Sh.nT, JD.Sh.term j = x) → x ≠ v := by
    rintro x ⟨j, hj, rfl⟩ e
    exact hterm ⟨j, hj⟩ (by rw [JD.t_eq]; exact e)
  have hvR : v ∈ JD.Sh.R := by
    rw [JD.verts, Finset.mem_insert] at hv
    rcases hv with h | h
    · exact absurd h hω
    · exact h
  rcases (JD.mem_R v).1 hvR with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd rfl (hterm' _ (JD.Sh.term_eb hbe))
  · exact absurd rfl (hterm' _ (JD.Sh.term_et hte))
  · have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have h1' : JD.Sh.r₁ ≤ Rg.row v := by rw [JD.r₁_eq]; exact h1
    have h2' : Rg.row v < JD.Sh.r₁ + JD.Sh.h := by rw [JD.r₁_eq, JD.h_eq]; exact h2
    have e3 : Rg.dist (JR.p (Rg.row v)) v ≠ 0 := by
      intro h0
      have := eq_of_dist hpr h0
      obtain ⟨k, hk, hkt⟩ := JD.Sh.term_p h1' h2'
      rw [JD.p_eq] at hkt
      exact hterm' _ ⟨k, hk, hkt⟩ this
    have e4 : Rg.dist v (JR.q (Rg.row v)) ≠ 0 := by
      intro h0
      have := eq_of_dist hqr.symm h0
      obtain ⟨k, hk, hkt⟩ := JD.Sh.term_q h1' h2'
      rw [JD.q_eq] at hkt
      exact hterm' _ ⟨k, hk, hkt⟩ this.symm
    exact ⟨h1, h2, by omega, by omega⟩

/-- 行段内点不是盘的端点。 -/
lemma wl_inner_not_term {u : Rg.X} (hu : JR.Inner u) (k : Fin JD.Sh.nT) : JD.D.t k ≠ u := by
  intro e
  have hb := JD.Sh.bN_le
  have ht := JD.Sh.tN_le
  have hnT := JD.Sh.wc_nT
  have hh := JD.h_eq
  have hkN := k.isLt
  obtain ⟨h1, h2, h3, h4⟩ := hu
  by_cases hk1 : JD.Sh.bN ≤ k.val ∧ k.val < JD.Sh.bN + JD.Sh.h
  · set d := k.val - JD.Sh.bN with hd
    have hk : k = ⟨JD.Sh.bN + d, by omega⟩ := Fin.ext (show k.val = JD.Sh.bN + d by omega)
    rw [hk, JD.wc_t_p (by omega)] at e
    have hr : Rg.row u = JR.r₁ + d := by rw [← e]; exact JR.hp _ (by omega) (by omega)
    rw [hr, ← e, dist_self] at h3
    omega
  · by_cases hk2 : JD.Sh.bN + JD.Sh.h + JD.Sh.tN ≤ k.val
    · set d := JD.Sh.nT - 1 - k.val with hd
      have hk : k = ⟨JD.Sh.nT - 1 - d, by omega⟩ :=
        Fin.ext (show k.val = JD.Sh.nT - 1 - d by omega)
      rw [hk, JD.wc_t_q (by omega)] at e
      have hr : Rg.row u = JR.r₁ + d := by rw [← e]; exact JR.hq _ (by omega) (by omega)
      rw [hr, ← e, dist_self] at h4
      omega
    · rcases (show k.val < JD.Sh.bN ∨ k.val = JD.Sh.bN + JD.Sh.h by omega) with hk3 | hk3
      · have hb1 : JD.Sh.bN = 1 := by omega
        have hk : k = ⟨0, by omega⟩ := Fin.ext (show k.val = 0 by omega)
        rw [hk, JD.t_eq, JD.Sh.wc_term_eb hb1] at e
        have := JD.Sh.heb
        rw [e, JD.r₁_eq] at this
        omega
      · have ht1 : JD.Sh.tN = 1 := by omega
        have hk : k = ⟨JD.Sh.bN + JD.Sh.h, by omega⟩ := Fin.ext hk3
        rw [hk, JD.t_eq, JD.Sh.wc_term_et ht1] at e
        have := JD.Sh.het
        rw [e, JD.r₁_eq, JD.h_eq] at this
        omega

variable {j : Fin JD.Sh.nT} {p : ℕ} (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)}
  (L : (JD.D.splitEnd j p hp).Linkage Q)

/-- 两份不在同一条路上（配对不把两份配在一起时）。 -/
lemma wp_not_both (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ¬ (some (JD.D.t j) ∈ L.path i ∧ none ∈ L.path i) := by
  rintro ⟨hA, hB⟩
  have hA' : (JD.D.splitEnd j p hp).t (Fin.castSucc j) ∈ L.path i := by
    rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]; exact hA
  have hB' : (JD.D.splitEnd j p hp).t j.succ ∈ L.path i := by
    rw [PDisc.splitEnd_t, PDisc.splitT_succ]; exact hB
  have hne := PDisc.castSucc_ne_succ_sp (j := j)
  rcases wp_term_mem L i _ hA' with h1 | h1 <;> rcases wp_term_mem L i _ hB' with h2 | h2
  · exact hne (h1.trans h2.symm)
  · exact hQ (by rw [h1, h2])
  · exact hQ (by rw [h2, h1, Q.invol])
  · exact hne (h1.trans h2.symm)

/-- **投影回原盘是简单路**。 -/
theorem wp_isPathFT (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    JD.D.Γ.IsPathFT ((L.path i).map (JD.D.splitProj j)) (JD.D.t (PDisc.splitIdx j i))
      (JD.D.t (PDisc.splitIdx j (Q.π i))) := by
  have h := PDisc.splitEnd_isPathFT_proj hp (L.isPath i) (JD.wp_not_both hp L hQ i)
  rwa [PDisc.splitEnd_t, PDisc.splitT_proj, PDisc.splitT_proj] at h

/-- 不经过 `ω`。 -/
lemma wp_ne_ω (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ≠ JD.D.ω := by
  intro x hx e
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := PDisc.splitProj_eq_ω e
  subst this
  exact L.avoid i hy

/-- 各点在 `Sh.R` 中（不要求两份不互配）。 -/
lemma wp_mem_R' (i : Fin (JD.Sh.nT + 1)) :
    ∀ y ∈ L.path i, JD.D.splitProj j y ∈ JD.Sh.R := by
  intro y hy
  have hv : y ∈ (JD.D.splitEnd j p hp).Γ.verts := (L.isPath i).1.2.2.2 y hy
  rw [PDisc.splitEnd_verts, Finset.mem_insertNone] at hv
  have hD : JD.D.splitProj j y ∈ JD.D.Γ.verts := by
    cases y with
    | none => exact JD.D.Γ.adj_mem' (JD.D.t_adj j)
    | some v => exact hv v rfl
  have hne : JD.D.splitProj j y ≠ JD.D.ω := fun e => by
    have := PDisc.splitProj_eq_ω e
    subst this
    exact L.avoid i hy
  rw [JD.verts, Finset.mem_insert] at hD
  rcases hD with h | h
  · exact absurd h hne
  · exact h

/-- 各点在 `Sh.R` 中。 -/
lemma wp_mem_R (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ∈ JD.Sh.R := by
  intro x hx
  have hv := (JD.wp_isPathFT hp L hQ i).1.2.2.2 x hx
  rw [JD.verts, Finset.mem_insert] at hv
  rcases hv with h | h
  · exact absurd h (JD.wp_ne_ω hp L i x hx)
  · exact h

/-- 路上的原盘端点只有两端。 -/
lemma wp_term (i : Fin (JD.Sh.nT + 1)) (k : Fin JD.Sh.nT)
    (hk : JD.D.t k ∈ (L.path i).map (JD.D.splitProj j)) :
    JD.D.t k = JD.D.t (PDisc.splitIdx j i) ∨ JD.D.t k = JD.D.t (PDisc.splitIdx j (Q.π i)) := by
  obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk
  -- `y` 是劈开盘的一个端点
  obtain ⟨k', hk'⟩ : ∃ k', (JD.D.splitEnd j p hp).t k' = y := by
    by_cases hkj : k = j
    · subst hkj
      rcases PDisc.splitProj_eq_t_iff.1 hyk with rfl | rfl
      · exact ⟨k.succ, by rw [PDisc.splitEnd_t, PDisc.splitT_succ]⟩
      · exact ⟨Fin.castSucc k, by rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]⟩
    · have hne : JD.D.t k ≠ JD.D.t j := fun e => hkj (JD.D.t_inj e)
      have hy' := PDisc.splitProj_eq_some hyk hne
      obtain ⟨k', hk'⟩ := PDisc.ws_t_of_old (D := JD.D) (j := j) k
      exact ⟨k', by rw [PDisc.splitEnd_t, hk', hy']⟩
  rw [← hk'] at hy
  rcases wp_term_mem L i k' hy with rfl | rfl
  · left
    rw [← hyk, ← hk', PDisc.splitEnd_t, PDisc.splitT_proj]
  · right
    rw [← hyk, ← hk', PDisc.splitEnd_t, PDisc.splitT_proj]

/-- **除两端外是行段内点**。 -/
theorem wp_inner (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ≠ JD.D.t (PDisc.splitIdx j i) →
      x ≠ JD.D.t (PDisc.splitIdx j (Q.π i)) → JR.Inner x := by
  intro x hx h1 h2
  have hv := (JD.wp_isPathFT hp L hQ i).1.2.2.2 x hx
  refine JD.wp_inner_of hv (JD.wp_ne_ω hp L i x hx) fun k e => ?_
  rcases JD.wp_term hp L i k (e ▸ hx) with h | h
  · exact h1 (e ▸ h)
  · exact h2 (e ▸ h)

/-- **投影到 `G` 是链**。 -/
theorem wp_chainG (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    (((L.path i).map (JD.D.splitProj j)).map Fr.proj).IsChain G.Adj := by
  set l := (L.path i).map (JD.D.splitProj j) with hl
  have hP := (JD.wp_isPathFT hp L hQ i).1
  have hR := JD.wp_mem_R hp L hQ i
  rw [List.isChain_iff_getElem]
  intro k hk
  rw [List.length_map] at hk
  simp only [List.getElem_map]
  have hc := (List.isChain_iff_getElem.1 hP.2.1) k hk
  have ha := hR (l[k]'(by omega)) (List.getElem_mem _)
  have hb := hR (l[k + 1]'hk) (List.getElem_mem _)
  exact Fr.proj_adj _ _ ((JD.adj _ _ ha hb).1 hc)

/-- **覆盖**：接线经过的点投影回原盘覆盖原盘时，盘上每个非 `ω` 的点都在某条路（投影后）上。 -/
theorem wp_cover (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j)) :
    ∀ v ∈ JD.D.Γ.verts, v ≠ JD.D.ω → ∃ i, v ∈ (L.path i).map (JD.D.splitProj j) := by
  intro v hv hω
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hcov v hv)
  rcases wp_mem_S L hx with h | ⟨i, hi⟩
  · exact absurd (by rw [h]; rfl) hω
  · exact ⟨i, List.mem_map.2 ⟨x, hi, rfl⟩⟩

/-- 行段内点都在某条路上。 -/
theorem wp_cover_inner (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j)) {z : Rg.X}
    (hz : JR.Inner z) : ∃ i, z ∈ (L.path i).map (JD.D.splitProj j) := by
  have hR : z ∈ JD.Sh.R := JD.wc_seg_R ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩
  have hv : z ∈ JD.D.Γ.verts := by rw [JD.verts]; exact Finset.mem_insert_of_mem hR
  exact JD.wp_cover hp L hcov z hv fun e => JD.ω_not (e ▸ hR)

end RowGraph.JDisc

end GNW.Five
