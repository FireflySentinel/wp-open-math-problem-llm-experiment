module

public import GNW.TorusFiveDiscWPaths
public import GNW.TorusFiveDiscGlueCover

@[expose] public section

/-!
# PROOF.md 5.5：两盘的接线转成粘回层的 `DLinks`

GNW/TorusFiveDiscGlueCover.lean 的 `GlueCover.DLinks Fr JR a xv`：普覆中的路族（`Fr.adj` 链、无重复，路上点是行段点、
非端点是行段内点，不同路只在端点相遇，覆盖全部行段内点），端点格位 `slot` 单射、恰好用掉除 `a` 外的格位
（`none` 是劈开的第二份，位于 `xv`），每条路连 `p_r` 与 `q_r` 或 `q_{r-1}`。

* `mkLinks`：一般构造。路族取劈开盘接线中非自配的配对（`i < Q.π i`），路是 `L.path i` 经 `splitProj` 投影。
-/

open Classical

namespace GNW.Five

open GNW GlueCover

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)

variable {j : Fin JD.Sh.nT} {p : ℕ} (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)}
  (L : (JD.D.splitEnd j p hp).Linkage Q)

/-- 路族的下标：每个非自配的配对取较小的一端。 -/
abbrev WI (Q : Pairing (JD.Sh.nT + 1)) : Type := {i : Fin (JD.Sh.nT + 1) // i < Q.π i}

/-- **一般构造**。 -/
noncomputable def mkLinks {xv : Rg.X} {a : Fin JR.h × Bool}
    (hQ : Q.π (Fin.castSucc j) ≠ j.succ)
    (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j))
    (sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool))
    (hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR xv (sl i))
    (hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)))
    (hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i')
    (hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some a)
    (hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val)) :
    DLinks Fr JR a xv where
  ι := WI JD Q
  path c := (L.path c.1).map (JD.D.splitProj j)
  st c := JD.D.t (PDisc.splitIdx j c.1)
  en c := JD.D.t (PDisc.splitIdx j (Q.π c.1))
  chain c := by
    set l := (L.path c.1).map (JD.D.splitProj j) with hl
    have hP := (JD.wp_isPathFT hp L hQ c.1).1
    have hR := JD.wp_mem_R hp L hQ c.1
    rw [List.isChain_iff_getElem]
    intro k hk
    have hc := (List.isChain_iff_getElem.1 hP.2.1) k hk
    have ha := hR (l[k]'(by omega)) (List.getElem_mem _)
    have hb := hR (l[k + 1]'hk) (List.getElem_mem _)
    exact (JD.adj _ _ ha hb).1 hc
  nodup c := (JD.wp_isPathFT hp L hQ c.1).1.2.2.1
  head c := (JD.wp_isPathFT hp L hQ c.1).2.1
  last c := (JD.wp_isPathFT hp L hQ c.1).2.2
  seg c u hu := by
    by_cases he : u = JD.D.t (PDisc.splitIdx j c.1) ∨ u = JD.D.t (PDisc.splitIdx j (Q.π c.1))
    · rcases he with rfl | rfl
      · exact hseg _ (ne_of_gt c.2)
      · exact hseg _ (by rw [Q.invol]; exact ne_of_lt c.2)
    · push Not at he
      have := JD.wp_inner hp L hQ c.1 u hu he.1 he.2
      exact ⟨this.1, this.2.1, this.2.2.1.le, this.2.2.2.le⟩
  inner c u hu h1 h2 := JD.wp_inner hp L hQ c.1 u hu h1 h2
  disj c c' u hcc hu hu' := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
    obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hu'
    have hc1 : c'.1 ≠ c.1 := fun e => hcc (Subtype.ext e.symm)
    have hc2 : c'.1 ≠ Q.π c.1 := by
      intro e
      have h1 := c.2
      have h2 := c'.2
      rw [e, Q.invol] at h2
      exact lt_asymm h1 h2
    have hd := L.disj c.1 c'.1 hc1 hc2
    have hne : y ≠ y' := fun e => hd hy (e ▸ hy')
    -- 投影相同而不同：两份
    have hyt : JD.D.splitProj j y = JD.D.t j := by
      by_contra hn
      have e1 : y = some (JD.D.splitProj j y) := PDisc.splitProj_eq_some rfl hn
      have hn' : JD.D.splitProj j y' ≠ JD.D.t j := by rw [hyy]; exact hn
      have e2 : y' = some (JD.D.splitProj j y') := PDisc.splitProj_eq_some rfl hn'
      exact hne (by rw [e1, e2, hyy])
    -- `y` 是劈开盘的端点
    have hyterm : ∃ k, (JD.D.splitEnd j p hp).t k = y := by
      rcases PDisc.splitProj_eq_t_iff.1 hyt with rfl | rfl
      · exact ⟨j.succ, by rw [PDisc.splitEnd_t, PDisc.splitT_succ]⟩
      · exact ⟨Fin.castSucc j, by rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]⟩
    obtain ⟨k, rfl⟩ := hyterm
    rcases wp_term_mem L c.1 k hy with rfl | rfl
    · left; show _ = _; rw [PDisc.splitEnd_t, PDisc.splitT_proj]
    · right; show _ = _; rw [PDisc.splitEnd_t, PDisc.splitT_proj]
  cover u hu := by
    obtain ⟨i, hi⟩ := JD.wp_cover_inner hp L hcov hu
    have hnf : Q.π i ≠ i := by
      intro hfix
      have hP := L.isPath i
      rw [hfix] at hP
      have hs := wl_single hP.1.2.2.1 hP.2.1 hP.2.2
      rw [hs] at hi
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hi
      rw [PDisc.splitEnd_t, PDisc.splitT_proj] at hi
      exact JD.wl_inner_not_term hu _ hi.symm
    rcases lt_or_gt_of_ne hnf with h | h
    · refine ⟨⟨Q.π i, ?_⟩, ?_⟩
      · rw [Q.invol]; exact h
      · show u ∈ (L.path (Q.π i)).map _
        rw [L.symm, List.map_reverse, List.mem_reverse]; exact hi
    · exact ⟨⟨i, h⟩, hi⟩
  slot cb := if cb.2 then sl (Q.π cb.1.1) else sl cb.1.1
  slot_vert cb := by
    rcases cb with ⟨c, b⟩
    cases b
    · exact hsv _ (ne_of_gt c.2)
    · exact hsv _ (by rw [Q.invol]; exact ne_of_lt c.2)
  slot_inj := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ h
    have hc := c.2
    have hc' := c'.2
    have nf1 : Q.π c.1 ≠ c.1 := ne_of_gt hc
    have nf2 : Q.π c'.1 ≠ c'.1 := ne_of_gt hc'
    have nf3 : Q.π (Q.π c.1) ≠ Q.π c.1 := by rw [Q.invol]; exact ne_of_lt hc
    have nf4 : Q.π (Q.π c'.1) ≠ Q.π c'.1 := by rw [Q.invol]; exact ne_of_lt hc'
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
    · rw [Subtype.ext (hinj _ _ nf1 nf2 h)]
    · have e := hinj _ _ nf1 nf4 h
      rw [e, Q.invol] at hc
      exact absurd (lt_trans hc hc') (lt_irrefl _)
    · have e := hinj _ _ nf3 nf2 h
      rw [← e, Q.invol] at hc'
      exact absurd (lt_trans hc hc') (lt_irrefl _)
    · have e := hinj _ _ nf3 nf4 h
      have e' : c.1 = c'.1 := by rw [← Q.invol c.1, e, Q.invol]
      rw [Subtype.ext e']
  slot_range o := by
    constructor
    · rintro ⟨⟨c, b⟩, h⟩
      refine (hrange o).1 ?_
      cases b
      · exact ⟨c.1, ne_of_gt c.2, h⟩
      · exact ⟨Q.π c.1, by rw [Q.invol]; exact ne_of_lt c.2, h⟩
    · intro ho
      obtain ⟨i, hnf, hio⟩ := (hrange o).2 ho
      rcases lt_or_gt_of_ne hnf with h | h
      · refine ⟨(⟨Q.π i, by rw [Q.invol]; exact h⟩, true), ?_⟩
        show sl (Q.π (Q.π i)) = o
        rw [Q.invol]; exact hio
      · exact ⟨(⟨i, h⟩, false), hio⟩
  ends c := hends c.1 c.2

/-! ## 端点值 -/

omit [Fintype V0] [DecidableEq V0] in
lemma wl_t_p {k : Fin JD.Sh.nT} {d : ℕ} (hd : d < JD.Sh.h) (hk : k.val = JD.Sh.bN + d) :
    JD.D.t k = JR.p (JR.r₁ + d) := by
  have e : k = ⟨JD.Sh.bN + d, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := Fin.ext hk
  rw [e]; exact JD.wc_t_p hd

omit [Fintype V0] [DecidableEq V0] in
lemma wl_t_q {k : Fin JD.Sh.nT} {d : ℕ} (hd : d < JD.Sh.h) (hk : k.val = JD.Sh.nT - 1 - d) :
    JD.D.t k = JR.q (JR.r₁ + d) := by
  have e : k = ⟨JD.Sh.nT - 1 - d, by have := JD.Sh.hh; have := JD.Sh.wc_nT; omega⟩ := Fin.ext hk
  rw [e]; exact JD.wc_t_q hd

end RowGraph.JDisc

/-! ## 正盘 -/

namespace RowGraph.JDisc

variable {Fr : CoverFrame Rg G}

/-- **正盘的 `DLinks`**：`x = P = p_a` 的格位自配，劈开的第二份在 `y = Q`。 -/
theorem dlinks_plus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR)
    (hp0 : JR.p (Rg.row Pm) = Rg.next Pm) (hpt : JR.p (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (aP : Fin JR.h) (Lp : DLinks Fr JR (aP, false) (Rg.next Qm)),
      JR.r₁ + (aP : ℤ) = Rg.row Pm ∧
      (∀ i < Rg.k - 1, ∃ c, CEnds Lp.st Lp.en c (JR.p (Rg.row Pm + i + 1))
        (JR.q (Rg.row Pm + i))) ∧
      (∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
        ∃ c, CEnds Lp.st Lp.en c (JR.p r) (JR.q r)) := by
  obtain ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L, -, hπ, hfix, hcov⟩ :=
    JD.witness_plus hRP hG hp0 hpt hr1 hr2
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : 2 ≤ Rg.k := Rg.hk2
  have hbak : b - a = Rg.k - 1 := by omega
  have hh := JD.h_eq
  have hnT := JD.Sh.wc_nT
  have hbN := JD.Sh.bN_le
  have htN := JD.Sh.tN_le
  set bN := JD.Sh.bN with hbNdef
  set tN := JD.Sh.tN with htNdef
  set H := JD.Sh.h with hHdef
  set j : Fin JD.Sh.nT := ⟨bN + b, by omega⟩ with hjdef
  -- 源、汇的位置
  set σ : ℕ → ℕ := fun k => if k < a then bN + k else bN + k + 1 with hσdef
  set τ : ℕ → ℕ := fun m => bN + H + tN + 1 + m with hτdef
  have hσN : ∀ k, k < H → σ k < JD.Sh.nT + 1 := fun k hk => by
    simp only [hσdef]; split_ifs <;> omega
  have hτN : ∀ m, m < H → τ m < JD.Sh.nT + 1 := fun m hm => by simp only [hτdef]; omega
  have hπσ : ∀ k (hk : k < H), (Q.π ⟨σ k, hσN k hk⟩).val = τ (H - 1 - k) := by
    intro k hk
    have := hπ k hk
    simp only [hσdef, hτdef] at this ⊢
    exact this
  have hπτ : ∀ m (hm : m < H), (Q.π ⟨τ m, hτN m hm⟩).val = σ (H - 1 - m) := by
    intro m hm
    have e := hπσ (H - 1 - m) (by omega)
    rw [show H - 1 - (H - 1 - m) = m by omega] at e
    have e2 : Q.π ⟨σ (H - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2, Q.invol]
  -- 新下标的原下标
  have hidx : ∀ i : Fin (JD.Sh.nT + 1), (PDisc.splitIdx j i).val =
      if i.val ≤ bN + b then i.val else i.val - 1 := fun i => FiveW.wm_idx j i
  -- 每个源 / 汇是哪个原端点
  have hst_src : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (if k < a then k else if k < b then k + 1 else k : ℕ)) := by
    intro k hk
    have hi := hidx ⟨σ k, hσN k hk⟩
    simp only [hσdef] at hi
    by_cases h1 : k < a
    · rw [if_pos h1]
      exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_pos h1]; split_ifs <;> omega)
    · rw [if_neg h1]
      by_cases h2 : k < b
      · rw [if_pos h2]
        exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_neg h1]; split_ifs <;> omega)
      · rw [if_neg h2]
        exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_neg h1]; split_ifs <;> omega)
  have hst_snk : ∀ m (hm : m < H), JD.D.t (PDisc.splitIdx j ⟨τ m, hτN m hm⟩) =
      JR.q (JR.r₁ + (H - 1 - m : ℕ)) := by
    intro m hm
    have hi := hidx ⟨τ m, hτN m hm⟩
    exact JD.wl_t_q (by omega) (by rw [hi]; simp only [hτdef]; split_ifs <;> omega)
  -- 源的行号
  set ρ : ℕ → ℕ := fun k => if k < a then k else if k < b then k + 1 else k with hρdef
  have hρH : ∀ k, k < H → ρ k < JR.h := fun k hk => by simp only [hρdef]; split_ifs <;> omega
  have hst_src' : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (ρ k : ℕ)) := fun k hk => hst_src k hk
  -- 非自配的下标
  have hσlt : ∀ k m, k < H → m < H → σ k < τ m := fun k m hk hm => by
    simp only [hσdef, hτdef]; split_ifs <;> omega
  have hnfσ : ∀ k (hk : k < H), Q.π ⟨σ k, hσN k hk⟩ ≠ ⟨σ k, hσN k hk⟩ := by
    intro k hk e
    have h1 := hπσ k hk
    rw [e] at h1
    simp only at h1
    have := hσlt k (H - 1 - k) hk (by omega)
    omega
  have hnfτ : ∀ m (hm : m < H), Q.π ⟨τ m, hτN m hm⟩ ≠ ⟨τ m, hτN m hm⟩ := by
    intro m hm e
    have h1 := hπτ m hm
    rw [e] at h1
    simp only at h1
    have := hσlt (H - 1 - m) m (by omega) hm
    omega
  have hregion : ∀ i : Fin (JD.Sh.nT + 1), Q.π i ≠ i →
      (∃ k, ∃ hk : k < H, i = ⟨σ k, hσN k hk⟩) ∨ (∃ m, ∃ hm : m < H, i = ⟨τ m, hτN m hm⟩) := by
    intro i hnf
    have hiN := i.isLt
    have hnot : ¬ (i.val < bN ∨ i.val = bN + a ∨
        (bN + H + 1 ≤ i.val ∧ i.val < bN + H + 1 + tN)) := fun h => hnf (hfix i h)
    by_cases hlo : i.val ≤ bN + H
    · left
      refine ⟨if i.val < bN + a then i.val - bN else i.val - bN - 1, ?_, Fin.ext ?_⟩
      · split_ifs <;> omega
      · simp only [hσdef]; split_ifs <;> omega
    · right
      refine ⟨i.val - (bN + H + tN + 1), by omega, Fin.ext ?_⟩
      simp only [hτdef]; omega
  -- 格位
  have hJh : 0 < JR.h := by have := JR.hh; omega
  let fh : ℕ → Fin JR.h := fun d => ⟨d % JR.h, Nat.mod_lt _ hJh⟩
  have hfh : ∀ d, d < JR.h → (fh d).val = d := fun d hd => Nat.mod_eq_of_lt hd
  let slN : ℕ → Option (ℕ × Bool) := fun i =>
    if bN ≤ i ∧ i ≤ bN + b then some (i - bN, false)
    else if i = bN + b + 1 then none
    else if bN + b + 2 ≤ i ∧ i ≤ bN + H then some (i - bN - 1, false)
    else if bN + H + tN + 1 ≤ i then some (JD.Sh.nT - i, true)
    else none
  let sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool) := fun i =>
    (slN i.val).map fun x => (fh x.1, x.2)
  have hslNσ : ∀ k, k < H → slN (σ k) = if k = b then none else some (ρ k, false) := by
    intro k hk
    simp only [slN, hσdef, hρdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslNτ : ∀ m, m < H → slN (τ m) = some (H - 1 - m, true) := by
    intro m hm
    simp only [slN, hτdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslσ : ∀ k (hk : k < H), sl ⟨σ k, hσN k hk⟩ =
      if k = b then none else some (fh (ρ k), false) := by
    intro k hk
    show (slN (σ k)).map _ = _
    rw [hslNσ k hk]
    split_ifs <;> rfl
  have hslτ : ∀ m (hm : m < H), sl ⟨τ m, hτN m hm⟩ = some (fh (H - 1 - m), true) := by
    intro m hm
    show (slN (τ m)).map _ = _
    rw [hslNτ m hm]; rfl
  have hQ : Q.π (Fin.castSucc j) ≠ j.succ := by
    have e : Fin.castSucc j = ⟨σ (b - 1), hσN _ (by omega)⟩ := Fin.ext (by
      simp only [hσdef, Fin.coe_castSucc, hjdef]; split_ifs <;> omega)
    intro h'
    have := congrArg Fin.val h'
    rw [e, hπσ _ (by omega)] at this
    simp only [hτdef, Fin.val_succ, hjdef] at this
    omega
  have hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR (Rg.next Qm) (sl i) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src' k hk, hslσ k hk]
      split_ifs with hkb
      · show _ = Rg.next Qm
        rw [show JR.r₁ + ((ρ k : ℕ) : ℤ) = Rg.row Qm by simp only [hρdef]; split_ifs <;> omega]
        exact hpt
      · show _ = JR.p (JR.r₁ + ((fh (ρ k)).val : ℤ))
        rw [hfh _ (hρH k hk)]
    · rw [hst_snk m hm, hslτ m hm]
      show _ = JR.q (JR.r₁ + ((fh (H - 1 - m)).val : ℤ))
      rw [hfh _ (by omega)]
  have hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src' k hk]
      have := hρH k hk
      exact JR.seg_p (by omega) (by omega)
    · rw [hst_snk m hm]
      exact JR.seg_q (by omega) (by omega)
  have hρinj : ∀ k k', k < H → k' < H → k ≠ b → k' ≠ b → ρ k = ρ k' → k = k' := by
    intro k k' hk hk' hkb hkb' e
    simp only [hρdef] at e
    split_ifs at e <;> omega
  have hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i' := by
    intro i i' hnf hnf' e
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases hregion i' hnf' with ⟨k', hk', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [hslσ k hk, hslσ k' hk'] at e
      have hkk : k = k' := by
        by_cases h1 : k = b <;> by_cases h2 : k' = b
        · rw [h1, h2]
        · rw [if_pos h1, if_neg h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_pos h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_neg h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH k hk), hfh _ (hρH k' hk')] at e'
          exact hρinj k k' hk hk' h1 h2 e'
      subst hkk; rfl
    · rw [hslσ k hk, hslτ m' hm'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslσ k' hk'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslτ m' hm'] at e
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
      have e' := congrArg Fin.val e
      rw [hfh _ (by omega), hfh _ (by omega)] at e'
      have : m = m' := by omega
      subst this; rfl
  have haH : a < JR.h := by omega
  have hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some (⟨a, haH⟩, false) := by
    intro o
    constructor
    · rintro ⟨i, hnf, rfl⟩
      rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
      · rw [hslσ k hk]
        split_ifs with hkb
        · simp
        · intro e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH k hk)] at e'
          simp only [hρdef] at e'
          split_ifs at e' <;> omega
      · rw [hslτ m hm]; simp
    · intro ho
      rcases o with _ | ⟨⟨d, hd⟩, bb⟩
      · exact ⟨_, hnfσ b (by omega), by rw [hslσ b (by omega), if_pos rfl]⟩
      · cases bb
        · have hda : d ≠ a := fun e => ho (by subst e; rfl)
          set k := if d < a then d else if d ≤ b then d - 1 else d with hkdef
          have hk : k < H := by simp only [hkdef]; split_ifs <;> omega
          refine ⟨_, hnfσ k hk, ?_⟩
          rw [hslσ k hk]
          have hkb : k ≠ b := by simp only [hkdef]; split_ifs <;> omega
          rw [if_neg hkb]
          congr 2
          apply Fin.ext
          rw [hfh _ (hρH k hk)]
          simp only [hρdef, hkdef]
          split_ifs <;> omega
        · refine ⟨_, hnfτ (H - 1 - d) (by omega), ?_⟩
          rw [hslτ _ (by omega)]
          congr 2
          apply Fin.ext
          rw [hfh _ (by omega)]
          simp only
          omega
  have hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val) := by
    intro i hlt
    rcases hregion i (ne_of_gt hlt) with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨⟨ρ k, hρH k hk⟩, ⟨k, by omega⟩, Or.inl ⟨hst_src' k hk, ?_⟩, ?_⟩
      · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
        have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
        rw [e, hst_snk _ (by omega)]
        congr 2
        push_cast
        omega
      · simp only [Fin.mk.injEq, hρdef]
        split_ifs <;> omega
    · exfalso
      have := congrArg Fin.val (show Q.π ⟨τ m, hτN m hm⟩ = Q.π ⟨τ m, hτN m hm⟩ from rfl)
      have h1 := hπτ m hm
      have h2 := hσlt (H - 1 - m) m (by omega) hm
      simp only [Fin.lt_def] at hlt
      omega
  set Lp := JD.mkLinks hp L hQ hcov sl hsv hseg hinj hrange hends with hLp
  refine ⟨⟨a, haH⟩, Lp, by simp only; omega, fun i hi => ?_, fun r hr1' hr2' hro => ?_⟩
  · have hk : a + i < H := by omega
    refine ⟨⟨⟨σ (a + i), hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ (a + i), hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ (a + i), hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · show JD.D.t (PDisc.splitIdx j ⟨σ (a + i), hσN _ hk⟩) = _
      rw [hst_src' _ hk]
      congr 1
      simp only [hρdef]
      split_ifs <;> push_cast <;> omega
    · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ (a + i), hσN _ hk⟩)) = _
      have e : Q.π ⟨σ (a + i), hσN _ hk⟩ = ⟨τ (H - 1 - (a + i)), hτN _ (by omega)⟩ :=
        Fin.ext (hπσ _ hk)
      rw [e, hst_snk _ (by omega)]
      congr 1
      push_cast
      omega
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = r - JR.r₁ := ⟨(r - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hdk : d < H := by omega
    have hdab : d < a ∨ b < d := by omega
    refine ⟨⟨⟨σ d, hσN _ hdk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ d, hσN _ hdk⟩ : Fin _).val < (Q.π ⟨σ d, hσN _ hdk⟩).val
      rw [hπσ _ hdk]; exact hσlt _ _ hdk (by omega)
    · show JD.D.t (PDisc.splitIdx j ⟨σ d, hσN _ hdk⟩) = _
      rw [hst_src' _ hdk]
      congr 1
      simp only [hρdef]
      split_ifs <;> omega
    · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ d, hσN _ hdk⟩)) = _
      have e : Q.π ⟨σ d, hσN _ hdk⟩ = ⟨τ (H - 1 - d), hτN _ (by omega)⟩ := Fin.ext (hπσ _ hdk)
      rw [e, hst_snk _ (by omega)]
      congr 1
      push_cast
      omega

/-- **负盘的 `DLinks`**：`y = Q = q_b` 的格位自配，劈开的第二份在 `x = P`。 -/
theorem dlinks_minus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR)
    (hq0 : JR.q (Rg.row Pm) = Rg.next Pm) (hqt : JR.q (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (bM : Fin JR.h) (Lm : DLinks Fr JR (bM, true) (Rg.next Pm)),
      JR.r₁ + (bM : ℤ) = Rg.row Qm ∧
      (∀ i < Rg.k - 1, ∃ c, CEnds Lm.st Lm.en c (JR.p (Rg.row Pm + i + 1))
        (JR.q (Rg.row Pm + i))) ∧
      (∃ c, CEnds Lm.st Lm.en c (JR.p (Rg.row Pm)) (JR.q (Rg.row Pm))) ∧
      (∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
        ∃ c, CEnds Lm.st Lm.en c (JR.p r) (JR.q r)) := by
  obtain ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L, -, hπ, hfix, hcov⟩ :=
    JD.witness_minus hRP hG hq0 hqt hr1 hr2
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : 2 ≤ Rg.k := Rg.hk2
  have hbak : b - a = Rg.k - 1 := by omega
  have hh := JD.h_eq
  have hnT := JD.Sh.wc_nT
  have hbN := JD.Sh.bN_le
  have htN := JD.Sh.tN_le
  set bN := JD.Sh.bN with hbNdef
  set tN := JD.Sh.tN with htNdef
  set H := JD.Sh.h with hHdef
  set w₀ := bN + H + tN with hw₀
  set j : Fin JD.Sh.nT := ⟨w₀ + (H - 1 - a), by omega⟩ with hjdef
  set σ : ℕ → ℕ := fun k => bN + k with hσdef
  set τ : ℕ → ℕ := fun m => if m < H - 1 - b then w₀ + m else w₀ + m + 1 with hτdef
  have hσN : ∀ k, k < H → σ k < JD.Sh.nT + 1 := fun k hk => by simp only [hσdef]; omega
  have hτN : ∀ m, m < H → τ m < JD.Sh.nT + 1 := fun m hm => by
    simp only [hτdef]; split_ifs <;> omega
  have hπσ : ∀ k (hk : k < H), (Q.π ⟨σ k, hσN k hk⟩).val = τ (H - 1 - k) := by
    intro k hk
    have := hπ k hk
    simp only [hσdef, hτdef] at this ⊢
    exact this
  have hπτ : ∀ m (hm : m < H), (Q.π ⟨τ m, hτN m hm⟩).val = σ (H - 1 - m) := by
    intro m hm
    have e := hπσ (H - 1 - m) (by omega)
    rw [show H - 1 - (H - 1 - m) = m by omega] at e
    have e2 : Q.π ⟨σ (H - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2, Q.invol]
  have hidx : ∀ i : Fin (JD.Sh.nT + 1), (PDisc.splitIdx j i).val =
      if i.val ≤ w₀ + (H - 1 - a) then i.val else i.val - 1 := fun i => FiveW.wm_idx j i
  -- 汇（`q`）的行号
  set ρ : ℕ → ℕ := fun m => if m < H - 1 - b then H - 1 - m
    else if m + 1 ≤ H - 1 - a then H - 2 - m else if m = H - 1 - a then a else H - 1 - m
    with hρdef
  have hρH : ∀ m, m < H → ρ m < JR.h := fun m hm => by simp only [hρdef]; split_ifs <;> omega
  have hst_src : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (k : ℕ)) := by
    intro k hk
    have hi := hidx ⟨σ k, hσN k hk⟩
    exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef]; split_ifs <;> omega)
  have hst_snk : ∀ m (hm : m < H), JD.D.t (PDisc.splitIdx j ⟨τ m, hτN m hm⟩) =
      JR.q (JR.r₁ + (ρ m : ℕ)) := by
    intro m hm
    have hi := hidx ⟨τ m, hτN m hm⟩
    exact JD.wl_t_q (by have := hρH m hm; omega)
      (by rw [hi]; simp only [hτdef, hρdef]; split_ifs <;> omega)
  have hσlt : ∀ k m, k < H → m < H → σ k < τ m := fun k m hk hm => by
    simp only [hσdef, hτdef]; split_ifs <;> omega
  have hnfσ : ∀ k (hk : k < H), Q.π ⟨σ k, hσN k hk⟩ ≠ ⟨σ k, hσN k hk⟩ := by
    intro k hk e
    have h1 := hπσ k hk
    rw [e] at h1
    simp only at h1
    have := hσlt k (H - 1 - k) hk (by omega)
    omega
  have hnfτ : ∀ m (hm : m < H), Q.π ⟨τ m, hτN m hm⟩ ≠ ⟨τ m, hτN m hm⟩ := by
    intro m hm e
    have h1 := hπτ m hm
    rw [e] at h1
    simp only at h1
    have := hσlt (H - 1 - m) m (by omega) hm
    omega
  have hregion : ∀ i : Fin (JD.Sh.nT + 1), Q.π i ≠ i →
      (∃ k, ∃ hk : k < H, i = ⟨σ k, hσN k hk⟩) ∨ (∃ m, ∃ hm : m < H, i = ⟨τ m, hτN m hm⟩) := by
    intro i hnf
    have hiN := i.isLt
    have hnot : ¬ (i.val < bN ∨ (bN + H ≤ i.val ∧ i.val < bN + H + tN) ∨
        i.val = w₀ + (H - 1 - b)) := fun h => hnf (hfix i h)
    by_cases hlo : i.val < bN + H
    · left
      exact ⟨i.val - bN, by omega, Fin.ext (by simp only [hσdef]; omega)⟩
    · right
      refine ⟨if i.val < w₀ + (H - 1 - b) then i.val - w₀ else i.val - w₀ - 1, ?_, Fin.ext ?_⟩
      · split_ifs <;> omega
      · simp only [hτdef]; split_ifs <;> omega
  -- 格位
  have hJh : 0 < JR.h := by have := JR.hh; omega
  let fh : ℕ → Fin JR.h := fun d => ⟨d % JR.h, Nat.mod_lt _ hJh⟩
  have hfh : ∀ d, d < JR.h → (fh d).val = d := fun d hd => Nat.mod_eq_of_lt hd
  let slN : ℕ → Option (ℕ × Bool) := fun i =>
    if bN ≤ i ∧ i < bN + H then some (i - bN, false)
    else if w₀ ≤ i ∧ i < w₀ + (H - 1 - b) then some (H - 1 - (i - w₀), true)
    else if w₀ + (H - 1 - b) < i ∧ i ≤ w₀ + (H - 1 - a) then some (H - 1 - (i - w₀), true)
    else if i = w₀ + (H - 1 - a) + 1 then none
    else if w₀ + (H - 1 - a) + 1 < i then some (H - (i - w₀), true)
    else none
  let sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool) := fun i =>
    (slN i.val).map fun x => (fh x.1, x.2)
  have hslNσ : ∀ k, k < H → slN (σ k) = some (k, false) := by
    intro k hk
    simp only [slN, hσdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslNτ : ∀ m, m < H → slN (τ m) = if m = H - 1 - a then none else some (ρ m, true) := by
    intro m hm
    simp only [slN, hτdef, hρdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslσ : ∀ k (hk : k < H), sl ⟨σ k, hσN k hk⟩ = some (fh k, false) := by
    intro k hk
    show (slN (σ k)).map _ = _
    rw [hslNσ k hk]; rfl
  have hslτ : ∀ m (hm : m < H), sl ⟨τ m, hτN m hm⟩ =
      if m = H - 1 - a then none else some (fh (ρ m), true) := by
    intro m hm
    show (slN (τ m)).map _ = _
    rw [hslNτ m hm]
    split_ifs <;> rfl
  have hQ : Q.π (Fin.castSucc j) ≠ j.succ := by
    have e : Fin.castSucc j = ⟨τ (H - 2 - a), hτN _ (by omega)⟩ := Fin.ext (by
      simp only [hτdef, Fin.coe_castSucc, hjdef]; split_ifs <;> omega)
    intro h'
    have := congrArg Fin.val h'
    rw [e, hπτ _ (by omega)] at this
    simp only [hσdef, Fin.val_succ, hjdef] at this
    omega
  have hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR (Rg.next Pm) (sl i) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src k hk, hslσ k hk]
      show _ = JR.p (JR.r₁ + ((fh k).val : ℤ))
      rw [hfh _ (by omega)]
    · rw [hst_snk m hm, hslτ m hm]
      split_ifs with hma
      · show _ = Rg.next Pm
        rw [show JR.r₁ + ((ρ m : ℕ) : ℤ) = Rg.row Pm by simp only [hρdef]; split_ifs <;> omega]
        exact hq0
      · show _ = JR.q (JR.r₁ + ((fh (ρ m)).val : ℤ))
        rw [hfh _ (hρH m hm)]
  have hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src k hk]
      exact JR.seg_p (by omega) (by omega)
    · rw [hst_snk m hm]
      have := hρH m hm
      exact JR.seg_q (by omega) (by omega)
  have hρinj : ∀ m m', m < H → m' < H → m ≠ H - 1 - a → m' ≠ H - 1 - a → ρ m = ρ m' →
      m = m' := by
    intro m m' hm hm' h1 h2 e
    simp only [hρdef] at e
    split_ifs at e <;> omega
  have hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i' := by
    intro i i' hnf hnf' e
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases hregion i' hnf' with ⟨k', hk', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [hslσ k hk, hslσ k' hk'] at e
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
      have e' := congrArg Fin.val e
      rw [hfh _ (by omega), hfh _ (by omega)] at e'
      subst e'; rfl
    · rw [hslσ k hk, hslτ m' hm'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslσ k' hk'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslτ m' hm'] at e
      have hmm : m = m' := by
        by_cases h1 : m = H - 1 - a <;> by_cases h2 : m' = H - 1 - a
        · rw [h1, h2]
        · rw [if_pos h1, if_neg h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_pos h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_neg h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH m hm), hfh _ (hρH m' hm')] at e'
          exact hρinj m m' hm hm' h1 h2 e'
      subst hmm; rfl
  have hbH : b < JR.h := by omega
  have hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some (⟨b, hbH⟩, true) := by
    intro o
    constructor
    · rintro ⟨i, hnf, rfl⟩
      rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
      · rw [hslσ k hk]; simp
      · rw [hslτ m hm]
        split_ifs with hma
        · simp
        · intro e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH m hm)] at e'
          simp only [hρdef] at e'
          split_ifs at e' <;> omega
    · intro ho
      rcases o with _ | ⟨⟨d, hd⟩, bb⟩
      · exact ⟨_, hnfτ (H - 1 - a) (by omega), by rw [hslτ _ (by omega), if_pos rfl]⟩
      · cases bb
        · refine ⟨_, hnfσ d (by omega), ?_⟩
          rw [hslσ d (by omega)]
          congr 2
          apply Fin.ext
          rw [hfh _ (by omega)]
        · have hdb : d ≠ b := fun e => ho (by subst e; rfl)
          set m := if b < d then H - 1 - d else if a ≤ d then H - 2 - d else H - 1 - d with hmdef
          have hm : m < H := by simp only [hmdef]; split_ifs <;> omega
          have hma : m ≠ H - 1 - a := by simp only [hmdef]; split_ifs <;> omega
          refine ⟨_, hnfτ m hm, ?_⟩
          rw [hslτ m hm, if_neg hma]
          congr 2
          apply Fin.ext
          rw [hfh _ (hρH m hm)]
          simp only [hρdef, hmdef]
          split_ifs <;> omega
  have hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val) := by
    intro i hlt
    rcases hregion i (ne_of_gt hlt) with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨⟨k, by omega⟩, ⟨ρ (H - 1 - k), hρH _ (by omega)⟩,
        Or.inl ⟨hst_src k hk, ?_⟩, ?_⟩
      · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
        have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
        rw [e, hst_snk _ (by omega)]
      · simp only [Fin.mk.injEq, hρdef]
        split_ifs <;> omega
    · exfalso
      have h1 := hπτ m hm
      have h2 := hσlt (H - 1 - m) m (by omega) hm
      simp only [Fin.lt_def] at hlt
      omega
  set Lm := JD.mkLinks hp L hQ hcov sl hsv hseg hinj hrange hends with hLm
  have hpair : ∀ k (hk : k < H), Lm.en ⟨⟨σ k, hσN k hk⟩, by
      show (⟨σ k, hσN k hk⟩ : Fin _).val < (Q.π ⟨σ k, hσN k hk⟩).val
      rw [hπσ k hk]; exact hσlt _ _ hk (by omega)⟩ = JR.q (JR.r₁ + (ρ (H - 1 - k) : ℕ)) := by
    intro k hk
    show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
    have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
    rw [e, hst_snk _ (by omega)]
  have hpst : ∀ k (hk : k < H) h', Lm.st ⟨⟨σ k, hσN k hk⟩, h'⟩ = JR.p (JR.r₁ + (k : ℕ)) :=
    fun k hk _ => hst_src k hk
  refine ⟨⟨b, hbH⟩, Lm, by simp only; omega, fun i hi => ?_, ?_, fun r hr1' hr2' hro => ?_⟩
  · have hk : a + i + 1 < H := by omega
    refine ⟨⟨⟨σ (a + i + 1), hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ (a + i + 1), hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ (a + i + 1), hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · rw [hpst _ hk]; congr 1; push_cast; omega
    · rw [hpair _ hk]; congr 1; simp only [hρdef]; split_ifs <;> push_cast <;> omega
  · have hk : a < H := by omega
    refine ⟨⟨⟨σ a, hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ a, hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ a, hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · rw [hpst _ hk]; congr 1; omega
    · rw [hpair _ hk]; congr 1; simp only [hρdef]; split_ifs <;> omega
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = r - JR.r₁ :=
      ⟨(r - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hdk : d < H := by omega
    have hdab : d < a ∨ b < d := by omega
    refine ⟨⟨⟨σ d, hσN _ hdk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ d, hσN _ hdk⟩ : Fin _).val < (Q.π ⟨σ d, hσN _ hdk⟩).val
      rw [hπσ _ hdk]; exact hσlt _ _ hdk (by omega)
    · rw [hpst _ hdk]; congr 1; omega
    · rw [hpair _ hdk]; congr 1; simp only [hρdef]; split_ifs <;> omega

/-- `JR.r₁ + a = r` 时 `idxOf JR r = a`。 -/
lemma idxOf_of_add_eq {gs ge : Rg.X} {JR : Rg.JRows gs ge} {a : Fin JR.h} {r : ℤ}
    (h : JR.r₁ + (a : ℤ) = r) : GlueCover.idxOf JR r = a := by
  apply Fin.ext
  show (r - JR.r₁).toNat % JR.h = a.val
  rw [show r - JR.r₁ = (a.val : ℤ) by omega, Int.toNat_natCast, Nat.mod_eq_of_lt a.isLt]

end RowGraph.JDisc

end GNW.Five
