module

public import GNW.DiscL2Core

@[expose] public section

/-!
# 引理 2 的平面工具（一）

* `ExtData.ctrl_far`：加回一条路后，与新路隔开的旧段仍受控（PROOF.md 2.4「由保留的 a_{i-1}b_{i-1} 路与这次的接边隔开」）。
* `ExtData.attEdge_mem_oldSeg`：接边在旧图一端的点露在旧盘朝 `Q` 的段上（删去 `Q` 后面合并）。
* `OuterSpec.toOld_of_sep`：被一条连到 `t (m+1)` 的路隔开的路避开 `Q`、`Pd`，是旧盘中的路。
* `OuterSpec.tightPrefix`：从旧端点到 `t (m+1)` 的路，取到第一次碰旧盘朝 `Q` 一段为止的前缀。
* `OuterSpec.tight_end`：紧辅助路的终点在 `Q` 上。
* `noCommon`：引理 2 最后一条（直连见证与 Tutte 推出没有遗漏分支同时露在 `T`、`B` 上）。
-/

open Classical

namespace GNW

namespace GeoA

variable {V : Type*}

/-! ## 本文件用的辅助引理 -/

/-- 删去的点 `x`：一个进入它的 `Merged` 半边推出绕它的全部半边都是 `Merged`。 -/
lemma ga_merged_around (G : PGraph V) (SD : G.SubData) {u0 v0 x y : V} (h0 : G.adj u0 v0)
    (hx : x ∉ SD.W) (h : G.Merged SD u0 v0 y x) {z : V} (hz : G.adj x z) :
    G.Merged SD u0 v0 x z ∧ G.Merged SD u0 v0 z x := by
  have hyx : G.adj y x := G.merged_adj SD h0 h
  have hnK : ∀ w, ¬ SD.K x w := fun w hK => hx (SD.K_mem hK)
  have key : ∀ n, G.Merged SD u0 v0 ((G.rot x)^[n] y) x := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact PGraph.Merged.cross (PGraph.Merged.step ih) (hnK _)
  obtain ⟨n, hn⟩ := G.rot_orbit (G.adj_symm hyx) hz
  have hzx : G.Merged SD u0 v0 z x := by rw [← hn]; exact key n
  exact ⟨PGraph.Merged.cross hzx (fun hK => hnK z (SD.K_symm hK)), hzx⟩

section ext

variable {m : ℕ} (E : ExtData V m)

lemma ga_qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  show E.Q.getD k E.D.ω ∈ E.Q
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

lemma ga_qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ ga_qi_mem E hk)

lemma ga_qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold ExtData.qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl

lemma ga_qi_adj {k : ℕ} (hk : k + 1 < E.Q.length) : E.D.Γ.adj (E.qi k) (E.qi (k + 1)) := by
  show E.D.Γ.adj (E.Q.getD k E.D.ω) (E.Q.getD (k + 1) E.D.ω)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
  exact List.isChain_iff_getElem.mp E.hQ.1.2.1 k hk

lemma ga_rot_ω_tm1 :
    E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩) = E.D.t ⟨m, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  have hm := E.hm
  rw [← E.D.tN_of_lt hn (j := m - 1) (by omega), E.D.rot_tN hn,
    E.D.tN_of_lt hn (j := m - 1 + 1) (by omega)]
  congr 1
  apply Fin.ext
  show m - 1 + 1 = m
  omega

/-- 以半边 `(t (m-1), ω)` 为基：`Q` 上每点处的全部半边都是 `Merged`。 -/
lemma ga_merged_Q (k : ℕ) (hk : k < E.Q.length) {z : V} (hz : E.D.Γ.adj (E.qi k) z) :
    E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, by omega⟩) E.D.ω (E.qi k) z := by
  have hm1 : m - 1 < m + 2 := by omega
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, hm1⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hQW : ∀ j < E.Q.length, E.qi j ∉ (E.D.subData E.W E.W_sub).W := by
    intro j hj h
    rcases Finset.mem_insert.1 h with h | h
    · exact ga_qi_ne_ω E hj h
    · exact (Finset.mem_filter.1 h).2.2.1 (ga_qi_mem E hj)
  have hstart : E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, hm1⟩) E.D.ω
      E.D.ω (E.qi 0) := by
    have h := PGraph.Merged.step (PGraph.Merged.base (P := E.D.Γ) (D := E.D.subData E.W E.W_sub)
      (u0 := E.D.t ⟨m - 1, hm1⟩) (v0 := E.D.ω))
    rw [ga_rot_ω_tm1 E, ← ga_qi_zero E] at h
    exact h
  induction k generalizing z with
  | zero => exact (ga_merged_around _ _ h0 (hQW 0 hk) hstart hz).1
  | succ k ih =>
    have h1 := ih (by omega) (ga_qi_adj E hk)
    exact (ga_merged_around _ _ h0 (hQW _ hk) h1 hz).1

/-- 与 `Q` 相邻的旧图点在旧盘的最后一段上露出。 -/
lemma ga_mem_old_seg_of_adj {w : V} (hw : w ∈ E.Lset) {k : ℕ} (hk : k < E.Q.length)
    (hadj : E.D.Γ.adj (E.qi k) w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, by omega⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hwW : w ∈ E.W := Finset.mem_insert_of_mem hw
  have hwω : w ≠ E.D.ω := (Finset.mem_filter.1 hw).2.1
  have htW : E.D.t ⟨m - 1, by omega⟩ ∈ E.W := (E.t_mem_W _).2 (by show m - 1 < m; omega)
  refine ⟨hwω, ?_⟩
  show (E.D.Γ.restrict (E.D.subData E.W E.W_sub)).OnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω w
  exact E.D.Γ.merged_onFace (E.D.subData E.W E.W_sub) h0 ⟨h0, htW, E.ω_mem_W⟩
    PGraph.Merged.base (ga_merged_Q E k hk hadj) hwW
    (E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hwW hwω)
    (PGraph.reachIn_trans _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon htW)
      (PGraph.reachIn_symm _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hwW)))

end ext

/-- 表中第一个满足 `Pr` 的点。 -/
lemma ga_split_first {Pr : V → Prop} : ∀ (l : List V), (∃ z ∈ l, Pr z) →
    ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ Pr z ∧ ∀ v ∈ l₁, ¬ Pr v
  | [], ⟨_, hz, _⟩ => absurd hz (by simp)
  | c :: t, ⟨z, hz, hPz⟩ => by
    by_cases hc : Pr c
    · exact ⟨[], c, t, rfl, hc, by simp⟩
    · have ht : ∃ z ∈ t, Pr z := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hPz hc
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l₁, z', l₂, he, hz', h1⟩ := ga_split_first t ht
      refine ⟨c :: l₁, z', l₂, by simp [he], hz', fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hc
      · exact h1 v hv

/-- 路上第一次由不满足 `Pr` 变为满足 `Pr` 的一条边。 -/
lemma ga_first {G : PGraph V} {Pr : V → Prop} {l : List V} {x y : V} (hl : G.IsPathFT l x y)
    (hx : ¬ Pr x) (hz : ∃ z ∈ l, Pr z) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ (∀ v ∈ l₁, ¬ Pr v) ∧ ¬ Pr a ∧ Pr b ∧ G.adj a b := by
  obtain ⟨l₁, b, l₂, he, hb, h1⟩ := ga_split_first l hz
  rcases List.eq_nil_or_concat l₁ with h | ⟨l₀, a, rfl⟩
  · subst h
    have : b = x := by
      have h2 := hl.2.1
      rw [he] at h2
      simpa using h2
    exact absurd (this ▸ hb) hx
  · have ha : ¬ Pr a := h1 a (by simp)
    have hab : G.adj a b := by
      have hc := hl.1.2.1
      rw [he] at hc
      exact List.isChain_pair.1 (hc.infix ⟨l₀, l₂, by simp⟩)
    exact ⟨l₀, a, b, l₂, by simp [he], fun v hv => h1 v (by simp [hv]), ha, hb, hab⟩

/-- 两端都选中、碰到分支 `C` 的路给出 `C` 的两个不同附着点。 -/
lemma ga_two_att (G : PGraph V) (S : Finset V) (u : V) {P : List V} {x y : V}
    (hP : G.IsPathFT P x y) (hx : x ∈ S) (hy : y ∈ S) (hmeet : ∃ z ∈ P, z ∈ G.comp S u) :
    ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ p ∈ G.att S u ∧ q ∈ G.att S u := by
  obtain ⟨l₁, p, z, l₂, hl, -, hp, hz, hpz⟩ :=
    ga_first (Pr := fun v => v ∈ G.comp S u) hP (G.not_mem_comp_of_mem hx) hmeet
  subst hl
  have hz' : z ∈ G.comp S u := hz
  have hpatt : p ∈ G.att S u := by
    rcases G.mem_comp_or_att_of_adj hz' (G.adj_symm hpz) with h | h
    · exact absurd h hp
    · exact h
  have hP2 : G.IsPathFT (z :: l₂) z y :=
    (show G.IsPathFT ([p] ++ z :: l₂) p y from hP.split.2).split.2
  obtain ⟨m₁, a, q, m₂, hm, -, ha, hq, haq⟩ :=
    ga_first (Pr := fun v => v ∉ G.comp S u) hP2 (fun h => h hz')
      ⟨y, hP2.last_mem, G.not_mem_comp_of_mem hy⟩
  have ha' : a ∈ G.comp S u := by
    by_contra h
    exact ha h
  have hqatt : q ∈ G.att S u := by
    rcases G.mem_comp_or_att_of_adj ha' haq with h | h
    · exact absurd h hq
    · exact h
  have hqz : q ∈ z :: l₂ := by rw [hm]; simp
  have hnd := hP.1.2.2.1
  have hpnot : p ∉ z :: l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨p, q, by simp, List.mem_append_right _ (List.mem_cons_of_mem _ hqz), ?_, hpatt, hqatt⟩
  rintro rfl
  exact hpnot hqz

end GeoA

open GeoA

namespace PDisc

variable {V : Type*}

/-- 加回叶路后，与新路的起点隔开的旧段（`c + 1 < m`）仍受控。 -/
theorem _root_.GNW.ExtData.ctrl_far {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')
    (L : E.D.Linkage π'.extendLast)
    (hsame : ∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i)
    (hnew : ∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q))
    (c : Fin m) (hc : (c : ℕ) + 1 < m) (hC : P'.Ctrl c)
    (hsep : ∀ x ∈ E.D.seg (Fin.castLE (by omega) c), x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨m, by omega⟩)) :
    L.Ctrl (Fin.castLE (by omega) c) := by
  have hm := E.hm
  -- 旧接线的点都在新接线中，且都在旧图中
  have hPL : ∀ x ∈ P'.sel, x ∈ L.sel := by
    intro x hx
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hx
    exact L.mem_sel.2 ⟨Fin.castLE (by omega) i, by rw [hsame]; exact hi⟩
  have hselL : ∀ x ∈ P'.sel, x ∈ E.Lset := fun x hx => E.peel_sel_Lset P' hx
  -- 新路
  have hN : E.D.Γ.IsPathFT (L.path ⟨m, by omega⟩) (E.D.t ⟨m, by omega⟩)
      (E.D.t ⟨m + 1, by omega⟩) := by
    have h := L.isPath ⟨m, by omega⟩
    rwa [Pairing.extendLast_m] at h
  have hNsym : L.path ⟨m + 1, by omega⟩ = (L.path ⟨m, by omega⟩).reverse := by
    have h := L.symm ⟨m, by omega⟩
    rwa [Pairing.extendLast_m] at h
  have hNsel : ∀ x ∈ L.path ⟨m, by omega⟩, x ∉ P'.sel := by
    intro x hxN hxs
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hxs
    have hi' := i.isLt
    have hi2 := (π'.π i).isLt
    have hne1 : (⟨m, by omega⟩ : Fin (m + 2)) ≠ Fin.castLE (by omega) i := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      omega
    have hne2 : (⟨m, by omega⟩ : Fin (m + 2)) ≠ π'.extendLast.π (Fin.castLE (by omega) i) := by
      rw [Pairing.extendLast_lt]
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      omega
    exact L.disj (Fin.castLE (by omega) i) ⟨m, by omega⟩ hne1 hne2 (by rw [hsame]; exact hi) hxN
  have hNR : ∀ x ∈ L.path ⟨m, by omega⟩,
      x ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    fun x hx => ⟨hN.mem_verts hx, fun h => L.avoid _ (h ▸ hx), hNsel x hx⟩
  have hQR : ∀ x ∈ E.Q, x ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    fun x hx => ⟨E.hQ.mem_verts hx, fun h => E.hQω (h ▸ hx),
      fun h => E.peel_Lset_not_Q (hselL x h) hx⟩
  have hreachN : ∀ x ∈ L.path ⟨m, by omega⟩,
      E.D.ReachOff {z | z ∈ P'.sel} (E.D.t ⟨m, by omega⟩) x :=
    fun x hx => PGraph.peel_reach_prefix hN hx hNR
  have hreachQ : ∀ x ∈ E.Q, E.D.ReachOff {z | z ∈ P'.sel} (E.D.t ⟨m, by omega⟩) x :=
    fun x hx => PGraph.peel_reach_prefix E.hQ hx hQR
  have hsubR : ∀ y ∈ E.D.Γ.verts \ L.S,
      y ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} := by
    intro y hy
    have hy' := Finset.mem_sdiff.1 hy
    exact ⟨hy'.1, fun h => hy'.2 (h ▸ L.ω_mem_S),
      fun h => hy'.2 (Finset.mem_insert_of_mem (hPL y h))⟩
  -- 主论证
  show E.D.Γ.Controls L.S (E.D.seg (Fin.castLE (by omega) c))
  rw [E.D.Γ.controls_iff]
  intro w hwseg hwS'
  have hwS : w ∉ L.S := (Finset.mem_sdiff.1 hwS').2
  have hwsel : w ∉ P'.sel := fun h => hwS (Finset.mem_insert_of_mem (hPL w h))
  have hsepw := hsep w hwseg hwsel
  have hnotQ : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → y ∉ E.Q := fun y hy hyQ =>
    hsepw (E.D.Γ.reachIn_trans hy (E.D.Γ.reachIn_symm (hreachQ y hyQ)))
  have hnotN : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → y ∉ L.path ⟨m, by omega⟩ :=
    fun y hy hyN => hsepw (E.D.Γ.reachIn_trans hy (E.D.Γ.reachIn_symm (hreachN y hyN)))
  have hcompR : ∀ z ∈ E.D.Γ.comp L.S w, E.D.ReachOff {z | z ∈ P'.sel} w z := by
    intro z hz
    exact E.D.Γ.reachIn_mono (fun y hy => hsubR y hy) (E.D.Γ.mem_comp.1 hz).2
  -- 附着点都在旧接线上
  have hattsel : ∀ p ∈ E.D.Γ.att L.S w, p ∈ P'.sel := by
    intro p hp
    have hpω : p ≠ E.D.ω := fun h => L.ω_not_mem_att w (h ▸ hp)
    obtain ⟨hpS, z, hz, hzp⟩ := E.D.Γ.mem_att.1 hp
    have hzR := hcompR z hz
    have hzR' := hsubR z (E.D.Γ.comp_subset _ _ hz)
    have hpsel : p ∈ L.sel := (L.mem_S.1 hpS).resolve_left hpω
    obtain ⟨j, hj⟩ := L.mem_sel.1 hpsel
    have hj' := j.isLt
    rcases (show (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1 by omega) with h | h | h
    · have e : j = Fin.castLE (by omega) (⟨j, h⟩ : Fin m) := Fin.ext rfl
      rw [e, hsame] at hj
      exact P'.mem_sel.2 ⟨_, hj⟩
    · exfalso
      rw [show j = ⟨m, by omega⟩ from Fin.ext h] at hj
      exact hnotN p (E.D.Γ.reachIn_trans hzR (E.D.Γ.reachIn_of_adj hzp hzR' (hNR p hj))) hj
    · exfalso
      rw [show j = ⟨m + 1, by omega⟩ from Fin.ext h, hNsym, List.mem_reverse] at hj
      exact hnotN p (E.D.Γ.reachIn_trans hzR (E.D.Γ.reachIn_of_adj hzp hzR' (hNR p hj))) hj
  -- 旧图点沿可达保持
  have hLinv : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → (w ∈ E.Lset ↔ y ∈ E.Lset) := by
    intro y hy
    unfold PDisc.ReachOff PGraph.ReachIn at hy
    induction hy with
    | refl => exact Iff.rfl
    | @tail b d hwb hbd ih =>
      have hwd := Relation.ReflTransGen.tail hwb hbd
      obtain ⟨hadj, ⟨-, hbω, -⟩, ⟨-, hdω, -⟩⟩ := hbd
      have hbQ : b ∉ E.Q := hnotQ b hwb
      have hdQ : d ∉ E.Q := hnotQ d hwd
      rw [ih]
      exact ⟨fun hb => E.peel_Lset_adj hb hadj hdω hdQ,
        fun hd => E.peel_Lset_adj hd (E.D.Γ.adj_symm hadj) hbω hbQ⟩
  by_cases hne : (E.D.Γ.att L.S w).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨-, z0, hz0, hz0p⟩ := E.D.Γ.mem_att.1 hp0
  have hz0ω : z0 ≠ E.D.ω := fun h => E.D.Γ.not_mem_of_mem_comp hz0 (h ▸ L.ω_mem_S)
  have hz0L : z0 ∈ E.Lset := E.peel_Lset_adj (hselL p0 (hattsel p0 hp0)) (E.D.Γ.adj_symm hz0p)
    hz0ω (hnotQ z0 (hcompR z0 hz0))
  have hwL : w ∈ E.Lset := (hLinv z0 (hcompR z0 hz0)).2 hz0L
  have hcompL : ∀ z ∈ E.D.Γ.comp L.S w, z ∈ E.Lset := fun z hz => (hLinv z (hcompR z hz)).1 hwL
  have holdv : ∀ z ∈ E.D.Γ.comp L.S w, z ∈ E.old.Γ.verts \ P'.S := by
    intro z hz
    have hzS := E.D.Γ.not_mem_of_mem_comp hz
    refine Finset.mem_sdiff.2 ⟨(show z ∈ E.W from Finset.mem_insert_of_mem (hcompL z hz)),
      fun h => hzS ?_⟩
    rcases P'.mem_S.1 h with h | h
    · rw [h]; exact L.ω_mem_S
    · exact Finset.mem_insert_of_mem (hPL z h)
  have holdr : ∀ z ∈ E.D.Γ.comp L.S w, E.old.Γ.ReachIn ↑(E.old.Γ.verts \ P'.S) w z := by
    intro z hz
    have h := E.D.Γ.reachIn_comp (E.D.Γ.mem_comp.1 hz).2
    have h1 := E.peel_old_inducedIn.reachIn_of h
      (fun y hy => (Finset.mem_sdiff.1 (holdv y hy)).1)
    exact E.old.Γ.reachIn_mono (fun y hy => holdv y hy) h1
  have hsub : E.D.Γ.att L.S w ⊆ E.old.Γ.att P'.S w := by
    intro p hp
    have hpsel := hattsel p hp
    obtain ⟨-, z, hz, hzp⟩ := E.D.Γ.mem_att.1 hp
    have hpW : p ∈ E.W := Finset.mem_insert_of_mem (hselL p hpsel)
    exact E.old.Γ.mem_att.2 ⟨P'.mem_S.2 (Or.inr hpsel), z,
      E.old.Γ.mem_comp.2 ⟨holdv z hz, holdr z hz⟩,
      ⟨hzp, (Finset.mem_sdiff.1 (holdv z hz)).1, hpW⟩⟩
  have hwold : w ∈ E.old.Γ.verts \ P'.S := holdv w (E.D.Γ.mem_comp_self hwS')
  have hwseg' : w ∈ E.old.seg c :=
    E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.peel_hcon
      (Finset.mem_insert_of_mem hwL) (Fin.castLE (by omega) c) hc hwseg
  calc (E.D.Γ.att L.S w).card ≤ (E.old.Γ.att P'.S w).card := Finset.card_le_card hsub
    _ ≤ 2 := hC w hwold ⟨w, E.old.Γ.mem_comp_self hwold, hwseg'⟩

/-- 接边在旧图一端的点露在旧盘朝 `Q` 的段上。 -/
theorem _root_.GNW.ExtData.attEdge_mem_oldSeg {m : ℕ} (E : ExtData V m) {k : ℕ} {w : V}
    (h : E.AttEdge k w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
  ga_mem_old_seg_of_adj E h.2.1 h.1 h.2.2

/-- 从旧端点 `t s` 出发、与一条从 `t a`（`s < a < m`）到 `t (m+1)` 的路不交的路，避开 `Q` 与 `Pd`，
点都在旧图中，是旧盘中的路。 -/
theorem OuterSpec.toOld_of_sep {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a s : Fin (m + 2)} (hsa : s < a) (ham : (a : ℕ) < m)
    {P R : List V} {y : V} (hP : D.Γ.IsPathFT P (D.t a) (D.t ⟨m + 1, by omega⟩)) (hPω : D.ω ∉ P)
    (hR : D.Γ.IsPathFT R (D.t s) y) (hRω : D.ω ∉ R) (hdisj : List.Disjoint P R) :
    (∀ x ∈ R, x ∉ E.Q ∧ x ∉ Pd ∧ x ∈ E.Lset) ∧ E.old.Γ.IsPathFT R (D.t s) y := by
  have hsa' : (s : ℕ) < a := hsa
  have hRP : ∀ x ∈ R, x ∉ P := fun x hx hxP => hdisj hxP hx
  -- `R` 避开 `Q`
  have hRQ : ∀ x ∈ R, x ∉ E.Q := by
    intro x hx hxQ
    have hr : D.ReachOff {z | z ∈ P} x (D.t s) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hR hx
        (fun z hz => ⟨hR.mem_verts hz, fun h => hRω (h ▸ hz), hRP z hz⟩))
    exact D.seg_separate (a := a) (c := ⟨m + 1, by omega⟩)
      (Fin.lt_def.2 (by show (a : ℕ) < m + 1; omega)) hP hPω
      (j := ⟨m, by omega⟩) (j' := s)
      ⟨Fin.le_def.2 (by show (a : ℕ) ≤ m; omega), Fin.lt_def.2 (by show m < m + 1; omega)⟩
      (Or.inr hsa) (hO.hQ x hxQ) (D.t_mem_seg s) (hRP x hx) (hRP _ hR.first_mem) hr
  -- `R` 避开 `Pd`
  have hRPd : ∀ x ∈ R, x ∉ Pd := by
    intro x hx hxPd
    obtain ⟨r, -, hr⟩ := hO.hroot x hxPd
    have hreach : D.ReachOff {z | z ∈ E.Q} x (D.t s) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hR hx
        (fun z hz => ⟨hR.mem_verts hz, fun h => hRω (h ▸ hz), hRQ z hz⟩))
    exact hO.hPdt s (hr _ hreach).1
  -- `R` 是去掉悬挂部分后的盘中的路
  have hRE : E.D.Γ.IsPathFT R (D.t s) y := by
    rw [hO.hΓ]
    refine ⟨(D.Γ.restrict_isPath_iff _).2 ⟨hR.1, fun x hx => ?_, fun u v huv => ?_⟩, hR.2.1,
      hR.2.2⟩
    · exact Finset.mem_sdiff.2 ⟨hR.mem_verts hx, hRPd x hx⟩
    · have hu : u ∈ R := huv.subset (by simp)
      have hv : v ∈ R := huv.subset (by simp)
      exact ⟨List.isChain_pair.1 (hR.1.2.1.infix huv),
        Finset.mem_sdiff.2 ⟨hR.mem_verts hu, hRPd u hu⟩,
        Finset.mem_sdiff.2 ⟨hR.mem_verts hv, hRPd v hv⟩⟩
  have hRω' : ∀ x ∈ R, x ≠ E.D.ω := by
    intro x hx h
    rw [hO.hω] at h
    exact hRω (h ▸ hx)
  -- 都在旧图中
  have hRL : ∀ x ∈ R, x ∈ E.Lset := by
    intro x hx
    refine E.peel_mem_Lset.2 ⟨hRE.mem_verts hx, hRω' x hx, hRQ x hx, s, by omega, ?_⟩
    rw [hO.ht]
    exact PGraph.peel_reach_prefix hRE hx (fun z hz => ⟨hRE.mem_verts hz, hRω' z hz, hRQ z hz⟩)
  refine ⟨fun x hx => ⟨hRQ x hx, hRPd x hx, hRL x hx⟩, ?_⟩
  exact E.peel_old_inducedIn.isPathFT_of hRE (fun z hz => Finset.mem_insert_of_mem (hRL z hz))

/-- 从旧端点 `t a` 到 `t (m+1)` 的路，取到第一次碰旧盘朝 `Q` 一段（第 `m - 1` 段）为止的前缀：
它是旧盘中的路，只在终点碰这一段。 -/
theorem OuterSpec.tightPrefix {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a : Fin (m + 2)} (ham : (a : ℕ) < m) {A : List V}
    (hA : D.Γ.IsPathFT A (D.t a) (D.t ⟨m + 1, by omega⟩)) (hAω : D.ω ∉ A) :
    ∃ A'' z'', A'' <+: A ∧ E.old.Γ.IsPathFT A'' (D.t a) z'' ∧
      z'' ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ ∧
      ∀ x ∈ A'', x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ → x = z'' := by
  have hEv : ∀ x, x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts \ Pd := by
    intro x; rw [hO.hΓ]; exact Iff.rfl
  have hEadj : ∀ x x', E.D.Γ.adj x x' ↔
      (D.Γ.adj x x' ∧ x ∈ D.Γ.verts \ Pd ∧ x' ∈ D.Γ.verts \ Pd) := by
    intro x x'; rw [hO.hΓ]; exact Iff.rfl
  have hED : E.D.Γ.InducedIn D.Γ := by
    rw [hO.hΓ]
    exact D.Γ.inducedIn_restrict _ (fun _ _ h hu hv => ⟨h, hu, hv⟩)
  have hInd : E.old.Γ.InducedIn D.Γ := E.peel_old_inducedIn.trans hED
  have htaL : D.t a ∈ E.Lset := by
    rw [← hO.ht]; exact E.peel_t_mem_Lset a ham
  have hlastL : D.t ⟨m + 1, by omega⟩ ∉ E.Lset := by
    intro h
    apply E.peel_Lset_not_Q h
    rw [← hO.ht]
    exact E.hQ.last_mem
  -- 第一个不在旧图中的点
  obtain ⟨l₁, p, q, l₂, hsplit, hl₁, hpL', hqL, hpq⟩ :=
    ga_first (Pr := fun v => v ∉ E.Lset) hA (fun h => h htaL)
      ⟨_, hA.last_mem, hlastL⟩
  have hpL : p ∈ E.Lset := by
    by_contra h
    exact hpL' h
  have hpPd : p ∈ D.Γ.verts \ Pd := (hEv p).1 (E.peel_Lset_verts hpL)
  have hqA : q ∈ A := by rw [hsplit]; simp
  have hqPd : q ∉ Pd := by
    intro hq
    obtain ⟨r, hrQ, hr⟩ := hO.hroot q hq
    rcases (hr q (D.Γ.reachIn_refl _ q)).2 p (D.Γ.adj_symm hpq) with h | h
    · exact (Finset.mem_sdiff.1 hpPd).2 h
    · exact E.peel_Lset_not_Q hpL (h ▸ hrQ)
  have hqω : q ≠ E.D.ω := by
    rw [hO.hω]; rintro rfl; exact hAω hqA
  have hqQ : q ∈ E.Q := by
    by_contra hqQ
    exact hqL (E.peel_Lset_adj hpL ((hEadj p q).2 ⟨hpq, hpPd,
      Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' hpq, hqPd⟩⟩) hqω hqQ)
  obtain ⟨kq, hkq, hkqe⟩ := List.mem_iff_getElem.1 hqQ
  have hqi : E.qi kq = q := by
    show E.Q.getD kq E.D.ω = q
    rw [List.getD_eq_getElem _ _ hkq]; exact hkqe
  have hpseg : p ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
    ga_mem_old_seg_of_adj E hpL hkq
      (by rw [hqi]; exact (hEadj q p).2 ⟨D.Γ.adj_symm hpq,
        Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' hpq, hqPd⟩, hpPd⟩)
  -- 到 `p` 为止的前缀在旧图中
  have hl₁L : ∀ v ∈ l₁ ++ [p], v ∈ E.Lset := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · by_contra h
      exact hl₁ v hv h
    · rw [List.mem_singleton.1 hv]; exact hpL
  have hA1 : D.Γ.IsPathFT (l₁ ++ [p]) (D.t a) p := by
    have h := hA
    rw [hsplit] at h
    exact h.split.1
  have hold1 : E.old.Γ.IsPathFT (l₁ ++ [p]) (D.t a) p :=
    hInd.isPathFT_of hA1 (fun v hv => Finset.mem_insert_of_mem (hl₁L v hv))
  -- 其中第一个露在旧盘第 `m - 1` 段上的点
  obtain ⟨n₁, z'', n₂, he, hz'', hn₁⟩ :=
    ga_split_first (Pr := fun v => v ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩) (l₁ ++ [p])
      ⟨p, by simp, hpseg⟩
  refine ⟨n₁ ++ [z''], z'', ?_, ?_, hz'', ?_⟩
  · have h1 : n₁ ++ [z''] <+: l₁ ++ [p] := ⟨n₂, by rw [he]; simp⟩
    have h2 : l₁ ++ [p] <+: A := ⟨q :: l₂, by rw [hsplit]; simp⟩
    exact h1.trans h2
  · rw [he] at hold1
    exact hold1.split.1
  · intro x hx hxs
    rcases List.mem_append.1 hx with hx | hx
    · exact absurd hxs (hn₁ x hx)
    · exact List.mem_singleton.1 hx

/-- 紧辅助路（从旧端点出发，只在终点 `z` 碰第 `m` 段）的终点在 `Q` 上。 -/
theorem OuterSpec.tight_end {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a : Fin (m + 2)} (ham : (a : ℕ) < m) {A : List V} {z : V}
    (hA : D.Γ.IsPathFT A (D.t a) z) (hAω : D.ω ∉ A) (hz : z ∈ D.seg ⟨m, by omega⟩)
    (htight : ∀ x ∈ A, x ∈ D.seg ⟨m, by omega⟩ → x = z) :
    ∃ iz, iz < E.Q.length ∧ E.qi iz = z := by
  have hzPd : z ∉ Pd := by
    intro hzPd
    have hzQ : z ∉ E.Q := (hO.hPd z hzPd).2.2
    have hAQ : ∀ x ∈ A, x ∉ E.Q := by
      intro x hx hxQ
      have e := htight x hx (hO.hQ x hxQ)
      rw [e] at hxQ
      exact hzQ hxQ
    obtain ⟨r, -, hr⟩ := hO.hroot z hzPd
    have hreach : D.ReachOff {w | w ∈ E.Q} z (D.t a) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hA hA.last_mem
        (fun w hw => ⟨hA.mem_verts hw, fun h => hAω (h ▸ hw), hAQ w hw⟩))
    exact hO.hPdt a (hr _ hreach).1
  have hzQ : z ∈ E.Q := (hO.hseg z hz).resolve_right hzPd
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hzQ
  refine ⟨k, hk, ?_⟩
  show E.Q.getD k E.D.ω = z
  rw [List.getD_eq_getElem _ _ hk]
  exact hkz

/-- **引理 2 的最后一条**：有直连见证时，Tutte 接线没有遗漏分支同时露在 `T`（第 `2k-1` 段）与
`B`（第 `k-1` 段）上。 -/
theorem noCommon {k : ℕ} (hk : 2 ≤ k) (D : PDisc V (2 * k)) (Ld : D.Linkage (Pairing.direct k))
    {π : Pairing (2 * k)} (L : D.Linkage π) (hT : L.IsTutte) :
    ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨2 * k - 1, by omega⟩) →
      (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨k - 1, by omega⟩) → False := by
  intro u hu ⟨w1, hw1, hs1⟩ ⟨w2, hw2, hs2⟩
  have hπ0 : (Pairing.direct k).π ⟨0, by omega⟩ = ⟨2 * k - 1, by omega⟩ :=
    Fin.ext (by show directNat k 0 = 2 * k - 1; unfold directNat; omega)
  have hπ1 : (Pairing.direct k).π ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ :=
    Fin.ext (by show directNat k (k - 1) = k; unfold directNat; omega)
  have hP1 : D.Γ.IsPathFT (Ld.path ⟨0, by omega⟩) (D.t ⟨0, by omega⟩)
      (D.t ⟨2 * k - 1, by omega⟩) := by
    have h := Ld.isPath ⟨0, by omega⟩
    rwa [hπ0] at h
  have hP2 : D.Γ.IsPathFT (Ld.path ⟨k - 1, by omega⟩) (D.t ⟨k - 1, by omega⟩)
      (D.t ⟨k, by omega⟩) := by
    have h := Ld.isPath ⟨k - 1, by omega⟩
    rwa [hπ1] at h
  have hdisj : List.Disjoint (Ld.path ⟨0, by omega⟩) (Ld.path ⟨k - 1, by omega⟩) := by
    refine Ld.disj _ _ ?_ ?_
    · intro h
      have h' := congrArg Fin.val h
      simp only at h'
      omega
    · rw [hπ0]
      intro h
      have h' := congrArg Fin.val h
      simp only at h'
      omega
  have hcompA : ∀ P : List V, (∀ z ∈ P, z ∉ D.Γ.comp L.S u) → ∀ z ∈ D.Γ.comp L.S u,
      z ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P}} := by
    intro P hP z hz
    exact ⟨D.Γ.mem_verts_of_mem_comp hz,
      fun h => D.Γ.not_mem_comp_of_mem L.ω_mem_S (h ▸ hz), fun h => hP z h hz⟩
  have hmeet1 : ∃ z ∈ Ld.path ⟨0, by omega⟩, z ∈ D.Γ.comp L.S u := by
    by_contra hne
    push Not at hne
    exact D.seg_separate (a := ⟨0, by omega⟩) (c := ⟨2 * k - 1, by omega⟩)
      (Fin.mk_lt_mk.2 (by omega)) hP1 (Ld.avoid _)
      (j := ⟨k - 1, by omega⟩) (j' := ⟨2 * k - 1, by omega⟩)
      ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl le_rfl) hs2 hs1
      (fun h => hne w2 h hw2) (fun h => hne w1 h hw1)
      (D.Γ.reachIn_mono (fun z hz => hcompA _ hne z hz) (D.Γ.reachIn_of_mem_comp hw2 hw1))
  have hmeet2 : ∃ z ∈ Ld.path ⟨k - 1, by omega⟩, z ∈ D.Γ.comp L.S u := by
    by_contra hne
    push Not at hne
    exact D.seg_separate (a := ⟨k - 1, by omega⟩) (c := ⟨k, by omega⟩)
      (Fin.mk_lt_mk.2 (by omega)) hP2 (Ld.avoid _)
      (j := ⟨k - 1, by omega⟩) (j' := ⟨2 * k - 1, by omega⟩)
      ⟨le_rfl, Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl (Fin.mk_le_mk.2 (by omega))) hs2 hs1
      (fun h => hne w2 h hw2) (fun h => hne w1 h hw1)
      (D.Γ.reachIn_mono (fun z hz => hcompA _ hne z hz) (D.Γ.reachIn_of_mem_comp hw2 hw1))
  obtain ⟨p1, q1, hp1, hq1, hpq1, hp1a, hq1a⟩ :=
    ga_two_att D.Γ L.S u hP1 (L.t_mem_S _) (L.t_mem_S _) hmeet1
  obtain ⟨p2, q2, hp2, hq2, hpq2, hp2a, hq2a⟩ :=
    ga_two_att D.Γ L.S u hP2 (L.t_mem_S _) (L.t_mem_S _) hmeet2
  have hne : ∀ x ∈ Ld.path ⟨0, by omega⟩, ∀ y ∈ Ld.path ⟨k - 1, by omega⟩, x ≠ y :=
    fun x hx y hy h => hdisj hx (h ▸ hy)
  have h4 : ({p1, q1, p2, q2} : Finset V) ⊆ D.Γ.att L.S u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have n1 : p1 ∉ ({q1, p2, q2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpq1, hne _ hp1 _ hp2, hne _ hp1 _ hq2⟩
  have n2 : q1 ∉ ({p2, q2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ hq1 _ hp2, hne _ hq1 _ hq2⟩
  have hc4 : ({p1, q1, p2, q2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
      Finset.card_pair_eq_two_iff.2 hpq2]
  have h1 := Finset.card_le_card h4
  have h2 := hT u hu
  omega

end PDisc

end GNW
