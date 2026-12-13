module

public import GNW.TorusFiveDiscWMain
public import GNW.TorusFiveDiscCoversShape
public import GNW.DiscLemma1

@[expose] public section

/-!
# PROOF.md 5.5 (W)：翻转见证的具体层

`J` 的行段 `JR`（GNW/TorusFiveDiscJ.lean）与它的盘 `JD : JDisc Fr JR`（GNW/TorusFiveDiscJDisc.lean）。

* 原见证 `jE`：`J` 中各间隙 `g` 给出行边 `g → next g`（顶点用出间隙表示）。各行段的左端 `p` 是源、右端 `q` 是汇，
  `eb`、`et` 无弧，其余点入出平衡（`jE_*`）。
* `wc_path`：可达给出无重复的弧列 `g 0 = gs, …, g t = ge`；各项都在 `J` 中。插入边 `u_{j+1} = g (j+1)` 与
  `v_j = next (g j)` 在普覆中相邻（弧 `g j → g (j+1)` 就是 `(next g_j)⁻ → g_{j+1}⁺`）。
* `JDisc.witness_plus`（`J₊`，`x = P = p_a`、`y = Q = p_b`）与 `JDisc.witness_minus`（`J₋`，`x = P = q_a`、
  `y = Q = q_b`）：劈开后的盘上有 Tutte 接线（引理 1），配对如 GNW/TorusFiveDiscWMain.lean 所给；并且原盘的每个点
  都是接线经过的点的投影（2.5 的覆盖：`splitEnd_isTutte` 把 Tutte 集搬回原盘，再用四连通）。
-/

open Classical

namespace GNW.Five

open GNW FiveW FiveFlip

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

/-- 可达给出无重复的弧列。 -/
lemma wc_path {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (t : ℕ) (g : ℕ → α), g 0 = a ∧ g t = b ∧ (∀ j < t, r (g j) (g (j + 1))) ∧
      (∀ i ≤ t, ∀ j ≤ t, g i = g j → i = j) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun j hj => absurd hj (by omega),
      fun i hi j hj _ => by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t, g, h0, ht, hs, hi⟩ := ih
    by_cases hc : ∃ i ≤ t, g i = c
    · obtain ⟨i, hit, rfl⟩ := hc
      exact ⟨i, g, h0, rfl, fun j hj => hs j (by omega),
        fun i1 h1 j1 h2 e => hi i1 (by omega) j1 (by omega) e⟩
    · push Not at hc
      refine ⟨t + 1, fun j => if j ≤ t then g j else c, by simp [h0], by simp, ?_, ?_⟩
      · intro j hj
        by_cases hj1 : j + 1 ≤ t
        · simp only [if_pos hj1, if_pos (show j ≤ t by omega)]
          exact hs j (by omega)
        · have : j = t := by omega
          subst this
          simp only [le_refl, if_true, if_neg hj1]
          rw [ht]; exact hbc
      · intro i hi' j hj e
        simp only at e
        split_ifs at e with h1 h2 h2
        · exact hi i h1 j h2 e
        · exact absurd e (hc i h1)
        · exact absurd e.symm (hc j h2)
        · omega

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

lemma wc_term_p {d : ℕ} (hd : d < Sh.h) : Sh.term (Sh.bN + d) = Sh.p (Sh.r₁ + d) := by
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hj : Sh.bN + d < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + d + 1 - Sh.bN = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = Sh.r₁ + d by push_cast; ring]
  exact Sh.refL_p (by omega) (by omega)

lemma wc_term_q {d : ℕ} (hd : d < Sh.h) : Sh.term (Sh.nT - 1 - d) = Sh.q (Sh.r₁ + d) := by
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hnT : Sh.nT = Sh.nL + Sh.h := rfl
  have hnL : Sh.nL = Sh.bN + Sh.h + Sh.tN := rfl
  have hj1 : Sh.nL ≤ Sh.nT - 1 - d := by omega
  have hj2 : Sh.nT - 1 - d < Sh.nT := by have := Sh.hh; omega
  have he := (Sh.eIdx_right hj1 hj2).1
  unfold term
  rw [if_neg (by omega), he, show Sh.nT - (Sh.nT - 1 - d) = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = Sh.r₁ + d by push_cast; ring]
  exact Sh.refR_q (by omega) (by omega)

lemma wc_term_eb (hb : Sh.bN = 1) : Sh.term 0 = Sh.eb := by
  have hj : 0 < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, hb]
  unfold mid
  rw [show Sh.r₁ - 1 + ((0 + 1 - 1 : ℕ) : ℤ) = Sh.r₁ - 1 by simp]
  exact Sh.refL_eb

lemma wc_term_et (ht : Sh.tN = 1) : Sh.term (Sh.bN + Sh.h) = Sh.et := by
  have hb := Sh.bN_le
  have hj : Sh.bN + Sh.h < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + Sh.h + 1 - Sh.bN = Sh.h + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((Sh.h + 1 : ℕ) : ℤ) = Sh.r₁ + Sh.h by push_cast; ring]
  exact Sh.refL_et

lemma wc_nT : Sh.nT = 2 * Sh.h + Sh.bN + Sh.tN := by
  unfold nT nL; ring

end Shape

namespace RowGraph

namespace JDisc

variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)

/-- 原见证：`J` 的各间隙给出的行边。 -/
def jE (a c : Rg.X) : Prop := a ∈ Rg.Jset gs ge ∧ c = Rg.next a

/-- 盘的端点按位置分类。 -/
lemma wc_t_p {d : ℕ} (hd : d < JD.Sh.h) :
    JD.D.t ⟨JD.Sh.bN + d, by rw [JD.Sh.wc_nT]; have := JD.Sh.tN_le; omega⟩ =
      JR.p (JR.r₁ + d) := by
  rw [JD.t_eq, JD.Sh.wc_term_p hd, JD.p_eq, JD.r₁_eq]

lemma wc_t_q {d : ℕ} (hd : d < JD.Sh.h) :
    JD.D.t ⟨JD.Sh.nT - 1 - d, by have := JD.Sh.hh; rw [JD.Sh.wc_nT]; omega⟩ =
      JR.q (JR.r₁ + d) := by
  rw [JD.t_eq, JD.Sh.wc_term_q hd, JD.q_eq, JD.r₁_eq]

lemma wc_seg_R {x : Rg.X} (hx : JR.Seg x) : x ∈ JD.Sh.R := (JD.mem_R x).2 (Or.inr (Or.inr hx))

lemma wc_mem_R {x : Rg.X} (hx : x ∈ Rg.Jset gs ge) : x ∈ JD.Sh.R := JD.wc_seg_R (JR.seg_of_mem hx)

lemma wc_next_R {x : Rg.X} (hx : x ∈ Rg.Jset gs ge) : Rg.next x ∈ JD.Sh.R :=
  JD.wc_seg_R (JR.seg_next_of_mem hx)

/-- 行段左端没有 `jE` 入弧。 -/
lemma wc_p_noin {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) (x : Rg.X) :
    ¬ jE (gs := gs) (ge := ge) x (JR.p i) := by
  rintro ⟨hx, he⟩
  have hx' := (JR.mem x).1 hx
  have hr : Rg.row x = i := by rw [← Rg.row_next x, ← he]; exact JR.hp i h1 h2
  rw [hr] at hx'
  have e1 : x = Rg.prv (JR.p i) := by rw [he, prv_next]
  have e2 := dist_prv (JR.p i)
  rw [← e1] at e2
  omega

/-- 行段右端不是 `J` 的成员。 -/
lemma wc_q_notmem {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) :
    JR.q i ∉ Rg.Jset gs ge := by
  intro hm
  have := (JR.mem _).1 hm
  rw [JR.hq i h1 h2, dist_self] at this
  omega

/-- 行段右端的前一个间隙是成员。 -/
lemma wc_q_prv {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) :
    Rg.prv (JR.q i) ∈ Rg.Jset gs ge := by
  have hpr := JR.hp i h1 h2
  have hqr := JR.hq i h1 h2
  have hpq := JR.hpq i h1 h2
  refine (JR.mem _).2 ?_
  rw [row_prv, hqr]
  have e1 := dist_add (g := JR.p i) (h := JR.q i) (h' := Rg.prv (JR.q i)) (hpr.trans hqr.symm)
    (row_prv _).symm
  have e2 := dist_antisymm (g := JR.q i) (h := Rg.prv (JR.q i)) (row_prv _).symm
  rw [dist_prv] at e1 e2
  exact ⟨h1, h2, by omega, by omega⟩

/-! ## 覆盖（劈开后的盘） -/

/-- **2.5 的覆盖（劈开后的盘）**：劈开后的盘上的 Tutte 接线，其经过的点投影回原盘覆盖原盘全部点。 -/
theorem wc_cover {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    (hJ : ∀ z, JR.Inner z → Rg.Inner Pm Qm z) {j : Fin JD.Sh.nT} {p : ℕ}
    (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)} (L : (JD.D.splitEnd j p hp).Linkage Q)
    (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j) := by
  set S := L.S.image (JD.D.splitProj j) with hSdef
  have hA := PDisc.splitEnd_A_mem_S hp L
  have hB := PDisc.splitEnd_B_mem_S hp L
  have hTS : JD.D.Γ.IsTutte S := PDisc.splitEnd_isTutte hp hA hB hT
  have hωL : (JD.D.splitEnd j p hp).ω ∈ L.S := by
    unfold PDisc.Linkage.S
    exact @Finset.mem_insert_self _ (fun a b => Classical.propDecidable (a = b)) _ _
  have hωS : JD.D.ω ∈ S := Finset.mem_image.2 ⟨some JD.D.ω, hωL, rfl⟩
  have htS : ∀ i, JD.D.t i ∈ S := by
    intro i
    obtain ⟨i', hi'⟩ := PDisc.ws_t_of_old (D := JD.D) (j := j) i
    have := linkage_t_mem_S L i'
    rw [PDisc.splitEnd_t, hi'] at this
    exact Finset.mem_image.2 ⟨_, this, rfl⟩
  have htermS : ∀ x, (∃ k < JD.Sh.nT, JD.Sh.term k = x) → x ∈ S := by
    rintro x ⟨k, hk, rfl⟩
    have := htS ⟨k, hk⟩
    rwa [JD.t_eq] at this
  have hR : ∀ v ∈ JD.D.Γ.verts, v ∉ S → v ∈ JD.Sh.R := by
    intro v hv hvS
    rw [JD.verts, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact absurd hωS hvS
    · exact hv
  have hinner : ∀ v ∈ JD.D.Γ.verts, v ∉ S → JR.Inner v := by
    intro v hv hvS
    rcases (JD.mem_R v).1 (hR v hv hvS) with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd (htermS _ (JD.Sh.term_eb hbe)) hvS
    · exact absurd (htermS _ (JD.Sh.term_et hte)) hvS
    · have hpr := JR.hp _ h1 h2
      have hqr := JR.hq _ h1 h2
      have h1' : JD.Sh.r₁ ≤ Rg.row v := by rw [JD.r₁_eq]; exact h1
      have h2' : Rg.row v < JD.Sh.r₁ + JD.Sh.h := by rw [JD.r₁_eq, JD.h_eq]; exact h2
      have e3 : Rg.dist (JR.p (Rg.row v)) v ≠ 0 := by
        intro h0
        have := eq_of_dist hpr h0
        obtain ⟨k, hk, hkt⟩ := JD.Sh.term_p h1' h2'
        rw [JD.p_eq] at hkt
        exact hvS (htermS _ ⟨k, hk, hkt.trans this⟩)
      have e4 : Rg.dist v (JR.q (Rg.row v)) ≠ 0 := by
        intro h0
        have := eq_of_dist hqr.symm h0
        obtain ⟨k, hk, hkt⟩ := JD.Sh.term_q h1' h2'
        rw [JD.q_eq] at hkt
        exact hvS (htermS _ ⟨k, hk, hkt.trans this.symm⟩)
      exact ⟨h1, h2, by omega, by omega⟩
  obtain ⟨T, hT4, hTout⟩ := Fr.covers_T hRP
  refine JD.D.Γ.dspans_cover G hG S hTS Fr.proj (fun v hv hvS y hy => ?_) (fun v hv hvS => ?_)
  · obtain ⟨w, hvw, hpw⟩ := Fr.lift_adj v y hy
    have hin := hinner v hv hvS
    exact ⟨w, (JD.adj v w (hR v hv hvS) (JD.inner_adj v w hin hvw)).2 hvw, hpw⟩
  · refine ⟨T, hT4, fun u hu w hw h => ?_⟩
    obtain ⟨hwv, hwS⟩ := JD.D.Γ.dspans_comp_verts hw
    exact hTout w (hJ w (hinner w hwv hwS)) (h ▸ hu)

/-! ## 原见证的性质 -/

section E

variable {JD}

lemma wc_hadjE (a c : Rg.X) (h : jE (gs := gs) (ge := ge) a c) : JD.D.Γ.adj a c := by
  obtain ⟨ha, rfl⟩ := h
  exact (JD.adj _ _ (JD.wc_mem_R ha) (JD.wc_next_R ha)).2 (Fr.adj_next a)

lemma wc_hωE (a : Rg.X) : ¬ jE (gs := gs) (ge := ge) a JD.D.ω := by
  rintro ⟨ha, he⟩
  exact JD.ω_not (he ▸ JD.wc_next_R ha)

lemma wc_in_iff (c : Rg.X) : (∃ x, jE (gs := gs) (ge := ge) x c) ↔ Rg.prv c ∈ Rg.Jset gs ge := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [prv_next]
  · intro h; exact ⟨_, h, (next_prv c).symm⟩

lemma wc_out_iff (a : Rg.X) : (∃ w, jE (gs := gs) (ge := ge) a w) ↔ a ∈ Rg.Jset gs ge :=
  ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-- 非端点入出平衡。 -/
lemma wc_hbalE (a : Rg.X) (ha : ∀ i, JD.D.t i ≠ a) :
    (∃ x, jE (gs := gs) (ge := ge) x a) ↔ ∃ w, jE (gs := gs) (ge := ge) a w := by
  rw [wc_in_iff, wc_out_iff]
  have hh := JD.h_eq
  have hnot : ∀ d : ℕ, d < JR.h → a ≠ JR.p (JR.r₁ + d) ∧ a ≠ JR.q (JR.r₁ + d) := by
    intro d hd
    refine ⟨fun e => ha _ ((JD.wc_t_p (d := d) (by omega)).trans e.symm),
      fun e => ha _ ((JD.wc_t_q (d := d) (by omega)).trans e.symm)⟩
  constructor
  · intro hm
    obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hm
    rw [row_prv] at h1 h2 h3 h4
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = Rg.row a - JR.r₁ :=
      ⟨(Rg.row a - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hq := (hnot d (by omega)).2
    rw [show JR.r₁ + (d : ℤ) = Rg.row a by omega] at hq
    have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row a)) (h := Rg.prv a) (h' := a)
      (hpr.trans (row_prv a).symm) (row_prv a)
    have e2 := dist_add (g := Rg.prv a) (h := a) (h' := JR.q (Rg.row a)) (row_prv a) hqr.symm
    have e3 := dist_antisymm (g := a) (h := Rg.prv a) (row_prv a).symm
    rw [dist_prv] at e3
    have e4 : Rg.dist a (JR.q (Rg.row a)) ≠ 0 := fun h0 => hq (eq_of_dist hqr.symm h0)
    exact (JR.mem _).2 ⟨h1, h2, by omega, by omega⟩
  · intro hm
    obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hm
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = Rg.row a - JR.r₁ :=
      ⟨(Rg.row a - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hp' := (hnot d (by omega)).1
    rw [show JR.r₁ + (d : ℤ) = Rg.row a by omega] at hp'
    have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row a)) (h := a) (h' := Rg.prv a) hpr (row_prv a).symm
    have e2 := dist_add (g := Rg.prv a) (h := a) (h' := JR.q (Rg.row a)) (row_prv a) hqr.symm
    have e3 := dist_antisymm (g := a) (h := Rg.prv a) (row_prv a).symm
    rw [dist_prv] at e1 e3
    have e4 : Rg.dist (JR.p (Rg.row a)) a ≠ 0 := fun h0 => hp' (eq_of_dist hpr h0).symm
    refine (JR.mem _).2 ⟨by rw [row_prv]; exact h1, by rw [row_prv]; exact h2, ?_, ?_⟩
    · rw [row_prv]; omega
    · rw [row_prv]; omega

/-- 端点的分类。 -/
lemma wc_classify (i : Fin JD.Sh.nT) :
    (JD.Sh.bN ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h →
      (∃ w, jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧ ∀ x, ¬ jE (gs := gs) (ge := ge) x (JD.D.t i)) ∧
    (JD.Sh.bN + JD.Sh.h + JD.Sh.tN ≤ i.val →
      (∃ x, jE (gs := gs) (ge := ge) x (JD.D.t i)) ∧ ∀ w, ¬ jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧
    ((i.val < JD.Sh.bN ∨ (JD.Sh.bN + JD.Sh.h ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + JD.Sh.tN)) →
      (∀ w, ¬ jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧
        ∀ x, ¬ jE (gs := gs) (ge := ge) x (JD.D.t i)) := by
  have hb := JD.Sh.bN_le
  have ht := JD.Sh.tN_le
  have hnT := JD.Sh.wc_nT
  have hh := JD.h_eq
  have hiN := i.isLt
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · set d := i.val - JD.Sh.bN with hd
    have hi : i = ⟨JD.Sh.bN + d, by omega⟩ := Fin.ext (show i.val = JD.Sh.bN + d by omega)
    rw [hi, JD.wc_t_p (by omega)]
    refine ⟨⟨_, JR.p_mem (by omega) (by omega), rfl⟩, fun x => ?_⟩
    exact wc_p_noin (by omega) (by omega) x
  · set d := JD.Sh.nT - 1 - i.val with hd
    have hi : i = ⟨JD.Sh.nT - 1 - d, by omega⟩ :=
      Fin.ext (show i.val = JD.Sh.nT - 1 - d by omega)
    rw [hi, JD.wc_t_q (by omega)]
    refine ⟨⟨_, wc_q_prv (by omega) (by omega), (next_prv _).symm⟩, fun w ⟨hw, _⟩ => ?_⟩
    exact wc_q_notmem (by omega) (by omega) hw
  · have hrow : Rg.row (JD.D.t i) = JR.r₁ - 1 ∨ Rg.row (JD.D.t i) = JR.r₁ + JR.h := by
      rcases h1 with h1 | ⟨h1, h2⟩
      · have hb1 : JD.Sh.bN = 1 := by omega
        have hi : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi, JD.t_eq, JD.Sh.wc_term_eb hb1, JD.Sh.heb, JD.r₁_eq]
        left; rfl
      · have ht1 : JD.Sh.tN = 1 := by omega
        have hi : i = ⟨JD.Sh.bN + JD.Sh.h, by omega⟩ :=
          Fin.ext (show i.val = JD.Sh.bN + JD.Sh.h by omega)
        rw [hi, JD.t_eq, JD.Sh.wc_term_et ht1, JD.Sh.het, JD.r₁_eq, JD.h_eq]
        right; rfl
    refine ⟨fun w ⟨hw, _⟩ => ?_, fun x ⟨hx, he⟩ => ?_⟩
    · have := (JR.mem _).1 hw
      omega
    · have := (JR.mem _).1 hx
      have hr : Rg.row x = Rg.row (JD.D.t i) := by rw [he, Rg.row_next]
      omega

end E

/-! ## 有向路 -/

lemma wc_path_J {gs ge : Rg.X} (h : Rg.Reach gs ge) :
    ∃ (t : ℕ) (g : ℕ → Rg.X), g 0 = gs ∧ g t = ge ∧ (∀ j < t, Rg.arc (g j) (g (j + 1))) ∧
      (∀ i ≤ t, ∀ j ≤ t, g i = g j → i = j) ∧ ∀ j ≤ t, g j ∈ Rg.Jset gs ge := by
  obtain ⟨t, g, h0, ht, hs, hi⟩ := wc_path h
  refine ⟨t, g, h0, ht, hs, hi, fun j hj => ⟨?_, ?_⟩⟩
  · have key : ∀ j, j ≤ t → Rg.Reach gs (g j) := by
      intro j
      induction j with
      | zero => intro _; rw [h0]; exact Relation.ReflTransGen.refl
      | succ j ih => intro hj1; exact (ih (by omega)).tail (hs j (by omega))
    exact key j hj
  · have key : ∀ m, ∀ j, j + m = t → Rg.Reach (g j) ge := by
      intro m
      induction m with
      | zero => intro j hj; rw [show j = t by omega, ht]; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro j hj
        exact Relation.ReflTransGen.head (hs j (by omega)) (ih (j + 1) (by omega))
    exact key (t - j) j (by omega)

/-! ## 两个盘的翻转见证 -/

/-- **`J₊` 的翻转见证**（PROOF.md 5.5）：`x = P = p_a`、`y = Q = p_b`（`a`、`b` 是 `P`、`Q` 所在行在行段中的下标）。
在 `y` 处劈开后的盘上有 Tutte 接线 `L`：第 `k` 个源（`k < a` 时是 `p_k`，否则下标加一，见 `flip_witness_pos`）配到
`q_k`，`eb`、`x`、`et` 自配；`L` 经过的点投影回原盘覆盖原盘全部点。 -/
theorem witness_plus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR)
    (hp0 : JR.p (Rg.row Pm) = Rg.next Pm) (hpt : JR.p (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (a b : ℕ) (hab : a < b) (hbh : b < JD.Sh.h),
      (a : ℤ) = Rg.row Pm - JR.r₁ ∧ (b : ℤ) = Rg.row Qm - JR.r₁ ∧
      ∃ p, ∃ hp : JD.D.SplitOK ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ p,
      ∃ (Q : Pairing (JD.Sh.nT + 1)) (L : (JD.D.splitEnd ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ p hp).Linkage Q),
        L.IsTutte ∧
        (∀ k (hk : k < JD.Sh.h), (Q.π ⟨if k < a then JD.Sh.bN + k else JD.Sh.bN + k + 1, by
            have := JD.Sh.wc_nT; split_ifs <;> omega⟩).val =
          JD.Sh.bN + JD.Sh.h + JD.Sh.tN + 1 + (JD.Sh.h - 1 - k)) ∧
        (∀ i : Fin (JD.Sh.nT + 1), (i.val < JD.Sh.bN ∨ i.val = JD.Sh.bN + a ∨
          (JD.Sh.bN + JD.Sh.h + 1 ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + 1 + JD.Sh.tN)) →
          Q.π i = i) ∧
        ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩) := by
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have hreach : Rg.Reach (Rg.next Pm) (Rg.next Qm) := hRP.2.2.1
  have hh := JD.h_eq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Rg.row Pm - JR.r₁ :=
    ⟨(Rg.row Pm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = Rg.row Qm - JR.r₁ :=
    ⟨(Rg.row Qm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hab : a < b := by omega
  have hbh : b < JD.Sh.h := by omega
  obtain ⟨t, g, h0, ht, hs, hi, hJ⟩ := wc_path_J hreach
  have ht1 : 1 ≤ t := by
    by_contra h'
    have : t = 0 := by omega
    subst this
    have := congrArg Rg.row (h0.symm.trans ht)
    rw [Rg.row_next, Rg.row_next] at this
    omega
  have hcl := fun i => wc_classify (gs := Rg.next Pm) (ge := Rg.next Qm) (JD := JD) i
  have hu0 : g 0 = JD.D.t ⟨JD.Sh.bN + a, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := by
    rw [h0, JD.wc_t_p (d := a) (by omega), show JR.r₁ + (a : ℤ) = Rg.row Pm by omega, hp0]
  have hut : g t = JD.D.t ⟨JD.Sh.bN + b, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := by
    rw [ht, JD.wc_t_p (d := b) (by omega), show JR.r₁ + (b : ℤ) = Rg.row Qm by omega, hpt]
  obtain ⟨p, hp, Q, L, hπ, hfix, hnc, hleaves, -, -⟩ :=
    flip_witness_pos (V := Rg.X) (u := g) (v := fun j => Rg.next (g j)) hab hbh JD.Sh.bN_le
      JD.Sh.tN_le JD.Sh.wc_nT JD.D (jE (gs := Rg.next Pm) (ge := Rg.next Qm))
      wc_hadjE wc_hωE (fun a b c h1 h2 => h1.2.trans h2.2.symm)
      (fun a b c h1 h2 => Rg.next.injective (h1.2.symm.trans h2.2)) wc_hbalE
      (fun i h1 h2 => (hcl i).1 ⟨h1, h2⟩) (fun i h1 => (hcl i).2.1 h1)
      (fun i h1 => (hcl i).2.2 h1) ht1 (fun j hj => ⟨hJ j hj, rfl⟩) hi
      (fun j hj hne => (JD.adj _ _ (JD.wc_mem_R (hJ (j + 1) (by omega)))
        (JD.wc_next_R (hJ j (by omega)))).2 (Fr.adj_symm _ _ ((Fr.adj_iff _ _).2
          ⟨Ne.symm hne, by rw [prv_next]; exact hs j hj⟩))) hu0 hut
  obtain ⟨L', hT', -⟩ := PDisc.lemma1 _ Q hnc hleaves L
  exact ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L', hT', hπ, hfix,
    JD.wc_cover hRP hG (fun z hz => Or.inl (JR.inner_mem hz)) hp L' hT'⟩

/-- **`J₋` 的翻转见证**（PROOF.md 5.5）：`x = P = q_a`、`y = Q = q_b`。在 `x` 处劈开后的盘上有 Tutte 接线 `L`：
`p_k` 配到第 `h-1-k` 个源（见 `flip_witness_neg`），`eb`、`et`、`y` 自配；`L` 经过的点投影回原盘覆盖原盘全部点。 -/
theorem witness_minus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR)
    (hq0 : JR.q (Rg.row Pm) = Rg.next Pm) (hqt : JR.q (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (a b : ℕ) (hab : a < b) (hbh : b < JD.Sh.h),
      (a : ℤ) = Rg.row Pm - JR.r₁ ∧ (b : ℤ) = Rg.row Qm - JR.r₁ ∧
      ∃ p, ∃ hp : JD.D.SplitOK ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by
          have := JD.Sh.wc_nT; omega⟩ p,
      ∃ (Q : Pairing (JD.Sh.nT + 1)) (L : (JD.D.splitEnd ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN +
          (JD.Sh.h - 1 - a), by have := JD.Sh.wc_nT; omega⟩ p hp).Linkage Q),
        L.IsTutte ∧
        (∀ k (hk : k < JD.Sh.h), (Q.π ⟨JD.Sh.bN + k, by have := JD.Sh.wc_nT; omega⟩).val =
          if JD.Sh.h - 1 - k < JD.Sh.h - 1 - b then
            JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - k)
          else JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - k) + 1) ∧
        (∀ i : Fin (JD.Sh.nT + 1), (i.val < JD.Sh.bN ∨
          (JD.Sh.bN + JD.Sh.h ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + JD.Sh.tN) ∨
          i.val = JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b)) → Q.π i = i) ∧
        ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN +
          (JD.Sh.h - 1 - a), by have := JD.Sh.wc_nT; omega⟩) := by
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have hreach : Rg.Reach Pm Qm := hRP.2.1
  have hh := JD.h_eq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Rg.row Pm - JR.r₁ :=
    ⟨(Rg.row Pm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = Rg.row Qm - JR.r₁ :=
    ⟨(Rg.row Qm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hab : a < b := by omega
  have hbh : b < JD.Sh.h := by omega
  obtain ⟨t, g, h0, ht, hs, hi, hJ⟩ := wc_path_J hreach
  have ht1 : 1 ≤ t := by
    by_contra h'
    have : t = 0 := by omega
    subst this
    have := congrArg Rg.row (h0.symm.trans ht)
    omega
  have hcl := fun i => wc_classify (gs := Pm) (ge := Qm) (JD := JD) i
  have hnT := JD.Sh.wc_nT
  have hv0 : Rg.next (g 0) = JD.D.t ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by
      omega⟩ := by
    have e : (⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by omega⟩ : Fin JD.Sh.nT) =
        ⟨JD.Sh.nT - 1 - a, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, h0, JD.wc_t_q (d := a) (by omega), show JR.r₁ + (a : ℤ) = Rg.row Pm by omega, hq0]
  have hvt : Rg.next (g t) = JD.D.t ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b), by
      omega⟩ := by
    have e : (⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b), by omega⟩ : Fin JD.Sh.nT) =
        ⟨JD.Sh.nT - 1 - b, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, ht, JD.wc_t_q (d := b) (by omega), show JR.r₁ + (b : ℤ) = Rg.row Qm by omega, hqt]
  obtain ⟨p, hp, Q, L, hπ, hfix, hnc, hleaves, -, -⟩ :=
    flip_witness_neg (V := Rg.X) (u := g) (v := fun j => Rg.next (g j)) hab hbh JD.Sh.bN_le
      JD.Sh.tN_le JD.Sh.wc_nT JD.D (jE (gs := Pm) (ge := Qm))
      wc_hadjE wc_hωE (fun a b c h1 h2 => h1.2.trans h2.2.symm)
      (fun a b c h1 h2 => Rg.next.injective (h1.2.symm.trans h2.2)) wc_hbalE
      (fun i h1 h2 => (hcl i).1 ⟨h1, h2⟩) (fun i h1 => (hcl i).2.1 h1)
      (fun i h1 => (hcl i).2.2 h1) ht1 (fun j hj => ⟨hJ j hj, rfl⟩) hi
      (fun j hj hne => (JD.adj _ _ (JD.wc_mem_R (hJ (j + 1) (by omega)))
        (JD.wc_next_R (hJ j (by omega)))).2 (Fr.adj_symm _ _ ((Fr.adj_iff _ _).2
          ⟨Ne.symm hne, by rw [prv_next]; exact hs j hj⟩))) hv0 hvt
  obtain ⟨L', hT', -⟩ := PDisc.lemma1 _ Q hnc hleaves L
  exact ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L', hT', hπ, hfix,
    JD.wc_cover hRP hG (fun z hz => Or.inr (JR.inner_mem hz)) hp L' hT'⟩

end JDisc

end RowGraph

end GNW.Five
