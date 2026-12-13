module

public import GNW.EmbeddingBridgeMetric

@[expose] public section

/-!
# 由环面上的无交叉画法构造网格模型

设 `Dr` 是简单图 `G`（至少两个顶点）在环面上的无交叉画法。取：

* `δV`：顶点两两距离的下界；`ν`：每条弧到不是其端点的顶点的距离下界；
* `R1 = min δV ν / 8`；`μ`：离开端点 `R1/2` 以外的弧段与其他边的弧的距离下界（紧致性）；
* `N` 足够大，`8/N < R1`，`8/N < μ`。

在 `N × N` 网格上：顶点 `u` 的种子是以 `rnd (pos u)` 为心、半径 `R1 + 1/N` 的格点球 `Sball u`；
每条边选一个方向 `d`（`chosen`），把弧 `d` 离散成格路，截出从 `Sball d.fst` 到 `Sball d.snd`
之间的中间部分 `Mid d` 并入 `d.fst` 的种子。各种子两两不交、各自连通；扩张成整个网格的分块，
就得到网格模型，从而 `G` 能画在环面上（`isToroidal_of_drawing`）。
-/

open Function Set

namespace GNW.Bridge

set_option linter.unusedSectionVars false

/-! ## 正下界 -/

lemma exists_pos_le_of_finite {ι : Type*} [Finite ι] (Q : ι → ℝ → Prop)
    (hQ : ∀ i, ∃ c > 0, Q i c) (hdown : ∀ i c c', Q i c → 0 < c' → c' ≤ c → Q i c') :
    ∃ c > 0, ∀ i, Q i c := by
  choose c hc hQc using hQ
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min c
    exact ⟨c i0, hc i0, fun i => hdown i (c i) (c i0) (hQc i) (hc i0) (hi0 i)⟩

lemma exists_pos_le_of_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c > 0, ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x0, hpos x0 hx0, fun x hx => isMinOn_iff.1 hmin x hx⟩

/-! ## 画法的几个正距离 -/

section Drawing

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (Dr : TorusDrawing G)

lemma drawing_vsep : ∃ δ > 0, ∀ u v, u ≠ v → δ ≤ dist (Dr.pos u) (Dr.pos v) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_of_finite (ι := V × V)
    (fun i c => i.1 ≠ i.2 → c ≤ dist (Dr.pos i.1) (Dr.pos i.2))
    (fun i => by
      by_cases hi : i.1 = i.2
      · exact ⟨1, one_pos, fun h' => absurd hi h'⟩
      · exact ⟨dist (Dr.pos i.1) (Dr.pos i.2),
          dist_pos.2 (Dr.pos_injective.ne hi), fun _ => le_rfl⟩)
    (fun i c c' hc _ hle hi => hle.trans (hc hi))
  exact ⟨δ, hδ, fun u v huv => h (u, v) huv⟩

lemma arc_ne_pos (d : G.Dart) (w : V) (hw1 : w ≠ d.fst) (hw2 : w ≠ d.snd) (t : unitInterval) :
    Dr.arc d t ≠ Dr.pos w := by
  by_cases h0 : t = 0
  · subst h0
    rw [(Dr.arc d).source]
    exact Dr.pos_injective.ne (Ne.symm hw1)
  by_cases h1 : t = 1
  · subst h1
    rw [(Dr.arc d).target]
    exact Dr.pos_injective.ne (Ne.symm hw2)
  exact Dr.arc_avoid d t (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0))
    (lt_of_le_of_ne unitInterval.le_one' h1) w

lemma drawing_avoid : ∃ ν > 0, ∀ (d : G.Dart) (w : V), w ≠ d.fst → w ≠ d.snd →
    ∀ t, ν ≤ dist (Dr.arc d t) (Dr.pos w) := by
  classical
  obtain ⟨ν, hν, h⟩ := exists_pos_le_of_finite (ι := G.Dart × V)
    (fun i c => i.2 ≠ i.1.fst → i.2 ≠ i.1.snd → ∀ t, c ≤ dist (Dr.arc i.1 t) (Dr.pos i.2))
    (fun i => by
      by_cases hi : i.2 ≠ i.1.fst ∧ i.2 ≠ i.1.snd
      · obtain ⟨c, hc, hc'⟩ := exists_pos_le_of_compact (K := (Set.univ : Set unitInterval))
          isCompact_univ ((Dr.arc i.1).continuous.dist continuous_const)
          (fun t _ => dist_pos.2 (arc_ne_pos Dr i.1 i.2 hi.1 hi.2 t))
        exact ⟨c, hc, fun _ _ t => hc' t (Set.mem_univ t)⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩)
    (fun i c c' hc _ hle h1 h2 t => hle.trans (hc h1 h2 t))
  exact ⟨ν, hν, fun d w h1 h2 t => h (d, w) h1 h2 t⟩

lemma drawing_edge_sep (R : ℝ) (hR : 0 < R) : ∃ μ > 0, ∀ d f : G.Dart, d.edge ≠ f.edge →
    ∀ s t, R ≤ dist (Dr.arc d s) (Dr.pos d.fst) → R ≤ dist (Dr.arc d s) (Dr.pos d.snd) →
      μ ≤ dist (Dr.arc d s) (Dr.arc f t) := by
  classical
  obtain ⟨μ, hμ, h⟩ := exists_pos_le_of_finite (ι := G.Dart × G.Dart)
    (fun i c => i.1.edge ≠ i.2.edge → ∀ s t, R ≤ dist (Dr.arc i.1 s) (Dr.pos i.1.fst) →
      R ≤ dist (Dr.arc i.1 s) (Dr.pos i.1.snd) → c ≤ dist (Dr.arc i.1 s) (Dr.arc i.2 t))
    (fun i => by
      by_cases he : i.1.edge ≠ i.2.edge
      · let K : Set (unitInterval × unitInterval) :=
          {p | R ≤ dist (Dr.arc i.1 p.1) (Dr.pos i.1.fst) ∧
            R ≤ dist (Dr.arc i.1 p.1) (Dr.pos i.1.snd)}
        have hKc : IsClosed K := by
          apply IsClosed.inter
          · exact isClosed_le continuous_const
              (((Dr.arc i.1).continuous.comp continuous_fst).dist continuous_const)
          · exact isClosed_le continuous_const
              (((Dr.arc i.1).continuous.comp continuous_fst).dist continuous_const)
        obtain ⟨c, hc, hc'⟩ := exists_pos_le_of_compact hKc.isCompact
          (f := fun p : unitInterval × unitInterval => dist (Dr.arc i.1 p.1) (Dr.arc i.2 p.2))
          (((Dr.arc i.1).continuous.comp continuous_fst).dist
            ((Dr.arc i.2).continuous.comp continuous_snd))
          (by
            rintro ⟨s, t⟩ ⟨h1, h2⟩
            apply dist_pos.2
            have hs0 : s ≠ 0 := by
              rintro rfl
              rw [(Dr.arc i.1).source, dist_self] at h1
              linarith
            have hs1 : s ≠ 1 := by
              rintro rfl
              rw [(Dr.arc i.1).target, dist_self] at h2
              linarith
            exact Dr.arc_disjoint i.1 i.2 he s t
              (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hs0))
              (lt_of_le_of_ne unitInterval.le_one' hs1))
        exact ⟨c, hc, fun _ s t h1 h2 => hc' (s, t) ⟨h1, h2⟩⟩
      · exact ⟨1, one_pos, fun h' => absurd h' he⟩)
    (fun i c c' hc _ hle he s t h1 h2 => hle.trans (hc he s t h1 h2))
  exact ⟨μ, hμ, fun d f he s t h1 h2 => h (d, f) he s t h1 h2⟩

end Drawing

/-! ## 关系的小工具 -/

lemma rtg_both {P : Type*} {r : P → P → Prop} {A : Set P} {a b : P} (ha : a ∈ A)
    (h : Relation.ReflTransGen (fun x y => r x y ∧ y ∈ A) a b) :
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ A ∧ y ∈ A) a b := by
  have key : Relation.ReflTransGen (fun x y => r x y ∧ x ∈ A ∧ y ∈ A) a b ∧ b ∈ A := by
    induction h with
    | refl => exact ⟨Relation.ReflTransGen.refl, ha⟩
    | @tail c d _ hcd ih => exact ⟨ih.1.tail ⟨hcd.1, ih.2, hcd.2⟩, hcd.2⟩
  exact key.1

/-! ## 构造 -/

/-- 无交叉画法（至少两个顶点）⇒ 能画在环面上（组合定义）。 -/
theorem isToroidal_of_drawing {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (Dr : TorusDrawing G) : G.IsToroidal := by
  classical
  obtain ⟨δV, hδV, hsep⟩ := drawing_vsep Dr
  obtain ⟨ν, hν, havoid⟩ := drawing_avoid Dr
  set R1 : ℝ := min δV ν / 8 with hR1
  have hR1pos : 0 < R1 := by positivity
  have hR1δ : R1 * 8 ≤ δV := by rw [hR1]; linarith [min_le_left δV ν]
  have hR1ν : R1 * 8 ≤ ν := by rw [hR1]; linarith [min_le_right δV ν]
  obtain ⟨μ, hμ, hesep⟩ := drawing_edge_sep Dr (R1 / 2) (by positivity)
  set m := min R1 μ with hm
  have hmpos : 0 < m := lt_min hR1pos hμ
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / m + 2)
  have hNr : (2 : ℝ) < N := by
    have : 0 ≤ 8 / m := by positivity
    linarith
  have hN2 : 2 ≤ N := by exact_mod_cast hNr.le
  haveI : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by linarith
  have h8m : 8 / (N : ℝ) < m := by
    rw [div_lt_iff₀ hNpos]
    have : 8 / m * m = 8 := div_mul_cancel₀ _ hmpos.ne'
    nlinarith
  have h8R : 8 / (N : ℝ) < R1 := lt_of_lt_of_le h8m (min_le_left _ _)
  have h8μ : 8 / (N : ℝ) < μ := lt_of_lt_of_le h8m (min_le_right _ _)
  have hinv : 0 < 1 / (N : ℝ) := by positivity
  have e2 : 2 / (N : ℝ) = 2 * (1 / N) := by ring
  have e4 : 4 / (N : ℝ) = 4 * (1 / N) := by ring
  have e8 : 8 / (N : ℝ) = 8 * (1 / N) := by ring
  -- 顶点处的格点球
  let cpt : V → GPt N := fun u => rnd N (Dr.pos u)
  let S : V → Set (GPt N) := fun u => {p | dist (gpt p) (gpt (cpt u)) ≤ R1 + 1 / N}
  have hcpt : ∀ u, dist (gpt (cpt u)) (Dr.pos u) < 1 / N := by
    intro u; rw [dist_comm]; exact dist_rnd (Dr.pos u)
  have hcptS : ∀ u, cpt u ∈ S u := by
    intro u; show dist _ _ ≤ _; rw [dist_self]; positivity
  have hSdist : ∀ u p, p ∈ S u → dist (gpt p) (Dr.pos u) < R1 + 2 / N := by
    intro u p hp
    have := hcpt u
    have hp' : dist (gpt p) (gpt (cpt u)) ≤ R1 + 1 / N := hp
    calc dist (gpt p) (Dr.pos u) ≤ dist (gpt p) (gpt (cpt u)) + dist (gpt (cpt u)) (Dr.pos u) :=
          dist_triangle _ _ _
      _ < R1 + 2 / N := by rw [e2]; linarith
  have hSmem : ∀ u p, dist (gpt p) (Dr.pos u) ≤ R1 → p ∈ S u := by
    intro u p hp
    have := hcpt u
    show dist _ _ ≤ _
    calc dist (gpt p) (gpt (cpt u)) ≤ dist (gpt p) (Dr.pos u) + dist (Dr.pos u) (gpt (cpt u)) :=
          dist_triangle _ _ _
      _ ≤ R1 + 1 / N := by rw [dist_comm (Dr.pos u)]; linarith
  have hSconn : ∀ u p, p ∈ S u →
      Relation.ReflTransGen (fun a b => gstep N a b ∧ a ∈ S u ∧ b ∈ S u) (cpt u) p := by
    intro u p hp
    have hw := mono_walk p (cpt u)
    have hw' : Relation.ReflTransGen (fun a b => gstep N a b ∧ b ∈ S u) p (cpt u) := by
      refine rtg_mono hw ?_
      rintro a b ⟨hab, hb⟩
      exact ⟨hab, hb.trans hp⟩
    exact rtg_symm (fun x y ⟨hxy, hx, hy⟩ => ⟨gstep_symm N hxy, hy, hx⟩) (rtg_both hp hw')
  have hSdisj : ∀ u v p, u ≠ v → p ∈ S u → p ∉ S v := by
    intro u v p huv hu hv
    have h1 := hSdist u p hu
    have h2 := hSdist v p hv
    have h3 := hsep u v huv
    have : dist (Dr.pos u) (Dr.pos v) ≤ dist (gpt p) (Dr.pos u) + dist (gpt p) (Dr.pos v) :=
      dist_triangle_left _ _ _
    rw [e2] at h1 h2
    rw [e8] at h8R
    linarith
  -- 每条弧离散后截出的中间部分
  let W : G.Dart → GPt N → Prop := fun d q => ∃ t, dist (gpt q) (Dr.arc d t) < 4 / N
  have hcross : ∀ d : G.Dart, ∃ Mid : Set (GPt N),
      (∀ x ∈ Mid, W d x ∧ x ∉ S d.fst ∧ x ∉ S d.snd) ∧
      (∀ x ∈ Mid, Relation.ReflTransGen (fun a b => gstep N a b ∧ (b ∈ S d.fst ∨ b ∈ Mid))
        (cpt d.fst) x) ∧
      ∃ x y, (x ∈ S d.fst ∨ x ∈ Mid) ∧ y ∈ S d.snd ∧ gstep N x y := by
    intro d
    exact exists_cross (gstep N) (W d) (S d.fst) (S d.snd)
      (fun p hp => hSdisj _ _ p d.adj.ne hp) (hcptS d.fst) (hcptS d.snd)
      (path_walk (Dr.arc d))
  choose Mid hMidW hMidconn hMidcross using hcross
  -- 中间部分的点离端点远
  have hMidfar : ∀ d x, x ∈ Mid d → ∃ t, dist (gpt x) (Dr.arc d t) < 4 / N ∧
      R1 / 2 ≤ dist (Dr.arc d t) (Dr.pos d.fst) ∧ R1 / 2 ≤ dist (Dr.arc d t) (Dr.pos d.snd) := by
    intro d x hx
    obtain ⟨⟨t, ht⟩, hx1, hx2⟩ := hMidW d x hx
    have g1 : R1 < dist (gpt x) (Dr.pos d.fst) := by
      by_contra hc; exact hx1 (hSmem _ _ (not_lt.1 hc))
    have g2 : R1 < dist (gpt x) (Dr.pos d.snd) := by
      by_contra hc; exact hx2 (hSmem _ _ (not_lt.1 hc))
    have t1 : dist (gpt x) (Dr.pos d.fst) ≤ dist (gpt x) (Dr.arc d t) + dist (Dr.arc d t) (Dr.pos d.fst) :=
      dist_triangle _ _ _
    have t2 : dist (gpt x) (Dr.pos d.snd) ≤ dist (gpt x) (Dr.arc d t) + dist (Dr.arc d t) (Dr.pos d.snd) :=
      dist_triangle _ _ _
    rw [e4] at ht
    rw [e8] at h8R
    exact ⟨t, by rw [e4]; exact ht, by linarith, by linarith⟩
  have hMidS : ∀ d x w, x ∈ Mid d → w ≠ d.fst → w ≠ d.snd → x ∉ S w := by
    intro d x w hx hw1 hw2 hxw
    obtain ⟨⟨t, ht⟩, -, -⟩ := hMidW d x hx
    have h1 := hSdist w x hxw
    have h2 := havoid d w hw1 hw2 t
    have : dist (Dr.arc d t) (Dr.pos w) ≤ dist (gpt x) (Dr.arc d t) + dist (gpt x) (Dr.pos w) :=
      dist_triangle_left _ _ _
    rw [e4] at ht
    rw [e2] at h1
    rw [e8] at h8R
    linarith
  have hMidMid : ∀ d f x, d.edge ≠ f.edge → x ∈ Mid d → x ∉ Mid f := by
    intro d f x hdf hxd hxf
    obtain ⟨t, ht, ht1, ht2⟩ := hMidfar d x hxd
    obtain ⟨⟨s, hs⟩, -, -⟩ := hMidW f x hxf
    have h1 := hesep d f hdf t s ht1 ht2
    have : dist (Dr.arc d t) (Dr.arc f s) ≤ dist (gpt x) (Dr.arc d t) + dist (gpt x) (Dr.arc f s) :=
      dist_triangle_left _ _ _
    rw [e4] at ht hs
    rw [e8] at h8μ
    linarith
  -- 每条边选一个方向
  let idx : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hidx : Injective idx := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  let chosen : G.Dart → Prop := fun d => idx d.fst < idx d.snd
  have hchosen_edge : ∀ d f, chosen d → chosen f → d ≠ f → d.edge ≠ f.edge := by
    intro d f hd hf hdf he
    rcases (SimpleGraph.dart_edge_eq_iff d f).1 he with h | h
    · exact hdf h
    · have h1 : d.fst = f.snd := by rw [h]; rfl
      have h2 : d.snd = f.fst := by rw [h]; rfl
      have hd' : idx d.fst < idx d.snd := hd
      have hf' : idx f.fst < idx f.snd := hf
      rw [h1, h2] at hd'
      omega
  -- 种子
  let Seed : V → Set (GPt N) := fun u => S u ∪ {p | ∃ d, chosen d ∧ d.fst = u ∧ p ∈ Mid d}
  have hSeed_disj : ∀ u v p, u ≠ v → p ∈ Seed u → p ∉ Seed v := by
    have hSMid : ∀ u p d, p ∈ S u → d.fst ≠ u → p ∉ Mid d := by
      intro u p d hp hdu hpd
      by_cases hus : u = d.snd
      · subst hus
        exact (hMidW d p hpd).2.2 hp
      · exact hMidS d p u hpd (Ne.symm hdu) hus hp
    rintro u v p huv (hu | ⟨d, hd, hdu, hpd⟩) (hv | ⟨f, hf, hfv, hpf⟩)
    · exact hSdisj u v p huv hu hv
    · exact hSMid u p f hu (by rw [hfv]; exact Ne.symm huv) hpf
    · exact hSMid v p d hv (by rw [hdu]; exact huv) hpd
    · have hdf : d ≠ f := by rintro rfl; exact huv (hdu.symm.trans hfv)
      exact hMidMid d f p (hchosen_edge d f hd hf hdf) hpd hpf
  have hSeed_conn : ∀ u p, p ∈ Seed u →
      Relation.ReflTransGen (fun a b => gstep N a b ∧ a ∈ Seed u ∧ b ∈ Seed u) (cpt u) p := by
    intro u p hp
    rcases hp with hp | ⟨d, hdc, hdu, hpd⟩
    · refine rtg_mono (hSconn u p hp) ?_
      rintro a b ⟨hab, ha, hb⟩
      exact ⟨hab, Or.inl ha, Or.inl hb⟩
    · subst hdu
      have h1 := rtg_both (A := S d.fst ∪ Mid d) (Or.inl (hcptS d.fst)) (hMidconn d p hpd)
      refine rtg_mono h1 ?_
      rintro a b ⟨hab, ha, hb⟩
      refine ⟨hab, ?_, ?_⟩
      · rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr ⟨d, hdc, rfl, ha⟩
      · rcases hb with hb | hb
        · exact Or.inl hb
        · exact Or.inr ⟨d, hdc, rfl, hb⟩
  -- 种子函数
  let seed : GPt N → Option V := fun p => if h : ∃ u, p ∈ Seed u then some h.choose else none
  have hseed_iff : ∀ p u, seed p = some u ↔ p ∈ Seed u := by
    intro p u
    constructor
    · intro hp
      by_cases h : ∃ u, p ∈ Seed u
      · have e : seed p = some h.choose := dif_pos h
        rw [e, Option.some_inj] at hp
        rw [← hp]
        exact h.choose_spec
      · have e : seed p = none := dif_neg h
        rw [e] at hp
        exact absurd hp (by simp)
    · intro hp
      have h : ∃ u, p ∈ Seed u := ⟨u, hp⟩
      have e : seed p = some h.choose := dif_pos h
      rw [e]
      by_contra hne
      have hne' : h.choose ≠ u := fun e' => hne (by rw [e'])
      exact hSeed_disj _ _ p hne' h.choose_spec hp
  obtain ⟨u0, v0, huv0⟩ := exists_pair_ne V
  have hp0 : (seed (cpt u0)).isSome := by
    rw [(hseed_iff _ u0).2 (Or.inl (hcptS u0))]; rfl
  obtain ⟨part, hpart, hpconn⟩ := exists_part_of_seed (gstep N) (fun a b h => gstep_symm N h)
    (gstep_reach N) seed (cpt u0) hp0 (by
      intro u p q hp hq
      have h1 := hSeed_conn u p ((hseed_iff p u).1 hp)
      have h2 := hSeed_conn u q ((hseed_iff q u).1 hq)
      have hsym : ∀ x y, (fun a b => gstep N a b ∧ a ∈ Seed u ∧ b ∈ Seed u) x y →
          (fun a b => gstep N a b ∧ a ∈ Seed u ∧ b ∈ Seed u) y x :=
        fun x y ⟨hxy, hx, hy⟩ => ⟨gstep_symm N hxy, hy, hx⟩
      refine rtg_mono ((rtg_symm hsym h1).trans h2) ?_
      rintro a b ⟨hab, ha, hb⟩
      exact ⟨hab, (hseed_iff a u).2 ha, (hseed_iff b u).2 hb⟩)
  have hpartSeed : ∀ u p, p ∈ Seed u → part p = u :=
    fun u p hp => hpart p u ((hseed_iff p u).2 hp)
  let Mo : GridModel G N :=
    { part := part
      surj := fun u => ⟨cpt u, hpartSeed u _ (Or.inl (hcptS u))⟩
      conn := hpconn
      adj := by
        intro u v huv
        let d : G.Dart := ⟨(u, v), huv⟩
        by_cases hd : chosen d
        · obtain ⟨x, y, hx, hy, ⟨k, hk⟩⟩ := hMidcross d
          refine ⟨x, k, ?_, ?_⟩
          · apply hpartSeed u x
            rcases hx with hx | hx
            · exact Or.inl hx
            · exact Or.inr ⟨d, hd, rfl, hx⟩
          · rw [← hk]; exact hpartSeed v y (Or.inl hy)
        · have hds : chosen d.symm := by
            have hne : idx u ≠ idx v := fun h => (G.ne_of_adj huv) (hidx h)
            have hnd : ¬ idx u < idx v := hd
            show idx v < idx u
            omega
          obtain ⟨x, y, hx, hy, ⟨k, hk⟩⟩ := hMidcross d.symm
          refine ⟨y, k + 2, hpartSeed u y (Or.inl hy), ?_⟩
          have hyx : y + dir N (k + 2) = x := by rw [hk, dir_add_two]; abel
          rw [hyx]
          apply hpartSeed v x
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr ⟨d.symm, hds, rfl, hx⟩ }
  exact isToroidal_of_gridModel hN2 ⟨u0, v0, huv0⟩ Mo

end GNW.Bridge
