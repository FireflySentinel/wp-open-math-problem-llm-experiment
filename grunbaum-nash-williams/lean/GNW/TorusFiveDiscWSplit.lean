module

public import GNW.DiscSplitEnd
public import GNW.DiscLinkOfDigraph

@[expose] public section

/-!
# 有两条出弧的端点按绕序劈开，再由有向子图得接线（PROOF.md 5.5）

盘 `D` 上的有向子图 `R`：入度至多 1，非端点入出平衡，端点有入弧就没有出弧，没有弧进入 `ω`；出度至多 1，
只有端点 `t j` 例外，它恰有两条出弧 `a`、`b`。用 GNW/DiscSplitEnd.lean 把 `t j` 劈成两个相邻端点，使 `a`、`b`
分在两份（`exists_splitOK`），把 `R` 抬到新盘（`splitR`：新盘中相邻且投影是 `R` 的弧），再用
GNW/DiscLinkOfDigraph.lean 的 `exists_linkage_of_digraph`。

`PDisc.exists_linkage_split`：得到新盘上的配对 `Q` 与接线；有出弧的端点配到有入弧的端点，路投影后沿 `R` 走；
无弧的端点自配。新端点 `i` 在原盘中的下标是 `splitIdx j i`。
-/

open Classical

namespace GNW

namespace PDisc

variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)

/-- 抬到劈开后的盘上的有向子图。 -/
def splitR (p : ℕ) (R : V → V → Prop) (x y : Option V) : Prop :=
  D.splitAdj j p x y ∧ R (D.splitProj j x) (D.splitProj j y)

variable {D j}

lemma ws_t_of_old (i : Fin n) : ∃ i' : Fin (n + 1), D.splitT j i' = some (D.t i) := by
  by_cases hi : i.val ≤ j.val
  · refine ⟨Fin.castSucc i, ?_⟩
    have hne : Fin.castSucc i ≠ j.succ := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_pos (by simpa using hi)]
    simp
  · refine ⟨i.succ, ?_⟩
    have hne : i.succ ≠ j.succ := fun e => hi (by rw [Fin.succ_inj] at e; rw [e])
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_neg (by simp; omega)]
    simp

/-- **劈开并取接线**。 -/
theorem exists_linkage_split (R : V → V → Prop)
    (hadj : ∀ u v, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ u v w, u ≠ D.t j → R u v → R u w → v = w)
    (hin : ∀ u v w, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    {a b : V} (ha : R (D.t j) a) (hb : R (D.t j) b) (hab : a ≠ b)
    (hj : ∀ w, R (D.t j) w → w = a ∨ w = b) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, R (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain R ∧ ∃ u, R u (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ u, R u (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain R ∧
          ∃ w, R (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ R (D.t (splitIdx j i)) w) → (∀ u, ¬ R u (D.t (splitIdx j i))) → Q.π i = i) := by
  -- `t j` 没有入弧
  have hjin : ∀ x, ¬ R x (D.t j) := fun x hx => hend j ⟨x, hx⟩ a ha
  have haω : a ≠ D.ω := fun e => hω _ (e ▸ ha)
  have hbω : b ≠ D.ω := fun e => hω _ (e ▸ hb)
  obtain ⟨p, hp, hAB⟩ := exists_splitOK (hadj _ _ ha) (hadj _ _ hb) haω hbω hab
  -- `t j` 的两条出弧，一条在 `A` 份，一条在 `B` 份
  have hA1 : ∀ w, R (D.t j) w → D.InA j p w → ∀ w', R (D.t j) w' → D.InA j p w' → w = w' := by
    intro w hw hwA w' hw' hw'A
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hw'A hbB.2.2
      · exact absurd hwA hbB.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hwA haB.2.2
      · exact absurd hw'A haB.2.2
      · rfl
  have hB1 : ∀ w, R (D.t j) w → D.InB j p w → ∀ w', R (D.t j) w' → D.InB j p w' → w = w' := by
    intro w hw hwB w' hw' hw'B
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd haA hwB.2.2
      · exact absurd haA hw'B.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hbA hw'B.2.2
      · exact absurd hbA hwB.2.2
      · rfl
  set R' := D.splitR j p R with hR'
  -- 不是 `t j` 的点的投影是 `some`
  have hsome : ∀ {y : Option V}, D.splitProj j y ≠ D.t j → y = some (D.splitProj j y) :=
    fun h => splitProj_eq_some rfl h
  have hR'adj : ∀ {x y}, R' x y → (D.splitEnd j p hp).Γ.adj x y := fun h => h.1
  have hR'ω : ∀ x, ¬ R' x (D.splitEnd j p hp).ω := fun x h => hω _ h.2
  have hR'out : ∀ {x y z}, R' x y → R' x z → y = z := by
    intro x y z hy hz
    have hy' : D.splitProj j y ≠ D.t j := fun e => hjin _ (e ▸ hy.2)
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hz.2)
    rw [hsome hy', hsome hz']
    by_cases hx : D.splitProj j x = D.t j
    · rcases splitProj_eq_t_iff.1 hx with rfl | rfl
      · -- `none` 份：两条弧都在 `B` 份
        have h1 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j y)) from
          hsome hy' ▸ hy.1)
        have h2 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j z)) from
          hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hB1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
      · have h1 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j y)) from hsome hy' ▸ hy.1)
        have h2 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j z)) from hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hA1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
    · rw [hout _ _ _ hx hy.2 hz.2]
  have hR'in : ∀ {x y z}, R' x z → R' y z → x = y := by
    intro x y z hx hy
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hx.2)
    have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hx.2)
    have hxy := hin _ _ _ hx.2 hy.2
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := hxy ▸ hxt
      have hzs := hsome hz'
      have cls : ∀ {w : Option V}, D.splitProj j w = D.t j → D.splitAdj j p w z →
          (w = none ∧ D.InB j p (D.splitProj j z)) ∨
            (w = some (D.t j) ∧ D.InA j p (D.splitProj j z)) := by
        intro w hw hwz
        rcases splitProj_eq_t_iff.1 hw with rfl | rfl
        · exact Or.inl ⟨rfl, ((splitAdj_B_iff _).1 (hzs ▸ hwz)).resolve_left hzω⟩
        · exact Or.inr ⟨rfl, ((splitAdj_A_iff hp _).1 (hzs ▸ hwz)).resolve_left hzω⟩
      rcases cls hxt hx.1 with ⟨rfl, hB⟩ | ⟨rfl, hA⟩ <;>
        rcases cls hyt hy.1 with ⟨rfl, hB'⟩ | ⟨rfl, hA'⟩
      · rfl
      · exact absurd hA' hB.2.2
      · exact absurd hA hB'.2.2
      · rfl
    · have hyt : D.splitProj j y ≠ D.t j := hxy ▸ hxt
      rw [hsome hxt, hsome hyt, hxy]
  -- 新盘的非端点是 `some v`，`v` 是原盘的非端点
  have hR'bal : ∀ v', (∀ i, (D.splitEnd j p hp).t i ≠ v') →
      ((∃ u', R' u' v') ↔ ∃ w', R' v' w') := by
    intro v' hv'
    cases v' with
    | none => exact absurd splitT_succ (hv' j.succ)
    | some v =>
      have hvt : ∀ i, D.t i ≠ v := by
        intro i e
        obtain ⟨i', hi'⟩ := ws_t_of_old (D := D) (j := j) i
        exact hv' i' (by rw [splitEnd_t, hi', e])
      have hvj : v ≠ D.t j := fun e => hvt j e.symm
      by_cases hvω : v = D.ω
      · subst hvω
        constructor
        · rintro ⟨u', hu'⟩
          exact absurd hu'.2 (hω _)
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact absurd hu (hω _)
      · have hlift : ∀ z, D.Γ.adj v z → D.splitAdj j p (some v) (D.splitLift j p v z) := by
          intro z hz
          refine (splitAdj_gen_iff hvω hvj _).2 ⟨by rw [splitProj_lift]; exact hz, ?_⟩
          rw [splitProj_lift]
        constructor
        · rintro ⟨u', hu'⟩
          obtain ⟨w, hw⟩ := (hbal _ hvt).1 ⟨_, hu'.2⟩
          exact ⟨D.splitLift j p v w, hlift w (hadj _ _ hw), by rw [splitProj_lift]; exact hw⟩
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact ⟨D.splitLift j p v u, splitAdj_symm (hlift u (D.Γ.adj_symm (hadj _ _ hu))),
            by rw [splitProj_lift]; exact hu⟩
  have hR'end : ∀ i, (∃ u', R' u' ((D.splitEnd j p hp).t i)) →
      ∀ w', ¬ R' ((D.splitEnd j p hp).t i) w' := by
    intro i ⟨u', hu'⟩ w' hw'
    rw [splitEnd_t] at hu' hw'
    have h1 := hu'.2
    have h2 := hw'.2
    rw [splitT_proj] at h1 h2
    exact hend _ ⟨_, h1⟩ _ h2
  obtain ⟨Q, L, h1, h2, h3⟩ := exists_linkage_of_digraph (D.splitEnd j p hp) R' hR'adj hR'ω
    hR'out hR'in hR'bal hR'end
  -- 端点的弧与原端点的弧
  have hto : ∀ i, (∃ w, R (D.t (splitIdx j i)) w) → ∃ w', R' (D.splitT j i) w' := by
    intro i ⟨w, hw⟩
    by_cases hij : splitIdx j i = j
    · -- `i` 是两份之一
      have hi : i = Fin.castSucc j ∨ i = j.succ := by
        have := congrArg Fin.val hij
        rw [splitIdx_val] at this
        split_ifs at this with hle
        · left; exact Fin.ext (by simpa using this)
        · right; exact Fin.ext (by simp; omega)
      rcases hi with rfl | rfl
      · rw [splitT_castSucc]
        rcases hAB with ⟨haA, -⟩ | ⟨hbA, -⟩
        · exact ⟨some a, (splitAdj_A_iff hp _).2 (Or.inr haA), ha⟩
        · exact ⟨some b, (splitAdj_A_iff hp _).2 (Or.inr hbA), hb⟩
      · rw [splitT_succ]
        rcases hAB with ⟨-, hbB⟩ | ⟨-, haB⟩
        · exact ⟨some b, (splitAdj_B_iff _).2 (Or.inr hbB), hb⟩
        · exact ⟨some a, (splitAdj_B_iff _).2 (Or.inr haB), ha⟩
    · have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
      rw [splitT_of_ne hne]
      have hwω : w ≠ D.ω := fun e => hω _ (e ▸ hw)
      have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
      have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
      exact ⟨D.splitLift j p (D.t (splitIdx j i)) w, (splitAdj_gen_iff hti' hti _).2
        ⟨by rw [splitProj_lift]; exact hadj _ _ hw, by rw [splitProj_lift]⟩,
        by rw [splitProj_lift]; exact hw⟩
  have hti_in : ∀ i, (∃ u, R u (D.t (splitIdx j i))) → ∃ u', R' u' (D.splitT j i) := by
    intro i ⟨u, hu⟩
    have hij : splitIdx j i ≠ j := fun e => hjin u (e ▸ hu)
    have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
    rw [splitT_of_ne hne]
    have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
    have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
    exact ⟨D.splitLift j p (D.t (splitIdx j i)) u, splitAdj_symm ((splitAdj_gen_iff hti' hti _).2
      ⟨by rw [splitProj_lift]; exact D.Γ.adj_symm (hadj _ _ hu), by rw [splitProj_lift]⟩),
      by rw [splitProj_lift]; exact hu⟩
  have hchain : ∀ l : List (Option V), l.IsChain R' → (l.map (D.splitProj j)).IsChain R := by
    intro l hl
    rw [List.isChain_map]
    exact hl.imp fun _ _ h => h.2
  refine ⟨p, hp, Q, L, fun i hi => ?_, fun i hi => ?_, fun i hno hni => ?_⟩
  · obtain ⟨hc, u', hu'⟩ := h1 i (hto i hi)
    refine ⟨hchain _ hc, D.splitProj j u', ?_⟩
    have := hu'.2
    rwa [splitEnd_t, splitT_proj] at this
  · obtain ⟨hc, w', hw'⟩ := h2 i (hti_in i hi)
    refine ⟨?_, D.splitProj j w', ?_⟩
    · rw [← List.map_reverse]; exact hchain _ hc
    · have := hw'.2
      rwa [splitEnd_t, splitT_proj] at this
  · refine h3 i (fun w' hw' => ?_) (fun u' hu' => ?_)
    · have := hw'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hno _ this
    · have := hu'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hni _ this

end PDisc

end GNW
