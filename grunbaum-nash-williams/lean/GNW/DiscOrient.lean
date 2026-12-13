module

public import GNW.DiscBasic

@[expose] public section

/-!
# 度至多二、无圈的边集定向成有向路

接口由 br-gnw-lean-d 定下。`F` 是对 `α` 封闭的半边集，每个顶点的度（`degIn`）至多二，
`F` 中没有圈（每条半边都沿 `F` 走到一个度一的顶点），每个度一顶点有一个沿 `F` 可达、标记相反的
度一顶点（于是每个分支是一条路，两端标记相反）。把每条路从标记为 `st` 的那一端定向到另一端，
得到 `O ⊆ F`：每条边恰取一个方向；度二的顶点出入各一；度一的顶点按标记出一或入一。

证明：对 `F.card` 强归纳。取一个度一顶点 `x`、它唯一的 `F`-半边 `d`、`y := head d`，
按 `st x` 把 `d` 或 `α d` 放进 `O`，删去这条边，`y` 处的标记改成 `st x`，对剩下的边集用归纳假设。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)

/-- 可达且两端不同，则最后一步有一条以终点为头的半边。 -/
private lemma or_reach_head {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.head e = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, e, he, _, hb⟩
  · exact absurd h.symm hab
  · exact ⟨e, he, hb⟩

/-- 可达且两端不同，则第一步有一条以起点为尾的半边。 -/
private lemma or_reach_vert {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.vert e = a := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, ha, _⟩, _⟩
  · exact absurd h hab
  · exact ⟨e, he, ha⟩

/-- 删去一个半边后的度。 -/
private lemma or_degIn_erase (F : Finset D) (e : D) (v : N.Vertex) :
    N.degIn (F.erase e) v + (if e ∈ F ∧ N.vert e = v then 1 else 0) = N.degIn F v := by
  unfold degIn
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 h)
  · rw [Finset.erase_eq_of_notMem (by simpa [Finset.mem_filter] using h), add_zero]

/-- 往不含 `e` 的集合里加 `e` 后，满足 `p` 的元素个数。 -/
private lemma or_card_filter_insert {O : Finset D} {e : D} (he : e ∉ O) (p : D → Prop)
    [DecidablePred p] :
    ((insert e O).filter p).card = (O.filter p).card + (if p e then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => he (Finset.mem_filter.1 h').1)]
  · rw [add_zero]

/-- 度一顶点 `x = vert d`（`d` 是 `x` 处唯一的 `F`-半边）：在 `F` 中从 `a ≠ x` 走到 `b`，
删去这条边以后仍走得到 `b`（若 `b = x` 则走得到 `y = head d`）。 -/
private lemma or_reach_erase {F : Finset D} (hα : ∀ e ∈ F, N.α e ∈ F) {d : D} {x y : N.Vertex}
    (hdv : N.vert d = x) (hdy : N.head d = y) (hxy : x ≠ y)
    (huniq : ∀ e ∈ F, N.vert e = x → e = d) {a b : N.Vertex} (ha : a ≠ x)
    (h : N.FReach F a b) :
    N.FReach ((F.erase d).erase (N.α d)) a (if b = x then y else b) := by
  induction h with
  | refl => rw [if_neg ha]; try exact Relation.ReflTransGen.refl
  | @tail b' c' _ hbc ih =>
    obtain ⟨e, he, heb, hec⟩ := hbc
    by_cases hcx : c' = x
    · have h1 : N.α e = d := huniq _ (hα e he) (hec.trans hcx)
      have he' : e = N.α d := by rw [← h1, N.α_α']
      have hb : b' = y := by rw [← heb, he']; exact hdy
      rw [if_pos hcx]
      rw [hb, if_neg (Ne.symm hxy)] at ih
      exact ih
    · rw [if_neg hcx]
      by_cases hbx : b' = x
      · have hed : e = d := huniq e he (heb.trans hbx)
        rw [if_pos hbx] at ih
        have hc : c' = y := by rw [← hec, hed]; exact hdy
        rw [hc]; exact ih
      · rw [if_neg hbx] at ih
        refine Relation.ReflTransGen.tail ih ⟨e, ?_, heb, hec⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, he⟩⟩
        · intro hed
          apply hcx
          rw [← hec, hed]
          show N.vert (N.α (N.α d)) = x
          rw [N.α_α']; exact hdv
        · intro hed
          exact hbx (by rw [← heb, hed]; exact hdv)

private theorem or_main (n : ℕ) : ∀ (F : Finset D), F.card = n → (∀ d ∈ F, N.α d ∈ F) →
    (∀ v, N.degIn F v ≤ 2) → ∀ (st : N.Vertex → Prop) [DecidablePred st],
    (∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w)) →
    (∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) →
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro F hcard hα hle st _ hst hacyc
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨d0, hd0⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, fun v => ?_⟩
    simp [degIn]
  -- 取一个度一顶点 `x` 和它唯一的半边 `d`
  obtain ⟨x, hx1, -⟩ := hacyc d0 hd0
  obtain ⟨d, hdx⟩ := Finset.card_eq_one.1
    (show (F.filter fun d => N.vert d = x).card = 1 from hx1)
  have hdmem : d ∈ F.filter (fun d => N.vert d = x) := by
    rw [hdx]; exact Finset.mem_singleton_self d
  have hdF : d ∈ F := (Finset.mem_filter.1 hdmem).1
  have hdv : N.vert d = x := (Finset.mem_filter.1 hdmem).2
  have huniq : ∀ e ∈ F, N.vert e = x → e = d := fun e he hev => by
    have : e ∈ F.filter (fun d => N.vert d = x) := Finset.mem_filter.2 ⟨he, hev⟩
    rw [hdx] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨y, hdy⟩ : ∃ y, N.head d = y := ⟨_, rfl⟩
  have hαd : N.α d ∈ F := hα d hdF
  have hαdv : N.vert (N.α d) = y := hdy
  have hαdh : N.head (N.α d) = x := by
    show N.vert (N.α (N.α d)) = x
    rw [N.α_α']; exact hdv
  have hxy : x ≠ y := by
    intro h
    exact N.α_ne d (huniq (N.α d) hαd (hαdv.trans h.symm))
  -- 删去这条边
  obtain ⟨F', hF'⟩ : ∃ F', F' = (F.erase d).erase (N.α d) := ⟨_, rfl⟩
  have hmem' : ∀ e, e ∈ F' ↔ e ≠ N.α d ∧ e ≠ d ∧ e ∈ F := by
    intro e; rw [hF', Finset.mem_erase, Finset.mem_erase]
  have hF'sub : F' ⊆ F := fun e he => ((hmem' e).1 he).2.2
  have hcard' : F'.card < n := by
    have h1 := Finset.card_erase_add_one hdF
    have h2 := Finset.card_erase_add_one
      (Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩ : N.α d ∈ F.erase d)
    rw [hF']; omega
  have hα' : ∀ e ∈ F', N.α e ∈ F' := by
    intro e he
    rw [hmem'] at he ⊢
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨fun h => h2 (N.α.injective h), fun h => h1 ?_, hα e h3⟩
    rw [← h, N.α_α']
  have hdeg : ∀ v, N.degIn F' v + (if y = v then 1 else 0) + (if x = v then 1 else 0) =
      N.degIn F v := by
    intro v
    have h1 := N.or_degIn_erase (F.erase d) (N.α d) v
    have h2 := N.or_degIn_erase F d v
    have hm : N.α d ∈ F.erase d := Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩
    simp only [hm, hdF, true_and, hαdv, hdv] at h1 h2
    rw [hF']; omega
  have hdeg_x : N.degIn F' x = 0 := by
    have := hdeg x
    rw [if_neg hxy.symm, if_pos rfl] at this
    omega
  have hdeg_y : N.degIn F' y + 1 = N.degIn F y := by
    have := hdeg y
    rw [if_pos rfl, if_neg hxy] at this
    omega
  have hdeg_o : ∀ v, v ≠ x → v ≠ y → N.degIn F' v = N.degIn F v := by
    intro v hvx hvy
    have := hdeg v
    rw [if_neg (Ne.symm hvy), if_neg (Ne.symm hvx)] at this
    omega
  have hle' : ∀ v, N.degIn F' v ≤ 2 := by
    intro v; have := hdeg v; have := hle v; omega
  -- `y` 在 `F'` 中有半边，则 `y` 在 `F` 中度二
  have hyF' : (∃ e ∈ F', N.vert e = y) → N.degIn F y = 2 := by
    rintro ⟨e, he, hey⟩
    have h1 : 0 < N.degIn F' y := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hey⟩⟩
    have := hle y
    omega
  have hreach_y : ∀ u, u ≠ y → N.FReach F' u y → N.degIn F y = 2 := by
    intro u hu h
    obtain ⟨e, he, hey⟩ := N.or_reach_head h hu
    exact hyF' ⟨N.α e, hα' e he, hey⟩
  have hfromx : ∀ w, w ≠ x → N.FReach F x w → N.FReach F y w := by
    intro w hw h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hex, hec⟩, hcw⟩
    · exact absurd h hw.symm
    · have hed : e = d := huniq e he hex
      have hc : c = y := by rw [← hec, hed]; exact hdy
      rw [hc] at hcw
      exact hcw
  have hR : ∀ {a b : N.Vertex}, a ≠ x → N.FReach F a b → N.FReach F' a (if b = x then y else b) := by
    intro a b ha h
    rw [hF']
    exact N.or_reach_erase hα hdv hdy hxy huniq ha h
  -- 新标记
  obtain ⟨st', hsty, hsto⟩ : ∃ st' : N.Vertex → Prop, (st' y ↔ st x) ∧ ∀ v, v ≠ y → (st' v ↔ st v) :=
    ⟨fun v => if v = y then st x else st v, by simp, fun v hv => by simp [hv]⟩
  have hst' : ∀ v, N.degIn F' v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F' w = 1 ∧ N.FReach F' v w ∧ (st' v ↔ ¬ st' w) := by
    intro v hv
    by_cases hvy : v = y
    · rw [hvy] at hv ⊢
      have hy2 : N.degIn F y = 2 := by have := hdeg_y; omega
      obtain ⟨w, hwx, hw1, hxw, hstw⟩ := hst x hx1
      have hyw := hR hxy.symm (hfromx w hwx hxw)
      rw [if_neg hwx] at hyw
      have hwy : w ≠ y := by intro h; rw [h] at hw1; omega
      refine ⟨w, hwy, ?_, hyw, ?_⟩
      · rw [hdeg_o w hwx hwy]; exact hw1
      · rw [hsty, hsto w hwy]; exact hstw
    · have hvx : v ≠ x := by intro h; rw [h, hdeg_x] at hv; exact absurd hv (by decide)
      have hv1 : N.degIn F v = 1 := by rw [← hdeg_o v hvx hvy]; exact hv
      obtain ⟨w, hwv, hw1, hvw, hstw⟩ := hst v hv1
      have hvw' := hR hvx hvw
      by_cases hwx : w = x
      · rw [if_pos hwx] at hvw'
        have hy2 := hreach_y v hvy hvw'
        refine ⟨y, Ne.symm hvy, by have := hdeg_y; omega, hvw', ?_⟩
        rw [hsto v hvy, hsty, ← hwx]; exact hstw
      · rw [if_neg hwx] at hvw'
        have hwy : w ≠ y := by
          intro h
          rw [h] at hvw' hw1
          have := hreach_y v hvy hvw'
          omega
        refine ⟨w, hwv, ?_, hvw', ?_⟩
        · rw [hdeg_o w hwx hwy]; exact hw1
        · rw [hsto v hvy, hsto w hwy]; exact hstw
  have hacyc' : ∀ e ∈ F', ∃ w, N.degIn F' w = 1 ∧ N.FReach F' (N.vert e) w := by
    intro e he
    obtain ⟨_, hed, heF⟩ := (hmem' e).1 he
    have hux : N.vert e ≠ x := fun h => hed (huniq e heF h)
    obtain ⟨w, hw1, hw⟩ := hacyc e heF
    have hw' := hR hux hw
    refine ⟨if w = x then y else w, ?_, hw'⟩
    by_cases hw'' : (if w = x then y else w) = y
    · rw [hw'']
      have hy2 : N.degIn F y = 2 := by
        by_cases huy : N.vert e = y
        · exact hyF' ⟨e, he, huy⟩
        · rw [hw''] at hw'
          exact hreach_y _ huy hw'
      have := hdeg_y
      omega
    · have hwx : w ≠ x := fun h => hw'' (if_pos h)
      rw [if_neg hwx] at hw'' ⊢
      rw [hdeg_o w hwx hw'']; exact hw1
  -- `y` 在 `F` 中度一时，`y` 是 `x` 的配偶
  have hsty1 : N.degIn F y = 1 → (st y ↔ ¬ st x) := by
    intro hy1
    obtain ⟨w, hwx, _, hxw, hstw⟩ := hst x hx1
    have hyw := hR hxy.symm (hfromx w hwx hxw)
    rw [if_neg hwx] at hyw
    have hwy : w = y := by
      by_contra hwy
      obtain ⟨e, he, hey⟩ := N.or_reach_vert hyw (Ne.symm hwy)
      have := hyF' ⟨e, he, hey⟩
      omega
    rw [hwy] at hstw
    tauto
  -- 归纳假设
  obtain ⟨O', hO'sub, hO'α, hO'cnt⟩ := ih F'.card hcard' F' rfl hα' hle' st' hst' hacyc'
  -- 放进 `O` 的那个方向
  obtain ⟨e0, he0, hve0, hhe0⟩ : ∃ e0, (e0 = d ∨ e0 = N.α d) ∧
      N.vert e0 = (if st x then x else y) ∧ N.head e0 = (if st x then y else x) := by
    by_cases hsx : st x
    · exact ⟨d, Or.inl rfl, by rw [if_pos hsx, hdv], by rw [if_pos hsx, hdy]⟩
    · exact ⟨N.α d, Or.inr rfl, by rw [if_neg hsx]; exact hαdv, by rw [if_neg hsx]; exact hαdh⟩
  have he0F : e0 ∈ F := by rcases he0 with h | h <;> rw [h] <;> assumption
  have he0F' : e0 ∉ F' := by
    intro h
    obtain ⟨h1, h2, _⟩ := (hmem' e0).1 h
    rcases he0 with h | h
    · exact h2 h
    · exact h1 h
  have he0O' : e0 ∉ O' := fun h => he0F' (hO'sub h)
  refine ⟨insert e0 O', Finset.insert_subset he0F (hO'sub.trans hF'sub), ?_, fun v => ?_⟩
  · intro z hz
    by_cases hzF' : z ∈ F'
    · have hαz := hα' z hzF'
      have hz0 : z ≠ e0 := fun h => he0F' (h ▸ hzF')
      have hαz0 : N.α z ≠ e0 := fun h => he0F' (h ▸ hαz)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hz0, hαz0, false_or]
      exact hO'α z hzF'
    · have hzd : z = d ∨ z = N.α d := by
        by_contra hc
        push_neg at hc
        exact hzF' ((hmem' z).2 ⟨hc.2, hc.1, hz⟩)
      have hzO' : z ∉ O' := fun h => hzF' (hO'sub h)
      have hαzF' : N.α z ∉ F' := fun h => hzF' (by simpa using hα' _ h)
      have hαzO' : N.α z ∉ O' := fun h => hαzF' (hO'sub h)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hzO', hαzO', or_false]
      have hne := N.α_ne d
      rcases hzd with h | h <;> rcases he0 with h' | h' <;> rw [h, h'] <;>
        simp [hne, Ne.symm hne]
  · rw [or_card_filter_insert he0O', or_card_filter_insert he0O', (hO'cnt v).1, (hO'cnt v).2,
      hve0, hhe0]
    by_cases hvx : v = x
    · rw [hvx, hdeg_x, hx1]
      by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm]
    by_cases hvy : v = y
    · rw [hvy]
      have hy12 : N.degIn F y = 1 ∨ N.degIn F y = 2 := by
        have := hle y
        have : 0 < N.degIn F y := Finset.card_pos.2 ⟨N.α d, Finset.mem_filter.2 ⟨hαd, hαdv⟩⟩
        omega
      rcases hy12 with hy1 | hy2
      · have hy0 : N.degIn F' y = 0 := by have := hdeg_y; omega
        have h := hsty1 hy1
        rw [hy0, hy1]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, h]
      · have hy1' : N.degIn F' y = 1 := by have := hdeg_y; omega
        rw [hy1', hy2]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, hsty]
    · rw [hdeg_o v hvx hvy]
      by_cases hsx : st x <;> simp [hsx, Ne.symm hvx, Ne.symm hvy, hsto v hvy]

/-- **定向**。 -/
theorem exists_orientation (F : Finset D) (hα : ∀ d ∈ F, N.α d ∈ F)
    (hle : ∀ v, N.degIn F v ≤ 2) (st : N.Vertex → Prop) [DecidablePred st]
    (hst : ∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w))
    (hacyc : ∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) :
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) :=
  N.or_main F.card F rfl hα hle st hst hacyc

end GNW.CMap
