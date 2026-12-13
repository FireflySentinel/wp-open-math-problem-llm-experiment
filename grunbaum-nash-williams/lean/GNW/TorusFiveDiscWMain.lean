module

public import GNW.TorusFiveDiscWFlip
public import GNW.TorusFiveDiscWSplit
public import GNW.TorusFiveDiscWPair
public import GNW.DiscLinkNonCross

@[expose] public section

/-!
# PROOF.md 5.5 (W)：翻转见证（盘层面）

盘 `D : PDisc V n`，`n = 2h + e1 + e2`（`e1, e2 ≤ 1`），端点依次为 `[eb], p_0, …, p_{h-1}, [et], q_{h-1}, …, q_0`
（`eb`、`et` 是可缺省的上下略过点，`e1`、`e2` 记有无）。原见证 `E`：各行段沿行的有向边，`p_i` 是源（有出弧无入弧），
`q_i` 是汇，`eb`、`et` 无弧，其余点入出平衡，入度、出度至多 1。`g_j = u_j → v_j`（`j ≤ t`）是简单有向路的各间隙（`E` 中的边，`u` 互异），
`u_{j+1}` 与 `v_j` 在盘中相邻或相同。

* `flip_core`：翻转（`GNW.FiveFlip.flipR`）后在 `u t` 处劈开，得接线。
* `flip_witness_pos`（正盘，`x = u 0 = p_a`、`y = u t = p_b`，`a < b`）：劈开 `y` 后的盘上有接线；第 `k` 个源
  `σ k`（`k < a` 时是 `p_k`，`a ≤ k < b` 时是 `p_{k+1}`，`k = b` 时是 `y` 的第二份，`k > b` 时是 `p_k`）配到 `q_k`；
  其余端点（`eb`、`x`、`et`）自配；不交叉，叶数至多 3。
* `flip_witness_neg`（负盘，`x = v 0 = q_a`、`y = v t = q_b`，`a < b`）：对反向的 `E` 与倒序的边列用同一构造；劈开
  `x` 后 `p_k` 配到第 `h-1-k` 个源 `τ (h-1-k)`（`k > b` 时是 `q_k`，`a < k ≤ b` 时是 `q_{k-1}`，`k = a` 时是 `x` 的
  第二份，`k < a` 时是 `q_k`）；`eb`、`et`、`y` 自配。
-/

open Classical

namespace GNW.FiveW

open PDisc FiveFlip

variable {V : Type*}

/-- **翻转后劈开取接线**（一般核心）。 -/
theorem flip_core {n : ℕ} (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hendE : ∀ i, (∃ x, E x (D.t i)) → ∀ w, ¬ E (D.t i) w)
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    {i₀ j : Fin n} (hu0 : u 0 = D.t i₀) (hut : u t = D.t j)
    (hy : ∀ x, ¬ E x (u t)) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, flipR E u v t (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain (flipR E u v t) ∧
          ∃ a, flipR E u v t a (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ a, flipR E u v t a (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain (flipR E u v t) ∧
          ∃ w, flipR E u v t (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ flipR E u v t (D.t (splitIdx j i)) w) →
        (∀ a, ¬ flipR E u v t a (D.t (splitIdx j i))) → Q.π i = i) := by
  obtain ⟨-, h1, h2, hne, hj⟩ := flip_ut houtE hinE hE hu ht hy
  rw [hut] at h1 h2 hj
  refine PDisc.exists_linkage_split (R := flipR E u v t) ?_ ?_ ?_ ?_ ?_ ?_ h1 h2 hne hj
  · rintro a b (⟨hab, -⟩ | ⟨k, hk, rfl, rfl, hne'⟩)
    · exact hadjE _ _ hab
    · exact hins k hk hne'
  · rintro a (⟨hab, -⟩ | ⟨k, hk, -, he, -⟩)
    · exact hωE _ hab
    · exact hωE _ (he ▸ hE k hk.le)
  · intro a b c ha hb hc
    rcases flip_out_unique houtE hE hu hb hc with h | ⟨h, -⟩
    · exact h
    · exact absurd (h.trans hut) ha
  · intro a b c ha hb
    exact flip_in_unique houtE hinE hE hu ha hb
  · intro a ha
    exact flip_bal houtE hinE hE hu ht (fun e => ha i₀ (by rw [← hu0, e]))
      (fun e => ha j (by rw [← hut, e])) (hbalE a ha)
  · intro i hi w
    exact flip_end houtE hinE hE hu ht (hendE i) hi w

/-- 新端点下标在原盘中的值（劈开 `j`）。 -/
lemma wm_idx {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    (splitIdx j i).val = if i.val ≤ j.val then i.val else i.val - 1 := splitIdx_val (j := j) i

/-- 叶数至多 3：叶都在给定的三个位置。 -/
lemma wm_leaves {N : ℕ} (Q : Pairing N) (a b c : Fin N)
    (h : ∀ i, i ≠ a → i ≠ b → i ≠ c → Q.π i ≠ i ∧ (Q.π i).val ≠ (i.val + 1) % N) :
    Q.leaves.card ≤ 3 := by
  have hsub : Q.leaves ⊆ {a, b, c} := by
    intro i hi
    simp only [Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := h i hc.1 hc.2.1 hc.2.2
    rcases hi with hi | hi
    · exact h1 hi
    · exact h2 hi
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- **正盘的翻转见证**（`eb`、`et` 可缺省；`x = p_a`、`y = p_b`，`a < b`）。 -/
theorem flip_witness_pos {n h e1 e2 a b : ℕ} (hab : a < b) (hbh : b < h) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (hn : n = 2 * h + e1 + e2) (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hsrc : ∀ i : Fin n, e1 ≤ i.val → i.val < e1 + h →
      (∃ w, E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    (hsnk : ∀ i : Fin n, e1 + h + e2 ≤ i.val →
      (∃ x, E x (D.t i)) ∧ ∀ w, ¬ E (D.t i) w)
    (hskip : ∀ i : Fin n, (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)) →
      (∀ w, ¬ E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    (hu0 : u 0 = D.t ⟨e1 + a, by omega⟩) (hut : u t = D.t ⟨e1 + b, by omega⟩) :
    ∃ p, ∃ hp : D.SplitOK ⟨e1 + b, by omega⟩ p, ∃ (Q : Pairing (n + 1))
      (L : (D.splitEnd ⟨e1 + b, by omega⟩ p hp).Linkage Q),
      (∀ k (hk : k < h), (Q.π ⟨if k < a then e1 + k else e1 + k + 1,
          by split_ifs <;> omega⟩).val = e1 + h + e2 + 1 + (h - 1 - k)) ∧
      (∀ i : Fin (n + 1), (i.val < e1 ∨ i.val = e1 + a ∨
          (e1 + h + 1 ≤ i.val ∧ i.val < e1 + h + 1 + e2)) → Q.π i = i) ∧
      Q.NonCrossing ∧ Q.leaves.card ≤ 3 ∧
      (∀ k (hk : k < h), ((L.path ⟨if k < a then e1 + k else e1 + k + 1,
          by split_ifs <;> omega⟩).map (D.splitProj ⟨e1 + b, by omega⟩)).IsChain
          (flipR E u v t)) ∧
      (∀ k (hk : k < h), ((L.path ⟨e1 + h + e2 + 1 + k, by omega⟩).map
          (D.splitProj ⟨e1 + b, by omega⟩)).reverse.IsChain (flipR E u v t)) := by
  subst hn
  set j : Fin (2 * h + e1 + e2) := ⟨e1 + b, by omega⟩ with hjdef
  set R := flipR E u v t with hR
  have hendE : ∀ i, (∃ x, E x (D.t i)) → ∀ w, ¬ E (D.t i) w := by
    intro i ⟨x, hx⟩ w hw
    by_cases h1 : i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)
    · exact (hskip i h1).2 x hx
    by_cases h2 : e1 ≤ i.val ∧ i.val < e1 + h
    · exact (hsrc i h2.1 h2.2).2 x hx
    · exact (hsnk i (by omega)).2 w hw
  have hy : ∀ x, ¬ E x (u t) := fun x hx =>
    (hsrc j (by simp [hjdef]) (by simp [hjdef]; omega)).2 x (hut ▸ hx)
  obtain ⟨p, hp, Q, L, h1, h2, h3⟩ :=
    flip_core D E hadjE hωE houtE hinE hbalE hendE ht hE hu hins hu0 hut hy
  have hRout_E : ∀ a w, R a w → ∃ w', E a w' := fun a w h =>
    ((flip_out_iff hE hu ht a).1 ⟨w, h⟩).1
  have hRin_E : ∀ a c, R a c → ∃ x, E x c := fun a c h =>
    ((flip_in_iff houtE hinE hE hu c).1 ⟨a, h⟩).1
  have hnone : ∀ k : Fin (2 * h + e1 + e2),
      (k.val < e1 ∨ k.val = e1 + a ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)) →
      (∀ w, ¬ R (D.t k) w) ∧ ∀ a, ¬ R a (D.t k) := by
    intro k hk
    by_cases hkx : k.val = e1 + a
    · have hk1 : k = ⟨e1 + a, by omega⟩ := Fin.ext hkx
      rw [hk1, ← hu0]
      exact flip_u0 houtE hinE hE hu ht (fun x hx =>
        (hsrc ⟨e1 + a, by omega⟩ (by simp) (by simp; omega)).2 x (hu0 ▸ hx))
    · have hsk : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) := by omega
      exact ⟨fun w hw => by
        obtain ⟨w', hw'⟩ := hRout_E _ _ hw
        exact (hskip k hsk).1 w' hw', fun a ha => by
        obtain ⟨x, hx⟩ := hRin_E _ _ ha
        exact (hskip k hsk).2 x hx⟩
  have hsrcR : ∀ k : Fin (2 * h + e1 + e2), e1 ≤ k.val → k.val < e1 + h → k.val ≠ e1 + a →
      ∃ w, R (D.t k) w := by
    intro k hk1 hk2 hka
    by_cases hkh : k.val = e1 + b
    · have hkj : k = j := Fin.ext hkh
      rw [hkj, ← hut]
      exact ⟨_, (flip_ut houtE hinE hE hu ht hy).2.1⟩
    · refine (flip_out_iff hE hu ht _).2 ⟨(hsrc k hk1 hk2).1, fun e => ?_, ?_⟩
      · have := congrArg Fin.val (D.t_inj (e.trans hu0))
        simp at this; omega
      · rintro ⟨i, hi, he, hl⟩
        have hE' := hE i (by omega)
        rw [← hl, ← he] at hE'
        exact (hsrc k hk1 hk2).2 (u i) hE'
  have hsnkR : ∀ k : Fin (2 * h + e1 + e2), e1 + h + e2 ≤ k.val → ∃ a, R a (D.t k) := by
    intro k hk
    refine (flip_in_iff houtE hinE hE hu _).2 ⟨(hsnk k hk).1, ?_⟩
    rintro ⟨i, hi, he, hl⟩
    exact (hsnk k hk).2 (v (i + 1)) (by rw [he, ← hl]; exact hE (i + 1) (by omega))
  have hRin_k : ∀ k : Fin (2 * h + e1 + e2), (∃ a, R a (D.t k)) → e1 + h + e2 ≤ k.val := by
    intro k ⟨a, ha⟩
    obtain ⟨x, hx⟩ := hRin_E _ _ ha
    by_contra hc
    by_cases h1 : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)
    · exact (hskip k h1).2 x hx
    · exact (hsrc k (by omega) (by omega)).2 x hx
  have hidx : ∀ i : Fin (2 * h + e1 + e2 + 1),
      (splitIdx j i).val = if i.val ≤ e1 + b then i.val else i.val - 1 := fun i => wm_idx j i
  -- 源与汇的位置
  set σ : ℕ → ℕ := fun k => if k < a then e1 + k else e1 + k + 1 with hσdef
  set τ : ℕ → ℕ := fun k => e1 + h + e2 + 1 + k with hτdef
  have hσN : ∀ k, k < h → σ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hσdef]; split_ifs <;> omega
  have hτN : ∀ k, k < h → τ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hτdef]; omega
  have hσold : ∀ k (hk : k < h), e1 ≤ (splitIdx j ⟨σ k, hσN k hk⟩).val ∧
      (splitIdx j ⟨σ k, hσN k hk⟩).val < e1 + h ∧ (splitIdx j ⟨σ k, hσN k hk⟩).val ≠ e1 + a := by
    intro k hk
    rw [hidx]
    simp only [hσdef]
    split_ifs <;> omega
  have hτold : ∀ k (hk : k < h), e1 + h + e2 ≤ (splitIdx j ⟨τ k, hτN k hk⟩).val := by
    intro k hk
    rw [hidx]
    simp only [hτdef]
    split_ifs <;> omega
  have hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k' := by
    intro k hk
    obtain ⟨o1, o2, o3⟩ := hσold k hk
    obtain ⟨-, a', ha'⟩ := h1 _ (hsrcR _ o1 o2 o3)
    have h4 := hRin_k _ ⟨a', ha'⟩
    have h5 := hidx (Q.π ⟨σ k, hσN k hk⟩)
    have := (Q.π ⟨σ k, hσN k hk⟩).isLt
    refine ⟨(Q.π ⟨σ k, hσN k hk⟩).val - (e1 + h + e2 + 1), ?_, ?_⟩
    · split_ifs at h5 <;> omega
    · simp only [hτdef]; split_ifs at h5 <;> omega
  have hnc := L.nonCrossing
  have hpair := ws_pair_gen Q hnc h σ τ
    (fun k k' hkk hk' => by simp only [hσdef]; split_ifs <;> omega)
    (fun k k' hkk hk' => by simp only [hτdef]; omega)
    (fun k k' hk hk' => by simp only [hσdef, hτdef]; split_ifs <;> omega) hσN hmap
  have hfix : ∀ i : Fin (2 * h + e1 + e2 + 1), (i.val < e1 ∨ i.val = e1 + a ∨
      (e1 + h + 1 ≤ i.val ∧ i.val < e1 + h + 1 + e2)) → Q.π i = i := by
    intro i hi
    have hk := hidx i
    have hk3 : (splitIdx j i).val < e1 ∨ (splitIdx j i).val = e1 + a ∨
        (e1 + h ≤ (splitIdx j i).val ∧ (splitIdx j i).val < e1 + h + e2) := by
      split_ifs at hk <;> omega
    exact h3 i (hnone _ hk3).1 (hnone _ hk3).2
  -- 汇的配对（对合）
  have hsink : ∀ k (hk : k < h), (Q.π ⟨τ k, hτN k hk⟩).val = σ (h - 1 - k) := by
    intro k hk
    have e := hpair (h - 1 - k) (by omega)
    rw [show h - 1 - (h - 1 - k) = k by omega] at e
    have e2' : Q.π ⟨σ (h - 1 - k), hσN _ (by omega)⟩ = ⟨τ k, hτN k hk⟩ := Fin.ext e
    rw [← e2', Q.invol]
  refine ⟨p, hp, Q, L, fun k hk => hpair k hk, hfix, hnc, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · refine wm_leaves Q ⟨if e1 = 1 then 0 else 2 * h + e1 + e2, by split_ifs <;> omega⟩
      ⟨e1 + a, by omega⟩ ⟨if e2 = 1 then e1 + h + 1 else e1 + h, by split_ifs <;> omega⟩
      fun i hc1 hc2 hc3 => ?_
    have hc1' : i.val ≠ (if e1 = 1 then 0 else 2 * h + e1 + e2) := fun e => hc1 (Fin.ext e)
    have hc2' : i.val ≠ e1 + a := fun e => hc2 (Fin.ext e)
    have hc3' : i.val ≠ (if e2 = 1 then e1 + h + 1 else e1 + h) := fun e => hc3 (Fin.ext e)
    have hiN := i.isLt
    by_cases hlo : i.val ≤ e1 + h
    · -- 源
      have he1i : e1 ≤ i.val := by split_ifs at hc1' <;> omega
      set k := if i.val < e1 + a then i.val - e1 else i.val - e1 - 1 with hkdef
      have hk : k < h := by simp only [hkdef]; split_ifs <;> split_ifs at hc3' <;> omega
      have hσk : σ k = i.val := by simp only [hσdef, hkdef]; split_ifs <;> omega
      have e := hpair k hk
      simp only [hτdef] at e
      have hi' : i = ⟨σ k, hσN k hk⟩ := Fin.ext hσk.symm
      rw [← hi'] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'; omega
      · rw [e] at h'
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        simp only [hkdef] at h'
        split_ifs at h' <;> split_ifs at hc3' <;> omega
    · -- 汇
      have hsk : e1 + h + e2 + 1 ≤ i.val := by split_ifs at hc3' <;> omega
      set k := i.val - (e1 + h + e2 + 1) with hkdef
      have hk : k < h := by omega
      have hi' : i = ⟨τ k, hτN k hk⟩ := Fin.ext (by simp only [hτdef, hkdef]; omega)
      have e := hsink k hk
      rw [← hi'] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'
        simp only [hσdef] at e; split_ifs at e <;> omega
      · rw [e] at h'
        by_cases hl : i.val + 1 < 2 * h + e1 + e2 + 1
        · rw [Nat.mod_eq_of_lt hl] at h'
          simp only [hσdef] at h'; split_ifs at h' <;> omega
        · have : i.val + 1 = 2 * h + e1 + e2 + 1 := by omega
          rw [this, Nat.mod_self] at h'
          simp only [hσdef] at h'
          split_ifs at h' with hh1 <;> split_ifs at hc1' <;> omega
  · obtain ⟨o1, o2, o3⟩ := hσold k hk
    exact (h1 _ (hsrcR _ o1 o2 o3)).1
  · exact (h2 _ (hsnkR _ (hτold k hk))).1

/-- **负盘的翻转见证**（`eb`、`et` 可缺省；`x = v 0 = q_a`、`y = v t = q_b`，`a < b`）：对反向的 `E`、倒序的
边列（`u' j = v (t - j)`、`v' j = u (t - j)`）翻转，在 `x` 处劈开。 -/
theorem flip_witness_neg {n h e1 e2 a b : ℕ} (hab : a < b) (hbh : b < h) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (hn : n = 2 * h + e1 + e2) (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hsrc : ∀ i : Fin n, e1 ≤ i.val → i.val < e1 + h →
      (∃ w, E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    (hsnk : ∀ i : Fin n, e1 + h + e2 ≤ i.val →
      (∃ x, E x (D.t i)) ∧ ∀ w, ¬ E (D.t i) w)
    (hskip : ∀ i : Fin n, (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)) →
      (∀ w, ¬ E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    (hv0 : v 0 = D.t ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)
    (hvt : v t = D.t ⟨e1 + h + e2 + (h - 1 - b), by omega⟩) :
    ∃ p, ∃ hp : D.SplitOK ⟨e1 + h + e2 + (h - 1 - a), by omega⟩ p, ∃ (Q : Pairing (n + 1))
      (L : (D.splitEnd ⟨e1 + h + e2 + (h - 1 - a), by omega⟩ p hp).Linkage Q),
      (∀ k (hk : k < h), (Q.π ⟨e1 + k, by omega⟩).val =
        if h - 1 - k < h - 1 - b then e1 + h + e2 + (h - 1 - k)
        else e1 + h + e2 + (h - 1 - k) + 1) ∧
      (∀ i : Fin (n + 1), (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2) ∨
          i.val = e1 + h + e2 + (h - 1 - b)) → Q.π i = i) ∧
      Q.NonCrossing ∧ Q.leaves.card ≤ 3 ∧
      (∀ m (hm : m < h), ((L.path ⟨if m < h - 1 - b then e1 + h + e2 + m
          else e1 + h + e2 + m + 1, by split_ifs <;> omega⟩).map
          (D.splitProj ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)).IsChain
          (flipR (fun a b => E b a) (fun j => v (t - j)) (fun j => u (t - j)) t)) ∧
      (∀ k (hk : k < h), ((L.path ⟨e1 + k, by omega⟩).map
          (D.splitProj ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)).reverse.IsChain
          (flipR (fun a b => E b a) (fun j => v (t - j)) (fun j => u (t - j)) t)) := by
  subst hn
  set w₀ := e1 + h + e2 with hw₀
  set j : Fin (2 * h + e1 + e2) := ⟨w₀ + (h - 1 - a), by omega⟩ with hjdef
  set py := w₀ + (h - 1 - b) with hpy
  set E' : V → V → Prop := fun a b => E b a with hE'def
  set u' : ℕ → V := fun j => v (t - j) with hu'def
  set v' : ℕ → V := fun j => u (t - j) with hv'def
  set R := flipR E' u' v' t with hR
  have hvinj : ∀ i ≤ t, ∀ k ≤ t, v i = v k → i = k := fun i hi k hk e =>
    v_inj hinE hE hu hi hk e
  have hadjE' : ∀ a b, E' a b → D.Γ.adj a b := fun a b hab => D.Γ.adj_symm (hadjE _ _ hab)
  have htω : ∀ i, D.t i ≠ D.ω := fun i e => D.Γ.adj_irrefl _ (e ▸ D.t_adj i)
  have hωE' : ∀ a, ¬ E' a D.ω := by
    intro a ha
    obtain ⟨x, hx⟩ := (hbalE D.ω fun i e => htω i e).2 ⟨a, ha⟩
    exact hωE x hx
  have houtE' : ∀ a b c, E' a b → E' a c → b = c := fun a b c h1 h2 => hinE b c a h1 h2
  have hinE' : ∀ a b c, E' a c → E' b c → a = b := fun a b c h1 h2 => houtE c a b h1 h2
  have hbalE' : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E' x a) ↔ ∃ w, E' a w) :=
    fun a ha => (hbalE a ha).symm
  have hendE' : ∀ i, (∃ x, E' x (D.t i)) → ∀ w, ¬ E' (D.t i) w := by
    intro i ⟨x, hx⟩ w hw
    by_cases h1 : i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)
    · exact (hskip i h1).1 x hx
    by_cases h2 : e1 ≤ i.val ∧ i.val < e1 + h
    · exact (hsrc i h2.1 h2.2).2 w hw
    · exact (hsnk i (by omega)).2 x hx
  have hE' : ∀ k ≤ t, E' (u' k) (v' k) := fun k hk => hE (t - k) (by omega)
  have hu' : ∀ i ≤ t, ∀ k ≤ t, u' i = u' k → i = k := fun i hi k hk e => by
    have := hvinj (t - i) (by omega) (t - k) (by omega) e
    omega
  have hins' : ∀ k < t, u' (k + 1) ≠ v' k → D.Γ.adj (u' (k + 1)) (v' k) := by
    intro k hk hne
    have e : t - k = t - (k + 1) + 1 := by omega
    simp only [hu'def, hv'def] at hne ⊢
    rw [e] at hne ⊢
    exact D.Γ.adj_symm (hins _ (by omega) (Ne.symm hne))
  have hu0 : u' 0 = D.t ⟨py, by omega⟩ := by simp only [hu'def, Nat.sub_zero]; exact hvt
  have hut : u' t = D.t j := by simp only [hu'def, Nat.sub_self]; exact hv0
  have hy : ∀ x, ¬ E' x (u' t) := fun x hx =>
    (hsnk j (by simp [hjdef])).2 x (by rw [← hut]; exact hx)
  obtain ⟨p, hp, Q, L, h1, h2, h3⟩ :=
    flip_core D E' hadjE' hωE' houtE' hinE' hbalE' hendE' ht hE' hu' hins' hu0 hut hy
  have hRout_E : ∀ a w, R a w → ∃ w', E' a w' := fun a w h =>
    ((flip_out_iff hE' hu' ht a).1 ⟨w, h⟩).1
  have hRin_E : ∀ a c, R a c → ∃ x, E' x c := fun a c h =>
    ((flip_in_iff houtE' hinE' hE' hu' c).1 ⟨a, h⟩).1
  have hnone : ∀ k : Fin (2 * h + e1 + e2),
      (k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) ∨ k.val = py) →
      (∀ w, ¬ R (D.t k) w) ∧ ∀ a, ¬ R a (D.t k) := by
    intro k hk
    by_cases hky : k.val = py
    · have hk1 : k = ⟨py, by omega⟩ := Fin.ext hky
      rw [hk1, ← hu0]
      exact flip_u0 houtE' hinE' hE' hu' ht (fun x hx =>
        (hsnk ⟨py, by omega⟩ (by simp [hpy])).2 x (by rw [← hu0]; exact hx))
    · have hsk : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) := by omega
      exact ⟨fun w hw => by
        obtain ⟨w', hw'⟩ := hRout_E _ _ hw
        exact (hskip k hsk).2 w' hw', fun a ha => by
        obtain ⟨x, hx⟩ := hRin_E _ _ ha
        exact (hskip k hsk).1 x hx⟩
  have hsrcR : ∀ k : Fin (2 * h + e1 + e2), w₀ ≤ k.val → k.val ≠ py → ∃ w, R (D.t k) w := by
    intro k hk1 hky
    have hk2 := k.isLt
    by_cases hkh : k.val = w₀ + (h - 1 - a)
    · have hkj : k = j := Fin.ext hkh
      rw [hkj, ← hut]
      exact ⟨_, (flip_ut houtE' hinE' hE' hu' ht hy).2.1⟩
    · refine (flip_out_iff hE' hu' ht _).2 ⟨(hsnk k (by omega)).1, fun e => ?_, ?_⟩
      · have := congrArg Fin.val (D.t_inj (e.trans hu0))
        simp at this; omega
      · rintro ⟨i, hi, he, hl⟩
        have hE'' := hE' i (by omega)
        rw [← hl, ← he] at hE''
        exact (hsnk k (by omega)).2 (u' i) hE''
  have hsnkR : ∀ k : Fin (2 * h + e1 + e2), e1 ≤ k.val → k.val < e1 + h →
      ∃ a, R a (D.t k) := by
    intro k hk1 hk2
    refine (flip_in_iff houtE' hinE' hE' hu' _).2 ⟨(hsrc k hk1 hk2).1, ?_⟩
    rintro ⟨i, hi, he, hl⟩
    have hE'' := hE' (i + 1) (by omega)
    rw [hl, ← he] at hE''
    exact (hsrc k hk1 hk2).2 (v' (i + 1)) hE''
  have hRout_k : ∀ k : Fin (2 * h + e1 + e2), (∃ w, R (D.t k) w) →
      w₀ ≤ k.val ∧ k.val ≠ py := by
    intro k ⟨w, hw⟩
    obtain ⟨⟨w', hw'⟩, hne0, -⟩ := (flip_out_iff hE' hu' ht _).1 ⟨w, hw⟩
    have hk1 : k.val ≠ py := fun e => hne0 (by rw [hu0]; congr 1; exact Fin.ext e)
    refine ⟨?_, hk1⟩
    by_contra hc
    by_cases h1 : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)
    · exact (hskip k h1).2 w' hw'
    · exact (hsrc k (by omega) (by omega)).2 w' hw'
  have hidx : ∀ i : Fin (2 * h + e1 + e2 + 1),
      (splitIdx j i).val = if i.val ≤ w₀ + (h - 1 - a) then i.val else i.val - 1 :=
    fun i => wm_idx j i
  set σ : ℕ → ℕ := fun k => e1 + k with hσdef
  set τ : ℕ → ℕ := fun m => if m < h - 1 - b then w₀ + m else w₀ + m + 1 with hτdef
  have hσN : ∀ k, k < h → σ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hσdef]; omega
  have hτN : ∀ m, m < h → τ m < 2 * h + e1 + e2 + 1 := fun m hm => by
    simp only [hτdef]; split_ifs <;> omega
  have hτold : ∀ m (hm : m < h), w₀ ≤ (splitIdx j ⟨τ m, hτN m hm⟩).val ∧
      (splitIdx j ⟨τ m, hτN m hm⟩).val ≠ py := by
    intro m hm
    rw [hidx]
    simp only [hτdef]
    split_ifs <;> omega
  have hmap : ∀ k (hk : k < h), ∃ m, m < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ m := by
    intro k hk
    have hold : (splitIdx j ⟨σ k, hσN k hk⟩).val = e1 + k := by
      rw [hidx]; simp only [hσdef]; split_ifs <;> omega
    obtain ⟨-, w', hw'⟩ := h2 ⟨σ k, hσN k hk⟩ (hsnkR _ (by rw [hold]; omega) (by rw [hold]; omega))
    have h4 := hRout_k _ ⟨w', hw'⟩
    have h5 := hidx (Q.π ⟨σ k, hσN k hk⟩)
    have := (Q.π ⟨σ k, hσN k hk⟩).isLt
    set np := (Q.π ⟨σ k, hσN k hk⟩).val with hnp
    refine ⟨if np < py then np - w₀ else np - w₀ - 1, ?_, ?_⟩
    · split_ifs at h5 <;> (repeat' split_ifs) <;> omega
    · simp only [hτdef]
      split_ifs at h5 <;> (repeat' split_ifs) <;> omega
  have hnc := L.nonCrossing
  have hpair := ws_pair_gen Q hnc h σ τ
    (fun k k' hkk hk' => by simp only [hσdef]; omega)
    (fun k k' hkk hk' => by simp only [hτdef]; split_ifs <;> omega)
    (fun k k' hk hk' => by simp only [hσdef, hτdef]; split_ifs <;> omega) hσN hmap
  have hfix : ∀ i : Fin (2 * h + e1 + e2 + 1), (i.val < e1 ∨
      (e1 + h ≤ i.val ∧ i.val < e1 + h + e2) ∨ i.val = py) → Q.π i = i := by
    intro i hi
    have hk := hidx i
    have hk3 : (splitIdx j i).val < e1 ∨ (e1 + h ≤ (splitIdx j i).val ∧
        (splitIdx j i).val < e1 + h + e2) ∨ (splitIdx j i).val = py := by
      split_ifs at hk <;> omega
    exact h3 i (hnone _ hk3).1 (hnone _ hk3).2
  have hupper : ∀ m (hm : m < h), (Q.π ⟨τ m, hτN m hm⟩).val = σ (h - 1 - m) := by
    intro m hm
    have e := hpair (h - 1 - m) (by omega)
    rw [show h - 1 - (h - 1 - m) = m by omega] at e
    have e2' : Q.π ⟨σ (h - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2', Q.invol]
  refine ⟨p, hp, Q, L, fun k hk => ?_, hfix, hnc, ?_, fun m hm => ?_, fun k hk => ?_⟩
  · have e := hpair k hk
    simp only [hτdef] at e
    exact e
  · refine wm_leaves Q ⟨if e1 = 1 then 0 else 2 * h + e1 + e2, by split_ifs <;> omega⟩
      ⟨py, by omega⟩ ⟨if e2 = 1 then e1 + h else e1 + h - 1, by split_ifs <;> omega⟩
      fun i hc1 hc2 hc3 => ?_
    have hc1' : i.val ≠ (if e1 = 1 then 0 else 2 * h + e1 + e2) := fun e => hc1 (Fin.ext e)
    have hc2' : i.val ≠ py := fun e => hc2 (Fin.ext e)
    have hc3' : i.val ≠ (if e2 = 1 then e1 + h else e1 + h - 1) := fun e => hc3 (Fin.ext e)
    have hiN := i.isLt
    by_cases hlo : i.val < e1 + h
    · -- 下段（`p`）
      have he1i : e1 ≤ i.val := by split_ifs at hc1' <;> omega
      have hk : i.val - e1 < h := by omega
      have hi' : i = ⟨σ (i.val - e1), hσN _ hk⟩ := Fin.ext (by simp only [hσdef]; omega)
      have e := hpair (i.val - e1) hk
      rw [← hi'] at e
      simp only [hτdef] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'
        split_ifs at e <;> omega
      · rw [e] at h'
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        split_ifs at h' <;> split_ifs at hc3' <;> omega
    · -- 上段
      have hsk : w₀ ≤ i.val := by split_ifs at hc3' <;> omega
      set m := if i.val < py then i.val - w₀ else i.val - w₀ - 1 with hmdef
      have hm : m < h := by simp only [hmdef]; split_ifs <;> omega
      have hi' : i = ⟨τ m, hτN m hm⟩ := Fin.ext (by
        simp only [hτdef, hmdef]; (repeat' split_ifs) <;> omega)
      have e := hupper m hm
      rw [← hi'] at e
      simp only [hσdef] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'; omega
      · rw [e] at h'
        by_cases hl : i.val + 1 < 2 * h + e1 + e2 + 1
        · rw [Nat.mod_eq_of_lt hl] at h'; omega
        · have : i.val + 1 = 2 * h + e1 + e2 + 1 := by omega
          rw [this, Nat.mod_self] at h'
          simp only [hmdef] at h'
          split_ifs at h' <;> split_ifs at hc1' <;> omega
  · obtain ⟨o1, o2⟩ := hτold m hm
    have := (h1 _ (hsrcR _ o1 o2)).1
    simpa only [hτdef] using this
  · have hold : (splitIdx j ⟨e1 + k, by omega⟩).val = e1 + k := by
      rw [hidx]; simp only [Fin.val_mk]; split_ifs <;> omega
    exact (h2 ⟨e1 + k, by omega⟩ (hsnkR _ (by rw [hold]; omega) (by rw [hold]; omega))).1

end GNW.FiveW
