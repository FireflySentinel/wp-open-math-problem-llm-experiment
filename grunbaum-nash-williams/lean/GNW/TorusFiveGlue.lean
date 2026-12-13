module

public import GNW.TorusHamilton
public import GNW.Embedding

@[expose] public section

/-!
# 两盘接线与保留边粘回成 Hamilton 圈（PROOF.md 5.5 末尾）

原图 `G` 中给一族“块”`pc c`（`c : ι`）：每块是 `G` 中从 `st c` 到 `en c` 的简单路（顶点表，两端不同）。
在 5.5 里，块就是两个盘的接线投影回 `G` 的路（每个非不动的配对取一条），以及保留下来的原圈边（各是两点的表）。

* `fg_isHamiltonian_of_pieces`：若
  - 一个点在两块里出现，它就是这两块的端点（内点只在一块里）；
  - 每个块端所在的点恰是两块的端点；
  - 所有点在“同在一块”关系下与 `x₀` 相连；
  - `G` 至少三个点，
  则各块的边构成的子图每点度数 2、连通，`G` 有 Hamilton 圈。
  内点的两个邻点是它在所在块里的前后两点；端点的两个邻点各来自以它为端的两块。两者若重合，
  这两块都只有两点、端点相同，它们在“同在一块”关系下自成一类，与连通和至少三个点矛盾。
* `fg_chain`：5.5 的“只有一个圈”。行 `i ≤ m` 上四个点 `pp i, qp i, pm i, qm i`（`p_i^+, q_i^+, p_i^-, q_i^-`），
  两段连接 `qp i ≈ pm i`（`a_i`）、`qm i ≈ pp i`（`b_i`），正盘 `pp (i+1) ≈ qp i`，负盘 `pm (i+1) ≈ qm i` 与
  `pm 0 ≈ qm 0`，则这些点全部相连。
* `fg_walk`：沿一行走：从每个结点都能跳到不超过终点的后一个结点并相连，则每个结点与终点相连。
* `fg_isHamiltonian_of_rows`：把上面合起来。
-/

set_option linter.unusedSectionVars false

namespace GNW

open SimpleGraph

/-! ## 表中的相邻 -/

section ListAdj

variable {α : Type*}

/-- `a, b` 在表 `l` 中相邻，`a` 在前。 -/
def fgAdjIn (l : List α) (a b : α) : Prop :=
  ∃ i, ∃ h : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b

lemma fg_head_idx {l : List α} {x : α} (hh : l.head? = some x) :
    ∃ h : 0 < l.length, l[0] = x := by
  rw [List.head?_eq_getElem?] at hh
  exact List.getElem?_eq_some_iff.1 hh

lemma fg_last_idx {l : List α} {y : α} (hl : l.getLast? = some y) :
    ∃ h : l.length - 1 < l.length, l[l.length - 1] = y := by
  rw [List.getLast?_eq_getElem?] at hl
  exact List.getElem?_eq_some_iff.1 hl

lemma fg_head_mem {l : List α} {x : α} (hh : l.head? = some x) : x ∈ l := by
  obtain ⟨h, hx⟩ := fg_head_idx hh
  rw [← hx]
  exact List.getElem_mem h

lemma fg_last_mem {l : List α} {y : α} (hl : l.getLast? = some y) : y ∈ l := by
  obtain ⟨h, hy⟩ := fg_last_idx hl
  rw [← hy]
  exact List.getElem_mem h

lemma fg_mem_of_adjIn {l : List α} {a b : α} (h : fgAdjIn l a b) : a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, ha, hb⟩ := h
  rw [← ha, ← hb]
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

lemma fg_ne_of_adjIn {l : List α} (hnd : l.Nodup) {a b : α} (h : fgAdjIn l a b) : a ≠ b := by
  obtain ⟨i, hi, ha, hb⟩ := h
  intro hab
  have := (hnd.getElem_inj_iff).1 (ha.trans (hab.trans hb.symm))
  omega

lemma fg_pred_unique {l : List α} (hnd : l.Nodup) {a a' v : α} (h : fgAdjIn l a v)
    (h' : fgAdjIn l a' v) : a' = a := by
  obtain ⟨i, hi, ha, hv⟩ := h
  obtain ⟨j, hj, ha', hv'⟩ := h'
  have hij : j + 1 = i + 1 := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  obtain rfl : j = i := by omega
  exact ha'.symm.trans ha

lemma fg_succ_unique {l : List α} (hnd : l.Nodup) {v b b' : α} (h : fgAdjIn l v b)
    (h' : fgAdjIn l v b') : b' = b := by
  obtain ⟨i, hi, hv, hb⟩ := h
  obtain ⟨j, hj, hv', hb'⟩ := h'
  obtain rfl : j = i := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  exact hb'.symm.trans hb

lemma fg_pred_ne_succ {l : List α} (hnd : l.Nodup) {a v b : α} (h : fgAdjIn l a v)
    (h' : fgAdjIn l v b) : a ≠ b := by
  obtain ⟨i, hi, ha, hv⟩ := h
  obtain ⟨j, hj, hv', hb⟩ := h'
  have hij : j = i + 1 := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  intro hab
  have := (hnd.getElem_inj_iff).1 (ha.trans (hab.trans hb.symm))
  omega

lemma fg_not_adjIn_head {l : List α} (hnd : l.Nodup) {a v : α} (hh : l.head? = some v) :
    ¬ fgAdjIn l a v := by
  rintro ⟨i, hi, -, hv⟩
  obtain ⟨h0, h0v⟩ := fg_head_idx hh
  have := (hnd.getElem_inj_iff).1 (hv.trans h0v.symm)
  omega

lemma fg_not_adjIn_last {l : List α} (hnd : l.Nodup) {v b : α} (hl : l.getLast? = some v) :
    ¬ fgAdjIn l v b := by
  rintro ⟨i, hi, hv, -⟩
  obtain ⟨h1, h1v⟩ := fg_last_idx hl
  have := (hnd.getElem_inj_iff).1 (hv.trans h1v.symm)
  omega

lemma fg_exists_pred {l : List α} {v x : α} (hv : v ∈ l) (hh : l.head? = some x) (hne : v ≠ x) :
    ∃ a, fgAdjIn l a v := by
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨h0, h0x⟩ := fg_head_idx hh
  cases k with
  | zero => exact absurd (hkv.symm.trans h0x) hne
  | succ j => exact ⟨l[j], j, hk, rfl, hkv⟩

lemma fg_exists_succ {l : List α} {v y : α} (hv : v ∈ l) (hl : l.getLast? = some y) (hne : v ≠ y) :
    ∃ b, fgAdjIn l v b := by
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨h1, h1y⟩ := fg_last_idx hl
  have hk1 : k + 1 < l.length := by
    by_contra hc
    obtain rfl : k = l.length - 1 := by omega
    exact hne (hkv.symm.trans h1y)
  exact ⟨l[k + 1], k, hk1, hkv, rfl⟩

/-- 两端相邻的简单路只有这两点。 -/
lemma fg_sub_core {l : List α} (hnd : l.Nodup) {x y a b : α} (hh : l.head? = some x)
    (hl : l.getLast? = some y) (hadj : fgAdjIn l a b) (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) :
    ∀ z ∈ l, z = a ∨ z = b := by
  obtain ⟨i, hi, hia, hib⟩ := hadj
  obtain ⟨h0, h0x⟩ := fg_head_idx hh
  obtain ⟨h1, h1y⟩ := fg_last_idx hl
  have hi1 : i + 1 = l.length - 1 := by
    rcases hb with hb | hb
    · rw [hb] at hib
      have := (hnd.getElem_inj_iff).1 (hib.trans h0x.symm)
      omega
    · rw [hb] at hib
      exact (hnd.getElem_inj_iff).1 (hib.trans h1y.symm)
  have hi0 : i = 0 := by
    rcases ha with ha | ha
    · rw [ha] at hia
      exact (hnd.getElem_inj_iff).1 (hia.trans h0x.symm)
    · rw [ha] at hia
      have := (hnd.getElem_inj_iff).1 (hia.trans h1y.symm)
      omega
  intro z hz
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hz
  rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
  · exact Or.inl (hkz.symm.trans hia)
  · exact Or.inr (hkz.symm.trans hib)

lemma fg_sub_of_adj_ends {l : List α} (hnd : l.Nodup) {x y a b : α} (hh : l.head? = some x)
    (hl : l.getLast? = some y) (hadj : fgAdjIn l a b ∨ fgAdjIn l b a) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) : ∀ z ∈ l, z = a ∨ z = b := by
  rcases hadj with h | h
  · exact fg_sub_core hnd hh hl h ha hb
  · intro z hz
    exact (fg_sub_core hnd hh hl h hb ha z hz).symm

lemma fg_rtg_symm {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

end ListAdj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 四连通图至少三个点。 -/
theorem fg_two_lt_card {G : SimpleGraph V} (h4 : G.IsKVertexConnected 4) :
    2 < Fintype.card V := by
  have h := h4.1
  rw [ENat.card_eq_coe_fintype_card] at h
  have : 4 < Fintype.card V := by exact_mod_cast h
  omega

lemma fg_ncard_two {H : SimpleGraph V} {v a b : V} (hab : a ≠ b) (ha : H.Adj v a)
    (hb : H.Adj v b) (hall : ∀ u, H.Adj v u → u = a ∨ u = b) : (H.neighborSet v).ncard = 2 := by
  have : H.neighborSet v = {a, b} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact hall u
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  rw [this, Set.ncard_pair hab]

/-- **粘回**：块的边构成的子图每点度数 2、连通，于是 `G` 有 Hamilton 圈。 -/
theorem fg_isHamiltonian_of_pieces (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {ι : Type*} (pc : ι → List V) (st en : ι → V)
    (hpc : ∀ c, (pc c).IsChain G.Adj ∧ (pc c).Nodup ∧ (pc c).head? = some (st c) ∧
      (pc c).getLast? = some (en c) ∧ st c ≠ en c)
    (hinner : ∀ c c' v, c' ≠ c → v ∈ pc c → v ∈ pc c' → v = st c ∨ v = en c)
    (hend : ∀ c v, (v = st c ∨ v = en c) → ∃ c', c' ≠ c ∧ (v = st c' ∨ v = en c') ∧
      ∀ c'', (v = st c'' ∨ v = en c'') → c'' = c ∨ c'' = c')
    (x₀ : V) (hconn : ∀ v, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) x₀ v) :
    G.IsHamiltonian := by
  classical
  have hSPsymm : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → ∃ c, b ∈ pc c ∧ a ∈ pc c :=
    fun a b ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩
  obtain ⟨H, hHadj⟩ : ∃ H : SimpleGraph V, ∀ a b, H.Adj a b ↔ a ≠ b ∧
      ((∃ c, fgAdjIn (pc c) a b) ∨ ∃ c, fgAdjIn (pc c) b a) :=
    ⟨SimpleGraph.fromRel (fun a b => ∃ c, fgAdjIn (pc c) a b),
      fun a b => SimpleGraph.fromRel_adj _ a b⟩
  -- `H ≤ G`
  have hHG : H ≤ G := by
    intro a b hab
    rcases ((hHadj a b).1 hab).2 with ⟨c, i, hi, ha, hb⟩ | ⟨c, i, hi, ha, hb⟩
    · rw [← ha, ← hb]
      exact (hpc c).1.getElem i hi
    · rw [← ha, ← hb]
      exact ((hpc c).1.getElem i hi).symm
  -- 块内相连
  have hstepH : ∀ c i (hi : i + 1 < (pc c).length), H.Adj (pc c)[i] (pc c)[i + 1] := by
    intro c i hi
    exact (hHadj _ _).2 ⟨fg_ne_of_adjIn (hpc c).2.1 ⟨i, hi, rfl, rfl⟩,
      Or.inl ⟨c, i, hi, rfl, rfl⟩⟩
  have hreach0 : ∀ c i (hi : i < (pc c).length),
      H.Reachable ((pc c)[0]'(by omega)) ((pc c)[i]) := by
    intro c i
    induction i with
    | zero => intro hi; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (hstepH c i hi).reachable
  have hreachSP : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → H.Reachable a b := by
    rintro a b ⟨c, ha, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    exact (hreach0 c i hi).symm.trans (hreach0 c j hj)
  have hconnH : H.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable H).2 ⟨x₀, fun v => ?_⟩
    have hv := hconn v
    induction hv with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih => exact ih.trans (hreachSP _ _ hab)
  -- 每点都在某块里
  have hmem₀ : ∃ c, x₀ ∈ pc c := by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x₀
    rcases Relation.ReflTransGen.cases_head (hconn w) with h | ⟨y, ⟨c, hc, -⟩, -⟩
    · exact absurd h.symm hw
    · exact ⟨c, hc⟩
  have hcover : ∀ v, ∃ c, v ∈ pc c := by
    intro v
    rcases Relation.ReflTransGen.cases_tail (hconn v) with h | ⟨y, -, c, -, hc⟩
    · rw [h]; exact hmem₀
    · exact ⟨c, hc⟩
  -- 每点度数 2
  have h2 : ∀ v, (H.neighborSet v).ncard = 2 := by
    intro v
    by_cases hin : ∃ c, v ∈ pc c ∧ v ≠ st c ∧ v ≠ en c
    · -- 内点：只在一块里，邻点是前后两点
      obtain ⟨c, hv, hvs, hve⟩ := hin
      obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
      obtain ⟨a, ha⟩ := fg_exists_pred hv hh hvs
      obtain ⟨b, hb⟩ := fg_exists_succ hv hl hve
      have honly : ∀ c', v ∈ pc c' → c' = c := by
        intro c' hv'
        by_contra hne
        rcases hinner c c' v hne hv hv' with h | h
        · exact hvs h
        · exact hve h
      refine fg_ncard_two (fg_pred_ne_succ hnd ha hb) ?_ ?_ ?_
      · exact (hHadj _ _).2 ⟨(fg_ne_of_adjIn hnd ha).symm, Or.inr ⟨c, ha⟩⟩
      · exact (hHadj _ _).2 ⟨fg_ne_of_adjIn hnd hb, Or.inl ⟨c, hb⟩⟩
      · intro u hu
        rcases ((hHadj _ _).1 hu).2 with ⟨c', h'⟩ | ⟨c', h'⟩
        · obtain rfl := honly c' (fg_mem_of_adjIn h').1
          exact Or.inr (fg_succ_unique hnd hb h')
        · obtain rfl := honly c' (fg_mem_of_adjIn h').2
          exact Or.inl (fg_pred_unique hnd ha h')
    · -- 端点：恰两块以它为端
      have hE : ∀ c, v ∈ pc c → v = st c ∨ v = en c := by
        intro c hv
        by_contra h
        exact hin ⟨c, hv, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      obtain ⟨c₁, hv₁⟩ := hcover v
      have he₁ := hE c₁ hv₁
      obtain ⟨c₂, hc₂, he₂, huniq⟩ := hend c₁ v he₁
      have hnb : ∀ c, (v = st c ∨ v = en c) → ∃ u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) ∧
          ∀ u', (fgAdjIn (pc c) v u' ∨ fgAdjIn (pc c) u' v) → u' = u := by
        intro c hc
        obtain ⟨-, hnd, hh, hl, hse⟩ := hpc c
        rcases hc with hc | hc
        · have hh' : (pc c).head? = some v := by rw [hc]; exact hh
          have hve : v ≠ en c := by rw [hc]; exact hse
          obtain ⟨u, hu⟩ := fg_exists_succ (fg_head_mem hh') hl hve
          refine ⟨u, Or.inl hu, ?_⟩
          rintro u' (h' | h')
          · exact fg_succ_unique hnd hu h'
          · exact absurd h' (fg_not_adjIn_head hnd hh')
        · have hl' : (pc c).getLast? = some v := by rw [hc]; exact hl
          have hvs : v ≠ st c := by rw [hc]; exact hse.symm
          obtain ⟨u, hu⟩ := fg_exists_pred (fg_last_mem hl') hh hvs
          refine ⟨u, Or.inr hu, ?_⟩
          rintro u' (h' | h')
          · exact absurd h' (fg_not_adjIn_last hnd hl')
          · exact fg_pred_unique hnd hu h'
      obtain ⟨u₁, hu₁, hU₁⟩ := hnb c₁ he₁
      obtain ⟨u₂, hu₂, hU₂⟩ := hnb c₂ he₂
      have hpcs : ∀ c, v ∈ pc c → c = c₁ ∨ c = c₂ := fun c hv => huniq c (hE c hv)
      have hadjv : ∀ c u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) → H.Adj v u := by
        intro c u h
        rcases h with h | h
        · exact (hHadj _ _).2 ⟨fg_ne_of_adjIn (hpc c).2.1 h, Or.inl ⟨c, h⟩⟩
        · exact (hHadj _ _).2 ⟨(fg_ne_of_adjIn (hpc c).2.1 h).symm, Or.inr ⟨c, h⟩⟩
      have hmemu : ∀ c u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) → u ∈ pc c := by
        intro c u h
        rcases h with h | h
        · exact (fg_mem_of_adjIn h).2
        · exact (fg_mem_of_adjIn h).1
      have hne12 : u₁ ≠ u₂ := by
        intro h12
        rw [← h12] at hu₂
        have hw₁ : u₁ ∈ pc c₁ := hmemu c₁ u₁ hu₁
        have hw₂ : u₁ ∈ pc c₂ := hmemu c₂ u₁ hu₂
        have hwe₁ : u₁ = st c₁ ∨ u₁ = en c₁ := hinner c₁ c₂ u₁ hc₂ hw₁ hw₂
        have hwe₂ : u₁ = st c₂ ∨ u₁ = en c₂ := hinner c₂ c₁ u₁ (Ne.symm hc₂) hw₂ hw₁
        -- 两块都只含 `v, u₁`
        have hsub : ∀ c, (c = c₁ ∨ c = c₂) → ∀ y ∈ pc c, y = v ∨ y = u₁ := by
          rintro c (rfl | rfl) y hy
          · obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
            exact fg_sub_of_adj_ends hnd hh hl hu₁ he₁ hwe₁ y hy
          · obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
            exact fg_sub_of_adj_ends hnd hh hl hu₂ he₂ hwe₂ y hy
        -- `{v, u₁}` 在同块关系下封闭
        have hcl : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → (a = v ∨ a = u₁) → (b = v ∨ b = u₁) := by
          rintro a b ⟨c, ha, hb⟩ hav
          have hc : c = c₁ ∨ c = c₂ := by
            rcases hav with hav | hav
            · rw [hav] at ha
              exact hpcs c ha
            · rw [hav] at ha
              by_cases hcc : c = c₁
              · exact Or.inl hcc
              · have hwc : u₁ = st c ∨ u₁ = en c := hinner c c₁ u₁ (Ne.symm hcc) ha hw₁
                obtain ⟨c', -, -, hu'⟩ := hend c₁ u₁ hwe₁
                rcases hu' c₂ hwe₂ with h | h
                · exact absurd h hc₂
                · rcases hu' c hwc with h' | h'
                  · exact absurd h' hcc
                  · exact Or.inr (h'.trans h.symm)
          exact hsub c hc b hb
        have hall : ∀ y, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v y →
            y = v ∨ y = u₁ := by
          intro y hy
          induction hy with
          | refl => exact Or.inl rfl
          | tail _ hab ih => exact hcl _ _ hab ih
        have hvx : Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v x₀ :=
          fg_rtg_symm (R := fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) hSPsymm (hconn v)
        have hsubV : (Finset.univ : Finset V) ⊆ {v, u₁} := by
          intro y _
          rcases hall y (hvx.trans (hconn y)) with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hle := Finset.card_le_card hsubV
        rw [Finset.card_univ] at hle
        have h2' : ({v, u₁} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      refine fg_ncard_two hne12 (hadjv c₁ u₁ hu₁) (hadjv c₂ u₂ hu₂) ?_
      intro u hu
      rcases ((hHadj _ _).1 hu).2 with ⟨c, h⟩ | ⟨c, h⟩
      · rcases hpcs c (fg_mem_of_adjIn h).1 with rfl | rfl
        · exact Or.inl (hU₁ u (Or.inl h))
        · exact Or.inr (hU₂ u (Or.inl h))
      · rcases hpcs c (fg_mem_of_adjIn h).2 with rfl | rfl
        · exact Or.inl (hU₁ u (Or.inr h))
        · exact Or.inr (hU₂ u (Or.inr h))
  exact isHamiltonian_of_twoRegular G H hHG h2 hconnH

/-- **只有一个圈**（连通部分）。`R` 对称。 -/
theorem fg_chain {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {m : ℕ}
    (pp qp pm qm : ℕ → α)
    (harcA : ∀ i ≤ m, Relation.ReflTransGen R (qp i) (pm i))
    (harcB : ∀ i ≤ m, Relation.ReflTransGen R (qm i) (pp i))
    (hplus : ∀ i < m, Relation.ReflTransGen R (pp (i + 1)) (qp i))
    (hminus : ∀ i < m, Relation.ReflTransGen R (pm (i + 1)) (qm i))
    (hzero : Relation.ReflTransGen R (pm 0) (qm 0)) :
    ∀ i ≤ m, Relation.ReflTransGen R (pp 0) (pp i) ∧ Relation.ReflTransGen R (pp 0) (qp i) ∧
      Relation.ReflTransGen R (pp 0) (pm i) ∧ Relation.ReflTransGen R (pp 0) (qm i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : Relation.ReflTransGen R (pp 0) (qm 0) := fg_rtg_symm hR (harcB 0 (Nat.zero_le _))
    have h2 : Relation.ReflTransGen R (pp 0) (pm 0) := h1.trans (fg_rtg_symm hR hzero)
    have h3 : Relation.ReflTransGen R (pp 0) (qp 0) :=
      h2.trans (fg_rtg_symm hR (harcA 0 (Nat.zero_le _)))
    exact ⟨Relation.ReflTransGen.refl, h3, h2, h1⟩
  | succ i ih =>
    intro hi
    obtain ⟨-, hqp, -, hqm⟩ := ih (by omega)
    have h1 : Relation.ReflTransGen R (pp 0) (pp (i + 1)) :=
      hqp.trans (fg_rtg_symm hR (hplus i (by omega)))
    have h2 : Relation.ReflTransGen R (pp 0) (pm (i + 1)) :=
      hqm.trans (fg_rtg_symm hR (hminus i (by omega)))
    have h3 : Relation.ReflTransGen R (pp 0) (qm (i + 1)) :=
      h1.trans (fg_rtg_symm hR (harcB (i + 1) hi))
    have h4 : Relation.ReflTransGen R (pp 0) (qp (i + 1)) :=
      h2.trans (fg_rtg_symm hR (harcA (i + 1) hi))
    exact ⟨h1, h4, h2, h3⟩

/-- **沿一行走**。 -/
theorem fg_walk {α : Type*} {R : α → α → Prop} (f : ℕ → α) (Node : ℕ → Prop) {b : ℕ}
    (hstep : ∀ s, Node s → s < b →
      ∃ s', s < s' ∧ s' ≤ b ∧ Node s' ∧ Relation.ReflTransGen R (f s) (f s')) :
    ∀ s, Node s → s ≤ b → Relation.ReflTransGen R (f s) (f b) := by
  have key : ∀ n, ∀ s, b - s ≤ n → Node s → s ≤ b → Relation.ReflTransGen R (f s) (f b) := by
    intro n
    induction n with
    | zero =>
      intro s hn _ hsb
      obtain rfl : s = b := by omega
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro s hn hs hsb
      rcases Nat.lt_or_ge s b with hlt | hge
      · obtain ⟨s', hss', hs'b, hN, hR⟩ := hstep s hs hlt
        exact hR.trans (ih s' (by omega) hN hs'b)
      · obtain rfl : s = b := by omega
        exact Relation.ReflTransGen.refl
  intro s hs hsb
  exact key _ s le_rfl hs hsb

/-- **5.5 的粘回**：块的条件同 `fg_isHamiltonian_of_pieces`，连通由各行的连接、两盘的配对与
“每点连到某行的四个点之一”给出。 -/
theorem fg_isHamiltonian_of_rows (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {ι : Type*} (pc : ι → List V) (st en : ι → V)
    (hpc : ∀ c, (pc c).IsChain G.Adj ∧ (pc c).Nodup ∧ (pc c).head? = some (st c) ∧
      (pc c).getLast? = some (en c) ∧ st c ≠ en c)
    (hinner : ∀ c c' v, c' ≠ c → v ∈ pc c → v ∈ pc c' → v = st c ∨ v = en c)
    (hend : ∀ c v, (v = st c ∨ v = en c) → ∃ c', c' ≠ c ∧ (v = st c' ∨ v = en c') ∧
      ∀ c'', (v = st c'' ∨ v = en c'') → c'' = c ∨ c'' = c')
    {m : ℕ} (pp qp pm qm : ℕ → V)
    (harcA : ∀ i ≤ m, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (qp i) (pm i))
    (harcB : ∀ i ≤ m, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (qm i) (pp i))
    (hplus : ∀ i < m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pp (i + 1)) (qp i))
    (hminus : ∀ i < m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pm (i + 1)) (qm i))
    (hzero : Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pm 0) (qm 0))
    (hall : ∀ v, ∃ i ≤ m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (pp i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (qp i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (pm i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (qm i)) :
    G.IsHamiltonian := by
  have hsymm : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → ∃ c, b ∈ pc c ∧ a ∈ pc c :=
    fun a b ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩
  have hch := fg_chain (R := fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) hsymm pp qp pm qm harcA harcB
    hplus hminus hzero
  refine fg_isHamiltonian_of_pieces G hV pc st en hpc hinner hend (pp 0) fun v => ?_
  obtain ⟨i, hi, h | h | h | h⟩ := hall v
  · exact (hch i hi).1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.2.1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.2.2.trans (fg_rtg_symm hsymm h)

end GNW
