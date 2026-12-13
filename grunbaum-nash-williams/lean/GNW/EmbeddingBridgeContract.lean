module

public import GNW.EmbeddingBridgeGrid

@[expose] public section

/-!
# 环面网格的收缩子式可以画在环面上

**网格模型**（`GridModel G N`）：把 `N × N` 环面网格的格点分成以 `V` 为下标的块 `part`，
每块在网格里连通，`G` 的每条边 `uv` 都有一条网格边连着块 `u` 与块 `v`。也就是说 `G` 是网格的
收缩子式。

**定理**（`isToroidal_of_gridModel`）：有网格模型（`N ≥ 2`，`V` 至少两个顶点）的图 `G` 能画在环面上。

做法（全在网格的组合地图 `gridMap` 上）：

1. 在每块里取一棵生成树（`FState` 的逐步加边）：`τ = gσ * ∏ swap (x, gα x)`，`τ` 的圈恰是各块
   （`fstate_sc_iff`）。森林半边集合 `F` 满足 `|F| + 2 · #圈(τ) = 2 · |格点|`。
2. 收缩森林：在 `F` 之外的半边上，旋转取 `τ` 跳过 `F` 的首次返回（`remL τ F`），面置换就是
   `gridMap.φ` 跳过 `F` 的首次返回；`gridMap` 的每个面（单位方格）都有不在 `F` 里的半边，
   所以收缩后面数仍是 `|格点|`。
3. 块内剩下的半边（收缩后的自环）与平行边用 `exists_rotation_euler_of_cover'` 删去，
   得到商图 `quotGraph part` 的旋转系统，Euler 示性数 `≥ 0`。
-/

open Equiv Function

namespace GNW.Bridge

set_option linter.unusedSectionVars false

variable {N : ℕ} [NeZero N] {V : Type*}

/-! ## 生成森林 -/

section Forest

variable (part : GPt N → V)

/-- 逐步加森林边时的状态：`F` 是已加的半边，`τ = gσ * ∏ swap`。 -/
structure FState (F : Finset (GDart N)) (τ : Perm (GDart N)) : Prop where
  τ_apply : ∀ z, τ z = gσ N (if z ∈ F then gα N z else z)
  α_mem : ∀ z ∈ F, gα N z ∈ F
  part_eq : ∀ z ∈ F, part z.1 = part (gα N z).1
  sc_base : ∀ z, τ.SameCycle z (z.1, 0)
  sc_part : ∀ z w, τ.SameCycle z w → part z.1 = part w.1
  card : F.card + 2 * numCycles τ = 2 * Nat.card (GPt N)

lemma fstate_empty : FState part ∅ (gσ N) where
  τ_apply := fun z => by simp
  α_mem := by simp
  part_eq := by simp
  sc_base := fun z => (gσ_sameCycle_iff N _ _).2 rfl
  sc_part := fun z w h => by rw [(gσ_sameCycle_iff N _ _).1 h]
  card := by rw [Finset.card_empty, numCycles_gσ]; ring

lemma fstate_step {F : Finset (GDart N)} {τ : Perm (GDart N)} (h : FState part F τ)
    {x : GDart N} (hx : part x.1 = part (gα N x).1) (hsc : ¬ τ.SameCycle x (gα N x)) :
    FState part (insert x (insert (gα N x) F)) (τ * swap x (gα N x)) ∧
      numCycles (τ * swap x (gα N x)) + 1 = numCycles τ := by
  have hxF : x ∉ F := by
    intro hxF
    apply hsc
    have h1 : τ x = gσ N (gα N x) := by rw [h.τ_apply, if_pos hxF]
    have h2 : τ.SameCycle x (τ x) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have h3 : τ.SameCycle (gσ N (gα N x)) ((gα N x).1, 0) := h.sc_base _
    have h4 := h.sc_base (gα N x)
    rw [h1] at h2
    exact h2.trans (h3.trans h4.symm)
  have hαxF : gα N x ∉ F := by
    intro h'
    apply hxF
    have := h.α_mem _ h'
    rwa [gα_gα] at this
  have hne : x ≠ gα N x := fun e => (gridMap N).α_ne x e.symm
  have key := sameCycle_mul_swap_iff_of_not hsc
  have mem : ∀ z, z ∈ insert x (insert (gα N x) F) ↔ z = x ∨ z = gα N x ∨ z ∈ F := by simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, numCycles_mul_swap_of_not_sameCycle hsc⟩
  · intro z
    rw [Perm.mul_apply]
    by_cases h1 : z = x
    · subst h1
      rw [swap_apply_left, h.τ_apply, if_neg hαxF, if_pos ((mem _).2 (Or.inl rfl))]
    by_cases h2 : z = gα N x
    · subst h2
      rw [swap_apply_right, h.τ_apply, if_neg hxF, if_pos ((mem _).2 (Or.inr (Or.inl rfl))),
        gα_gα]
    rw [swap_apply_of_ne_of_ne h1 h2, h.τ_apply]
    by_cases h3 : z ∈ F
    · rw [if_pos h3, if_pos ((mem _).2 (Or.inr (Or.inr h3)))]
    · rw [if_neg h3, if_neg (by rw [mem]; tauto)]
  · intro z hz
    rcases (mem z).1 hz with rfl | rfl | hz
    · exact (mem _).2 (Or.inr (Or.inl rfl))
    · rw [gα_gα]; exact (mem _).2 (Or.inl rfl)
    · exact (mem _).2 (Or.inr (Or.inr (h.α_mem _ hz)))
  · intro z hz
    rcases (mem z).1 hz with rfl | rfl | hz
    · exact hx
    · rw [gα_gα]; exact hx.symm
    · exact h.part_eq _ hz
  · intro z
    exact (key z (z.1, 0)).2 (Or.inl (h.sc_base z))
  · intro z w hzw
    have hxx : part x.1 = part (gα N x).1 := hx
    have toX : ∀ u, (τ.SameCycle u x ∨ τ.SameCycle u (gα N x)) → part u.1 = part x.1 := by
      rintro u (hu | hu)
      · exact h.sc_part _ _ hu
      · rw [h.sc_part _ _ hu]; exact hxx.symm
    rcases (key z w).1 hzw with hzw | ⟨hz, hw⟩
    · exact h.sc_part _ _ hzw
    · rw [toX z hz, toX w hw]
  · have hcard : (insert x (insert (gα N x) F)).card = F.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hαxF]
      rw [Finset.mem_insert]; push Not; exact ⟨hne, hxF⟩
    have hc := numCycles_mul_swap_of_not_sameCycle hsc
    have := h.card
    rw [hcard]
    omega

lemma exists_fstate_final : ∃ F τ, FState part F τ ∧
    ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z) := by
  classical
  suffices H : ∀ n F τ, FState part F τ → numCycles τ = n → ∃ F τ, FState part F τ ∧
      ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z) from
    H _ ∅ (gσ N) (fstate_empty part) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F τ h hn
    by_cases hall : ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z)
    · exact ⟨F, τ, h, hall⟩
    push Not at hall
    obtain ⟨x, hx, hsc⟩ := hall
    obtain ⟨h', hc⟩ := fstate_step part h hx hsc
    exact ih _ (by omega) _ _ h' rfl

/-- 各块连通时，最终的 `τ` 的圈恰是各块。 -/
lemma fstate_sc_iff {F : Finset (GDart N)} {τ : Perm (GDart N)} (h : FState part F τ)
    (hfin : ∀ z, part z.1 = part (gα N z).1 → τ.SameCycle z (gα N z))
    (hconn : ∀ p q, part p = part q →
      Relation.ReflTransGen (fun a b => gstep N a b ∧ part a = part b) p q)
    (z w : GDart N) : τ.SameCycle z w ↔ part z.1 = part w.1 := by
  refine ⟨h.sc_part z w, fun hzw => ?_⟩
  have key : ∀ p q, Relation.ReflTransGen (fun a b => gstep N a b ∧ part a = part b) p q →
      τ.SameCycle (p, 0) (q, 0) := by
    intro p q hpq
    induction hpq with
    | refl => exact Perm.SameCycle.refl _ _
    | @tail b c _ hbc ih =>
      obtain ⟨⟨k, hk⟩, hbc'⟩ := hbc
      have hα1 : (gα N (b, k)).1 = c := by rw [gα_apply, hk]
      have h1 : τ.SameCycle (b, k) (gα N (b, k)) := hfin (b, k) (by rw [hα1]; exact hbc')
      have h2 : τ.SameCycle (b, k) (b, 0) := h.sc_base (b, k)
      have h3 : τ.SameCycle (gα N (b, k)) ((gα N (b, k)).1, 0) := h.sc_base _
      rw [hα1] at h3
      exact ih.trans (h2.symm.trans (h1.trans h3))
  exact (h.sc_base z).trans ((key _ _ (hconn _ _ hzw)).trans (h.sc_base w).symm)

end Forest

/-! ## 网格模型与商图 -/

/-- 网格模型：`G` 是 `N × N` 环面网格的收缩子式。 -/
structure GridModel (G : SimpleGraph V) (N : ℕ) [NeZero N] where
  /-- 每个格点属于哪一块。 -/
  part : GPt N → V
  surj : Surjective part
  /-- 每块在网格里连通。 -/
  conn : ∀ p q, part p = part q →
    Relation.ReflTransGen (fun a b => gstep N a b ∧ part a = part b) p q
  /-- `G` 的每条边都由一条网格边实现。 -/
  adj : ∀ u v, G.Adj u v → ∃ p k, part p = u ∧ part (p + dir N k) = v

/-- 商图：两块之间有网格边就相邻。 -/
def quotGraph (part : GPt N → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : GDart N, part x.1 = u ∧ part (gα N x).1 = v
  symm := ⟨fun u v ⟨hne, x, hx1, hx2⟩ => ⟨hne.symm, gα N x, hx2, by rw [gα_gα]; exact hx1⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

/-- 网格连通，所以若有格点不在块 `c` 里，就有一条网格边从块 `c` 走出去。 -/
lemma exists_exit (part : GPt N → V) (c : V) {p q : GPt N} (hp : part p = c)
    (hq : part q ≠ c) : ∃ x : GDart N, part x.1 = c ∧ part (gα N x).1 ≠ c := by
  have hr := gstep_reach N p q
  induction hr with
  | refl => exact absurd hp hq
  | @tail b d _ hbd ih =>
    obtain ⟨k, hk⟩ := hbd
    by_cases hb : part b = c
    · exact ⟨(b, k), hb, by rw [gα_apply, ← hk]; exact hq⟩
    · exact ih hb

lemma quotGraph_reachable (part : GPt N → V) {p q : GPt N} :
    (quotGraph part).Reachable (part p) (part q) := by
  have hr := gstep_reach N p q
  induction hr with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b d _ hbd ih =>
    obtain ⟨k, hk⟩ := hbd
    by_cases hb : part b = part d
    · rw [← hb]; exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ⟨hb, (b, k), rfl, ?_⟩)
      rw [gα_apply, ← hk]

/-! ## 主定理 -/

/-- 有网格模型（`N ≥ 2`，至少两个顶点）的图能画在环面上。 -/
theorem isToroidal_of_gridModel [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hN : 2 ≤ N) (hV : ∃ u v : V, u ≠ v) (Mo : GridModel G N) : G.IsToroidal := by
  classical
  set part := Mo.part with hpart
  obtain ⟨F, τ, hS, hfin⟩ := exists_fstate_final part
  have hiff := fstate_sc_iff part hS hfin Mo.conn
  set l := F.toList with hl_def
  have hl : l.Nodup := Finset.nodup_toList F
  have hmem : ∀ z, z ∈ l ↔ z ∈ F := fun z => Finset.mem_toList
  have hαF : ∀ z, z ∉ F → gα N z ∉ F := by
    intro z hz h'
    apply hz
    have := hS.α_mem _ h'
    rwa [gα_gα] at this
  -- 森林外的边对合
  let αFfun : GDart N → GDart N := fun z => if z ∈ F then z else gα N z
  have hαFinv : Involutive αFfun := by
    intro z
    by_cases hz : z ∈ F
    · simp only [αFfun, if_pos hz]
    · simp only [αFfun, if_neg hz, if_neg (hαF z hz), gα_gα]
  let αF : Perm (GDart N) := Function.Involutive.toPerm αFfun hαFinv
  have hαF_apply : ∀ z, αF z = if z ∈ F then z else gα N z := fun z => rfl
  have hτα : τ * αF = (gridMap N).φ := by
    refine Equiv.ext fun z => ?_
    rw [Perm.mul_apply, hαF_apply, CMap.φ_apply, gridMap_σ, gridMap_α]
    by_cases hz : z ∈ F
    · rw [if_pos hz, hS.τ_apply, if_pos hz]
    · rw [if_neg hz, hS.τ_apply, if_neg (hαF z hz)]
  have hfixF : ∀ d ∈ l, αF d = d := by
    intro d hd
    rw [hαF_apply, if_pos ((hmem d).1 hd)]
  have hrem : remL (gridMap N).φ l = remL τ l * αF := by
    rw [remL_mul τ αF l hfixF, hτα]
  -- 每个面都有森林外的半边
  have hface : ∀ d ∈ l, ∃ y, y ∉ l ∧ (gridMap N).φ.SameCycle d y := by
    intro d hd
    by_contra hcon
    push Not at hcon
    have hall : ∀ y, (gridMap N).φ.SameCycle d y → y ∈ F := by
      intro y hy
      by_contra hyF
      exact hcon y (fun h' => hyF ((hmem y).1 h')) hy
    have hpow : ∀ n : ℕ, (τ ^ n) d = ((gridMap N).φ ^ n) d := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply ((gridMap N).φ)]
        have hin : ((gridMap N).φ ^ n) d ∈ F := hall _ (sameCycle_iff_nat.2 ⟨n, rfl⟩)
        rw [hS.τ_apply, if_pos hin]
        rfl
    have hτφ : ∀ w, τ.SameCycle d w → (gridMap N).φ.SameCycle d w := by
      intro w hw
      obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 hw
      exact sameCycle_iff_nat.2 ⟨n, by rw [← hpow, hn]⟩
    have h0 : (gridMap N).φ.SameCycle d (d.1, 0) := hτφ _ (hS.sc_base d)
    have h1 : (gridMap N).φ.SameCycle d (d.1, 1) :=
      hτφ _ ((hS.sc_base d).trans (hS.sc_base (d.1, 1)).symm)
    exact not_φ_sameCycle_zero_one N hN d.1 (h0.symm.trans h1)
  have hcycφ : numCycles (remL (gridMap N).φ l) = numCycles (gridMap N).φ + l.length :=
    numCycles_remL _ _ hl hface
  have hlen : l.length = F.card := Finset.length_toList F
  -- 收缩后的地图
  have hσc : ∀ z, (remL τ l z ∉ F) ↔ z ∉ F := by
    intro z
    constructor
    · intro h1 h2
      apply h1
      rw [remL_apply_mem _ _ ((hmem z).2 h2)]
      exact h2
    · intro h1
      have := remL_apply_not_mem τ l (fun h' => h1 ((hmem z).1 h'))
      rwa [hmem] at this
  have hαc : ∀ z, (gα N z ∉ F) ↔ z ∉ F := by
    intro z
    refine ⟨fun h1 h2 => ?_, hαF z⟩
    apply h1
    exact hS.α_mem _ h2
  let Mc : CMap {z : GDart N // z ∉ F} :=
    { σ := (remL τ l).subtypePerm hσc
      α := (gα N).subtypePerm hαc
      α_α := fun z => Subtype.ext (gα_gα N z.1)
      α_ne := fun z h => (gridMap N).α_ne z.1 (congrArg Subtype.val h) }
  have hMcσ : ∀ z, ((Mc.σ z : {z : GDart N // z ∉ F}) : GDart N) = remL τ l z.1 := fun z => rfl
  have hMcα : ∀ z, ((Mc.α z : {z : GDart N // z ∉ F}) : GDart N) = gα N z.1 := fun z => rfl
  have hcomm : ∀ b : {z : GDart N // z ∉ F},
      ((Mc.φ b : {z : GDart N // z ∉ F}) : GDart N) = remL (gridMap N).φ l b.1 := by
    intro b
    rw [CMap.φ_apply, hMcσ, hMcα, hrem, Perm.mul_apply, hαF_apply, if_neg b.2]
  have hcycMc : numCycles (remL (gridMap N).φ l) = numCycles Mc.φ +
      Nat.card {z : GDart N // ¬ (z ∉ F)} :=
    numCycles_semiconj Subtype.val_injective hcomm (fun z => z ∉ F)
      (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩)
      (fun z hz => remL_apply_mem _ _ ((hmem z).2 (not_not.1 hz)))
  have hcardF : Nat.card {z : GDart N // ¬ (z ∉ F)} = F.card := by
    have e : {z : GDart N // ¬ (z ∉ F)} ≃ {z : GDart N // z ∈ F} :=
      Equiv.subtypeEquivRight (fun z => not_not)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcardDc : Nat.card {z : GDart N // z ∉ F} + F.card = Nat.card (GDart N) := by
    have e := Nat.card_congr (Equiv.sumCompl (fun z : GDart N => z ∈ F))
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := {z // z ∈ F}), Fintype.card_coe] at e
    omega
  have hφMc : numCycles Mc.φ = Nat.card (GPt N) := by
    have := numCycles_gridMap_φ N
    omega
  -- 块数
  have hτV : numCycles τ ≤ Nat.card V :=
    numCycles_le_natCard_of (fun z : GDart N => part z.1) hiff
  -- 一条块间半边（给 `κ` 作缺省值）
  obtain ⟨u0, v0, huv0⟩ := hV
  obtain ⟨pu, hpu⟩ : ∃ p, part p = u0 := Mo.surj u0
  obtain ⟨pv, hpv⟩ : ∃ p, part p = v0 := Mo.surj v0
  obtain ⟨x0, hx01, hx02⟩ := exists_exit part u0 hpu (by rw [hpv]; exact huv0.symm)
  let Q := quotGraph part
  let e0 : Q.Dart := ⟨(part x0.1, part (gα N x0).1), by
    refine ⟨?_, x0, rfl, rfl⟩
    rw [hx01]; exact fun h' => hx02 h'.symm⟩
  -- 要丢掉的半边：块内的
  set L : Finset {z : GDart N // z ∉ F} :=
    Finset.univ.filter (fun z => part z.1.1 = part (gα N z.1).1) with hL_def
  have hmemL : ∀ z, z ∈ L ↔ part z.1.1 = part (gα N z.1).1 := by
    intro z; rw [hL_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  let κ : {z : GDart N // z ∉ F} → Q.Dart := fun z =>
    if h : part z.1.1 ≠ part (gα N z.1).1 then
      ⟨(part z.1.1, part (gα N z.1).1), ⟨h, z.1, rfl, rfl⟩⟩
    else e0
  have hκ : ∀ z, z ∉ L → (κ z).toProd = (part z.1.1, part (gα N z.1).1) := by
    intro z hz
    have hz' : part z.1.1 ≠ part (gα N z.1).1 := fun h' => hz ((hmemL z).2 h')
    simp only [κ, dif_pos hz']
  have hLα : ∀ z ∈ L, Mc.α z ∈ L := by
    intro z hz
    rw [hmemL] at hz ⊢
    rw [hMcα, gα_gα]
    exact hz.symm
  have hLα' : ∀ z, z ∉ L → Mc.α z ∉ L := by
    intro z hz h'
    apply hz
    have := hLα _ h'
    rwa [Mc.α_α] at this
  have hσsc : ∀ z w : {z : GDart N // z ∉ F}, Mc.σ.SameCycle z w ↔ part z.1.1 = part w.1.1 := by
    intro z w
    rw [← sameCycle_semiconj_iff Subtype.val_injective hMcσ,
      sameCycle_remL_iff τ l (fun h' => z.2 ((hmem _).1 h')) (fun h' => w.2 ((hmem _).1 h')),
      hiff]
  have hκα : ∀ z, z ∉ L → κ (Mc.α z) = (κ z).symm := by
    intro z hz
    apply SimpleGraph.Dart.ext
    rw [hκ _ (hLα' z hz), SimpleGraph.Dart.symm_toProd, hκ z hz, hMcα, gα_gα]
    rfl
  have hκσ : ∀ z w, z ∉ L → w ∉ L → (Mc.σ.SameCycle z w ↔ (κ z).fst = (κ w).fst) := by
    intro z w hz hw
    rw [hσsc]
    show _ ↔ (κ z).toProd.1 = (κ w).toProd.1
    rw [hκ z hz, hκ w hw]
  have hκL : ∀ z ∈ L, ∃ y, y ∉ L ∧ Mc.σ.SameCycle z y := by
    intro z _
    have hq : ∃ q, part q ≠ part z.1.1 := by
      by_cases h' : part z.1.1 = u0
      · exact ⟨pv, by rw [hpv, h']; exact huv0.symm⟩
      · exact ⟨pu, by rw [hpu]; exact fun e => h' e.symm⟩
    obtain ⟨q, hq⟩ := hq
    obtain ⟨x, hx1, hx2⟩ := exists_exit part (part z.1.1) rfl hq
    have hxF : x ∉ F := fun h' => hx2 (by rw [← hS.part_eq x h', hx1])
    refine ⟨⟨x, hxF⟩, fun h' => hx2 (by rw [← (hmemL _).1 h']; exact hx1), ?_⟩
    rw [hσsc]
    exact hx1.symm
  have hκsurj : ∀ e : Q.Dart, ∃ z, z ∉ L ∧ κ z = e := by
    intro e
    obtain ⟨hne, x, hx1, hx2⟩ := e.adj
    have hxF : x ∉ F := fun h' => hne (by rw [← hx1, ← hx2]; exact hS.part_eq x h')
    have hxL : (⟨x, hxF⟩ : {z : GDart N // z ∉ F}) ∉ L := by
      rw [hmemL]; rw [hx1, hx2]; exact hne
    refine ⟨⟨x, hxF⟩, hxL, ?_⟩
    apply SimpleGraph.Dart.ext
    rw [hκ _ hxL]
    exact Prod.ext hx1 hx2
  obtain ⟨ρ, hρ⟩ := exists_rotation_euler_of_cover' Mc L hLα κ hκα hκσ hκL hκsurj
  -- 收尾
  have hQconn : Q.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨u0⟩⟩
    obtain ⟨p, rfl⟩ := Mo.surj u
    obtain ⟨q, rfl⟩ := Mo.surj v
    exact quotGraph_reachable part
  have hle : G ≤ Q := by
    intro u v huv
    obtain ⟨p, k, hp, hq⟩ := Mo.adj u v huv
    exact ⟨G.ne_of_adj huv, (p, k), hp, hq⟩
  refine ⟨Q, hle, hQconn.preconnected, ρ, ?_⟩
  have hD := natCard_gDart N
  have hc := hS.card
  have e1 : (2 * (Nat.card V : ℤ) + 2 * numCycles Mc.φ - Nat.card {z : GDart N // z ∉ F}) ≥ 0 := by
    have a1 : (numCycles Mc.φ : ℤ) = Nat.card (GPt N) := by exact_mod_cast hφMc
    have a2 : (Nat.card {z : GDart N // z ∉ F} : ℤ) + F.card = 4 * Nat.card (GPt N) := by
      have := hcardDc; rw [hD] at this; exact_mod_cast this
    have a3 : (F.card : ℤ) + 2 * numCycles τ = 2 * Nat.card (GPt N) := by exact_mod_cast hc
    have a4 : (numCycles τ : ℤ) ≤ Nat.card V := by exact_mod_cast hτV
    linarith
  linarith

/-- 只有一个顶点的图能画在环面上。 -/
theorem isToroidal_of_subsingleton [Nonempty V] [Subsingleton V] (G : SimpleGraph V) :
    G.IsToroidal := by
  have hnoadj : ∀ u v, ¬ G.Adj u v := fun u v h => G.ne_of_adj h (Subsingleton.elim u v)
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, inferInstance⟩
    rw [Subsingleton.elim u v]
  let ρ : G.RotationSystem :=
    { σ := 1
      fst_σ := fun d => rfl
      sameCycle := fun d _ _ => absurd d.adj (hnoadj _ _) }
  refine ⟨G, le_rfl, hconn.preconnected, ρ, ?_⟩
  have hE : Nat.card G.edgeSet = 0 := by
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun e => ?_⟩
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b => exact hnoadj a b he
  unfold SimpleGraph.RotationSystem.euler
  rw [hE]
  have : (0 : ℤ) ≤ Nat.card V := by positivity
  have : (0 : ℤ) ≤ ρ.numFaces := by positivity
  push_cast
  linarith

end GNW.Bridge
