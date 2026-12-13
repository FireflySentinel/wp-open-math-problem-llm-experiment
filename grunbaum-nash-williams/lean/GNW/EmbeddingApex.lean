module

public import GNW.Embedding
public import GNW.EmbeddingCount

@[expose] public section

/-!
# 在一个面里加中心点

`M` 是一张组合地图，`c : Fin (m+1) → D` 是一列（两两不同的）角。`M.addApex m c` 在 `M` 上加一个
新顶点 `ω`，从 `ω` 向每个角 `c i` 连一条新边：

* 新半边类型 `D ⊕ (Fin (m+1) × Bool)`；`inr (i, true)` 是从 `ω` 到 `c i` 所在顶点的半边，
  `inr (i, false)` 是反向半边。
* `σ' = sumCongr σ apexRot * ∏ᵢ swap (inl (c i)) (inr (i, false))`，其中 `apexRot` 把
  `(i, true)` 送到 `(i - 1, true)`、固定 `(i, false)`。乘对换的效果是把 `inr (i, false)` 插进
  `c i` 的顶点圈里紧跟 `c i` 之后：`σ' (inl (c i)) = inr (i, false)`，
  `σ' (inr (i, false)) = inl (σ (c i))`。
* `α' = sumCongr α (Bool 取反)`。

于是 `φ'` 为：
`φ' (inl (α (c i))) = inr (i, false)`，`φ' (inr (i, false)) = inr (i - 1, true)`，
`φ' (inr (i, true)) = inl (σ (c i))`，其余 `φ' (inl d) = inl (φ d)`。

主要结论：

* `addApex_numV`：顶点数加一；`addApex_numE`：边数加 `m + 1`；
  `addApex_connected`：`M` 连通则新地图连通。
* 若所有角 `c i` 都在面 `B` 里（`cornerFace (c i) = B`），并且沿 `φ` 从 `σ (c i)` 出发，第一个碰到的
  `α (c j)` 是 `α (c (i+1))`（`FirstHit`），则 `addApex_numF`：面数加 `m`，`addApex_euler`：
  Euler 示性数不变，`addApex_isSphere`：球面地图加中心点仍是球面地图。
* `addApex_face_apex_iff`：第 `i` 个新面恰由 `inr (i, true)`、`inr (i+1, false)` 和 `B` 上从 `σ (c i)`
  到 `α (c (i+1))` 的那一段组成，即
  `inr (i,true) → inl (σ (c i)) → … → inl (α (c (i+1))) → inr (i+1,false) → inr (i,true)`；
  `addApex_face_inl_iff`：不是 `B` 的面原样保留。

计数的办法：给新半边一个“标签”，标签在置换下不变，且同一标签的半边在同一个圈里，则圈数等于
标签的取值个数（`natCard_sameCycle_eq_range`）。
-/

open Equiv Function

namespace GNW.CMap

set_option linter.unusedSectionVars false

/-! ## 用标签数轨道 -/

section Label

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- 若 `g` 在 `f` 下不变，且 `g` 取值相同的元素在 `f` 的同一个圈里，则 `f` 的轨道数等于 `g` 的像的大小。 -/
theorem natCard_sameCycle_eq_range (f : Perm α) (g : α → β)
    (hinv : ∀ x, g (f x) = g x) (hfib : ∀ x y, g x = g y → f.SameCycle x y) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card (Set.range g) := by
  have hpow : ∀ n : ℕ, ∀ x, g ((f ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hinv, ih]
  have hresp : ∀ x y, f.SameCycle x y → g x = g y := by
    intro x y h
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact (hpow n x).symm
  let F : Quotient (Perm.SameCycle.setoid f) → Set.range g :=
    Quotient.lift (fun x => ⟨g x, x, rfl⟩) (fun x y h => Subtype.ext (hresp x y h))
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (hfib _ _ (congrArg Subtype.val hab))
  · rintro ⟨_, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

/-- `natCard_sameCycle_eq_range` 在标签满射时的形式。 -/
theorem natCard_sameCycle_eq_of_surjective (f : Perm α) (g : α → β)
    (hinv : ∀ x, g (f x) = g x) (hfib : ∀ x y, g x = g y → f.SameCycle x y)
    (hsurj : Surjective g) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card β := by
  rw [natCard_sameCycle_eq_range f g hinv hfib, Set.range_eq_univ.2 hsurj, Nat.card_univ]

/-- 标签在 `f` 下不变，则同圈的元素标签相同。 -/
lemma label_eq_of_sameCycle {f : Perm α} {g : α → β} (hinv : ∀ x, g (f x) = g x) {x y : α}
    (h : f.SameCycle x y) : g x = g y := by
  have hpow : ∀ n : ℕ, ∀ x, g ((f ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hinv, ih]
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  exact (hpow n x).symm

/-- 若 `ι y` 与 `ι (g y)` 总在 `f` 的同一个圈里，则 `g` 的同圈元素经 `ι` 后在 `f` 的同一个圈里。 -/
lemma sameCycle_of_step {γ : Type*} [Fintype γ] [DecidableEq γ] {f : Perm α} {g : Perm γ}
    (ι : γ → α) (h : ∀ y, f.SameCycle (ι y) (ι (g y))) {y z : γ} (hyz : g.SameCycle y z) :
    f.SameCycle (ι y) (ι z) := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hyz
  clear hyz
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (h _)

end Label

/-! ## 两两不交的对换之积 -/

section SwapProd

variable {β ι : Type*} [DecidableEq β] (a b : ι → β)

/-- 对换之积 `∏_{i ∈ l} swap (a i) (b i)`（按 `l` 的次序）。 -/
def swapProd (l : List ι) : Perm β := (l.map fun i => swap (a i) (b i)).prod

variable {a b}

lemma swapProd_cons (j : ι) (l : List ι) :
    swapProd a b (j :: l) = swap (a j) (b j) * swapProd a b l := by
  simp [swapProd]

lemma swapProd_apply_of_ne {l : List ι} {x : β} (hx : ∀ i ∈ l, x ≠ a i ∧ x ≠ b i) :
    swapProd a b l x = x := by
  induction l with
  | nil => simp [swapProd]
  | cons j l ih =>
    rw [swapProd_cons, Perm.mul_apply, ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))]
    have := hx j List.mem_cons_self
    exact swap_apply_of_ne_of_ne this.1 this.2

variable (ha : Injective a) (hb : Injective b) (hab : ∀ i j, a i ≠ b j)
include ha hb hab

lemma swapProd_apply_left {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    swapProd a b l (a i) = b i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [swapProd_cons, Perm.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [swapProd_apply_of_ne (fun k hk => ⟨fun h => hl.1 (by rw [ha h]; exact hk), hab i k⟩),
        swap_apply_left]
    · rw [ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)]
      exact swap_apply_of_ne_of_ne (fun h => hab j i h.symm) (fun h => hij (hb h))

lemma swapProd_apply_right {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    swapProd a b l (b i) = a i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [swapProd_cons, Perm.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [swapProd_apply_of_ne (fun k hk => ⟨fun h => hab k i h.symm,
          fun h => hl.1 (by rw [hb h]; exact hk)⟩), swap_apply_right]
    · rw [ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)]
      exact swap_apply_of_ne_of_ne (fun h => hij (ha h)) (hab i j)

end SwapProd

/-! ## 中心点处的旋转与新边的对合 -/

/-- 新半边上的置换：`(i, true) ↦ (i - 1, true)`，`(i, false)` 不动。 -/
def apexRot (m : ℕ) : Perm (Fin (m + 1) × Bool) where
  toFun p := if p.2 then (p.1 - 1, true) else p
  invFun p := if p.2 then (p.1 + 1, true) else p
  left_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp
  right_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp

@[simp] lemma apexRot_true (m : ℕ) (i : Fin (m + 1)) : apexRot m (i, true) = (i - 1, true) := rfl
@[simp] lemma apexRot_false (m : ℕ) (i : Fin (m + 1)) : apexRot m (i, false) = (i, false) := rfl

/-- 新边的对合：`(i, b) ↦ (i, !b)`。 -/
def apexFlip (m : ℕ) : Perm (Fin (m + 1) × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] lemma apexFlip_apply (m : ℕ) (p : Fin (m + 1) × Bool) : apexFlip m p = (p.1, !p.2) := rfl

variable {D : Type*} [DecidableEq D]

/-- `∏ᵢ swap (inl (c i)) (inr (i, false))`。 -/
def apexSwaps (m : ℕ) (c : Fin (m + 1) → D) : Perm (D ⊕ (Fin (m + 1) × Bool)) :=
  swapProd (fun i => Sum.inl (c i)) (fun i => Sum.inr (i, false)) (List.finRange (m + 1))

/-- 在 `M` 上加中心点 `ω`，从 `ω` 向角 `c 0, …, c m` 各连一条边。 -/
def addApex (M : CMap D) (m : ℕ) (c : Fin (m + 1) → D) : CMap (D ⊕ (Fin (m + 1) × Bool)) where
  σ := Perm.sumCongr M.σ (apexRot m) * apexSwaps m c
  α := Perm.sumCongr M.α (apexFlip m)
  α_α := by rintro (d | ⟨i, b⟩) <;> simp
  α_ne := by rintro (d | ⟨i, b⟩) <;> simp [M.α_ne]

variable (M : CMap D) (m : ℕ) (c : Fin (m + 1) → D)

section Apply

variable {m c}

lemma apexSwaps_inl_c (hc : Injective c) (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inl (c i)) = Sum.inr (i, false) :=
  swapProd_apply_left (a := fun i => Sum.inl (c i)) (b := fun i => Sum.inr (i, false))
    (fun _ _ h => hc (Sum.inl_injective h)) (fun _ _ h => by simpa using h)
    (fun _ _ => Sum.inl_ne_inr) (List.nodup_finRange _) (List.mem_finRange i)

lemma apexSwaps_inr_false (hc : Injective c) (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inr (i, false)) = Sum.inl (c i) :=
  swapProd_apply_right (a := fun i => Sum.inl (c i)) (b := fun i => Sum.inr (i, false))
    (fun _ _ h => hc (Sum.inl_injective h)) (fun _ _ h => by simpa using h)
    (fun _ _ => Sum.inl_ne_inr) (List.nodup_finRange _) (List.mem_finRange i)

lemma apexSwaps_inl_of {d : D} (hd : ∀ i, d ≠ c i) : apexSwaps m c (Sum.inl d) = Sum.inl d :=
  swapProd_apply_of_ne (fun i _ => ⟨fun h => hd i (Sum.inl_injective h), Sum.inl_ne_inr⟩)

lemma apexSwaps_inr_true (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inr (i, true)) = Sum.inr (i, true) :=
  swapProd_apply_of_ne (fun _ _ => ⟨Sum.inr_ne_inl, fun h => by simp at h⟩)

@[simp] lemma addApex_α_inl (d : D) : (M.addApex m c).α (Sum.inl d) = Sum.inl (M.α d) := rfl

@[simp] lemma addApex_α_inr (i : Fin (m + 1)) (b : Bool) :
    (M.addApex m c).α (Sum.inr (i, b)) = Sum.inr (i, !b) := rfl

lemma addApex_σ_inl_c (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inl (c i)) = Sum.inr (i, false) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inl_c hc i]

lemma addApex_σ_inl_of {d : D} (hd : ∀ i, d ≠ c i) :
    (M.addApex m c).σ (Sum.inl d) = Sum.inl (M.σ d) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inl_of hd]

lemma addApex_σ_inr_false (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inr (i, false)) = Sum.inl (M.σ (c i)) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inr_false hc i]

lemma addApex_σ_inr_true (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inr (i, true)) = Sum.inr (i - 1, true) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inr_true i]

lemma addApex_φ_inl_αc (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inl (M.α (c i))) = Sum.inr (i, false) := by
  rw [φ_apply, addApex_α_inl, M.α_α', addApex_σ_inl_c M hc]

lemma addApex_φ_inl_of {d : D} (hd : ∀ i, d ≠ M.α (c i)) :
    (M.addApex m c).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  rw [φ_apply, addApex_α_inl, addApex_σ_inl_of M, φ_apply]
  intro i h
  exact hd i (by rw [← h, M.α_α'])

lemma addApex_φ_inr_true (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inr (i, true)) = Sum.inl (M.σ (c i)) := by
  rw [φ_apply, addApex_α_inr, Bool.not_true, addApex_σ_inr_false M hc]

lemma addApex_φ_inr_false (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inr (i, false)) = Sum.inr (i - 1, true) := by
  rw [φ_apply, addApex_α_inr, Bool.not_false, addApex_σ_inr_true M]

end Apply

/-! ## 顶点数与边数 -/

section VertexEdge

variable [Fintype D] {m}

/-- 中心点处的半边 `inr (i, true)` 都在 `σ'` 的同一个圈里（中心点只有一个）。 -/
lemma addApex_σ_sameCycle_true {c : Fin (m + 1) → D} (i j : Fin (m + 1)) :
    (M.addApex m c).σ.SameCycle (Sum.inr (i, true)) (Sum.inr (j, true)) := by
  have step : ∀ k : Fin (m + 1),
      (M.addApex m c).σ.SameCycle (Sum.inr (k, true)) (Sum.inr (k - 1, true)) := by
    intro k
    have := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inr (k, true))).apply_right
    rwa [addApex_σ_inr_true] at this
  have toZero : ∀ n : ℕ, ∀ k : Fin (m + 1), k.val = n →
      (M.addApex m c).σ.SameCycle (Sum.inr (k, true)) (Sum.inr (0, true)) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by ext; simpa using hk
      exact Perm.SameCycle.refl _ _
    | succ n ih =>
      intro k hk
      have hk0 : k ≠ 0 := fun h => by simp [h] at hk
      refine (step k).trans (ih _ ?_)
      simp [Fin.coe_sub_one, hk0, hk]
  exact (toZero _ i rfl).trans (toZero _ j rfl).symm

/-- 新地图顶点的标签：原来的顶点（`inr (i, false)` 记在 `c i` 所在的顶点上），或中心点。 -/
def apexVLabel (c : Fin (m + 1) → D) : D ⊕ (Fin (m + 1) × Bool) → M.Vertex ⊕ Unit
  | Sum.inl d => Sum.inl (M.vert d)
  | Sum.inr (i, false) => Sum.inl (M.vert (c i))
  | Sum.inr (_, true) => Sum.inr ()

/-- 顶点数加一。 -/
theorem addApex_numV {c : Fin (m + 1) → D} (hc : Injective c) :
    (M.addApex m c).numV = M.numV + 1 := by
  have hinv : ∀ x, M.apexVLabel c ((M.addApex m c).σ x) = M.apexVLabel c x := by
    rintro (d | ⟨i, _ | _⟩)
    · by_cases hd : ∃ i, d = c i
      · obtain ⟨i, rfl⟩ := hd
        rw [addApex_σ_inl_c M hc]; rfl
      · push Not at hd
        rw [addApex_σ_inl_of M hd]
        simp [apexVLabel]
    · rw [addApex_σ_inr_false M hc]; simp [apexVLabel]
    · rw [addApex_σ_inr_true]; rfl
  have stepL : ∀ y : D, (M.addApex m c).σ.SameCycle (Sum.inl y) (Sum.inl (M.σ y)) := by
    intro y
    by_cases hy : ∃ i, y = c i
    · obtain ⟨i, rfl⟩ := hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right.apply_right
      rwa [addApex_σ_inl_c M hc, addApex_σ_inr_false M hc] at h
    · push Not at hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl y)).apply_right
      rwa [addApex_σ_inl_of M hy] at h
  let base : M.Vertex ⊕ Unit → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl v => Sum.inl v.out
    | Sum.inr _ => Sum.inr (0, true)
  have hl : ∀ d : D, (M.addApex m c).σ.SameCycle (Sum.inl d) (Sum.inl (M.vert d).out) :=
    fun d => sameCycle_of_step Sum.inl stepL ((M.vert_eq_iff _ _).1 (Quotient.out_eq _).symm)
  have hbase : ∀ x, (M.addApex m c).σ.SameCycle x (base (M.apexVLabel c x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right
      rw [addApex_σ_inl_c M hc] at h
      exact h.symm.trans (hl (c i))
    · exact M.addApex_σ_sameCycle_true i 0
  have hfib : ∀ x y, M.apexVLabel c x = M.apexVLabel c y →
      (M.addApex m c).σ.SameCycle x y := by
    intro x y h
    have hy := hbase y
    rw [← h] at hy
    exact (hbase x).trans hy.symm
  have hsurj : Surjective (M.apexVLabel c) := by
    rintro (v | u)
    · exact ⟨Sum.inl v.out, congrArg Sum.inl (Quotient.out_eq v)⟩
    · exact ⟨Sum.inr (0, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).σ)) = Nat.card M.Vertex + 1
  rw [natCard_sameCycle_eq_of_surjective _ _ hinv hfib hsurj, Nat.card_sum, Nat.card_unique (α := Unit)]

/-- 新地图边的标签：原来的边，或第 `i` 条新边。 -/
def apexELabel : D ⊕ (Fin (m + 1) × Bool) → M.Edge ⊕ Fin (m + 1)
  | Sum.inl d => Sum.inl (M.edge d)
  | Sum.inr (i, _) => Sum.inr i

/-- 边数加 `m + 1`。 -/
theorem addApex_numE (c : Fin (m + 1) → D) : (M.addApex m c).numE = M.numE + (m + 1) := by
  have hinv : ∀ x, M.apexELabel ((M.addApex m c).α x) = M.apexELabel (m := m) x := by
    rintro (d | ⟨i, b⟩) <;> simp [apexELabel]
  have hl : ∀ d : D, (M.addApex m c).α.SameCycle (Sum.inl d) (Sum.inl (M.edge d).out) :=
    fun d => sameCycle_of_step Sum.inl (fun y => (Perm.SameCycle.refl _ _).apply_right)
      ((M.edge_eq_iff _ _).1 (Quotient.out_eq _).symm)
  let base : M.Edge ⊕ Fin (m + 1) → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl e => Sum.inl e.out
    | Sum.inr i => Sum.inr (i, true)
  have hbase : ∀ x, (M.addApex m c).α.SameCycle x (base (M.apexELabel x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · exact (Perm.SameCycle.refl _ _).apply_right
    · exact Perm.SameCycle.refl _ _
  have hfib : ∀ x y, M.apexELabel (m := m) x = M.apexELabel y →
      (M.addApex m c).α.SameCycle x y := by
    intro x y h
    have hy := hbase y
    rw [← h] at hy
    exact (hbase x).trans hy.symm
  have hsurj : Surjective (M.apexELabel (m := m)) := by
    rintro (e | i)
    · exact ⟨Sum.inl e.out, congrArg Sum.inl (Quotient.out_eq e)⟩
    · exact ⟨Sum.inr (i, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).α)) = Nat.card M.Edge + (m + 1)
  rw [natCard_sameCycle_eq_of_surjective _ _ hinv hfib hsurj, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin]

end VertexEdge

/-! ## 连通性 -/

/-- `M` 连通则加中心点后仍连通。 -/
theorem addApex_connected {m : ℕ} {c : Fin (m + 1) → D} (hc : Injective c) (hM : M.Connected) :
    (M.addApex m c).Connected := by
  intro x y
  have stepσ : ∀ x, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x ((M.addApex m c).σ x) :=
    fun x => Relation.ReflTransGen.single (Or.inl rfl)
  have stepα : ∀ x, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x ((M.addApex m c).α x) :=
    fun x => Relation.ReflTransGen.single (Or.inr rfl)
  have hinl : ∀ d e : D, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) (Sum.inl d) (Sum.inl e) := by
    intro d e
    have h := hM d e
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rename_i b _
        by_cases hb : ∃ i, b = c i
        · obtain ⟨i, rfl⟩ := hb
          have h1 := stepσ (Sum.inl (c i))
          rw [addApex_σ_inl_c M hc] at h1
          have h2 := stepσ (Sum.inr (i, false))
          rw [addApex_σ_inr_false M hc] at h2
          exact (ih.trans h1).trans h2
        · push Not at hb
          have h1 := stepσ (Sum.inl b)
          rw [addApex_σ_inl_of M hb] at h1
          exact ih.trans h1
      · exact ih.trans (stepα _)
  have toInl : ∀ x, ∃ d, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x (Sum.inl d) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact ⟨d, Relation.ReflTransGen.refl⟩
    · have h1 := stepσ (Sum.inr (i, false))
      rw [addApex_σ_inr_false M hc] at h1
      exact ⟨_, h1⟩
    · have h0 := stepα (Sum.inr (i, true))
      have h1 := stepσ (Sum.inr (i, false))
      rw [addApex_σ_inr_false M hc] at h1
      exact ⟨_, h0.trans h1⟩
  have fromInl : ∀ y, ∃ e, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) (Sum.inl e) y := by
    rintro (d | ⟨i, _ | _⟩)
    · exact ⟨d, Relation.ReflTransGen.refl⟩
    · have h1 := stepσ (Sum.inl (c i))
      rw [addApex_σ_inl_c M hc] at h1
      exact ⟨_, h1⟩
    · have h1 := stepσ (Sum.inl (c i))
      rw [addApex_σ_inl_c M hc] at h1
      exact ⟨_, h1.trans (stepα _)⟩
  obtain ⟨d, hd⟩ := toInl x
  obtain ⟨e, he⟩ := fromInl y
  exact (hd.trans (hinl d e)).trans he

/-! ## 面 -/

section Faces

variable [Fintype D] {m}

/-- 沿 `φ` 从 `d` 出发，第 `n` 步第一次碰到某个 `α (c j')`，并且碰到的正是 `α (c j)`：
`(φ ^ n) d = α (c j)`，且对 `k < n`，`(φ ^ k) d` 不是任何 `α (c j')`。 -/
def FirstHitAt (d : D) (j : Fin (m + 1)) (n : ℕ) : Prop :=
  (M.φ ^ n) d = M.α (c j) ∧ ∀ k < n, ∀ j', (M.φ ^ k) d ≠ M.α (c j')

/-- 沿 `φ` 从 `d` 出发，第一个碰到的 `α (c ·)` 是 `α (c j)`。 -/
def FirstHit (d : D) (j : Fin (m + 1)) : Prop := ∃ n, M.FirstHitAt c d j n

variable {M c}

lemma FirstHitAt.unique (hc : Injective c) {d : D} {j₁ j₂ : Fin (m + 1)} {n₁ n₂ : ℕ}
    (h₁ : M.FirstHitAt c d j₁ n₁) (h₂ : M.FirstHitAt c d j₂ n₂) : j₁ = j₂ ∧ n₁ = n₂ := by
  have hn : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd h₁.1 (h₂.2 n₁ h j₁)
    · exact h
    · exact absurd h₂.1 (h₁.2 n₂ h j₂)
  subst hn
  exact ⟨hc (M.α.injective (h₁.1.symm.trans h₂.1)), rfl⟩

lemma FirstHit.unique (hc : Injective c) {d : D} {j₁ j₂ : Fin (m + 1)}
    (h₁ : M.FirstHit c d j₁) (h₂ : M.FirstHit c d j₂) : j₁ = j₂ := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact (h₁.unique hc h₂).1

lemma firstHitAt_self (j : Fin (m + 1)) : M.FirstHitAt c (M.α (c j)) j 0 :=
  ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

lemma firstHitAt_succ_iff {d : D} (hd : ∀ j, d ≠ M.α (c j)) {j : Fin (m + 1)} {n : ℕ} :
    M.FirstHitAt c d j (n + 1) ↔ M.FirstHitAt c (M.φ d) j n := by
  have hp : ∀ k, (M.φ ^ (k + 1)) d = (M.φ ^ k) (M.φ d) := fun k => by
    rw [pow_succ, Perm.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hp]; exact h1, fun k hk j' => by rw [← hp]; exact h2 (k + 1) (by omega) j'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hp]; exact h1, fun k hk j' => ?_⟩
    rcases k with _ | k
    · simpa using hd j'
    · rw [hp]; exact h2 k (by omega) j'

/-- 段上的点：从 `d₀` 出发第 `n` 步第一次碰到 `α (c j)`，则段上第 `k ≤ n` 个点出发第 `n - k` 步
第一次碰到 `α (c j)`。 -/
lemma FirstHitAt.of_le {d₀ : D} {j : Fin (m + 1)} {n k : ℕ} (h : M.FirstHitAt c d₀ j n)
    (hk : k ≤ n) : M.FirstHitAt c ((M.φ ^ k) d₀) j (n - k) := by
  refine ⟨?_, fun t ht j' => ?_⟩
  · rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk]; exact h.1
  · rw [← Perm.mul_apply, ← pow_add]; exact h.2 (t + k) (by omega) j'

lemma exists_firstHitAt {d : D} (h : ∃ n j, (M.φ ^ n) d = M.α (c j)) :
    ∃ j n, M.FirstHitAt c d j n := by
  classical
  obtain ⟨j, hj⟩ := Nat.find_spec h
  exact ⟨j, Nat.find h, hj, fun k hk j' hk' => Nat.find_min h hk ⟨j', hk'⟩⟩

/-- 从不碰到任何 `α (c j)` 的点上，`φ'` 就是 `φ`。 -/
lemma addApex_φ_pow_inl {d : D} (hd : ∀ n j, (M.φ ^ n) d ≠ M.α (c j)) (n : ℕ) :
    ((M.addApex m c).φ ^ n) (Sum.inl d) = Sum.inl ((M.φ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, addApex_φ_inl_of M (hd n), ← Perm.mul_apply, ← pow_succ']

/-- 第一次碰到 `α (c j)` 的点 `d`，在 `φ'` 下与 `inr (j, false)` 同圈。 -/
lemma addApex_sameCycle_of_firstHit (hc : Injective c) {d : D} {j : Fin (m + 1)}
    (h : M.FirstHit c d j) : (M.addApex m c).φ.SameCycle (Sum.inl d) (Sum.inr (j, false)) := by
  obtain ⟨n, h1, h2⟩ := h
  have hk : ∀ k ≤ n, ((M.addApex m c).φ ^ k) (Sum.inl d) = Sum.inl ((M.φ ^ k) d) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkn
      rw [pow_succ', Perm.mul_apply, ih (by omega),
        addApex_φ_inl_of M (fun i => h2 k (by omega) i), ← Perm.mul_apply, ← pow_succ']
  exact sameCycle_iff_nat.2 ⟨n + 1, by
    rw [pow_succ', Perm.mul_apply, hk n le_rfl, h1, addApex_φ_inl_αc M hc]⟩

lemma addApex_sameCycle_inr_false (j : Fin (m + 1)) :
    (M.addApex m c).φ.SameCycle (Sum.inr (j, false)) (Sum.inr (j - 1, true)) := by
  have := (Perm.SameCycle.refl (M.addApex m c).φ (Sum.inr (j, false))).apply_right
  rwa [addApex_φ_inr_false] at this

variable (M c) in
open Classical in
/-- 新地图面的标签：不碰任何 `α (c j)` 的原来的面，或第 `i` 个新面（`inr (i, true)` 所在的面）。 -/
noncomputable def apexFLabel : D ⊕ (Fin (m + 1) × Bool) → M.Face ⊕ Fin (m + 1)
  | Sum.inl d => if h : ∃ j, M.FirstHit c d j then Sum.inr (h.choose - 1) else Sum.inl (M.face d)
  | Sum.inr (i, true) => Sum.inr i
  | Sum.inr (i, false) => Sum.inr (i - 1)

lemma apexFLabel_inl_of_firstHit (hc : Injective c) {d : D} {j : Fin (m + 1)}
    (h : M.FirstHit c d j) : M.apexFLabel c (Sum.inl d) = Sum.inr (j - 1) := by
  have hex : ∃ j, M.FirstHit c d j := ⟨j, h⟩
  rw [apexFLabel, dite_eq_left hex, hex.choose_spec.unique hc h]

lemma apexFLabel_inl_of_not {d : D} (h : ∀ j, ¬ M.FirstHit c d j) :
    M.apexFLabel c (Sum.inl d) = Sum.inl (M.face d) := by
  rw [apexFLabel, dite_eq_right (not_exists.2 h)]

@[simp] lemma apexFLabel_inr_true (i : Fin (m + 1)) :
    M.apexFLabel c (Sum.inr (i, true)) = Sum.inr i := rfl

@[simp] lemma apexFLabel_inr_false (i : Fin (m + 1)) :
    M.apexFLabel c (Sum.inr (i, false)) = Sum.inr (i - 1) := rfl

lemma apexFLabel_eq_inl {x : D ⊕ (Fin (m + 1) × Bool)} {F : M.Face}
    (h : M.apexFLabel c x = Sum.inl F) :
    ∃ d, x = Sum.inl d ∧ (∀ j, ¬ M.FirstHit c d j) ∧ M.face d = F := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hex : ∃ j, M.FirstHit c d j
    · rw [apexFLabel, dite_eq_left hex] at h; cases h
    · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at h
      exact ⟨d, rfl, not_exists.1 hex, Sum.inl_injective h⟩
  · cases h
  · cases h

/-- 标签在 `φ'` 下不变。 -/
lemma apexFLabel_φ (hc : Injective c) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))
    (x : D ⊕ (Fin (m + 1) × Bool)) :
    M.apexFLabel c ((M.addApex m c).φ x) = M.apexFLabel c x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ j, d = M.α (c j)
    · obtain ⟨j, rfl⟩ := hd
      rw [addApex_φ_inl_αc M hc, apexFLabel_inl_of_firstHit hc ⟨0, firstHitAt_self j⟩,
        apexFLabel_inr_false]
    · push Not at hd
      rw [addApex_φ_inl_of M hd]
      by_cases hex : ∃ j, M.FirstHit c (M.φ d) j
      · obtain ⟨j, n, hn⟩ := hex
        rw [apexFLabel_inl_of_firstHit hc ⟨n, hn⟩,
          apexFLabel_inl_of_firstHit hc ⟨n + 1, (firstHitAt_succ_iff hd).2 hn⟩]
      · have hex' : ∀ j, ¬ M.FirstHit c d j := by
          rintro j ⟨n, hn⟩
          rcases n with _ | n
          · exact hd j hn.1
          · exact hex ⟨j, n, (firstHitAt_succ_iff hd).1 hn⟩
        rw [apexFLabel_inl_of_not (not_exists.1 hex), apexFLabel_inl_of_not hex', face_φ]
  · rw [addApex_φ_inr_false, apexFLabel_inr_true, apexFLabel_inr_false]
  · rw [addApex_φ_inr_true M hc, apexFLabel_inl_of_firstHit hc (hseg i), apexFLabel_inr_true,
      add_sub_cancel_right]

/-- 标签为 `inr i` 的半边都与 `inr (i, true)` 同圈。 -/
lemma addApex_sameCycle_of_apexFLabel (hc : Injective c) {x : D ⊕ (Fin (m + 1) × Bool)}
    {i : Fin (m + 1)} (h : M.apexFLabel c x = Sum.inr i) :
    (M.addApex m c).φ.SameCycle x (Sum.inr (i, true)) := by
  rcases x with d | ⟨i', _ | _⟩
  · by_cases hex : ∃ j, M.FirstHit c d j
    · obtain ⟨j, hj⟩ := hex
      rw [apexFLabel_inl_of_firstHit hc hj] at h
      obtain rfl := Sum.inr_injective h
      exact (addApex_sameCycle_of_firstHit hc hj).trans (addApex_sameCycle_inr_false j)
    · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at h; cases h
  · rw [apexFLabel_inr_false] at h
    obtain rfl := Sum.inr_injective h
    exact addApex_sameCycle_inr_false i'
  · rw [apexFLabel_inr_true] at h
    obtain rfl := Sum.inr_injective h
    exact Perm.SameCycle.refl _ _

/-- 标签为 `inl F` 的两个半边在 `φ'` 下同圈。 -/
lemma addApex_sameCycle_of_apexFLabel_inl {x y : D ⊕ (Fin (m + 1) × Bool)}
    {F : M.Face} (hx : M.apexFLabel c x = Sum.inl F) (hy : M.apexFLabel c y = Sum.inl F) :
    (M.addApex m c).φ.SameCycle x y := by
  obtain ⟨d, rfl, hd, rfl⟩ := apexFLabel_eq_inl hx
  obtain ⟨e, rfl, -, he⟩ := apexFLabel_eq_inl hy
  have hnot : ∀ n j, (M.φ ^ n) d ≠ M.α (c j) := by
    intro n j h
    obtain ⟨j', n', h'⟩ := exists_firstHitAt (c := c) ⟨n, j, h⟩
    exact hd j' ⟨n', h'⟩
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 ((M.face_eq_iff d e).1 he.symm)
  exact sameCycle_iff_nat.2 ⟨n, addApex_φ_pow_inl hnot n⟩

/-- 面数加 `m`：所有角 `c i` 都在面 `B` 里，且沿 `φ` 从 `σ (c i)` 出发第一个碰到的 `α (c ·)` 是
`α (c (i+1))`。面 `B` 被换成 `m + 1` 个新面，其余面不变。 -/
theorem addApex_numF (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) :
    (M.addApex m c).numF = M.numF + m := by
  have hαB : ∀ j, M.face (M.α (c j)) = B := fun j => (M.cornerFace_eq (c j)).symm.trans (hB j)
  have hitB : ∀ d j, M.FirstHit c d j → M.face d = B := by
    rintro d j ⟨n, h1, -⟩
    rw [← hαB j, ← h1]
    exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
  have hfib : ∀ x y, M.apexFLabel c x = M.apexFLabel c y → (M.addApex m c).φ.SameCycle x y := by
    intro x y h
    rcases hx : M.apexFLabel c x with F | i
    · rw [hx] at h
      exact addApex_sameCycle_of_apexFLabel_inl hx h.symm
    · rw [hx] at h
      exact (addApex_sameCycle_of_apexFLabel hc hx).trans
        (addApex_sameCycle_of_apexFLabel hc h.symm).symm
  have hrange : Set.range (M.apexFLabel c) = {z | z ≠ Sum.inl B} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩ hx
      obtain ⟨d, rfl, hd, hdB⟩ := apexFLabel_eq_inl hx
      obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 ((M.face_eq_iff d (M.α (c 0))).1 (hdB.trans (hαB 0).symm))
      obtain ⟨j, n', h'⟩ := exists_firstHitAt (c := c) ⟨n, 0, hn⟩
      exact hd j ⟨n', h'⟩
    · intro hz
      rcases z with F | i
      · obtain ⟨d, rfl⟩ := M.face_surjective F
        have hd : ∀ j, ¬ M.FirstHit c d j := fun j h => hz (by rw [hitB d j h])
        exact ⟨Sum.inl d, apexFLabel_inl_of_not hd⟩
      · exact ⟨Sum.inr (i, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).φ)) = Nat.card M.Face + m
  rw [natCard_sameCycle_eq_range _ _ (apexFLabel_φ hc hseg) hfib, hrange, Set.coe_ofPred]
  have h := Nat.card_congr (Equiv.optionSubtypeNe (Sum.inl B : M.Face ⊕ Fin (m + 1)))
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_sum,
    Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at h
  omega

/-- 第 `i` 个新面的半边：`inr (i, true)`、`inr (i+1, false)`，以及 `B` 上从 `σ (c i)` 到
`α (c (i+1))` 的那一段 `(φ ^ k) (σ (c i))`（`k ≤ n`，`n` 是第一次碰到 `α (c (i+1))` 的步数）。
即新面为 `inr (i,true) → inl (σ (c i)) → … → inl (α (c (i+1))) → inr (i+1,false) → inr (i,true)`。 -/
theorem addApex_face_apex_iff (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c i)) (i + 1) n) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).φ.SameCycle (Sum.inr (i, true)) x ↔
      x = Sum.inr (i, true) ∨ x = Sum.inr (i + 1, false) ∨
        ∃ k ≤ n, x = Sum.inl ((M.φ ^ k) (M.σ (c i))) := by
  have hαB : ∀ j, M.face (M.α (c j)) = B := fun j => (M.cornerFace_eq (c j)).symm.trans (hB j)
  have hσB : ∀ j, M.face (M.σ (c j)) = B := hB
  constructor
  · intro h
    have hl := (label_eq_of_sameCycle (apexFLabel_φ hc hseg) h).symm
    rw [apexFLabel_inr_true] at hl
    rcases x with d | ⟨i', _ | _⟩
    · right; right
      by_cases hex : ∃ j, M.FirstHit c d j
      · obtain ⟨j, nd, hd1, hd2⟩ := hex
        rw [apexFLabel_inl_of_firstHit hc ⟨nd, hd1, hd2⟩] at hl
        have hj : j = i + 1 := by rw [← Sum.inr_injective hl, sub_add_cancel]
        subst hj
        -- 往回走到最近的 `σ (c j)`
        have hdB : M.face d = B := by
          rw [← hαB (i + 1), ← hd1]
          exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
        have hex : ∃ s, ∃ j, (M.φ ^ s) (M.σ (c j)) = d := by
          obtain ⟨s, hs⟩ := sameCycle_iff_nat.1
            ((M.face_eq_iff (M.σ (c i)) d).1 ((hσB i).trans hdB.symm))
          exact ⟨s, i, hs⟩
        classical
        obtain ⟨j, hj⟩ := Nat.find_spec hex
        set s := Nat.find hex with hs_def
        have hmin : ∀ r < s, ∀ j', (M.φ ^ r) (M.σ (c j)) ≠ M.α (c j') := by
          intro r hr j' h
          have h1 : (M.φ ^ (r + 1)) (M.σ (c j)) = M.σ (c j') := by
            rw [pow_succ', Perm.mul_apply, h, φ_apply, M.α_α']
          have h2 : (M.φ ^ (s - (r + 1))) (M.σ (c j')) = d := by
            rw [← h1, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (show r + 1 ≤ s by omega), hj]
          exact Nat.find_min hex (show s - (r + 1) < s by omega) ⟨j', h2⟩
        have hfa : M.FirstHitAt c (M.σ (c j)) (i + 1) (s + nd) := by
          refine ⟨by rw [add_comm s nd, pow_add, Perm.mul_apply, hj, hd1], fun k hk j' => ?_⟩
          by_cases hks : k < s
          · exact hmin k hks j'
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hks)
            rw [add_comm s t, pow_add, Perm.mul_apply, hj]
            exact hd2 t (by omega) j'
        obtain ⟨nj, hnj⟩ := hseg j
        have hji : j = i := add_right_cancel (hfa.unique hc hnj).1.symm
        subst hji
        have := (hfa.unique hc hn).2
        exact ⟨s, by omega, by rw [hj]⟩
      · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at hl; cases hl
    · right; left
      rw [apexFLabel_inr_false] at hl
      rw [← Sum.inr_injective hl, sub_add_cancel]
    · left
      rw [apexFLabel_inr_true] at hl
      rw [Sum.inr_injective hl]
  · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
    · exact Perm.SameCycle.refl _ _
    · exact (addApex_sameCycle_of_apexFLabel hc (by rw [apexFLabel_inr_false, add_sub_cancel_right])).symm
    · refine (addApex_sameCycle_of_apexFLabel hc ?_).symm
      rw [apexFLabel_inl_of_firstHit hc ⟨n - k, hn.of_le hk⟩, add_sub_cancel_right]

/-- 不是 `B` 的面原样保留：它的半边在新地图里仍是同一个圈。 -/
theorem addApex_face_inl_iff {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) {d : D}
    (hd : M.face d ≠ B) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).φ.SameCycle (Sum.inl d) x ↔ ∃ e, x = Sum.inl e ∧ M.φ.SameCycle d e := by
  have hnot : ∀ n j, (M.φ ^ n) d ≠ M.α (c j) := by
    intro n j h
    apply hd
    rw [← (M.cornerFace_eq (c j)).symm.trans (hB j), ← h]
    exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact ⟨_, addApex_φ_pow_inl hnot n, (Perm.SameCycle.refl _ _).pow_right⟩
  · rintro ⟨e, rfl, h⟩
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact sameCycle_iff_nat.2 ⟨n, addApex_φ_pow_inl hnot n⟩

/-- Euler 示性数不变。 -/
theorem addApex_euler (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : (M.addApex m c).euler = M.euler := by
  unfold euler
  rw [addApex_numV M hc, addApex_numE M c, addApex_numF hc hB hseg]
  push_cast
  ring

/-- 球面地图在一个面里加中心点仍是球面地图。 -/
theorem addApex_isSphere (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (hM : M.IsSphere) :
    (M.addApex m c).IsSphere :=
  ⟨addApex_connected M hc hM.1, (addApex_euler hc hB hseg).trans hM.2⟩

/-- 环面地图在一个面里加中心点仍是环面地图。 -/
theorem addApex_isTorus (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (hM : M.IsTorus) :
    (M.addApex m c).IsTorus :=
  ⟨addApex_connected M hc hM.1, (addApex_euler hc hB hseg).trans hM.2⟩

end Faces

end GNW.CMap
