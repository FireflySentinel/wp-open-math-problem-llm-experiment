module

public import GNW.Embedding
public import GNW.EmbeddingCount

@[expose] public section

/-!
# 删边：嵌入的 Euler 示性数不降

从图 `H` 的旋转系统删去不在子图 `G` 里的边，得到 `G` 的旋转系统，其 Euler 示性数不小于原来的。

做法：在 `H` 的半边集合 `D` 上固定工作。被删的半边集合 `T`（对 `α` 封闭）上，旋转 `σ_T`、
边对合 `α_T` 都取恒等，其余半边上 `σ_T` 是 `σ` 跳过 `T` 的首次返回，`α_T = α`。
每删一对半边 `d, α d`，把 `d`、`α d` 先后从 `σ_T` 的圈里摘下（`f * swap (f⁻¹ d) d`），
面置换 `σ_T * α_T` 变成 `ψ = φ_T * swap d (α d)` 再摘下 `d`、`α d`，圈数至少加一，
而被删半边各自成为不动点，所以真正的面数至多减一。
-/

open Equiv Function

namespace GNW

set_option linter.unusedSectionVars false

section Remove

variable {α : Type*} [Fintype α] [DecidableEq α]

open Equiv.Perm

private lemma perm_apply_inv (f : Perm α) (x : α) : f (f⁻¹ x) = x := by simp
private lemma perm_inv_apply (f : Perm α) (x : α) : f⁻¹ (f x) = x := by simp

/-- 把 `d` 从 `f` 的圈里摘下（摘下后 `d` 是不动点，其余半边的圈序不变）。 -/
def removeFrom (f : Perm α) (d : α) : Perm α := f * swap (f⁻¹ d) d

lemma removeFrom_apply_self (f : Perm α) (d : α) : removeFrom f d d = d := by
  simp [removeFrom, swap_apply_right]

lemma removeFrom_apply_of_fixed {f : Perm α} {d x : α} (hx : f x = x) :
    removeFrom f d x = x := by
  by_cases hxd : x = d
  · subst hxd; exact removeFrom_apply_self f x
  have hxa : x ≠ f⁻¹ d := by
    intro h
    apply hxd
    have h' : f x = d := by rw [h, perm_apply_inv]
    exact hx.symm.trans h'
  simp only [removeFrom, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxd, hx]

lemma removeFrom_eq_self {f : Perm α} {d : α} (hd : f d = d) : removeFrom f d = f := by
  have : f⁻¹ d = d := by rw [Perm.inv_eq_iff_eq, hd]
  ext x
  simp [removeFrom, this, swap_self]

lemma removeFrom_mul {f τ : Perm α} {d : α} (hτ : τ d = d) :
    removeFrom f d * τ = removeFrom (f * τ) d := by
  have hτ' : τ⁻¹ d = d := by rw [Perm.inv_eq_iff_eq, hτ]
  ext x
  simp only [removeFrom, Perm.mul_apply, mul_inv_rev]
  by_cases h1 : x = τ⁻¹ (f⁻¹ d)
  · subst h1
    rw [perm_apply_inv, swap_apply_left, swap_apply_left, hτ]
  by_cases h2 : x = d
  · subst h2
    rw [hτ, swap_apply_right, swap_apply_right]
    simp
  have h1' : τ x ≠ f⁻¹ d := by
    intro h; apply h1; rw [← h, perm_inv_apply]
  have h2' : τ x ≠ d := by
    intro h; apply h2; rw [← hτ] at h; exact τ.injective h
  rw [swap_apply_of_ne_of_ne h1' h2', swap_apply_of_ne_of_ne h1 h2]

lemma numCycles_removeFrom_of_ne {f : Perm α} {d : α} (hd : f d ≠ d) :
    numCycles (removeFrom f d) = numCycles f + 1 := by
  have hne : f⁻¹ d ≠ d := by
    intro h; apply hd; rw [Perm.inv_eq_iff_eq] at h; exact h.symm
  have hsc : f.SameCycle (f⁻¹ d) d := ⟨1, by simp⟩
  exact numCycles_mul_swap_of_sameCycle hne hsc

lemma numCycles_le_removeFrom (f : Perm α) (d : α) :
    numCycles f ≤ numCycles (removeFrom f d) := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd]
  · rw [numCycles_removeFrom_of_ne hd]; omega

lemma sameCycle_of_fixed {f : Perm α} {d w : α} (hd : f d = d) (h : f.SameCycle d w) :
    w = d :=
  (h.eq_of_left hd).symm

/-- 摘下 `d` 后，其余半边之间的同圈关系不变。 -/
lemma sameCycle_removeFrom_iff {f : Perm α} {d z w : α} (hz : z ≠ d) (hw : w ≠ d) :
    (removeFrom f d).SameCycle z w ↔ f.SameCycle z w := by
  by_cases hd : f d = d
  · rw [removeFrom_eq_self hd]
  set g := removeFrom f d with hg
  set a := f⁻¹ d with ha
  have hgd : g d = d := removeFrom_apply_self f d
  have hfg : g * swap a d = f := by
    rw [hg, removeFrom, mul_swap_mul_swap]
  have hne : a ≠ d := by
    intro h; apply hd; rw [ha, Perm.inv_eq_iff_eq] at h; exact h.symm
  have hnot : ¬ g.SameCycle a d := fun h => hne (sameCycle_of_fixed hgd h.symm)
  have key := sameCycle_mul_swap_iff_of_not hnot z w
  rw [hfg] at key
  have hzd : ¬ g.SameCycle z d := fun h => hz (sameCycle_of_fixed hgd h.symm)
  have hwd : ¬ g.SameCycle w d := fun h => hw (sameCycle_of_fixed hgd h.symm)
  rw [key]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd h2 hwd
      · exact absurd h1 hzd

lemma sameCycle_of_removeFrom {f : Perm α} {d z w : α}
    (h : (removeFrom f d).SameCycle z w) : f.SameCycle z w := by
  have hgd : removeFrom f d d = d := removeFrom_apply_self f d
  by_cases hz : z = d
  · subst hz
    rw [sameCycle_of_fixed hgd h]
  by_cases hw : w = d
  · subst hw
    rw [sameCycle_of_fixed hgd h.symm]
  exact (sameCycle_removeFrom_iff hz hw).1 h

end Remove

/-! ## 半共轭的置换：圈数比较 -/

section Semiconj

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Equiv.Perm

lemma pow_semiconj {f : Perm α} {g : Perm β} {ι : β → α} (hcomm : ∀ b, ι (g b) = f (ι b))
    (n : ℕ) (b : β) : ι ((g ^ n) b) = (f ^ n) (ι b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hcomm, ih, pow_succ', Perm.mul_apply]

lemma sameCycle_semiconj_iff {f : Perm α} {g : Perm β} {ι : β → α} (hι : Injective ι)
    (hcomm : ∀ b, ι (g b) = f (ι b)) (a b : β) :
    f.SameCycle (ι a) (ι b) ↔ g.SameCycle a b := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hι (by rw [pow_semiconj hcomm, hn])⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← pow_semiconj hcomm, hn]⟩

/-- 若 `ι` 把 `g` 半共轭进 `f`，且 `f` 在 `ι` 的像之外全是不动点，则
`f` 的圈数 = `g` 的圈数 + 像之外的点数。 -/
lemma numCycles_semiconj {f : Perm α} {g : Perm β} {ι : β → α} (hι : Injective ι)
    (hcomm : ∀ b, ι (g b) = f (ι b)) (p : α → Prop) (hp : ∀ x, p x ↔ ∃ b, ι b = x)
    (hfix : ∀ x, ¬ p x → f x = x) :
    numCycles f = numCycles g + Nat.card {x // ¬ p x} := by
  classical
  have hrange : ∀ (a : β) (y : α), f.SameCycle (ι a) y → p y := by
    intro a y h
    obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
    rw [← pow_semiconj hcomm] at hn
    exact (hp y).2 ⟨_, hn⟩
  let F : Quotient (SameCycle.setoid g) ⊕ {x // ¬ p x} → Quotient (SameCycle.setoid f) :=
    fun s => match s with
      | Sum.inl q => Quotient.lift (fun b => Quotient.mk (SameCycle.setoid f) (ι b))
          (fun a b h => Quotient.sound ((sameCycle_semiconj_iff hι hcomm a b).2 h)) q
      | Sum.inr x => Quotient.mk (SameCycle.setoid f) x.1
  have hF : Bijective F := by
    constructor
    · rintro (q1 | x1) (q2 | x2) h
      · induction q1 using Quotient.inductionOn
        induction q2 using Quotient.inductionOn
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_semiconj_iff hι hcomm _ _).1
          (Quotient.exact h)))
      · induction q1 using Quotient.inductionOn
        exact absurd (hrange _ _ (Quotient.exact h)) x2.2
      · induction q2 using Quotient.inductionOn
        exact absurd (hrange _ _ (Quotient.exact h).symm) x1.2
      · have h' : f.SameCycle x1.1 x2.1 := Quotient.exact h
        exact congrArg Sum.inr (Subtype.ext (h'.eq_of_left (hfix _ x1.2)))
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hx : p x
        · obtain ⟨b, rfl⟩ := (hp x).1 hx
          exact ⟨Sum.inl (Quotient.mk _ b), rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
  unfold numCycles
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum]

end Semiconj

/-! ## 组合地图上删去一组半边 -/

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

open Equiv.Perm

/-- 删去对 `α` 封闭的半边集合 `T` 后的旋转 `σT` 与边对合 `αT`（都放在整个 `D` 上，
`T` 里的半边是不动点）：

* `αT` 在 `T` 上是恒等，在 `T` 外是 `α`；
* `σT` 在 `T` 上是恒等；
* `σT` 的圈都落在 `σ` 的圈里，`T` 外同在一个 `σ` 圈的半边在 `σT` 下仍同圈；
* 圈数估计：`2 · #圈(φ) + |T| ≤ 2 · #圈(σT * αT)`，即每删一条边，`σT * αT` 的圈数至少加一。 -/
structure IsRestrict (T : Finset D) (σT αT : Perm D) : Prop where
  α_apply : ∀ x, αT x = if x ∈ T then x else M.α x
  σ_fixed : ∀ x ∈ T, σT x = x
  sameCycle_le : ∀ x y, σT.SameCycle x y → M.σ.SameCycle x y
  sameCycle_ge : ∀ x y, x ∉ T → y ∉ T → M.σ.SameCycle x y → σT.SameCycle x y
  card_le : 2 * numCycles M.φ + T.card ≤ 2 * numCycles (σT * αT)

lemma isRestrict_empty : M.IsRestrict ∅ M.σ M.α where
  α_apply := by simp
  σ_fixed := by simp
  sameCycle_le := fun _ _ h => h
  sameCycle_ge := fun _ _ _ _ h => h
  card_le := by
    show 2 * numCycles M.φ + (∅ : Finset D).card ≤ 2 * numCycles M.φ
    simp

/-- 再删一条边（半边对 `d, α d`），条件是没有自环：`α d` 不在 `d` 的 `σ` 圈里。 -/
lemma isRestrict_insert (hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x)) {T : Finset D}
    {σT αT : Perm D} (h : M.IsRestrict T σT αT) {d : D} (hd : d ∉ T) (hd' : M.α d ∉ T) :
    M.IsRestrict (insert d (insert (M.α d) T)) (removeFrom (removeFrom σT d) (M.α d))
      (αT * swap d (M.α d)) := by
  set d' := M.α d with hd'def
  have hdd' : d ≠ d' := (M.α_ne d).symm
  have hαd' : M.α d' = d := M.α_α d
  have hαTd : αT d = d' := by rw [h.α_apply, ite_eq_right hd]
  have hαTd' : αT d' = d := by rw [h.α_apply, ite_eq_right hd', hαd']
  have mem : ∀ x, x ∈ insert d (insert d' T) ↔ x = d ∨ x = d' ∨ x ∈ T := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Perm.mul_apply]
    by_cases h1 : x = d
    · subst h1
      rw [swap_apply_left, hαTd', ite_eq_left ((mem _).2 (Or.inl rfl))]
    by_cases h2 : x = d'
    · subst h2
      rw [swap_apply_right, hαTd, ite_eq_left ((mem _).2 (Or.inr (Or.inl rfl)))]
    rw [swap_apply_of_ne_of_ne h1 h2, h.α_apply]
    by_cases h3 : x ∈ T
    · rw [ite_eq_left h3, ite_eq_left ((mem _).2 (Or.inr (Or.inr h3)))]
    · rw [ite_eq_right h3, ite_eq_right (by rw [mem]; tauto)]
  · intro x hx
    rcases (mem x).1 hx with rfl | rfl | hx
    · exact removeFrom_apply_of_fixed (removeFrom_apply_self σT x)
    · exact removeFrom_apply_self _ _
    · exact removeFrom_apply_of_fixed (removeFrom_apply_of_fixed (h.σ_fixed x hx))
  · intro x y hxy
    exact h.sameCycle_le _ _ (sameCycle_of_removeFrom (sameCycle_of_removeFrom hxy))
  · intro x y hx hy hxy
    rw [mem] at hx hy
    push Not at hx hy
    rw [sameCycle_removeFrom_iff hx.2.1 hy.2.1, sameCycle_removeFrom_iff hx.1 hy.1]
    exact h.sameCycle_ge x y hx.2.2 hy.2.2 hxy
  · -- 圈数
    have hcard : (insert d (insert d' T)).card = T.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hd']
      rw [Finset.mem_insert]; push Not; exact ⟨hdd', hd⟩
    set φT := σT * αT with hφT
    set ψ := φT * swap d d' with hψ
    have hτd : (αT * swap d d') d = d := by rw [Perm.mul_apply, swap_apply_left, hαTd']
    have hτd' : (αT * swap d d') d' = d' := by rw [Perm.mul_apply, swap_apply_right, hαTd]
    have heq : removeFrom (removeFrom σT d) d' * (αT * swap d d') =
        removeFrom (removeFrom ψ d) d' := by
      rw [removeFrom_mul hτd', removeFrom_mul hτd, hψ, hφT, mul_assoc]
    have hψd : ψ d = σT d := by
      rw [hψ, Perm.mul_apply, swap_apply_left, hφT, Perm.mul_apply, hαTd']
    have hψd' : ψ d' = σT d' := by
      rw [hψ, Perm.mul_apply, swap_apply_right, hφT, Perm.mul_apply, hαTd]
    have hφd : φT d = σT d' := by rw [hφT, Perm.mul_apply, hαTd]
    have hφd' : φT d' = σT d := by rw [hφT, Perm.mul_apply, hαTd']
    have key : numCycles φT + 1 ≤ numCycles (removeFrom (removeFrom ψ d) d') := by
      by_cases hsc : φT.SameCycle d d'
      · have h1 : numCycles ψ = numCycles φT + 1 := numCycles_mul_swap_of_sameCycle hdd' hsc
        have h2 := numCycles_le_removeFrom ψ d
        have h3 := numCycles_le_removeFrom (removeFrom ψ d) d'
        omega
      · have h1 : numCycles ψ + 1 = numCycles φT := numCycles_mul_swap_of_not_sameCycle hsc
        have hσd : σT d ≠ d := by
          intro e
          apply hsc
          have : φT d' = d := by rw [hφd', e]
          have hs : φT.SameCycle d' d := ⟨1, by simpa using this⟩
          exact hs.symm
        have hσd' : σT d' ≠ d' := by
          intro e
          apply hsc
          have : φT d = d' := by rw [hφd, e]
          exact ⟨1, by simpa using this⟩
        have h2 : numCycles (removeFrom ψ d) = numCycles ψ + 1 :=
          numCycles_removeFrom_of_ne (by rw [hψd]; exact hσd)
        have hψ1 : removeFrom ψ d d' ≠ d' := by
          simp only [removeFrom, Perm.mul_apply]
          by_cases hinv : ψ⁻¹ d = d'
          · rw [hinv, swap_apply_left, hψd]
            intro e
            apply hloop d
            have : σT.SameCycle d (σT d) := sameCycle_apply_right.2 (SameCycle.refl _ _)
            have := h.sameCycle_le _ _ this
            rwa [e] at this
          · rw [swap_apply_of_ne_of_ne (Ne.symm hinv) hdd'.symm, hψd']
            exact hσd'
        have h3 : numCycles (removeFrom (removeFrom ψ d) d') =
            numCycles (removeFrom ψ d) + 1 := numCycles_removeFrom_of_ne hψ1
        omega
    have hc : 2 * numCycles M.φ + T.card ≤ 2 * numCycles φT := h.card_le
    rw [hcard, heq]
    omega

/-- 对 `α` 封闭的任意半边集合都能删去（没有自环时）。 -/
theorem exists_isRestrict (hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x)) (T : Finset D)
    (hT : ∀ x ∈ T, M.α x ∈ T) : ∃ σT αT : Perm D, M.IsRestrict T σT αT := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨_, _, M.isRestrict_empty⟩
    set T₀ := (T.erase d).erase (M.α d) with hT₀
    have hmem : ∀ x, x ∈ T₀ ↔ x ≠ M.α d ∧ x ≠ d ∧ x ∈ T := by
      intro x; simp [hT₀]
    have hdT₀ : d ∉ T₀ := by rw [hmem]; tauto
    have hd'T₀ : M.α d ∉ T₀ := by rw [hmem]; tauto
    have hsub : T₀ ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, hd, hdT₀⟩
      · intro x hx; exact ((hmem x).1 hx).2.2
    have hT₀cl : ∀ x ∈ T₀, M.α x ∈ T₀ := by
      intro x hx
      rw [hmem] at hx ⊢
      refine ⟨fun e => hx.2.1 (M.α.injective e), fun e => hx.1 ?_, hT x hx.2.2⟩
      rw [← e, M.α_α]
    obtain ⟨σ₀, α₀, h₀⟩ := ih T₀ hsub hT₀cl
    have hTeq : insert d (insert (M.α d) T₀) = T := by
      ext x
      rw [Finset.mem_insert, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hx⟩)
        · exact hd
        · exact hT _ hd
        · exact hx
      · intro hx
        by_cases h1 : x = d
        · exact Or.inl h1
        by_cases h2 : x = M.α d
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
    exact ⟨_, _, hTeq ▸ M.isRestrict_insert hloop h₀ hdT₀ hd'T₀⟩

end CMap

end GNW

/-! ## 旋转系统：删边后 Euler 示性数不降 -/

namespace SimpleGraph

namespace RotationSystem

open GNW Equiv Function

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma fst_eq_of_sameCycle_restrict {H : SimpleGraph V} [DecidableRel H.Adj] (ρ : H.RotationSystem)
    {x y : H.Dart} (h : ρ.σ.SameCycle x y) : x.fst = y.fst := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ρ.fst_σ, ih]

/-- 从较大图 `H` 的旋转系统删去不在 `G` 里的边，得到 `G` 的旋转系统，Euler 示性数不降。
（不需要连通。） -/
theorem exists_restrict_of_le {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (ρ : H.RotationSystem) : ∃ ρ' : G.RotationSystem, ρ.euler ≤ ρ'.euler := by
  classical
  set M := ρ.toCMap with hM
  have hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x) := by
    intro x hx
    have := fst_eq_of_sameCycle_restrict ρ hx
    exact x.fst_ne_snd this
  set T : Finset H.Dart := Finset.univ.filter (fun x => ¬ G.Adj x.fst x.snd) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ ¬ G.Adj x.fst x.snd := by intro x; simp [hTdef]
  have hT : ∀ x ∈ T, M.α x ∈ T := by
    intro x hx
    rw [hmemT] at hx ⊢
    intro h'
    exact hx h'.symm
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict hloop T hT
  -- `G` 的半边嵌入 `H` 的半边
  let ι : G.Dart → H.Dart := fun d => ⟨d.toProd, hGH d.adj⟩
  have hι : Injective ι := by
    intro a b hab
    have h' : (ι a).toProd = (ι b).toProd := congrArg Dart.toProd hab
    exact Dart.ext _ _ h'
  have hpres : ∀ x : H.Dart, G.Adj x.fst x.snd → G.Adj (σT x).fst (σT x).snd := by
    intro x hx
    have hxT : x ∉ T := by rw [hmemT]; exact not_not.2 hx
    by_contra hc
    have hc' : σT x ∈ T := (hmemT _).2 hc
    have := h.σ_fixed _ hc'
    exact hxT (σT.injective this ▸ hc')
  have hpres' : ∀ x : H.Dart, G.Adj x.fst x.snd → G.Adj (σT⁻¹ x).fst (σT⁻¹ x).snd := by
    intro x hx
    have hxT : x ∉ T := by rw [hmemT]; exact not_not.2 hx
    by_contra hc
    have hc' : σT⁻¹ x ∈ T := (hmemT _).2 hc
    have := h.σ_fixed _ hc'
    rw [perm_apply_inv] at this
    exact hxT (this ▸ hc')
  let f1 : G.Dart → G.Dart := fun d => ⟨(σT (ι d)).toProd, hpres (ι d) d.adj⟩
  let f2 : G.Dart → G.Dart := fun d => ⟨(σT⁻¹ (ι d)).toProd, hpres' (ι d) d.adj⟩
  have hf1 : ∀ d, ι (f1 d) = σT (ι d) := fun d => rfl
  have hf2 : ∀ d, ι (f2 d) = σT⁻¹ (ι d) := fun d => rfl
  let σ' : Perm G.Dart :=
    { toFun := f1
      invFun := f2
      left_inv := fun d => hι (by rw [hf2, hf1, perm_inv_apply])
      right_inv := fun d => hι (by rw [hf1, hf2, perm_apply_inv]) }
  have hcomm : ∀ d, ι (σ' d) = σT (ι d) := fun d => rfl
  have hnotT : ∀ d : G.Dart, ι d ∉ T := by
    intro d; rw [hmemT]; exact not_not.2 d.adj
  let ρ' : G.RotationSystem :=
    { σ := σ'
      fst_σ := fun d => by
        have h1 : σT.SameCycle (ι d) (σT (ι d)) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        exact (fst_eq_of_sameCycle_restrict ρ (h.sameCycle_le _ _ h1)).symm
      sameCycle := fun d e hde => by
        have h1 : ρ.σ.SameCycle (ι d) (ι e) := ρ.sameCycle (ι d) (ι e) hde
        have h2 := h.sameCycle_ge _ _ (hnotT d) (hnotT e) h1
        exact (sameCycle_semiconj_iff hι hcomm d e).1 h2 }
  refine ⟨ρ', ?_⟩
  -- 面数：`σT * αT` 的圈 = `ρ'` 的面 + `T` 里的不动点
  have hfaces : numCycles (σT * αT) =
      numCycles ρ'.toCMap.φ + Nat.card {x : H.Dart // ¬ G.Adj x.fst x.snd} := by
    refine numCycles_semiconj hι (fun b => ?_) (fun x => G.Adj x.fst x.snd) (fun x => ?_)
      (fun x hx => ?_)
    · show σT (ι b.symm) = σT (αT (ι b))
      rw [h.α_apply, ite_eq_right (hnotT b)]
      rfl
    · exact ⟨fun hx => ⟨⟨x.toProd, hx⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.adj⟩
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, ite_eq_left hxT, h.σ_fixed x hxT]
  have hTcard : Nat.card {x : H.Dart // ¬ G.Adj x.fst x.snd} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- 半边数
  let e : G.Dart ≃ {x : H.Dart // G.Adj x.fst x.snd} :=
    { toFun := fun d => ⟨ι d, d.adj⟩
      invFun := fun x => ⟨x.1.toProd, x.2⟩
      left_inv := fun d => rfl
      right_inv := fun x => rfl }
  have hdarts : Fintype.card H.Dart = Fintype.card G.Dart + T.card := by
    rw [Fintype.card_congr e, Fintype.card_subtype, hTdef,
      Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hEH : Fintype.card H.Dart = 2 * Nat.card H.edgeSet := by
    rw [H.dart_card_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  have hEG : Fintype.card G.Dart = 2 * Nat.card G.edgeSet := by
    rw [G.dart_card_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  have hc := h.card_le
  have e1 : ρ.numFaces = numCycles M.φ := rfl
  have e2 : ρ'.numFaces = numCycles ρ'.toCMap.φ := rfl
  unfold RotationSystem.euler
  rw [e1, e2]
  omega

/-- 从连通的较大图删边，嵌入的 Euler 示性数不降。 -/
theorem exists_restrict {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (_hG : G.Connected) (ρ : H.RotationSystem) :
    ∃ ρ' : G.RotationSystem, ρ.euler ≤ ρ'.euler :=
  exists_restrict_of_le hGH ρ

end RotationSystem

end SimpleGraph
