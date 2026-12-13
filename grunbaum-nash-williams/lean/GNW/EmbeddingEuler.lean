module

public import GNW.Embedding
public import GNW.EmbeddingCount

@[expose] public section

/-!
# 组合地图的 Euler 示性数：奇偶性与上界

* `CMap.numV_eq` 等：顶点、边、面数就是 `σ`、`α`、`φ` 的圈数。
* `sign_eq_neg_one_pow`：`sign f = (-1) ^ (card - numCycles f)`。
* `CMap.even_euler`：`V - E + F` 是偶数。
* `numCycles_add_le`（Ree 不等式）：
  `numCycles f + numCycles g + numCycles (f * g) ≤ card + 2 * numOrbits f g`，
  其中 `numOrbits f g` 是 `⟨f, g⟩` 的轨道数。
* `CMap.numComponents`、`CMap.connected_iff_numComponents_le_one`、
  `CMap.euler_le_two_mul_numComponents`，以及连通地图的 `euler ≤ 2`、`euler = 2 ∨ euler ≤ 0`。
-/

open Equiv Function

namespace GNW

set_option linter.unusedSectionVars false

section PermFacts

open Equiv.Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## 圈数的基本事实 -/

lemma numCycles_one : numCycles (1 : Perm X) = Fintype.card X := by
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := X)]
  symm
  apply Nat.card_eq_of_bijective (Quotient.mk (SameCycle.setoid (1 : Perm X)))
  refine ⟨fun a b h => ?_, Quotient.mk_surjective⟩
  exact sameCycle_one.1 (Quotient.exact h)

lemma numCycles_le_card (f : Perm X) : numCycles f ≤ Fintype.card X := by
  unfold numCycles
  rw [← Nat.card_eq_fintype_card (α := X)]
  exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective

/-- 置换的符号由圈数决定（加法形式）。 -/
theorem sign_eq_neg_one_pow_add (f : Perm X) :
    Perm.sign f = (-1) ^ (Fintype.card X + numCycles f) := by
  induction f using Equiv.Perm.swap_induction_on' with
  | one =>
    rw [numCycles_one, ← two_mul, pow_mul]
    simp
  | mul_swap f x y hxy ih =>
    rw [Perm.sign_mul, Perm.sign_swap hxy, ih]
    by_cases h : f.SameCycle x y
    · rw [numCycles_mul_swap_of_sameCycle hxy h, ← add_assoc, pow_succ]
    · have h' := numCycles_mul_swap_of_not_sameCycle h
      rw [← h', ← add_assoc, pow_succ, mul_assoc]
      simp

/-- 置换的符号由圈数决定。 -/
theorem sign_eq_neg_one_pow (f : Perm X) :
    Perm.sign f = (-1) ^ (Fintype.card X - numCycles f) := by
  rw [sign_eq_neg_one_pow_add]
  have h := numCycles_le_card f
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card X = numCycles f + k := ⟨_, (Nat.add_sub_cancel' h).symm⟩
  rw [hk, Nat.add_sub_cancel_left, add_comm (numCycles f) k, add_assoc, ← two_mul, pow_add,
    pow_mul]
  simp

/-- 无不动点的对合：圈数的二倍等于元素个数。 -/
theorem two_mul_numCycles_of_involutive (f : Perm X) (hff : ∀ a, f (f a) = a)
    (hne : ∀ a, f a ≠ a) : 2 * numCycles f = Fintype.card X := by
  classical
  have hpow : ∀ (n : ℕ) (a : X), (f ^ n) a = a ∨ (f ^ n) a = f a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [pow_succ', mul_apply]
      rcases ih a with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (hff a)
  have hsc : ∀ a b : X, f.SameCycle b a ↔ b = a ∨ b = f a := by
    intro a b
    rw [sameCycle_iff_nat]
    constructor
    · rintro ⟨n, hn⟩
      rcases hpow n b with h | h
      · exact Or.inl (h ▸ hn)
      · right; rw [← hn, h, hff]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simp [hff]⟩
  have hfib : ∀ q : Quotient (SameCycle.setoid f),
      (Finset.univ.filter fun b => Quotient.mk (SameCycle.setoid f) b = q).card = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      have : (Finset.univ.filter fun b => Quotient.mk (SameCycle.setoid f) b =
          Quotient.mk (SameCycle.setoid f) a) = {a, f a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [Quotient.eq]
        exact hsc a b
      rw [this, Finset.card_pair (hne a).symm]
  unfold numCycles
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := Quotient.mk (SameCycle.setoid f)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-! ## 两个置换生成的轨道 -/

/-- `f`、`g` 生成的群的轨道关系。 -/
def orbRel (f g : Perm X) : X → X → Prop := Relation.EqvGen (fun a b => b = f a ∨ b = g a)

lemma orbRel_equivalence (f g : Perm X) : Equivalence (orbRel f g) :=
  Relation.EqvGen.is_equivalence _

/-- `⟨f, g⟩` 的轨道等价关系。 -/
def orbSetoid (f g : Perm X) : Setoid X := ⟨orbRel f g, orbRel_equivalence f g⟩

/-- `⟨f, g⟩` 的轨道个数。 -/
noncomputable def numOrbits (f g : Perm X) : ℕ := Nat.card (Quotient (orbSetoid f g))

variable {f g : Perm X}

lemma orbRel_left (a : X) : orbRel f g a (f a) := Relation.EqvGen.rel _ _ (Or.inl rfl)
lemma orbRel_right (a : X) : orbRel f g a (g a) := Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- 每一步都留在某个等价关系里，则生成的等价关系也在它里面。 -/
lemma eqvGen_le {r : X → X → Prop} {S : X → X → Prop} (hS : Equivalence S)
    (h : ∀ a b, r a b → S a b) {a b : X} (hab : Relation.EqvGen r a b) : S a b := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl a => exact hS.refl a
  | symm a b _ ih => exact hS.symm ih
  | trans a b c _ _ ih1 ih2 => exact hS.trans ih1 ih2

/-- 若 `h` 的每一步都在 `⟨f, g⟩` 的轨道里，则 `h` 的圈也在里面。 -/
lemma orbRel_of_sameCycle {h : Perm X} (hstep : ∀ c, orbRel f g c (h c)) {a b : X}
    (hab : h.SameCycle a b) : orbRel f g a b := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hab
  clear hab
  induction n with
  | zero => exact (orbRel_equivalence f g).refl a
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact (orbRel_equivalence f g).trans ih (hstep _)

lemma orbRel_of_sameCycle_mul {a b : X} (hab : (f * g).SameCycle a b) : orbRel f g a b :=
  orbRel_of_sameCycle (fun c => (orbRel_equivalence f g).trans (orbRel_right c)
    (orbRel_left (g c))) hab

lemma orbRel_of_sameCycle_right {a b : X} (hab : g.SameCycle a b) : orbRel f g a b :=
  orbRel_of_sameCycle orbRel_right hab

/-- `⟨f, 1⟩` 的轨道数不少于 `f` 的圈数（其实相等）。 -/
lemma numCycles_le_numOrbits_one (f : Perm X) : numCycles f ≤ numOrbits f 1 := by
  unfold numCycles numOrbits
  have hle : ∀ a b, orbRel f 1 a b → f.SameCycle a b := fun a b hab =>
    eqvGen_le (sameCycle_equivalence f) (fun a b h => by
      rcases h with h | h
      · rw [h]; exact (SameCycle.refl f a).apply_right
      · rw [h, Perm.one_apply]) hab
  exact Nat.card_le_card_of_surjective
    (Quotient.map' id (fun a b h => hle a b h) : Quotient (orbSetoid f 1) → _)
    (fun q => by
      induction q using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ a, rfl⟩)

/-! ## Ree 不等式 -/

section Step

/-! 设 `x ≠ y` 在 `g` 的同一个圈里，`g' := g * swap x y`（于是 `g = g' * swap x y`）。
记 `R := orbRel f g`、`S := orbRel f g'`。 -/

variable {x y : X}

lemma orbRel_swap_step (hxy : g.SameCycle x y) :
    ∀ a b, orbRel f (g * swap x y) a b → orbRel f g a b := by
  intro a b hab
  have hR := orbRel_equivalence f g
  have hRxy : orbRel f g x y := orbRel_of_sameCycle_right hxy
  have hsw : ∀ c, orbRel f g c (swap x y c) := by
    intro c
    rcases eq_or_ne c x with rfl | hcx
    · rw [swap_apply_left]; exact hRxy
    rcases eq_or_ne c y with rfl | hcy
    · rw [swap_apply_right]; exact hR.symm hRxy
    rw [swap_apply_of_ne_of_ne hcx hcy]; exact hR.refl c
  refine eqvGen_le hR (fun c d hcd => ?_) hab
  rcases hcd with rfl | rfl
  · exact orbRel_left c
  · rw [mul_apply]; exact hR.trans (hsw c) (orbRel_right _)

/-- `R ⊆ S ∪ （把 x、y 两类合并）`。 -/
lemma orbRel_le_merge (z w : X) (hzw : orbRel f g z w) :
    orbRel f (g * swap x y) z w ∨
      ((orbRel f (g * swap x y) z x ∨ orbRel f (g * swap x y) z y) ∧
        (orbRel f (g * swap x y) w x ∨ orbRel f (g * swap x y) w y)) := by
  set S := orbRel f (g * swap x y) with hSdef
  have hS : Equivalence S := orbRel_equivalence f _
  let T : X → X → Prop := fun z w => S z w ∨ ((S z x ∨ S z y) ∧ (S w x ∨ S w y))
  have hT : Equivalence T := by
    refine ⟨fun a => Or.inl (hS.refl a), ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩)
      · exact Or.inl (hS.symm h)
      · exact Or.inr ⟨h2, h1⟩
    · rintro a b c (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (hS.trans h h')
      · refine Or.inr ⟨?_, h2'⟩
        rcases h1' with h1' | h1'
        · exact Or.inl (hS.trans h h1')
        · exact Or.inr (hS.trans h h1')
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (hS.trans (hS.symm h') h2)
        · exact Or.inr (hS.trans (hS.symm h') h2)
      · exact Or.inr ⟨h1, h2'⟩
  refine eqvGen_le hT (fun c d hcd => ?_) hzw
  rcases hcd with rfl | rfl
  · exact Or.inl (orbRel_left c)
  · -- g c = (g * swap x y) (swap x y c)
    have hg : g c = (g * swap x y) (swap x y c) := by simp
    rcases eq_or_ne c x with rfl | hcx
    · right
      refine ⟨Or.inl (hS.refl _), Or.inr ?_⟩
      rw [hg, swap_apply_left]
      exact hS.symm (orbRel_right _)
    rcases eq_or_ne c y with rfl | hcy
    · right
      refine ⟨Or.inr (hS.refl _), Or.inl ?_⟩
      rw [hg, swap_apply_right]
      exact hS.symm (orbRel_right _)
    left
    rw [hg, swap_apply_of_ne_of_ne hcx hcy]
    exact orbRel_right c

/-- `x, y` 已在 `S` 的同一类：轨道关系不变。 -/
lemma numOrbits_eq_of_orbRel (hxy : g.SameCycle x y) (hS : orbRel f (g * swap x y) x y) :
    numOrbits f g = numOrbits f (g * swap x y) := by
  have heq : orbSetoid f g = orbSetoid f (g * swap x y) := by
    have hS' := orbRel_equivalence f (g * swap x y)
    ext a b
    show orbRel f g a b ↔ orbRel f (g * swap x y) a b
    constructor
    · intro h
      rcases orbRel_le_merge a b h with h | ⟨h1, h2⟩
      · exact h
      · have ha : orbRel f (g * swap x y) a x := by
          rcases h1 with h1 | h1
          · exact h1
          · exact hS'.trans h1 (hS'.symm hS)
        have hb : orbRel f (g * swap x y) b x := by
          rcases h2 with h2 | h2
          · exact h2
          · exact hS'.trans h2 (hS'.symm hS)
        exact hS'.trans ha (hS'.symm hb)
    · exact orbRel_swap_step hxy a b
  unfold numOrbits
  rw [heq]

/-- `x, y` 不在 `S` 的同一类：轨道数减一。 -/
lemma numOrbits_add_one_of_not_orbRel (hxy : g.SameCycle x y)
    (hS : ¬ orbRel f (g * swap x y) x y) :
    numOrbits f g + 1 = numOrbits f (g * swap x y) := by
  classical
  set S := orbRel f (g * swap x y) with hSdef
  have hSe : Equivalence S := orbRel_equivalence f _
  have hRe : Equivalence (orbRel f g) := orbRel_equivalence f g
  have hRxy : orbRel f g x y := orbRel_of_sameCycle_right hxy
  have hSR : ∀ a b, S a b → orbRel f g a b := orbRel_swap_step hxy
  unfold numOrbits
  rw [show orbSetoid f g = ⟨orbRel f g, hRe⟩ from rfl,
    show orbSetoid f (g * swap x y) = ⟨S, hSe⟩ from rfl,
    natCard_quotient hRe, natCard_quotient hSe, card_classes hRe x y, card_classes hSe x y]
  simp only [hRxy, hS, ↓reduceIte]
  have hav : ∀ z, (¬ orbRel f g z x ∧ ¬ orbRel f g z y) ↔ (¬ S z x ∧ ¬ S z y) := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (hSR _ _ h), fun h => h2 (hSR _ _ h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases orbRel_le_merge z x h with h | ⟨h', -⟩
        · exact h1 h
        · rcases h' with h' | h'
          · exact h1 h'
          · exact h2 h'
      · rcases orbRel_le_merge z y h with h | ⟨h', -⟩
        · exact h2 h
        · rcases h' with h' | h'
          · exact h1 h'
          · exact h2 h'
  have hcls : ∀ z, ¬ orbRel f g z x → ¬ orbRel f g z y → ∀ w, orbRel f g z w ↔ S z w := by
    intro z h1 h2 w
    constructor
    · intro h
      rcases orbRel_le_merge z w h with h | ⟨h', -⟩
      · exact h
      · rcases h' with h' | h'
        · exact absurd (hSR _ _ h') h1
        · exact absurd (hSR _ _ h') h2
    · exact hSR z w
  rw [avoidClasses_congr x y hav hcls]

end Step

/-- Ree 不等式：`c(f) + c(g) + c(fg) ≤ |X| + 2 k(f, g)`。 -/
theorem numCycles_add_le (f g : Perm X) :
    numCycles f + numCycles g + numCycles (f * g) ≤ Fintype.card X + 2 * numOrbits f g := by
  induction hm : Fintype.card X - numCycles g using Nat.strong_induction_on generalizing g with
  | _ m ih =>
    by_cases hg : g = 1
    · subst hg
      rw [numCycles_one, mul_one]
      have := numCycles_le_numOrbits_one f
      omega
    obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
      by_contra h
      exact hg (Perm.ext fun a => by
        by_contra ha
        exact h ⟨a, ha⟩)
    set y := g x with hy
    have hxy : x ≠ y := fun h => hx h.symm
    have hsc : g.SameCycle x y := ⟨1, by simp [hy]⟩
    have hc' : numCycles (g * swap x y) = numCycles g + 1 :=
      numCycles_mul_swap_of_sameCycle hxy hsc
    have hcard := numCycles_le_card (g * swap x y)
    have ih' := ih (Fintype.card X - numCycles (g * swap x y)) (by omega) (g * swap x y) rfl
    have hfg : f * g = f * (g * swap x y) * swap x y := by
      rw [mul_assoc, mul_assoc, swap_mul_self, mul_one]
    by_cases hS : orbRel f (g * swap x y) x y
    · have hk := numOrbits_eq_of_orbRel (f := f) hsc hS
      have hfc : numCycles (f * g) ≤ numCycles (f * (g * swap x y)) + 1 := by
        rw [hfg]
        by_cases h : (f * (g * swap x y)).SameCycle x y
        · rw [numCycles_mul_swap_of_sameCycle hxy h]
        · have := numCycles_mul_swap_of_not_sameCycle h
          omega
      omega
    · have hk := numOrbits_add_one_of_not_orbRel (f := f) hsc hS
      have hnot : ¬ (f * (g * swap x y)).SameCycle x y := fun h => hS (orbRel_of_sameCycle_mul h)
      have hfc : numCycles (f * g) + 1 = numCycles (f * (g * swap x y)) := by
        rw [hfg]; exact numCycles_mul_swap_of_not_sameCycle hnot
      omega

end PermFacts

/-! ## 组合地图 -/

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

lemma numV_eq : M.numV = numCycles M.σ := rfl
lemma numE_eq : M.numE = numCycles M.α := rfl
lemma numF_eq : M.numF = numCycles M.φ := rfl

/-- 每条边恰有两个半边。 -/
theorem two_mul_numE : 2 * M.numE = Fintype.card D :=
  two_mul_numCycles_of_involutive M.α M.α_α M.α_ne

/-- `V - E + F` 是偶数。 -/
theorem even_euler : Even M.euler := by
  have hs : Perm.sign M.φ = Perm.sign M.σ * Perm.sign M.α := Perm.sign_mul _ _
  rw [sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, ← pow_add,
    ← M.numV_eq, ← M.numE_eq, ← M.numF_eq, ← M.two_mul_numE] at hs
  have hs' := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs'
  have hab : Even (2 * M.numE + M.numF) ↔
      Even (2 * M.numE + M.numV + (2 * M.numE + M.numE)) := by
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite] at hs'
    split_ifs at hs' with h1 h2 h2 <;> tauto
  clear hs hs'
  unfold euler
  simp only [Int.even_add, Int.even_sub, Int.even_coe_nat, Nat.even_add] at hab ⊢
  have h2 : Even (2 * M.numE) := even_two_mul _
  tauto

/-- 连通分支个数：`σ`、`α` 生成的等价关系的类数。 -/
noncomputable def numComponents : ℕ := numOrbits M.σ M.α

/-- `Connected` 里用的单步关系。 -/
def step (M : CMap D) (x y : D) : Prop := y = M.σ x ∨ y = M.α x

lemma reflTransGen_pow (f : Perm D) (hf : ∀ a, M.step a (f a)) (a : D) (n : ℕ) :
    Relation.ReflTransGen M.step a ((f ^ n) a) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (hf _)

lemma reflTransGen_symm_step {a b : D} (h : M.step a b) : Relation.ReflTransGen M.step b a := by
  have key : ∀ f : Perm D, (∀ c, M.step c (f c)) → ∀ c, Relation.ReflTransGen M.step (f c) c := by
    intro f hf c
    have hpos := orderOf_pos f
    have hpow := M.reflTransGen_pow f hf (f c) (orderOf f - 1)
    rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one] at hpow
  rcases h with rfl | rfl
  · exact key M.σ (fun c => Or.inl rfl) a
  · exact key M.α (fun c => Or.inr rfl) a

lemma reflTransGen_symm {a b : D} (h : Relation.ReflTransGen M.step a b) :
    Relation.ReflTransGen M.step b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact (M.reflTransGen_symm_step hcd).trans ih

lemma eqvGen_iff_reflTransGen (a b : D) :
    Relation.EqvGen M.step a b ↔ Relation.ReflTransGen M.step a b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Relation.ReflTransGen.single h
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact M.reflTransGen_symm ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hcd ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hcd)

lemma orbRel_eq_eqvGen : orbRel M.σ M.α = Relation.EqvGen M.step := rfl

theorem connected_iff_numComponents_le_one : M.Connected ↔ M.numComponents ≤ 1 := by
  unfold numComponents numOrbits
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  · intro h
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
      induction q using Quotient.inductionOn with
      | h b =>
        apply Quotient.sound
        show orbRel M.σ M.α a b
        rw [orbRel_eq_eqvGen, eqvGen_iff_reflTransGen]
        exact h a b
  · intro h a b
    have := Subsingleton.elim (Quotient.mk (orbSetoid M.σ M.α) a) (Quotient.mk _ b)
    have hab : orbRel M.σ M.α a b := Quotient.exact this
    rw [orbRel_eq_eqvGen, eqvGen_iff_reflTransGen] at hab
    exact hab

theorem connected_iff_numComponents_eq_one [Nonempty D] :
    M.Connected ↔ M.numComponents = 1 := by
  rw [connected_iff_numComponents_le_one]
  have : 0 < M.numComponents := by
    unfold numComponents numOrbits
    have : Nonempty (Quotient (orbSetoid M.σ M.α)) :=
      Nonempty.map (Quotient.mk _) inferInstance
    exact Nat.card_pos
  omega

/-- `V - E + F ≤ 2 · (连通分支数)`。 -/
theorem euler_le_two_mul_numComponents : M.euler ≤ 2 * M.numComponents := by
  have h := numCycles_add_le M.σ M.α
  have h2 := M.two_mul_numE
  rw [← M.numV_eq, ← M.numE_eq, show M.σ * M.α = M.φ from rfl, ← M.numF_eq] at h
  unfold euler numComponents
  omega

theorem Connected.euler_le_two {M : CMap D} (h : M.Connected) : M.euler ≤ 2 := by
  have h1 := (M.connected_iff_numComponents_le_one).1 h
  have h2 := M.euler_le_two_mul_numComponents
  omega

theorem Connected.euler_eq_two_or_le_zero {M : CMap D} (h : M.Connected) :
    M.euler = 2 ∨ M.euler ≤ 0 := by
  have h1 := h.euler_le_two
  obtain ⟨k, hk⟩ := M.even_euler
  omega

end CMap

end GNW
