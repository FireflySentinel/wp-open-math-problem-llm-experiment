module

public import GNW.TorusFiveDiscPsi

@[expose] public section

/-!
# `ψ` 在不变分块上可加；子地图是球面

* `psi_sigma`：`f, g` 保持 `κ : X → ι` 的各个纤维时，`ψ f g` 是各纤维上 `ψ` 之和。
* `psi_le_zero`（Ree 不等式）、`psi_even`（符号）：任意两个置换的 `ψ` 是非正偶数。
* `psi_cmap`：组合地图上 `ψ σ α = χ − 2·(分支数)`。
* `exists_sphere`：在 `ψ ≥ −2` 的地图里删去第三块（`κ = 2`）的全部边，前两块（`κ = 0, 1`，彼此没有
  公共顶点，各自连通）中必有一块作为子地图是球面。
-/

open Equiv Function

namespace GNW

namespace FiveDisc

open Equiv.Perm

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma pred_pow_iff {f : Perm X} {P : X → Prop} (hf : ∀ x, P (f x) ↔ P x) (n : ℕ) (x : X) :
    P ((f ^ n) x) ↔ P x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]

lemma pred_iff_of_sameCycle {f : Perm X} {P : X → Prop} (hf : ∀ x, P (f x) ↔ P x) {a b : X}
    (h : f.SameCycle a b) : P a ↔ P b := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  exact (pred_pow_iff hf n a).symm

lemma pred_iff_of_orbRel {f g : Perm X} {P : X → Prop} (hf : ∀ x, P (f x) ↔ P x)
    (hg : ∀ x, P (g x) ↔ P x) {a b : X} (h : orbRel f g a b) : P a ↔ P b :=
  eqvGen_le (S := fun a b => (P a ↔ P b))
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun c d hcd => by
      rcases hcd with rfl | rfl
      · exact (hf c).symm
      · exact (hg c).symm) h

/-! ## 纤维上的置换 -/

section Sigma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : X → ι)

/-- `f` 在纤维 `κ⁻¹ i` 上的限制。 -/
abbrev cellPerm (f : Perm X) (hf : ∀ x, κ (f x) = κ x) (i : ι) : Perm {x // κ x = i} :=
  f.subtypePerm (fun x => by rw [hf])

theorem numCycles_sigma (f : Perm X) (hf : ∀ x, κ (f x) = κ x) :
    numCycles f = ∑ i, numCycles (cellPerm κ f hf i) := by
  classical
  unfold numCycles
  rw [← Nat.card_sigma]
  symm
  let Φ : (Σ i, Quotient (SameCycle.setoid (cellPerm κ f hf i))) →
      Quotient (SameCycle.setoid f) := fun s =>
    Quotient.lift (fun a => Quotient.mk (SameCycle.setoid f) a.1)
      (fun a b h => Quotient.sound (sameCycle_subtypePerm.1 h)) s.2
  apply Nat.card_eq_of_bijective Φ
  constructor
  · rintro ⟨i, q⟩ ⟨j, q'⟩ h
    induction q using Quotient.inductionOn with
    | h a =>
      induction q' using Quotient.inductionOn with
      | h b =>
        have hab : f.SameCycle a.1 b.1 := Quotient.exact h
        have hij : i = j := by
          rw [← a.2, ← b.2]
          exact ((pred_iff_of_sameCycle (P := fun x => κ x = κ a.1)
            (fun x => by rw [hf]) hab).1 rfl).symm
        subst hij
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        exact Quotient.sound (sameCycle_subtypePerm.2 hab)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨⟨κ x, Quotient.mk _ ⟨x, rfl⟩⟩, rfl⟩

lemma orbRel_cell_iff (f g : Perm X) (hf : ∀ x, κ (f x) = κ x) (hg : ∀ x, κ (g x) = κ x)
    (i : ι) (a b : {x // κ x = i}) :
    orbRel (cellPerm κ f hf i) (cellPerm κ g hg i) a b ↔ orbRel f g a.1 b.1 := by
  constructor
  · intro h
    refine eqvGen_le (S := fun a b : {x // κ x = i} => orbRel f g a.1 b.1)
      ⟨fun a => (orbRel_equivalence f g).refl _, fun h => (orbRel_equivalence f g).symm h,
        fun h1 h2 => (orbRel_equivalence f g).trans h1 h2⟩ (fun c d hcd => ?_) h
    rcases hcd with rfl | rfl
    · exact orbRel_left c.1
    · exact orbRel_right c.1
  · intro h
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only at h ⊢
    have key : ∀ x y, orbRel f g x y → ∀ (hx : κ x = i) (hy : κ y = i),
        orbRel (cellPerm κ f hf i) (cellPerm κ g hg i) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        intro hx hy
        rcases hr with rfl | rfl
        · exact orbRel_left (f := cellPerm κ f hf i) (g := cellPerm κ g hg i) ⟨x, hx⟩
        · exact orbRel_right (f := cellPerm κ f hf i) (g := cellPerm κ g hg i) ⟨x, hx⟩
      | refl x => intro hx _; exact (orbRel_equivalence _ _).refl _
      | symm x y _ ih => intro hx hy; exact (orbRel_equivalence _ _).symm (ih hy hx)
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz
        have hy : κ y = i := by
          rw [← hx]
          exact ((pred_iff_of_orbRel (P := fun w => κ w = κ x) (fun w => by rw [hf])
            (fun w => by rw [hg]) hxy).1 rfl)
        exact (orbRel_equivalence _ _).trans (ih1 hx hy) (ih2 hy hz)
    exact key a b h ha hb

theorem numOrbits_sigma (f g : Perm X) (hf : ∀ x, κ (f x) = κ x) (hg : ∀ x, κ (g x) = κ x) :
    numOrbits f g = ∑ i, numOrbits (cellPerm κ f hf i) (cellPerm κ g hg i) := by
  classical
  unfold numOrbits
  rw [← Nat.card_sigma]
  symm
  let Φ : (Σ i, Quotient (orbSetoid (cellPerm κ f hf i) (cellPerm κ g hg i))) →
      Quotient (orbSetoid f g) := fun s =>
    Quotient.lift (fun a => Quotient.mk (orbSetoid f g) a.1)
      (fun a b h => Quotient.sound ((orbRel_cell_iff κ f g hf hg _ a b).1 h)) s.2
  apply Nat.card_eq_of_bijective Φ
  constructor
  · rintro ⟨i, q⟩ ⟨j, q'⟩ h
    induction q using Quotient.inductionOn with
    | h a =>
      induction q' using Quotient.inductionOn with
      | h b =>
        have hab : orbRel f g a.1 b.1 := Quotient.exact h
        have hij : i = j := by
          rw [← a.2, ← b.2]
          exact ((pred_iff_of_orbRel (P := fun x => κ x = κ a.1) (fun x => by rw [hf])
            (fun x => by rw [hg]) hab).1 rfl).symm
        subst hij
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        exact Quotient.sound ((orbRel_cell_iff κ f g hf hg _ a b).2 hab)
  · intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨⟨κ x, Quotient.mk _ ⟨x, rfl⟩⟩, rfl⟩

theorem card_sigma_fibers : Fintype.card X = ∑ i, Fintype.card {x // κ x = i} := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv κ).symm

theorem psi_sigma (f g : Perm X) (hf : ∀ x, κ (f x) = κ x) (hg : ∀ x, κ (g x) = κ x) :
    psi f g = ∑ i, psi (cellPerm κ f hf i) (cellPerm κ g hg i) := by
  have hfg : ∀ x, κ ((f * g) x) = κ x := fun x => by rw [Perm.mul_apply, hf, hg]
  have hmul : ∀ i, cellPerm κ (f * g) hfg i = cellPerm κ f hf i * cellPerm κ g hg i := by
    intro i; ext x; rfl
  unfold psi
  rw [numCycles_sigma κ f hf, numCycles_sigma κ (f * g) hfg, numCycles_sigma κ g hg,
    numOrbits_sigma κ f g hf hg, card_sigma_fibers κ]
  simp only [hmul, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

end Sigma

/-! ## `ψ` 是非正偶数 -/

theorem psi_le_zero (f g : Perm X) : psi f g ≤ 0 := by
  have h := numCycles_add_le f g
  unfold psi
  omega

theorem psi_even (f g : Perm X) : Even (psi f g) := by
  have hs : Perm.sign (f * g) = Perm.sign f * Perm.sign g := Perm.sign_mul _ _
  rw [sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, sign_eq_neg_one_pow_add, ← pow_add] at hs
  have hs' := congrArg (fun u : ℤˣ => (u : ℤ)) hs
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs'
  have hpar : Even (Fintype.card X + numCycles (f * g)) ↔
      Even (Fintype.card X + numCycles f + (Fintype.card X + numCycles g)) := by
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite] at hs'
    split_ifs at hs' with h1 h2 h2 <;> tauto
  unfold psi
  simp only [Nat.even_add] at hpar
  rw [Int.even_sub, Int.even_sub, Int.even_add, Int.even_add]
  simp only [Int.even_coe_nat, even_two, Even.mul_right, true_iff]
  tauto

lemma psi_one : psi (1 : Perm X) 1 = 0 := by
  have h1 := numCycles_le_numOrbits_one (1 : Perm X)
  have h2 : numOrbits (1 : Perm X) 1 ≤ Fintype.card X := by
    unfold numOrbits
    rw [← Nat.card_eq_fintype_card (α := X)]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  rw [numCycles_one] at h1
  unfold psi
  rw [mul_one, numCycles_one]
  omega

/-! ## 组合地图 -/

theorem psi_cmap {Y : Type*} [Fintype Y] [DecidableEq Y] (N : CMap Y) :
    psi N.σ N.α = N.euler - 2 * N.numComponents := by
  have h := N.two_mul_numE
  unfold psi CMap.euler
  rw [N.numV_eq, N.numE_eq, N.numF_eq]
  show _ = _ - 2 * (numOrbits N.σ N.α : ℤ)
  have : N.φ = N.σ * N.α := rfl
  rw [this, N.numE_eq] at *
  omega

/-- 不变子集上的组合地图。 -/
def subMap {U : X → Prop} [DecidablePred U] (f g : Perm X) (hf : ∀ x, U (f x) ↔ U x)
    (hg : ∀ x, U (g x) ↔ U x) (hgg : ∀ x, U x → g (g x) = x) (hgne : ∀ x, U x → g x ≠ x) :
    CMap {x // U x} where
  σ := f.subtypePerm hf
  α := g.subtypePerm hg
  α_α x := Subtype.ext (by simp [hgg x.1 x.2])
  α_ne x h := hgne x.1 x.2 (congrArg Subtype.val h)

/-! ## 两块中必有一块是球面 -/

theorem exists_sphere (σ α : Perm X) (hαα : ∀ z, α (α z) = z) (hαne : ∀ z, α z ≠ z)
    (hloop : ∀ z, ¬ σ.SameCycle z (α z)) (hM : -2 ≤ psi σ α)
    (κ : X → Fin 3) (hκα : ∀ z, κ (α z) = κ z)
    (hκσ : ∀ a b, σ.SameCycle a b → κ a ≠ 2 → κ b ≠ 2 → κ a = κ b)
    (hconn : ∀ i : Fin 3, i ≠ 2 → ∀ a b, κ a = i → κ b = i →
      Relation.ReflTransGen (fun x y => κ y = i ∧ (σ.SameCycle x y ∨ y = α x)) a b)
    (hne : ∀ i : Fin 3, i ≠ 2 → ∃ a, κ a = i) :
    ∃ i : Fin 3, i ≠ 2 ∧ ∃ N : CMap {x // κ x = i}, N.IsSphere ∧ (∀ a, (N.α a).1 = α a.1) ∧
      ∀ a b, N.σ.SameCycle a b ↔ σ.SameCycle a.1 b.1 := by
  classical
  set T : Finset X := Finset.univ.filter fun z => κ z = 2 with hT
  have hmemT : ∀ z, z ∈ T ↔ κ z = 2 := by intro z; simp [hT]
  have hTα : ∀ z ∈ T, α z ∈ T := by
    intro z hz; rw [hmemT] at hz ⊢; rw [hκα]; exact hz
  obtain ⟨f, g, hd⟩ := exists_isDel σ α hαα hαne hloop T hTα
  -- `f`、`g` 保持 `κ`
  have hfT : ∀ z, z ∉ T → f z ∉ T := by
    intro z hz hfz
    have h1 := hd.f_fix _ hfz
    have : f z = z := f.injective h1
    exact hz (this ▸ hfz)
  have hf : ∀ z, κ (f z) = κ z := by
    intro z
    by_cases hz : z ∈ T
    · rw [hd.f_fix z hz]
    · have hsc : σ.SameCycle z (f z) :=
        hd.sc_le _ _ ((Perm.SameCycle.refl f z).apply_right)
      have h1 : κ z ≠ 2 := fun h => hz ((hmemT z).2 h)
      have h2 : κ (f z) ≠ 2 := fun h => hfT z hz ((hmemT _).2 h)
      exact (hκσ _ _ hsc h1 h2).symm
  have hg : ∀ z, κ (g z) = κ z := by
    intro z
    rw [hd.g_apply]
    split_ifs
    · rfl
    · exact hκα z
  have hgα : ∀ z, κ z ≠ 2 → g z = α z := by
    intro z hz
    rw [hd.g_apply, if_neg (fun h => hz ((hmemT z).1 h))]
  -- `ψ` 的分解
  have hsum := psi_sigma κ f g hf hg
  rw [Fin.sum_univ_three] at hsum
  have h2 : psi (cellPerm κ f hf 2) (cellPerm κ g hg 2) = 0 := by
    have e1 : cellPerm κ f hf 2 = 1 := by
      ext x; exact congrArg id (hd.f_fix x.1 ((hmemT _).2 x.2))
    have e2 : cellPerm κ g hg 2 = 1 := by
      ext x
      show g x.1 = x.1
      rw [hd.g_apply, if_pos ((hmemT _).2 x.2)]
    rw [e1, e2]; exact psi_one
  have hp0 := psi_le_zero (cellPerm κ f hf 0) (cellPerm κ g hg 0)
  have hp1 := psi_le_zero (cellPerm κ f hf 1) (cellPerm κ g hg 1)
  obtain ⟨k0, hk0⟩ := psi_even (cellPerm κ f hf 0) (cellPerm κ g hg 0)
  obtain ⟨k1, hk1⟩ := psi_even (cellPerm κ f hf 1) (cellPerm κ g hg 1)
  have hle := hd.psi_le
  -- 某一块的 `ψ` 为零
  have hzero : ∃ i : Fin 3, i ≠ 2 ∧ psi (cellPerm κ f hf i) (cellPerm κ g hg i) = 0 := by
    by_cases h0 : psi (cellPerm κ f hf 0) (cellPerm κ g hg 0) = 0
    · exact ⟨0, by decide, h0⟩
    · refine ⟨1, by decide, ?_⟩
      omega
  obtain ⟨i, hi2, hpi⟩ := hzero
  -- 这一块的地图
  let N : CMap {x // κ x = i} :=
    subMap (U := fun x => κ x = i) f g (fun x => by rw [hf]) (fun x => by rw [hg])
      (fun x hx => by
        have h1 : κ x ≠ 2 := by rw [hx]; exact hi2
        have h2 : κ (α x) ≠ 2 := by rw [hκα, hx]; exact hi2
        rw [hgα x h1, hgα (α x) h2, hαα])
      (fun x hx => by
        have h1 : κ x ≠ 2 := by rw [hx]; exact hi2
        rw [hgα x h1]; exact hαne x)
  have hNσ : N.σ = cellPerm κ f hf i := rfl
  have hNα : N.α = cellPerm κ g hg i := rfl
  have hsc : ∀ a b : {x // κ x = i}, N.σ.SameCycle a b ↔ σ.SameCycle a.1 b.1 := by
    intro a b
    rw [hNσ, sameCycle_subtypePerm]
    have ha : a.1 ∉ T := fun h => hi2 (a.2.symm.trans ((hmemT _).1 h))
    have hb : b.1 ∉ T := fun h => hi2 (b.2.symm.trans ((hmemT _).1 h))
    exact ⟨hd.sc_le _ _, hd.sc_ge _ _ ha hb⟩
  have hαval : ∀ a : {x // κ x = i}, (N.α a).1 = α a.1 := by
    intro a
    rw [hNα]
    exact hgα a.1 (by rw [a.2]; exact hi2)
  -- 连通
  have hNconn : N.Connected := by
    intro a b
    have hstep : ∀ x y : X, (hx : κ x = i) → κ y = i → (σ.SameCycle x y ∨ y = α x) →
        ∀ hy : κ y = i, Relation.ReflTransGen (fun u v => v = N.σ u ∨ v = N.α u)
          ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx _ hxy hy
      rcases hxy with hxy | hxy
      · have hs : N.σ.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := (hsc _ _).2 hxy
        obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 hs
        rw [← hn]
        exact N.reflTransGen_pow N.σ (fun c => Or.inl rfl) _ n
      · refine Relation.ReflTransGen.single (Or.inr ?_)
        apply Subtype.ext
        rw [hαval]; exact hxy
    have key : ∀ y, Relation.ReflTransGen (fun x y => κ y = i ∧ (σ.SameCycle x y ∨ y = α x))
        a.1 y → ∀ hy : κ y = i,
        Relation.ReflTransGen (fun u v => v = N.σ u ∨ v = N.α u) a ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail u v huv hst ih =>
        intro hv
        have hu : κ u = i := by
          rcases Relation.ReflTransGen.cases_tail huv with h | ⟨w, _, hw⟩
          · rw [h]; exact a.2
          · exact hw.1
        exact (ih hu).trans (hstep u v hu hst.1 hst.2 hv)
    exact key b.1 (hconn i hi2 a.1 b.1 a.2 b.2) b.2
  have hcomp : N.numComponents = 1 := by
    obtain ⟨a, ha⟩ := hne i hi2
    have : Nonempty {x // κ x = i} := ⟨⟨a, ha⟩⟩
    exact (N.connected_iff_numComponents_eq_one).1 hNconn
  have hψN : psi N.σ N.α = N.euler - 2 * N.numComponents := psi_cmap N
  rw [hNσ, hNα, hpi, hcomp] at hψN
  refine ⟨i, hi2, N, ⟨hNconn, by push_cast at hψN; linarith⟩, hαval, hsc⟩

end FiveDisc

end GNW
