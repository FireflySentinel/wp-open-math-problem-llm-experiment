module

public import GNW.Embedding
public import GNW.EmbeddingCount
public import GNW.EmbeddingRestrict

@[expose] public section

/-!
# 从多重图的组合地图得到简单图的旋转系统

设 `M : CMap D` 是一个组合地图（允许重边，但没有自环），`κ : D → G.Dart` 把它的半边映到简单图
`G` 的半边上：`κ` 与边对合交换、`σ` 的轨道恰好是 `κ` 的尾相同的类、`κ` 满射。
那么删去多余的平行半边，得到 `G` 的旋转系统 `ρ`，面数满足
`2 · #面(M) + |G.Dart| ≤ 2 · #面(ρ) + |D|`（每删一条边面数至多减一）。

* `two_mul_natCard_edgeSet`：`2 · |E| = |Dart|`。
* `two_mul_euler`：`2 · ρ.euler = 2|V| - |Dart| + 2 · #面`。
* `exists_rotation_of_cover`：上面的主引理。
* `exists_rotation_euler_of_cover`：用 Euler 示性数写出的形式。
-/

open Equiv Function

namespace GNW.Bridge

set_option linter.unusedSectionVars false

/-- 半边数是边数的两倍。 -/
lemma two_mul_natCard_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * Nat.card G.edgeSet = Nat.card G.Dart := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := G.Dart), G.dart_card_eq_twice_card_edges,
    SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- `2 · ρ.euler = 2|V| - |Dart| + 2 · #面`。 -/
lemma two_mul_euler {V : Type*} [Finite V] {G : SimpleGraph V} (ρ : G.RotationSystem) :
    2 * ρ.euler = 2 * (Nat.card V : ℤ) - Nat.card G.Dart + 2 * ρ.numFaces := by
  have h := two_mul_natCard_edgeSet G
  unfold SimpleGraph.RotationSystem.euler
  have h' : (2 : ℤ) * (Nat.card G.edgeSet : ℤ) = (Nat.card G.Dart : ℤ) := by exact_mod_cast h
  linarith

lemma numFaces_eq {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem) :
    ρ.numFaces = numCycles ρ.toCMap.φ := rfl

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- 主引理：多重图地图经 `κ` 覆盖简单图 `G` 时，`G` 有旋转系统，面数至多少掉多余的边数。 -/
theorem exists_rotation_of_cover (M : CMap D) (κ : D → G.Dart)
    (hα : ∀ x, κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst)
    (hsurj : Surjective κ) :
    ∃ ρ : G.RotationSystem,
      2 * numCycles M.φ + Nat.card G.Dart ≤ 2 * ρ.numFaces + Nat.card D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hloop : ∀ x, ¬ M.σ.SameCycle x (M.α x) := by
    intro x hx
    rw [hσ, hα, SimpleGraph.Dart.symm_toProd] at hx
    exact (κ x).adj.ne hx
  -- 选一个满射的截面，并让它与边对合相容
  choose xs hxs using hsurj
  let idx : G.Dart → ℕ := fun e => (Fintype.equivFin G.Dart e : ℕ)
  have hidx : Injective idx := fun a b h => (Fintype.equivFin G.Dart).injective (Fin.ext h)
  let s : G.Dart → D := fun e => if idx e < idx e.symm then xs e else M.α (xs e.symm)
  have hκs : ∀ e, κ (s e) = e := by
    intro e
    by_cases h : idx e < idx e.symm
    · simp only [s, h, ↓reduceIte, hxs]
    · simp only [s, h, ↓reduceIte, hα, hxs, SimpleGraph.Dart.symm_symm]
  have hsinj : Injective s := fun a b h => by rw [← hκs a, ← hκs b, h]
  have hsymm : ∀ e, s e.symm = M.α (s e) := by
    intro e
    have hne : idx e ≠ idx e.symm := fun h => (SimpleGraph.Dart.symm_ne e) (hidx h).symm
    have hss : e.symm.symm = e := SimpleGraph.Dart.symm_symm e
    show (if idx e.symm < idx e.symm.symm then xs e.symm else M.α (xs e.symm.symm)) =
      M.α (if idx e < idx e.symm then xs e else M.α (xs e.symm))
    rw [hss]
    by_cases h : idx e < idx e.symm
    · have h' : ¬ idx e.symm < idx e := by omega
      simp only [h, h', ↓reduceIte]
    · have h' : idx e.symm < idx e := by omega
      simp only [h, h', ↓reduceIte, M.α_α]
  -- 被删的半边
  set T : Finset D := Finset.univ.filter (fun x => x ∉ Set.range s) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ x ∉ Set.range s := by intro x; simp [hTdef]
  have hT : ∀ x ∈ T, M.α x ∈ T := by
    intro x hx
    rw [hmemT] at hx ⊢
    rintro ⟨e, he⟩
    apply hx
    refine ⟨e.symm, ?_⟩
    rw [hsymm, he, M.α_α]
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict hloop T hT
  have hns : ∀ e, s e ∉ T := fun e he => (hmemT _).1 he ⟨e, rfl⟩
  have hrange : ∀ (f : Perm D), (∀ x ∈ T, f x = x) → ∀ e, f (s e) ∈ Set.range s := by
    intro f hf e
    by_contra hc
    have hT' : f (s e) ∈ T := (hmemT _).2 hc
    have := hf _ hT'
    exact hns e (f.injective this ▸ hT')
  have hσTfix : ∀ x ∈ T, σT x = x := h.σ_fixed
  have hσTfix' : ∀ x ∈ T, σT⁻¹ x = x := by
    intro x hx
    have := hσTfix x hx
    rw [Perm.inv_eq_iff_eq]; exact this.symm
  let f1 : G.Dart → G.Dart := fun e => κ (σT (s e))
  let f2 : G.Dart → G.Dart := fun e => κ (σT⁻¹ (s e))
  have hf1 : ∀ e, s (f1 e) = σT (s e) := by
    intro e
    obtain ⟨e', he'⟩ := hrange σT hσTfix e
    simp only [f1, ← he', hκs]
  have hf2 : ∀ e, s (f2 e) = σT⁻¹ (s e) := by
    intro e
    obtain ⟨e', he'⟩ := hrange σT⁻¹ hσTfix' e
    simp only [f2, ← he', hκs]
  let σ' : Perm G.Dart :=
    { toFun := f1
      invFun := f2
      left_inv := fun e => hsinj (by rw [hf2, hf1]; simp)
      right_inv := fun e => hsinj (by rw [hf1, hf2]; simp) }
  have hcomm : ∀ e, s (σ' e) = σT (s e) := hf1
  let ρ : G.RotationSystem :=
    { σ := σ'
      fst_σ := fun e => by
        have h1 : σT.SameCycle (s e) (σT (s e)) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        have h2 := h.sameCycle_le _ _ h1
        rw [← hcomm, hσ, hκs, hκs] at h2
        exact h2.symm
      sameCycle := fun e f hef => by
        have h1 : M.σ.SameCycle (s e) (s f) := by rw [hσ, hκs, hκs]; exact hef
        have h2 := h.sameCycle_ge _ _ (hns e) (hns f) h1
        exact (sameCycle_semiconj_iff hsinj hcomm e f).1 h2 }
  refine ⟨ρ, ?_⟩
  have hfaces : numCycles (σT * αT) =
      numCycles ρ.toCMap.φ + Nat.card {x : D // ¬ x ∈ Set.range s} := by
    refine numCycles_semiconj hsinj (fun b => ?_) (fun x => x ∈ Set.range s) (fun x => ?_)
      (fun x hx => ?_)
    · show s (σ' (b.symm)) = σT (αT (s b))
      rw [hcomm, h.α_apply, if_neg (hns b), hsymm]
    · exact Iff.rfl
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, if_pos hxT, h.σ_fixed x hxT]
  have hTcard : Nat.card {x : D // ¬ x ∈ Set.range s} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hDcard : Nat.card D = Nat.card G.Dart + T.card := by
    have h1 : Nat.card (Set.range s) = Nat.card G.Dart :=
      (Nat.card_congr (Equiv.ofInjective s hsinj)).symm
    have h2 : Nat.card (Set.range s) + Nat.card {x : D // ¬ x ∈ Set.range s} = Nat.card D := by
      have e := Nat.card_congr (Equiv.sumCompl (fun x : D => x ∈ Set.range s))
      rw [Nat.card_sum] at e
      exact e
    omega
  have hc := h.card_le
  rw [numFaces_eq]
  omega

/-- 用 Euler 示性数写出的形式：`2|V| + 2 · #面(M) - |D| ≤ 2 · ρ.euler`。 -/
theorem exists_rotation_euler_of_cover (M : CMap D) (κ : D → G.Dart)
    (hα : ∀ x, κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst)
    (hsurj : Surjective κ) :
    ∃ ρ : G.RotationSystem,
      2 * (Nat.card V : ℤ) + 2 * numCycles M.φ - Nat.card D ≤ 2 * ρ.euler := by
  obtain ⟨ρ, hρ⟩ := exists_rotation_of_cover M κ hα hσ hsurj
  refine ⟨ρ, ?_⟩
  rw [two_mul_euler]
  have : (2 * numCycles M.φ + Nat.card G.Dart : ℤ) ≤ 2 * ρ.numFaces + Nat.card D := by
    exact_mod_cast hρ
  linarith

end GNW.Bridge
