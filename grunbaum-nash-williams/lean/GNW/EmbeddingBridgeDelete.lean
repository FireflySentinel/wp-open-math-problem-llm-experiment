module

public import GNW.EmbeddingBridgeCover

@[expose] public section

/-!
# 允许自环的删边，与带删除集合的覆盖引理

`EmbeddingRestrict.lean` 的删边引理 `exists_isRestrict` 要求整张地图没有自环。这里把条件减弱为：
被删的每个半边所在的 `σ` 圈里都还有一个不被删的半边（被删的边不会把一个顶点删空）。
自环在这个条件下也能删，面数估计不变。

* `CMap.isRestrict_insert'`、`CMap.exists_isRestrict'`：减弱条件后的删边。
* `Bridge.exists_rotation_of_cover'`：多重图地图（可以有自环，自环与其他要丢掉的半边放进 `L`）
  经 `κ` 覆盖简单图 `G` 时，`G` 有旋转系统，面数估计与 `exists_rotation_of_cover` 相同。
-/

open Equiv Function

namespace GNW

set_option linter.unusedSectionVars false

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

open Equiv.Perm

private lemma pow_mem_pair {f : Perm D} {a b : D} (ha : f a = b) (hb : f b = a) (n : ℕ) :
    (f ^ n) a = a ∨ (f ^ n) a = b := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · right; exact ha
    · left; exact hb

private lemma mem_pair_of_sameCycle {f : Perm D} {a b y : D} (ha : f a = b) (hb : f b = a)
    (h : f.SameCycle a y) : y = a ∨ y = b := by
  obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
  rcases pow_mem_pair ha hb n with h' | h'
  · left; rw [← hn, h']
  · right; rw [← hn, h']

/-- 再删一条边（半边对 `d, α d`），条件是 `d` 的 `σ` 圈里有一个删后仍保留的半边。 -/
lemma isRestrict_insert' {T : Finset D} {σT αT : Perm D} (h : M.IsRestrict T σT αT) {d : D}
    (hd : d ∉ T) (hd' : M.α d ∉ T)
    (hy : ∃ y, y ∉ insert d (insert (M.α d) T) ∧ M.σ.SameCycle d y) :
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
            have hψd'' : ψ d' = d := by rw [← hinv]; simp
            have hσd'' : σT d' = d := by rw [← hψd', hψd'']
            obtain ⟨y, hyT, hyc⟩ := hy
            rw [mem] at hyT
            push Not at hyT
            have hyc' : σT.SameCycle d y := h.sameCycle_ge d y hd hyT.2.2 hyc
            rcases mem_pair_of_sameCycle e hσd'' hyc' with h5 | h5
            · exact hyT.1 h5
            · exact hyT.2.1 h5
          · rw [swap_apply_of_ne_of_ne (Ne.symm hinv) hdd'.symm, hψd']
            exact hσd'
        have h3 : numCycles (removeFrom (removeFrom ψ d) d') =
            numCycles (removeFrom ψ d) + 1 := numCycles_removeFrom_of_ne hψ1
        omega
    have hc : 2 * numCycles M.φ + T.card ≤ 2 * numCycles φT := h.card_le
    rw [hcard, heq]
    omega

/-- 对 `α` 封闭、且不把任何顶点删空的半边集合都能删去（允许自环）。 -/
theorem exists_isRestrict' (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T)
    (hy : ∀ x ∈ T, ∃ y, y ∉ T ∧ M.σ.SameCycle x y) :
    ∃ σT αT : Perm D, M.IsRestrict T σT αT := by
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
    have hy₀ : ∀ x ∈ T₀, ∃ y, y ∉ T₀ ∧ M.σ.SameCycle x y := by
      intro x hx
      obtain ⟨y, hyT, hyc⟩ := hy x ((hmem x).1 hx).2.2
      exact ⟨y, fun h' => hyT ((hmem y).1 h').2.2, hyc⟩
    obtain ⟨σ₀, α₀, h₀⟩ := ih T₀ hsub hT₀cl hy₀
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
    have hyd : ∃ y, y ∉ insert d (insert (M.α d) T₀) ∧ M.σ.SameCycle d y := by
      rw [hTeq]; exact hy d hd
    exact ⟨_, _, hTeq ▸ M.isRestrict_insert' h₀ hdT₀ hd'T₀ hyd⟩

end CMap

namespace Bridge

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- 覆盖引理（允许自环）：`L` 是要丢掉的半边（对 `α` 封闭），`L` 外的半边经 `κ` 覆盖简单图 `G`，
且 `L` 里每个半边的顶点处都有 `L` 外的半边。那么 `G` 有旋转系统，
`2 · #面(M) + |G.Dart| ≤ 2 · #面(ρ) + |D|`。 -/
theorem exists_rotation_of_cover' (M : CMap D) (L : Finset D) (hLα : ∀ x ∈ L, M.α x ∈ L)
    (κ : D → G.Dart)
    (hα : ∀ x, x ∉ L → κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, x ∉ L → y ∉ L → (M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst))
    (hL : ∀ x ∈ L, ∃ y, y ∉ L ∧ M.σ.SameCycle x y)
    (hsurj : ∀ e, ∃ x, x ∉ L ∧ κ x = e) :
    ∃ ρ : G.RotationSystem,
      2 * numCycles M.φ + Nat.card G.Dart ≤ 2 * ρ.numFaces + Nat.card D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hLα' : ∀ x, x ∉ L → M.α x ∉ L := by
    intro x hx h'
    apply hx
    have := hLα _ h'
    rwa [M.α_α] at this
  choose xs hxsL hxs using hsurj
  let idx : G.Dart → ℕ := fun e => (Fintype.equivFin G.Dart e : ℕ)
  have hidx : Injective idx := fun a b h => (Fintype.equivFin G.Dart).injective (Fin.ext h)
  let s : G.Dart → D := fun e => if idx e < idx e.symm then xs e else M.α (xs e.symm)
  have hsL : ∀ e, s e ∉ L := by
    intro e
    by_cases h : idx e < idx e.symm
    · simp only [s, h, ↓reduceIte]; exact hxsL e
    · simp only [s, h, ↓reduceIte]; exact hLα' _ (hxsL _)
  have hκs : ∀ e, κ (s e) = e := by
    intro e
    by_cases h : idx e < idx e.symm
    · simp only [s, h, ↓reduceIte, hxs]
    · simp only [s, h, ↓reduceIte]
      rw [hα _ (hxsL _), hxs, SimpleGraph.Dart.symm_symm]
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
  have hns : ∀ e, s e ∉ T := fun e he => (hmemT _).1 he ⟨e, rfl⟩
  have hyT : ∀ x ∈ T, ∃ y, y ∉ T ∧ M.σ.SameCycle x y := by
    intro x _
    have toS : ∀ z, z ∉ L → M.σ.SameCycle z (s (κ z)) := by
      intro z hz
      rw [hσ _ _ hz (hsL _), hκs]
    by_cases hxL : x ∈ L
    · obtain ⟨y, hyL, hyc⟩ := hL x hxL
      exact ⟨s (κ y), hns _, hyc.trans (toS y hyL)⟩
    · exact ⟨s (κ x), hns _, toS x hxL⟩
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict' T hT hyT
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
        rw [← hcomm, hσ _ _ (hsL _) (hsL _), hκs, hκs] at h2
        exact h2.symm
      sameCycle := fun e f hef => by
        have h1 : M.σ.SameCycle (s e) (s f) := by
          rw [hσ _ _ (hsL _) (hsL _), hκs, hκs]; exact hef
        have h2 := h.sameCycle_ge _ _ (hns e) (hns f) h1
        exact (sameCycle_semiconj_iff hsinj hcomm e f).1 h2 }
  refine ⟨ρ, ?_⟩
  have hfaces : numCycles (σT * αT) =
      numCycles ρ.toCMap.φ + Nat.card {x : D // ¬ x ∈ Set.range s} := by
    refine numCycles_semiconj hsinj (fun b => ?_) (fun x => x ∈ Set.range s) (fun x => ?_)
      (fun x hx => ?_)
    · show s (σ' (b.symm)) = σT (αT (s b))
      rw [hcomm, h.α_apply, ite_eq_right (hns b), hsymm]
    · exact Iff.rfl
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, ite_eq_left hxT, h.σ_fixed x hxT]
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

/-- 用 Euler 示性数写出的形式。 -/
theorem exists_rotation_euler_of_cover' (M : CMap D) (L : Finset D)
    (hLα : ∀ x ∈ L, M.α x ∈ L) (κ : D → G.Dart)
    (hα : ∀ x, x ∉ L → κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, x ∉ L → y ∉ L → (M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst))
    (hL : ∀ x ∈ L, ∃ y, y ∉ L ∧ M.σ.SameCycle x y)
    (hsurj : ∀ e, ∃ x, x ∉ L ∧ κ x = e) :
    ∃ ρ : G.RotationSystem,
      2 * (Nat.card V : ℤ) + 2 * numCycles M.φ - Nat.card D ≤ 2 * ρ.euler := by
  obtain ⟨ρ, hρ⟩ := exists_rotation_of_cover' M L hLα κ hα hσ hL hsurj
  refine ⟨ρ, ?_⟩
  rw [two_mul_euler]
  have : (2 * numCycles M.φ + Nat.card G.Dart : ℤ) ≤ 2 * ρ.numFaces + Nat.card D := by
    exact_mod_cast hρ
  linarith

end Bridge

end GNW
