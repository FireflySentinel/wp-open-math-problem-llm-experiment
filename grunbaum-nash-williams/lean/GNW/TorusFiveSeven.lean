module

public import GNW.TorusDigraph
public import GNW.TorusHomologyBasic

@[expose] public section

/-!
# PROOF.md 5.1 的 (7) 与它前后两段：`A` 上有向图的闭途径的类

`τ.ω (α d) = −τ.ω d`。圈组 `A` 在方向 `Γ` 上取到所有圈组的最大值，取到这个最大值的圈组的类只有
`τ.cls A` 与 `τ.cls B`，`τ.cls A − τ.cls B = Γ`。

* `walkCls_seven_simple`：简单闭途径 `W` 改接后仍是圈组、类为 `τ.cls A − walkCls W`，故
  `0 ≤ det (walkCls W) Γ`，取等号时 `walkCls W` 是 `0` 或 `Γ`。
* `walkCls_seven`：PROOF.md (7)。任意闭途径 `W`：`0 ≤ det (walkCls W) Γ`，取等号时
  `walkCls W = j • Γ`（`j : ℕ`）。
* `exists_simple_walkCls_eq`：`arcsAB A B` 的分解中有一条简单闭途径的类恰为 `Γ`（`Γ ≠ 0`）。
-/

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords)

private lemma det_sub_left_aux (x y z : ℤ × ℤ) : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-- `det T Γ = 1` 时 `Γ ≠ 0`。 -/
lemma ne_zero_of_det_eq_one {T Γ : ℤ × ℤ} (h : det T Γ = 1) : Γ ≠ 0 := by
  rintro rfl
  rw [GNW.det_zero_right] at h
  exact zero_ne_one h

/-- 简单闭途径的类：改接后仍是圈组，类为 `τ.cls A − walkCls W`；故 `det (walkCls W) Γ ≥ 0`，
取等号时 `walkCls W` 是 `0` 或 `Γ`。 -/
theorem walkCls_seven_simple {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ)
    {W : List M.Arc} (hW : M.IsSimpleClosedWalk A W) :
    0 ≤ det (M.walkCls τ.ω W) Γ ∧
      (det (M.walkCls τ.ω W) Γ = 0 → M.walkCls τ.ω W = 0 ∨ M.walkCls τ.ω W = Γ) := by
  have hF : M.IsFamily (M.rewire A W) := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W :=
    hW.rewire_sum τ.ω τ.ω_α hA
  have h1 := hmax _ hF
  rw [hc, det_sub_left_aux] at h1
  refine ⟨by linarith, fun h0 => ?_⟩
  have heq : det (τ.cls (M.rewire A W)) Γ = det (τ.cls A) Γ := by
    rw [hc, det_sub_left_aux, h0, sub_zero]
  rcases hedge _ hF heq with h | h
  · rw [hc] at h
    exact Or.inl (sub_eq_self.1 h)
  · rw [hc] at h
    right
    rw [← hd, ← h]
    abel

/-- 一列简单闭途径：类的 `det` 之和非负；和为零时每条的类都是 `0` 或 `Γ`。 -/
private lemma list_seven {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∀ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) →
      0 ≤ det (Ws.map (M.walkCls τ.ω)).sum Γ ∧
      (det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 →
        ∀ W ∈ Ws, M.walkCls τ.ω W = 0 ∨ M.walkCls τ.ω W = Γ)
  | [], _ => by
    refine ⟨?_, fun _ W hW => by simp at hW⟩
    simp only [List.map_nil, List.sum_nil, GNW.det_zero_left, le_refl]
  | W :: Ws, hWs => by
    have h1 := walkCls_seven_simple τ hA hmax hedge hd (hWs W (by simp))
    have h2 := list_seven hA hmax hedge hd Ws (fun W' h => hWs W' (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, GNW.det_add_left]
    refine ⟨by linarith [h1.1, h2.1], fun h0 W' hW' => ?_⟩
    have e1 : det (M.walkCls τ.ω W) Γ = 0 := by linarith [h1.1, h2.1]
    have e2 : det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 := by linarith [h1.1, h2.1]
    rcases List.mem_cons.1 hW' with rfl | hW'
    · exact h1.2 e1
    · exact h2.2 e2 W' hW'

/-- 每一项都是 `0` 或 `Γ` 的一列向量，和是 `j • Γ`（`j : ℕ`）。 -/
private lemma sum_eq_nsmul_of_zero_or (Γ : ℤ × ℤ) :
    ∀ L : List (ℤ × ℤ), (∀ x ∈ L, x = 0 ∨ x = Γ) → ∃ j : ℕ, L.sum = (j : ℤ) • Γ
  | [], _ => ⟨0, by simp⟩
  | x :: L, hL => by
    obtain ⟨j, hj⟩ := sum_eq_nsmul_of_zero_or Γ L (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons, hj]
    rcases hL x (by simp) with rfl | rfl
    · exact ⟨j, zero_add _⟩
    · refine ⟨j + 1, ?_⟩
      rw [Nat.cast_succ, add_smul, one_smul]
      abel

/-- **PROOF.md (7)**：`A` 上有向图的每条闭途径 `W` 满足 `0 ≤ det (walkCls W) Γ`，取等号时
`walkCls W = j • Γ`（`j : ℕ`）。 -/
theorem walkCls_seven {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ)
    {W : List M.Arc} (hW : M.IsClosedWalk A W) :
    0 ≤ det (M.walkCls τ.ω W) Γ ∧
      (det (M.walkCls τ.ω W) Γ = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • Γ) := by
  obtain ⟨Ws, hWs, -, hsum⟩ := hW.exists_simpleDecomp τ.ω
  rw [← hsum]
  have h := list_seven τ hA hmax hedge hd Ws hWs
  refine ⟨h.1, fun h0 => sum_eq_nsmul_of_zero_or Γ _ fun x hx => ?_⟩
  obtain ⟨W', hW', rfl⟩ := List.mem_map.1 hx
  exact h.2 h0 W' hW'

/-- **PROOF.md 5.1**：`A` 上有向图有一条简单闭途径，类恰为 `Γ = τ.cls A − τ.cls B`（`Γ ≠ 0`）：
`arcsAB A B` 分解成的各简单闭途径 `det` 非负、和为 `det Γ Γ = 0`，故每条的类是 `0` 或 `Γ`，
而类之和是 `Γ ≠ 0`。 -/
theorem exists_simple_walkCls_eq {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∃ W : List M.Arc, M.IsSimpleClosedWalk A W ∧ M.walkCls τ.ω W = Γ := by
  obtain ⟨Ws, hWs, -, hsum⟩ := CMap.arcsAB_decomp τ.ω τ.ω_α hA hB
  have hsum' : (Ws.map (M.walkCls τ.ω)).sum = Γ := hsum.trans hd
  have h := list_seven τ hA hmax hedge hd Ws hWs
  have h0 : det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 := by rw [hsum', GNW.det_self]
  by_contra hne
  apply hΓ
  rw [← hsum']
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨W', hW', rfl⟩ := List.mem_map.1 hx
  exact (h.2 h0 W' hW').resolve_right fun h' => hne ⟨W', hWs W' hW', h'⟩

/-- `exists_simple_walkCls_eq` 的 `det T Γ = 1` 形式（与 `five_hamiltonian` 的 `hTΓ` 对接）。 -/
theorem exists_simple_walkCls_eq_of_det {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    {Γ T : ℤ × ℤ} (hTΓ : det T Γ = 1)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∃ W : List M.Arc, M.IsSimpleClosedWalk A W ∧ M.walkCls τ.ω W = Γ :=
  exists_simple_walkCls_eq τ hA hB (ne_zero_of_det_eq_one hTΓ) hmax hedge hd

end GNW.CMap.TorusCoords
