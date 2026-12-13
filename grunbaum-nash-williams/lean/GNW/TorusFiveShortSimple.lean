module

public import GNW.TorusTightSimple

@[expose] public section

/-!
# 短弧（PROOF.md 5.2）第三块：另一种“紧即简单”

`GNW/TorusTightSimple.lean` 的 `isSimple_of_card` 要两个类在方向 `Y` 上取同一值。这里换成：两个都满足弱对偶的类
`XA`、`XB`，差 `Δ = XA - XB` 本原且 `[Δ, Y] = 1`，`[XA, Y] ≤ [XA, Δ]`。类为 `Y`、恰过 `[XA, Y]` 个顶点的曲线是简单的。

用于类为 `Γ - T` 的闭曲线（`XA = cls A`、`XB = cls B`、`Δ = Γ`，`[Γ, Γ - T] = [T, Γ] = 1`，`[A, Γ - T] = N - σ ≤ N`）。

证明照 `isSimple_of_min_pf`：顶点或面重复时把角对列表劈成两个闭角对列表；两段的类 `Z₁ + Z₂ = Y`，
各自满足两个弱对偶。`A` 的不等式两段都取等，于是 `[Δ, Zᵢ] ≥ 0`、和为 `1`，有一段 `[Δ, Zᵢ] = 0`，
即 `Zᵢ = t • Δ`，顶点数 `t [XA, Δ] ≥ [XA, Y]`，比总数还多，矛盾。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

theorem fs_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hΔp : Lattice.Primitive (XA - XB))
    (hΔ : det (XA - XB) Y = 1) (hle : det XA Y ≤ det XA (XA - XB)) {c₁ c₂ : ℤ}
    (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁)
    (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁) (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) :
    False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eΔ : det (XA - XB) Y = det (XA - XB) Z₁ + det (XA - XB) Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have d1 : 0 ≤ det (XA - XB) Z₁ := by rw [tdet_sub_left]; linarith
  have d2 : 0 ≤ det (XA - XB) Z₂ := by rw [tdet_sub_left]; linarith
  have key : ∀ Z : ℤ × ℤ, det (XA - XB) Z = 0 → 1 ≤ det XA Z → det XA Y ≤ det XA Z := by
    intro Z hZ0 h1
    obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hΔp (V := Z) (by
      simp only [Lattice.det]
      simp only [det] at hZ0
      linarith)
    have e : det XA (t • (XA - XB)) = t * det XA (XA - XB) := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e] at h1 ⊢
    have hpos : 0 < det XA (XA - XB) := by linarith
    have ht : 1 ≤ t := by
      by_contra h
      push_neg at h
      nlinarith
    nlinarith
  rcases (show det (XA - XB) Z₁ = 0 ∨ det (XA - XB) Z₂ = 0 by omega) with h | h
  · have := key Z₁ h (by linarith)
    linarith
  · have := key Z₂ h (by linarith)
    linarith

theorem fs_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB)) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine fs_lattice hΔp hΔ hle (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega

/-- **紧即简单**（差为 `Δ`、`[Δ, Y] = 1` 的版本）。 -/
theorem fs_isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB))
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple := by
  have hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m := by
    intro m S' hS'
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := fs_split τ hY hwdA hwdB hΔp hΔ hle hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm

end GNW.CMap.TorusCoords
