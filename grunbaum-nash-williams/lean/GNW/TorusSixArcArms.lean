module

public import GNW.TorusSixArcBase

@[expose] public section

/-!
# 第 6.2 节：下降臂与截短（GNW/TorusSixArc.lean 用）

`Arm φ G F`：从面 `F` 出发的路 `P 0 = F, P 1, …, P len`，第 `i` 步经过条带顶点 `v i`（`P i`、`P (i+1)` 都在
`v i` 处），`φ (P i) = φ F - i`，末面满足 `G`。

* `inStrip`：`F` 在条带 0 中时各面都在。`bound`：在同一顶点处 1-Lipschitz 的函数沿臂每步至多变一。
* `trunc`：在满足 `G` 的面处截断。`replace`：第 `i` 步的顶点处另有满足 `G`、值为 `φ F - (i+1)` 的面时，换成它并
  结束。`cut_face`：第 `j` 个面是第 `i` 个面按 `Γ` 的整数倍平移（`i < j`）时，把第 `j` 个面以后的部分平移回来接在
  第 `i` 个面后。`cut_vert`：第 `j` 步的顶点是第 `i` 步顶点的平移（`i < j`）时，从 `P i` 经 `v i` 直接走到第
  `j + 1` 个面的平移。`cons`：在前面加一步。
* `ArcCtx.exists_fArm`、`exists_gArm`：条带 0 中任一面有按 `f` 降到 `L` 间隙、按 `g` 降到 `R` 间隙的臂（沿测地线，
  同 `mdist_descent` 的证法，对 `fL_spec` 给出的距离归纳）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

variable (τ S) in
/-- 从 `F` 出发、按 `φ` 每步降一、止于满足 `G` 的面的路。 -/
structure Arm (φ : τ.SFace S → ℤ) (G : τ.SFace S → Prop) (F : τ.SFace S) where
  len : ℕ
  P : ℕ → τ.SFace S
  v : ℕ → D × ℤ × ℤ
  P0 : P 0 = F
  atL : ∀ i < len, τ.AtV S (P i) (v i)
  atR : ∀ i < len, τ.AtV S (P (i + 1)) (v i)
  val : ∀ i ≤ len, φ (P i) = φ F - i
  last : G (P len)

namespace Arm

variable {φ : τ.SFace S → ℤ} {G : τ.SFace S → Prop} {F : τ.SFace S}

/-- `F` 在条带 0 中时，臂上各面都在条带 0 中。 -/
lemma inStrip (A : τ.Arm S φ G F) (hF : τ.InStrip S F) : ∀ i ≤ A.len, τ.InStrip S (A.P i) := by
  intro i hi
  induction i with
  | zero => rw [A.P0]; exact hF
  | succ i ih =>
    have h := ih (by omega)
    by_cases he : A.P i = A.P (i + 1)
    · rw [← he]; exact h
    · exact InStrip.of_adj h ((A.atL i (by omega)).adj (A.atR i (by omega)) he)

/-- 在同一顶点处 1-Lipschitz 的函数沿臂每步至多变一。 -/
lemma bound (A : τ.Arm S φ G F) (hF : τ.InStrip S F) {ψ : τ.SFace S → ℤ}
    (hψ : ∀ X Y u, τ.InStrip S X → τ.AtV S X u → τ.AtV S Y u → |ψ X - ψ Y| ≤ 1) :
    ∀ i ≤ A.len, |ψ (A.P i) - ψ F| ≤ i := by
  intro i hi
  induction i with
  | zero => simp [A.P0]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hψ _ _ _ (A.inStrip hF i (by omega)) (A.atL i (by omega)) (A.atR i (by omega))
    rw [abs_sub_comm] at h2
    have h3 := abs_sub_le (ψ (A.P (i + 1))) (ψ (A.P i)) (ψ F)
    push_cast
    linarith

/-- 在满足 `G` 的面处截断。 -/
lemma trunc (A : τ.Arm S φ G F) {i : ℕ} (hi : i ≤ A.len) (hG : G (A.P i)) :
    ∃ A' : τ.Arm S φ G F, A'.len = i ∧ (∀ k ≤ i, A'.P k = A.P k) ∧ ∀ k < i, A'.v k = A.v k :=
  ⟨⟨i, A.P, A.v, A.P0, fun k hk => A.atL k (by omega), fun k hk => A.atR k (by omega),
    fun k hk => A.val k (by omega), hG⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- 第 `i` 步的顶点处另有满足 `G`、值为 `φ F - (i+1)` 的面：换成它并结束。 -/
lemma replace (A : τ.Arm S φ G F) {i : ℕ} (hi : i < A.len) {Z : τ.SFace S}
    (hZ : τ.AtV S Z (A.v i)) (hZv : φ Z = φ F - (i + 1)) (hZG : G Z) :
    ∃ A' : τ.Arm S φ G F, A'.len = i + 1 ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k ≤ i, A'.v k = A.v k := by
  refine ⟨⟨i + 1, fun k => if k ≤ i then A.P k else Z, A.v, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_,
    fun _ _ => rfl⟩
  · show (if 0 ≤ i then A.P 0 else Z) = F
    rw [ite_eq_left (Nat.zero_le _), A.P0]
  · intro k hk
    show τ.AtV S (if k ≤ i then A.P k else Z) (A.v k)
    rw [ite_eq_left (by omega)]
    exact A.atL k (by omega)
  · intro k hk
    show τ.AtV S (if k + 1 ≤ i then A.P (k + 1) else Z) (A.v k)
    by_cases h : k + 1 ≤ i
    · rw [ite_eq_left h]
      exact A.atR k (by omega)
    · rw [ite_eq_right h]
      obtain rfl : k = i := by omega
      exact hZ
  · intro k hk
    show φ (if k ≤ i then A.P k else Z) = φ F - k
    by_cases h : k ≤ i
    · rw [ite_eq_left h]
      exact A.val k (by omega)
    · rw [ite_eq_right h, hZv]
      obtain rfl : k = i + 1 := by omega
      push_cast
      ring
  · show G (if i + 1 ≤ i then A.P (i + 1) else Z)
    rw [ite_eq_right (by omega)]
    exact hZG
  · intro k hk
    show (if k ≤ i then A.P k else Z) = A.P k
    rw [ite_eq_left hk]

/-- 长为 `0` 的臂。 -/
lemma nil (hG : G F) : Nonempty (τ.Arm S φ G F) := by
  obtain ⟨p, -⟩ := τ.cover.face_surjective F.1
  refine ⟨⟨0, fun _ => F, fun _ => p, rfl, fun k hk => absurd hk (Nat.not_lt_zero k),
    fun k hk => absurd hk (Nat.not_lt_zero k), ?_, hG⟩⟩
  intro k hk
  obtain rfl : k = 0 := by omega
  simp

section Shift

variable (hS : S.IsSimple) (hF : τ.InStrip S F)
  (hsh : ∀ (X : τ.SFace S) (t : ℤ), τ.InStrip S X →
    φ (τ.sshift S (t • τ.curveCls S) X) = φ X + t * (n + 1))
  (hGsh : ∀ (X : τ.SFace S) (t : ℤ), G X → G (τ.sshift S (t • τ.curveCls S) X))
include hS hF hsh hGsh

/-- 面重复：第 `j` 个面是第 `i` 个面的平移时截短。 -/
lemma cut_face (A : τ.Arm S φ G F) {i j : ℕ} (hij : i < j) (hj : j ≤ A.len) {t : ℤ}
    (h : A.P j = τ.sshift S (t • τ.curveCls S) (A.P i)) :
    ∃ A' : τ.Arm S φ G F, A'.len + (j - i) = A.len ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k < i, A'.v k = A.v k := by
  have hPi := A.inStrip hF i (by omega)
  have hback : τ.sshift S ((-t) • τ.curveCls S) (A.P j) = A.P i := by
    rw [h, sshift_add, ← add_smul, add_neg_cancel, zero_smul, sshift_zero]
  have ht : t * ((n : ℤ) + 1) = (i : ℤ) - j := by
    have e1 := A.val j hj
    have e2 := A.val i (by omega)
    have e3 := hsh (A.P i) t hPi
    rw [← h] at e3
    linarith
  refine ⟨⟨A.len - (j - i),
    fun k => if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))),
    fun k => if k < i then A.v k else
      ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S),
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (if 0 < i then A.P 0 else τ.sshift S ((-t) • τ.curveCls S) (A.P (0 + (j - i)))) = F
    by_cases h0 : 0 < i
    · rw [ite_eq_left h0, A.P0]
    · rw [ite_eq_right h0]
      obtain rfl : i = 0 := by omega
      rw [show 0 + (j - 0) = j by omega, hback, A.P0]
  · intro k hk
    show τ.AtV S (if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))))
      (if k < i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases hk' : k < i
    · rw [ite_eq_left hk', ite_eq_left hk']
      exact A.atL k (by omega)
    · rw [ite_eq_right hk', ite_eq_right hk']
      exact (A.atL (k + (j - i)) (by omega)).translate _
  · intro k hk
    show τ.AtV S (if k + 1 < i then A.P (k + 1) else
        τ.sshift S ((-t) • τ.curveCls S) (A.P (k + 1 + (j - i))))
      (if k < i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases h1 : k + 1 < i
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact A.atR k (by omega)
    by_cases h2 : k < i
    · rw [ite_eq_right h1, ite_eq_left h2, show k + 1 + (j - i) = j by omega, hback]
      obtain rfl : i = k + 1 := by omega
      exact A.atR k (by omega)
    · rw [ite_eq_right h1, ite_eq_right h2]
      have := (A.atR (k + (j - i)) (by omega)).translate ((-t) • τ.curveCls S)
      rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
  · intro k hk
    show φ (if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) =
      φ F - k
    by_cases hk' : k < i
    · rw [ite_eq_left hk']
      exact A.val k (by omega)
    · rw [ite_eq_right hk', hsh _ _ (A.inStrip hF _ (by omega)), A.val _ (by omega)]
      have e : ((k + (j - i) : ℕ) : ℤ) = k + j - i := by omega
      rw [e]
      linear_combination -ht
  · show G (if A.len - (j - i) < i then A.P (A.len - (j - i)) else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (A.len - (j - i) + (j - i))))
    rw [ite_eq_right (by omega), show A.len - (j - i) + (j - i) = A.len by omega]
    exact hGsh _ _ A.last
  · show A.len - (j - i) + (j - i) = A.len
    omega
  · intro k hk
    show (if k < i then A.P k else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) = A.P k
    by_cases hk' : k < i
    · rw [ite_eq_left hk']
    · rw [ite_eq_right hk']
      obtain rfl : k = i := by omega
      rw [show k + (j - k) = j by omega, hback]
  · intro k hk
    show (if k < i then A.v k else _) = A.v k
    rw [ite_eq_left hk]

/-- 顶点重复：第 `j` 步的顶点是第 `i` 步顶点的平移时截短。 -/
lemma cut_vert (A : τ.Arm S φ G F)
    (hlip : ∀ X Y u, τ.InStrip S X → τ.AtV S X u → τ.AtV S Y u → |φ X - φ Y| ≤ 1)
    {i j : ℕ} (hij : i < j) (hj : j < A.len) {t : ℤ}
    (h : SameSV S ((A.v i).1, (A.v i).2 + t • τ.curveCls S) (A.v j)) :
    ∃ A' : τ.Arm S φ G F, A'.len + (j - i) = A.len ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k ≤ i, A'.v k = A.v k := by
  have hs : SameSV S ((A.v j).1, (A.v j).2 + (-t) • τ.curveCls S) (A.v i) := by
    have h1 : (A.v i).2 + t • τ.curveCls S = (A.v j).2 := h.1
    refine ⟨?_, h.2.symm⟩
    show (A.v j).2 + (-t) • τ.curveCls S = (A.v i).2
    rw [← h1, neg_smul, add_neg_cancel_right]
  have hYj : τ.AtV S (τ.sshift S ((-t) • τ.curveCls S) (A.P j)) (A.v i) :=
    AtV.congr hs ((A.atL j hj).translate _)
  have hYj1 : τ.AtV S (τ.sshift S ((-t) • τ.curveCls S) (A.P (j + 1))) (A.v i) :=
    AtV.congr hs ((A.atR j hj).translate _)
  have ht : t * ((n : ℤ) + 1) = (i : ℤ) - j := by
    have e1 := hlip _ _ _ (A.inStrip hF i (by omega)) (A.atL i (by omega)) hYj1
    have e2 := hlip _ _ _ (A.inStrip hF (i + 1) (by omega)) (A.atR i (by omega)) hYj
    rw [hsh _ _ (A.inStrip hF (j + 1) (by omega)), A.val (j + 1) (by omega),
      A.val i (by omega)] at e1
    rw [hsh _ _ (A.inStrip hF j (by omega)), A.val j (by omega), A.val (i + 1) (by omega)] at e2
    rw [abs_le] at e1 e2
    push_cast at e1 e2
    obtain ⟨e1a, e1b⟩ := e1
    obtain ⟨e2a, e2b⟩ := e2
    linarith
  refine ⟨⟨A.len - (j - i),
    fun k => if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))),
    fun k => if k ≤ i then A.v k else
      ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S),
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (if 0 ≤ i then A.P 0 else τ.sshift S ((-t) • τ.curveCls S) (A.P (0 + (j - i)))) = F
    rw [ite_eq_left (Nat.zero_le _), A.P0]
  · intro k hk
    show τ.AtV S (if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))))
      (if k ≤ i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases hk' : k ≤ i
    · rw [ite_eq_left hk', ite_eq_left hk']
      exact A.atL k (by omega)
    · rw [ite_eq_right hk', ite_eq_right hk']
      exact (A.atL (k + (j - i)) (by omega)).translate _
  · intro k hk
    show τ.AtV S (if k + 1 ≤ i then A.P (k + 1) else
        τ.sshift S ((-t) • τ.curveCls S) (A.P (k + 1 + (j - i))))
      (if k ≤ i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases h1 : k + 1 ≤ i
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact A.atR k (by omega)
    by_cases h2 : k ≤ i
    · rw [ite_eq_right h1, ite_eq_left h2]
      obtain rfl : k = i := by omega
      rw [show k + 1 + (j - k) = j + 1 by omega]
      exact hYj1
    · rw [ite_eq_right h1, ite_eq_right h2]
      have := (A.atR (k + (j - i)) (by omega)).translate ((-t) • τ.curveCls S)
      rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
  · intro k hk
    show φ (if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) =
      φ F - k
    by_cases hk' : k ≤ i
    · rw [ite_eq_left hk']
      exact A.val k (by omega)
    · rw [ite_eq_right hk', hsh _ _ (A.inStrip hF _ (by omega)), A.val _ (by omega)]
      have e : ((k + (j - i) : ℕ) : ℤ) = k + j - i := by omega
      rw [e]
      linear_combination -ht
  · show G (if A.len - (j - i) ≤ i then A.P (A.len - (j - i)) else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (A.len - (j - i) + (j - i))))
    rw [ite_eq_right (by omega), show A.len - (j - i) + (j - i) = A.len by omega]
    exact hGsh _ _ A.last
  · show A.len - (j - i) + (j - i) = A.len
    omega
  · intro k hk
    show (if k ≤ i then A.P k else _) = A.P k
    rw [ite_eq_left hk]
  · intro k hk
    show (if k ≤ i then A.v k else _) = A.v k
    rw [ite_eq_left hk]

end Shift

/-- 在前面加一步。 -/
lemma cons {X₁ : τ.SFace S} (A : τ.Arm S φ G X₁) {u : D × ℤ × ℤ} (hFu : τ.AtV S F u)
    (hXu : τ.AtV S X₁ u) (hv : φ X₁ = φ F - 1) :
    ∃ A' : τ.Arm S φ G F, A'.len = A.len + 1 ∧ A'.v 0 = u ∧ A'.P 1 = X₁ := by
  refine ⟨⟨A.len + 1, fun k => if k = 0 then F else A.P (k - 1),
    fun k => if k = 0 then u else A.v (k - 1), ite_eq_left rfl, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro k hk
    show τ.AtV S (if k = 0 then F else A.P (k - 1)) (if k = 0 then u else A.v (k - 1))
    rcases k with _ | k
    · simpa using hFu
    · simpa using A.atL k (by omega)
  · intro k hk
    show τ.AtV S (if k + 1 = 0 then F else A.P (k + 1 - 1)) (if k = 0 then u else A.v (k - 1))
    rcases k with _ | k
    · simpa [A.P0] using hXu
    · simpa using A.atR k (by omega)
  · intro k hk
    show φ (if k = 0 then F else A.P (k - 1)) = φ F - k
    rcases k with _ | k
    · simp
    · have e : (if k + 1 = 0 then F else A.P (k + 1 - 1)) = A.P k := by simp
      rw [e, A.val k (by omega), hv]
      push_cast
      ring
  · show G (if A.len + 1 = 0 then F else A.P (A.len + 1 - 1))
    simpa using A.last
  · show (if 0 = 0 then u else A.v (0 - 1)) = u
    exact ite_eq_left rfl
  · show (if 1 = 0 then F else A.P (1 - 1)) = X₁
    simp [A.P0]

end Arm

/-! ## 沿测地线下降的臂 -/

section MArm

variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG

/-- `mdist X = a k + D(G k, X)` 且 `D(G k, X) = d` 时，沿到 `G k` 的测地线有按 `mdist` 降到 `G` 的臂。 -/
lemma exists_mdistArm_aux (d : ℕ) : ∀ (X : τ.SFace S) (k : ℤ), τ.InStrip S X →
    τ.mdist S a G X = a k + τ.sdist S (G k) X → τ.sdist S (G k) X = d →
    Nonempty (τ.Arm S (τ.mdist S a G) (fun Z => ∃ k, Z = G k) X) := by
  induction d with
  | zero =>
    intro X k hX _ hd
    have e : G k = X := ((hG k).symm.trans hX).dist_eq_zero_iff.1 hd
    exact Arm.nil ⟨k, e.symm⟩
  | succ d ih =>
    intro X k hX hk hd
    have hne : X ≠ G k := by
      rintro rfl
      simp [sdist] at hd
    obtain ⟨p, hp⟩ := (hX.symm.trans (hG k)).exists_walk_length_eq_dist
    obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
    have hY := InStrip.of_adj hX hXY
    have h1 := (mdist_spec hG hχ hχG hY).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have hl := (abs_le.1 (mdist_lip hG hχ hχG hX hXY)).2
    rw [hk, hd] at hl
    push_cast at hl
    have hdY : τ.sdist S (G k) Y = d := by
      have e1 : p'.length = d := by omega
      have e2 : (d : ℤ) ≤ τ.sdist S (G k) Y := by linarith
      omega
    have hkY : τ.mdist S a G Y = a k + τ.sdist S (G k) Y := by
      rw [hdY] at h1 ⊢
      linarith
    obtain ⟨A⟩ := ih Y k hY hkY hdY
    obtain ⟨u, hXu, hYu⟩ := exists_atV_of_adj hXY
    have hv : τ.mdist S a G Y = τ.mdist S a G X - 1 := by
      rw [hkY, hk, hdY, hd]
      push_cast
      ring
    obtain ⟨A', -⟩ := A.cons hXu hYu hv
    exact ⟨A'⟩

/-- 条带 0 中任一面有按 `mdist` 降到 `G` 的臂。 -/
theorem exists_mdistArm {X : τ.SFace S} (hX : τ.InStrip S X) :
    Nonempty (τ.Arm S (τ.mdist S a G) (fun Z => ∃ k, Z = G k) X) := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  exact exists_mdistArm_aux hG hχ hχG _ X k hX hk rfl

end MArm

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

/-- 按 `f` 降到 `L` 间隙的臂。 -/
theorem exists_fArm {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    Nonempty (τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X) :=
  exists_mdistArm (a := fun k => k) (inStrip_lGap E.hS) C.q_lip C.hQL hX

/-- 按 `g` 降到 `R` 间隙的臂。 -/
theorem exists_gArm {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    Nonempty (τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X) :=
  exists_mdistArm (a := fun k => k + 1) C.hR0 (strip_sLip_add_one E.hS C.hR0 C.φ_lip C.φR)
    (strip_rGap_add_one E.hS C.hR0 C.φ_lip C.φR) hX

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
