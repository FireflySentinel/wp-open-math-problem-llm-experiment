module

public import GNW.TorusFamilyCycles

@[expose] public section

/-!
# 普覆面高的论证（GNW/TorusFamily.lean 中 `cls_cyc_primitive`、`det_cls_eq_zero_of_disjoint`、
`det_cls_curveCls_le` 的证明）

辅助引理放在命名空间 `GNW.CMap.TorusCoords.FamHeight` 中。

* 面高 `h` 在 `(d, 0)` 处的值 `P d = h (face (d, 0))` 满足 `P (σ x) = P x + flow C x`，
  `P d = P (σ (α d)) + [X, ω d]`，`h (face (d, z)) = P d + [X, z]`。
* 普覆上满足 `σ` 步性质（函数 `f`）与平移性质（`[Y, ·]`）的面高给出交数公式
  `S.crossingN f = [Y, curveCls S]`。
* 圈组 `A` 的后继 `d' = famNext A d`：在 `head d` 处从 `σ (α d)` 沿 `σ` 转到 `d'`，途中流量为零，
  故 `P d' = P (σ (α d))`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

namespace CMap

namespace TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace FamHeight

/-- 置换下不变的函数在同一轨道上取值相同。 -/
lemma sameCycle_const {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

/-- `m ∣ t`、`m > 0` 时 `⌊(t - 1)/m⌋ = t/m - 1`。 -/
lemma ediv_step {m t s : ℤ} (hm : 0 < m) (hdvd : m ∣ t) (hs : s = t - 1) :
    s / m = t / m - 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  subst hs
  rw [Int.mul_ediv_cancel_left _ hm.ne',
    show m * k - 1 = (m - 1) + (k - 1) * m by ring, Int.add_mul_ediv_right _ _ hm.ne',
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

lemma vert_pow (k : ℕ) (c : D) : M.vert ((M.σ ^ k) c) = M.vert c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

/-- 面高沿平移：`h (face (d, z)) = h (face (d, 0)) + [X, z]`。 -/
lemma hgt_face {X : ℤ × ℤ} {h : τ.cover.Face → ℤ}
    (hsh : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det X w)
    (d : D) (z : ℤ × ℤ) : h (τ.cover.face (d, z)) = h (τ.cover.face (d, 0)) + det X z := by
  have e : τ.cover.face (d, z) = τ.shiftFace z (τ.cover.face (d, 0)) := by
    simp only [shiftFace_face, shift_apply, zero_add]
  rw [e, hsh]

/-- 面高的 `σ` 步：`h (face (σ x, 0)) = h (face (x, 0)) + flow C x`。 -/
lemma hgt_σ {C : Finset D} {h : τ.cover.Face → ℤ}
    (hσ : ∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
      h (τ.cover.cornerFace p) + M.flow C (M.σ p.1))
    (x : D) : h (τ.cover.face (M.σ x, 0)) = h (τ.cover.face (x, 0)) + M.flow C x := by
  have := hσ (M.σ.symm x, 0)
  simp only [CMap.cornerFace, cover_σ_apply, Equiv.apply_symm_apply] at this
  exact this

/-- 面高的 `φ` 关系：`h (face (d, 0)) = h (face (σ (α d), 0)) + [X, ω d]`。 -/
lemma hgt_φ {X : ℤ × ℤ} {h : τ.cover.Face → ℤ}
    (hsh : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det X w) (d : D) :
    h (τ.cover.face (d, 0)) = h (τ.cover.face (M.σ (M.α d), 0)) + det X (τ.ω d) := by
  have e : τ.cover.φ (d, 0) = (M.σ (M.α d), τ.ω d) := by
    rw [cover_φ_apply]; exact Prod.ext rfl (zero_add _)
  rw [← hgt_face hsh, ← e, τ.cover.face_φ]

/-- 普覆的角面：`(d, z)` 处的角与 `(α (σ d), z - ω (α (σ d)))` 处的角是同一个面。 -/
lemma cornerFace_α (d : D) (z : ℤ × ℤ) :
    τ.cover.cornerFace (d, z) = τ.cover.cornerFace (M.α (M.σ d), z - τ.ω (M.α (M.σ d))) := by
  unfold CMap.cornerFace
  rw [← τ.cover.face_α_eq_face_σ (M.α (M.σ d), z - τ.ω (M.α (M.σ d)))]
  simp only [cover_α_apply, cover_σ_apply, α_α', sub_add_cancel]

/-- **面高给出交数**：普覆上的 `hgt` 若满足 `σ` 步性质（函数 `f`）与平移性质（`[Y, ·]`），则
每条曲线 `S.crossingN f = [Y, curveCls S]`。 -/
lemma crossingN_of_height {f : D → ℤ} {Y : ℤ × ℤ} (hgt : τ.cover.Face → ℤ)
    (hσ : ∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
      hgt (τ.cover.cornerFace p) + f (M.σ p.1))
    (hsh : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det Y w)
    {n : ℕ} (S : M.VFCurve n) : S.crossingN f = det Y (τ.curveCls S) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : D → ℤ, ∀ c, Q c = hgt (τ.cover.cornerFace (c, 0)) :=
    ⟨_, fun _ => rfl⟩
  have hQ : ∀ c, Q (M.σ c) = Q c + f (M.σ c) := by
    intro c
    rw [hQdef, hQdef]
    exact hσ (c, 0)
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨P', hP'def⟩ : ∃ P' : D → ℤ, ∀ d, P' d = hgt (τ.cover.face (d, G d)) :=
    ⟨_, fun _ => rfl⟩
  have hP' : ∀ d, P' (M.φ d) = P' d := by
    intro d
    rw [hP'def, hP'def, hG, ← τ.cover.face_φ (d, G d), cover_φ_apply]
  let b : M.Face → ℤ := Quotient.lift P' (fun x y hxy => sameCycle_const hP' hxy)
  have hb : ∀ d, b (M.face d) = P' d := fun _ => rfl
  have hQ' : ∀ c, Q c = b (M.cornerFace c) - det Y (G (M.σ c)) := by
    intro c
    have e : τ.cover.cornerFace (c, 0) =
        τ.shiftFace (-G (M.σ c)) (τ.cover.face (M.σ c, G (M.σ c))) := by
      rw [shiftFace_face, shift_apply]
      show τ.cover.face (M.σ c, 0) = _
      simp
    rw [hQdef, e, hsh, det_neg_right, CMap.cornerFace, hb, hP'def]
    ring
  rw [S.crossingN_eq_radSum hQ, τ.curveCls_eq_radSum S hG]
  unfold VFCurve.radSum
  have e : ∀ i, Q (S.outC i) - Q (S.inC i) =
      (b (M.cornerFace (S.outC i)) - b (M.cornerFace (S.inC i))) +
        det Y (-G (M.σ (S.outC i)) - -G (M.σ (S.inC i))) := by
    intro i
    rw [hQ', hQ', det_sub_right, det_neg_right, det_neg_right]
    ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, det_sum_right]
  have h0 := S.radSum_vert_face (fun _ => (0 : ℤ)) b
  unfold VFCurve.radSum at h0
  simp only [zero_add] at h0
  rw [h0, zero_add]

/-- 圈组 `A` 中 `d` 的后继 `d'`：若 `P (σ x) = P x + flow A x`，则 `P d' = P (σ (α d))`
（在 `head d` 处从 `σ (α d)` 沿 `σ` 转到 `d'`，途中流量为零）。 -/
lemma walk {A : Finset D} (hA : M.IsFamily A) {P : D → ℤ}
    (hP : ∀ x, P (M.σ x) = P x + M.flow A x) {d : D} (hd : d ∈ A) :
    P (M.famNext A d) = P (M.σ (M.α d)) := by
  have hd'A : M.famNext A d ∈ A := hA.famNext_mem hd
  have hvu : M.vert (M.σ (M.α d)) = M.head d := by rw [M.vert_σ]; rfl
  have hvd' : M.vert (M.famNext A d) = M.head d := hA.vert_famNext hd
  have hex : ∃ k : ℕ, (M.σ ^ k) (M.σ (M.α d)) = M.famNext A d :=
    ((M.vert_eq_iff _ _).1 (hvu.trans hvd'.symm)).exists_nat_pow_eq
  have hK := Nat.find_spec hex
  have hz : ∀ j ∈ Finset.range (Nat.find hex), M.flow A ((M.σ ^ j) (M.σ (M.α d))) = 0 := by
    intro j hj
    have hjK : j < Nat.find hex := Finset.mem_range.1 hj
    have hvx : M.vert ((M.σ ^ j) (M.σ (M.α d))) = M.head d := (vert_pow j _).trans hvu
    have h1 : (M.σ ^ j) (M.σ (M.α d)) ∉ A := by
      intro hxA
      exact Nat.find_min hex hjK (hA.out_unique hxA hd'A (hvx.trans hvd'.symm))
    have h2 : M.α ((M.σ ^ j) (M.σ (M.α d))) ∉ A := by
      intro hxA
      have e1 : M.α ((M.σ ^ j) (M.σ (M.α d))) = d := by
        refine hA.in_unique hxA hd ?_
        show M.vert (M.α (M.α ((M.σ ^ j) (M.σ (M.α d))))) = M.head d
        rw [M.α_α']
        exact hvx
      have hxd : (M.σ ^ j) (M.σ (M.α d)) = M.α d := by
        have := congrArg M.α e1
        rwa [M.α_α'] at this
      have hper : (M.σ ^ (j + 1)) (M.σ (M.α d)) = M.σ (M.α d) := by
        rw [pow_succ', Perm.mul_apply, hxd]
      apply Nat.find_min hex (m := Nat.find hex - (j + 1)) (by omega)
      have hsplit : (M.σ ^ Nat.find hex) (M.σ (M.α d)) =
          (M.σ ^ (Nat.find hex - (j + 1))) (M.σ (M.α d)) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show j + 1 ≤ Nat.find hex by omega)]
        rw [pow_add, Perm.mul_apply, hper]
      exact hsplit.symm.trans hK
    simp [flow, h1, h2]
  rw [← hK, potential_pow hP, Finset.sum_eq_zero hz, add_zero]

end FamHeight

open FamHeight

/-- **简单圈的类本原或为零**。 -/
theorem cls_cyc_primitive_aux (hτ : τ.IsGood) {C : Finset D} (hC : M.IsCyc C) :
    τ.cls C = 0 ∨ Lattice.Primitive (τ.cls C) := by
  by_cases h0 : τ.cls C = 0
  · exact Or.inl h0
  right
  obtain ⟨m, hm, -, p, hp, hXp⟩ := Lattice.exists_primitive h0
  have hA := hC.isFamily
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ C hA.famBalanced_aux
  have hdetX : ∀ z, det (τ.cls C) z = m * det p z := by
    intro z
    rw [hXp]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  obtain ⟨P, hP⟩ : ∃ P : D → ℤ, ∀ d, P d = h (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hPσ : ∀ x, P (M.σ x) = P x + M.flow C x := by
    intro x; rw [hP, hP]; exact hgt_σ hσ x
  have hPφ : ∀ d, P d = P (M.σ (M.α d)) + det (τ.cls C) (τ.ω d) := by
    intro d; rw [hP, hP]; exact hgt_φ hsh d
  have hface : ∀ d z, h (τ.cover.face (d, z)) = P d + det (τ.cls C) z := by
    intro d z; rw [hP]; exact hgt_face hsh d z
  -- 层号：`P (σ d) ≡ P (σ d')`（模 `m`）
  have hstep : ∀ d ∈ C, m ∣ P (M.σ d) - P (M.σ (M.famNext C d)) := by
    intro d hd
    have hd' := hA.famNext_mem hd
    have e1 := hPσ d
    have e2 := hPσ (M.famNext C d)
    have e3 := hPφ d
    have e4 := walk hA hPσ hd
    have f1 : M.flow C d = 1 := by simp [flow, hd, hA.α_not_mem d hd]
    have f2 : M.flow C (M.famNext C d) = 1 := by simp [flow, hd', hA.α_not_mem _ hd']
    rw [f1] at e1
    rw [f2] at e2
    exact ⟨det p (τ.ω d), by linarith [hdetX (τ.ω d)]⟩
  obtain ⟨d₀, hd₀⟩ := hC.nonempty
  have hmod : ∀ e ∈ C, m ∣ P (M.σ e) - P (M.σ d₀) := by
    intro e he
    obtain ⟨k, rfl⟩ := hC.exists_iterate hd₀ he
    clear he
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := hstep _ (hA.famNext_iterate_mem hd₀ k)
      have e : P (M.σ (M.famNext C ((M.famNext C)^[k] d₀))) - P (M.σ d₀) =
          (P (M.σ ((M.famNext C)^[k] d₀)) - P (M.σ d₀)) -
            (P (M.σ ((M.famNext C)^[k] d₀)) - P (M.σ (M.famNext C ((M.famNext C)^[k] d₀)))) := by
        ring
      rw [e]
      exact dvd_sub ih this
  have hcorner : ∀ e ∈ C, ∀ z, m ∣ h (τ.cover.cornerFace (e, z)) - P (M.σ d₀) := by
    intro e he z
    have e1 : h (τ.cover.cornerFace (e, z)) = P (M.σ e) + m * det p z := by
      rw [← hdetX, ← hface]
      rfl
    rw [e1, show P (M.σ e) + m * det p z - P (M.σ d₀) =
      (P (M.σ e) - P (M.σ d₀)) + m * det p z by ring]
    exact dvd_add (hmod e he) (Dvd.intro _ rfl)
  generalize P (M.σ d₀) = c₀ at hcorner
  -- 新的面高 `h' = ⌊(h - c₀)/m⌋`
  obtain ⟨h', hh'⟩ : ∃ h' : τ.cover.Face → ℤ, ∀ F, h' F = (h F - c₀) / m := ⟨_, fun _ => rfl⟩
  have hsh' : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h' (τ.shiftFace w F) = h' F + det p w := by
    intro F w
    rw [hh', hh', hsh, hdetX, show h F + m * det p w - c₀ = (h F - c₀) + det p w * m by ring,
      Int.add_mul_ediv_right _ _ hm.ne']
  have hσ' : ∀ q : D × ℤ × ℤ, h' (τ.cover.cornerFace (M.σ q.1, q.2)) =
      h' (τ.cover.cornerFace q) + M.flow C (M.σ q.1) := by
    rintro ⟨d, z⟩
    have e0 := hσ (d, z)
    rw [hh', hh']
    dsimp only at e0 ⊢
    by_cases h1 : M.σ d ∈ C
    · have h2 : M.α (M.σ d) ∉ C := hA.α_not_mem _ h1
      have hf : M.flow C (M.σ d) = 1 := by simp [flow, h1, h2]
      rw [hf] at e0 ⊢
      have := ediv_step hm (hcorner _ h1 z) (s := h (τ.cover.cornerFace (d, z)) - c₀)
        (by rw [e0]; ring)
      linarith
    · by_cases h3 : M.α (M.σ d) ∈ C
      · have hf : M.flow C (M.σ d) = -1 := by simp [flow, h1, h3]
        rw [hf] at e0 ⊢
        have hc := hcorner _ h3 (z - τ.ω (M.α (M.σ d)))
        rw [← cornerFace_α] at hc
        have := ediv_step hm hc (s := h (τ.cover.cornerFace (M.σ d, z)) - c₀)
          (by rw [e0]; ring)
        linarith
      · have hf : M.flow C (M.σ d) = 0 := by simp [flow, h1, h3]
        rw [hf] at e0 ⊢
        rw [e0, add_zero, add_zero]
  -- 取 `[p, T] = 1` 的曲线
  obtain ⟨E, hE⟩ := Lattice.exists_det_eq_one hp
  have hE' : det p E = 1 := hE
  have hE0 : E ≠ 0 := by
    rintro rfl
    simp [det] at hE'
  obtain ⟨n, S, hS⟩ := hτ.2.1 E hE0
  have e1 := hτ.1 n S C hA.famBalanced_aux
  have e2 := crossingN_of_height h' hσ' hsh' S
  rw [S.crossing_eq_crossingN, e2, hS, hdetX, hE'] at e1
  have hm1 : m = 1 := by linarith
  rw [hXp, hm1, one_smul]
  exact hp

/-- **点不交的圈组类平行**。 -/
theorem det_cls_eq_zero_of_disjoint_aux (hτ : τ.IsGood) {C C' : Finset D} (hC : M.IsFamily C)
    (hC' : M.IsFamily C') (hdisj : ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d') :
    det (τ.cls C) (τ.cls C') = 0 := by
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ C' hC'.famBalanced_aux
  obtain ⟨G, hGdef⟩ : ∃ G : D → ℤ, ∀ d, G d = h (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hGσ : ∀ x, G (M.σ x) = G x + M.flow C' x := by
    intro x; rw [hGdef, hGdef]; exact hgt_σ hσ x
  have hGφ : ∀ d, G d = G (M.σ (M.α d)) + det (τ.cls C') (τ.ω d) := by
    intro d; rw [hGdef, hGdef]; exact hgt_φ hsh d
  -- 不在 `C'` 上的顶点处流量为零
  have hoff : ∀ x, (∀ e ∈ C', M.vert e ≠ M.vert x) → M.flow C' x = 0 := by
    intro x hx
    have h1 : x ∉ C' := fun hxC => hx x hxC rfl
    have h2 : M.α x ∉ C' := by
      intro hxC
      obtain ⟨e, he, hev⟩ := (hC'.exists_head_iff (M.vert x)).1
        ⟨M.α x, hxC, by show M.vert (M.α (M.α x)) = M.vert x; rw [M.α_α']⟩
      exact hx e he hev
    simp [flow, h1, h2]
  -- `G` 在这种顶点处为常数
  let a : M.Vertex → ℤ := fun v => G (Quotient.out v)
  have ha : ∀ x, (∀ e ∈ C', M.vert e ≠ M.vert x) → G x = a (M.vert x) := by
    intro x hx
    have hsc : M.σ.SameCycle (Quotient.out (M.vert x)) x :=
      (M.vert_eq_iff _ _).1 (Quotient.out_eq (M.vert x))
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    show G x = G (Quotient.out (M.vert x))
    have hv0 : M.vert (Quotient.out (M.vert x)) = M.vert x := Quotient.out_eq (M.vert x)
    have hz : ∀ j ∈ Finset.range k, M.flow C' ((M.σ ^ j) (Quotient.out (M.vert x))) = 0 := by
      intro j _
      apply hoff
      rw [vert_pow, hv0]
      exact hx
    have := potential_pow hGσ k (Quotient.out (M.vert x))
    rw [hk, Finset.sum_eq_zero hz, add_zero] at this
    exact this
  have hdet : ∀ d ∈ C, det (τ.cls C') (τ.ω d) = a (M.vert d) - a (M.head d) := by
    intro d hd
    have hv1 : ∀ e ∈ C', M.vert e ≠ M.vert d := fun e he h => hdisj d hd e he h.symm
    have hv2 : ∀ e ∈ C', M.vert e ≠ M.vert (M.σ (M.α d)) := by
      intro e he h
      rw [M.vert_σ] at h
      exact hdisj _ (hC.famNext_mem hd) e he ((hC.vert_famNext hd).trans h.symm)
    have e1 := ha d hv1
    have e2 := ha _ hv2
    rw [M.vert_σ] at e2
    have e3 := hGφ d
    have : M.head d = M.vert (M.α d) := rfl
    rw [this]
    linarith
  have hsum : ∑ d ∈ C, a (M.vert d) = ∑ d ∈ C, a (M.head d) := by
    rw [← Finset.sum_fiberwise' C M.vert a, ← Finset.sum_fiberwise' C M.head a]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, Finset.sum_const, hC.in_eq_out v]
  have hX : det (τ.cls C') (τ.cls C) = 0 := by
    show det (τ.cls C') (∑ d ∈ C, τ.ω d) = 0
    rw [det_sum_right, Finset.sum_congr rfl hdet, Finset.sum_sub_distrib, hsum, sub_self]
  have e : det (τ.cls C) (τ.cls C') = - det (τ.cls C') (τ.cls C) := by
    unfold det; ring
  rw [e, hX, neg_zero]

/-- **弱对偶**。 -/
theorem det_cls_curveCls_le_aux (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) : det (τ.cls A) (τ.curveCls S) ≤ n + 1 := by
  rw [← hτ.1 n S A hA.famBalanced_aux]
  unfold VFCurve.crossing
  have hi : ∀ i, ∑ d ∈ S.sector i, M.flow A d ≤ 1 := by
    intro i
    have hv : ∀ d ∈ S.sector i, M.vert d = M.vert (S.inC i) := by
      intro d hd
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
      exact vert_pow _ _
    calc ∑ d ∈ S.sector i, M.flow A d
        ≤ ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) := by
          apply Finset.sum_le_sum
          intro d _
          unfold flow
          split_ifs <;> norm_num
      _ = (((S.sector i).filter (· ∈ A)).card : ℤ) := by rw [Finset.sum_boole]
      _ ≤ ((A.filter fun d => M.vert d = M.vert (S.inC i)).card : ℤ) := by
          exact_mod_cast Finset.card_le_card fun d hd => by
            rw [Finset.mem_filter] at hd ⊢
            exact ⟨hd.2, hv d hd.1⟩
      _ ≤ 1 := by exact_mod_cast hA.out_le _
  calc ∑ i, ∑ d ∈ S.sector i, M.flow A d ≤ ∑ _i : Fin (n + 1), (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = n + 1 := by simp

end TorusCoords

end CMap

end GNW
