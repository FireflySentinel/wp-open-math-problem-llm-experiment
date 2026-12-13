module

public import GNW.TorusHomologyBasic

@[expose] public section

/-!
# 角上的势与交数型

角 `c` 是 `vert c` 处从 `c` 转到 `σ c` 的角。对角上的函数 `g : D → ℤ` 记
`cornerDiff g d = g d - g (σ⁻¹ (α d))`，并记 `cornerPair n g = ∑ d, n d * cornerDiff g d`。

* 满足四角关系的 `g`，其 `cornerDiff g` 是上闭链（`isCocycle_cornerDiff`）。
* `cornerDiff g = 0` 时 `g` 是面函数在角上的拉回（`exists_face_of_cornerDiff`）。
* 闭链的 `σ` 势满足四角关系（`fourCorner_of_sigmaPot`），且 `cornerPair n Q = 0`
  （`cornerPair_self`），由此对两个势有反对称 `cornerPair_swap`。
* 合起来给出 `Basis.exists_radial`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

section Corner

variable (M)

/-- 角上函数的差：`cornerDiff g d = g d - g (σ⁻¹ (α d))`。 -/
def cornerDiff (g : D → ℤ) (d : D) : ℤ := g d - g (M.σ.symm (M.α d))

/-- 四角关系。 -/
def FourCorner (g : D → ℤ) : Prop :=
  ∀ d, g d - g (M.σ.symm (M.α d)) + g (M.α d) - g (M.σ.symm d) = 0

/-- 链 `n` 与角上函数 `g` 的配对：`∑ d, n d * cornerDiff g d`。 -/
def cornerPair (n g : D → ℤ) : ℤ := ∑ d, n d * M.cornerDiff g d

lemma vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  rw [← M.vert_σ (M.σ.symm d), Equiv.apply_symm_apply]

/-- 满足四角关系的角上函数给出上闭链。 -/
lemma isCocycle_cornerDiff {g : D → ℤ} (hg : M.FourCorner g) : M.IsCocycle (M.cornerDiff g) := by
  refine ⟨fun d => ?_, fun F => ?_⟩
  · have := hg d
    simp only [cornerDiff, M.α_α']
    linarith
  · have e : ∀ d, M.cornerDiff g d = g (M.σ.symm d) - g (M.σ.symm (M.φ d)) := by
      intro d
      have := hg d
      simp only [cornerDiff, M.φ_apply, Equiv.symm_apply_apply]
      linarith
    simp only [e, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp M.φ (fun x => if M.face x = F then g (M.σ.symm x) else 0)]
    simp only [M.face_φ]

/-- `cornerDiff g = 0` 时，`g` 是面函数在角上的拉回。 -/
lemma exists_face_of_cornerDiff {g : D → ℤ} (hg : ∀ d, M.cornerDiff g d = 0) :
    ∃ b : M.Face → ℤ, ∀ d, g d = b (M.cornerFace d) := by
  have hφ : ∀ x, g (M.σ.symm (M.φ x)) = g (M.σ.symm x) := by
    intro x
    have := hg (M.α x)
    simp only [cornerDiff, M.α_α'] at this
    simp only [M.φ_apply, Equiv.symm_apply_apply]
    linarith
  have hpow : ∀ (k : ℕ) x, g (M.σ.symm ((M.φ ^ k) x)) = g (M.σ.symm x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Perm.mul_apply, hφ, ih]
  refine ⟨fun F => g (M.σ.symm (Quotient.out (s := M.faceSetoid) F)), fun d => ?_⟩
  have hF : M.face (Quotient.out (s := M.faceSetoid) (M.cornerFace d)) = M.face (M.σ d) :=
    Quotient.out_eq _
  obtain ⟨k, hk⟩ := ((M.face_eq_iff _ _).1 hF).exists_nat_pow_eq
  show g d = g (M.σ.symm (Quotient.out (s := M.faceSetoid) (M.cornerFace d)))
  rw [← hpow k, hk, Equiv.symm_apply_apply]

/-- `σ` 势的差：`Q y - Q (σ⁻¹ y) = flowN n y`。 -/
lemma sigmaPot_sub {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) (y : D) :
    Q y - Q (M.σ.symm y) = n y - n (M.α y) := by
  have := hQ (M.σ.symm y)
  simp only [Equiv.apply_symm_apply, flowN] at this
  linarith

/-- 闭链的 `σ` 势满足四角关系。 -/
lemma fourCorner_of_sigmaPot {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) :
    M.FourCorner Q := by
  intro d
  have h1 := M.sigmaPot_sub hQ d
  have h2 := M.sigmaPot_sub hQ (M.α d)
  simp only [M.α_α'] at h2
  linarith

/-- 闭链与自己的 `σ` 势配对为零。 -/
lemma cornerPair_self {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) :
    M.cornerPair n Q = 0 := by
  have hQ' := M.sigmaPot_sub hQ
  have e1 : ∑ d, n d * Q (M.σ.symm (M.α d)) = ∑ y, n (M.α y) * Q (M.σ.symm y) := by
    rw [← Equiv.sum_comp M.α]
    simp only [M.α_α']
  have e2 : ∑ y, Q (M.σ.symm y) ^ 2 = ∑ y, Q y ^ 2 :=
    Equiv.sum_comp M.σ.symm (fun y => Q y ^ 2)
  have e3 : ∑ y, n (M.α y) ^ 2 = ∑ y, n y ^ 2 :=
    Equiv.sum_comp M.α (fun y => n y ^ 2)
  have key : ∑ y, (2 * (n y * Q y) - 2 * (n (M.α y) * Q (M.σ.symm y))) =
      ∑ y, ((Q y ^ 2 - Q (M.σ.symm y) ^ 2) + (n y ^ 2 - n (M.α y) ^ 2)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    linear_combination (n y + n (M.α y) - Q y - Q (M.σ.symm y)) * hQ' y
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, e2, e3, ← Finset.mul_sum, ← Finset.mul_sum] at key
  have hP : M.cornerPair n Q = ∑ y, n y * Q y - ∑ y, n (M.α y) * Q (M.σ.symm y) := by
    rw [← e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [cornerDiff]
    ring
  rw [hP]
  linarith

/-- 两个闭链与对方的 `σ` 势的配对互为相反数。 -/
lemma cornerPair_swap {n₁ n₂ Q₁ Q₂ : D → ℤ}
    (h₁ : ∀ c, Q₁ (M.σ c) = Q₁ c + M.flowN n₁ (M.σ c))
    (h₂ : ∀ c, Q₂ (M.σ c) = Q₂ c + M.flowN n₂ (M.σ c)) :
    M.cornerPair n₁ Q₂ + M.cornerPair n₂ Q₁ = 0 := by
  have h12 : ∀ c, (Q₁ + Q₂) (M.σ c) = (Q₁ + Q₂) c + M.flowN (n₁ + n₂) (M.σ c) := by
    intro c
    simp only [Pi.add_apply, h₁, h₂, flowN]
    ring
  have h := M.cornerPair_self h12
  have e : M.cornerPair (n₁ + n₂) (Q₁ + Q₂) = M.cornerPair n₁ Q₁ + M.cornerPair n₁ Q₂ +
      M.cornerPair n₂ Q₁ + M.cornerPair n₂ Q₂ := by
    simp only [cornerPair, cornerDiff, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [M.cornerPair_self h₁, M.cornerPair_self h₂, h] at e
  linarith

/-- 闭链与上边缘的配对为零。 -/
lemma sum_mul_coboundary {m : D → ℤ} (hm : M.BalancedN m) (a : M.Vertex → ℤ) :
    ∑ d, m d * (a (M.head d) - a (M.vert d)) = 0 := by
  have e1 : ∑ d, m d * a (M.head d) = ∑ d, m (M.α d) * a (M.vert d) := by
    rw [← Equiv.sum_comp M.α]
    simp only [head, M.α_α']
  have e2 : ∑ d, M.flowN m d * a (M.vert d) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.vert]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun d => M.flowN m d * a v)
      (fun d hd => by rw [(Finset.mem_filter.1 hd).2]), ← Finset.sum_mul, hm v, zero_mul]
  have e3 : ∑ d, M.flowN m d * a (M.vert d) =
      ∑ d, m d * a (M.vert d) - ∑ d, m (M.α d) * a (M.vert d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [flowN]
    ring
  rw [Finset.sum_congr rfl (fun d _ => mul_sub (m d) _ _), Finset.sum_sub_distrib, e1]
  linarith

end Corner

namespace TorusCoords

variable {τ : M.TorusCoords}

lemma pairN_fst (m : D → ℤ) : (τ.pairN m).1 = ∑ d, m d * (τ.ω d).1 := by
  simp [TorusCoords.pairN, Prod.fst_sum]

lemma pairN_snd (m : D → ℤ) : (τ.pairN m).2 = ∑ d, m d * (τ.ω d).2 := by
  simp [TorusCoords.pairN, Prod.snd_sum]

/-- 闭链 `m` 与 `σ` 势 `Q` 的配对，按基分解。 -/
lemma Basis.cornerPair_eq (B : τ.Basis) {n Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) {m : D → ℤ} (hm : M.BalancedN m) :
    M.cornerPair m Q =
      M.cornerPair B.nx Q * (τ.pairN m).1 + M.cornerPair B.ny Q * (τ.pairN m).2 := by
  obtain ⟨a, ha⟩ := B.decomp (M.cornerDiff Q) (M.isCocycle_cornerDiff (M.fourCorner_of_sigmaPot hQ))
  have ha' : ∀ d, M.cornerDiff Q d = M.cornerPair B.nx Q * (τ.ω d).1 +
      M.cornerPair B.ny Q * (τ.ω d).2 + (a (M.head d) - a (M.vert d)) := ha
  have h3 := M.sum_mul_coboundary hm a
  rw [pairN_fst, pairN_snd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← sub_eq_zero, ← h3, cornerPair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ha' d]
  ring

/-- 闭链的 `σ` 势 `Q` 分解为 `ω` 的面势、顶点函数与面函数，系数是 `s • [pairN m, ·]`。 -/
theorem Basis.exists_radial (B : τ.Basis) : ∃ s : ℤ, ∀ G : D → ℤ × ℤ,
    (∀ d, G (M.φ d) = G d + τ.ω d) → ∀ m : D → ℤ, M.BalancedN m → ∀ Q : D → ℤ,
    (∀ c, Q (M.σ c) = Q c + M.flowN m (M.σ c)) →
    ∃ (a : M.Vertex → ℤ) (b : M.Face → ℤ), ∀ d,
      Q d + s * det (τ.pairN m) (G (M.σ d)) + a (M.vert d) = b (M.cornerFace d) := by
  obtain ⟨Qx, hQx⟩ := M.exists_sigmaPotential B.nx_bal
  obtain ⟨Qy, hQy⟩ := M.exists_sigmaPotential B.ny_bal
  refine ⟨M.cornerPair B.ny Qx, fun G hG m hm Q hQ => ?_⟩
  have hxx := M.cornerPair_self hQx
  have hyy := M.cornerPair_self hQy
  have hxy := M.cornerPair_swap hQx hQy
  have hmx := B.cornerPair_eq hQx hm
  have hmy := B.cornerPair_eq hQy hm
  have hQx' := M.cornerPair_swap hQ hQx
  have hQy' := M.cornerPair_swap hQ hQy
  have c1 : M.cornerPair B.nx Q = -(M.cornerPair B.ny Qx * (τ.pairN m).2) := by
    linear_combination hQx' - hmx - (τ.pairN m).1 * hxx
  have c2 : M.cornerPair B.ny Q = M.cornerPair B.ny Qx * (τ.pairN m).1 := by
    linear_combination hQy' - hmy - (τ.pairN m).2 * hyy - (τ.pairN m).1 * hxy
  obtain ⟨a, ha⟩ := B.decomp (M.cornerDiff Q) (M.isCocycle_cornerDiff (M.fourCorner_of_sigmaPot hQ))
  have ha' : ∀ d, M.cornerDiff Q d = M.cornerPair B.nx Q * (τ.ω d).1 +
      M.cornerPair B.ny Q * (τ.ω d).2 + (a (M.head d) - a (M.vert d)) := ha
  have hg' : ∀ d, M.cornerDiff (fun d => Q d + M.cornerPair B.nx Q * (G (M.σ d)).1 +
      M.cornerPair B.ny Q * (G (M.σ d)).2 + a (M.vert d)) d = 0 := by
    intro d
    have hGd : G (M.σ d) = G (M.α d) - τ.ω d := by
      have := hG (M.α d)
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
    have hv : M.vert (M.σ.symm (M.α d)) = M.head d := M.vert_σ_symm _
    have h := ha' d
    simp only [cornerDiff] at h ⊢
    rw [Equiv.apply_symm_apply, hGd, hv, Prod.fst_sub, Prod.snd_sub]
    linear_combination h
  obtain ⟨b, hb⟩ := M.exists_face_of_cornerDiff hg'
  refine ⟨a, b, fun d => ?_⟩
  rw [← hb d, det, c1, c2]
  ring

end TorusCoords

end CMap

end GNW
