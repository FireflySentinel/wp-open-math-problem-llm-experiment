module

public import GNW.TorusHomologyBasic

@[expose] public section

/-!
# 同一顶点处两个角的面高之差

`b : Face → ℤ` 是面上的高，`f x = b (face x) - b (face (α x))`。同一顶点处两个角 `c`、`c'`
的面高之差 `b (cornerFace c) - b (cornerFace c')`，是该顶点处一组两两不同的半边上 `f` 之和
（`exists_corner_sub`）。于是若该顶点处 `f` 取值在 `{-1, 0, 1}` 中且 `1`、`-1` 各至多出现一次，
差的绝对值至多为 `1`（`abs_corner_sub_le`）；若该顶点处 `f` 全为零，两角面高相等
（`corner_eq_of_zero`）。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap

variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)

private lemma vert_σ_pow_lnk (n : ℕ) (x : E) : N.vert ((N.σ ^ n) x) = N.vert x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]

private lemma corner_step_lnk (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) (y : E) :
    b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
  rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring

private lemma pow_succ_ne_lnk {π : Perm E} {c c' : E} {k : ℕ} (hk : (π ^ k) c = c')
    (hmin : ∀ m < k, (π ^ m) c ≠ c') {i j : ℕ} (hij : i < j) (hj : j < k)
    (heq : (π ^ (i + 1)) c = (π ^ (j + 1)) c) : False := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h1 : (π ^ (p + 1)) c = c := by
    have : (π ^ (i + 1)) ((π ^ (p + 1)) c) = (π ^ (i + 1)) c := by
      rw [← Perm.mul_apply, ← pow_add, heq]
      have e : i + 1 + (p + 1) = i + p + 1 + 1 := by omega
      rw [e]
    exact (π ^ (i + 1)).injective this
  have h2 : (π ^ (k - (p + 1))) c = c' := by
    have : (π ^ k) c = (π ^ (k - (p + 1))) ((π ^ (p + 1)) c) := by
      rw [← Perm.mul_apply, ← pow_add]
      have e : k = k - (p + 1) + (p + 1) := by omega
      rw [← e]
    rw [h1] at this
    rw [← this]
    exact hk
  exact hmin _ (by omega) h2

/-- 同一顶点处两个角的面高之差，是该顶点处一组半边上 `f` 之和。 -/
theorem exists_corner_sub (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {c c' : E} (h : N.vert c = N.vert c') :
    ∃ T : Finset E, (∀ x ∈ T, N.vert x = N.vert c) ∧
      b (N.cornerFace c) - b (N.cornerFace c') = ∑ x ∈ T, f x := by
  classical
  have hsc : N.σ.SameCycle c c' := (N.vert_eq_iff c c').1 h
  have hex : ∃ k : ℕ, (N.σ ^ k) c = c' := hsc.exists_nat_pow_eq
  have hk : (N.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (N.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' (π := N.σ) (h := fun x => -f x)
    (G := fun y => b (N.cornerFace y)) (corner_step_lnk N b f hb) (Nat.find hex) c
  rw [hk] at hpot
  refine ⟨(Finset.range (Nat.find hex)).image (fun j => (N.σ ^ (j + 1)) c), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact vert_σ_pow_lnk N _ _
  · rw [Finset.sum_image]
    · rw [hpot, Finset.sum_neg_distrib]; ring
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact pow_succ_ne_lnk hk hmin hlt hj hij
      · exact pow_succ_ne_lnk hk hmin hlt hi hij.symm

theorem abs_corner_sub_le (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hf : ∀ x, N.vert x = v → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  rw [hsum]
  have hTv : ∀ x ∈ T, N.vert x = v := fun x hx => (hT x hx).trans hc
  have hpt : ∀ x ∈ T,
      f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
    intro x hx
    rcases hf x (hTv x hx) with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hp x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hq x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  rw [abs_le]
  constructor <;> omega

theorem corner_eq_of_zero (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hz : ∀ x, N.vert x = v → f x = 0) {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    b (N.cornerFace c) = b (N.cornerFace c') := by
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  have h0 : ∑ x ∈ T, f x = 0 := Finset.sum_eq_zero fun x hx => hz x ((hT x hx).trans hc)
  exact sub_eq_zero.1 (hsum.trans h0)

end GNW.CMap
