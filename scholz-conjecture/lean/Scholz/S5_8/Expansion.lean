module

public import Mathlib

@[expose] public section

/-!
# §5.2: expanding (17)

"将 (17) 与 B_i = 2^{L_i} A_i 作为实际数值等式展开。总取 k_i B_i 给出主项 A_1 (∏ k_i) 2^{u_r}。
对任一 h_{pi} > 0，只在这一处取非主项就有指数 u_p + v_i。其余项相当于跳过几个互不相交的标号
区间 (p, i]。所有系数为正。"

Actual values a ℓ = A_{ℓ+1} (ℓ = 0, …, r) satisfy
  a (ℓ+1) = k_{ℓ+1} 2^{L_{ℓ+1}} a ℓ + h_{0,ℓ+1} + ∑_{p<ℓ} h_{p+1,ℓ+1} 2^{L_{p+1}} a p.
recs ℓ lists the terms of the full expansion of a ℓ: a coefficient, an exponent of 2, and the list
of jumps (p, i) taken (jump from level i to B_p, p = 0 meaning the constant B_0 = 1).
-/

open Finset

namespace Scholz.S58

/-- The data of the recursion (17) (actual values). -/
structure ExpData where
  L : ℕ → ℕ
  A1 : ℚ
  k : ℕ → ℚ
  h : ℕ → ℕ → ℚ

/-- A term of the expansion. -/
structure Rec where
  c : ℚ
  e : ℕ
  J : List (ℕ × ℕ)

theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℚ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

namespace ExpData

variable (X : ExpData)

/-- The terms of the expansion of a ℓ = A_{ℓ+1}. -/
def recs : ℕ → List Rec
  | 0 => [⟨X.A1, 0, []⟩]
  | ℓ + 1 => ((recs ℓ).map fun ρ => ⟨ρ.c * X.k (ℓ + 1), ρ.e + X.L (ℓ + 1), ρ.J⟩) ++
      (⟨X.h 0 (ℓ + 1), 0, [(0, ℓ + 1)]⟩ :: ((List.range ℓ).attach.flatMap fun x =>
        (recs x.1).map fun ρ => ⟨ρ.c * X.h (x.1 + 1) (ℓ + 1), ρ.e + X.L (x.1 + 1),
          (x.1 + 1, ℓ + 1) :: ρ.J⟩))
termination_by ℓ => ℓ
decreasing_by
  · omega
  · have := List.mem_range.mp x.2; omega

/-- u j = L 1 + ⋯ + L j. -/
def u (j : ℕ) : ℕ := ∑ t ∈ Icc 1 j, X.L t

theorem u_succ (j : ℕ) : X.u (j + 1) = X.u j + X.L (j + 1) := by
  unfold u
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem u_mono {i j : ℕ} (h : i ≤ j) : X.u i ≤ X.u j := by
  unfold u
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

/-- The expansion identity. -/
theorem sum_recs (r : ℕ) (a : ℕ → ℚ) (ha0 : a 0 = X.A1)
    (hrec : ∀ ℓ < r, a (ℓ + 1) = X.k (ℓ + 1) * 2 ^ X.L (ℓ + 1) * a ℓ + X.h 0 (ℓ + 1) +
      ∑ p ∈ range ℓ, X.h (p + 1) (ℓ + 1) * 2 ^ X.L (p + 1) * a p) :
    ∀ ℓ ≤ r, a ℓ = ((X.recs ℓ).map fun ρ => ρ.c * 2 ^ ρ.e).sum := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ
    cases ℓ with
    | zero => simp [recs, ha0]
    | succ ℓ =>
      rw [hrec ℓ (by omega), recs]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, pow_zero, mul_one]
      rw [ih ℓ (by omega) (by omega)]
      have h1 : ((X.recs ℓ).map fun ρ => ρ.c * X.k (ℓ + 1) * 2 ^ (ρ.e + X.L (ℓ + 1))).sum =
          X.k (ℓ + 1) * 2 ^ X.L (ℓ + 1) * ((X.recs ℓ).map fun ρ => ρ.c * 2 ^ ρ.e).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro ρ _
        rw [pow_add]; ring
      have hatt : ∀ (F : ℕ → ℚ) (l : List ℕ),
          (l.attach.map fun x => F x.1).sum = (l.map F).sum := by
        intro F l
        have : (l.attach.map fun x => F x.1) = (l.attach.map Subtype.val).map F := by
          rw [List.map_map]; rfl
        rw [this, List.attach_map_subtype_val]
      have hrange : ∀ (F : ℕ → ℚ) (n : ℕ), ((List.range n).map F).sum = ∑ p ∈ range n, F p := by
        intro F n
        induction n with
        | zero => simp
        | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append, ihn,
            Finset.sum_range_succ]; simp
      have h2 : List.sum (List.map (fun ρ : Rec => ρ.c * 2 ^ ρ.e)
          ((List.range ℓ).attach.flatMap fun x =>
            (X.recs x.1).map fun ρ => (⟨ρ.c * X.h (x.1 + 1) (ℓ + 1), ρ.e + X.L (x.1 + 1),
              (x.1 + 1, ℓ + 1) :: ρ.J⟩ : Rec))) =
          ∑ p ∈ range ℓ, X.h (p + 1) (ℓ + 1) * 2 ^ X.L (p + 1) * a p := by
        rw [List.map_flatMap, list_sum_flatMap]
        have : ∀ x : {p // p ∈ List.range ℓ}, (List.map (fun ρ : Rec => ρ.c * 2 ^ ρ.e)
            ((X.recs x.1).map fun ρ => (⟨ρ.c * X.h (x.1 + 1) (ℓ + 1), ρ.e + X.L (x.1 + 1),
              (x.1 + 1, ℓ + 1) :: ρ.J⟩ : Rec))).sum =
            X.h (x.1 + 1) (ℓ + 1) * 2 ^ X.L (x.1 + 1) * a x.1 := by
          intro x
          have hx := List.mem_range.mp x.2
          rw [ih x.1 (by omega) (by omega), List.map_map, ← List.sum_map_mul_left]
          congr 1
          apply List.map_congr_left
          intro ρ _
          simp only [Function.comp_apply]
          rw [pow_add]; ring
        rw [List.map_congr_left (fun x _ => this x)]
        rw [hatt (fun p => X.h (p + 1) (ℓ + 1) * 2 ^ X.L (p + 1) * a p), hrange]
      rw [h1, h2]
      ring

theorem mem_recs_succ {ℓ : ℕ} {ρ : Rec} :
    ρ ∈ X.recs (ℓ + 1) ↔
      (∃ σ ∈ X.recs ℓ, ρ = ⟨σ.c * X.k (ℓ + 1), σ.e + X.L (ℓ + 1), σ.J⟩) ∨
      ρ = ⟨X.h 0 (ℓ + 1), 0, [(0, ℓ + 1)]⟩ ∨
      (∃ p < ℓ, ∃ σ ∈ X.recs p,
        ρ = ⟨σ.c * X.h (p + 1) (ℓ + 1), σ.e + X.L (p + 1), (p + 1, ℓ + 1) :: σ.J⟩) := by
  rw [recs]
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap, List.mem_attach,
    true_and, Subtype.exists, List.mem_range]
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | rfl | ⟨p, hp, σ, hσ, rfl⟩)
    · exact Or.inl ⟨σ, hσ, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨p, hp, σ, hσ, rfl⟩)
  · rintro (⟨σ, hσ, rfl⟩ | rfl | ⟨p, hp, σ, hσ, rfl⟩)
    · exact Or.inl ⟨σ, hσ, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨p, hp, σ, hσ, rfl⟩)

theorem mem_recs_zero {ρ : Rec} : ρ ∈ X.recs 0 ↔ ρ = ⟨X.A1, 0, []⟩ := by
  simp [recs]

/-- The jump lists: (p, i) with p < i ≤ ℓ, consecutive jumps i' < p (disjoint closed intervals). -/
def JumpsOK (ℓ : ℕ) (J : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ J, x.1 < x.2 ∧ x.2 ≤ ℓ) ∧ J.Pairwise (fun x y => y.2 < x.1)

/-- Structure of the terms: exponent formula and jump lists. -/
theorem recs_struct : ∀ ℓ, ∀ ρ ∈ X.recs ℓ,
    ρ.e + (ρ.J.map fun x => X.u x.2 - X.u x.1).sum = X.u ℓ ∧ JumpsOK ℓ ρ.J := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    cases ℓ with
    | zero =>
      intro ρ hρ
      rw [X.mem_recs_zero] at hρ
      subst hρ
      simp [u, JumpsOK]
    | succ ℓ =>
      intro ρ hρ
      rcases X.mem_recs_succ.mp hρ with ⟨σ, hσ, rfl⟩ | rfl | ⟨p, hp, σ, hσ, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := ih ℓ (by omega) σ hσ
        refine ⟨?_, ?_, h3⟩
        · simp only; rw [X.u_succ]; omega
        · intro x hx; have := h2 x hx; omega
      · refine ⟨?_, ?_, ?_⟩
        · simp [u]
        · intro x hx; simp at hx; subst hx; simp
        · simp
      · obtain ⟨h1, h2, h3⟩ := ih p (by omega) σ hσ
        have hmono : X.u (p + 1) ≤ X.u (ℓ + 1) := X.u_mono (by omega)
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]
          rw [X.u_succ p] at hmono ⊢
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp; omega
          · have := h2 x hx; omega
        · refine List.Pairwise.cons ?_ h3
          intro y hy
          have := h2 y hy
          simp only; omega

/-- Nonnegativity of the coefficients, and positivity forces positive jump coefficients. -/
theorem recs_coef (hA1 : 0 < X.A1) (hk : ∀ i, 1 ≤ X.k i) (hh : ∀ p i, 0 ≤ X.h p i) :
    ∀ ℓ, ∀ ρ ∈ X.recs ℓ, 0 ≤ ρ.c ∧ (0 < ρ.c → ∀ x ∈ ρ.J, 0 < X.h x.1 x.2) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    cases ℓ with
    | zero =>
      intro ρ hρ; rw [X.mem_recs_zero] at hρ; subst hρ
      exact ⟨hA1.le, by simp⟩
    | succ ℓ =>
      intro ρ hρ
      rcases X.mem_recs_succ.mp hρ with ⟨σ, hσ, rfl⟩ | rfl | ⟨p, hp, σ, hσ, rfl⟩
      · obtain ⟨h1, h2⟩ := ih ℓ (by omega) σ hσ
        have hk' := hk (ℓ + 1)
        refine ⟨mul_nonneg h1 (by linarith), ?_⟩
        intro hpos
        apply h2
        rcases h1.lt_or_eq with h | h
        · exact h
        · simp only at hpos; rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
      · refine ⟨hh _ _, ?_⟩
        intro hpos x hx
        simp at hx; subst hx; exact hpos
      · obtain ⟨h1, h2⟩ := ih p (by omega) σ hσ
        refine ⟨mul_nonneg h1 (hh _ _), ?_⟩
        intro hpos x hx
        simp only at hpos
        have hσc : 0 < σ.c := by
          rcases h1.lt_or_eq with h | h
          · exact h
          · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
        have hhp : 0 < X.h (p + 1) (ℓ + 1) := by
          rcases (hh (p + 1) (ℓ + 1)).lt_or_eq with h | h
          · exact h
          · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hhp
        · exact h2 hσc x hx

/-- The main term. -/
theorem main_mem : ∀ ℓ, ∃ ρ ∈ X.recs ℓ, ρ.J = [] ∧ ρ.c = X.A1 * ∏ j ∈ Icc 1 ℓ, X.k j := by
  intro ℓ
  induction ℓ with
  | zero => exact ⟨⟨X.A1, 0, []⟩, by simp [recs], rfl, by simp⟩
  | succ ℓ ih =>
    obtain ⟨σ, hσ, hJ, hc⟩ := ih
    refine ⟨⟨σ.c * X.k (ℓ + 1), σ.e + X.L (ℓ + 1), σ.J⟩,
      X.mem_recs_succ.mpr (Or.inl ⟨σ, hσ, rfl⟩), hJ, ?_⟩
    simp only
    rw [hc, Finset.prod_Icc_succ_top (by omega)]
    ring

/-- The single-jump term for a jump (p, i). -/
theorem single_mem (hA1 : 0 < X.A1) (hk : ∀ i, 1 ≤ X.k i) :
    ∀ ℓ, ∀ p i, p < i → i ≤ ℓ → ∃ ρ ∈ X.recs ℓ, ρ.J = [(p, i)] ∧
      (0 < X.h p i → 0 < ρ.c) := by
  intro ℓ
  induction ℓ with
  | zero => intro p i hpi hi; omega
  | succ ℓ ih =>
    intro p i hpi hi
    rcases Nat.lt_or_ge i (ℓ + 1) with hlt | hge
    · obtain ⟨σ, hσ, hJ, hc⟩ := ih p i hpi (by omega)
      refine ⟨⟨σ.c * X.k (ℓ + 1), σ.e + X.L (ℓ + 1), σ.J⟩,
        X.mem_recs_succ.mpr (Or.inl ⟨σ, hσ, rfl⟩), hJ, ?_⟩
      intro hh
      exact mul_pos (hc hh) (by linarith [hk (ℓ + 1)])
    · have hi' : i = ℓ + 1 := by omega
      subst hi'
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        exact ⟨⟨X.h 0 (ℓ + 1), 0, [(0, ℓ + 1)]⟩,
          X.mem_recs_succ.mpr (Or.inr (Or.inl rfl)), rfl, fun h => h⟩
      · obtain ⟨σ, hσ, hJ, hc⟩ := X.main_mem (p - 1)
        have hp1 : p - 1 + 1 = p := by omega
        refine ⟨⟨σ.c * X.h (p - 1 + 1) (ℓ + 1), σ.e + X.L (p - 1 + 1), (p - 1 + 1, ℓ + 1) :: σ.J⟩,
          X.mem_recs_succ.mpr (Or.inr (Or.inr ⟨p - 1, by omega, σ, hσ, rfl⟩)), ?_, ?_⟩
        · simp [hJ, hp1]
        · intro hh
          simp only [hp1]
          rw [hc]
          apply mul_pos (mul_pos hA1 (Finset.prod_pos (fun j _ => by linarith [hk j]))) hh

/-- Integrality of the scaled coefficients. -/
theorem recs_int (Δ H A1b : ℤ) (hΔ : 0 < Δ) (hH : 1 ≤ H) (hΔH : Δ ≤ H)
    (hkz : ∀ i, ∃ z : ℤ, (Δ : ℚ) * X.k i = z ∧ |z| ≤ H)
    (hhz : ∀ p i, ∃ z : ℤ, (Δ : ℚ) * X.h p i = z ∧ |z| ≤ H)
    (hA1z : ∃ z : ℤ, X.A1 = z ∧ |z| ≤ A1b) (hA1b : 1 ≤ A1b) :
    ∀ ℓ, ∀ ρ ∈ X.recs ℓ, ∃ z : ℤ, (Δ : ℚ) ^ ℓ * ρ.c = z ∧ |z| ≤ A1b * H ^ ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    cases ℓ with
    | zero =>
      intro ρ hρ; rw [X.mem_recs_zero] at hρ; subst hρ
      obtain ⟨z, hz, hzb⟩ := hA1z
      exact ⟨z, by simp [hz], by simpa using hzb⟩
    | succ ℓ =>
      intro ρ hρ
      have hH0 : 0 ≤ H := by linarith
      rcases X.mem_recs_succ.mp hρ with ⟨σ, hσ, rfl⟩ | rfl | ⟨p, hp, σ, hσ, rfl⟩
      · obtain ⟨z1, hz1, hb1⟩ := ih ℓ (by omega) σ hσ
        obtain ⟨z2, hz2, hb2⟩ := hkz (ℓ + 1)
        refine ⟨z1 * z2, ?_, ?_⟩
        · simp only; push_cast; rw [← hz1, ← hz2]; ring
        · rw [abs_mul, pow_succ]
          calc |z1| * |z2| ≤ (A1b * H ^ ℓ) * H :=
                mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
            _ = A1b * (H ^ ℓ * H) := by ring
      · obtain ⟨z2, hz2, hb2⟩ := hhz 0 (ℓ + 1)
        refine ⟨Δ ^ ℓ * z2, ?_, ?_⟩
        · simp only; push_cast; rw [← hz2]; ring
        · rw [abs_mul, abs_pow, abs_of_pos hΔ, pow_succ]
          have h1 : Δ ^ ℓ ≤ H ^ ℓ := pow_le_pow_left₀ hΔ.le hΔH ℓ
          calc Δ ^ ℓ * |z2| ≤ H ^ ℓ * H := mul_le_mul h1 hb2 (abs_nonneg _) (by positivity)
            _ = 1 * (H ^ ℓ * H) := by ring
            _ ≤ A1b * (H ^ ℓ * H) := by
                apply mul_le_mul_of_nonneg_right hA1b (by positivity)
      · obtain ⟨z1, hz1, hb1⟩ := ih p (by omega) σ hσ
        obtain ⟨z2, hz2, hb2⟩ := hhz (p + 1) (ℓ + 1)
        refine ⟨Δ ^ (ℓ - p) * z1 * z2, ?_, ?_⟩
        · simp only; push_cast
          have : (Δ : ℚ) ^ (ℓ + 1) = (Δ : ℚ) ^ (ℓ - p) * (Δ : ℚ) ^ p * Δ := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [this, ← hz2]
          calc (Δ : ℚ) ^ (ℓ - p) * (Δ : ℚ) ^ p * Δ * (σ.c * X.h (p + 1) (ℓ + 1)) =
              (Δ : ℚ) ^ (ℓ - p) * ((Δ : ℚ) ^ p * σ.c) * (Δ * X.h (p + 1) (ℓ + 1)) := by ring
            _ = _ := by rw [hz1]
        · rw [abs_mul, abs_mul, abs_pow, abs_of_pos hΔ]
          have h1 : Δ ^ (ℓ - p) ≤ H ^ (ℓ - p) := pow_le_pow_left₀ hΔ.le hΔH _
          have hA0 : 0 ≤ A1b := by linarith
          calc Δ ^ (ℓ - p) * |z1| * |z2| ≤ H ^ (ℓ - p) * (A1b * H ^ p) * H := by
                apply mul_le_mul (mul_le_mul h1 hb1 (abs_nonneg _) (by positivity)) hb2
                  (abs_nonneg _) (by positivity)
            _ = A1b * (H ^ (ℓ - p) * H ^ p * H) := by ring
            _ = A1b * H ^ (ℓ + 1) := by
                rw [← pow_add, ← pow_succ]; congr 2; omega

/-- The number of terms. -/
theorem recs_length : ∀ ℓ, (X.recs ℓ).length ≤ 3 ^ ℓ := by
  have hgeo : ∀ n, ((List.range n).map (fun p => 3 ^ p)).sum < 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [pow_succ]; omega
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    cases ℓ with
    | zero => simp [recs]
    | succ ℓ =>
      rw [recs]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_flatMap]
      have h1 := ih ℓ (by omega)
      have h2 : ((List.range ℓ).attach.map fun x => (X.recs x.1).length).sum ≤
          ((List.range ℓ).map fun p => 3 ^ p).sum := by
        have : ((List.range ℓ).map fun p => 3 ^ p) =
            ((List.range ℓ).attach.map fun x => 3 ^ x.1) := by
          have : ((List.range ℓ).attach.map fun x => 3 ^ x.1) =
              ((List.range ℓ).attach.map Subtype.val).map (fun p => 3 ^ p) := by
            rw [List.map_map]; rfl
          rw [this, List.attach_map_subtype_val]
        rw [this]
        apply List.sum_le_sum
        intro x _
        have := List.mem_range.mp x.2
        exact ih x.1 (by omega)
      have h3 := hgeo ℓ
      rw [pow_succ]
      omega

end ExpData

end Scholz.S58
