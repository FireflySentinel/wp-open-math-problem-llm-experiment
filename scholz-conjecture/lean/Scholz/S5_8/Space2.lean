module

public import Mathlib
public import Scholz.S5_8.Independence

@[expose] public section

/-!
# §5.2: the second formal space and the vector form of (18)

"在 u_p, v_i, c, α, β, 𝟏 上另取一份有理向量空间，列入实际成立的系数绝对值不超过 R*_10 的整关系，
再将常数商去，以横线表示所得类。……所以 ᾱ, β̄, c̄ 线性无关（它们是 T 的不同正整数次幂），各 ū_p
互异，各 v̄_i 互异（间隔至少 G_*）。"

no_rel_powers: distinct powers T^{e_x} (1 ≤ e_x ≤ N) with T > H (N + 1) admit no nonzero integer
relation y_0 + ∑ y_x T^{e_x} = 0 with coefficients at most H.
-/

open Finset

namespace Scholz.S58

theorem no_rel_powers {ι : Type*} [DecidableEq ι] (F : Finset ι) (e : ι → ℕ) (N : ℕ) (Tb H : ℤ)
    (hH : 1 ≤ H) (hT : H * (N + 1) < Tb) (he : ∀ x ∈ F, 1 ≤ e x ∧ e x ≤ N)
    (hinj : Set.InjOn e F) (y0 : ℤ) (y : ι → ℤ) (hy0 : |y0| ≤ H) (hy : ∀ x ∈ F, |y x| ≤ H)
    (hrel : y0 + ∑ x ∈ F, y x * Tb ^ e x = 0) : y0 = 0 ∧ ∀ x ∈ F, y x = 0 := by
  classical
  have hT1 : 1 ≤ Tb := by nlinarith
  set y' : ℕ → ℤ := fun j => ∑ x ∈ F.filter (fun x => e x = j + 1), y x with hy'
  have hfib : ∀ j, ∀ x ∈ F, e x = j + 1 → y' j = y x := by
    intro j x hx hxe
    simp only [hy']
    rw [Finset.sum_eq_single x]
    · intro x' hx' hne
      have := Finset.mem_filter.mp hx'
      exact absurd (hinj this.1 hx (this.2.trans hxe.symm)) hne
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hx, hxe⟩) h
  have hy'bd : ∀ j < N, |y' j| ≤ H := by
    intro j _
    by_cases hex : ∃ x ∈ F, e x = j + 1
    · obtain ⟨x, hx, hxe⟩ := hex
      rw [hfib j x hx hxe]; exact hy x hx
    · push_neg at hex
      have : y' j = 0 := by
        simp only [hy']
        apply Finset.sum_eq_zero
        intro x hx
        exact absurd (Finset.mem_filter.mp hx).2 (hex x (Finset.mem_filter.mp hx).1)
      rw [this]; simp; linarith
  have hsum : ∑ x ∈ F, y x * Tb ^ e x = ∑ j ∈ range N, y' j * Tb ^ (j + 1) := by
    simp only [hy', Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => e x - 1) (t := range N)
      (fun x hx => by have := he x hx; simp only [Finset.mem_range]; omega)]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr
    · ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, by have := he x hx; omega⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩
    · intro x hx
      rw [(Finset.mem_filter.mp hx).2]
  rw [hsum] at hrel
  have hsep : ∀ j < N, H * (N + 1) * prevVal (fun j => Tb ^ (j + 1)) j < Tb ^ (j + 1) := by
    intro j _
    unfold prevVal
    split_ifs with h0
    · subst h0; simpa using hT
    · show H * (N + 1) * Tb ^ (j - 1 + 1) < Tb ^ (j + 1)
      rw [show j - 1 + 1 = j by omega, pow_succ]
      have : 0 < Tb ^ j := by positivity
      nlinarith
  obtain ⟨h0, hall⟩ := scale_sep_no_relation (fun j => Tb ^ (j + 1)) N H hH hsep y0 y' hy0 hy'bd hrel
  refine ⟨h0, fun x hx => ?_⟩
  have := he x hx
  rw [← hfib (e x - 1) x hx (by omega)]
  exact hall _ (by omega)

namespace Coords

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {val : σ → ℤ} {R : ℕ} (C : Coords val R)

/-- The coordinates of a unit vector of a symbol are bounded by the height bound. -/
theorem coord_unit_abs_le (s : Option σ) (o : Option σ) :
    |C.coord (Pi.single s 1) o| ≤
      ((Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) : ℤ) := by
  rw [C.coord_unit_eq, abs_div]
  have hdet : (1:ℚ) ≤ |(C.MZ.det : ℚ)| := by
    have := C.det_ne
    have h1 : (1:ℤ) ≤ |C.MZ.det| := Int.one_le_abs this
    exact_mod_cast h1
  have hc := C.cramer_unit_bound s (C.kidx o)
  have hc' : |(Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ)| ≤
      ((Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) : ℤ) := by
    exact_mod_cast hc
  calc |(Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ)| / |(C.MZ.det : ℚ)|
      ≤ |(Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos hdet
    _ ≤ _ := by rw [div_one]; exact hc'

end Coords

end Scholz.S58
