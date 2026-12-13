module

public import Mathlib
public import Scholz.S5_8.Sec53
public import Scholz.S5_8.OneVar

@[expose] public section

/-!
# §5.3: (19), the integrality of k_s, and the box (20)

"此时 (15) 的和是 1 − 2^{−A_{i0}}，每一项都含全部低端长串的乘子。除去这个公共乘积，代入
A_{s+1} = k_s B_s，令 X_s = 2^{−B_s}，有
  ∑_{π ∈ 𝓛} 2^{−d_π} = (1 − 2^{−A_1}) ∏_{s<i0} K_s(X_s),  K_s(X) = (1 − X^{k_s})/(1 − X).   (19)
……每个低端 s 的 k_s 是正整数。……由 (19) 及正性，𝓛 每条路径的 d_π 在低端坐标上都落在整数箱
  𝓑 = ∏_{s<i0} {0, …, k_s − 1},                                                         (20)
高端和其余自由坐标全零。"
-/

open Finset

namespace Scholz.S58

namespace TruncData

variable {T : TruncData} {R : ℕ} {C : Coords T.val R}

/-- k_s, the coefficient of B_s in A_{s+1}. -/
noncomputable def kk (C : Coords T.val R) (s : ℕ) : ℝ := (C.cz (T.e (T.A (s + 1))) (some (T.B s)) : ℝ)

theorem zA_one {i0 : ℕ} (H : Low T C i0) (hA1R : |T.val (T.A 1)| + 1 ≤ R)
    (y : Option T.σ → ℝ) (hy : y none = 1) :
    (C.assign H.hnone y hy).z (T.e (T.A 1)) = T.val (T.A 1) := by
  rw [C.assign_z_eq H.hnone y hy]
  unfold linS
  rw [Finset.sum_eq_single none]
  · rw [show T.e (T.A 1) = Pi.single (some (T.A 1)) 1 from rfl,
      C.cz_small H.hnone (T.A 1) hA1R H.hnone, if_pos rfl, hy]; push_cast; ring
  · intro o ho hne
    rw [show T.e (T.A 1) = Pi.single (some (T.A 1)) 1 from rfl,
      C.cz_small H.hnone (T.A 1) hA1R ho, if_neg hne]; simp
  · intro h; exact absurd H.hnone h

theorem zA_low {i0 : ℕ} (H : Low T C i0) (y : Option T.σ → ℝ) (hy : y none = 1)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s < i0) :
    (C.assign H.hnone y hy).z (T.e (T.A (s + 1))) = kk C s * y (some (T.B s)) := by
  rw [C.assign_z_eq H.hnone y hy]
  unfold linS
  have hBs := H.hB s hs1 (by have := H.hi0r; omega)
  rw [Finset.sum_eq_single (some (T.B s))]
  · rfl
  · intro o ho hne
    rw [H.hlow s hs1 hs o ho hne]; simp
  · intro h; exact absurd hBs h

/-- (19) for a general assignment positive on the low B's. -/
theorem eq19 {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R) (hA1R : |T.val (T.A 1)| + 1 ≤ R)
    (y : Option T.σ → ℝ) (hy : y none = 1)
    (hpos : ∀ s, 1 ≤ s → s < i0 → 0 < y (some (T.B s))) :
    ∑ π ∈ T.pres (T.t0 i0), (2:ℝ) ^ (-(C.assign H.hnone y hy).z (T.d π)) =
      (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) *
        ∏ s ∈ Icc 1 (i0 - 1), (1 - (2:ℝ) ^ (-(kk C s * y (some (T.B s))))) /
          (1 - (2:ℝ) ^ (-y (some (T.B s)))) := by
  classical
  set A := C.assign H.hnone y hy with hA
  have hposP : ∀ p ∈ T.PosSet i0, 0 < y p := by
    intro o ho
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    exact hpos q hq1 (by omega)
  have hraw := eq19_raw H Bd y hy hposP
  rw [← hA] at hraw
  -- D j = 2^{-A_j}, X j = 2^{-B_j}
  set D : ℕ → ℝ := fun j => (2:ℝ) ^ (-A.z (T.e (T.A j))) with hD
  set X : ℕ → ℝ := fun j => (2:ℝ) ^ (-A.z (T.e (T.B j))) with hX
  have hzB : ∀ s, 1 ≤ s → s ≤ T.r → A.z (T.e (T.B s)) = y (some (T.B s)) :=
    fun s h1 h2 => z_eB H.hnone (H.hB s h1 h2) y hy
  have hAj : ∀ j, 1 ≤ j → j ≤ i0 → 0 < A.z (T.e (T.A j)) := by
    intro j h1 h2
    apply good_pos H.hnone H.hB h1 (by have := H.hi0r; omega) (H.hgood j h1 (by have := H.hi0r; omega)) y hy
    intro o ho
    obtain ⟨q, hq1, hq2, rfl⟩ := T.mem_PosSet.mp ho
    exact hpos q hq1 (by omega)
  have hlt1 : ∀ u : ℝ, 0 < u → 1 - (2:ℝ) ^ (-u) ≠ 0 := by
    intro u hu h
    have : (2:ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hDne : ∀ j, 1 ≤ j → j ≤ i0 - 1 + 1 → 1 - D j ≠ 0 := by
    intro j h1 h2
    have h3 : j ≤ i0 := by have := H.hi0; omega
    exact hlt1 _ (hAj j h1 h3)
  have htel := telescope19 D X (i0 - 1) hDne
    (fun j (h1 : 1 ≤ j) (h2 : j ≤ i0 - 1) => by
      show 1 - (2:ℝ) ^ (-A.z (T.e (T.B j))) ≠ 0
      rw [hzB j h1 (by have := H.hi0r; omega)]
      exact hlt1 _ (hpos j h1 (by omega)))
  have hi0 : i0 - 1 + 1 = i0 := by have := H.hi0; omega
  rw [hi0] at htel
  -- P ≠ 0
  have hPne : (∏ j ∈ Icc 1 (i0 - 1), (1 - X j) / (1 - D j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    apply div_ne_zero
    · show 1 - (2:ℝ) ^ (-A.z (T.e (T.B j))) ≠ 0
      rw [hzB j hj'.1 (by have := H.hi0r; omega)]
      exact hlt1 _ (hpos j hj'.1 (by omega))
    · exact hlt1 _ (hAj j hj'.1 (by omega))
  have hsum : (∑ π ∈ T.pres (T.t0 i0), (2:ℝ) ^ (-A.z (T.d π))) =
      (1 - D 1) * ∏ s ∈ Icc 1 (i0 - 1), (1 - D (s + 1)) / (1 - X s) := by
    apply mul_left_cancel₀ hPne
    rw [htel, mul_comm]
    exact hraw
  rw [hsum]
  congr 1
  · simp only [hD]; rw [zA_one H hA1R y hy]
  · apply Finset.prod_congr rfl
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    simp only [hD, hX]
    rw [zA_low H y hy hs'.1 (by omega), hzB s hs'.1 (by have := H.hi0r; omega)]

/-- The specialisation: the unit column o gets value -log₂ x, all others 1. -/
noncomputable def ySpec (o : Option T.σ) (x : ℝ) : Option T.σ → ℝ :=
  Function.update (fun _ => 1) o (-Real.logb 2 x)

theorem ySpec_none {o : Option T.σ} (ho : o ≠ none) (x : ℝ) : ySpec o x none = 1 := by
  simp [ySpec, Function.update_of_ne (Ne.symm ho)]

theorem two_rpow_neg_neg_logb {x a : ℝ} (hx : 0 < x) :
    (2:ℝ) ^ (-(a * -Real.logb 2 x)) = x ^ a := by
  rw [show -(a * -Real.logb 2 x) = Real.logb 2 x * a by ring, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- Under the specialisation, 2^{-z(x)} = c' · x^{coordinate at o}. -/
theorem spec_term {i0 : ℕ} (H : Low T C i0) {o : Option T.σ} (ho : o ∈ C.Bs) (hon : o ≠ none)
    {x : ℝ} (hx : 0 < x) (v : ZV T.σ) :
    (2:ℝ) ^ (-(C.assign H.hnone (ySpec o x) (ySpec_none hon x)).z v) =
      (2:ℝ) ^ (-∑ o' ∈ C.Bs.erase o, (C.cz v o' : ℝ)) * x ^ (C.cz v o : ℝ) := by
  rw [C.assign_z_eq, ← two_rpow_neg_neg_logb hx, ← Real.rpow_add (by norm_num)]
  congr 1
  unfold linS
  rw [← Finset.add_sum_erase _ _ ho]
  have h1 : ySpec o x o = -Real.logb 2 x := by simp [ySpec]
  have h2 : ∑ o' ∈ C.Bs.erase o, (C.cz v o' : ℝ) * ySpec o x o' = ∑ o' ∈ C.Bs.erase o, (C.cz v o' : ℝ) := by
    apply Finset.sum_congr rfl
    intro o' ho'
    simp [ySpec, Function.update_of_ne (Finset.ne_of_mem_erase ho')]
  rw [h1, h2]; ring

/-- §5.3, the box (20) and the integrality of k: for every term π of 𝓛 (the terms at the end of
transition i0 - 1), k_s is a natural number ≥ 1, the low coordinates of d_π lie in
{0, …, k_s - 1}, and all other non-constant coordinates of d_π vanish. -/
theorem box20 {i0 : ℕ} (H : Low T C i0) (Bd : T.TransferBounds R)
    (hA1R : |T.val (T.A 1)| + 1 ≤ R) (hA1 : 0 < T.val (T.A 1)) :
    (∀ s, 1 ≤ s → s < i0 → ∃ n : ℕ, 1 ≤ n ∧ kk C s = n ∧
      ∀ π ∈ T.pres (T.t0 i0), ∃ b < n, (C.cz (T.d π) (some (T.B s)) : ℝ) = b) ∧
    (∀ o ∈ C.Bs, o ≠ none → (∀ s, 1 ≤ s → s < i0 → o ≠ some (T.B s)) →
      ∀ π ∈ T.pres (T.t0 i0), C.cz (T.d π) o = 0) := by
  classical
  have hkk1 : ∀ s, 1 ≤ s → s < i0 → 1 ≤ kk C s := by
    intro s h1 h2
    have := (H.hgood (s + 1) (by omega) (by have := H.hi0r; omega)).2.2.2 (by omega)
    simp only [Nat.add_sub_cancel] at this
    unfold kk; exact_mod_cast this
  have hA1' : (1:ℝ) - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) > 0 := by
    have : (2:ℝ) ^ (-(T.val (T.A 1) : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
        have : (0:ℝ) < T.val (T.A 1) := by exact_mod_cast hA1
        linarith)
    linarith
  -- the specialised identity for a unit column o
  have spec : ∀ o ∈ C.Bs, ∀ hon : o ≠ none, ∀ x : ℝ, 0 < x → x < 1 →
      ∑ π ∈ T.pres (T.t0 i0), (2:ℝ) ^ (-∑ o' ∈ C.Bs.erase o, (C.cz (T.d π) o' : ℝ)) *
        x ^ (C.cz (T.d π) o : ℝ) =
      (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) *
        ∏ s ∈ Icc 1 (i0 - 1), (1 - (2:ℝ) ^ (-(kk C s * ySpec o x (some (T.B s))))) /
          (1 - (2:ℝ) ^ (-ySpec o x (some (T.B s)))) := by
    intro o ho hon x hx0 hx1
    have hlog : 0 < -Real.logb 2 x := by
      have := Real.logb_neg (b := 2) (by norm_num) hx0 hx1; linarith
    have := eq19 H Bd hA1R (ySpec o x) (ySpec_none hon x) (by
      intro s _ _
      simp only [ySpec, Function.update_apply]
      split_ifs <;> linarith)
    rw [← this]
    apply Finset.sum_congr rfl
    intro π _
    rw [spec_term H ho hon hx0]
  -- the constant factors
  have hfac1 : ∀ s, 1 ≤ s → s < i0 → 0 < (1 - (2:ℝ) ^ (-(kk C s * 1))) / (1 - (2:ℝ) ^ (-(1:ℝ))) := by
    intro s h1 h2
    have hk := hkk1 s h1 h2
    apply div_pos
    · have : (2:ℝ) ^ (-(kk C s * 1)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
    · rw [Real.rpow_neg_one]; norm_num
  have hcpos : ∀ o, ∀ π ∈ T.pres (T.t0 i0),
      0 < (2:ℝ) ^ (-∑ o' ∈ C.Bs.erase o, (C.cz (T.d π) o' : ℝ)) :=
    fun _ _ _ => Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · intro s0 hs1 hs2
    have hBs0 := H.hB s0 hs1 (by have := H.hi0r; omega)
    have hon : some (T.B s0) ≠ (none : Option T.σ) := by simp
    -- Q = the product of the other factors
    set Q : ℝ := (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) *
      ∏ s ∈ (Icc 1 (i0 - 1)).erase s0, (1 - (2:ℝ) ^ (-(kk C s * 1))) / (1 - (2:ℝ) ^ (-(1:ℝ)))
      with hQ
    have hQpos : 0 < Q := by
      apply mul_pos hA1'
      apply Finset.prod_pos
      intro s hs
      have hs' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hs)
      exact hfac1 s hs'.1 (by omega)
    have hyS : ∀ x : ℝ, ∀ s ∈ Icc 1 (i0 - 1), ySpec (some (T.B s0)) x (some (T.B s)) =
        if s = s0 then -Real.logb 2 x else 1 := by
      intro x s hs
      have hs' := Finset.mem_Icc.mp hs
      simp only [ySpec, Function.update_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (H.hBinj s s0 hs'.1 (by have := H.hi0r; omega) hs1 (by have := H.hi0r; omega)
          (Option.some_injective _ h1)) h2
      · subst h2; exact absurd rfl h1
      · rfl
    have hgeo : ∀ x : ℝ, 0 < x → x < 1 →
        (∑ π ∈ T.pres (T.t0 i0), (2:ℝ) ^ (-∑ o' ∈ C.Bs.erase (some (T.B s0)), (C.cz (T.d π) o' : ℝ)) *
          x ^ (C.cz (T.d π) (some (T.B s0)) : ℝ)) * (1 - x) = Q * (1 - x ^ kk C s0) := by
      intro x hx0 hx1
      rw [spec (some (T.B s0)) hBs0 hon x hx0 hx1]
      have hmem : s0 ∈ Icc 1 (i0 - 1) := Finset.mem_Icc.mpr ⟨hs1, by omega⟩
      rw [← Finset.mul_prod_erase _ _ hmem, hyS x s0 hmem, if_pos rfl]
      rw [two_rpow_neg_neg_logb hx0, show -(-Real.logb 2 x) = Real.logb 2 x by ring,
        Real.rpow_logb (by norm_num) (by norm_num) hx0]
      have hprod : ∏ s ∈ (Icc 1 (i0 - 1)).erase s0,
          (1 - (2:ℝ) ^ (-(kk C s * ySpec (some (T.B s0)) x (some (T.B s))))) /
            (1 - (2:ℝ) ^ (-ySpec (some (T.B s0)) x (some (T.B s)))) =
          ∏ s ∈ (Icc 1 (i0 - 1)).erase s0, (1 - (2:ℝ) ^ (-(kk C s * 1))) / (1 - (2:ℝ) ^ (-(1:ℝ))) := by
        apply Finset.prod_congr rfl
        intro s hs
        rw [hyS x s (Finset.mem_of_mem_erase hs), if_neg (Finset.ne_of_mem_erase hs)]
      rw [hprod, hQ]
      have hx : 1 - x ≠ 0 := by linarith
      field_simp
    obtain ⟨hnat, ⟨n, hn⟩⟩ := nat_of_geom _ _ _ Q (kk C s0) (fun π hπ => hcpos _ π hπ) hQpos hgeo
    have hn1 : 1 ≤ n := by have := hkk1 s0 hs1 hs2; rw [hn] at this; exact_mod_cast this
    refine ⟨n, hn1, hn, ?_⟩
    have hbox := box_of_geom _ _ _ Q n (fun π hπ => hcpos _ π hπ) (by
      intro x hx0 hx1; rw [← hn]; exact hgeo x hx0 hx1)
    intro π hπ
    exact hbox π hπ
  · intro o ho hon hnotB π hπ
    have hconst : ∀ x : ℝ, 0 < x → x < 1 →
        ∑ π ∈ T.pres (T.t0 i0), (2:ℝ) ^ (-∑ o' ∈ C.Bs.erase o, (C.cz (T.d π) o' : ℝ)) *
          x ^ (C.cz (T.d π) o : ℝ) =
        (1 - (2:ℝ) ^ (-(T.val (T.A 1) : ℝ))) *
          ∏ s ∈ Icc 1 (i0 - 1), (1 - (2:ℝ) ^ (-(kk C s * 1))) / (1 - (2:ℝ) ^ (-(1:ℝ))) := by
      intro x hx0 hx1
      rw [spec o ho hon x hx0 hx1]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      have hs' := Finset.mem_Icc.mp hs
      have : ySpec o x (some (T.B s)) = 1 := by
        simp only [ySpec]
        rw [Function.update_of_ne]
        exact Ne.symm (hnotB s hs'.1 (by omega))
      rw [this]
    have := zero_of_const _ _ _ _ (fun π hπ => hcpos o π hπ) hconst π hπ
    exact_mod_cast this

end TruncData

end Scholz.S58
