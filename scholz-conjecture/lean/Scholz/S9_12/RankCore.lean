module

public import Mathlib
public import Scholz.S9_12.Tri

@[expose] public section

/-!
# 第 10.1 节：维数比较

所选中央段的向量 `P_p + Q_i` 与新加的非中央段向量 `N_i` 都在 `Ψ` 的像中，像的维数至多 `|𝒟|`。
把 `P_p`、`Q_i` 分别送到行、列的字母基向量的线性映射，把所选中央段向量送到边向量
`e_a + e_b`。于是边向量张成空间的维数加坏列个数不超过 `|𝒟|`。
-/

open Finset

namespace Scholz.S9_12

variable {L : Type*} [DecidableEq L]

open Classical in
theorem rank_core (Rows Cs Bad : Finset ℕ) (i0 : ℕ) (hR : ∀ p ∈ Rows, p + 1 < i0)
    (hC : ∀ i ∈ Cs, i0 ≤ i) (hB : ∀ i ∈ Bad, i0 ≤ i)
    (Qc Nv : ℕ → (ℕ → ℚ) × (ℕ → ℚ))
    (hQ1 : ∀ i ∈ Cs, (Qc i).1 i = 1) (hQz : ∀ i ∈ Cs, ∀ j, i < j → (Qc i).1 j = 0 ∧ (Qc i).2 j = 0)
    (hN1 : ∀ i ∈ Bad, (Nv i).1 i = 0) (hN2 : ∀ i ∈ Bad, (Nv i).2 i ≠ 0)
    (hNz : ∀ i ∈ Bad, ∀ j, i < j → (Nv i).1 j = 0 ∧ (Nv i).2 j = 0)
    (Img : Submodule ℚ ((ℕ → ℚ) × (ℕ → ℚ))) [FiniteDimensional ℚ Img] (Dbound : ℕ)
    (hDim : Module.finrank ℚ Img ≤ Dbound)
    (Esel : Finset (ℕ × ℕ)) (hE : ∀ e ∈ Esel, e.1 ∈ Rows ∧ e.2 ∈ Cs)
    (hEimg : ∀ e ∈ Esel, Pvec i0 e.1 + Qc e.2 ∈ Img) (hNimg : ∀ i ∈ Bad, Nv i ∈ Img)
    (rl cl : ℕ → L) :
    Module.finrank ℚ (Submodule.span ℚ ((fun e : ℕ × ℕ =>
        ((Pi.single (rl e.1) (1 : ℚ) : L → ℚ) + (Pi.single (cl e.2) (1 : ℚ) : L → ℚ))) ''
          (Esel : Set (ℕ × ℕ)))) + Bad.card ≤ Dbound := by
  classical
  -- P、Q 的族线性无关
  let ι := {p // p ∈ Rows} ⊕ {i // i ∈ Cs}
  let F : ι → (ℕ → ℚ) × (ℕ → ℚ) := Sum.elim (fun p => Pvec i0 p.1) (fun i => Qc i.1)
  have hF : LinearIndependent ℚ F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := tri_zero Rows Cs ∅ i0 hR hC (by simp) Qc Nv hQ1 hQz (by simp) (by simp) (by simp)
      (fun p => if h : p ∈ Rows then g (Sum.inl ⟨p, h⟩) else 0)
      (fun i => if h : i ∈ Cs then g (Sum.inr ⟨i, h⟩) else 0) (fun _ => 0) (by
        rw [Fintype.sum_sum_type] at hg
        simp only [Finset.sum_empty, add_zero]
        rw [← Finset.sum_coe_sort Rows, ← Finset.sum_coe_sort Cs]
        convert hg using 2
        · apply Finset.sum_congr rfl; intro p _; simp [F, p.2]
        · apply Finset.sum_congr rfl; intro i _; simp [F, i.2])
    intro x
    rcases x with ⟨p, hp⟩ | ⟨i, hi⟩
    · have := this.1 p hp; simpa [hp] using this
    · have := this.2.1 i hi; simpa [hi] using this
  -- 线性映射：P_p ↦ e_{rl p}，Q_i ↦ e_{cl i}
  let tgt : ι → L → ℚ := Sum.elim (fun p => (Pi.single (rl p.1) (1 : ℚ) : L → ℚ))
    (fun i => (Pi.single (cl i.1) (1 : ℚ) : L → ℚ))
  let f0 : Submodule.span ℚ (Set.range F) →ₗ[ℚ] (L → ℚ) := (Module.Basis.span hF).constr ℚ tgt
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f0
  have hgF : ∀ x : ι, g (F x) = tgt x := by
    intro x
    have h1 : F x = (Submodule.span ℚ (Set.range F)).subtype (Module.Basis.span hF x) := by
      simp [Module.Basis.span_apply]
    rw [h1, ← LinearMap.comp_apply, hg]
    exact (Module.Basis.span hF).constr_basis ℚ tgt x
  -- 所选中央段向量张成的空间
  set W := Submodule.span ℚ ((fun e : ℕ × ℕ => Pvec i0 e.1 + Qc e.2) '' (Esel : Set (ℕ × ℕ)))
    with hW
  have hWmap : Submodule.span ℚ ((fun e : ℕ × ℕ =>
      ((Pi.single (rl e.1) (1 : ℚ) : L → ℚ) + (Pi.single (cl e.2) (1 : ℚ) : L → ℚ))) ''
        (Esel : Set (ℕ × ℕ))) = W.map g := by
    rw [hW, Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨Pvec i0 e.1 + Qc e.2, ⟨e, he, rfl⟩, ?_⟩
      rw [map_add]
      have h1 := hgF (Sum.inl ⟨e.1, (hE e he).1⟩)
      have h2 := hgF (Sum.inr ⟨e.2, (hE e he).2⟩)
      simp only [F, tgt, Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [h1, h2]
    · rintro ⟨x, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [map_add]
      have h1 := hgF (Sum.inl ⟨e.1, (hE e he).1⟩)
      have h2 := hgF (Sum.inr ⟨e.2, (hE e he).2⟩)
      simp only [F, tgt, Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [h1, h2]
  have hWle : W ≤ Img := by
    rw [hW, Submodule.span_le]
    rintro x ⟨e, he, rfl⟩
    exact hEimg e he
  haveI : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ (Set.Finite.image _ (Finset.finite_toSet Esel))
  have h1 : Module.finrank ℚ (W.map g) ≤ Module.finrank ℚ W := Submodule.finrank_map_le g W
  -- N 的空间
  let N : {i // i ∈ Bad} → (ℕ → ℚ) × (ℕ → ℚ) := fun i => Nv i.1
  set NS := Submodule.span ℚ (Set.range N) with hNS
  have hNli : LinearIndependent ℚ N := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := tri_zero ∅ ∅ Bad i0 (by simp) (by simp) hB Qc Nv (by simp) (by simp) hN1 hN2 hNz
      (fun _ => 0) (fun _ => 0) (fun j => if h : j ∈ Bad then c ⟨j, h⟩ else 0) (by
        simp only [Finset.sum_empty, zero_add]
        rw [← Finset.sum_coe_sort Bad]
        convert hc using 2 with j
        simp [N, j.2])
    have := this.2.2 i.1 i.2
    simpa [i.2] using this
  have hNSrank : Module.finrank ℚ NS = Bad.card := by
    rw [hNS, finrank_span_eq_card hNli, Fintype.card_coe]
  haveI : FiniteDimensional ℚ NS := FiniteDimensional.span_of_finite ℚ (Set.finite_range N)
  have hNSle : NS ≤ Img := by
    rw [hNS, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hNimg i.1 i.2
  -- W 在 P、Q 的张成空间中，与 NS 只交于零
  have hWF : W ≤ Submodule.span ℚ (Set.range F) := by
    rw [hW, Submodule.span_le]
    rintro x ⟨e, he, rfl⟩
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨Sum.inl ⟨e.1, (hE e he).1⟩, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr ⟨e.2, (hE e he).2⟩, rfl⟩
  have hinf : W ⊓ NS = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxN⟩ := Submodule.mem_inf.mp hx
    have hxF := hWF hxW
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxF
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxN
    have key := tri_zero Rows Cs Bad i0 hR hC hB Qc Nv hQ1 hQz hN1 hN2 hNz
      (fun p => if h : p ∈ Rows then a (Sum.inl ⟨p, h⟩) else 0)
      (fun i => if h : i ∈ Cs then a (Sum.inr ⟨i, h⟩) else 0)
      (fun j => if h : j ∈ Bad then -b ⟨j, h⟩ else 0) (by
        have e1 : ∑ p ∈ Rows, (if h : p ∈ Rows then a (Sum.inl ⟨p, h⟩) else 0) • Pvec i0 p +
            ∑ i ∈ Cs, (if h : i ∈ Cs then a (Sum.inr ⟨i, h⟩) else 0) • Qc i = x := by
          rw [← ha, Fintype.sum_sum_type, ← Finset.sum_coe_sort Rows, ← Finset.sum_coe_sort Cs]
          congr 1
          · apply Finset.sum_congr rfl; intro p _; simp [F, p.2]
          · apply Finset.sum_congr rfl; intro i _; simp [F, i.2]
        have e2 : ∑ j ∈ Bad, (if h : j ∈ Bad then -b ⟨j, h⟩ else 0) • Nv j = -x := by
          rw [← hb, ← Finset.sum_coe_sort Bad, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro j _; simp [N, j.2]
        rw [e1, e2]; abel)
    have hb0 : ∀ j, b j = 0 := by
      intro j; have := key.2.2 j.1 j.2; simpa [j.2] using this
    rw [← hb]; simp [hb0]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W NS
  rw [hinf, finrank_bot, add_zero, hNSrank] at hsup
  have hle : W ⊔ NS ≤ Img := sup_le hWle hNSle
  have hmono := Submodule.finrank_mono hle
  rw [hWmap]
  omega

end Scholz.S9_12
