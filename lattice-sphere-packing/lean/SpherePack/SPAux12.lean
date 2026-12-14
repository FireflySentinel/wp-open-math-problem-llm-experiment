import SpherePack.SPAux11

/-!
# The piece embeddings `Φ_σ` of model sections into the fibre section
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPAux

open SPReg

variable {p k l u g s : ℕ} [hp : Fact p.Prime]

lemma GoodL.u_pos (h : GoodL p k l u g s) : 0 < u := h.1

lemma attach_div_lt (hl : l ≠ 1) (m : Fin (u * g)) :
    (m : ℕ) / p ^ (k - s) < hcp p k l u g s := by
  have hP : 0 < p ^ (k - s) := pow_pos hp.out.pos _
  have hm : (m : ℕ) < hcp p k l u g s * p ^ (k - s) := by
    have h1 : ((u * g : ℕ) : ℝ) ≤ (hcp p k l u g s : ℝ) * (p : ℝ) ^ (k - s) := by
      simp only [hcp, if_neg hl]
      have := Nat.le_ceil ((u * g : ℝ) / (p : ℝ) ^ (k - s))
      rw [div_le_iff₀ (pow_pos p_pos' _)] at this
      push_cast; linarith
    have h2 : u * g ≤ hcp p k l u g s * p ^ (k - s) := by exact_mod_cast h1
    exact lt_of_lt_of_le m.2 h2
  exact (Nat.div_lt_iff_lt_mul hP).mpr hm

lemma attach_valid (h : GoodL p k l u g s) (m : Fin (u * g)) :
    valid p k l u g s (attach p k l u g s m).1 (attach p k l u g s m).2 := by
  obtain ⟨hu, _, ⟨hl, hg, hs⟩ | ⟨hl, hs2, h2s, hg, hcpu⟩⟩ := h
  · simp [valid, attach, hcp, hl]
  · have hdiv := attach_div_lt (p := p) (k := k) (s := s) (u := u) (g := g) hl m
    simp only [valid, attach, if_neg hl]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hdiv hcpu), if_pos hdiv]
    simp

lemma attach_injective (h : GoodL p k l u g s) : Function.Injective (attach p k l u g s) := by
  intro m m' hmm
  obtain ⟨hu, _, ⟨hl, hg, hs⟩ | ⟨hl, hs2, h2s, hg, hcpu⟩⟩ := h
  · simp only [attach, if_pos hl, Prod.mk.injEq, Fin.mk.injEq, hg, Nat.div_one] at hmm
    have h1 : (m : ℕ) < u := calc (m : ℕ) < u * g := m.2
      _ = u := by rw [hg, mul_one]
    have h2 : (m' : ℕ) < u := calc (m' : ℕ) < u * g := m'.2
      _ = u := by rw [hg, mul_one]
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmm
    exact Fin.ext hmm.1
  · simp only [attach, if_neg hl, Prod.mk.injEq, Fin.mk.injEq, Option.some.injEq] at hmm
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (attach_div_lt (p := p) (k := k) (s := s) hl m) hcpu),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (attach_div_lt (p := p) (k := k) (s := s) hl m') hcpu)] at hmm
    apply Fin.ext
    rw [← Nat.div_add_mod (m : ℕ) (p ^ (k - s)), ← Nat.div_add_mod (m' : ℕ) (p ^ (k - s)),
      hmm.1, hmm.2]

open Classical in
lemma card_attach_eq (h : GoodL p k l u g s) (κ : Fin u) (pc : PL p k s) :
    ((univ.filter (fun m => attach p k l u g s m = (κ, pc))).card : ℝ) =
      if isAtt p k l u g s κ pc then 1 else 0 := by
  classical
  split_ifs with hA
  · obtain ⟨m, hm⟩ := hA
    rw [Finset.card_eq_one.mpr ⟨m, ?_⟩]; · simp
    ext m'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h'; exact attach_injective h (h'.trans hm.symm)
    · rintro rfl; exact hm
  · rw [Finset.card_eq_zero.mpr]; · simp
    rw [Finset.filter_eq_empty_iff]
    intro m _ hm; exact hA ⟨m, hm⟩

lemma triv_eq_of_attach (h : GoodL p k l u g s) (x : FibE p k u g) (m : Fin (u * g)) :
    triv p k l u g s (attach p k l u g s m).1 (attach p k l u g s m).2 x = x (Sum.inr m) := by
  simp only [triv, Prod.mk.eta]
  rw [Fintype.sum_eq_single m]
  · simp
  · intro m' hm'
    rw [if_neg]
    exact fun h' => hm' (attach_injective h h')

lemma triv_eq_zero_of_not_isAtt (κ : Fin u) (pc : PL p k s) (hA : ¬ isAtt p k l u g s κ pc)
    (x : FibE p k u g) : triv p k l u g s κ pc x = 0 := by
  simp only [triv]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  rw [if_neg]; exact fun h' => hA ⟨m, h'⟩

end SPAux
end SpherePack
