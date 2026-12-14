import SpherePack.SPXFAux11

/-!
# The piece embeddings `Φ_σ` of model sections into the fibre section
-/

open Finset Module Submodule Real
noncomputable section
namespace SpherePack
namespace SPXFAux

open SPAux

open SPReg

variable {p k l u nt s : ℕ} [hp : Fact p.Prime] [NeZero u] {η : ℝ}

lemma GoodL.u_pos (h : GoodL p k l u nt s) : 0 < u := h.1

lemma attach_div_lt (hl : l ≠ 1) (m : Fin (nt)) :
    (m : ℕ) / p ^ (k - s) < hcp p k l nt s := by
  have hP : 0 < p ^ (k - s) := pow_pos hp.out.pos _
  have hm : (m : ℕ) < hcp p k l nt s * p ^ (k - s) := by
    have h1 : ((nt : ℕ) : ℝ) ≤ (hcp p k l nt s : ℝ) * (p : ℝ) ^ (k - s) := by
      simp only [hcp, if_neg hl]
      have := Nat.le_ceil ((nt : ℝ) / (p : ℝ) ^ (k - s))
      rw [div_le_iff₀ (pow_pos p_pos' _)] at this
      push_cast; linarith
    have h2 : nt ≤ hcp p k l nt s * p ^ (k - s) := by exact_mod_cast h1
    exact lt_of_lt_of_le m.2 h2
  exact (Nat.div_lt_iff_lt_mul hP).mpr hm

lemma attach_valid (h : GoodL p k l u nt s) (m : Fin (nt)) :
    valid p k l u nt s (attach p k l u nt s m).1 (attach p k l u nt s m).2 := by
  obtain ⟨hu, _, ⟨hl, hg, hs⟩ | ⟨hl, hs2, h2s, hg, hcpu⟩⟩ := h
  · simp [valid, attach, hcp, hl]
  · have hdiv := attach_div_lt (p := p) (k := k) (s := s) (nt := nt) hl m
    simp only [valid, attach, if_neg hl]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hdiv hcpu), if_pos hdiv]
    simp

lemma attach_injective (h : GoodL p k l u nt s) : Function.Injective (attach p k l u nt s) := by
  intro m m' hmm
  obtain ⟨hu, _, ⟨hl, hg, hs⟩ | ⟨hl, hs2, h2s, hg, hcpu⟩⟩ := h
  · simp only [attach, if_pos hl, Prod.mk.injEq, Fin.mk.injEq] at hmm
    have h1 : (m : ℕ) < u := calc (m : ℕ) < nt := m.2
      _ = u := hg
    have h2 : (m' : ℕ) < u := calc (m' : ℕ) < nt := m'.2
      _ = u := hg
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmm
    exact Fin.ext hmm.1
  · simp only [attach, if_neg hl, Prod.mk.injEq, Fin.mk.injEq, Option.some.injEq] at hmm
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (attach_div_lt (p := p) (k := k) (s := s) hl m) hcpu),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (attach_div_lt (p := p) (k := k) (s := s) hl m') hcpu)] at hmm
    apply Fin.ext
    rw [← Nat.div_add_mod (m : ℕ) (p ^ (k - s)), ← Nat.div_add_mod (m' : ℕ) (p ^ (k - s)),
      hmm.1, hmm.2]

open Classical in
lemma card_attach_eq (h : GoodL p k l u nt s) (κ : Fin u) (pc : PL p k s) :
    ((univ.filter (fun m => attach p k l u nt s m = (κ, pc))).card : ℝ) =
      if isAtt p k l u nt s κ pc then 1 else 0 := by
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

lemma triv_eq_of_attach (h : GoodL p k l u nt s) (x : SPX.FibE p k u nt) (m : Fin (nt)) :
    triv p k l u nt s (attach p k l u nt s m).1 (attach p k l u nt s m).2 x = x (Sum.inr m) := by
  simp only [triv, Prod.mk.eta]
  rw [Fintype.sum_eq_single m]
  · simp
  · intro m' hm'
    rw [if_neg]
    exact fun h' => hm' (attach_injective h h')

lemma triv_eq_zero_of_not_isAtt (κ : Fin u) (pc : PL p k s) (hA : ¬ isAtt p k l u nt s κ pc)
    (x : SPX.FibE p k u nt) : triv p k l u nt s κ pc x = 0 := by
  simp only [triv]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  rw [if_neg]; exact fun h' => hA ⟨m, h'⟩

end SPXFAux
end SpherePack
