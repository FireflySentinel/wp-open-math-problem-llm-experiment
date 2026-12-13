module

public import Mathlib
public import Scholz.S5_8.Expansion
public import Scholz.S5_8.Grouping

@[expose] public section

/-!
# §5.2: comparing the expansion of (17) with n, the facts behind (18)

"把展开式与第 1 节的 n 比较，按 5.1 的分组论证，指数在相邻差大于 R*_7 处断开，每一组必含两边的项，
组内总差小于 R*_8。主项与 c 同组。每个非主项至少少一个 L_j ≥ G_*，故必在某个 α+β 附近。特别是
每个 h_{pi} > 0 都有 u_p + v_i < c/4。所以它跳过的区间长度超过 2c/3，不存在能同时取两个这种区间
的项。每个 α+β 都由某个 (p,i) 给出。"

The right side is n = 2^c + ∑_{x ∈ Inc} 2^{ex x} (ex x = α_a + β_b). With span the group span bound,
we prove:
* eq18_K1: every h_{pi} > 0 gives an incidence x with |u_r - (u_i - u_p) - ex x| ≤ span
  (note u_r - (u_i - u_p) = u_p + v_i);
* eq18_K2: every incidence x is matched by some h_{pi} > 0 in the same way;
* eq18_K3: |u_r - c| ≤ span (the main term is in the group of c).
-/

open Finset

namespace Scholz.S58

namespace ExpData

variable (X : ExpData)

/-- The hypotheses of the comparison. -/
structure CmpHyp (r : ℕ) (a : ℕ → ℚ) {κ : Type*} (Inc : Finset κ) (ex : κ → ℕ) (n c : ℕ)
    (Δ H A1b : ℤ) (G F3 g : ℕ) : Prop where
  hA1 : 0 < X.A1
  hk : ∀ i, 1 ≤ X.k i
  hh : ∀ p i, 0 ≤ X.h p i
  hΔ : 0 < Δ
  hH : 1 ≤ H
  hΔH : Δ ≤ H
  hkz : ∀ i, ∃ z : ℤ, (Δ : ℚ) * X.k i = z ∧ |z| ≤ H
  hhz : ∀ p i, ∃ z : ℤ, (Δ : ℚ) * X.h p i = z ∧ |z| ≤ H
  hA1z : ∃ z : ℤ, X.A1 = z ∧ |z| ≤ A1b
  hA1b : 1 ≤ A1b
  ha0 : a 0 = X.A1
  hrec : ∀ ℓ < r, a (ℓ + 1) = X.k (ℓ + 1) * 2 ^ X.L (ℓ + 1) * a ℓ + X.h 0 (ℓ + 1) +
      ∑ p ∈ range ℓ, X.h (p + 1) (ℓ + 1) * 2 ^ X.L (p + 1) * a p
  har : a r = n
  hn : n = 2 ^ c + ∑ x ∈ Inc, 2 ^ ex x
  hG : ∀ i, 1 ≤ i → i ≤ r → G ≤ X.L i
  hF3 : |(X.u r : ℤ) - c| ≤ F3
  hex : ∀ x ∈ Inc, 4 * ex x < c
  hg : 3 ^ r * A1b * H ^ r + Δ ^ r * (1 + Inc.card) < 2 ^ g
  hGbig : F3 + (3 ^ r + Inc.card + 1) * g < G
  hcbig : 6 * F3 + 8 * ((3 ^ r + Inc.card + 1) * g) < c

variable {X}

section Cmp

variable {r : ℕ} {a : ℕ → ℚ} {κ : Type*} [DecidableEq κ] {Inc : Finset κ} {ex : κ → ℕ}
  {n c : ℕ} {Δ H A1b : ℤ} {G F3 g : ℕ}
  (hyp : X.CmpHyp r a Inc ex n c Δ H A1b G F3 g)

/-- The index set of the grouping. -/
def idxC (len : ℕ) (Inc : Finset κ) : Finset (Fin len ⊕ Option κ) :=
  Finset.univ.disjSum (insert none (Inc.map Function.Embedding.some))

omit [DecidableEq κ] in
theorem card_idxC [DecidableEq κ] (len : ℕ) : (idxC len Inc).card = len + (Inc.card + 1) := by
  unfold idxC
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem
    (by simp), Finset.card_map]

end Cmp

theorem exists_index {r : ℕ} {ρ : Rec} (hρ : ρ ∈ X.recs r) :
    ∃ i : Fin (X.recs r).length, (X.recs r)[i.1] = ρ := by
  obtain ⟨n, hn, h⟩ := List.mem_iff_getElem.mp hρ
  exact ⟨⟨n, hn⟩, h⟩

/-- The exponent of a single-jump term. -/
theorem single_e {r : ℕ} {ρ : Rec} (hρ : ρ ∈ X.recs r) {p i : ℕ} (hJ : ρ.J = [(p, i)]) :
    ρ.e + (X.u i - X.u p) = X.u r := by
  have := (X.recs_struct r ρ hρ).1
  rw [hJ] at this
  simpa using this

/-- The bound for the group span. -/
def spanB {κ : Type*} (r : ℕ) (Inc : Finset κ) (g : ℕ) : ℕ := (3 ^ r + Inc.card + 1) * g

namespace CmpHyp

variable {r : ℕ} {a : ℕ → ℚ} {κ : Type*} [DecidableEq κ] {Inc : Finset κ} {ex : κ → ℕ}
  {n c : ℕ} {Δ H A1b : ℤ} {G F3 g : ℕ}
  (hyp : X.CmpHyp r a Inc ex n c Δ H A1b G F3 g)

include hyp

/-- The scaled integer coefficient of a term. -/
noncomputable def zc (ρ : Rec) (hρ : ρ ∈ X.recs r) : ℤ :=
  Classical.choose (X.recs_int Δ H A1b hyp.hΔ hyp.hH hyp.hΔH hyp.hkz hyp.hhz hyp.hA1z hyp.hA1b r ρ hρ)

omit [DecidableEq κ] in
theorem zc_spec (ρ : Rec) (hρ : ρ ∈ X.recs r) :
    (Δ : ℚ) ^ r * ρ.c = hyp.zc ρ hρ ∧ |hyp.zc ρ hρ| ≤ A1b * H ^ r :=
  Classical.choose_spec
    (X.recs_int Δ H A1b hyp.hΔ hyp.hH hyp.hΔH hyp.hkz hyp.hhz hyp.hA1z hyp.hA1b r ρ hρ)

/-- Coefficients of the grouping identity. -/
noncomputable def coefC : Fin (X.recs r).length ⊕ Option κ → ℤ
  | Sum.inl i => hyp.zc (X.recs r)[i.1] (List.getElem_mem _)
  | Sum.inr _ => -(Δ ^ r)

/-- Exponents of the grouping identity. -/
def expC : Fin (X.recs r).length ⊕ Option κ → ℕ
  | Sum.inl i => ((X.recs r)[i.1]).e
  | Sum.inr none => c
  | Sum.inr (some x) => ex x

theorem zc_pos_iff (ρ : Rec) (hρ : ρ ∈ X.recs r) : 0 < hyp.zc ρ hρ ↔ 0 < ρ.c := by
  have h := (hyp.zc_spec ρ hρ).1
  have hΔr : (0:ℚ) < (Δ : ℚ) ^ r := pow_pos (by exact_mod_cast hyp.hΔ) r
  constructor
  · intro hz
    have : (0:ℚ) < (Δ : ℚ) ^ r * ρ.c := by rw [h]; exact_mod_cast hz
    exact pos_of_mul_pos_right this hΔr.le
  · intro hc
    have : (0:ℚ) < (hyp.zc ρ hρ : ℚ) := by rw [← h]; exact mul_pos hΔr hc
    exact_mod_cast this

theorem zc_nonneg (ρ : Rec) (hρ : ρ ∈ X.recs r) : 0 ≤ hyp.zc ρ hρ := by
  have h := (hyp.zc_spec ρ hρ).1
  have hΔr : (0:ℚ) ≤ (Δ : ℚ) ^ r := pow_nonneg (by exact_mod_cast hyp.hΔ.le) r
  have hc := (X.recs_coef hyp.hA1 hyp.hk hyp.hh r ρ hρ).1
  have : (0:ℚ) ≤ (hyp.zc ρ hρ : ℚ) := by rw [← h]; exact mul_nonneg hΔr hc
  exact_mod_cast this

/-- The grouping identity vanishes. -/
theorem sumC : ∑ t ∈ idxC (X.recs r).length Inc, hyp.coefC t * 2 ^ (expC (X := X) (r := r)
    (c := c) (ex := ex) t) = 0 := by
  classical
  have hsum := X.sum_recs r a hyp.ha0 hyp.hrec r le_rfl
  rw [hyp.har] at hsum
  unfold idxC
  rw [Finset.sum_disjSum, Finset.sum_insert (by simp), Finset.sum_map]
  simp only [coefC, expC, Function.Embedding.some_apply]
  have h1 : ((∑ i : Fin (X.recs r).length, hyp.zc (X.recs r)[i.1] (List.getElem_mem _) *
      2 ^ ((X.recs r)[i.1]).e : ℤ) : ℚ) = (Δ : ℚ) ^ r * n := by
    push_cast
    have : ∀ i : Fin (X.recs r).length,
        ((hyp.zc (X.recs r)[i.1] (List.getElem_mem _) : ℤ) : ℚ) * 2 ^ ((X.recs r)[i.1]).e =
        (Δ : ℚ) ^ r * (((X.recs r)[i.1]).c * 2 ^ ((X.recs r)[i.1]).e) := by
      intro i
      rw [← (hyp.zc_spec _ (List.getElem_mem _)).1]
      ring
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum,
      Fin.sum_univ_fun_getElem (X.recs r) (fun ρ => ρ.c * 2 ^ ρ.e), ← hsum]
  have h2 : ((Δ ^ r * n : ℤ) : ℚ) = (Δ : ℚ) ^ r * n := by push_cast; ring
  have h3 : (∑ i : Fin (X.recs r).length, hyp.zc (X.recs r)[i.1] (List.getElem_mem _) *
      2 ^ ((X.recs r)[i.1]).e : ℤ) = Δ ^ r * n := by
    exact_mod_cast h1.trans h2.symm
  rw [h3, hyp.hn]
  push_cast
  rw [mul_add, Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring


theorem absC : ∑ t ∈ idxC (X.recs r).length Inc, |hyp.coefC t| < 2 ^ g := by
  classical
  unfold idxC
  rw [Finset.sum_disjSum, Finset.sum_insert (by simp), Finset.sum_map]
  simp only [coefC, Function.Embedding.some_apply, abs_neg, abs_pow, abs_of_pos hyp.hΔ]
  have hlen := X.recs_length r
  have h1 : ∑ i : Fin (X.recs r).length, |hyp.zc (X.recs r)[i.1] (List.getElem_mem _)| ≤
      (X.recs r).length * (A1b * H ^ r) := by
    calc ∑ i : Fin (X.recs r).length, |hyp.zc (X.recs r)[i.1] (List.getElem_mem _)|
        ≤ ∑ _i : Fin (X.recs r).length, A1b * H ^ r :=
          Finset.sum_le_sum (fun i _ => (hyp.zc_spec _ _).2)
      _ = _ := by simp
  have hA : 0 ≤ A1b * H ^ r := mul_nonneg (by linarith [hyp.hA1b]) (pow_nonneg (by linarith [hyp.hH]) _)
  have h2 : ((X.recs r).length : ℤ) * (A1b * H ^ r) ≤ 3 ^ r * A1b * H ^ r := by
    have : ((X.recs r).length : ℤ) ≤ 3 ^ r := by exact_mod_cast hlen
    nlinarith
  have hg := hyp.hg
  rw [Finset.sum_const, nsmul_eq_mul]
  push_cast
  nlinarith

theorem linked_absdist {s : Finset (Fin (X.recs r).length ⊕ Option κ)}
    {e : Fin (X.recs r).length ⊕ Option κ → ℕ} {i j} (hl : Linked s e g i j) :
    |(e i : ℤ) - e j| ≤ s.card * g := by
  rcases le_total (e i) (e j) with h | h
  · have := linked_dist_le s e g hl h
    have : ((e j - e i : ℕ) : ℤ) ≤ s.card * g := by exact_mod_cast this
    rw [Nat.cast_sub h] at this
    rw [abs_le]; constructor <;> linarith
  · have hl' : Linked s e g j i := fun t ht => (hl t ht).symm
    have := linked_dist_le s e g hl' h
    have : ((e i - e j : ℕ) : ℤ) ≤ s.card * g := by exact_mod_cast this
    rw [Nat.cast_sub h] at this
    rw [abs_le]; constructor <;> linarith

theorem card_le_span : ((idxC (X.recs r).length Inc).card : ℤ) * g ≤ spanB r Inc g := by
  rw [card_idxC]
  unfold spanB
  have := X.recs_length r
  push_cast
  have : ((X.recs r).length : ℤ) ≤ 3 ^ r := by exact_mod_cast this
  nlinarith


theorem u_gap {p i : ℕ} (hpi : p < i) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    G ≤ X.u i - X.u p := by
  have h1 := hyp.hG i hi1 hir
  have h2 : X.u i = X.u (i - 1) + X.L i := by
    have := X.u_succ (i - 1); rwa [show i - 1 + 1 = i by omega] at this
  have h3 := X.u_mono (show p ≤ i - 1 by omega)
  omega


/-- K1: every positive jump coefficient is matched by an incidence. -/
theorem K1 {p i : ℕ} (hpi : p < i) (hir : i ≤ r) (hpos : 0 < X.h p i) :
    ∃ x ∈ Inc, |((X.u r - (X.u i - X.u p) : ℕ) : ℤ) - ex x| ≤ spanB r Inc g := by
  classical
  obtain ⟨ρ, hρ, hJ, hc⟩ := X.single_mem hyp.hA1 hyp.hk r p i hpi hir
  have hcpos := hc hpos
  obtain ⟨j0, hj0⟩ := exists_index hρ
  have hmem : (Sum.inl j0 : Fin (X.recs r).length ⊕ Option κ) ∈ idxC (X.recs r).length Inc := by
    simp [idxC]
  have hcoef : 0 < hyp.coefC (Sum.inl j0) := by
    simp only [coefC]
    rw [hyp.zc_pos_iff, hj0]; exact hcpos
  obtain ⟨t, ht, htneg, hl⟩ := exists_neg_linked _ hyp.coefC (expC (X := X) (r := r) (c := c)
    (ex := ex)) g hyp.sumC hyp.absC hmem hcoef
  have hd := (hyp.linked_absdist hl).trans hyp.card_le_span
  have he : ρ.e + (X.u i - X.u p) = X.u r := single_e hρ hJ
  have hgap := hyp.u_gap hpi (by omega) hir
  rcases t with j | t
  · exact absurd htneg (not_lt.mpr (hyp.zc_nonneg _ (List.getElem_mem _)))
  · rcases t with _ | x
    · -- linked to c: impossible
      exfalso
      simp only [expC, hj0] at hd
      have hF := hyp.hF3
      have hGb := hyp.hGbig
      unfold spanB at hd
      rw [abs_le] at hd hF
      push_cast at hd hGb
      have : (ρ.e : ℤ) + (X.u i - X.u p : ℕ) = X.u r := by exact_mod_cast he
      have hgap' : (G : ℤ) ≤ ((X.u i - X.u p : ℕ) : ℤ) := by exact_mod_cast hgap
      linarith
    · refine ⟨x, ?_, ?_⟩
      · simpa [idxC] using ht
      · simp only [expC, hj0] at hd
        have : X.u r - (X.u i - X.u p) = ρ.e := by omega
        rw [this]; exact hd

/-- K1 in integer form. -/
theorem K1' {p i : ℕ} (hpi : p < i) (hir : i ≤ r) (hpos : 0 < X.h p i) :
    ∃ x ∈ Inc, (X.u r : ℤ) - ((X.u i : ℤ) - X.u p) ≤ ex x + spanB r Inc g ∧
      (ex x : ℤ) ≤ (X.u r : ℤ) - ((X.u i : ℤ) - X.u p) + spanB r Inc g := by
  obtain ⟨x, hx, hd⟩ := hyp.K1 hpi hir hpos
  refine ⟨x, hx, ?_⟩
  have h1 : X.u p ≤ X.u i := X.u_mono hpi.le
  have h2 : X.u i ≤ X.u r := X.u_mono hir
  have : ((X.u r - (X.u i - X.u p) : ℕ) : ℤ) = (X.u r : ℤ) - ((X.u i : ℤ) - X.u p) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub h1]
  rw [this, abs_le] at hd
  constructor <;> linarith [hd.1, hd.2]

/-- No term with positive coefficient takes two jumps. -/
theorem le_one_jump {ρ : Rec} (hρ : ρ ∈ X.recs r) (hc : 0 < ρ.c) : ρ.J.length ≤ 1 := by
  obtain ⟨_, hok, hpw⟩ := X.recs_struct r ρ hρ
  have hhpos := (X.recs_coef hyp.hA1 hyp.hk hyp.hh r ρ hρ).2 hc
  match hJ : ρ.J with
  | [] => simp
  | [_] => simp
  | j1 :: j2 :: rest =>
    exfalso
    rw [hJ] at hok hpw hhpos
    have h1 := hok j1 (by simp)
    have h2 := hok j2 (by simp)
    have h12 : j2.2 < j1.1 := (List.pairwise_cons.mp hpw).1 j2 (by simp)
    obtain ⟨x1, hx1, hd1, -⟩ := hyp.K1' h1.1 h1.2 (hhpos j1 (by simp))
    obtain ⟨x2, hx2, hd2, -⟩ := hyp.K1' h2.1 h2.2 (hhpos j2 (by simp))
    have hm1 : X.u j2.1 ≤ X.u j2.2 := X.u_mono h2.1.le
    have hm2 : X.u j2.2 ≤ X.u j1.1 := X.u_mono h12.le
    have hm3 : X.u j1.1 ≤ X.u j1.2 := X.u_mono h1.1.le
    have hm4 : X.u j1.2 ≤ X.u r := X.u_mono h1.2
    have he1 := hyp.hex x1 hx1
    have he2 := hyp.hex x2 hx2
    have hF := hyp.hF3
    have hc' := hyp.hcbig
    unfold spanB at hd1 hd2
    rw [abs_le] at hF
    push_cast at hd1 hd2 hc'
    have : (4:ℤ) * ex x1 < c := by exact_mod_cast he1
    have : (4:ℤ) * ex x2 < c := by exact_mod_cast he2
    have : (X.u j2.1 : ℤ) ≤ X.u j2.2 := by exact_mod_cast hm1
    have : (X.u j2.2 : ℤ) ≤ X.u j1.1 := by exact_mod_cast hm2
    have : (X.u j1.2 : ℤ) ≤ X.u r := by exact_mod_cast hm4
    have : (0:ℤ) ≤ X.u j2.1 := by positivity
    linarith

/-- K2: every incidence is matched by a positive jump coefficient. -/
theorem K2 {x : κ} (hx : x ∈ Inc) :
    ∃ p i, p < i ∧ i ≤ r ∧ 0 < X.h p i ∧
      |((X.u r - (X.u i - X.u p) : ℕ) : ℤ) - ex x| ≤ spanB r Inc g := by
  classical
  have hmem : (Sum.inr (some x) : Fin (X.recs r).length ⊕ Option κ) ∈
      idxC (X.recs r).length Inc := by simp [idxC, hx]
  have hneg : hyp.coefC (Sum.inr (some x)) < 0 := by
    simp only [coefC, neg_lt_zero]; exact pow_pos hyp.hΔ r
  obtain ⟨t, ht, htpos, hl⟩ := exists_pos_linked _ hyp.coefC (expC (X := X) (r := r) (c := c)
    (ex := ex)) g hyp.sumC hyp.absC hmem hneg
  have hd := (hyp.linked_absdist hl).trans hyp.card_le_span
  rcases t with j | t
  · set ρ := (X.recs r)[j.1] with hρdef
    have hρ : ρ ∈ X.recs r := List.getElem_mem _
    have hcpos : 0 < ρ.c := by
      simp only [coefC] at htpos
      exact (hyp.zc_pos_iff ρ hρ).mp htpos
    have hlen := hyp.le_one_jump hρ hcpos
    obtain ⟨hstr, hok, _⟩ := X.recs_struct r ρ hρ
    have hhpos := (X.recs_coef hyp.hA1 hyp.hk hyp.hh r ρ hρ).2 hcpos
    match hJ : ρ.J, hlen with
    | [], _ =>
      exfalso
      rw [hJ] at hstr
      simp only [List.map_nil, List.sum_nil, add_zero] at hstr
      simp only [expC] at hd
      rw [← hρdef, hstr] at hd
      have he := hyp.hex x hx
      have hF := hyp.hF3
      have hc' := hyp.hcbig
      unfold spanB at hd
      rw [abs_le] at hd hF
      push_cast at hd hc'
      have : (4:ℤ) * ex x < c := by exact_mod_cast he
      linarith
    | [(p, i)], _ =>
      rw [hJ] at hok hhpos
      have hpi := hok (p, i) (by simp)
      refine ⟨p, i, hpi.1, hpi.2, hhpos (p, i) (by simp), ?_⟩
      have he := single_e hρ hJ
      simp only [expC] at hd
      rw [← hρdef] at hd
      rw [abs_sub_comm]
      have : X.u r - (X.u i - X.u p) = ρ.e := by omega
      rw [this]; exact hd
  · exact absurd htpos (by simp [coefC]; exact (pow_pos hyp.hΔ r).le)

/-- K3: the main term lies in the group of c. -/
theorem K3 : |(X.u r : ℤ) - c| ≤ spanB r Inc g := by
  classical
  have hmem : (Sum.inr none : Fin (X.recs r).length ⊕ Option κ) ∈
      idxC (X.recs r).length Inc := by simp [idxC]
  have hneg : hyp.coefC (Sum.inr none) < 0 := by
    simp only [coefC, neg_lt_zero]; exact pow_pos hyp.hΔ r
  obtain ⟨t, ht, htpos, hl⟩ := exists_pos_linked _ hyp.coefC (expC (X := X) (r := r) (c := c)
    (ex := ex)) g hyp.sumC hyp.absC hmem hneg
  have hd := (hyp.linked_absdist hl).trans hyp.card_le_span
  rcases t with j | t
  · set ρ := (X.recs r)[j.1] with hρdef
    have hρ : ρ ∈ X.recs r := List.getElem_mem _
    have hcpos : 0 < ρ.c := by
      simp only [coefC] at htpos
      exact (hyp.zc_pos_iff ρ hρ).mp htpos
    have hlen := hyp.le_one_jump hρ hcpos
    obtain ⟨hstr, hok, _⟩ := X.recs_struct r ρ hρ
    have hhpos := (X.recs_coef hyp.hA1 hyp.hk hyp.hh r ρ hρ).2 hcpos
    match hJ : ρ.J, hlen with
    | [], _ =>
      rw [hJ] at hstr
      simp only [List.map_nil, List.sum_nil, add_zero] at hstr
      simp only [expC] at hd
      rw [← hρdef, hstr] at hd
      rw [abs_sub_comm]; exact hd
    | [(p, i)], _ =>
      exfalso
      rw [hJ] at hok hhpos
      have hpi := hok (p, i) (by simp)
      obtain ⟨x1, hx1, hd1, -⟩ := hyp.K1' hpi.1 hpi.2 (hhpos (p, i) (by simp))
      have he := single_e hρ hJ
      simp only [expC] at hd
      rw [← hρdef] at hd
      have he1 := hyp.hex x1 hx1
      have hc' := hyp.hcbig
      have h1 : X.u p ≤ X.u i := X.u_mono hpi.1.le
      have hEe : (ρ.e : ℤ) = (X.u r : ℤ) - ((X.u i : ℤ) - X.u p) := by
        have : (ρ.e : ℤ) + ((X.u i - X.u p : ℕ) : ℤ) = X.u r := by exact_mod_cast he
        rw [Nat.cast_sub h1] at this; linarith
      unfold spanB at hd hd1
      rw [abs_le] at hd
      push_cast at hd hd1 hc'
      have : (4:ℤ) * ex x1 < c := by exact_mod_cast he1
      linarith
  · exact absurd htpos (by simp [coefC]; exact (pow_pos hyp.hΔ r).le)

end CmpHyp

end ExpData

end Scholz.S58
