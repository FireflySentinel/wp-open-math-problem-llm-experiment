import Cerny.CliqueCore

/-!
# Section 3, statement (2): slow degrees inside short-word images
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

namespace Setup

variable {δ : Q → α → Q} (Su : Setup δ)

/-- A point of some short-word image with many fast neighbours there forces, after pulling back
along return maps, a uniform lower bound on fast degrees in R. -/
lemma spread_degree (hsc : StronglyConnected δ) {t Dthr : ℕ} {u : List α}
    (hu : u.length ≤ Su.P) {y : Q} (hy : y ∈ img δ Su.R u)
    (hdeg : Dthr ≤ degE δ (t + Su.P) (img δ Su.R u) y) :
    ∀ p ∈ Su.R, Dthr ≤ degE δ (t + 2 * Su.P + Su.B) Su.R p + Su.e := by
  classical
  obtain ⟨x0, hx0, rfl⟩ := mem_img.1 hy
  -- pull back along u
  have h1 : Dthr ≤ degE δ (t + 2 * Su.P) Su.R x0 := by
    have := pullback (δ := δ) Su.R u (t + Su.P) x0
      ((img δ Su.R u).filter (fun y' => y' ≠ run δ x0 u ∧ Mergeable δ (t + Su.P) (run δ x0 u) y'))
      (by
        intro y' hy'
        rw [mem_filter] at hy'
        exact ⟨hy'.1, hy'.2.1, hy'.2.2⟩)
    have e : degE δ (t + Su.P) (img δ Su.R u) (run δ x0 u) =
        ((img δ Su.R u).filter
          (fun y' => y' ≠ run δ x0 u ∧ Mergeable δ (t + Su.P) (run δ x0 u) y')).card := by
      unfold degE; congr 1
    rw [← e] at this
    exact hdeg.trans (this.trans (degE_mono (by omega) _ _))
  intro p hp
  obtain ⟨u', hu', hpx⟩ := Su.ret_trans hsc p x0 hx0
  set f := u' ++ Su.v with hf
  let N0 := Su.R.filter (fun y' => y' ≠ x0 ∧ Mergeable δ (t + 2 * Su.P) x0 y')
  have hN0 : N0.card = degE δ (t + 2 * Su.P) Su.R x0 := by unfold degE; congr 1
  let N1 := N0 ∩ img δ Su.R f
  have hN1 : N0.card ≤ N1.card + Su.e := by
    have hsub : N0 ⊆ N1 ∪ (Su.R \ img δ Su.R f) := by
      intro z hz
      by_cases hzf : z ∈ img δ Su.R f
      · exact mem_union_left _ (mem_inter.2 ⟨hz, hzf⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨(mem_filter.1 hz).1, hzf⟩)
    have c1 := card_le_card hsub
    have c2 := card_union_le N1 (Su.R \ img δ Su.R f)
    have c3 : (Su.R \ img δ Su.R f).card + (img δ Su.R f).card = Su.R.card :=
      card_sdiff_add_card_eq_card (Su.img_R_subset_R u')
    have c4 := Su.ret_loss u' hu'
    rw [← hf] at c4
    simp only [m] at c4
    omega
  have hpb := pullback (δ := δ) Su.R f (t + 2 * Su.P) p N1 (by
    intro z hz
    rw [mem_inter, mem_filter] at hz
    rw [hpx]
    exact ⟨hz.2, hz.1.2.1, hz.1.2.2⟩)
  have hlen : f.length ≤ Su.B := by
    simp only [hf, List.length_append, B]; have := Su.hv; omega
  have hmono := degE_mono (δ := δ) (show f.length + (t + 2 * Su.P) ≤ t + 2 * Su.P + Su.B by omega)
    Su.R p
  omega

/-- Statement (2) of Section 3 in finitary form: if S is not compressed within t' steps and the
numeric conditions hold with M = m + e - Dthr, then every point of every short-word image has
fewer than Dthr fast neighbours (within t + P steps) in that image. -/
theorem slow_degree (hsc : StronglyConnected δ) (hsync : Synchronizing δ) (S : Finset Q)
    (t t' J Nint Dthr : ℕ)
    (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card)
    (hroom : (t + 2 * Su.P + Su.B) + Nint * (J * Su.B) + Su.L ≤ t') (hNint : 1 ≤ Nint)
    (hJ : 2 ≤ J)
    (hC1 : 8 * (Su.e : ℝ) + 2 * (Fintype.card Q : ℝ) / ((J : ℝ) - 1) <
      2 * (S.card : ℝ) - ((Su.m + Su.e - Dthr : ℕ) : ℝ) - 2 ^ J * (Fintype.card Q : ℝ) / Nint)
    (hC3 : 4 * (Su.e : ℝ) * Su.m + 2 * (Fintype.card Q : ℝ) / ((J : ℝ) - 1) *
        ((Su.m + Su.e - Dthr : ℕ) : ℝ) <
      (2 * (S.card : ℝ) - ((Su.m + Su.e - Dthr : ℕ) : ℝ) -
        2 ^ J * (Fintype.card Q : ℝ) / Nint) * ((Su.m : ℝ) - ((Su.m + Su.e - Dthr : ℕ) : ℝ))) :
    ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      degE δ (t + Su.P) (img δ Su.R u) y < Dthr := by
  intro u hu y hy
  by_contra hcon
  push Not at hcon
  have hspread := Su.spread_degree hsc hu hy hcon
  apply Su.clique_core hsc hsync S t' (t + 2 * Su.P + Su.B) J Nint (Su.m + Su.e - Dthr) hS hroom
    hNint hJ _ hC1 hC3
  intro a ha x hx
  have h1 := card_NF_add_degE (δ := δ) a Su.R x
  have h2 := hspread x hx
  have h3 := degE_mono (δ := δ) ha Su.R x
  simp only [m] at *
  omega

end Setup

end Cerny
