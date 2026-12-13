module

public import Mathlib
public import GrahamPebbling.Sec3.Core

@[expose] public section

/-!
# Section 3: the factor graph H, every root

Abstract hypotheses (Hyp) on a finite graph with a level function, which the
concrete graph H of COUNTEREXAMPLE.md satisfies:
* levels 0..D, level 0 is only x, level D is only s;
* adjacent vertices: lev v ≤ lev u + 1;
* on each level 2..D-1 distinct vertices are adjacent;
* every vertex lies on a layered x-s walk;
* hub (u_{p*} on level L-1): every vertex on levels L..D-1 lies on a layered x-s walk through hub;
* 3 N^2 < 2^(L-1), 2 ≤ L, 2L ≤ D.
-/

open Finset

namespace Peb3

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- p j is on level j for j ≤ D, and consecutive vertices are adjacent. -/
def IsLayered (G : SimpleGraph V) (lev : V → ℕ) (D : ℕ) (p : ℕ → V) : Prop :=
  (∀ j, j ≤ D → lev (p j) = j) ∧ (∀ j, j < D → G.Adj (p j) (p (j + 1)))

structure Hyp (G : SimpleGraph V) (lev : V → ℕ) (x s hub : V) (D L : ℕ) : Prop where
  lev_x : lev x = 0
  lev_s : lev s = D
  lev_le : ∀ v, lev v ≤ D
  eq_x : ∀ v, lev v = 0 → v = x
  eq_s : ∀ v, lev v = D → v = s
  adj_lev : ∀ u v, G.Adj u v → lev v ≤ lev u + 1
  clique : ∀ u v, 2 ≤ lev u → lev u < D → lev u = lev v → u ≠ v → G.Adj u v
  path : ∀ v, ∃ p, IsLayered G lev D p ∧ p (lev v) = v
  hub_lev : lev hub = L - 1
  hub_path : ∀ v, L ≤ lev v → lev v < D →
    ∃ p, IsLayered G lev D p ∧ p (lev v) = v ∧ p (L - 1) = hub
  two_le_L : 2 ≤ L
  twoL_le_D : 2 * L ≤ D
  card_bound : 3 * (Fintype.card V) ^ 2 < 2 ^ (L - 1)

/-- Where the pebbles of u are sent, relative to a layered walk p. -/
def route (lev : V → ℕ) (p : ℕ → V) (toX : Bool) (C : V → ℕ) (u : V) : V → ℕ :=
  if p (lev u) = u then Pi.single u (C u)
  else if 2 ≤ lev u then Pi.single (p (lev u)) (C u / 2)
  else if toX then Pi.single (p 0) (C u / 2)
  else Pi.single (p 2) (C u / 4)

theorem key_arith (C ψ e E a : ℕ) (ha : a ≤ 2) (hE : e + a ≤ E) (h : C / 2 ^ a * 2 ^ E ≤ ψ) :
    2 ^ e * C ≤ ψ + 3 * 2 ^ e := by
  have h1 : C / 2 ^ a * 2 ^ (e + a) ≤ ψ :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hE)) h
  have hpos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have h2 : C ≤ 2 ^ a * (C / 2 ^ a) + (2 ^ a - 1) := by
    have := Nat.div_add_mod C (2 ^ a)
    have := Nat.mod_lt C hpos
    omega
  have h3 : 2 ^ a ≤ 4 := by
    calc 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) ha
      _ = 4 := by norm_num
  have h4 : 2 ^ e * C ≤ 2 ^ e * (2 ^ a * (C / 2 ^ a) + (2 ^ a - 1)) := Nat.mul_le_mul_left _ h2
  rw [pow_add] at h1
  have h5 : 2 ^ e * (2 ^ a - 1) ≤ 2 ^ e * 3 := Nat.mul_le_mul_left _ (by omega)
  nlinarith [h1, h4, h5]

variable {G : SimpleGraph V} {lev : V → ℕ} {x s hub : V} {D L : ℕ}

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem D_ge : 4 ≤ D := by have := H.two_le_L; have := H.twoL_le_D; omega

theorem p_zero {p : ℕ → V} (hp : IsLayered G lev D p) : p 0 = x :=
  H.eq_x _ (hp.1 0 (Nat.zero_le _))

theorem p_D {p : ℕ → V} (hp : IsLayered G lev D p) : p D = s := H.eq_s _ (hp.1 D le_rfl)

theorem card_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩

theorem three_N_lt : 3 * Fintype.card V < 2 ^ (L - 1) := by
  have h1 := H.card_bound
  have h2 := H.card_pos
  have : Fintype.card V ≤ Fintype.card V ^ 2 := by nlinarith
  omega

theorem twelve_N_le : 12 * Fintype.card V ≤ 2 ^ D := by
  have h := H.three_N_lt
  have : 2 ^ (L - 1) * 4 ≤ 2 ^ D := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by have := H.two_le_L; have := H.twoL_le_D; omega)
  omega

theorem lev_one_of_off {p : ℕ → V} (hp : IsLayered G lev D p) {u : V} (hu : p (lev u) ≠ u)
    (h2 : lev u < 2) : lev u = 1 := by
  by_contra hne
  have h0 : lev u = 0 := by omega
  apply hu
  rw [h0, H.p_zero hp, H.eq_x u h0]

theorem lev_lt_of_off {p : ℕ → V} (hp : IsLayered G lev D p) {u : V} (hu : p (lev u) ≠ u) :
    lev u < D := by
  rcases (H.lev_le u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu; rw [h, H.p_D hp, H.eq_s u h]

theorem route_gen {p : ℕ → V} (hp : IsLayered G lev D p) (toX : Bool) (C : V → ℕ) (u : V) :
    Gen G (Pi.single u (C u)) (route lev p toX C u) := by
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]; exact Gen.refl _
  simp only [h1, ↓reduceIte]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have hadj : G.Adj u (p (lev u)) :=
      H.clique u (p (lev u)) h2 hlt (hp.1 _ (H.lev_le u)).symm (Ne.symm h1)
    exact Gen.step_half hadj _
  simp only [h2, ↓reduceIte]
  have hl1 : lev u = 1 := H.lev_one_of_off hp h1 (by omega)
  obtain ⟨pu, hpu, hpuu⟩ := H.path u
  rw [hl1] at hpuu
  have hD := H.D_ge
  cases toX
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have huw : G.Adj u (pu 2) := by rw [← hpuu]; exact hpu.2 1 (by omega)
    have hw2 : lev (pu 2) = 2 := hpu.1 2 (by omega)
    have hp2 : lev (p 2) = 2 := hp.1 2 (by omega)
    have g1 : Gen G (Pi.single u (C u)) (Pi.single (pu 2) (C u / 2)) := Gen.step_half huw _
    by_cases hw : pu 2 = p 2
    · rw [← hw]; exact g1.mono_right (single_mono _ (by omega))
    · have hadj : G.Adj (pu 2) (p 2) :=
        H.clique (pu 2) (p 2) (by omega) (by omega) (by rw [hw2, hp2]) hw
      have g2 := Gen.step_half hadj (C u / 2)
      rw [show C u / 2 / 2 = C u / 4 by omega] at g2
      exact g1.trans g2
  · simp only [↓reduceIte]
    have hux : G.Adj u (p 0) := by
      rw [H.p_zero hp, ← H.p_zero hpu, ← hpuu]; exact (hpu.2 0 (by omega)).symm
    exact Gen.step_half hux _

theorem gen_routes {p : ℕ → V} (hp : IsLayered G lev D p) (toX : Bool) (C : V → ℕ) :
    Gen G C (∑ u, route lev p toX C u) := by
  have := Gen.sum (G := G) Finset.univ (fun u => Pi.single u (C u)) (route lev p toX C)
    (fun u _ => H.route_gen hp toX C u)
  rwa [Finset.univ_sum_single] at this

end Hyp

/-! ## 3.1: roots on levels 1..D-1 -/

/-- Two-sided potential around position k of a layered walk p. -/
def psi (p : ℕ → V) (D k : ℕ) (B : V → ℕ) : ℕ :=
  2 ^ (D - k) * pot (fun i => p (k - i)) k B + 2 ^ k * pot (fun i => p (k + i)) (D - k) B

theorem psi_sum (p : ℕ → V) (D k : ℕ) {ι : Type*} (S : Finset ι) (A : ι → V → ℕ) :
    psi p D k (∑ i ∈ S, A i) = ∑ i ∈ S, psi p D k (A i) := by
  simp only [psi, pot_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem psi_single_left (p : ℕ → V) (D k j c : ℕ) (hj : j ≤ k) :
    c * 2 ^ (D - k + j) ≤ psi p D k (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (k - i)) k (k - j) (by omega) c
  simp only [show k - (k - j) = j by omega] at h
  calc c * 2 ^ (D - k + j) = 2 ^ (D - k) * (c * 2 ^ j) := by rw [pow_add]; ring
    _ ≤ 2 ^ (D - k) * pot (fun i => p (k - i)) k (Pi.single (p j) c) := Nat.mul_le_mul_left _ h
    _ ≤ psi p D k (Pi.single (p j) c) := Nat.le_add_right _ _

theorem psi_single_right (p : ℕ → V) (D k j c : ℕ) (hkj : k ≤ j) (hjD : j ≤ D) :
    c * 2 ^ (D + k - j) ≤ psi p D k (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (k + i)) (D - k) (j - k) (by omega) c
  simp only [show k + (j - k) = j by omega, show D - k - (j - k) = D - j by omega] at h
  calc c * 2 ^ (D + k - j) = 2 ^ k * (c * 2 ^ (D - j)) := by
        rw [show D + k - j = k + (D - j) by omega, pow_add]; ring
    _ ≤ 2 ^ k * pot (fun i => p (k + i)) (D - k) (Pi.single (p j) c) := Nat.mul_le_mul_left _ h
    _ ≤ psi p D k (Pi.single (p j) c) := Nat.le_add_left _ _

/-- A pebble pile on position j counts with exponent at least e + (gap) in psi. -/
theorem psi_single_ge (p : ℕ → V) (D k j c E : ℕ) (hjD : j ≤ D)
    (hl : j ≤ k → E ≤ D - k + j) (hr : k ≤ j → E ≤ D + k - j) :
    c * 2 ^ E ≤ psi p D k (Pi.single (p j) c) := by
  rcases le_total j k with h | h
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hl h)))
      (psi_single_left p D k j c h)
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hr h)))
      (psi_single_right p D k j c h hjD)

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem psi_route {p : ℕ → V} (hp : IsLayered G lev D p) (k : ℕ) (hk1 : 1 ≤ k) (_hkD : k ≤ D - 1)
    (toX : Bool) (hmode : (toX = true ∧ k = 1) ∨ (toX = false ∧ 2 ≤ k)) (C : V → ℕ) (u : V) :
    2 ^ (min k (D - k)) * C u ≤ psi p D k (route lev p toX C u) + 3 * 2 ^ (min k (D - k)) := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := psi_single_ge p D k (lev u) (C u) (min k (D - k)) hle (by omega) (by omega)
    rw [h1] at h
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k)) 0 (by norm_num) (by omega)
      (by simpa using h)
  simp only [h1, ↓reduceIte]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have h := psi_single_ge p D k (lev u) (C u / 2) (min k (D - k) + 1) hle (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 1) 1 (by norm_num) (by omega)
      (by simpa using h)
  simp only [h2, ↓reduceIte]
  rcases hmode with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · simp only [↓reduceIte]
    have h := psi_single_ge p D k 0 (C u / 2) (min k (D - k) + 1) (by omega) (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 1) 1 (by norm_num) (by omega)
      (by simpa using h)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := psi_single_ge p D k 2 (C u / 4) (min k (D - k) + 2) (by omega) (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 2) 2 (by norm_num) (by omega)
      (by simpa using h)

/-- Section 3.1: with 2^D pebbles any root on levels 1..D-1 can be reached. -/
theorem solves_mid (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (t : V) (ht1 : 1 ≤ lev t)
    (ht2 : lev t ≤ D - 1) : Solves G C t := by
  obtain ⟨p, hp, hpt⟩ := H.path t
  have hD := H.D_ge
  have h12 := H.twelve_N_le
  have hN := H.card_pos
  generalize hk : lev t = k at hpt ht1 ht2
  set toX : Bool := decide (k = 1) with htoX
  have hmode : (toX = true ∧ k = 1) ∨ (toX = false ∧ 2 ≤ k) := by
    by_cases h : k = 1
    · left; simp [htoX, h]
    · right; simp [htoX, h]; omega
  set B := ∑ u, route lev p toX C u with hB
  have hgen : Gen G C B := H.gen_routes hp toX C
  have hsum : 2 ^ (min k (D - k)) * 2 ^ D
      ≤ psi p D k B + 3 * 2 ^ (min k (D - k)) * Fintype.card V := by
    have h := Finset.sum_le_sum
      (fun u (_ : u ∈ Finset.univ) => H.psi_route hp k ht1 ht2 toX hmode C u)
    rw [← Finset.mul_sum, hC, Finset.sum_add_distrib, ← psi_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at h
    linarith
  have hadjL : ∀ i < k, G.Adj ((fun i => p (k - i)) (i + 1)) ((fun i => p (k - i)) i) := by
    intro i hi
    have := hp.2 (k - (i + 1)) (by omega)
    rw [show k - (i + 1) + 1 = k - i by omega] at this
    exact this
  have hinjL : ∀ i ∈ range (k + 1), ∀ j ∈ range (k + 1),
      (fun i => p (k - i)) i = (fun i => p (k - i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (k - i) (by omega)
    have h2 := hp.1 (k - j) (by omega)
    simp only at h
    rw [h] at h1; omega
  have hadjR : ∀ i < D - k, G.Adj ((fun i => p (k + i)) (i + 1)) ((fun i => p (k + i)) i) := by
    intro i hi
    have := hp.2 (k + i) (by omega)
    exact this.symm
  have hinjR : ∀ i ∈ range (D - k + 1), ∀ j ∈ range (D - k + 1),
      (fun i => p (k + i)) i = (fun i => p (k + i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (k + i) (by omega)
    have h2 := hp.1 (k + j) (by omega)
    simp only at h
    rw [h] at h1; omega
  by_cases hL : 2 ^ k ≤ pot (fun i => p (k - i)) k B
  · have := solves_of_pot (fun i => p (k - i)) k hadjL hinjL B hL
    simp only [Nat.sub_zero, hpt] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  by_cases hR : 2 ^ (D - k) ≤ pot (fun i => p (k + i)) (D - k) B
  · have := solves_of_pot (fun i => p (k + i)) (D - k) hadjR hinjR B hR
    simp only [Nat.add_zero, hpt] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  exfalso
  push Not at hL hR
  set a := pot (fun i => p (k - i)) k B
  set b := pot (fun i => p (k + i)) (D - k) B
  set N := Fintype.card V
  have hpsi : psi p D k B = 2 ^ (D - k) * a + 2 ^ k * b := rfl
  rw [hpsi] at hsum
  have hQ : 2 ^ D = 2 ^ (D - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ha : 2 ^ (D - k) * (a + 1) ≤ 2 ^ D := by rw [hQ]; exact Nat.mul_le_mul_left _ hL
  have hb : 2 ^ k * (b + 1) ≤ 2 ^ D := by rw [hQ, mul_comm (2 ^ (D - k))]; exact Nat.mul_le_mul_left _ hR
  rcases (show k = 1 ∨ k = D - 1 ∨ (2 ≤ k ∧ k ≤ D - 2) by omega) with hk1 | hk1 | ⟨hk2, hk3⟩
  · -- root on level 1
    subst hk1
    have he : min 1 (D - 1) = 1 := by omega
    rw [he] at hsum
    have ha1 : a ≤ 1 := by simpa using Nat.lt_succ_iff.mp (by simpa using hL)
    have hP : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : 2 ^ (D - 1) * a ≤ 2 ^ (D - 1) * 1 := Nat.mul_le_mul_left _ ha1
    nlinarith
  · -- root on level D-1
    subst hk1
    have he : min (D - 1) (D - (D - 1)) = 1 := by omega
    rw [he] at hsum
    have hb1 : b ≤ 1 := by
      have : D - (D - 1) = 1 := by omega
      rw [this] at hR; omega
    have hP : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hDD : D - (D - 1) = 1 := by omega
    rw [hDD] at hsum ha
    have h3 : 2 ^ (D - 1) * b ≤ 2 ^ (D - 1) * 1 := Nat.mul_le_mul_left _ hb1
    nlinarith
  · -- middle levels
    have he : 2 ≤ min k (D - k) := by omega
    have hE : 4 ≤ 2 ^ (min k (D - k)) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (min k (D - k)) := Nat.pow_le_pow_right (by norm_num) he
    obtain ⟨R, hRQ⟩ : ∃ R, 2 ^ D = R + 3 * N := ⟨2 ^ D - 3 * N, by omega⟩
    rw [hRQ] at hsum ha hb h12
    have h5 : 4 * R ≤ 2 ^ (min k (D - k)) * R := Nat.mul_le_mul_right R hE
    nlinarith

end Hyp

/-! ## 3.2: the two ends -/

theorem sum_single_const {ι : Type*} (S : Finset ι) (a : V) (f : ι → ℕ) :
    ∑ i ∈ S, (Pi.single a (f i) : V → ℕ) = Pi.single a (∑ i ∈ S, f i) := by
  funext u
  rw [Finset.sum_apply]
  by_cases h : u = a
  · subst h; simp
  · simp [h]

theorem potS_single (p : ℕ → V) (D j c : ℕ) (hj : j ≤ D) :
    c * 2 ^ j ≤ pot (fun i => p (D - i)) D (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (D - i)) D (D - j) (by omega) c
  simpa only [show D - (D - j) = j by omega] using h

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem potS_route {p : ℕ → V} (_hp : IsLayered G lev D p) (v : V) (hv : p (lev v) = v)
    (C : V → ℕ) (u : V) :
    C u + (if u = v then (2 ^ lev v - 1) * C v else 0)
      ≤ pot (fun i => p (D - i)) D (route lev p false C u) + 3 := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := potS_single p D (lev u) (C u) hle
    rw [h1] at h
    have hpow : 1 ≤ 2 ^ lev u := Nat.one_le_two_pow
    have hcu : C u ≤ C u * 2 ^ lev u := Nat.le_mul_of_pos_right _ hpow
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have e : C u + (2 ^ lev u - 1) * C u = C u * 2 ^ lev u := by
        rw [Nat.sub_mul, one_mul, mul_comm (2 ^ lev u)]; omega
      omega
    · simp only [huv, ↓reduceIte]; omega
  have huv : u ≠ v := by rintro rfl; exact h1 hv
  simp only [h1, huv, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have h := potS_single p D (lev u) (C u / 2) hle
    have := key_arith (C u) _ 0 (lev u) 1 (by norm_num) (by omega) (by simpa using h)
    simpa using this
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  have h := potS_single p D 2 (C u / 4) (by omega)
  have := key_arith (C u) _ 0 2 2 (by norm_num) (by omega) (by simpa using h)
  simpa using this

theorem potX_route {p : ℕ → V} (hp : IsLayered G lev D p) (v : V) (hv : p (lev v) = v)
    (C : V → ℕ) (u : V) :
    C u + (if u = v then (2 ^ (D - lev v) - 1) * C v else 0)
      ≤ pot p D (route lev p true C u) + 3 := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := pot_single_ge p D (lev u) hle (C u)
    rw [h1] at h
    have hpow : 1 ≤ 2 ^ (D - lev u) := Nat.one_le_two_pow
    have hcu : C u ≤ C u * 2 ^ (D - lev u) := Nat.le_mul_of_pos_right _ hpow
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have e : C u + (2 ^ (D - lev u) - 1) * C u = C u * 2 ^ (D - lev u) := by
        rw [Nat.sub_mul, one_mul, mul_comm (2 ^ (D - lev u))]; omega
      omega
    · simp only [huv, ↓reduceIte]; omega
  have huv : u ≠ v := by rintro rfl; exact h1 hv
  simp only [h1, huv, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have h := pot_single_ge p D (lev u) hle (C u / 2)
    have := key_arith (C u) _ 0 (D - lev u) 1 (by norm_num) (by omega) (by simpa using h)
    simpa using this
  simp only [h2, ↓reduceIte]
  have h := pot_single_ge p D 0 (by omega) (C u / 2)
  have := key_arith (C u) _ 0 D 1 (by norm_num) (by omega) (by simpa using h)
  simpa using this

/-- Section 3.2, root s: every vertex v satisfies (2^lev v - 1) C(v) < 3N. -/
theorem bound_s (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hns : ¬ Solves G C s) (v : V) :
    (2 ^ lev v - 1) * C v < 3 * Fintype.card V := by
  obtain ⟨p, hp, hpv⟩ := H.path v
  have hD := H.D_ge
  have hgen := H.gen_routes hp false C
  have hadj : ∀ i < D, G.Adj ((fun i => p (D - i)) (i + 1)) ((fun i => p (D - i)) i) := by
    intro i hi
    have := hp.2 (D - (i + 1)) (by omega)
    rw [show D - (i + 1) + 1 = D - i by omega] at this
    exact this
  have hinj : ∀ i ∈ range (D + 1), ∀ j ∈ range (D + 1),
      (fun i => p (D - i)) i = (fun i => p (D - i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (D - i) (by omega)
    have h2 := hp.1 (D - j) (by omega)
    simp only at h
    rw [h] at h1; omega
  have hlt : pot (fun i => p (D - i)) D (∑ u, route lev p false C u) < 2 ^ D := by
    by_contra h
    push Not at h
    apply hns
    have := solves_of_pot _ D hadj hinj _ h
    simp only [Nat.sub_zero, H.p_D hp] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  have h := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => H.potS_route hp v hpv C u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pot_sum, hC] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  omega

/-- Section 3.2, root x: every vertex v satisfies (2^(D - lev v) - 1) C(v) < 3N. -/
theorem bound_x (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hnx : ¬ Solves G C x) (v : V) :
    (2 ^ (D - lev v) - 1) * C v < 3 * Fintype.card V := by
  obtain ⟨p, hp, hpv⟩ := H.path v
  have hD := H.D_ge
  have hgen := H.gen_routes hp true C
  have hadj : ∀ i < D, G.Adj (p (i + 1)) (p i) := fun i hi => (hp.2 i hi).symm
  have hinj : ∀ i ∈ range (D + 1), ∀ j ∈ range (D + 1), p i = p j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 i (by omega)
    have h2 := hp.1 j (by omega)
    rw [h] at h1; omega
  have hlt : pot p D (∑ u, route lev p true C u) < 2 ^ D := by
    by_contra h
    push Not at h
    apply hnx
    have := solves_of_pot p D hadj hinj _ h
    rw [H.p_zero hp] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  have h := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => H.potX_route hp v hpv C u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pot_sum, hC] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  omega

theorem sum_erase_lt (C : V → ℕ) (a : V) (hb : ∀ v, v ≠ a → C v < 3 * Fintype.card V) :
    ∑ v ∈ Finset.univ.erase a, C v < 3 * Fintype.card V ^ 2 := by
  have hN := H.card_pos
  have h1 : ∑ v ∈ Finset.univ.erase a, C v ≤ ∑ v ∈ Finset.univ.erase a, 3 * Fintype.card V :=
    Finset.sum_le_sum fun v hv => (hb v (Finset.ne_of_mem_erase hv)).le
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    smul_eq_mul] at h1
  have h2 : (Fintype.card V - 1) * (3 * Fintype.card V) < 3 * Fintype.card V ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]; nlinarith
  omega

/-- Section 3.2 for the root s: an unsolvable distribution of 2^D pebbles has fewer than
3N^2 pebbles off x, and all of them on levels at most L-2. -/
theorem reduce_s (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hns : ¬ Solves G C s) :
    (∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2) ∧
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) := by
  have hb := H.bound_s C hC hns
  have h3N := H.three_N_lt
  have hlev1 : ∀ v, v ≠ x → 1 ≤ 2 ^ lev v - 1 := by
    intro v hv
    have : lev v ≠ 0 := fun h => hv (H.eq_x v h)
    have : 2 ≤ 2 ^ lev v := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ lev v := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨H.sum_erase_lt C x fun v hv => ?_, fun v hv hpos => ?_⟩
  · have := hb v
    have h1 : C v ≤ (2 ^ lev v - 1) * C v := Nat.le_mul_of_pos_left _ (hlev1 v hv)
    omega
  · have := hb v
    have h1 : 2 ^ lev v - 1 ≤ (2 ^ lev v - 1) * C v := Nat.le_mul_of_pos_right _ hpos
    have h2 : 2 ^ lev v < 2 ^ (L - 1) := by omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have := H.two_le_L
    omega

/-- Section 3.2 for the root x: 2^D pebbles always reach x. -/
theorem solves_x (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) : Solves G C x := by
  by_contra hnx
  have hb := H.bound_x C hC hnx
  have h3N := H.three_N_lt
  have hD := H.D_ge
  have hL2 := H.two_le_L
  have hLD := H.twoL_le_D
  have hcv : ∀ v, v ≠ s → C v < 3 * Fintype.card V := by
    intro v hv
    have hlt : lev v < D := lt_of_le_of_ne (H.lev_le v) fun h => hv (H.eq_s v h)
    have : 2 ≤ 2 ^ (D - lev v) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (D - lev v) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hb v
    have h1 : C v ≤ (2 ^ (D - lev v) - 1) * C v := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlev : ∀ v, v ≠ s → 0 < C v → L ≤ lev v ∧ lev v < D := by
    intro v hv hpos
    have hlt : lev v < D := lt_of_le_of_ne (H.lev_le v) fun h => hv (H.eq_s v h)
    have := hb v
    have h1 : 2 ^ (D - lev v) - 1 ≤ (2 ^ (D - lev v) - 1) * C v :=
      Nat.le_mul_of_pos_right _ hpos
    have h2 : 2 ^ (D - lev v) < 2 ^ (L - 1) := by omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  set N := Fintype.card V with hNdef
  set S := Finset.univ.erase s with hS
  set M := ∑ v ∈ S, C v with hMdef
  have hM : M < 3 * N ^ 2 := H.sum_erase_lt C s hcv
  have hM2 : M ≤ 2 ^ (L - 1) := by
    have hcb : 3 * N ^ 2 < 2 ^ (L - 1) := H.card_bound
    omega
  set F := 2 ^ (D - L + 1) with hF
  have hFL : F * 2 ^ (L - 1) = 2 ^ D := by
    rw [hF, ← pow_add]; congr 1; omega
  -- a layered walk through hub, read backwards from s
  have hwalk : ∀ p : ℕ → V, IsLayered G lev D p →
      ∀ j < D - L + 1, G.Adj ((fun j => p (D - j)) j) ((fun j => p (D - j)) (j + 1)) := by
    intro p hp j hj
    have := hp.2 (D - (j + 1)) (by omega)
    rw [show D - (j + 1) + 1 = D - j by omega] at this
    exact this.symm
  -- one supply per pebble off s
  have hsup : ∀ v ∈ S, Gen G (C v • (Pi.single s (F - 2 ^ (D - lev v)) + Pi.single v 1))
      (C v • Pi.single hub 1) := by
    intro v hv
    by_cases h0 : C v = 0
    · rw [h0, zero_smul, zero_smul]; exact Gen.refl _
    obtain ⟨hL1, hL2⟩ := hlev v (Finset.ne_of_mem_erase hv) (Nat.pos_of_ne_zero h0)
    obtain ⟨p, hp, hpv, hph⟩ := H.hub_path v hL1 hL2
    have := Gen.path_with (G := G) (fun j => p (D - j)) (D - L + 1) (D - lev v) (by omega)
      (hwalk p hp)
    simp only [Nat.sub_zero, H.p_D hp, show D - (D - lev v) = lev v by omega, hpv,
      show D - (D - L + 1) = L - 1 by omega, hph] at this
    exact this.nsmul _
  have g1 := Gen.sum S _ _ hsup
  simp only [smul_add, nsmul_single, mul_one, Finset.sum_add_distrib, sum_single_const] at g1
  -- the remaining supplies use s only
  obtain ⟨ph, hph, hphh⟩ := H.path hub
  rw [H.hub_lev] at hphh
  have g2 := Gen.path (G := G) (fun j => ph (D - j)) (D - L + 1) (hwalk ph hph) (2 ^ (L - 1) - M)
  simp only [Nat.sub_zero, H.p_D hph, show D - (D - L + 1) = L - 1 by omega, hphh] at g2
  rw [← hF] at g2
  -- from hub down to x
  have g3 := Gen.path (G := G) (fun j => ph (L - 1 - j)) (L - 1) (fun j hj => by
      have := hph.2 (L - 1 - (j + 1)) (by omega)
      rw [show L - 1 - (j + 1) + 1 = L - 1 - j by omega] at this
      exact this.symm) 1
  simp only [Nat.sub_zero, hphh, Nat.sub_self, H.p_zero hph, mul_one] at g3
  have g12 := g1.add g2
  rw [add_assoc, ← single_add', Nat.add_sub_cancel' hM2] at g12
  have hfin := g12.trans g3
  -- the distribution used is below C
  have hsplit : Pi.single s (C s) + ∑ v ∈ S, Pi.single v (C v) = C := by
    have := Finset.add_sum_erase Finset.univ (fun v => (Pi.single v (C v) : V → ℕ))
      (Finset.mem_univ s)
    rw [hS, this, Finset.univ_sum_single]
  have hCs : C s + M = 2 ^ D := by
    rw [hMdef, hS, Finset.add_sum_erase _ _ (Finset.mem_univ s), hC]
  have hT1 : ∑ v ∈ S, C v * (F - 2 ^ (D - lev v)) + M ≤ M * F := by
    rw [hMdef, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : 1 ≤ 2 ^ (D - lev v) := Nat.one_le_two_pow
    have h2 : 1 ≤ F := Nat.one_le_two_pow
    have h3 : F - 2 ^ (D - lev v) + 1 ≤ F := by omega
    calc C v * (F - 2 ^ (D - lev v)) + C v = C v * (F - 2 ^ (D - lev v) + 1) := by ring
      _ ≤ C v * F := Nat.mul_le_mul_left _ h3
  have hT2 : M * F + F * (2 ^ (L - 1) - M) = 2 ^ D := by
    rw [mul_comm M F, ← mul_add, Nat.add_sub_cancel' hM2, hFL]
  have hle : Pi.single s (∑ v ∈ S, C v * (F - 2 ^ (D - lev v)))
      + (∑ v ∈ S, Pi.single v (C v) + Pi.single s (F * (2 ^ (L - 1) - M))) ≤ C := by
    intro u
    have hu := congrFun hsplit u
    simp only [Pi.add_apply] at hu ⊢
    by_cases h : u = s
    · subst h; simp only [Pi.single_eq_same] at hu ⊢; omega
    · simp only [Pi.single_eq_of_ne h] at hu ⊢; omega
  exact hnx ((gen_single_iff_solves _ _).mp (hfin.mono_left hle))

/-! ## Lower bound -/

end Hyp

/-- Weighted count with weight 2^lev. -/
def wsum (lev : V → ℕ) (B : V → ℕ) : ℕ := ∑ v, B v * 2 ^ lev v

theorem wsum_add (lev : V → ℕ) (A B : V → ℕ) : wsum lev (A + B) = wsum lev A + wsum lev B := by
  simp [wsum, add_mul, Finset.sum_add_distrib]

theorem wsum_single (lev : V → ℕ) (a : V) (c : ℕ) : wsum lev (Pi.single a c) = c * 2 ^ lev a := by
  unfold wsum
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem step_wsum (hadj : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) {A B : V → ℕ}
    (h : Step G A B) : wsum lev B ≤ wsum lev A := by
  obtain ⟨v, w, hv, hvw, rfl⟩ := h
  have hne : v ≠ w := hvw.ne
  have e : (fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u)
      + Pi.single v 2 = A + Pi.single w 1 := by
    funext u
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases h1 : u = w
    · subst h1; simp [Ne.symm hne]
    · by_cases h2 : u = v
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
  have := congrArg (wsum lev) e
  rw [wsum_add, wsum_add, wsum_single, wsum_single] at this
  have hl := hadj v w hvw
  have h2 : 2 ^ lev w ≤ 2 * 2 ^ lev v := by
    calc 2 ^ lev w ≤ 2 ^ (lev v + 1) := Nat.pow_le_pow_right (by norm_num) hl
      _ = 2 * 2 ^ lev v := by ring
  omega

theorem reach_wsum (hadj : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) {A B : V → ℕ}
    (h : Reach G A B) : wsum lev B ≤ wsum lev A := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (step_wsum hadj hs) ih

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

/-- Fewer than 2^D pebbles on x never reach s. -/
theorem not_solves_lt (n : ℕ) (hn : n < 2 ^ D) : ¬ Solves G (Pi.single x n) s := by
  rintro ⟨B, hR, hB⟩
  have h1 := reach_wsum H.adj_lev hR
  rw [wsum_single, H.lev_x, pow_zero, mul_one] at h1
  have h2 : B s * 2 ^ lev s ≤ wsum lev B :=
    Finset.single_le_sum (f := fun v => B v * 2 ^ lev v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
  rw [H.lev_s] at h2
  have h3 : 2 ^ D ≤ B s * 2 ^ D := Nat.le_mul_of_pos_left _ hB
  omega

/-- Every root, given the statement of Sections 4-6 for the root s. -/
theorem solves_all
    (hS : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → Solves G C s)
    (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (t : V) : Solves G C t := by
  rcases Nat.eq_zero_or_pos (lev t) with h0 | hpos
  · rw [H.eq_x t h0]; exact H.solves_x C hC
  by_cases hD : lev t = D
  · rw [H.eq_s t hD]
    by_contra hns
    obtain ⟨h1, h2⟩ := H.reduce_s C hC hns
    exact hns (hS C hC h1 h2)
  · exact H.solves_mid C hC t hpos (by have := H.lev_le t; omega)

end Hyp

end Peb3
