import SpherePack.DigitAuxDsum

/-!
# Dividing coordinates by p^e and reducing mod p^s
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable {p k : ℕ} [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

lemma zmod_dvd_iff (j : ℕ) (hj : j ≤ k) (c : ZMod (p ^ k)) :
    (p : ZMod (p ^ k)) ^ j ∣ c ↔ p ^ j ∣ c.val := by
  constructor
  · rintro ⟨d, rfl⟩
    have e : (p : ZMod (p ^ k)) ^ j * d = ((p ^ j * d.val : ℕ) : ZMod (p ^ k)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (pow_dvd_pow p hj)).2 (dvd_mul_right _ _)
  · rintro ⟨t, ht⟩
    refine ⟨(t : ZMod (p ^ k)), ?_⟩
    rw [← ZMod.natCast_zmod_val c, ht]; push_cast; ring

lemma natCast_mod_of_dvd {d M : ℕ} (h : d ∣ M) (x : ℕ) : ((x % M : ℕ) : ZMod d) = (x : ZMod d) := by
  conv_rhs => rw [← Nat.mod_add_div x M]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff M d).2 h, zero_mul, add_zero]

/-- divide all coordinates by p^e and reduce mod p^s -/
def Dv (e s : ℕ) (y : Rg p k) : Fin k → ZMod (p ^ s) :=
  fun i => (((coordR p k y i).val / p ^ e : ℕ) : ZMod (p ^ s))

/-- reduction of the coordinates mod p^s -/
def rhoS (s : ℕ) (r : Rg p k) : Fin k → ZMod (p ^ s) := fun i => ((coordR p k r i).val : ZMod (p ^ s))

lemma val_div_aux (e s : ℕ) (hes : e + s ≤ k) (a : ℕ) :
    ((((p ^ e * a) % p ^ k) / p ^ e : ℕ) : ZMod (p ^ s)) = (a : ZMod (p ^ s)) := by
  have hk : p ^ k = p ^ e * p ^ (k - e) := by rw [← pow_add]; congr 1; omega
  rw [hk, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos e)]
  exact natCast_mod_of_dvd (pow_dvd_pow p (by omega)) a

lemma Dv_add (e s : ℕ) (hes : e + s ≤ k) (y y' : Rg p k) (hy : (p : Rg p k) ^ e ∣ y)
    (hy' : (p : Rg p k) ^ e ∣ y') : Dv e s (y + y') = Dv e s y + Dv e s y' := by
  funext i
  rw [dvd_iff_coord] at hy hy'
  have h1 := (zmod_dvd_iff e (by omega) _).1 (hy i)
  have h2 := (zmod_dvd_iff e (by omega) _).1 (hy' i)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  simp only [Dv, Pi.add_apply, coordR_add]
  rw [ZMod.val_add, ha, hb, ← mul_add, val_div_aux e s hes,
    Nat.mul_div_cancel_left _ (pow_pos hp.out.pos e), Nat.mul_div_cancel_left _ (pow_pos hp.out.pos e)]
  push_cast; ring

lemma Dv_pow_mul (e s : ℕ) (hes : e + s ≤ k) (r : Rg p k) :
    Dv e s ((p : Rg p k) ^ e * r) = rhoS s r := by
  funext i
  simp only [Dv, rhoS]
  have : (p : Rg p k) ^ e = ((p ^ e : ℕ) : Rg p k) := by push_cast; ring
  rw [this, coordR_natCast_mul]
  have e2 : ((p ^ e : ℕ) : ZMod (p ^ k)) * coordR p k r i =
      ((p ^ e * (coordR p k r i).val : ℕ) : ZMod (p ^ k)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e2, ZMod.val_natCast, val_div_aux e s hes]

lemma Dv_eq_zero_iff (e s : ℕ) (hes : e + s ≤ k) (y : Rg p k) (hy : (p : Rg p k) ^ e ∣ y) :
    Dv e s y = 0 ↔ (p : Rg p k) ^ (e + s) ∣ y := by
  rw [dvd_iff_coord] at hy ⊢
  constructor
  · intro h i
    have h1 := (zmod_dvd_iff e (by omega) _).1 (hy i)
    obtain ⟨a, ha⟩ := h1
    have h2 := congrFun h i
    simp only [Dv, Pi.zero_apply] at h2
    rw [ha, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos e), ZMod.natCast_eq_zero_iff] at h2
    rw [zmod_dvd_iff _ hes, ha, pow_add]
    exact Nat.mul_dvd_mul_left _ h2
  · intro h
    funext i
    have h1 := (zmod_dvd_iff _ hes _).1 (h i)
    have h0 := (zmod_dvd_iff e (by omega) _).1 (hy i)
    obtain ⟨a, ha⟩ := h0
    simp only [Dv, Pi.zero_apply]
    rw [ha, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos e), ZMod.natCast_eq_zero_iff]
    rw [ha, pow_add] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos e) h1

lemma Dv_zero_of_dvd (e s : ℕ) (hes : e + s ≤ k) (y : Rg p k) (hy : (p : Rg p k) ^ (e + s) ∣ y) :
    Dv e s y = 0 :=
  (Dv_eq_zero_iff e s hes y (dvd_trans (pow_dvd_pow _ (by omega)) hy)).2 hy

lemma rhoS_surj (s : ℕ) (hs : s ≤ k) (t : Fin k → ZMod (p ^ s)) : ∃ r : Rg p k, rhoS s r = t := by
  refine ⟨(bR p k).equivFun.symm (fun i => ((t i).val : ZMod (p ^ k))), ?_⟩
  funext i
  have hc : coordR p k ((bR p k).equivFun.symm (fun i => ((t i).val : ZMod (p ^ k)))) i =
      ((t i).val : ZMod (p ^ k)) := by
    show (bR p k).repr _ i = _
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [rhoS]
  rw [hc, ZMod.val_natCast, natCast_mod_of_dvd (pow_dvd_pow p hs), ZMod.natCast_zmod_val]

end DigitAux
end SpherePack
