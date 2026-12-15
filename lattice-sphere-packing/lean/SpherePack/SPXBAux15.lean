import SpherePack.SPXBAux14

/-!
# Choice of the digit data and of the number of groups (proof of Proposition 6.1)
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

/-- the constants of `Digit.digit_quotient` -/
def pD : ℕ := Classical.choose digit_quotient
def kD : ℕ := Classical.choose (Classical.choose_spec digit_quotient)
def cD : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec digit_quotient))
def CD : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec digit_quotient)))

/-- the conclusion of `digit_quotient` for given data -/
def DQP (p k s : ℕ) [Fact p.Prime] (m : ℕ) (J : AddSubgroup (Fin k → Fld p k → ℤ))
    (ψ : (Fin k → Fld p k → ℤ) → (Fin m → Fin k → ZMod (p ^ s))) : Prop :=
      cD * (p : ℝ) ^ (k - s) * √(Real.log k / k) ≤ m ∧
      J ≤ Bk p k ∧ (∀ f ∈ Bk p k, (p ^ k : ℤ) • f ∈ J) ∧
      (∀ f ∈ Bk p k, ψ ((p ^ k : ℤ) • f) = 0) ∧
      ((J.relIndex (Bk p k) : ℕ) : ℝ) ≤ (p : ℝ) ^ (CD * k * ((p : ℝ) ^ k - 1)) ∧
      (∀ f ∈ J, ∀ g ∈ J, ψ (f + g) = ψ f + ψ g) ∧
      (∀ y, ∃ f ∈ J, ψ f = y) ∧
      (∀ a f, f ∈ J → transl p k a f ∈ J ∧ ψ (transl p k a f) = ψ f) ∧
      (∀ c' f, f ∈ J → mulPerm p k c' f ∈ J) ∧
      (∀ (G : Finset (Fin m)) c' f, f ∈ J → (∀ g ∈ G, ψ f g = 0) →
        ∀ g ∈ G, ψ (mulPerm p k c' f) g = 0)

lemma dq_all : 0 < cD ∧ ∀ (p : ℕ) [Fact p.Prime], pD ≤ p →
    ∀ k : ℕ, kD ≤ k → ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ Real.log k / 10 → s ∣ k →
    ∃ (m : ℕ) (J : AddSubgroup (Fin k → Fld p k → ℤ))
      (ψ : (Fin k → Fld p k → ℤ) → (Fin m → Fin k → ZMod (p ^ s))), DQP p k s m J ψ :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec digit_quotient)))

lemma cD_pos : 0 < cD := dq_all.1

variable {p k : ℕ} [Fact p.Prime]

/-- the hypotheses of `digit_quotient` -/
def DOK (p k s : ℕ) : Prop := pD ≤ p ∧ kD ≤ k ∧ 2 ≤ s ∧ (s : ℝ) ≤ Real.log k / 10 ∧ s ∣ k

lemma dq_ex {s : ℕ} (h : DOK p k s) : ∃ (m : ℕ) (J : AddSubgroup (Fin k → Fld p k → ℤ))
      (ψ : (Fin k → Fld p k → ℤ) → (Fin m → Fin k → ZMod (p ^ s))), DQP p k s m J ψ :=
  dq_all.2 p h.1 k h.2.1 s h.2.2.1 h.2.2.2.1 h.2.2.2.2

def dm {s : ℕ} (h : DOK p k s) : ℕ := Classical.choose (dq_ex h)
def dJ {s : ℕ} (h : DOK p k s) : AddSubgroup (Fin k → Fld p k → ℤ) :=
  Classical.choose (Classical.choose_spec (dq_ex h))
def dψ {s : ℕ} (h : DOK p k s) : (Fin k → Fld p k → ℤ) → (Fin (dm h) → Fin k → ZMod (p ^ s)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (dq_ex h)))
lemma dP {s : ℕ} (h : DOK p k s) : DQP p k s (dm h) (dJ h) (dψ h) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (dq_ex h)))

/-- the chosen digit data -/
def datOf {s : ℕ} (h : DOK p k s) : DQ p k s where
  m := dm h
  J := dJ h
  ψ := dψ h
  JB := (dP h).2.1
  pJ := (dP h).2.2.1
  pψ := (dP h).2.2.2.1
  add := (dP h).2.2.2.2.2.1
  surj := (dP h).2.2.2.2.2.2.1
  tr := (dP h).2.2.2.2.2.2.2.1
  mul := (dP h).2.2.2.2.2.2.2.2.1
  ker := (dP h).2.2.2.2.2.2.2.2.2

lemma datOf_m {s : ℕ} (h : DOK p k s) :
    cD * (p : ℝ) ^ (k - s) * √(Real.log k / k) ≤ (datOf h).m := (dP h).1

lemma datOf_rel {s : ℕ} (h : DOK p k s) :
    (((datOf h).J.relIndex (Bk p k) : ℕ) : ℝ) ≤ (p : ℝ) ^ (CD * k * ((p : ℝ) ^ k - 1)) :=
  (dP h).2.2.2.2.1

lemma DOK_logk {s : ℕ} (h : DOK p k s) : 20 ≤ Real.log k := by
  have h1 : (2 : ℝ) ≤ s := by exact_mod_cast h.2.2.1
  linarith [h.2.2.2.1]

lemma DOK_k {s : ℕ} (h : DOK p k s) : 1 < k := by
  by_contra hk
  push_neg at hk
  have hl := DOK_logk h
  interval_cases k <;> simp at hl <;> linarith

lemma DOK_sk {s : ℕ} (h : DOK p k s) : s ≤ k := by
  have h1 := h.2.2.2.1
  have hk : (0 : ℝ) < k := by exact_mod_cast (lt_trans zero_lt_one (DOK_k h))
  have h2 := Real.log_le_sub_one_of_pos hk
  have : (s : ℝ) ≤ k := by linarith
  exact_mod_cast this

lemma DOK_m {s : ℕ} (h : DOK p k s) : 0 < (datOf h).m := by
  have h1 := datOf_m h
  have hk : (1 : ℝ) < k := by exact_mod_cast DOK_k h
  have hlk : 0 < Real.log k := Real.log_pos hk
  have hpos : 0 < cD * (p : ℝ) ^ (k - s) * √(Real.log k / k) :=
    mul_pos (mul_pos cD_pos (pow_pos SPAux.p_pos' _))
      (Real.sqrt_pos.2 (div_pos hlk (by linarith)))
  have : (0 : ℝ) < (datOf h).m := lt_of_lt_of_le hpos h1
  exact_mod_cast this

/-- the number of groups `⌈⌈v/k⌉/m⌉` -/
def ngr (v k m : ℕ) : ℕ := ((v + k - 1) / k + m - 1) / m

lemma ngr_cap (v k m : ℕ) (hm : 0 < m) : (v + k - 1) / k ≤ ngr v k m * m := by
  unfold ngr
  set a := (v + k - 1) / k
  have h1 := Nat.div_add_mod (a + m - 1) m
  have h2 := Nat.mod_lt (a + m - 1) hm
  rw [mul_comm]
  generalize m * ((a + m - 1) / m) = N at h1 ⊢
  omega

lemma ngr_le (v k m : ℕ) (hk : 0 < k) (hkv : k ∣ v) (hm : 0 < m) :
    (k : ℝ) * ngr v k m ≤ v / m + k := by
  obtain ⟨c, rfl⟩ := hkv
  have ha : (k * c + k - 1) / k = c := by
    rw [show k * c + k - 1 = (k - 1) + c * k by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; omega
      · rw [mul_comm]; omega]
    rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
  unfold ngr
  rw [ha]
  have h1 := Nat.div_mul_le_self (c + m - 1) m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (((c + m - 1) / m : ℕ) : ℝ) * m ≤ c + m := by
    have : ((c + m - 1) / m) * m ≤ c + m := le_trans h1 (by omega)
    exact_mod_cast this
  have h3 : (((c + m - 1) / m : ℕ) : ℝ) ≤ c / m + 1 := by
    rw [div_add_one hmR.ne', le_div_iff₀ hmR]; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h3 hk0
  push_cast
  calc (k : ℝ) * (((c + m - 1) / m : ℕ) : ℝ) ≤ k * (c / m + 1) := this
    _ = k * c / m + k := by ring

/-- the fitting condition -/
def Good (p k u v s : ℕ) [Fact p.Prime] : Prop :=
  ∃ h : DOK p k s, k * ngr v k (datOf h).m ≤ u ∧ k ∣ v

/-- the back-segment datum -/
def bdOf {u v s : ℕ} (h : Good p k u v s) : BD p k u v s where
  D := datOf h.1
  nG := ngr v k (datOf h.1).m
  hk := lt_trans zero_lt_one (DOK_k h.1)
  hs := DOK_sk h.1
  hm := DOK_m h.1
  hcap := ngr_cap v k _ (DOK_m h.1)
  hu := h.2.1
  hkv := h.2.2

section FibR
variable (p k : ℕ) [Fact p.Prime]

lemma fibR_smul_pk (u v : ℕ) (x : FibE p k u v) (hx : x ∈ fibR p k u v) :
    ((p : ℝ) ^ k) • x ∈ fibR p k u v := by
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.1 ℓ κ, mul_zero]
  · obtain ⟨m, hm⟩ := hx.2 y
    exact ⟨p ^ k * m, by simp [hm]⟩

lemma fibR_transl (u v : ℕ) (a : Fin k → ZMod p) (x : FibE p k u v) (hx : x ∈ fibR p k u v) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ fibR p k u v := by
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [SPAux.piLpCongrLeft_apply']
    rw [← hx.1 ℓ κ]
    exact Fintype.sum_equiv (Equiv.subRight (lin ℓ a)) _ _ (fun t => rfl)
  · rw [SPAux.piLpCongrLeft_apply']
    exact hx.2 _

end FibR

end SPXBAux
end SpherePack
