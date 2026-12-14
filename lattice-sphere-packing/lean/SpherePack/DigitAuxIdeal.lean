import SpherePack.DigitAuxDiv

/-!
# The ideal 𝔧 and the trivial quotient ψ (§2.3 of the proof with explicit constants)
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable {p k : ℕ} [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

/-- the hypotheses on the level Z and the selected indices U -/
structure IHyp (p k s Z : ℕ) (U : Finset ℕ) : Prop where
  hs : 1 ≤ s
  hsP : (p ^ s - 1) ∣ (p ^ k - 1)
  hU : U ⊆ Icc 1 (p ^ k - 1)
  hZ : ∀ u ∈ U, dsum p k u ≤ Z
  hZd : ∀ u ∈ U, (p - 1) ∣ (Z - dsum p k u)
  hUmod : ∀ u ∈ U, ∀ u' ∈ U, ((p ^ s - 1 : ℕ) : ℤ) ∣ (u : ℤ) - u'
  hk : ∀ u ∈ U, (Z - dsum p k u) / (p - 1) + s ≤ k

variable (p k)

/-- e_u = z - r_u -/
def eU (Z u : ℕ) : ℕ := (Z - dsum p k u) / (p - 1)

/-- h_v = max(0, ⌈z + s - r_v⌉) -/
def hv (s Z v : ℕ) : ℕ := (Z + s * (p - 1) - dsum p k v + (p - 2)) / (p - 1)

def G1 (s Z : ℕ) : Set (GA p k) :=
  {x | ∃ v ∈ Icc 1 (p ^ k - 1), x = (p : Rg p k) ^ hv p k s Z v • E p k v}

def G2 (Z : ℕ) (U : Finset ℕ) : Set (GA p k) :=
  {x | ∃ u ∈ U, ∃ w ∈ Icc 1 (p ^ k - 1), x = (p : Rg p k) ^ eU p k Z u • (E p k u * E p k w)}

def G3 (Z : ℕ) (U : Finset ℕ) : Set (GA p k) :=
  {x | ∃ u ∈ U, x = (p : Rg p k) ^ eU p k Z u • E p k u}

/-- the ideal 𝔧 (as an R-submodule) -/
def Nj (s Z : ℕ) (U : Finset ℕ) : Submodule (Rg p k) (GA p k) :=
  Submodule.span (Rg p k) (G1 p k s Z ∪ G2 p k Z U ∪ G3 p k Z U)

/-- the part of 𝔧 killed by ψ -/
def N0 (s Z : ℕ) (U : Finset ℕ) : Submodule (Rg p k) (GA p k) :=
  Submodule.span (Rg p k) (G1 p k s Z ∪ G2 p k Z U)

/-- ψ_v -/
def psiV (Z : ℕ) (s v : ℕ) (x : GA p k) : Fin k → ZMod (p ^ s) := Dv (eU p k Z v) s (phi p k v x)

variable {p k}

lemma p_pos' : 0 < p - 1 := by have := hp.out.one_lt; omega

lemma eU_mul {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (u : ℕ) (hu : u ∈ U) :
    eU p k Z u * (p - 1) = Z - dsum p k u := Nat.div_mul_cancel (H.hZd u hu)

lemma ceil_mul (a d : ℕ) (hd : 0 < d) : a ≤ (a + (d - 1)) / d * d := by
  have := Nat.lt_div_mul_add (a := a + (d - 1)) hd
  omega

lemma hv_ge {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv' : v ∈ U) :
    eU p k Z v + s ≤ hv p k s Z v := by
  unfold hv
  rw [Nat.le_div_iff_mul_le p_pos']
  have h1 := eU_mul H v hv'
  have h2 := H.hZ v hv'
  have h3 : (eU p k Z v + s) * (p - 1) = eU p k Z v * (p - 1) + s * (p - 1) := by ring
  omega

lemma hv_mono (s Z v v' w N : ℕ) (hN : N * (p - 1) + dsum p k v' = dsum p k w + dsum p k v) :
    hv p k s Z v' ≤ hv p k s Z v + N := by
  have hd := p_pos' (p := p)
  have hp2 : p - 2 = (p - 1) - 1 := by omega
  unfold hv
  rw [hp2]
  set d := p - 1
  set A := Z + s * d - dsum p k v
  set A' := Z + s * d - dsum p k v'
  have h1 := ceil_mul A d hd
  set q := (A + (d - 1)) / d
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  have h2 : A' ≤ q * d + N * d := by omega
  rw [mul_add, mul_comm d q, mul_comm d N]
  omega

lemma E_mem_icc (u : ℕ) (hu : u ∈ Icc 1 (p ^ k - 1)) : 1 ≤ u := (Finset.mem_Icc.1 hu).1

/-- multiplication by E_w maps 𝔧 into N0 -/
lemma E_mul_mem {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (w : ℕ) (hw : w ∈ Icc 1 (p ^ k - 1))
    (x : GA p k) (hx : x ∈ Nj p k s Z U) : E p k w * x ∈ N0 p k s Z U := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (hg | hg) | hg
    · obtain ⟨v, hv1, rfl⟩ := hg
      obtain ⟨N, hN, hdvd⟩ := Jc_val (p := p) (k := k) w v hw hv1
      obtain ⟨r, hr⟩ := hdvd
      set v' := vr (p := p) (k := k) (w + v)
      have hle := hv_mono (p := p) (k := k) s Z v v' w N hN
      rw [mul_smul_comm, E_mul w v (E_mem_icc w hw) (E_mem_icc v hv1), smul_smul, hr]
      obtain ⟨t, ht⟩ : ∃ t, hv p k s Z v + N = t + hv p k s Z v' :=
        ⟨_, (Nat.sub_add_cancel hle).symm⟩
      have e : (p : Rg p k) ^ hv p k s Z v * ((p : Rg p k) ^ N * r) =
          ((p : Rg p k) ^ t * r) * (p : Rg p k) ^ hv p k s Z v' := by
        rw [← mul_assoc, ← pow_add, ht, pow_add]; ring
      rw [e, ← smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨v', vr_mem _, rfl⟩))
    · obtain ⟨u, hu, w', hw', rfl⟩ := hg
      rw [mul_smul_comm, mul_left_comm, E_mul w w' (E_mem_icc w hw) (E_mem_icc w' hw'), mul_smul_comm,
        smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨u, hu, _, vr_mem _, rfl⟩))
    · obtain ⟨u, hu, rfl⟩ := hg
      rw [mul_smul_comm, mul_comm]
      exact Submodule.subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

lemma N0_le (s Z : ℕ) (U : Finset ℕ) : N0 p k s Z U ≤ Nj p k s Z U :=
  Submodule.span_mono (fun x hx => Or.inl hx)

lemma one_eq_dl0 : (1 : GA p k) = dl 0 := rfl

lemma aug_dl (a : Fq p k) : aug (dl a : GA p k) = 1 := by
  unfold aug dl; simp only [cf_single]; rw [Finset.sum_ite_eq]; simp

/-- translation invariance of 𝔧 -/
lemma dl_mul_mem {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (a : Fq p k)
    (x : GA p k) (hx : x ∈ Nj p k s Z U) : dl a * x ∈ Nj p k s Z U := by
  have haug : aug (dl a - dl 0 : GA p k) = 0 := by
    have h1 := aug_dl (p := p) (k := k) a
    have h2 := aug_dl (p := p) (k := k) 0
    unfold aug at h1 h2 ⊢
    simp only [cf_sub, Finset.sum_sub_distrib]
    rw [h1, h2, sub_self]
  have hexp := expand (dl a - dl 0 : GA p k) haug
  have : dl a = 1 + ∑ v ∈ Icc 1 (p ^ k - 1), phi p k v (dl a - dl 0) • E p k v := by
    rw [hexp, one_eq_dl0]; ring
  rw [this, add_mul, one_mul, Finset.sum_mul]
  refine Submodule.add_mem _ hx (Submodule.sum_mem _ (fun v hv => ?_))
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (N0_le s Z U (E_mul_mem H v hv x hx))

lemma sig_mul_smul (c : (Fq p k)ˣ) (r : Rg p k) (x : GA p k) : sig c (r • x) = r • sig c x :=
  sig_smul c r x

/-- invariance of 𝔧 under the multiplicative action -/
lemma sig_mem {s Z : ℕ} {U : Finset ℕ} (c : (Fq p k)ˣ) (x : GA p k) (hx : x ∈ Nj p k s Z U) :
    sig c x ∈ Nj p k s Z U := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (hg | hg) | hg
    · obtain ⟨v, hv1, rfl⟩ := hg
      rw [sig_smul, sig_E, smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨v, hv1, rfl⟩)))
    · obtain ⟨u, hu, w, hw, rfl⟩ := hg
      rw [sig_smul, map_mul, sig_E, sig_E, smul_mul_smul_comm, smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨u, hu, w, hw, rfl⟩)))
    · obtain ⟨u, hu, rfl⟩ := hg
      rw [sig_smul, sig_E, smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨u, hu, rfl⟩))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [sig_smul]; exact Submodule.smul_mem _ _ hx

lemma phi_E_self (v : ℕ) : phi p k v (E p k v) = 1 := by
  rw [phi_E, if_pos (by rw [sub_self]; exact dvd_zero _)]

lemma phi_E_ne (u v : ℕ) (hu : u ∈ Icc 1 (p ^ k - 1)) (hv : v ∈ Icc 1 (p ^ k - 1)) (h : u ≠ v) :
    phi p k v (E p k u) = 0 := by
  rw [phi_E, if_neg]
  intro hd
  exact h (eq_of_dvd_Icc u v hu hv (by rw [← dvd_neg, neg_sub]; exact hd))

/-- the coordinates of N0 at v ∈ U are divisible by p^{e_v + s} -/
lemma N0_dvd {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv1 : v ∈ U) (x : GA p k)
    (hx : x ∈ N0 p k s Z U) : (p : Rg p k) ^ (eU p k Z v + s) ∣ phi p k v x := by
  have hvI := H.hU hv1
  induction hx using Submodule.span_induction with
  | mem g hg =>
    rcases hg with hg | hg
    · obtain ⟨v', hv', rfl⟩ := hg
      rw [phi_smul]
      by_cases h : v' = v
      · subst h; rw [phi_E_self, mul_one]; exact pow_dvd_pow _ (hv_ge H v' hv1)
      · rw [phi_E_ne v' v hv' hvI h, mul_zero]; exact dvd_zero _
    · obtain ⟨u, hu, w, hw, rfl⟩ := hg
      rw [phi_smul, E_mul u w (E_mem_icc u (H.hU hu)) (E_mem_icc w hw), phi_smul]
      by_cases h : vr (p := p) (k := k) (u + w) = v
      · rw [h, phi_E_self, mul_one]
        obtain ⟨N, hN, hdvd⟩ := Jc_val (p := p) (k := k) u w (H.hU hu) hw
        rw [h] at hN
        -- w ≡ 0 mod p^s - 1
        have hwd : (p ^ s - 1) ∣ w := by
          have h1 := vr_dvd (p := p) (k := k) (u + w) (by have := E_mem_icc u (H.hU hu); omega)
          rw [h] at h1
          have h2 := H.hUmod u hu v hv1
          have h3 : ((p ^ s - 1 : ℕ) : ℤ) ∣ ((p ^ k - 1 : ℕ) : ℤ) := by exact_mod_cast H.hsP
          have h4 : ((p ^ s - 1 : ℕ) : ℤ) ∣ (w : ℤ) := by
            have e : (w : ℤ) = -((v : ℤ) - ((u + w : ℕ) : ℤ)) - ((u : ℤ) - v) := by push_cast; ring
            rw [e]; exact dvd_sub (dvd_neg.2 (dvd_trans h3 h1)) h2
          exact_mod_cast h4
        have hsw := dsum_ge_of_dvd (p := p) (k := k) s H.hs w hw hwd
        have he1 := eU_mul H u hu
        have he2 := eU_mul H v hv1
        have hZu := H.hZ u hu
        have hZv := H.hZ v hv1
        have hmul : (eU p k Z v + s) * (p - 1) ≤ (eU p k Z u + N) * (p - 1) := by
          rw [add_mul, add_mul]; omega
        have hle := Nat.le_of_mul_le_mul_right hmul p_pos'
        obtain ⟨t, ht⟩ : ∃ t, eU p k Z u + N = t + (eU p k Z v + s) :=
          ⟨_, (Nat.sub_add_cancel hle).symm⟩
        obtain ⟨r, hr⟩ := hdvd
        rw [hr]
        exact ⟨(p : Rg p k) ^ t * r, by rw [← mul_assoc, ← pow_add, ht, pow_add]; ring⟩
      · rw [phi_E_ne _ v (vr_mem _) hvI h, mul_zero, mul_zero]; exact dvd_zero _
  | zero => rw [phi_zero]; exact dvd_zero _
  | add x y _ _ hx hy => rw [phi_add]; exact dvd_add hx hy
  | smul r x _ hx => rw [phi_smul]; exact Dvd.dvd.mul_left hx r

end DigitAux
end SpherePack
