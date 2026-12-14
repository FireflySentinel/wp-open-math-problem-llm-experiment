import SpherePack.Params

/-!
# Combinatorics of the prefix decomposition (section 4.1 of the proof)

Dw c Ly b i is the dimension that one copy of Lambda_b gives to the full-length index i
(zero unless i is trivial at all primes >= b). The prefix section dimensions, the prefix
dimensions C_b and the dimensions d_S of the final space are sums of Dw; Dw is monotone in b,
and the sum of Dw n over all indices is at most U prod_j (G + p_j^k) when all g_h <= G.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace AsyAux

@[to_additive]
lemma prod_castLE {M : Type*} [CommMonoid M] {n b : ℕ} (hb : b ≤ n) (f : Fin n → M)
    (hf : ∀ j : Fin n, b ≤ j.val → f j = 1) : ∏ j, f j = ∏ j : Fin b, f (Fin.castLE hb j) := by
  have e : ∏ j : Fin b, f (Fin.castLE hb j) = ∏ j ∈ Finset.univ.map (Fin.castLEEmb hb), f j := by
    rw [Finset.prod_map]; rfl
  rw [e]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  apply hf
  by_contra h
  rw [not_le] at h
  exact hj (Finset.mem_map.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, by ext; simp⟩)

/-- the number of lines times p - 1 is at most p^k -/
lemma card_line_mul_le (p k : ℕ) [Fact p.Prime] : Fintype.card (Line p k) * (p - 1) ≤ p ^ k := by
  have hinj : Function.Injective (fun x : Line p k × (ZMod p)ˣ => (x.2 : ZMod p) • x.1.1) := by
    rintro ⟨⟨ℓ, i, hi1, hi0⟩, u⟩ ⟨⟨ℓ', i', hi1', hi0'⟩, u'⟩ h
    simp only at h
    have hii : i = i' := by
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · exfalso
        have := congr_fun h i
        simp only [Pi.smul_apply, smul_eq_mul, hi1, hi0' i hlt, mul_one, mul_zero] at this
        exact u.ne_zero this
      · exact heq
      · exfalso
        have := congr_fun h i'
        simp only [Pi.smul_apply, smul_eq_mul, hi1', hi0 i' hgt, mul_one, mul_zero] at this
        exact u'.ne_zero this.symm
    subst hii
    have huu : u = u' := by
      have := congr_fun h i
      simp only [Pi.smul_apply, smul_eq_mul, hi1, hi1', mul_one] at this
      exact Units.ext this
    subst huu
    have hℓ : ℓ = ℓ' := by
      funext m
      have := congr_fun h m
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (Units.mul_right_inj u).mp this
    subst hℓ
    rfl
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_prod, ZMod.card_units, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this

lemma u_mono (Ly : Layers) (hg : ∀ l, 1 ≤ Ly.g l) {l l' : ℕ} (h : l ≤ l') :
    Ly.u l ≤ Ly.u l' := by
  unfold Layers.u
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod_of_subset_of_one_le
  · exact Finset.Icc_subset_Icc_right h
  · intro i _ _; exact hg i

lemma one_le_u (Ly : Layers) (hU : 1 ≤ Ly.U) (hg : ∀ l, 1 ≤ Ly.g l) (l : ℕ) :
    1 ≤ Ly.u l := by
  unfold Layers.u
  have : 1 ≤ ∏ h ∈ Finset.Icc 1 l, Ly.g h := Finset.one_le_prod fun h _ => hg h
  calc 1 = 1 * 1 := rfl
    _ ≤ _ := Nat.mul_le_mul hU this

variable (c : Config)

/-- dimension of the full-length index i in one copy of Lambda_b -/
def Dw (Ly : Layers) (b : ℕ) (i : c.Comp) : ℕ :=
  if c.TrivFrom b i then
    c.adim i * Ly.u ((Finset.univ.filter (fun j : Fin c.n => j.val < b ∧ i j = none)).card)
  else 0

lemma ext_castLE (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) (j : Fin b) :
    c.ext b hb i (Fin.castLE hb j) = i j := by
  simp [Config.ext]; rfl

lemma ext_castLE_eq_none (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) (j : Fin b) :
    c.ext b hb i (Fin.castLE hb j) = none ↔ i j = none := by
  rw [ext_castLE]; exact Iff.rfl

lemma ext_of_le (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) (j : Fin c.n) (hj : b ≤ j.val) :
    c.ext b hb i j = none := by
  simp [Config.ext, not_lt.mpr hj]

lemma trivFrom_ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) : c.TrivFrom b (c.ext b hb i) :=
  fun j hj => ext_of_le c b hb i j hj

lemma restr_ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) :
    c.restr b hb (c.ext b hb i) = i := by
  funext j
  exact ext_castLE c b hb i j

lemma ext_restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) (h : c.TrivFrom b i) :
    c.ext b hb (c.restr b hb i) = i := by
  funext j
  by_cases hj : j.val < b
  · simp only [Config.ext, Config.restr, dif_pos hj]
    rfl
  · rw [ext_of_le c b hb _ j (not_lt.mp hj), h j (not_lt.mp hj)]

lemma adim_ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) :
    c.adim (c.ext b hb i) = (c.pre b hb).adim i := by
  unfold Config.adim
  rw [Finset.prod_filter, Finset.prod_filter, prod_castLE hb]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ne_eq, ext_castLE_eq_none]
    rfl
  · intro j hj
    simp [ext_of_le c b hb i j hj]

lemma card_ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) :
    (Finset.univ.filter (fun j : Fin c.n => j.val < b ∧ c.ext b hb i j = none)).card =
      ((c.pre b hb).trivSet i).card := by
  unfold Config.trivSet
  rw [Finset.card_filter, Finset.card_filter, sum_castLE hb]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [ext_castLE_eq_none]
  · intro j hj
    simp [not_lt.mpr hj]

lemma secPre_dS (Ly : Layers) (b : ℕ) (hb : b ≤ c.n) (S : Finset c.Comp) :
    (c.pre b hb).dS ((c.pre b hb).multL Ly) (c.secPre b hb S) = ∑ i ∈ S, Dw c Ly b i := by
  unfold Config.dS Config.secPre Config.multL Dw
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (c.ext b hb) (c.restr b hb) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨hi, trivFrom_ext c b hb i⟩
  · intro i hi
    obtain ⟨hiS, hit⟩ := Finset.mem_filter.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ext_restr c b hb i hit]; exact hiS
  · intro i _; exact restr_ext c b hb i
  · intro i hi; exact ext_restr c b hb i (Finset.mem_filter.mp hi).2
  · intro i _
    rw [adim_ext, card_ext]

lemma dimL_eq (Ly : Layers) (b : ℕ) (hb : b ≤ c.n) :
    (c.pre b hb).dimL Ly = ∑ i, Dw c Ly b i := by
  have h := secPre_dS c Ly b hb Finset.univ
  have e : c.secPre b hb Finset.univ = Finset.univ := by
    ext i; simp [Config.secPre]
  rw [e] at h
  unfold Config.dimL
  exact h

lemma adim_allTriv : c.adim c.allTriv = 1 := by
  simp [Config.adim, Config.allTriv]

lemma adim_mul_multG (Ly : Layers) (R : ℕ → ℕ) (R0 Rm1 : ℕ) (i : c.Comp) :
    c.adim i * c.multG Ly R R0 Rm1 i =
      (∑ b ∈ Finset.Icc 1 c.n, R b * Dw c Ly b i) +
        if i = c.allTriv then R0 * Ly.U + Rm1 else 0 := by
  unfold Config.multG Dw
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  · split_ifs with h
    · rw [h, adim_allTriv, one_mul]
    · exact mul_zero _

lemma dS_multG (Ly : Layers) (R : ℕ → ℕ) (R0 Rm1 : ℕ) (S : Finset c.Comp) :
    c.dS (c.multG Ly R R0 Rm1) S =
      (∑ b ∈ Finset.Icc 1 c.n, R b * ∑ i ∈ S, Dw c Ly b i) +
        if c.allTriv ∈ S then R0 * Ly.U + Rm1 else 0 := by
  unfold Config.dS
  rw [Finset.sum_congr rfl fun i _ => adim_mul_multG c Ly R R0 Rm1 i, Finset.sum_add_distrib,
    Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  · simp [Finset.sum_ite_eq']

lemma trivFrom_n (i : c.Comp) : c.TrivFrom c.n i := fun j hj => absurd j.isLt (not_lt.mpr hj)

lemma adim_pos (i : c.Comp) : 1 ≤ c.adim i := by
  unfold Config.adim
  apply Finset.one_le_prod
  intro j _
  have := (c.prime j).two_le
  omega

lemma Dw_n (Ly : Layers) (i : c.Comp) : Dw c Ly c.n i = c.adim i * Ly.u (c.trivSet i).card := by
  unfold Dw Config.trivSet
  rw [if_pos (trivFrom_n c i)]
  have e : Finset.univ.filter (fun j : Fin c.n => j.val < c.n ∧ i j = none) =
      Finset.univ.filter (fun j : Fin c.n => i j = none) := by
    ext j; simp
  rw [e]

lemma Dw_le (Ly : Layers) (hg : ∀ l, 1 ≤ Ly.g l) (b : ℕ) (i : c.Comp) :
    Dw c Ly b i ≤ Dw c Ly c.n i := by
  unfold Dw
  rw [if_pos (trivFrom_n c i)]
  split_ifs
  · apply Nat.mul_le_mul_left
    apply u_mono Ly hg
    apply Finset.card_le_card
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact ⟨j.isLt, h.2⟩
  · exact Nat.zero_le _

lemma one_le_Dw_n (Ly : Layers) (hU : 1 ≤ Ly.U) (hg : ∀ l, 1 ≤ Ly.g l) (i : c.Comp) :
    1 ≤ Dw c Ly c.n i := by
  rw [Dw_n]
  calc 1 = 1 * 1 := rfl
    _ ≤ _ := Nat.mul_le_mul (adim_pos c i) (one_le_u Ly hU hg _)

lemma sum_Dw_n_le (Ly : Layers) (G : ℝ) (hG0 : 0 ≤ G)
    (hG : ∀ h ∈ Finset.Icc 1 c.n, (Ly.g h : ℝ) ≤ G) :
    ((∑ i, Dw c Ly c.n i : ℕ) : ℝ) ≤ Ly.U * ∏ j, (G + (c.p j : ℝ) ^ c.k) := by
  have hu : ∀ l, l ≤ c.n → (Ly.u l : ℝ) ≤ Ly.U * G ^ l := by
    intro l hl
    unfold Layers.u
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc ∏ h ∈ Finset.Icc 1 l, (Ly.g h : ℝ) ≤ ∏ h ∈ Finset.Icc 1 l, G :=
          Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) (fun h hh => hG h (by
            simp only [Finset.mem_Icc] at hh ⊢; omega))
      _ = G ^ l := by rw [Finset.prod_const, Nat.card_Icc]; congr 1
  let f : (j : Fin c.n) → Option (Line (c.p j) c.k) → ℝ :=
    fun j o => if o = none then G else ((c.p j : ℝ) - 1)
  have hp1 : ∀ j, (1 : ℝ) ≤ c.p j := fun j => by exact_mod_cast (c.prime j).one_le
  have hi : ∀ i : c.Comp, (Dw c Ly c.n i : ℝ) ≤ Ly.U * ∏ j, f j (i j) := by
    intro i
    rw [Dw_n]
    push_cast
    have hl : (c.trivSet i).card ≤ c.n := by
      calc _ ≤ (Finset.univ : Finset (Fin c.n)).card := Finset.card_le_univ _
        _ = c.n := by simp
    have h1 := hu _ hl
    have hprod : (c.adim i : ℝ) * G ^ (c.trivSet i).card = ∏ j, f j (i j) := by
      simp only [f]
      rw [Finset.prod_ite, Finset.prod_const, mul_comm]
      unfold Config.adim Config.trivSet
      congr 1
      push_cast
      refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
      rw [Nat.cast_sub (c.prime j).one_le, Nat.cast_one]
    calc (c.adim i : ℝ) * (Ly.u (c.trivSet i).card : ℝ) ≤
          c.adim i * (Ly.U * G ^ (c.trivSet i).card) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = Ly.U * ((c.adim i : ℝ) * G ^ (c.trivSet i).card) := by ring
      _ = Ly.U * ∏ j, f j (i j) := by rw [hprod]
  push_cast
  calc ∑ i, (Dw c Ly c.n i : ℝ) ≤ ∑ i : c.Comp, Ly.U * ∏ j, f j (i j) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = Ly.U * ∏ j, ∑ o, f j o := by rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ Ly.U * ∏ j, (G + (c.p j : ℝ) ^ c.k) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.prod_le_prod₀
        · intro j _
          refine Finset.sum_nonneg fun o _ => ?_
          simp only [f]
          split_ifs
          · exact hG0
          · linarith [hp1 j]
        · intro j _
          rw [Fintype.sum_option]
          simp only [f, if_pos rfl, reduceCtorEq, if_false, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          have h := card_line_mul_le (c.p j) c.k
          have h' : ((Fintype.card (Line (c.p j) c.k) * (c.p j - 1) : ℕ) : ℝ) ≤
              ((c.p j ^ c.k : ℕ) : ℝ) := by exact_mod_cast h
          push_cast [Nat.cast_sub (c.prime j).one_le] at h'
          linarith

end AsyAux
end SpherePack
