import SpherePack.ParamsX
import SpherePack.AsyComb

/-!
# Combinatorics of the prefix decomposition for the proof with explicit constants (section 4.1)

Same as AsyComb.lean, for the per-prime group dimensions k_j and a multiplicity function u on sets of primes.
Dw c u b i is the dimension that one copy of Lambda_b gives to the full-length index i.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace X
namespace AsyXAux

variable (c : Config)

/-- dimension of the full-length index i in one copy of Lambda_b -/
def Dw (u : Finset (Fin c.n) → ℕ) (b : ℕ) (i : c.Comp) : ℕ :=
  if c.TrivFrom b i then
    c.adim i * u (Finset.univ.filter (fun j : Fin c.n => j.val < b ∧ i j = none))
  else 0

/-- restriction of a full-length index to the prefix b -/
def restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) : (c.pre b hb).Comp := fun j => i (Fin.castLE hb j)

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
    restr c b hb (c.ext b hb i) = i := by
  funext j
  exact ext_castLE c b hb i j

lemma ext_restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) (h : c.TrivFrom b i) :
    c.ext b hb (restr c b hb i) = i := by
  funext j
  by_cases hj : j.val < b
  · simp only [Config.ext, restr, dif_pos hj]
    rfl
  · rw [ext_of_le c b hb _ j (not_lt.mp hj), h j (not_lt.mp hj)]

lemma adim_ext (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) :
    c.adim (c.ext b hb i) = (c.pre b hb).adim i := by
  unfold Config.adim
  rw [Finset.prod_filter, Finset.prod_filter, SpherePack.AsyAux.prod_castLE hb]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ne_eq, ext_castLE_eq_none]
    rfl
  · intro j hj
    simp [ext_of_le c b hb i j hj]

lemma mem_trivSet (c' : Config) (i : c'.Comp) (j : Fin c'.n) : j ∈ c'.trivSet i ↔ i j = none := by
  simp [Config.trivSet]

lemma trivFull_eq (b : ℕ) (hb : b ≤ c.n) (i : (c.pre b hb).Comp) :
    c.trivFull b hb i =
      Finset.univ.filter (fun j : Fin c.n => j.val < b ∧ c.ext b hb i j = none) := by
  ext j
  unfold Config.trivFull
  constructor
  · intro h
    obtain ⟨j', hj', hjj⟩ := Finset.mem_map.mp h
    subst hjj
    have hj'' : i j' = none := (mem_trivSet (c.pre b hb) i j').mp hj'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
    rw [Fin.castLEEmb_apply, ext_castLE]; exact hj''
  · intro h
    obtain ⟨hjb, hj⟩ := (Finset.mem_filter.mp h).2
    refine Finset.mem_map.mpr ⟨⟨j.val, hjb⟩, (mem_trivSet (c.pre b hb) i ⟨j.val, hjb⟩).mpr ?_,
      by ext; simp⟩
    have e : Fin.castLE hb ⟨j.val, hjb⟩ = j := by ext; simp
    exact (ext_castLE_eq_none c b hb i ⟨j.val, hjb⟩).mp (by rw [e]; exact hj)

lemma secPre_dS (u : Finset (Fin c.n) → ℕ) (b : ℕ) (hb : b ≤ c.n) (S : Finset c.Comp) :
    (c.pre b hb).dS (fun i => u (c.trivFull b hb i)) (c.secPre b hb S) = ∑ i ∈ S, Dw c u b i := by
  unfold Config.dS Config.secPre Dw
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (c.ext b hb) (restr c b hb) ?_ ?_ ?_ ?_ ?_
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
    beta_reduce
    rw [adim_ext, trivFull_eq]

lemma dimL_eq (u : Finset (Fin c.n) → ℕ) (b : ℕ) (hb : b ≤ c.n) :
    (c.pre b hb).dS (fun i => u (c.trivFull b hb i)) Finset.univ = ∑ i, Dw c u b i := by
  have h := secPre_dS c u b hb Finset.univ
  have e : c.secPre b hb Finset.univ = Finset.univ := by
    ext i; simp [Config.secPre]
  rw [e] at h
  exact h

lemma adim_allTriv : c.adim c.allTriv = 1 := by
  simp [Config.adim, Config.allTriv]

lemma dS_multGen (u : Finset (Fin c.n) → ℕ) (R : ℕ → ℕ) (E : ℕ) (S : Finset c.Comp) :
    c.dS (fun i => (∑ b ∈ Finset.Icc 1 c.n, if c.TrivFrom b i then R b * u (Finset.univ.filter
        (fun j : Fin c.n => j.val < b ∧ i j = none)) else 0) +
          if i = c.allTriv then E else 0) S =
      (∑ b ∈ Finset.Icc 1 c.n, R b * ∑ i ∈ S, Dw c u b i) +
        if c.allTriv ∈ S then E else 0 := by
  unfold Config.dS
  have key : ∀ i, c.adim i * ((∑ b ∈ Finset.Icc 1 c.n, if c.TrivFrom b i then R b * u
      (Finset.univ.filter (fun j : Fin c.n => j.val < b ∧ i j = none)) else 0) +
        if i = c.allTriv then E else 0) =
      (∑ b ∈ Finset.Icc 1 c.n, R b * Dw c u b i) + if i = c.allTriv then E else 0 := by
    intro i
    unfold Dw
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    · split_ifs with h
      · rw [h, adim_allTriv, one_mul]
      · exact mul_zero _
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_comm]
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

lemma Dw_n (u : Finset (Fin c.n) → ℕ) (i : c.Comp) : Dw c u c.n i = c.adim i * u (c.trivSet i) := by
  unfold Dw Config.trivSet
  rw [if_pos (trivFrom_n c i)]
  have e : Finset.univ.filter (fun j : Fin c.n => j.val < c.n ∧ i j = none) =
      Finset.univ.filter (fun j : Fin c.n => i j = none) := by
    ext j; simp
  rw [e]

lemma Dw_le (u : Finset (Fin c.n) → ℕ) (hmono : ∀ I J, I ⊆ J → u I ≤ u J) (b : ℕ) (i : c.Comp) :
    Dw c u b i ≤ Dw c u c.n i := by
  unfold Dw
  rw [if_pos (trivFrom_n c i)]
  split_ifs
  · apply Nat.mul_le_mul_left
    apply hmono
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact ⟨j.isLt, h.2⟩
  · exact Nat.zero_le _

lemma one_le_Dw_n (u : Finset (Fin c.n) → ℕ) (hu : ∀ I, 1 ≤ u I) (i : c.Comp) :
    1 ≤ Dw c u c.n i := by
  rw [Dw_n]
  calc 1 = 1 * 1 := rfl
    _ ≤ _ := Nat.mul_le_mul (adim_pos c i) (hu _)

lemma sum_Dw_n_le (u : Finset (Fin c.n) → ℕ) (U : ℝ) (G : Fin c.n → ℝ) (hU0 : 0 ≤ U)
    (hG0 : ∀ j, 0 ≤ G j) (hu : ∀ I, (u I : ℝ) ≤ U * ∏ j ∈ I, G j) :
    ((∑ i, Dw c u c.n i : ℕ) : ℝ) ≤ U * ∏ j, (G j + (c.p j : ℝ) ^ c.k j) := by
  let f : (j : Fin c.n) → Option (Line (c.p j) (c.k j)) → ℝ :=
    fun j o => if o = none then G j else ((c.p j : ℝ) - 1)
  have hp1 : ∀ j, (1 : ℝ) ≤ c.p j := fun j => by exact_mod_cast (c.prime j).one_le
  have hi : ∀ i : c.Comp, (Dw c u c.n i : ℝ) ≤ U * ∏ j, f j (i j) := by
    intro i
    rw [Dw_n]
    push_cast
    have hprod : (c.adim i : ℝ) * ∏ j ∈ c.trivSet i, G j = ∏ j, f j (i j) := by
      simp only [f]
      rw [Finset.prod_ite, mul_comm]
      unfold Config.adim Config.trivSet
      congr 1
      push_cast
      refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
      rw [Nat.cast_sub (c.prime j).one_le, Nat.cast_one]
    calc (c.adim i : ℝ) * (u (c.trivSet i) : ℝ) ≤ c.adim i * (U * ∏ j ∈ c.trivSet i, G j) :=
          mul_le_mul_of_nonneg_left (hu _) (Nat.cast_nonneg _)
      _ = U * ((c.adim i : ℝ) * ∏ j ∈ c.trivSet i, G j) := by ring
      _ = U * ∏ j, f j (i j) := by rw [hprod]
  push_cast
  calc ∑ i, (Dw c u c.n i : ℝ) ≤ ∑ i : c.Comp, U * ∏ j, f j (i j) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = U * ∏ j, ∑ o, f j o := by rw [← Finset.mul_sum, Fintype.prod_sum]
    _ ≤ U * ∏ j, (G j + (c.p j : ℝ) ^ c.k j) := by
        apply mul_le_mul_of_nonneg_left _ hU0
        apply Finset.prod_le_prod₀
        · intro j _
          refine Finset.sum_nonneg fun o _ => ?_
          simp only [f]
          split_ifs
          · exact hG0 j
          · linarith [hp1 j]
        · intro j _
          rw [Fintype.sum_option]
          simp only [f, if_pos rfl, reduceCtorEq, if_false, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          have h := SpherePack.AsyAux.card_line_mul_le (c.p j) (c.k j)
          have h' : ((Fintype.card (Line (c.p j) (c.k j)) * (c.p j - 1) : ℕ) : ℝ) ≤
              ((c.p j ^ c.k j : ℕ) : ℝ) := by exact_mod_cast h
          push_cast [Nat.cast_sub (c.prime j).one_le] at h'
          linarith

/-- monotonicity of u from the one-step inequalities -/
lemma u_mono_of {n : ℕ} (u : Finset (Fin n) → ℕ) (h : ∀ j I, j ∈ I → u (I.erase j) ≤ u I) :
    ∀ I J, I ⊆ J → u I ≤ u J := by
  intro I J hIJ
  have key : ∀ s : Finset (Fin n), u I ≤ u (I ∪ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      by_cases haI : a ∈ I ∪ s
      · rw [Finset.union_insert, Finset.insert_eq_of_mem haI]; exact ih
      · have hmem : a ∈ I ∪ insert a s := by simp
        have he : (I ∪ insert a s).erase a = I ∪ s := by
          rw [Finset.union_insert, Finset.erase_insert haI]
        calc u I ≤ u (I ∪ s) := ih
          _ = u ((I ∪ insert a s).erase a) := by rw [he]
          _ ≤ _ := h a _ hmem
  have := key (J \ I)
  rwa [Finset.union_sdiff_of_subset hIJ] at this

/-- u_I ≤ U ∏_{j ∈ I} G_j from the one-step growth bounds -/
lemma u_le_prod_of {n : ℕ} (u : Finset (Fin n) → ℕ) (U : ℝ) (G : Fin n → ℝ)
    (hU : ∀ I : Finset (Fin n), I.card ≤ 1 → (u I : ℝ) = U) (hU0 : 0 ≤ U) (hG : ∀ j, 1 ≤ G j)
    (h2 : ∀ j I, j ∈ I → 2 ≤ I.card → (u I : ℝ) ≤ u (I.erase j) * G j) :
    ∀ I, (u I : ℝ) ≤ U * ∏ j ∈ I, G j := by
  have hprod1 : ∀ I : Finset (Fin n), 1 ≤ ∏ j ∈ I, G j := fun I => by
    calc (1 : ℝ) = ∏ _j ∈ I, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hG j)
  intro I
  induction hc : I.card generalizing I with
  | zero =>
    rw [hU I (by omega)]
    exact le_mul_of_one_le_right hU0 (hprod1 I)
  | succ m ih =>
    by_cases hm : m = 0
    · rw [hU I (by omega)]
      exact le_mul_of_one_le_right hU0 (hprod1 I)
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      have hcard : (I.erase j).card = m := by rw [Finset.card_erase_of_mem hj]; omega
      have h1 := h2 j I hj (by omega)
      have h3 := ih (I.erase j) hcard
      have hGj : 0 ≤ G j := by linarith [hG j]
      calc (u I : ℝ) ≤ u (I.erase j) * G j := h1
        _ ≤ (U * ∏ j ∈ I.erase j, G j) * G j := mul_le_mul_of_nonneg_right h3 hGj
        _ = U * ∏ j ∈ I, G j := by rw [mul_assoc, Finset.prod_erase_mul _ _ hj]

end AsyXAux
end X
end SpherePack
