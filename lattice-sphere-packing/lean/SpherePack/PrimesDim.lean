import SpherePack.Params
import SpherePack.PrimesLine

/-!
# Dimensions: `C = ∑_T u_{|T|} ∏_{j ∉ T} (p_j^k - 1)` and the multiplicity sum of `Γ`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace PrimesAux

variable (c : Config)

lemma card_trivSet_fiber (T : Finset (Fin c.n)) :
    (((univ : Finset c.Comp).filter (fun i => c.trivSet i = T)).card : ℝ) =
      ∏ j ∈ univ \ T, (Fintype.card (Line (c.p j) c.k) : ℝ) := by
  classical
  have hset : (univ : Finset c.Comp).filter (fun i => c.trivSet i = T) =
      Fintype.piFinset (fun j => if j ∈ T then ({none} : Finset (Option (Line (c.p j) c.k)))
        else (univ : Finset (Line (c.p j) c.k)).map Function.Embedding.some) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j ∈ T
      · rw [if_pos hj, mem_singleton]
        rw [← h] at hj; simpa [Config.trivSet] using hj
      · rw [if_neg hj, mem_map]
        have : i j ≠ none := by
          intro hn; apply hj; rw [← h]; simp [Config.trivSet, hn]
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.1 this
        exact ⟨a, mem_univ _, ha⟩
    · intro h
      ext j
      simp only [Config.trivSet, mem_filter, mem_univ, true_and]
      have hj := h j
      by_cases hjT : j ∈ T
      · rw [if_pos hjT, mem_singleton] at hj; simp [hj, hjT]
      · rw [if_neg hjT, mem_map] at hj
        obtain ⟨a, _, ha⟩ := hj
        simp [← ha, hjT]
  rw [hset, Fintype.card_piFinset]
  push_cast
  rw [← prod_sdiff (subset_univ T)]
  have h1 : ∏ j ∈ T, ((if j ∈ T then ({none} : Finset (Option (Line (c.p j) c.k)))
        else (univ : Finset (Line (c.p j) c.k)).map Function.Embedding.some).card : ℝ) = 1 := by
    apply prod_eq_one; intro j hj; rw [if_pos hj]; simp
  rw [h1, mul_one]
  apply prod_congr rfl; intro j hj
  rw [if_neg (mem_sdiff.1 hj).2]; simp

/-- `C = ∑_T u_{|T|} ∏_{j ∉ T} (p_j^k - 1)` (10) -/
theorem dimL_eq (Ly : Layers) : (c.dimL Ly : ℝ) =
    ∑ T : Finset (Fin c.n), (Ly.u T.card : ℝ) * ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1) := by
  classical
  unfold Config.dimL Config.dS Config.multL
  push_cast
  rw [← Finset.sum_fiberwise univ c.trivSet]
  apply sum_congr rfl; intro T _
  have hconst : ∀ i ∈ (univ : Finset c.Comp).filter (fun i => c.trivSet i = T),
      (c.adim i : ℝ) * (Ly.u (c.trivSet i).card : ℝ) =
        (∏ j ∈ univ \ T, ((c.p j : ℝ) - 1)) * (Ly.u T.card : ℝ) := by
    intro i hi
    have hT := (mem_filter.1 hi).2
    rw [hT]
    congr 1
    unfold Config.adim
    have hs : (univ : Finset (Fin c.n)).filter (fun j => i j ≠ none) = univ \ T := by
      ext j; rw [← hT]; simp [Config.trivSet]
    rw [hs]; push_cast
    apply prod_congr rfl; intro j _
    rw [Nat.cast_sub (c.prime j).one_lt.le]; simp
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_trivSet_fiber]
  rw [← mul_assoc, ← prod_mul_distrib, mul_comm]
  congr 1
  apply prod_congr rfl; intro j _
  exact PrimesAux.card_line_mul (c.p j) c.k

/-- two-sided bound for `C` -/
theorem dimL_bounds (Ly : Layers) (P G : ℝ) (hP : 2 ≤ P) (hG : 1 ≤ G) (hp : ∀ j, P ≤ c.p j)
    (hu : ∀ l, 1 ≤ l → l ≤ c.n → (Ly.u l : ℝ) ≤ Ly.U * G ^ (l - 1))
    (hr : c.n * G / (P ^ c.k - 1) ≤ 1 / 2) :
    (Ly.U : ℝ) * ∏ j, (((c.p j : ℝ)) ^ c.k - 1) ≤ c.dimL Ly ∧
      (c.dimL Ly : ℝ) ≤ Ly.U * (∏ j, (((c.p j : ℝ)) ^ c.k - 1)) * (1 + 2 * c.n / (P ^ c.k - 1)) := by
  classical
  have hk := c.one_le_k
  set a : ℝ := P ^ c.k - 1 with ha
  have hPk : P ≤ P ^ c.k := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ c.k := pow_le_pow_right₀ (by linarith) hk
  have ha0 : 0 < a := by rw [ha]; linarith
  have hA : ∀ j, a ≤ ((c.p j : ℝ)) ^ c.k - 1 := by
    intro j
    have := pow_le_pow_left₀ (by linarith) (hp j) c.k
    rw [ha]; linarith
  have hA0 : ∀ j, 0 < ((c.p j : ℝ)) ^ c.k - 1 := fun j => lt_of_lt_of_le ha0 (hA j)
  have hu0 : (Ly.u 0 : ℝ) = Ly.U := by simp [Layers.u]
  rw [dimL_eq]
  have hnn : ∀ T : Finset (Fin c.n),
      0 ≤ (Ly.u T.card : ℝ) * ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1) :=
    fun T => mul_nonneg (by positivity) (prod_nonneg (fun j _ => (hA0 j).le))
  constructor
  · have := single_le_sum (fun T _ => hnn T) (mem_univ (∅ : Finset (Fin c.n)))
    simpa [hu0] using this
  · -- each term ≤ ∏ A' · u_{|T|} a^{-|T|}
    have hterm : ∀ T : Finset (Fin c.n),
        (Ly.u T.card : ℝ) * ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1) ≤
          (∏ j, (((c.p j : ℝ)) ^ c.k - 1)) * ((Ly.u T.card : ℝ) * (a⁻¹) ^ T.card) := by
      intro T
      have hsd := prod_sdiff (f := fun j => ((c.p j : ℝ)) ^ c.k - 1) (subset_univ T)
      have hTa : a ^ T.card ≤ ∏ j ∈ T, (((c.p j : ℝ)) ^ c.k - 1) := by
        calc a ^ T.card = ∏ j ∈ T, a := by rw [prod_const]
          _ ≤ _ := prod_le_prod₀ (fun _ _ => ha0.le) (fun j _ => hA j)
      rw [← hsd]
      have hpos : 0 ≤ ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1) :=
        prod_nonneg (fun j _ => (hA0 j).le)
      have hu' : (0 : ℝ) ≤ Ly.u T.card := by positivity
      rw [inv_pow]
      have haT : 0 < a ^ T.card := pow_pos ha0 _
      calc (Ly.u T.card : ℝ) * (∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1))
          = (Ly.u T.card : ℝ) * (∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1)) * (a ^ T.card * (a ^ T.card)⁻¹) := by
            rw [mul_inv_cancel₀ haT.ne']; ring
        _ ≤ (Ly.u T.card : ℝ) * (∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1)) *
              ((∏ j ∈ T, (((c.p j : ℝ)) ^ c.k - 1)) * (a ^ T.card)⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hu' hpos)
            exact mul_le_mul_of_nonneg_right hTa (inv_nonneg.2 haT.le)
        _ = ((∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1)) * (∏ j ∈ T, (((c.p j : ℝ)) ^ c.k - 1))) *
              ((Ly.u T.card : ℝ) * (a ^ T.card)⁻¹) := by ring
    have hsum : ∑ T : Finset (Fin c.n), (Ly.u T.card : ℝ) * (a⁻¹) ^ T.card ≤ Ly.U * (1 + 2 * c.n / a) := by
      have e1 : ∑ T : Finset (Fin c.n), (Ly.u T.card : ℝ) * (a⁻¹) ^ T.card =
          ∑ l ∈ range (c.n + 1), (c.n.choose l : ℝ) * ((Ly.u l : ℝ) * (a⁻¹) ^ l) := by
        rw [← powerset_univ]
        have := Finset.sum_powerset_apply_card (fun l => (Ly.u l : ℝ) * (a⁻¹) ^ l)
          (x := (univ : Finset (Fin c.n)))
        rw [this, card_univ, Fintype.card_fin]
        apply sum_congr rfl; intro l _; rw [nsmul_eq_mul]
      rw [e1, sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, hu0]
      set r : ℝ := c.n * G / a with hrdef
      have hr0 : 0 ≤ r := by positivity
      have hbound : ∀ l ∈ range c.n, (c.n.choose (l + 1) : ℝ) * ((Ly.u (l + 1) : ℝ) * (a⁻¹) ^ (l + 1)) ≤
          Ly.U * (c.n / a) * r ^ l := by
        intro l hl
        have hl' := mem_range.1 hl
        have hc : (c.n.choose (l + 1) : ℝ) ≤ (c.n : ℝ) ^ (l + 1) := by
          exact_mod_cast Nat.choose_le_pow c.n (l + 1)
        have hul := hu (l + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hul
        calc (c.n.choose (l + 1) : ℝ) * ((Ly.u (l + 1) : ℝ) * (a⁻¹) ^ (l + 1))
            ≤ (c.n : ℝ) ^ (l + 1) * ((Ly.U * G ^ l) * (a⁻¹) ^ (l + 1)) := by
              apply mul_le_mul hc _ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right hul (by positivity)
          _ = Ly.U * (c.n / a) * r ^ l := by
              rw [hrdef, div_pow, mul_pow, pow_succ, pow_succ, inv_pow]; field_simp
      have hgeo : ∑ l ∈ range c.n, r ^ l ≤ 2 := by
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := c.n) hr0 (by linarith)
        rw [← range_eq_Ico, pow_zero] at this
        calc ∑ l ∈ range c.n, r ^ l ≤ 1 / (1 - r) := this
          _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      calc ∑ l ∈ range c.n, (c.n.choose (l + 1) : ℝ) * ((Ly.u (l + 1) : ℝ) * (a⁻¹) ^ (l + 1)) + Ly.U
          ≤ ∑ l ∈ range c.n, Ly.U * (c.n / a) * r ^ l + Ly.U :=
            add_le_add (sum_le_sum hbound) le_rfl
        _ = Ly.U * (c.n / a) * ∑ l ∈ range c.n, r ^ l + Ly.U := by rw [mul_sum]
        _ ≤ Ly.U * (c.n / a) * 2 + Ly.U := by
            gcongr
        _ = Ly.U * (1 + 2 * c.n / a) := by ring
    calc ∑ T : Finset (Fin c.n), (Ly.u T.card : ℝ) * ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ c.k - 1)
        ≤ ∑ T : Finset (Fin c.n), (∏ j, (((c.p j : ℝ)) ^ c.k - 1)) * ((Ly.u T.card : ℝ) * (a⁻¹) ^ T.card) :=
          sum_le_sum (fun T _ => hterm T)
      _ = (∏ j, (((c.p j : ℝ)) ^ c.k - 1)) * ∑ T : Finset (Fin c.n), (Ly.u T.card : ℝ) * (a⁻¹) ^ T.card := by
          rw [mul_sum]
      _ ≤ (∏ j, (((c.p j : ℝ)) ^ c.k - 1)) * (Ly.U * (1 + 2 * c.n / a)) :=
          mul_le_mul_of_nonneg_left hsum (prod_nonneg (fun j _ => (hA0 j).le))
      _ = Ly.U * (∏ j, (((c.p j : ℝ)) ^ c.k - 1)) * (1 + 2 * c.n / a) := by ring

/-! ### Prefixes and the multiplicities of `Γ` -/

lemma ext_castLE (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) (j' : Fin b) :
    c.ext b hb i' (Fin.castLE hb j') = i' j' := by
  unfold Config.ext
  exact dif_pos j'.2

lemma ext_lt (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) (j : Fin c.n) (hj : j.val < b) :
    c.ext b hb i' j = i' ⟨j.val, hj⟩ := by
  unfold Config.ext
  exact dif_pos hj

lemma ext_ge (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) (j : Fin c.n) (hj : b ≤ j.val) :
    c.ext b hb i' j = none := by
  unfold Config.ext
  exact dif_neg (not_lt.2 hj)

lemma restr_ext (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) : c.restr b hb (c.ext b hb i') = i' := by
  funext j'; unfold Config.restr; exact ext_castLE c b hb i' j'

lemma ext_restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) (hi : c.TrivFrom b i) :
    c.ext b hb (c.restr b hb i) = i := by
  funext j
  by_cases hj : j.val < b
  · rw [ext_lt c b hb _ j hj]; rfl
  · rw [ext_ge c b hb _ j (not_lt.1 hj)]; exact (hi j (not_lt.1 hj)).symm

lemma adim_ext (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) :
    c.adim (c.ext b hb i') = (c.pre b hb).adim i' := by
  unfold Config.adim
  let emb : Fin (c.pre b hb).n ↪ Fin c.n := Fin.castLEEmb hb
  have hs : (univ : Finset (Fin c.n)).filter (fun j => c.ext b hb i' j ≠ none) =
      ((univ : Finset (Fin (c.pre b hb).n)).filter (fun j' => i' j' ≠ none)).map emb := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      by_cases hj : j.val < b
      · refine ⟨⟨j.val, hj⟩, ?_, Fin.ext rfl⟩
        rw [ext_lt c b hb i' j hj] at h; exact h
      · exfalso; apply h; exact ext_ge c b hb i' j (not_lt.1 hj)
    · rintro ⟨j', hj', rfl⟩
      exact (ext_castLE c b hb i' j').symm ▸ hj'
  rw [hs, prod_map]
  rfl

lemma card_ext (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) :
    ((univ : Finset (Fin c.n)).filter (fun j => j.val < b ∧ c.ext b hb i' j = none)).card =
      ((c.pre b hb).trivSet i').card := by
  let emb : Fin (c.pre b hb).n ↪ Fin c.n := Fin.castLEEmb hb
  have hs : (univ : Finset (Fin c.n)).filter (fun j => j.val < b ∧ c.ext b hb i' j = none) =
      ((c.pre b hb).trivSet i').map emb := by
    ext j
    simp only [Config.trivSet, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨⟨j.val, hj⟩, ?_, Fin.ext rfl⟩
      rw [ext_lt c b hb i' j hj] at h; exact h
    · rintro ⟨j', hj', rfl⟩
      exact ⟨j'.2, (ext_castLE c b hb i' j').symm ▸ hj'⟩
  rw [hs, card_map]

/-- the components trivial beyond `b` give the prefix dimension `C_b` -/
lemma sum_trivFrom (b : ℕ) (hb : b ≤ c.n) (Ly : Layers) :
    ∑ i ∈ (univ : Finset c.Comp).filter (c.TrivFrom b),
        c.adim i * Ly.u ((univ.filter (fun j : Fin c.n => j.val < b ∧ i j = none)).card) =
      (c.pre b hb).dimL Ly := by
  unfold Config.dimL Config.dS Config.multL
  apply Finset.sum_nbij' (c.restr b hb) (c.ext b hb)
  · intro i _; exact mem_univ _
  · intro i' _
    rw [mem_filter]; exact ⟨mem_univ _, fun j hj => ext_ge c b hb i' j hj⟩
  · intro i hi; exact ext_restr c b hb i (mem_filter.1 hi).2
  · intro i' _; exact restr_ext c b hb i'
  · intro i hi
    have e := ext_restr c b hb i (mem_filter.1 hi).2
    conv_lhs => rw [← e]
    rw [adim_ext, card_ext]

lemma adim_allTriv : c.adim c.allTriv = 1 := by
  unfold Config.adim
  have : (univ : Finset (Fin c.n)).filter (fun j => c.allTriv j ≠ none) = ∅ := by
    ext j; simp [Config.allTriv]
  rw [this, prod_empty]

/-- the dimension of the final space (19) -/
theorem sum_adim_multG (Ly : Layers) (R : ℕ → ℕ) (R0 Rm1 : ℕ) :
    ∑ i, c.adim i * c.multG Ly R R0 Rm1 i =
      (∑ b ∈ (Finset.Icc 1 c.n).attach, R b * (c.pre b (Finset.mem_Icc.mp b.2).2).dimL Ly) +
        R0 * Ly.U + Rm1 := by
  classical
  unfold Config.multG
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [add_assoc]
  congr 1
  · rw [sum_comm]
    rw [← Finset.sum_attach (Finset.Icc 1 c.n)]
    apply sum_congr rfl
    intro b _
    have hb := (Finset.mem_Icc.mp b.2).2
    rw [← sum_trivFrom c b hb Ly, mul_sum, sum_filter]
    apply sum_congr rfl; intro i _
    split_ifs <;> ring
  · simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' univ c.allTriv, if_pos (mem_univ _), adim_allTriv, one_mul]

/-- the all-trivial multiplicity is at least `R_n u_n` -/
lemma multG_ge (Ly : Layers) (R : ℕ → ℕ) (R0 Rm1 : ℕ) (hn : 1 ≤ c.n) (i : c.Comp) :
    R c.n * Ly.u ((univ.filter (fun j : Fin c.n => j.val < c.n ∧ i j = none)).card) ≤
      c.multG Ly R R0 Rm1 i := by
  unfold Config.multG
  have htriv : c.TrivFrom c.n i := fun j hj => absurd j.2 (not_lt.2 hj)
  have h := single_le_sum (f := fun b => if c.TrivFrom b i then R b * Ly.u ((univ.filter
      (fun j : Fin c.n => j.val < b ∧ i j = none)).card) else 0) (fun b _ => Nat.zero_le _)
      (show c.n ∈ Finset.Icc 1 c.n from Finset.mem_Icc.2 ⟨hn, le_rfl⟩)
  simp only [if_pos htriv] at h
  omega

lemma card_allTriv_filter : ((univ : Finset (Fin c.n)).filter
    (fun j : Fin c.n => j.val < c.n ∧ c.allTriv j = none)).card = c.n := by
  have : (univ : Finset (Fin c.n)).filter (fun j : Fin c.n => j.val < c.n ∧ c.allTriv j = none) = univ := by
    ext j; simp [Config.allTriv, j.2]
  rw [this, card_univ, Fintype.card_fin]

end PrimesAux
end SpherePack
