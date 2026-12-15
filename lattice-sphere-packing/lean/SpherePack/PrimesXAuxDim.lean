import SpherePack.ParamsX
import SpherePack.PrimesLine

/-!
# Dimension counts ((4.1), (7.9), proof of Lemma 8.2)

`C_b = ∑_{I ⊆ [b]} u_I ∏_{j ∈ [b] \ I} A_j'`, its recursion in `b`, `dim V = ∑ R_b C_b + R₀ U + R₋₁`
and `mult i ≥ R_n u_{I(i)}`.
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace X
namespace PrimesXAux

section Conf
variable (c : Config)

lemma card_trivSet_fiber (T : Finset (Fin c.n)) :
    (((univ : Finset c.Comp).filter (fun i => c.trivSet i = T)).card : ℝ) =
      ∏ j ∈ univ \ T, (Fintype.card (Line (c.p j) (c.k j)) : ℝ) := by
  classical
  have hset : (univ : Finset c.Comp).filter (fun i => c.trivSet i = T) =
      Fintype.piFinset (fun j => if j ∈ T then ({none} : Finset (Option (Line (c.p j) (c.k j))))
        else (univ : Finset (Line (c.p j) (c.k j))).map Function.Embedding.some) := by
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
  have h1 : ∏ j ∈ T, ((if j ∈ T then ({none} : Finset (Option (Line (c.p j) (c.k j))))
        else (univ : Finset (Line (c.p j) (c.k j))).map Function.Embedding.some).card : ℝ) = 1 := by
    apply prod_eq_one; intro j hj; rw [if_pos hj]; simp
  rw [h1, mul_one]
  apply prod_congr rfl; intro j hj
  rw [if_neg (mem_sdiff.1 hj).2]; simp

/-- `dS = ∑_T μ(T) ∏_{j ∉ T} (p_j^{k_j} - 1)` for multiplicities depending only on the trivial set -/
theorem dS_trivSet (mu : Finset (Fin c.n) → ℕ) :
    (c.dS (fun i => mu (c.trivSet i)) univ : ℝ) =
      ∑ T : Finset (Fin c.n), (mu T : ℝ) * ∏ j ∈ univ \ T, (((c.p j : ℝ)) ^ (c.k j) - 1) := by
  classical
  unfold Config.dS
  push_cast
  rw [← Finset.sum_fiberwise univ c.trivSet]
  apply sum_congr rfl; intro T _
  have hconst : ∀ i ∈ (univ : Finset c.Comp).filter (fun i => c.trivSet i = T),
      (c.adim i : ℝ) * (mu (c.trivSet i) : ℝ) =
        (∏ j ∈ univ \ T, ((c.p j : ℝ) - 1)) * (mu T : ℝ) := by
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
  exact PrimesAux.card_line_mul (c.p j) (c.k j)

lemma mem_trivSet (c : Config) (i : c.Comp) (j : Fin c.n) : j ∈ c.trivSet i ↔ i j = none := by
  simp [Config.trivSet]

/-! ### prefixes -/

/-- restriction of a full-length index to the prefix `b` -/
def restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) : (c.pre b hb).Comp := fun j => i (Fin.castLE hb j)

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

lemma restr_ext (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) :
    restr c b hb (c.ext b hb i') = i' := by
  funext j'; unfold restr; exact ext_castLE c b hb i' j'

lemma ext_restr (b : ℕ) (hb : b ≤ c.n) (i : c.Comp) (hi : c.TrivFrom b i) :
    c.ext b hb (restr c b hb i) = i := by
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

lemma filter_ext_eq (b : ℕ) (hb : b ≤ c.n) (i' : (c.pre b hb).Comp) :
    (univ : Finset (Fin c.n)).filter (fun j => j.val < b ∧ c.ext b hb i' j = none) =
      c.trivFull b hb i' := by
  ext j
  unfold Config.trivFull
  constructor
  · intro h
    rw [mem_filter] at h
    obtain ⟨-, hj, hn⟩ := h
    refine Finset.mem_map.mpr ⟨⟨j.val, hj⟩, ?_, Fin.ext rfl⟩
    rw [ext_lt c b hb i' j hj] at hn
    exact (mem_trivSet (c.pre b hb) _ _).2 hn
  · intro h
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp h
    rw [mem_filter]
    have hj'' : i' j' = none := (mem_trivSet (c.pre b hb) _ _).1 hj'
    exact ⟨mem_univ _, j'.2, (ext_castLE c b hb i' j').symm ▸ hj''⟩

lemma adim_allTriv : c.adim c.allTriv = 1 := by
  unfold Config.adim
  have : (univ : Finset (Fin c.n)).filter (fun j => c.allTriv j ≠ none) = ∅ := by
    ext j; simp [Config.allTriv]
  rw [this, prod_empty]

/-- the prefix set `[b] = {j : j < b}` -/
def Sb (b : ℕ) : Finset (Fin c.n) := univ.filter (fun j => j.val < b)

lemma Sb_succ (b : ℕ) (hb : b < c.n) : Sb c (b + 1) = insert ⟨b, hb⟩ (Sb c b) := by
  ext j
  simp only [Sb, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · exact Or.inl (Fin.ext h)
  · rintro (h | h)
    · rw [h]; exact Nat.lt_succ_self b
    · omega

lemma not_mem_Sb (b : ℕ) (hb : b < c.n) : (⟨b, hb⟩ : Fin c.n) ∉ Sb c b := by
  simp [Sb]

lemma Sb_zero : Sb c 0 = ∅ := by
  ext j; simp [Sb]

lemma Sb_n : Sb c c.n = univ := by
  ext j; simp [Sb, j.2]

end Conf

/-! ### `C_b` for the parameters -/

section Params
variable (Pm : PX)

/-- `C_b` as a sum over subsets of `[b]` -/
def Cs (b : ℕ) : ℝ :=
  ∑ I ∈ (Sb Pm.c b).powerset, (Pm.u I : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j

theorem Cb_eq (b : ℕ) (hb : b ≤ Pm.c.n) : (Pm.Cb b hb : ℝ) = Cs Pm b := by
  classical
  let emb : Fin (Pm.c.pre b hb).n ↪ Fin Pm.c.n := Fin.castLEEmb hb
  have hm : (Pm.Cb b hb : ℝ) = ((Pm.c.pre b hb).dS (fun i => (fun I' : Finset (Fin (Pm.c.pre b hb).n) =>
      Pm.u (I'.map emb)) ((Pm.c.pre b hb).trivSet i)) univ : ℝ) := rfl
  rw [hm]
  refine (dS_trivSet (Pm.c.pre b hb) (fun I' => Pm.u (I'.map emb))).trans ?_
  unfold Cs
  have hSb : (univ : Finset (Fin (Pm.c.pre b hb).n)).map emb = Sb Pm.c b := by
    ext j
    simp only [Sb, mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨j', rfl⟩; exact j'.2
    · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  refine Finset.sum_nbij' (fun I' => I'.map emb) (fun I => I.preimage emb (emb.injective.injOn))
    ?_ ?_ ?_ ?_ ?_
  · intro I' _
    rw [mem_powerset, ← hSb]
    exact map_subset_map.2 (subset_univ _)
  · intro I _; exact mem_univ _
  · intro I' _
    ext j
    simp
  · intro I hI
    rw [mem_powerset] at hI
    ext j
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨j', hj', rfl⟩; exact hj'
    · intro hj
      have : j ∈ Sb Pm.c b := hI hj
      rw [← hSb, mem_map] at this
      obtain ⟨j', _, rfl⟩ := this
      exact ⟨j', hj, rfl⟩
  · intro I' _
    congr 1
    have hsd : (univ \ I').map emb = Sb Pm.c b \ I'.map emb := by
      rw [← hSb, Finset.map_sdiff]
    rw [← hsd, prod_map]
    rfl

lemma Cs_zero : Cs Pm 0 = Pm.U := by
  unfold Cs
  rw [Sb_zero, powerset_empty, sum_singleton]
  unfold PX.u
  simp

/-- the recursion `C_{b+1} = A_b C_b + ∑_{I ⊆ [b]} u_{I ∪ {b}} ∏_{[b] \ I} A'` -/
lemma Cs_succ (b : ℕ) (hb : b < Pm.c.n) :
    Cs Pm (b + 1) = Pm.Aj ⟨b, hb⟩ * Cs Pm b +
      ∑ I ∈ (Sb Pm.c b).powerset, (Pm.u (insert ⟨b, hb⟩ I) : ℝ) * ∏ j ∈ Sb Pm.c b \ I, Pm.Aj j := by
  classical
  unfold Cs
  rw [Sb_succ Pm.c b hb, sum_powerset_insert (not_mem_Sb Pm.c b hb), mul_sum]
  congr 1
  · apply sum_congr rfl
    intro I hI
    rw [mem_powerset] at hI
    have hbI : (⟨b, hb⟩ : Fin Pm.c.n) ∉ I := fun h => not_mem_Sb Pm.c b hb (hI h)
    rw [insert_sdiff_of_notMem _ hbI, prod_insert (fun h => not_mem_Sb Pm.c b hb (mem_sdiff.1 h).1)]
    ring
  · apply sum_congr rfl
    intro I hI
    rw [insert_sdiff_insert]
    congr 2
    rw [mem_powerset] at hI
    ext j
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => not_mem_Sb Pm.c b hb (h ▸ h1), h2⟩

/-! ### the dimension of the final space -/

lemma sum_trivFrom (b : ℕ) (hb : b ≤ Pm.c.n) :
    ∑ i ∈ (univ : Finset Pm.c.Comp).filter (Pm.c.TrivFrom b),
        Pm.c.adim i * Pm.u ((univ.filter (fun j : Fin Pm.c.n => j.val < b ∧ i j = none))) =
      Pm.Cb b hb := by
  unfold PX.Cb Config.dS PX.multPre
  apply Finset.sum_nbij' (restr Pm.c b hb) (Pm.c.ext b hb)
  · intro i _; exact mem_univ _
  · intro i' _
    rw [mem_filter]; exact ⟨mem_univ _, fun j hj => ext_ge Pm.c b hb i' j hj⟩
  · intro i hi; exact ext_restr Pm.c b hb i (mem_filter.1 hi).2
  · intro i' _; exact restr_ext Pm.c b hb i'
  · intro i hi
    have e := ext_restr Pm.c b hb i (mem_filter.1 hi).2
    conv_lhs => rw [← e]
    rw [adim_ext, filter_ext_eq]

/-- the dimension of the final space (proof of Lemma 8.2) -/
theorem sum_adim_mult :
    ∑ i, Pm.c.adim i * Pm.mult i =
      (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach, Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) +
        Pm.R0 * Pm.U + Pm.Rm1 := by
  classical
  unfold PX.mult
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [add_assoc]
  congr 1
  · rw [sum_comm]
    rw [← Finset.sum_attach (Finset.Icc 1 Pm.c.n)]
    apply sum_congr rfl
    intro b _
    have hb := (Finset.mem_Icc.mp b.2).2
    rw [← sum_trivFrom Pm b hb, mul_sum, sum_filter]
    apply sum_congr rfl; intro i _
    split_ifs <;> ring
  · simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' univ Pm.c.allTriv, if_pos (mem_univ _), adim_allTriv, one_mul]

theorem finrank_eq : Module.finrank ℝ (Pm.c.V Pm.mult) =
    (∑ b ∈ (Finset.Icc 1 Pm.c.n).attach, Pm.R b * Pm.Cb b (Finset.mem_Icc.mp b.2).2) +
      Pm.R0 * Pm.U + Pm.Rm1 := by
  rw [Config.finrank_V, ← sum_adim_mult]
  rfl

/-- every multiplicity is at least `R_n u_{I(i)}` -/
lemma mult_ge (hn : 1 ≤ Pm.c.n) (i : Pm.c.Comp) :
    Pm.R Pm.c.n * Pm.u (Pm.c.trivSet i) ≤ Pm.mult i := by
  unfold PX.mult
  have htriv : Pm.c.TrivFrom Pm.c.n i := fun j hj => absurd j.2 (not_lt.2 hj)
  have hset : (univ.filter (fun j : Fin Pm.c.n => j.val < Pm.c.n ∧ i j = none)) =
      Pm.c.trivSet i := by
    ext j; simp [Config.trivSet, j.2]
  have h := single_le_sum (f := fun b => if Pm.c.TrivFrom b i then Pm.R b * Pm.u ((univ.filter
      (fun j : Fin Pm.c.n => j.val < b ∧ i j = none))) else 0) (fun b _ => Nat.zero_le _)
      (show Pm.c.n ∈ Finset.Icc 1 Pm.c.n from Finset.mem_Icc.2 ⟨hn, le_rfl⟩)
  simp only [if_pos htriv, hset] at h
  omega

end Params

end PrimesXAux
end X
end SpherePack
