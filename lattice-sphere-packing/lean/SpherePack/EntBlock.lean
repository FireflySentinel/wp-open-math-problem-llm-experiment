import SpherePack.Params
import SpherePack.EntTensor
import SpherePack.EntLine
import SpherePack.EntSeq
import SpherePack.EntReal

/-!
# States, the uniform line measures, and the decomposition of the fibre sum (§2.3, §3.1)
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace EntAux

variable (c : Config)

/-- number of lines at the prime j -/
def NL (j : Fin c.n) : ℝ := (Fintype.card (Line (c.p j) c.k) : ℝ)

/-- A'_j = p_j^k - 1 -/
def Aj (j : Fin c.n) : ℝ := (c.p j : ℝ) ^ c.k - 1

lemma NL_pos (j : Fin c.n) : 0 < NL c j := by
  unfold NL; exact_mod_cast card_line_pos (c.p j) c.k c.one_le_k

lemma Aj_eq (j : Fin c.n) : Aj c j = ((c.p j : ℝ) - 1) * NL c j := by
  have h := card_line_mul (c.p j) c.k
  have hp : 1 ≤ c.p j := (c.prime j).one_lt.le
  have hpk : 1 ≤ c.p j ^ c.k := Nat.one_le_pow _ _ (by omega)
  have h' : ((Fintype.card (Line (c.p j) c.k) * (c.p j - 1) : ℕ) : ℝ) =
      ((c.p j ^ c.k - 1 : ℕ) : ℝ) := by rw [h]
  rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_sub hpk, Nat.cast_pow, Nat.cast_one] at h'
  unfold Aj NL
  linear_combination (-1 : ℝ) * h'

/-- the factor at j of the uniform probability on the components of state I -/
def piF (I : Finset (Fin c.n)) (j : Fin c.n) (v : Option (Line (c.p j) c.k)) : ℝ :=
  if j ∈ I then (if v = none then 1 else 0) else (if v = none then 0 else (NL c j)⁻¹)

lemma piF_nonneg (I : Finset (Fin c.n)) (j : Fin c.n) (v : Option (Line (c.p j) c.k)) :
    0 ≤ piF c I j v := by
  have := inv_nonneg.2 (NL_pos c j).le
  unfold piF; split_ifs <;> linarith

lemma piF_sum (I : Finset (Fin c.n)) (j : Fin c.n) : ∑ v, piF c I j v = 1 := by
  rw [Fintype.sum_option]
  by_cases hj : j ∈ I
  · simp [piF, hj]
  · have e : ∀ ℓ : Line (c.p j) c.k, piF c I j (some ℓ) = (NL c j)⁻¹ := fun ℓ => by
      simp [piF, hj]
    have e0 : piF c I j none = 0 := by simp [piF, hj]
    rw [e0, zero_add]
    simp only [e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (NL_pos c j).ne'

/-- the uniform probability on the components of state I -/
def piM (I : Finset (Fin c.n)) : c.Comp → ℝ := prodM (piF c I)

/-- expectation over the components of state I -/
def EI (I : Finset (Fin c.n)) (F : c.Comp → ℝ) : ℝ := ex (piM c I) F

lemma isProd_piM (I : Finset (Fin c.n)) : IsProd (id : Fin c.n → Fin c.n) (piM c I) :=
  isProd_prodM id (piF c I) (piF_nonneg c I) (piF_sum c I)

/-- number of components of state I -/
def NI (I : Finset (Fin c.n)) : ℝ := ∏ j ∈ univ \ I, NL c j

lemma NI_pos (I : Finset (Fin c.n)) : 0 < NI c I := Finset.prod_pos (fun j _ => NL_pos c j)

lemma mem_trivSet {x : c.Comp} {j : Fin c.n} : j ∈ c.trivSet x ↔ x j = none := by
  simp [Config.trivSet]

lemma piM_eq (I : Finset (Fin c.n)) (x : c.Comp) :
    piM c I x = if c.trivSet x = I then (NI c I)⁻¹ else 0 := by
  unfold piM prodM
  split_ifs with h
  · have hj : ∀ j, (x j = none ↔ j ∈ I) := fun j => by rw [← h, mem_trivSet]
    have e : ∀ j, piF c I j (x j) = if j ∈ univ \ I then (NL c j)⁻¹ else 1 := by
      intro j
      by_cases hjI : j ∈ I
      · have : x j = none := (hj j).2 hjI
        simp [piF, hjI, this]
      · have : x j ≠ none := fun h' => hjI ((hj j).1 h')
        simp [piF, hjI, this]
    rw [Finset.prod_congr rfl (fun j _ => e j), Fintype.prod_ite_mem, NI, Finset.prod_inv_distrib]
  · obtain ⟨j, hj⟩ : ∃ j, ¬ (x j = none ↔ j ∈ I) := by
      by_contra hcon
      push_neg at hcon
      exact h (Finset.ext (fun j => by rw [mem_trivSet, hcon j]))
    refine Finset.prod_eq_zero (mem_univ j) ?_
    by_cases hjI : j ∈ I
    · have : x j ≠ none := fun h' => hj ⟨fun _ => hjI, fun _ => h'⟩
      simp [piF, hjI, this]
    · have : x j = none := by
        by_contra h'; exact hj ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' hjI⟩
      simp [piF, hjI, this]

lemma sum_states (F : c.Comp → ℝ) :
    ∑ x, F x = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, NI c I * EI c I F := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin c.n)).powerset)
    (g := c.trivSet) (fun x _ => Finset.mem_powerset.2 (Finset.subset_univ _))]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  unfold EI ex
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [piM_eq]
  split_ifs with h
  · field_simp [(NI_pos c I).ne']
  · simp

lemma EI_congr (I : Finset (Fin c.n)) {F G : c.Comp → ℝ} (h : ∀ x, c.trivSet x = I → F x = G x) :
    EI c I F = EI c I G := by
  unfold EI ex; refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [piM_eq]; split_ifs with hx
  · rw [h x hx]
  · simp

lemma EI_mono (I : Finset (Fin c.n)) {F G : c.Comp → ℝ} (h : ∀ x, c.trivSet x = I → F x ≤ G x) :
    EI c I F ≤ EI c I G := by
  unfold EI ex; refine Finset.sum_le_sum (fun x _ => ?_)
  rw [piM_eq]; split_ifs with hx
  · exact mul_le_mul_of_nonneg_left (h x hx) (inv_nonneg.2 (NI_pos c I).le)
  · simp

lemma EI_add (I : Finset (Fin c.n)) (F G : c.Comp → ℝ) :
    EI c I (fun x => F x + G x) = EI c I F + EI c I G := by
  unfold EI ex; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma EI_sub (I : Finset (Fin c.n)) (F G : c.Comp → ℝ) :
    EI c I (fun x => F x - G x) = EI c I F - EI c I G := by
  unfold EI ex; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma EI_mul_left (I : Finset (Fin c.n)) (K : ℝ) (F : c.Comp → ℝ) :
    EI c I (fun x => K * F x) = K * EI c I F := by
  unfold EI ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma EI_const (I : Finset (Fin c.n)) (K : ℝ) : EI c I (fun _ => K) = K :=
  ex_const (isProd_piM c I) K

lemma EI_nonneg (I : Finset (Fin c.n)) {F : c.Comp → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ EI c I F :=
  Finset.sum_nonneg (fun x _ => mul_nonneg ((isProd_piM c I).nonneg x) (h x))

/-- the expectation of a function not depending on coordinate j does not see whether j ∈ I -/
lemma EI_insert (J : Finset (Fin c.n)) (j : Fin c.n) (G : c.Comp → ℝ)
    (hG : ∀ x v, G (Function.update x j v) = G x) : EI c (insert j J) G = EI c J G := by
  unfold EI piM
  refine ex_prodM_congr (piF c (insert j J)) (piF c J) j (fun i hi => ?_) (piF_sum c _ j)
    (piF_sum c _ j) G hG
  funext v; simp [piF, Finset.mem_insert, hi]

/-- indicator of S -/
def ind (S : Finset c.Comp) (x : c.Comp) : ℝ := if x ∈ S then 1 else 0

lemma ind01 (S : Finset c.Comp) (x : c.Comp) : ind c S x = 0 ∨ ind c S x = 1 := by
  unfold ind; split_ifs <;> simp

lemma ind_nonneg (S : Finset c.Comp) (x : c.Comp) : 0 ≤ ind c S x := by
  rcases ind01 c S x with h | h <;> rw [h] <;> norm_num

lemma ind_le_one (S : Finset c.Comp) (x : c.Comp) : ind c S x ≤ 1 := by
  rcases ind01 c S x with h | h <;> rw [h] <;> norm_num

/-- θ_I -/
def θ (S : Finset c.Comp) (I : Finset (Fin c.n)) : ℝ := EI c I (ind c S)

lemma θ_nonneg (S : Finset c.Comp) (I : Finset (Fin c.n)) : 0 ≤ θ c S I := EI_nonneg c I (ind_nonneg c S)

lemma θ_le_one (S : Finset c.Comp) (I : Finset (Fin c.n)) : θ c S I ≤ 1 := by
  have := EI_mono c I (F := ind c S) (G := fun _ => 1) (fun x _ => ind_le_one c S x)
  rwa [EI_const] at this

/-- the fibre proportion t_{I,j} -/
def tj (S : Finset c.Comp) (j : Fin c.n) (x : c.Comp) : ℝ :=
  ((univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)).card : ℝ) / NL c j

lemma tj_update (S : Finset c.Comp) (j : Fin c.n) (x : c.Comp) (v : Option (Line (c.p j) c.k)) :
    tj c S j (Function.update x j v) = tj c S j x := by
  simp [tj, Function.update_idem]

lemma tj_nonneg (S : Finset c.Comp) (j : Fin c.n) (x : c.Comp) : 0 ≤ tj c S j x :=
  div_nonneg (Nat.cast_nonneg _) (NL_pos c j).le

lemma tj_le_one (S : Finset c.Comp) (j : Fin c.n) (x : c.Comp) : tj c S j x ≤ 1 := by
  unfold tj
  rw [div_le_one (NL_pos c j)]
  unfold NL
  have := Finset.card_filter_le (univ : Finset (Line (c.p j) c.k))
    (fun ℓ => Function.update x j (some ℓ) ∈ S)
  rw [Finset.card_univ] at this
  exact_mod_cast this

lemma avg_piM (I : Finset (Fin c.n)) (j : Fin c.n) (F : c.Comp → ℝ) (x : c.Comp) :
    avg (id : Fin c.n → Fin c.n) (piM c I) {j} F x =
      ∑ v, piF c I j v * F (Function.update x j v) :=
  avg_prodM_single (piF c I) (piF_sum c I) j F x

lemma avg_piM_tj (I : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ I) (S : Finset c.Comp)
    (x : c.Comp) : avg (id : Fin c.n → Fin c.n) (piM c I) {j} (ind c S) x = tj c S j x := by
  rw [avg_piM, Fintype.sum_option]
  have e0 : piF c I j none = 0 := by simp [piF, hj]
  have e : ∀ ℓ : Line (c.p j) c.k, piF c I j (some ℓ) = (NL c j)⁻¹ := fun ℓ => by
    simp [piF, hj]
  simp only [e0, e, zero_mul, zero_add]
  rw [← Finset.mul_sum]
  unfold tj ind
  rw [Finset.sum_boole, inv_mul_eq_div]

lemma avg_piM_mem (I : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∈ I) (F : c.Comp → ℝ)
    (x : c.Comp) : avg (id : Fin c.n → Fin c.n) (piM c I) {j} F x = F (Function.update x j none) := by
  rw [avg_piM, Fintype.sum_option]
  simp [piF, hj]

lemma EI_tj (J : Finset (Fin c.n)) (j : Fin c.n) (hj : j ∉ J) (S : Finset c.Comp) :
    EI c J (tj c S j) = θ c S J := by
  unfold θ EI
  rw [← ex_avg (isProd_piM c J) {j} (ind c S)]
  congr 1; funext x; rw [avg_piM_tj c J j hj S x]

/-- (12) for the state I -/
lemma ent_state (S : Finset c.Comp) (I : Finset (Fin c.n)) :
    negMulLog (θ c S I) ≤ ∑ j ∈ univ \ I, EI c I (fun x => negMulLog (tj c S j x)) := by
  have h := ent_tensor (isProd_piM c I) (ind c S) (ind01 c S)
  have hsplit : ∑ j, ex (piM c I) (fun x => negMulLog (avg id (piM c I) {j} (ind c S) x)) =
      ∑ j ∈ univ \ I, EI c I (fun x => negMulLog (tj c S j x)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have h0 : ∑ j ∈ I, ex (piM c I) (fun x => negMulLog (avg id (piM c I) {j} (ind c S) x)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      unfold ex; refine Finset.sum_eq_zero (fun x _ => ?_)
      dsimp only
      rw [avg_piM_mem c I j hj]
      rcases ind01 c S (Function.update x j none) with h | h <;> simp [h]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ∉ I := (Finset.mem_sdiff.1 hj).2
    unfold EI; congr 1; funext x; rw [avg_piM_tj c I j hj' S x]
  rw [← hsplit]; exact h

/-- the variance inequality on the empty state -/
lemma var_empty (S : Finset c.Comp) :
    θ c S ∅ * (1 - θ c S ∅) ≤ ∑ j, EI c ∅ (fun x => tj c S j x * (1 - tj c S j x)) := by
  have h := var_tensor (isProd_piM c ∅) (ind c S) (ind01 c S)
  have e : ∀ j, EI c ∅ (fun x => tj c S j x * (1 - tj c S j x)) =
      ex (piM c ∅) (fun x => avg id (piM c ∅) {j} (ind c S) x *
        (1 - avg id (piM c ∅) {j} (ind c S) x)) := by
    intro j; unfold EI; congr 1; funext x; rw [avg_piM_tj c ∅ j (by simp) S x]
  rw [Finset.sum_congr rfl (fun j _ => e j)]; exact h

/-- ∏_{j ∉ I} A'_j -/
def aI (I : Finset (Fin c.n)) : ℝ := ∏ j ∈ univ \ I, Aj c j

/-- w_I = u_{|I|} ∏_{j ∉ I} A'_j -/
def wI (Ly : Layers) (I : Finset (Fin c.n)) : ℝ := (Ly.u I.card : ℝ) * aI c I

lemma adim_eq (x : c.Comp) : (c.adim x : ℝ) = ∏ j ∈ univ \ c.trivSet x, ((c.p j : ℝ) - 1) := by
  unfold Config.adim
  rw [Nat.cast_prod]
  have : univ.filter (fun j => x j ≠ none) = univ \ c.trivSet x := by
    ext j; simp [mem_trivSet]
  rw [this]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Nat.cast_sub (c.prime j).one_lt.le, Nat.cast_one]

lemma NI_mul (I : Finset (Fin c.n)) : NI c I * ∏ j ∈ univ \ I, ((c.p j : ℝ) - 1) = aI c I := by
  unfold NI aI; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_); rw [Aj_eq]; ring

lemma dS_eq (Ly : Layers) (S : Finset c.Comp) :
    (c.dS (c.multL Ly) S : ℝ) = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I * θ c S I := by
  have h1 : (c.dS (c.multL Ly) S : ℝ) =
      ∑ x, ind c S x * ((c.adim x : ℝ) * (Ly.u (c.trivSet x).card : ℝ)) := by
    unfold Config.dS Config.multL ind
    push_cast
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, sum_states]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have h2 : EI c I (fun x => ind c S x * ((c.adim x : ℝ) * (Ly.u (c.trivSet x).card : ℝ))) =
      EI c I (fun x => ((∏ j ∈ univ \ I, ((c.p j : ℝ) - 1)) * (Ly.u I.card : ℝ)) * ind c S x) := by
    refine EI_congr c I (fun x hx => ?_)
    rw [adim_eq, hx]; ring
  rw [h2, EI_mul_left]
  unfold wI θ
  rw [← NI_mul]; ring

lemma dimL_eq (Ly : Layers) :
    (c.dimL Ly : ℝ) = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, wI c Ly I := by
  unfold Config.dimL; rw [dS_eq]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have : θ c univ I = 1 := by
    unfold θ
    rw [show ind c univ = fun _ => (1 : ℝ) from funext (fun x => by simp [ind])]
    exact EI_const c I 1
  rw [this, mul_one]

lemma sum_none_eq (j : Fin c.n) (G : ℕ → c.Comp → ℝ) :
    ∑ x ∈ univ.filter (fun x : c.Comp => x j = none), (c.adim x : ℝ) * G (c.trivSet x).card x =
      ∑ I ∈ (univ : Finset (Fin c.n)).powerset, if j ∈ I then aI c I * EI c I (G I.card) else 0 := by
  rw [Finset.sum_filter, sum_states]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  by_cases hj : j ∈ I
  · rw [if_pos hj]
    have h2 : EI c I (fun x => if x j = none then (c.adim x : ℝ) * G (c.trivSet x).card x else 0) =
        EI c I (fun x => (∏ j ∈ univ \ I, ((c.p j : ℝ) - 1)) * G I.card x) := by
      refine EI_congr c I (fun x hx => ?_)
      have : x j = none := by rw [← mem_trivSet, hx]; exact hj
      rw [if_pos this, adim_eq, hx]
    rw [h2, EI_mul_left, ← mul_assoc, NI_mul]
  · rw [if_neg hj]
    have h2 : EI c I (fun x => if x j = none then (c.adim x : ℝ) * G (c.trivSet x).card x else 0) =
        EI c I (fun _ => 0) := by
      refine EI_congr c I (fun x hx => ?_)
      have : x j ≠ none := fun h => hj (by rw [← hx, mem_trivSet]; exact h)
      rw [if_neg this]
    rw [h2, EI_const, mul_zero]

lemma fiberSum_eq (Hs : (j : Fin c.n) → ℕ → Finset (Line (c.p j) c.k) → Bool → ℝ)
    (S : Finset c.Comp) :
    c.fiberSum Hs S = ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I,
      aI c I * EI c I (fun x => Hs j I.card
        (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S))) := by
  unfold Config.fiberSum
  rw [Finset.sum_congr rfl (fun j _ => sum_none_eq c j (fun l x => Hs j l
    (univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)) (decide (x ∈ S)))), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- reindexing pairs (I, j ∈ I) by (J = I \ j, j ∉ J) -/
lemma reindex (F : Finset (Fin c.n) → Fin c.n → ℝ) :
    ∑ I ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ I, F I j =
      ∑ J ∈ (univ : Finset (Fin c.n)).powerset, ∑ j ∈ univ \ J, F (insert j J) j := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => (univ : Finset (Fin c.n)).powerset.filter (j ∈ ·))
      (fun I j => by simp),
    Finset.sum_comm' (t' := univ) (s' := fun j => (univ : Finset (Fin c.n)).powerset.filter (j ∉ ·))
      (fun J j => by simp)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_nbij' (fun I => I.erase j) (fun J => insert j J) ?_ ?_ ?_ ?_ ?_
  · intro I _; simp
  · intro J _; simp
  · intro I hI; simp only [Finset.mem_filter] at hI; exact Finset.insert_erase hI.2
  · intro J hJ; simp only [Finset.mem_filter] at hJ; exact Finset.erase_insert hJ.2
  · intro I hI; simp only [Finset.mem_filter] at hI; rw [Finset.insert_erase hI.2]

end EntAux
end SpherePack
