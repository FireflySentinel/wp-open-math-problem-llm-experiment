import SpherePack.EntTensor
import SpherePack.EntReal

/-!
# States and Lemma 4 for an arbitrary family of line sets (§3.1 of the proof with explicit constants)

Components are (j : Fin n) → Option (Ln j); the state of x is the set of j with x j = none.
Everything here is independent of how the multiplicities depend on the state.
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace EntAux
namespace St

variable {n : ℕ} (Ln : Fin n → Type*) [∀ j, Fintype (Ln j)] [∀ j, DecidableEq (Ln j)]
  [∀ j, Nonempty (Ln j)]

/-- components -/
abbrev Cp := (j : Fin n) → Option (Ln j)

variable {Ln}

/-- the state of a component -/
def trivS (x : Cp Ln) : Finset (Fin n) := univ.filter (fun j => x j = none)

lemma mem_trivS {x : Cp Ln} {j : Fin n} : j ∈ trivS x ↔ x j = none := by simp [trivS]

variable (Ln)

/-- number of lines at j -/
def NL (j : Fin n) : ℝ := (Fintype.card (Ln j) : ℝ)

lemma NL_pos (j : Fin n) : 0 < NL Ln j := by unfold NL; exact_mod_cast Fintype.card_pos

/-- the factor at j of the uniform probability on the components of state I -/
def piF (I : Finset (Fin n)) (j : Fin n) (v : Option (Ln j)) : ℝ :=
  if j ∈ I then (if v = none then 1 else 0) else (if v = none then 0 else (NL Ln j)⁻¹)

lemma piF_nonneg (I : Finset (Fin n)) (j : Fin n) (v : Option (Ln j)) : 0 ≤ piF Ln I j v := by
  have := inv_nonneg.2 (NL_pos Ln j).le
  unfold piF; split_ifs <;> linarith

lemma piF_sum (I : Finset (Fin n)) (j : Fin n) : ∑ v, piF Ln I j v = 1 := by
  rw [Fintype.sum_option]
  by_cases hj : j ∈ I
  · simp [piF, hj]
  · have e : ∀ ℓ : Ln j, piF Ln I j (some ℓ) = (NL Ln j)⁻¹ := fun ℓ => by simp [piF, hj]
    have e0 : piF Ln I j none = 0 := by simp [piF, hj]
    rw [e0, zero_add]
    simp only [e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (NL_pos Ln j).ne'

/-- the uniform probability on the components of state I -/
def piM (I : Finset (Fin n)) : Cp Ln → ℝ := prodM (piF Ln I)

/-- expectation over the components of state I -/
def EI (I : Finset (Fin n)) (F : Cp Ln → ℝ) : ℝ := ex (piM Ln I) F

lemma isProd_piM (I : Finset (Fin n)) : IsProd (id : Fin n → Fin n) (piM Ln I) :=
  isProd_prodM id (piF Ln I) (piF_nonneg Ln I) (piF_sum Ln I)

/-- number of components of state I -/
def NI (I : Finset (Fin n)) : ℝ := ∏ j ∈ univ \ I, NL Ln j

lemma NI_pos (I : Finset (Fin n)) : 0 < NI Ln I := Finset.prod_pos (fun j _ => NL_pos Ln j)

lemma piM_eq (I : Finset (Fin n)) (x : Cp Ln) :
    piM Ln I x = if trivS x = I then (NI Ln I)⁻¹ else 0 := by
  unfold piM prodM
  split_ifs with h
  · have hj : ∀ j, (x j = none ↔ j ∈ I) := fun j => by rw [← h, mem_trivS]
    have e : ∀ j, piF Ln I j (x j) = if j ∈ univ \ I then (NL Ln j)⁻¹ else 1 := by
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
      exact h (Finset.ext (fun j => by rw [mem_trivS, hcon j]))
    refine Finset.prod_eq_zero (mem_univ j) ?_
    by_cases hjI : j ∈ I
    · have : x j ≠ none := fun h' => hj ⟨fun _ => hjI, fun _ => h'⟩
      simp [piF, hjI, this]
    · have : x j = none := by
        by_contra h'; exact hj ⟨fun h'' => absurd h'' h', fun h'' => absurd h'' hjI⟩
      simp [piF, hjI, this]

lemma sum_states (F : Cp Ln → ℝ) :
    ∑ x, F x = ∑ I ∈ (univ : Finset (Fin n)).powerset, NI Ln I * EI Ln I F := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin n)).powerset)
    (g := trivS) (fun x _ => Finset.mem_powerset.2 (Finset.subset_univ _))]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  unfold EI ex
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [piM_eq]
  split_ifs with h
  · field_simp [(NI_pos Ln I).ne']
  · simp

lemma EI_congr (I : Finset (Fin n)) {F G : Cp Ln → ℝ} (h : ∀ x, trivS x = I → F x = G x) :
    EI Ln I F = EI Ln I G := by
  unfold EI ex; refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [piM_eq]; split_ifs with hx
  · rw [h x hx]
  · simp

lemma EI_mono (I : Finset (Fin n)) {F G : Cp Ln → ℝ} (h : ∀ x, trivS x = I → F x ≤ G x) :
    EI Ln I F ≤ EI Ln I G := by
  unfold EI ex; refine Finset.sum_le_sum (fun x _ => ?_)
  rw [piM_eq]; split_ifs with hx
  · exact mul_le_mul_of_nonneg_left (h x hx) (inv_nonneg.2 (NI_pos Ln I).le)
  · simp

lemma EI_add (I : Finset (Fin n)) (F G : Cp Ln → ℝ) :
    EI Ln I (fun x => F x + G x) = EI Ln I F + EI Ln I G := by
  unfold EI ex; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma EI_sub (I : Finset (Fin n)) (F G : Cp Ln → ℝ) :
    EI Ln I (fun x => F x - G x) = EI Ln I F - EI Ln I G := by
  unfold EI ex; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma EI_mul_left (I : Finset (Fin n)) (K : ℝ) (F : Cp Ln → ℝ) :
    EI Ln I (fun x => K * F x) = K * EI Ln I F := by
  unfold EI ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma EI_const (I : Finset (Fin n)) (K : ℝ) : EI Ln I (fun _ => K) = K :=
  ex_const (isProd_piM Ln I) K

lemma EI_nonneg (I : Finset (Fin n)) {F : Cp Ln → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ EI Ln I F :=
  Finset.sum_nonneg (fun x _ => mul_nonneg ((isProd_piM Ln I).nonneg x) (h x))

lemma EI_lin3 (I : Finset (Fin n)) (K1 K2 : ℝ) (F1 F2 F3 : Cp Ln → ℝ) :
    EI Ln I (fun x => K1 * F1 x + K2 * F2 x + F3 x) =
      K1 * EI Ln I F1 + K2 * EI Ln I F2 + EI Ln I F3 := by
  unfold EI ex
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- the expectation of a function not depending on coordinate j does not see whether j ∈ I -/
lemma EI_insert (J : Finset (Fin n)) (j : Fin n) (G : Cp Ln → ℝ)
    (hG : ∀ x v, G (Function.update x j v) = G x) : EI Ln (insert j J) G = EI Ln J G := by
  unfold EI piM
  refine ex_prodM_congr (piF Ln (insert j J)) (piF Ln J) j (fun i hi => ?_) (piF_sum Ln _ j)
    (piF_sum Ln _ j) G hG
  funext v; simp [piF, Finset.mem_insert, hi]

variable {Ln}

/-- indicator of S -/
def ind (S : Finset (Cp Ln)) (x : Cp Ln) : ℝ := if x ∈ S then 1 else 0

lemma ind01 (S : Finset (Cp Ln)) (x : Cp Ln) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind; split_ifs <;> simp

lemma ind_nonneg (S : Finset (Cp Ln)) (x : Cp Ln) : 0 ≤ ind S x := by
  rcases ind01 S x with h | h <;> rw [h] <;> norm_num

lemma ind_le_one (S : Finset (Cp Ln)) (x : Cp Ln) : ind S x ≤ 1 := by
  rcases ind01 S x with h | h <;> rw [h] <;> norm_num

variable (Ln)

/-- θ_I -/
def θ (S : Finset (Cp Ln)) (I : Finset (Fin n)) : ℝ := EI Ln I (ind S)

lemma θ_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) : 0 ≤ θ Ln S I :=
  EI_nonneg Ln I (ind_nonneg S)

lemma θ_le_one (S : Finset (Cp Ln)) (I : Finset (Fin n)) : θ Ln S I ≤ 1 := by
  have := EI_mono Ln I (F := ind S) (G := fun _ => 1) (fun x _ => ind_le_one S x)
  rwa [EI_const] at this

/-- the fibre proportion t_{I,j} -/
def tj (S : Finset (Cp Ln)) (j : Fin n) (x : Cp Ln) : ℝ :=
  ((univ.filter (fun ℓ => Function.update x j (some ℓ) ∈ S)).card : ℝ) / NL Ln j

lemma tj_update (S : Finset (Cp Ln)) (j : Fin n) (x : Cp Ln) (v : Option (Ln j)) :
    tj Ln S j (Function.update x j v) = tj Ln S j x := by
  simp [tj, Function.update_idem]

lemma tj_nonneg (S : Finset (Cp Ln)) (j : Fin n) (x : Cp Ln) : 0 ≤ tj Ln S j x :=
  div_nonneg (Nat.cast_nonneg _) (NL_pos Ln j).le

lemma tj_le_one (S : Finset (Cp Ln)) (j : Fin n) (x : Cp Ln) : tj Ln S j x ≤ 1 := by
  unfold tj
  rw [div_le_one (NL_pos Ln j)]
  unfold NL
  have := Finset.card_filter_le (univ : Finset (Ln j)) (fun ℓ => Function.update x j (some ℓ) ∈ S)
  rw [Finset.card_univ] at this
  exact_mod_cast this

lemma avg_piM (I : Finset (Fin n)) (j : Fin n) (F : Cp Ln → ℝ) (x : Cp Ln) :
    avg (id : Fin n → Fin n) (piM Ln I) {j} F x = ∑ v, piF Ln I j v * F (Function.update x j v) :=
  avg_prodM_single (piF Ln I) (piF_sum Ln I) j F x

lemma avg_piM_tj (I : Finset (Fin n)) (j : Fin n) (hj : j ∉ I) (S : Finset (Cp Ln)) (x : Cp Ln) :
    avg (id : Fin n → Fin n) (piM Ln I) {j} (ind S) x = tj Ln S j x := by
  rw [avg_piM, Fintype.sum_option]
  have e0 : piF Ln I j none = 0 := by simp [piF, hj]
  have e : ∀ ℓ : Ln j, piF Ln I j (some ℓ) = (NL Ln j)⁻¹ := fun ℓ => by simp [piF, hj]
  simp only [e0, e, zero_mul, zero_add]
  rw [← Finset.mul_sum]
  unfold tj ind
  rw [Finset.sum_boole, inv_mul_eq_div]

lemma avg_piM_mem (I : Finset (Fin n)) (j : Fin n) (hj : j ∈ I) (F : Cp Ln → ℝ) (x : Cp Ln) :
    avg (id : Fin n → Fin n) (piM Ln I) {j} F x = F (Function.update x j none) := by
  rw [avg_piM, Fintype.sum_option]
  simp [piF, hj]

lemma EI_tj (J : Finset (Fin n)) (j : Fin n) (hj : j ∉ J) (S : Finset (Cp Ln)) :
    EI Ln J (tj Ln S j) = θ Ln S J := by
  unfold θ EI
  rw [← ex_avg (isProd_piM Ln J) {j} (ind S)]
  congr 1; funext x; rw [avg_piM_tj Ln J j hj S x]

/-- (12) for the state I -/
lemma ent_state (S : Finset (Cp Ln)) (I : Finset (Fin n)) :
    negMulLog (θ Ln S I) ≤ ∑ j ∈ univ \ I, EI Ln I (fun x => negMulLog (tj Ln S j x)) := by
  have h := ent_tensor (isProd_piM Ln I) (ind S) (ind01 S)
  have hsplit : ∑ j, ex (piM Ln I) (fun x => negMulLog (avg id (piM Ln I) {j} (ind S) x)) =
      ∑ j ∈ univ \ I, EI Ln I (fun x => negMulLog (tj Ln S j x)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have h0 : ∑ j ∈ I, ex (piM Ln I) (fun x => negMulLog (avg id (piM Ln I) {j} (ind S) x)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      unfold ex; refine Finset.sum_eq_zero (fun x _ => ?_)
      dsimp only
      rw [avg_piM_mem Ln I j hj]
      rcases ind01 S (Function.update x j none) with h | h <;> simp [h]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ∉ I := (Finset.mem_sdiff.1 hj).2
    unfold EI; congr 1; funext x; rw [avg_piM_tj Ln I j hj' S x]
  rw [← hsplit]; exact h

/-- the variance inequality on the empty state -/
lemma var_empty (S : Finset (Cp Ln)) :
    θ Ln S ∅ * (1 - θ Ln S ∅) ≤ ∑ j, EI Ln ∅ (fun x => tj Ln S j x * (1 - tj Ln S j x)) := by
  have h := var_tensor (isProd_piM Ln ∅) (ind S) (ind01 S)
  have e : ∀ j, EI Ln ∅ (fun x => tj Ln S j x * (1 - tj Ln S j x)) =
      ex (piM Ln ∅) (fun x => avg id (piM Ln ∅) {j} (ind S) x *
        (1 - avg id (piM Ln ∅) {j} (ind S) x)) := by
    intro j; unfold EI; congr 1; funext x; rw [avg_piM_tj Ln ∅ j (by simp) S x]
  rw [Finset.sum_congr rfl (fun j _ => e j)]; exact h

/-- reindexing pairs (I, j ∈ I) by (J = I \ j, j ∉ J) -/
lemma reindex (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ I ∈ (univ : Finset (Fin n)).powerset, ∑ j ∈ I, F I j =
      ∑ J ∈ (univ : Finset (Fin n)).powerset, ∑ j ∈ univ \ J, F (insert j J) j := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => (univ : Finset (Fin n)).powerset.filter (j ∈ ·))
      (fun I j => by simp),
    Finset.sum_comm' (t' := univ) (s' := fun j => (univ : Finset (Fin n)).powerset.filter (j ∉ ·))
      (fun J j => by simp)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_nbij' (fun I => I.erase j) (fun J => insert j J) ?_ ?_ ?_ ?_ ?_
  · intro I _; simp
  · intro J _; simp
  · intro I hI; simp only [Finset.mem_filter] at hI; exact Finset.insert_erase hI.2
  · intro J hJ; simp only [Finset.mem_filter] at hJ; exact Finset.erase_insert hJ.2
  · intro I hI; simp only [Finset.mem_filter] at hI; rw [Finset.insert_erase hI.2]

/-! ### dimensions and fibre sums with state-dependent multiplicities -/

/-- ∑_{x ∈ S} m(I(x)) ∏_{j ∉ I(x)} r_j = ∑_I (m I ∏_{j ∉ I} r_j N_j) θ_I -/
lemma sum_dims (m : Finset (Fin n) → ℝ) (r : Fin n → ℝ) (S : Finset (Cp Ln)) :
    ∑ x ∈ S, m (trivS x) * ∏ j ∈ univ \ trivS x, r j =
      ∑ I ∈ (univ : Finset (Fin n)).powerset,
        (m I * ∏ j ∈ univ \ I, (r j * NL Ln j)) * θ Ln S I := by
  have h1 : ∑ x ∈ S, m (trivS x) * ∏ j ∈ univ \ trivS x, r j =
      ∑ x, ind S x * (m (trivS x) * ∏ j ∈ univ \ trivS x, r j) := by
    simp only [ind, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, sum_states]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  have h2 : EI Ln I (fun x => ind S x * (m (trivS x) * ∏ j ∈ univ \ trivS x, r j)) =
      EI Ln I (fun x => (m I * ∏ j ∈ univ \ I, r j) * ind S x) := by
    refine EI_congr Ln I (fun x hx => ?_)
    rw [hx]; ring
  rw [h2, EI_mul_left]
  unfold θ NI
  rw [Finset.prod_mul_distrib]; ring

/-- the fibre sum over (j, x) with x j = none, grouped by states -/
lemma sum_fibres (r : Fin n → ℝ) (j : Fin n) (G : Finset (Fin n) → Cp Ln → ℝ) :
    ∑ x ∈ univ.filter (fun x : Cp Ln => x j = none), (∏ i ∈ univ \ trivS x, r i) * G (trivS x) x =
      ∑ I ∈ (univ : Finset (Fin n)).powerset,
        if j ∈ I then (∏ i ∈ univ \ I, (r i * NL Ln i)) * EI Ln I (G I) else 0 := by
  rw [Finset.sum_filter, sum_states]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  by_cases hj : j ∈ I
  · rw [if_pos hj]
    have h2 : EI Ln I (fun x => if x j = none then (∏ i ∈ univ \ trivS x, r i) * G (trivS x) x
        else 0) = EI Ln I (fun x => (∏ i ∈ univ \ I, r i) * G I x) := by
      refine EI_congr Ln I (fun x hx => ?_)
      have : x j = none := by rw [← mem_trivS, hx]; exact hj
      rw [if_pos this, hx]
    rw [h2, EI_mul_left, ← mul_assoc, NI, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl (fun i _ => by ring)
  · rw [if_neg hj]
    have h2 : EI Ln I (fun x => if x j = none then (∏ i ∈ univ \ trivS x, r i) * G (trivS x) x
        else 0) = EI Ln I (fun _ => 0) := by
      refine EI_congr Ln I (fun x hx => ?_)
      have : x j ≠ none := fun h => hj (by rw [← hx, mem_trivS]; exact h)
      rw [if_neg this]
    rw [h2, EI_const, mul_zero]

/-- the whole fibre sum: ∑_j ∑_{x j = none} = ∑_I ∑_{j ∈ I} -/
lemma fibreSum_states (r : Fin n → ℝ) (G : Fin n → Finset (Fin n) → Cp Ln → ℝ) :
    ∑ j, ∑ x ∈ univ.filter (fun x : Cp Ln => x j = none),
        (∏ i ∈ univ \ trivS x, r i) * G j (trivS x) x =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, ∑ j ∈ I,
        (∏ i ∈ univ \ I, (r i * NL Ln i)) * EI Ln I (G j I) := by
  rw [Finset.sum_congr rfl (fun j _ => sum_fibres Ln r j (G j)), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ### Lemma 4 -/

/-- (θ_I - a)_+ -/
def dP (S : Finset (Cp Ln)) (I : Finset (Fin n)) : ℝ := max (θ Ln S I - θ Ln S ∅) 0
/-- (a - θ_I)_+ -/
def dM (S : Finset (Cp Ln)) (I : Finset (Fin n)) : ℝ := max (θ Ln S ∅ - θ Ln S I) 0

lemma dP_add_dM (S : Finset (Cp Ln)) (I : Finset (Fin n)) :
    dP Ln S I + dM Ln S I = |θ Ln S I - θ Ln S ∅| := by
  unfold dP dM
  rcases le_total (θ Ln S I) (θ Ln S ∅) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

lemma dP_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) : 0 ≤ dP Ln S I := le_max_right _ _
lemma dM_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) : 0 ≤ dM Ln S I := le_max_right _ _

/-- Lemma 4, (11): for any positive state weights w -/
theorem lemma4 (w : Finset (Fin n) → ℝ) (hw : ∀ I, 0 < w I) (S : Finset (Cp Ln)) :
    (∑ I ∈ (univ : Finset (Fin n)).powerset, w I * θ Ln S I) *
        Real.log ((∑ I ∈ (univ : Finset (Fin n)).powerset, w I) /
          ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * θ Ln S I) ≤
      ∑ J ∈ (univ : Finset (Fin n)).powerset,
          w J * ∑ j ∈ univ \ J, EI Ln J (fun x => negMulLog (tj Ln S j x)) +
        ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * (dM Ln S I +
          Real.log ((∑ I ∈ (univ : Finset (Fin n)).powerset, w I) / w I) * dP Ln S I) := by
  have h4 := lemma4_real (univ : Finset (Fin n)).powerset w (θ Ln S) (θ Ln S ∅)
    (θ_nonneg Ln S ∅) (fun I _ => hw I) (fun I _ => θ_nonneg Ln S I) (fun I _ => θ_le_one Ln S I)
  have h5 : ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * negMulLog (θ Ln S I) ≤
      ∑ J ∈ (univ : Finset (Fin n)).powerset,
        w J * ∑ j ∈ univ \ J, EI Ln J (fun x => negMulLog (tj Ln S j x)) :=
    Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left (ent_state Ln S I) (hw I).le)
  have e : ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * (max (θ Ln S ∅ - θ Ln S I) 0 +
      Real.log ((∑ I ∈ (univ : Finset (Fin n)).powerset, w I) / w I) *
        max (θ Ln S I - θ Ln S ∅) 0) =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * (dM Ln S I +
        Real.log ((∑ I ∈ (univ : Finset (Fin n)).powerset, w I) / w I) * dP Ln S I) := rfl
  linarith

/-- the T-bracket on the fibre (J ∪ {j}, j): its expectation dominates
z dP + δ dM - (z + δ)|θ_J - a| -/
lemma bracket_bound (S : Finset (Cp Ln)) (J : Finset (Fin n)) (j : Fin n) (hj : j ∉ J)
    (z δ : ℝ) (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    z * dP Ln S (insert j J) + δ * dM Ln S (insert j J) - (z + δ) * |θ Ln S J - θ Ln S ∅| ≤
      EI Ln (insert j J) (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) ∧
    0 ≤ EI Ln (insert j J) (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) := by
  set I := insert j J with hI
  set A := EI Ln I (fun x => ind S x * tj Ln S j x) with hA
  set B := EI Ln I (tj Ln S j) with hBdef
  have hB : B = θ Ln S J := by
    rw [hBdef, hI, EI_insert Ln J j _ (fun x v => tj_update Ln S j x v), EI_tj Ln J j hj S]
  have hE : EI Ln I (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) =
      z * (θ Ln S I - A) + δ * (B - A) := by
    have e : (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) =
        fun x => (z * ind S x + δ * tj Ln S j x) - (z + δ) * (ind S x * tj Ln S j x) := by
      funext x; ring
    rw [e, EI_sub, EI_add, EI_mul_left, EI_mul_left, EI_mul_left]
    unfold θ; ring
  have hAθ : A ≤ θ Ln S I := EI_mono Ln I (fun x _ => by
    have := tj_le_one Ln S j x; have := ind_nonneg S x; nlinarith)
  have hAB : A ≤ B := EI_mono Ln I (fun x _ => by
    have := tj_nonneg Ln S j x; have := ind_le_one S x; nlinarith)
  have hdP : dP Ln S I ≤ (θ Ln S I - A) + |B - θ Ln S ∅| := by
    unfold dP
    refine max_le ?_ (by linarith [abs_nonneg (B - θ Ln S ∅)])
    linarith [le_abs_self (B - θ Ln S ∅)]
  have hdM : dM Ln S I ≤ (B - A) + |B - θ Ln S ∅| := by
    unfold dM
    refine max_le ?_ (by linarith [abs_nonneg (B - θ Ln S ∅)])
    linarith [neg_abs_le (B - θ Ln S ∅)]
  rw [hE, ← hB]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hdP hz
    have h2 := mul_le_mul_of_nonneg_left hdM hδ
    nlinarith
  · nlinarith

end St
end EntAux
end SpherePack
