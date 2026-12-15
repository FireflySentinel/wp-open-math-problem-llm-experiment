import SpherePack.EntTensor
import SpherePack.EntReal

/-!
# States and the entropy bound of the proof of Proposition 4.3 ((4.8)) for an arbitrary family of line sets

Components are (j : Fin n) → Option (Ln j); the state of x is the set of j with x j = none.
Everything here is independent of how the multiplicities depend on the state.

The entropy bound `lemma4` is proved as in the proof of Proposition 4.3: the entropy inequality for product
probabilities is applied once, on the product of the uniform lines with one further coordinate, the
state `I` drawn with probability `w_I / W`.  With `f_I(ω)` the indicator that `ω` with its lines at
`I` replaced by zero lies in `S`, and `g = f_∅`, this gives
`c log(W/c) ≤ ∑_I w_I ∑_{j ∉ I} E φ(t_{I,j}) + E[v log(W/v)]`, `v = ∑_I w_I f_I`, and pointwise
`v log(W/v) ≤ ∑_{I ≠ ∅} w_I [log(W/w_I) f_I (1 - g) + (1 - f_I) g]`.
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace EntAux
namespace St

variable {n : ℕ} (Ln : Fin n → Type) [∀ j, Fintype (Ln j)] [∀ j, DecidableEq (Ln j)]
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

/-! ### Replacing the lines of a set of coordinates by zero -/

variable {Ln}

/-- `x` with its lines at `I` replaced by `none` -/
def setN (I : Finset (Fin n)) (x : Cp Ln) : Cp Ln := fun j => if j ∈ I then none else x j

lemma setN_empty (x : Cp Ln) : setN ∅ x = x := by funext j; simp [setN]

lemma setN_update_mem {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) (x : Cp Ln)
    (v : Option (Ln j)) : setN I (Function.update x j v) = setN I x := by
  funext i
  by_cases hi : i ∈ I
  · simp [setN, hi]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [setN, hi, Function.update_of_ne hij]

lemma setN_insert (I : Finset (Fin n)) (j : Fin n) (x : Cp Ln) :
    setN (insert j I) x = setN I (setN {j} x) := by
  funext i
  by_cases h1 : i = j
  · subst h1; simp [setN]
  · by_cases h2 : i ∈ I <;> simp [setN, h1, h2]

/-- for `j ∉ J`, the line at `j` of `setN (insert j J) x` can be changed before or after -/
lemma update_setN_insert {J : Finset (Fin n)} {j : Fin n} (hj : j ∉ J) (x : Cp Ln)
    (v : Option (Ln j)) :
    Function.update (setN (insert j J) x) j v = setN J (Function.update x j v) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [setN, hj]
  · simp [setN, Finset.mem_insert, hij, Function.update_of_ne hij]

variable (Ln)

lemma EI_setN_single (K : Finset (Fin n)) (j : Fin n) (H : Cp Ln → ℝ) :
    EI Ln K (fun x => H (setN {j} x)) = EI Ln (insert j K) H := by
  refine (EI_insert Ln K j (fun x => H (setN {j} x))
    (fun x v => by rw [setN_update_mem (Finset.mem_singleton_self j)])).symm.trans ?_
  refine EI_congr Ln _ (fun x hx => ?_)
  have hxj : x j = none := by rw [← mem_trivS, hx]; exact Finset.mem_insert_self j K
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi; simp [setN, hxj]
  · simp [setN, hi]

/-- the uniform probability on the components of state `K ∪ I` is the image of that of state `K`
under `setN I` -/
lemma EI_setN (I : Finset (Fin n)) : ∀ (K : Finset (Fin n)) (H : Cp Ln → ℝ),
    EI Ln K (fun x => H (setN I x)) = EI Ln (K ∪ I) H := by
  induction I using Finset.induction_on with
  | empty => intro K H; simp [setN_empty]
  | @insert j I _ ih =>
    intro K H
    simp only [setN_insert]
    rw [EI_setN_single Ln K j (fun y => H (setN I y)), ih]
    congr 1
    ext i; simp only [Finset.mem_union, Finset.mem_insert]; tauto

lemma EI_sum {ι : Type*} (s : Finset ι) (K : Finset (Fin n)) (F : ι → Cp Ln → ℝ) :
    EI Ln K (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, EI Ln K (F i) := by
  unfold EI ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-! ### The indicators `f_I` -/

variable {Ln}

/-- `f_I(x)`: whether `x` with its lines at `I` replaced by zero lies in `S` -/
def fI (S : Finset (Cp Ln)) (I : Finset (Fin n)) (x : Cp Ln) : ℝ := ind S (setN I x)

lemma fI01 (S : Finset (Cp Ln)) (I : Finset (Fin n)) (x : Cp Ln) : fI S I x = 0 ∨ fI S I x = 1 :=
  ind01 S _

lemma fI_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) (x : Cp Ln) : 0 ≤ fI S I x :=
  ind_nonneg S _

lemma fI_le_one (S : Finset (Cp Ln)) (I : Finset (Fin n)) (x : Cp Ln) : fI S I x ≤ 1 :=
  ind_le_one S _

lemma fI_empty (S : Finset (Cp Ln)) (x : Cp Ln) : fI S ∅ x = ind S x := by
  simp [fI, setN_empty]

variable (Ln)

lemma EI_fI (S : Finset (Cp Ln)) (I : Finset (Fin n)) : EI Ln ∅ (fI S I) = θ Ln S I := by
  have h := EI_setN Ln I ∅ (ind S)
  rw [Finset.empty_union] at h
  exact h

/-- `E[f_I (1 - g)]` with `g = f_∅` -/
def dP (S : Finset (Cp Ln)) (I : Finset (Fin n)) : ℝ := EI Ln ∅ (fun x => fI S I x * (1 - ind S x))
/-- `E[(1 - f_I) g]` -/
def dM (S : Finset (Cp Ln)) (I : Finset (Fin n)) : ℝ := EI Ln ∅ (fun x => (1 - fI S I x) * ind S x)
/-- `E|f_I - g|` -/
def Dl (S : Finset (Cp Ln)) (I : Finset (Fin n)) : ℝ := EI Ln ∅ (fun x => |fI S I x - ind S x|)

lemma dP_add_dM (S : Finset (Cp Ln)) (I : Finset (Fin n)) :
    dP Ln S I + dM Ln S I = Dl Ln S I := by
  unfold dP dM Dl
  rw [← EI_add]
  congr 1; funext x
  rcases fI01 S I x with h | h <;> rcases ind01 S x with h' | h' <;> rw [h, h'] <;> norm_num

lemma dP_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) : 0 ≤ dP Ln S I :=
  EI_nonneg Ln ∅ (fun x => mul_nonneg (fI_nonneg S I x) (by linarith [ind_le_one S x]))

lemma dM_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) : 0 ≤ dM Ln S I :=
  EI_nonneg Ln ∅ (fun x => mul_nonneg (by linarith [fI_le_one S I x]) (ind_nonneg S x))

lemma Dl_nonneg (S : Finset (Cp Ln)) (I : Finset (Fin n)) : 0 ≤ Dl Ln S I :=
  EI_nonneg Ln ∅ (fun x => abs_nonneg _)

lemma dP_empty (S : Finset (Cp Ln)) : dP Ln S ∅ = 0 := by
  unfold dP
  have e : (fun x => fI S ∅ x * (1 - ind S x)) = fun _ => (0 : ℝ) := by
    funext x; rw [fI_empty]; rcases ind01 S x with h | h <;> rw [h] <;> norm_num
  rw [e, EI_const]

lemma dM_empty (S : Finset (Cp Ln)) : dM Ln S ∅ = 0 := by
  unfold dM
  have e : (fun x => (1 - fI S ∅ x) * ind S x) = fun _ => (0 : ℝ) := by
    funext x; rw [fI_empty]; rcases ind01 S x with h | h <;> rw [h] <;> norm_num
  rw [e, EI_const]

lemma Dl_empty (S : Finset (Cp Ln)) : Dl Ln S ∅ = 0 := by
  unfold Dl
  have e : (fun x => |fI S ∅ x - ind S x|) = fun _ => (0 : ℝ) := by
    funext x; rw [fI_empty, sub_self, abs_zero]
  rw [e, EI_const]

/-- `|θ_I - a| ≤ E|f_I - g|` -/
lemma abs_θ_sub_le_Dl (S : Finset (Cp Ln)) (I : Finset (Fin n)) :
    |θ Ln S I - θ Ln S ∅| ≤ Dl Ln S I := by
  have e : θ Ln S I - θ Ln S ∅ = EI Ln ∅ (fun x => fI S I x - ind S x) := by
    rw [EI_sub, EI_fI]; rfl
  have h1 := EI_mono Ln ∅ (F := fun x => fI S I x - ind S x) (G := fun x => |fI S I x - ind S x|)
    (fun x _ => le_abs_self _)
  have h2 := EI_mono Ln ∅ (F := fun x => (-1) * |fI S I x - ind S x|)
    (G := fun x => fI S I x - ind S x) (fun x _ => by linarith [neg_abs_le (fI S I x - ind S x)])
  rw [EI_mul_left] at h2
  rw [e]
  exact abs_le.2 ⟨by unfold Dl; linarith, h1⟩

/-! ### The entropy bound ((4.8) and the bound for `v log(W/v)`) -/

/-- the coordinates of the extended product space: the state at `none`, the lines at `some j` -/
def Bx : Option (Fin n) → Type
  | none => Finset (Fin n)
  | some j => Option (Ln j)

variable {Ln}

instance instFintypeBx : ∀ i, Fintype (Bx Ln i)
  | none => inferInstanceAs (Fintype (Finset (Fin n)))
  | some j => inferInstanceAs (Fintype (Option (Ln j)))

instance instDecEqBx : ∀ i, DecidableEq (Bx Ln i)
  | none => inferInstanceAs (DecidableEq (Finset (Fin n)))
  | some j => inferInstanceAs (DecidableEq (Option (Ln j)))

/-- the state coordinate -/
def zI (z : ∀ i, Bx Ln i) : Finset (Fin n) := z none

/-- the line coordinates, as a component -/
def xl (z : ∀ i, Bx Ln i) : Cp Ln := fun j => z (some j)

lemma zI_update_none (z : ∀ i, Bx Ln i) (I : Bx Ln none) : zI (Function.update z none I) = I :=
  Function.update_self none I z

lemma xl_update_none (z : ∀ i, Bx Ln i) (I : Bx Ln none) : xl (Function.update z none I) = xl z := by
  funext j; exact Function.update_of_ne (Option.some_ne_none j) I z

lemma zI_update_some (z : ∀ i, Bx Ln i) (j : Fin n) (u : Bx Ln (some j)) :
    zI (Function.update z (some j) u) = zI z :=
  Function.update_of_ne (Option.some_ne_none j).symm u z

lemma xl_update_some (z : ∀ i, Bx Ln i) (j : Fin n) (u : Bx Ln (some j)) :
    xl (Function.update z (some j) u) = Function.update (xl z) j u := by
  funext i
  by_cases h : i = j
  · subst h
    exact (Function.update_self (some i) u z).trans (Function.update_self i u (xl z)).symm
  · have h' : some i ≠ some j := fun e => h (Option.some_injective _ e)
    have e2 : Function.update (xl z) j u i = xl z i := Function.update_of_ne h _ _
    rw [e2]
    exact Function.update_of_ne h' u z

variable (Ln)

/-- the factors of the product probability on the extended space: `w_I / W` on the state,
uniform lines -/
def prX (w : Finset (Fin n) → ℝ) (W : ℝ) : (i : Option (Fin n)) → Bx Ln i → ℝ
  | none => fun I => w I / W
  | some j => fun v => piF Ln ∅ j v

lemma prX_none (w : Finset (Fin n) → ℝ) (W : ℝ) (I : Bx Ln none) : prX Ln w W none I = w I / W :=
  rfl

lemma prX_some (w : Finset (Fin n) → ℝ) (W : ℝ) (j : Fin n) (v : Bx Ln (some j)) :
    prX Ln w W (some j) v = piF Ln ∅ j v := rfl

lemma sum_Bx_none (F : Finset (Fin n) → ℝ) :
    ∑ I : Bx Ln none, F I = ∑ I ∈ (univ : Finset (Fin n)).powerset, F I := by
  rw [Finset.powerset_univ]; rfl

lemma sum_Bx_some (j : Fin n) (F : Option (Ln j) → ℝ) :
    ∑ u : Bx Ln (some j), F u = ∑ u : Option (Ln j), F u := rfl

lemma prX_nonneg (w : Finset (Fin n) → ℝ) (W : ℝ) (hw : ∀ I, 0 ≤ w I) (hW : 0 ≤ W) :
    ∀ i v, 0 ≤ prX Ln w W i v
  | none, I => div_nonneg (hw I) hW
  | some j, v => piF_nonneg Ln ∅ j v

lemma prX_sum (w : Finset (Fin n) → ℝ) (hW : ∑ I ∈ (univ : Finset (Fin n)).powerset, w I ≠ 0) :
    ∀ i, ∑ v, prX Ln w (∑ I ∈ (univ : Finset (Fin n)).powerset, w I) i v = 1
  | none => by
      simp only [prX_none]
      rw [sum_Bx_none Ln (fun I => w I / ∑ I ∈ (univ : Finset (Fin n)).powerset, w I),
        ← Finset.sum_div, div_self hW]
  | some j => by
      simp only [prX_some]
      rw [sum_Bx_some Ln j (fun v => piF Ln ∅ j v)]
      exact piF_sum Ln ∅ j

/-- expectations on the extended space -/
lemma ex_X (w : Finset (Fin n) → ℝ) (W : ℝ) (G : Finset (Fin n) → Cp Ln → ℝ) :
    ex (prodM (prX Ln w W)) (fun z => G (zI z) (xl z)) =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, w I / W * EI Ln ∅ (G I) := by
  unfold ex
  rw [Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Bx Ln)) _
    (fun p => (w p.1 / W * ∏ j, piF Ln ∅ j (p.2 j)) * G p.1 (fun j => p.2 j)) (fun z => ?_)]
  · rw [Fintype.sum_prod_type]
    refine (sum_Bx_none Ln (fun I => ∑ y : (∀ j, Bx Ln (some j)),
      (w I / W * ∏ j, piF Ln ∅ j (y j)) * G I (fun j => y j))).trans ?_
    refine Finset.sum_congr rfl (fun I _ => ?_)
    unfold EI ex piM prodM
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  · simp only [prodM, Fintype.prod_option, Equiv.piOptionEquivProd_apply]
    rfl

/-- conditional expectation over the state coordinate -/
lemma avg_X_none (w : Finset (Fin n) → ℝ) (W : ℝ) (h1 : ∀ i, ∑ v, prX Ln w W i v = 1)
    (F : Finset (Fin n) → Cp Ln → ℝ) (z : ∀ i, Bx Ln i) :
    avg id (prodM (prX Ln w W)) {none} (fun z => F (zI z) (xl z)) z =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, w I / W * F I (xl z) := by
  rw [avg_prodM_single (prX Ln w W) h1 none]
  simp only [zI_update_none, xl_update_none, prX_none]
  exact sum_Bx_none Ln (fun I => w I / W * F I (xl z))

/-- conditional expectation over the line coordinate `j` -/
lemma avg_X_some (w : Finset (Fin n) → ℝ) (W : ℝ) (h1 : ∀ i, ∑ v, prX Ln w W i v = 1)
    (j : Fin n) (F : Finset (Fin n) → Cp Ln → ℝ) (z : ∀ i, Bx Ln i) :
    avg id (prodM (prX Ln w W)) {some j} (fun z => F (zI z) (xl z)) z =
      ∑ v : Option (Ln j), piF Ln ∅ j v * F (zI z) (Function.update (xl z) j v) := by
  rw [avg_prodM_single (prX Ln w W) h1 (some j)]
  simp only [zI_update_some, xl_update_some, prX_some]
  rfl

/-- `W φ(c / W) = c log (W / c)` -/
lemma mul_negMulLog_div (W c : ℝ) (hW : 0 < W) : W * negMulLog (c / W) = c * Real.log (W / c) := by
  have e : Real.log (W / c) = -Real.log (c / W) := by rw [← Real.log_inv, inv_div]
  rw [e, negMulLog]
  field_simp

/-- the pointwise bound on `v log(W/v)` -/
lemma vlog_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (hw : ∀ i ∈ s, 0 < w i) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∑ i ∈ s, w i * f i) * Real.log ((∑ i ∈ s, w i) / ∑ i ∈ s, w i * f i) ≤
      ∑ i ∈ s, w i * (Real.log ((∑ i ∈ s, w i) / w i) * (f i * (1 - f i0)) + (1 - f i) * f i0) := by
  set W := ∑ i ∈ s, w i with hWdef
  set v := ∑ i ∈ s, w i * f i with hvdef
  have hf0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => by rcases hf i hi with h | h <;> rw [h] <;> norm_num
  have hwW : ∀ i ∈ s, w i ≤ W := fun i hi =>
    Finset.single_le_sum (f := w) (fun k hk => (hw k hk).le) hi
  have hWp : 0 < W := lt_of_lt_of_le (hw i0 hi0) (hwW i0 hi0)
  have hv0 : 0 ≤ v := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (hf0 i hi))
  rcases hf i0 hi0 with hg | hg
  · -- `g = 0`: every selected state has `w_I ≤ v`
    rw [hg]
    have e : ∀ i ∈ s, w i * (Real.log (W / w i) * (f i * (1 - 0)) + (1 - f i) * 0) =
        w i * f i * Real.log (W / w i) := fun i _ => by ring
    rw [Finset.sum_congr rfl e]
    rcases eq_or_lt_of_le hv0 with hv | hv
    · rw [← hv, zero_mul]
      refine Finset.sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (hw i hi).le (hf0 i hi)) ?_)
      exact Real.log_nonneg ((one_le_div (hw i hi)).2 (hwW i hi))
    · rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => ?_)
      rcases hf i hi with h | h
      · rw [h]; simp
      · rw [h, mul_one]
        have hwv : w i ≤ v := by
          have := Finset.single_le_sum (f := fun k => w k * f k)
            (fun k hk => mul_nonneg (hw k hk).le (hf0 k hk)) hi
          simpa [h] using this
        refine mul_le_mul_of_nonneg_left ?_ (hw i hi).le
        exact Real.log_le_log (div_pos hWp hv) (div_le_div_of_nonneg_left hWp.le (hw i hi) hwv)
  · -- `g = 1`: `v log(W/v) ≤ W - v`
    rw [hg]
    have e : ∀ i ∈ s, w i * (Real.log (W / w i) * (f i * (1 - 1)) + (1 - f i) * 1) =
        w i - w i * f i := fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
    have hvp : 0 < v := by
      have := Finset.single_le_sum (f := fun k => w k * f k)
        (fun k hk => mul_nonneg (hw k hk).le (hf0 k hk)) hi0
      simp only [hg, mul_one] at this
      exact lt_of_lt_of_le (hw i0 hi0) this
    have hl := Real.log_le_sub_one_of_pos (div_pos hWp hvp)
    have := mul_le_mul_of_nonneg_left hl hvp.le
    rw [mul_sub, mul_div_cancel₀ _ hvp.ne', mul_one] at this
    linarith

/-- (4.8) combined with the bound for `v log(W/v)` (proof of Proposition 4.3): for any positive state
weights `w` -/
theorem lemma4 (w : Finset (Fin n) → ℝ) (hw : ∀ I, 0 < w I) (S : Finset (Cp Ln)) :
    (∑ I ∈ (univ : Finset (Fin n)).powerset, w I * θ Ln S I) *
        Real.log ((∑ I ∈ (univ : Finset (Fin n)).powerset, w I) /
          ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * θ Ln S I) ≤
      ∑ J ∈ (univ : Finset (Fin n)).powerset,
          w J * ∑ j ∈ univ \ J, EI Ln J (fun x => negMulLog (tj Ln S j x)) +
        ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * (dM Ln S I +
          Real.log ((∑ I ∈ (univ : Finset (Fin n)).powerset, w I) / w I) * dP Ln S I) := by
  set W := ∑ I ∈ (univ : Finset (Fin n)).powerset, w I with hWdef
  have hWp : 0 < W := Finset.sum_pos (fun I _ => hw I) ⟨∅, Finset.empty_mem_powerset _⟩
  have h1 := prX_sum Ln w hWp.ne'
  have hμ : IsProd (id : Option (Fin n) → Option (Fin n)) (prodM (prX Ln w W)) :=
    isProd_prodM id _ (prX_nonneg Ln w W (fun I => (hw I).le) hWp.le) h1
  -- the event on the extended space
  have hT := ent_tensor hμ (fun z => fI S (zI z) (xl z)) (fun z => fI01 S _ _)
  rw [Fintype.sum_option] at hT
  -- its probability
  have hE : ex (prodM (prX Ln w W)) (fun z => fI S (zI z) (xl z)) =
      (∑ I ∈ (univ : Finset (Fin n)).powerset, w I * θ Ln S I) / W := by
    rw [ex_X Ln w W (fun I x => fI S I x), Finset.sum_div]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [EI_fI]; ring
  -- the state coordinate
  set v : Cp Ln → ℝ := fun x => ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * fI S I x with hv
  have hN : ex (prodM (prX Ln w W)) (fun z => negMulLog
        (avg id (prodM (prX Ln w W)) {none} (fun z => fI S (zI z) (xl z)) z)) =
      EI Ln ∅ (fun x => negMulLog (v x / W)) := by
    have e : ∀ z, negMulLog (avg id (prodM (prX Ln w W)) {none} (fun z => fI S (zI z) (xl z)) z) =
        (fun (_ : Finset (Fin n)) x => negMulLog (v x / W)) (zI z) (xl z) := by
      intro z
      rw [avg_X_none Ln w W h1 (fun I x => fI S I x)]
      congr 1
      rw [hv, Finset.sum_div]
      exact Finset.sum_congr rfl (fun I _ => by ring)
    simp only [e]
    rw [ex_X Ln w W (fun _ x => negMulLog (v x / W)), ← Finset.sum_mul, ← Finset.sum_div, ← hWdef,
      div_self hWp.ne', one_mul]
  -- the line coordinates
  have hS : ∀ j, ex (prodM (prX Ln w W)) (fun z => negMulLog
        (avg id (prodM (prX Ln w W)) {some j} (fun z => fI S (zI z) (xl z)) z)) =
      ∑ I ∈ (univ : Finset (Fin n)).powerset, w I / W *
        (if j ∈ I then 0 else EI Ln I (fun x => negMulLog (tj Ln S j x))) := by
    intro j
    have e : ∀ z, negMulLog (avg id (prodM (prX Ln w W)) {some j}
          (fun z => fI S (zI z) (xl z)) z) =
        (fun I x => if j ∈ I then 0 else negMulLog (tj Ln S j (setN I x))) (zI z) (xl z) := by
      intro z
      rw [avg_X_some Ln w W h1 j (fun I x => fI S I x)]
      dsimp only
      by_cases hj : j ∈ zI z
      · rw [if_pos hj]
        have e2 : ∀ u : Option (Ln j), fI S (zI z) (Function.update (xl z) j u) = fI S (zI z) (xl z) :=
          fun u => by unfold fI; rw [setN_update_mem hj]
        simp only [e2]
        rw [← Finset.sum_mul, piF_sum, one_mul]
        rcases fI01 S (zI z) (xl z) with h | h <;> rw [h] <;> simp
      · rw [if_neg hj]
        congr 1
        rw [← avg_piM_tj Ln ∅ j (Finset.notMem_empty j) S, avg_piM]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        unfold fI
        congr 2
        funext i
        by_cases hij : i = j
        · subst hij; simp [setN, hj]
        · simp [setN, Function.update_of_ne hij]
    simp only [e]
    rw [ex_X Ln w W (fun I x => if j ∈ I then 0 else negMulLog (tj Ln S j (setN I x)))]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    congr 1
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte]; exact EI_const Ln ∅ 0
    · simp only [hj, ↓reduceIte]
      have := EI_setN Ln I ∅ (fun x => negMulLog (tj Ln S j x))
      rw [Finset.empty_union] at this
      exact this
  rw [hE, hN] at hT
  simp only [hS] at hT
  -- multiply by `W`
  have hT2 := mul_le_mul_of_nonneg_left hT hWp.le
  rw [mul_negMulLog_div W _ hWp, mul_add] at hT2
  -- the line terms
  have hL : W * ∑ j, ∑ I ∈ (univ : Finset (Fin n)).powerset, w I / W *
        (if j ∈ I then 0 else EI Ln I (fun x => negMulLog (tj Ln S j x))) =
      ∑ J ∈ (univ : Finset (Fin n)).powerset,
        w J * ∑ j ∈ univ \ J, EI Ln J (fun x => negMulLog (tj Ln S j x)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hWp.ne', Finset.sum_ite,
      Finset.sum_const_zero, zero_add]
    congr 2
    ext j; simp
  -- the state term
  have hV : W * EI Ln ∅ (fun x => negMulLog (v x / W)) ≤
      ∑ I ∈ (univ : Finset (Fin n)).powerset, w I * (dM Ln S I + Real.log (W / w I) * dP Ln S I) := by
    rw [← EI_mul_left]
    have hpt : ∀ x, W * negMulLog (v x / W) ≤ ∑ I ∈ (univ : Finset (Fin n)).powerset,
        w I * (Real.log (W / w I) * (fI S I x * (1 - ind S x)) + (1 - fI S I x) * ind S x) := by
      intro x
      rw [mul_negMulLog_div W _ hWp]
      have h := vlog_le (univ : Finset (Fin n)).powerset w (fun I => fI S I x) ∅
        (Finset.empty_mem_powerset _) (fun I _ => hw I) (fun I _ => fI01 S I x)
      simp only [fI_empty] at h
      exact h
    refine (EI_mono Ln ∅ (fun x _ => hpt x)).trans (le_of_eq ?_)
    rw [EI_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [EI_mul_left, EI_add, EI_mul_left]
    unfold dP dM
    ring
  linarith [hL, hV]

/-- the T-bracket on the fibre `(J ∪ {j}, j)`: its expectation dominates
`z E[f_I (1 - g)] + δ E[(1 - f_I) g] - (z + δ) E|f_J - g|` -/
lemma bracket_bound (S : Finset (Cp Ln)) (J : Finset (Fin n)) (j : Fin n) (hj : j ∉ J)
    (z δ : ℝ) (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    z * dP Ln S (insert j J) + δ * dM Ln S (insert j J) - (z + δ) * Dl Ln S J ≤
      EI Ln (insert j J) (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) ∧
    0 ≤ EI Ln (insert j J) (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) := by
  set I := insert j J with hI
  have hjI : j ∈ I := Finset.mem_insert_self j J
  have hμ := isProd_piM Ln ∅
  -- `t_{J,j}` is the average of `f_J` along the line at `j`
  have ht : ∀ x, avg id (piM Ln ∅) {j} (fI S J) x = tj Ln S j (setN I x) := by
    intro x
    rw [avg_piM, ← avg_piM_tj Ln ∅ j (Finset.notMem_empty j) S, avg_piM]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hI, update_setN_insert hj]; rfl
  -- `f_I` does not depend on the line at `j`
  have hG : ∀ ω y, fI S I (mrg id {j} ω y) = fI S I ω := by
    intro ω y; unfold fI; rw [mrg_id_single, setN_update_mem hjI]
  have hprod : EI Ln ∅ (fun x => fI S I x * tj Ln S j (setN I x)) =
      EI Ln ∅ (fun x => fI S I x * fI S J x) := by
    have h := ex_mul hμ {j} (fI S J) (fI S I) hG
    unfold EI
    simp only [ht] at h
    rw [show (fun x => fI S I x * tj Ln S j (setN I x)) = fun x => tj Ln S j (setN I x) * fI S I x
      from funext fun x => mul_comm _ _, ← h]
    exact congrArg _ (funext fun x => mul_comm _ _)
  have hmean : EI Ln ∅ (fun x => tj Ln S j (setN I x)) = EI Ln ∅ (fI S J) := by
    unfold EI
    rw [← ex_avg hμ {j} (fI S J)]
    exact congrArg _ (funext fun x => (ht x).symm)
  -- the bracket in terms of `f_I` and `f_J`
  have hE : EI Ln I (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x) =
      EI Ln ∅ (fun x => z * fI S I x * (1 - fI S J x) + δ * (1 - fI S I x) * fI S J x) := by
    have h := EI_setN Ln I ∅ (fun x => z * ind S x * (1 - tj Ln S j x) + δ * (1 - ind S x) * tj Ln S j x)
    rw [Finset.empty_union] at h
    rw [← h]
    have e1 : (fun x => z * ind S (setN I x) * (1 - tj Ln S j (setN I x)) +
        δ * (1 - ind S (setN I x)) * tj Ln S j (setN I x)) =
        fun x => (z * fI S I x + δ * tj Ln S j (setN I x)) -
          (z + δ) * (fI S I x * tj Ln S j (setN I x)) := by
      funext x; unfold fI; ring
    have e2 : (fun x => z * fI S I x * (1 - fI S J x) + δ * (1 - fI S I x) * fI S J x) =
        fun x => (z * fI S I x + δ * fI S J x) - (z + δ) * (fI S I x * fI S J x) := by
      funext x; ring
    rw [e1, e2]
    simp only [EI_sub, EI_add, EI_mul_left]
    rw [hprod, hmean]
  -- replacing `f_J` by `g`
  have hpt : ∀ x, z * (fI S I x * (1 - ind S x)) + δ * ((1 - fI S I x) * ind S x) -
        (z + δ) * |fI S J x - ind S x| ≤
      z * fI S I x * (1 - fI S J x) + δ * (1 - fI S I x) * fI S J x := by
    intro x
    rcases fI01 S I x with h1 | h1 <;> rcases fI01 S J x with h2 | h2 <;>
      rcases ind01 S x with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num <;> linarith
  constructor
  · rw [hE]
    refine le_trans (le_of_eq ?_) (EI_mono Ln ∅ (fun x _ => hpt x))
    unfold dP dM Dl
    simp only [EI_sub, EI_add, EI_mul_left]
  · refine EI_nonneg Ln _ (fun x => add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg hz (ind_nonneg S x)) (by linarith [tj_le_one Ln S j x])
    · exact mul_nonneg (mul_nonneg hδ (by linarith [ind_le_one S x])) (tj_nonneg Ln S j x)

end St
end EntAux
end SpherePack
