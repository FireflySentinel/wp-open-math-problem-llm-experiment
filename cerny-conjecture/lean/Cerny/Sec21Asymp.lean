import Cerny.AsymBase

/-!
# Section 2.1, asymptotic form
-/

open Filter Topology Finset

namespace Cerny

universe u

/-! ### Finite lemmas -/

section Finite

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

lemma Mdeg_le (a : ℕ) : Mdeg δ a ≤ Fintype.card Q := by
  classical
  unfold Mdeg
  apply Finset.sup_le
  intro q _
  unfold degE
  exact (card_filter_le _ _).trans_eq card_univ

/-- One round of Section 2.1: if S is not compressed within V steps and
U + 2 l N ≤ V, then 2 U N |S| ≤ 2 n³ + 3 n² N D(l) + 2 U N |W_V \ W_l|. -/
theorem round_core (hsc : StronglyConnected δ) (hsync : Synchronizing δ) [Nonempty Q]
    {S : Finset Q} (hS2 : 2 ≤ S.card) {V l U N : ℕ}
    (hS : ∀ w : List α, w.length ≤ V → (img δ S w).card = S.card)
    (hl : Fintype.card Q - 1 ≤ l) (hN : 1 ≤ N) (hUV : U + 2 * l * N ≤ V) :
    2 * U * N * S.card ≤ 2 * Fintype.card Q ^ 3 + 3 * Fintype.card Q ^ 2 * N * Dmax δ l +
      2 * U * N * (Wset δ S V \ Wset δ S l).card := by
  classical
  set n := Fintype.card Q with hn
  obtain ⟨i, hi, hdrop⟩ := exists_small_drop (fun j => n - Mdeg δ (U + 2 * l * j))
    (fun j => by
      have := Mdeg_mono (δ := δ) (show U + 2 * l * j ≤ U + 2 * l * (j + 1) by nlinarith)
      omega)
    N n hN (by omega)
  have e2 : U + 2 * l * i + 2 * l = U + 2 * l * (i + 1) := by ring
  have huV : U + 2 * l * i + 2 * l ≤ V := by
    rw [e2]; have : 2 * l * (i + 1) ≤ 2 * l * N := Nat.mul_le_mul_left _ hi; omega
  have hDl : ∀ w : List α, w.length ≤ l → defi δ w ≤ Dmax δ l := fun w hw => le_Dmax hw
  have h21 := step21 hsc hS huV hl hDl
  have hE := edges_Mdeg hsync hS2 hS huV
  have hM0 := Mdeg_mono (δ := δ) (show U + 2 * l * i ≤ U + 2 * l * i + 2 * l by omega)
  have hMle := Mdeg_le (δ := δ) (U + 2 * l * i + 2 * l)
  have hWsub : (Wset δ S (U + 2 * l * i + 2 * l) \ Wset δ S l).card ≤
      (Wset δ S V \ Wset δ S l).card :=
    card_le_card (sdiff_subset_sdiff (Wset_mono S huV) le_rfl)
  have hSn : S.card ≤ n := card_le_univ S
  rw [e2] at h21 hE hM0 hMle hWsub
  set M0 := Mdeg δ (U + 2 * l * i) with hM0def
  set M1 := Mdeg δ (U + 2 * l * (i + 1)) with hM1def
  set X' := (Wset δ S (U + 2 * l * (i + 1)) \ Wset δ S l).card with hX'
  set X := (Wset δ S V \ Wset δ S l).card with hX
  set D := Dmax δ l with hD
  set σ := S.card with hσ
  obtain ⟨Δ, hΔ⟩ := Nat.exists_eq_add_of_le hM0
  have e3 : n - M0 - (n - M1) = Δ := by omega
  rw [e3] at hdrop
  have e4 : M1 + 2 * D - M0 = Δ + 2 * D := by omega
  rw [e4] at h21
  -- Claim 1: σ M1 ≤ 2 n Δ + 3 n D + M1 X
  have c1 : σ * M1 ≤ 2 * n * Δ + 3 * n * D + M1 * X := by
    have a1 : σ * M1 = σ * M0 + σ * Δ := by rw [hΔ]; ring
    have a2 : σ * D ≤ n * D := Nat.mul_le_mul_right _ hSn
    have a3 : σ * Δ ≤ n * Δ := Nat.mul_le_mul_right _ hSn
    have a4 : M1 * X' ≤ M1 * X := Nat.mul_le_mul_left _ hWsub
    have a5 : n * (Δ + 2 * D) = n * Δ + 2 * (n * D) := by ring
    rw [a5] at h21
    nlinarith
  -- Claim 2
  have c2 : N * (σ * M1) ≤ 2 * n * n + 3 * n * N * D + N * M1 * X := by
    have b1 := Nat.mul_le_mul_left N c1
    have b2 : N * (2 * n * Δ) = 2 * n * (N * Δ) := by ring
    have b3 : 2 * n * (N * Δ) ≤ 2 * n * n := Nat.mul_le_mul_left _ hdrop
    have b4 : N * (2 * n * Δ + 3 * n * D + M1 * X) =
        N * (2 * n * Δ) + 3 * n * N * D + N * M1 * X := by ring
    omega
  -- Claim 3
  have c3 : N * M1 * (σ - X) ≤ 2 * n * n + 3 * n * N * D := by
    rcases le_or_gt σ X with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · obtain ⟨Y, hY⟩ := Nat.exists_eq_add_of_le h.le
      have : σ - X = Y := by omega
      rw [this]
      have e5 : N * (σ * M1) = N * M1 * Y + N * M1 * X := by rw [hY]; ring
      omega
  -- Claim 4
  have c4 : 2 * U ≤ n * M1 := by
    have : U ≤ U + 2 * l * (i + 1) := Nat.le_add_right _ _
    rw [← hn] at hE
    omega
  have c5 : 2 * U * N * (σ - X) ≤ 2 * n ^ 3 + 3 * n ^ 2 * N * D := by
    calc 2 * U * N * (σ - X) = 2 * U * (N * (σ - X)) := by ring
      _ ≤ n * M1 * (N * (σ - X)) := Nat.mul_le_mul_right _ c4
      _ = n * (N * M1 * (σ - X)) := by ring
      _ ≤ n * (2 * n * n + 3 * n * N * D) := Nat.mul_le_mul_left _ c3
      _ = 2 * n ^ 3 + 3 * n ^ 2 * N * D := by ring
  have c6 : 2 * U * N * σ ≤ 2 * U * N * (σ - X) + 2 * U * N * X := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Section 2.1, the final summation: if every set of more than F states is compressed by a
word of length at most c, then 2 λ_{n-1} ≤ 2 n c + F n². -/
theorem lam_bound (hsync : Synchronizing δ) [Nonempty Q] (F c : ℕ)
    (H : ∀ S : Finset Q, F < S.card → ∃ w : List α, w.length ≤ c ∧ (img δ S w).card < S.card) :
    2 * lam δ (Fintype.card Q - 1) ≤ 2 * Fintype.card Q * c + F * Fintype.card Q ^ 2 := by
  classical
  set n := Fintype.card Q with hn
  set r0 := n - 1 - F with hr0
  have hr0le : r0 ≤ n - 1 := by omega
  have ht1 := lam_telescope (δ := δ) hsync hr0le le_rfl
  have ht0 := lam_telescope (δ := δ) hsync (Nat.zero_le r0) hr0le
  have hlam0 : lam δ 0 = 0 := by
    have := lam_le (δ := δ) (r := 0) (w := []) (Nat.zero_le _)
    simpa using this
  have hhead : ∀ r ∈ Ico 0 r0, lam δ (r + 1) - lam δ r ≤ c := by
    intro r hr
    rw [mem_Ico] at hr
    obtain ⟨w, hwl, hw⟩ := lam_spec (δ := δ) hsync (show r ≤ n - 1 by omega)
    by_cases hlt : lam δ r < lam δ (r + 1)
    · have hde := defi_eq_of_lt hsync (show r + 1 ≤ n - 1 by omega) hlt hwl hw
      have hc := card_img_add_defi (δ := δ) w
      obtain ⟨w', hw'l, hw'⟩ := H (img δ univ w) (by omega)
      have := lam_succ_le (δ := δ) hw hw'
      omega
    · omega
  have htail : ∀ r ∈ Ico r0 (n - 1), 2 * (lam δ (r + 1) - lam δ r) ≤ n * (n - 1) := by
    intro r hr
    rw [mem_Ico] at hr
    exact delta_le_choose hsync (by omega)
  have hs1 : ∑ r ∈ Ico 0 r0, (lam δ (r + 1) - lam δ r) ≤ r0 * c := by
    have := sum_le_card_nsmul (Ico 0 r0) _ c hhead
    simpa using this
  have hs2 : 2 * ∑ r ∈ Ico r0 (n - 1), (lam δ (r + 1) - lam δ r) ≤
      (n - 1 - r0) * (n * (n - 1)) := by
    rw [mul_sum]
    have := sum_le_card_nsmul (Ico r0 (n - 1)) _ (n * (n - 1)) htail
    simpa using this
  have hA : r0 * c ≤ n * c := Nat.mul_le_mul_right c (by omega)
  have e2nc : 2 * n * c = 2 * (n * c) := by ring
  have hB : (n - 1 - r0) * (n * (n - 1)) ≤ F * n ^ 2 := by
    have h1 : n - 1 - r0 ≤ F := by omega
    have h2 : n * (n - 1) ≤ n ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact Nat.mul_le_mul h1 h2
  rw [ht1, ht0, hlam0]
  omega

omit [Fintype Q] in
/-- Telescoping for a decreasing sequence of finsets. -/
lemma sum_card_sdiff_le (T : ℕ → Finset Q) (hT : ∀ i, T (i + 1) ⊆ T i) (m : ℕ) :
    ∑ i ∈ range m, (T i \ T (i + 1)).card + (T m).card = (T 0).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_assoc, card_sdiff_add_card_eq_card (hT m), ih]

end Finite

/-! ### Asymptotic part -/

section Asymp

variable (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ)

lemma ev_n_ge (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop) (x : ℝ) :
    ∀ᶠ k in (𝓕 : Filter ℕ), x ≤ (A.n k : ℝ) := by
  filter_upwards [hbig.eventually (eventually_ge_atTop ⌈x⌉₊)] with k hk
  exact (Nat.le_ceil x).trans (by exact_mod_cast hk)

/-- (a): if no o(n²) word length reaches deficiency κ n, then for each η > 0 there is a > 0
with D(⌊a n²⌋) ≤ η n eventually. -/
lemma sec21_step_a (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop)
    (hno : ¬ ∃ κ > 0, ∃ t : ℕ → ℕ,
        Tendsto (fun k => (t k : ℝ) / (A.n k : ℝ) ^ 2) (𝓕 : Filter ℕ) (𝓝 0) ∧
        ∀ᶠ k in (𝓕 : Filter ℕ), κ * (A.n k : ℝ) ≤ Dmax (A.δ k) (t k))
    (η : ℝ) (hη : 0 < η) :
    ∃ a > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (Dmax (A.δ k) ⌊a * (A.n k : ℝ) ^ 2⌋₊ : ℝ) ≤ η * A.n k := by
  classical
  by_contra hcon
  have hev : ∀ a > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      η * A.n k < (Dmax (A.δ k) ⌊a * (A.n k : ℝ) ^ 2⌋₊ : ℝ) := by
    intro a ha
    have h1 : ¬ ∀ᶠ k in (𝓕 : Filter ℕ),
        (Dmax (A.δ k) ⌊a * (A.n k : ℝ) ^ 2⌋₊ : ℝ) ≤ η * A.n k := fun h => hcon ⟨a, ha, h⟩
    rw [← Ultrafilter.eventually_not] at h1
    filter_upwards [h1] with k hk
    exact lt_of_not_ge hk
  let t : ℕ → ℕ := fun k =>
    if h : ∃ s, η * A.n k < (Dmax (A.δ k) s : ℝ) then Nat.find h else 0
  apply hno
  refine ⟨η, hη, t, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev (ε / 2) (by positivity), ev_n_ge A 𝓕 hbig 1] with k hk hn1
    have hex : ∃ s, η * A.n k < (Dmax (A.δ k) s : ℝ) := ⟨_, hk⟩
    have htk : t k ≤ ⌊ε / 2 * (A.n k : ℝ) ^ 2⌋₊ := by
      simp only [t, hex, ↓reduceDIte]
      exact Nat.find_min' hex hk
    have hnpos : (0 : ℝ) < (A.n k : ℝ) ^ 2 := by positivity
    have htk' : (t k : ℝ) ≤ ε / 2 * (A.n k : ℝ) ^ 2 :=
      (Nat.cast_le.2 htk).trans (Nat.floor_le (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hnpos]
    nlinarith
  · filter_upwards [hev 1 one_pos] with k hk
    have hex : ∃ s, η * A.n k < (Dmax (A.δ k) s : ℝ) := ⟨_, hk⟩
    simp only [t, hex, ↓reduceDIte]
    exact (Nat.find_spec hex).le

/-- The round statement used in (b). -/
def RoundP (ζ b a : ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (A.Q k), ζ * A.n k ≤ S.card →
    (∀ w : List (A.α k), w.length ≤ ⌊b * (A.n k : ℝ) ^ 2⌋₊ →
      (img (A.δ k) S w).card = S.card) →
    S.card ≤ 2 * (Wset (A.δ k) S ⌊b * (A.n k : ℝ) ^ 2⌋₊ \
      Wset (A.δ k) S ⌊a * (A.n k : ℝ) ^ 2⌋₊).card

/-- (b), one round: for b > 0 there is 0 < a ≤ b such that every set of at least ζ n states
not compressed within ⌊b n²⌋ steps has |W_b \ W_a| ≥ |S|/2. -/
lemma sec21_round (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop)
    (ha : ∀ η > 0, ∃ a > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
      (Dmax (A.δ k) ⌊a * (A.n k : ℝ) ^ 2⌋₊ : ℝ) ≤ η * A.n k)
    (ζ : ℝ) (hζ : 0 < ζ) (b : ℝ) (hb : 0 < b) :
    ∃ a > 0, a ≤ b ∧ ∀ᶠ k in (𝓕 : Filter ℕ), RoundP A ζ b a k := by
  set N : ℕ := ⌈16 / (b * ζ)⌉₊ with hN
  have hNr : 16 / (b * ζ) ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos' : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNr
  have hNpos : 1 ≤ N := by exact_mod_cast hNpos'
  have hbζN : 16 ≤ b * ζ * N := by
    rw [div_le_iff₀ (by positivity)] at hNr; linarith
  obtain ⟨a0, ha0, hev0⟩ := ha (1 / (2 * N)) (by positivity)
  set a := min a0 (b / (4 * N)) with ha_def
  have hapos : 0 < a := lt_min ha0 (by positivity)
  have haN : a * N ≤ b / 4 := by
    have h1 : a ≤ b / (4 * N) := min_le_right _ _
    have h2 : b / (4 * N) * N = b / 4 := by field_simp
    calc a * N ≤ b / (4 * N) * N := mul_le_mul_of_nonneg_right h1 hNpos'.le
      _ = b / 4 := h2
  have hab : a ≤ b := by
    have h1 : a ≤ a * N := le_mul_of_one_le_right hapos.le (by exact_mod_cast hNpos)
    linarith
  refine ⟨a, hapos, hab, ?_⟩
  filter_upwards [hev0, ev_n_ge A 𝓕 hbig 1, ev_n_ge A 𝓕 hbig (1 / a),
    ev_n_ge A 𝓕 hbig (2 / ζ), ev_n_ge A 𝓕 hbig (4 / b)] with k hD hn1 hna hnζ hnb
  intro S hS hSc
  set nn : ℝ := (A.n k : ℝ) with hnn
  have hnpos : 0 < nn := lt_of_lt_of_le one_pos hn1
  have : Nonempty (A.Q k) := by
    have h0 : (0 : ℝ) < (A.n k : ℝ) := hnpos
    have : 0 < A.n k := by exact_mod_cast h0
    exact Fintype.card_pos_iff.1 this
  set V := ⌊b * nn ^ 2⌋₊ with hV
  set l := ⌊a * nn ^ 2⌋₊ with hl
  set U := ⌊b * nn ^ 2 / 2⌋₊ with hU
  -- hypotheses of round_core
  have hl1 : Fintype.card (A.Q k) - 1 ≤ l := by
    apply Nat.le_floor
    have e : ((Fintype.card (A.Q k) - 1 : ℕ) : ℝ) ≤ nn := by
      rw [hnn, AutSeq.n_def]; exact_mod_cast Nat.sub_le _ _
    have h1 : 1 ≤ a * nn := by
      rw [div_le_iff₀ hapos] at hna; linarith
    nlinarith
  have hS2 : 2 ≤ S.card := by
    have h1 : 2 ≤ ζ * nn := by rw [div_le_iff₀ hζ] at hnζ; linarith
    exact_mod_cast h1.trans hS
  have hUV : U + 2 * l * N ≤ V := by
    apply Nat.le_floor
    have h1 : (U : ℝ) ≤ b * nn ^ 2 / 2 := Nat.floor_le (by positivity)
    have h2 : (l : ℝ) ≤ a * nn ^ 2 := Nat.floor_le (by positivity)
    have h3 : (l : ℝ) * N ≤ a * nn ^ 2 * N := mul_le_mul_of_nonneg_right h2 hNpos'.le
    have h4 : a * nn ^ 2 * N ≤ b / 4 * nn ^ 2 := by
      have := mul_le_mul_of_nonneg_right haN (sq_nonneg nn)
      nlinarith
    push_cast
    nlinarith
  have hcore := round_core (A.sc k) (A.sync k) hS2 hSc hl1 hNpos hUV
  -- bounds in ℝ
  have hDl : (Dmax (A.δ k) l : ℝ) ≤ 1 / (2 * N) * nn := by
    refine le_trans ?_ hD
    have : l ≤ ⌊a0 * nn ^ 2⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    exact_mod_cast Dmax_mono this
  have hDl' : 2 * N * (Dmax (A.δ k) l : ℝ) ≤ nn := by
    have := mul_le_mul_of_nonneg_left hDl (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    exact this
  have hUr : b * nn ^ 2 / 4 ≤ (U : ℝ) := by
    have h1 := Nat.lt_floor_add_one (b * nn ^ 2 / 2)
    have h2 : 4 ≤ b * nn := by rw [div_le_iff₀ hb] at hnb; linarith
    have h3 : 4 ≤ b * nn ^ 2 := by nlinarith
    rw [← hU] at h1
    linarith
  by_contra hcon
  push Not at hcon
  have hX : 2 * ((Wset (A.δ k) S V \ Wset (A.δ k) S l).card : ℝ) < S.card := by
    exact_mod_cast hcon
  have hcoreR : 2 * (U : ℝ) * N * S.card ≤ 2 * nn ^ 3 + 3 * nn ^ 2 * N * (Dmax (A.δ k) l : ℝ) +
      2 * (U : ℝ) * N * ((Wset (A.δ k) S V \ Wset (A.δ k) S l).card : ℝ) := by
    have := hcore
    rw [hnn, AutSeq.n_def]
    exact_mod_cast this
  set X : ℝ := ((Wset (A.δ k) S V \ Wset (A.δ k) S l).card : ℝ)
  set σ : ℝ := (S.card : ℝ)
  set D : ℝ := (Dmax (A.δ k) l : ℝ)
  have hUpos : 0 < (U : ℝ) := lt_of_lt_of_le (by positivity) hUr
  have hUN : 0 < (U : ℝ) * N := mul_pos hUpos hNpos'
  have k1 : (U : ℝ) * N * σ < 2 * nn ^ 3 + 3 * nn ^ 2 * N * D := by
    have : 2 * (U : ℝ) * N * X < (U : ℝ) * N * σ := by
      have := mul_lt_mul_of_pos_left hX hUN
      linarith
    linarith
  have k2 : 4 * nn ^ 3 ≤ (U : ℝ) * N * σ := by
    have m1 : b * nn ^ 2 / 4 * N ≤ (U : ℝ) * N := mul_le_mul_of_nonneg_right hUr hNpos'.le
    have m2 : b * nn ^ 2 / 4 * N * (ζ * nn) ≤ (U : ℝ) * N * σ :=
      mul_le_mul m1 hS (by positivity) (by positivity)
    have m3 : 4 * nn ^ 3 ≤ b * nn ^ 2 / 4 * N * (ζ * nn) := by
      have : b * nn ^ 2 / 4 * N * (ζ * nn) = (b * ζ * N) * nn ^ 3 / 4 := by ring
      rw [this]
      have : 16 * nn ^ 3 ≤ (b * ζ * N) * nn ^ 3 := mul_le_mul_of_nonneg_right hbζN (by positivity)
      linarith
    linarith
  have k3 : 3 * nn ^ 2 * N * D ≤ 3 / 2 * nn ^ 3 := by
    have : 3 * nn ^ 2 * N * D = 3 / 2 * nn ^ 2 * (2 * N * D) := by ring
    rw [this]
    have h := mul_le_mul_of_nonneg_left hDl' (by positivity : (0 : ℝ) ≤ 3 / 2 * nn ^ 2)
    nlinarith
  have : 0 < nn ^ 3 := by positivity
  linarith

/-- (b)+(c): for fixed ζ, ε > 0, eventually every set of at least ζ n states is compressed by a
word of length at most ⌊ε n²⌋. -/
lemma sec21_compress (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop)
    (hR : ∀ ζ > 0, ∀ b > 0, ∃ a > 0, a ≤ b ∧ ∀ᶠ k in (𝓕 : Filter ℕ), RoundP A ζ b a k)
    (ζ ε : ℝ) (hζ : 0 < ζ) (hε : 0 < ε) :
    ∀ᶠ k in (𝓕 : Filter ℕ), ∀ S : Finset (A.Q k), ζ * A.n k ≤ S.card →
      ∃ w : List (A.α k), w.length ≤ ⌊ε * (A.n k : ℝ) ^ 2⌋₊ ∧
        (img (A.δ k) S w).card < S.card := by
  classical
  have hR' : ∀ b : ℝ, ∃ a : ℝ, 0 < b → 0 < a ∧ a ≤ b ∧
      ∀ᶠ k in (𝓕 : Filter ℕ), RoundP A ζ b a k := by
    intro b
    by_cases hb : 0 < b
    · obtain ⟨a, ha, hab, hev⟩ := hR ζ hζ b hb
      exact ⟨a, fun _ => ⟨ha, hab, hev⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose g hg using hR'
  let bs : ℕ → ℝ := fun i => g^[i] ε
  have hbs_succ : ∀ i, bs (i + 1) = g (bs i) := fun i => Function.iterate_succ_apply' g i ε
  have hbs : ∀ i, 0 < bs i ∧ bs i ≤ ε := by
    intro i
    induction i with
    | zero => exact ⟨hε, le_rfl⟩
    | succ i ih =>
      rw [hbs_succ]
      obtain ⟨h1, h2, -⟩ := hg (bs i) ih.1
      exact ⟨h1, h2.trans ih.2⟩
  have hbs_anti : ∀ i, bs (i + 1) ≤ bs i := by
    intro i; rw [hbs_succ]; exact (hg (bs i) (hbs i).1).2.1
  set m : ℕ := ⌈2 / ζ⌉₊ + 1 with hm
  have hmζ : 2 < (m : ℝ) * ζ := by
    have h1 : 2 / ζ ≤ (⌈2 / ζ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈2 / ζ⌉₊ : ℝ) + 1 := by rw [hm]; push_cast; ring
    rw [h2]
    rw [div_le_iff₀ hζ] at h1
    nlinarith
  have hall : ∀ᶠ k in (𝓕 : Filter ℕ), ∀ i ∈ range m, RoundP A ζ (bs i) (bs (i + 1)) k := by
    rw [eventually_all_finset]
    intro i _
    rw [hbs_succ]
    exact (hg (bs i) (hbs i).1).2.2
  filter_upwards [hall, ev_n_ge A 𝓕 hbig 1] with k hk hn1
  intro S hS
  by_contra hno
  push Not at hno
  set nn : ℝ := (A.n k : ℝ) with hnn
  have hnpos : 0 < nn := lt_of_lt_of_le one_pos hn1
  let Vs : ℕ → ℕ := fun i => ⌊bs i * nn ^ 2⌋₊
  have hVle : ∀ i, Vs i ≤ ⌊ε * nn ^ 2⌋₊ := fun i =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hbs i).2 (sq_nonneg _))
  have hVanti : ∀ i, Vs (i + 1) ≤ Vs i := fun i =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hbs_anti i) (sq_nonneg _))
  have hstep : ∀ i ∈ range m, S.card ≤
      2 * (Wset (A.δ k) S (Vs i) \ Wset (A.δ k) S (Vs (i + 1))).card := by
    intro i hi
    apply hk i hi S hS
    intro w hw
    exact le_antisymm (card_img_le _ _) (hno w (hw.trans (hVle i)))
  let T : ℕ → Finset (A.Q k) := fun i => Wset (A.δ k) S (Vs i)
  have hT : ∀ i, T (i + 1) ⊆ T i := fun i => Wset_mono S (hVanti i)
  have htel := sum_card_sdiff_le T hT m
  have hsum : m * S.card ≤ 2 * ∑ i ∈ range m, (T i \ T (i + 1)).card := by
    rw [mul_sum]
    have := sum_le_sum hstep
    simpa using this
  have hT0 : (T 0).card ≤ A.n k := card_le_univ _
  have hfin : m * S.card ≤ 2 * A.n k := by omega
  have hfinR : (m : ℝ) * S.card ≤ 2 * nn := by
    rw [hnn]; exact_mod_cast hfin
  have : (m : ℝ) * (ζ * nn) ≤ (m : ℝ) * S.card :=
    mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
  nlinarith

end Asymp

/-- Section 2.1: either words of length o(n²) reach deficiency at least κ n along the
ultrafilter, or the reset thresholds are o(n³). -/
theorem sec21_asymp (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ)
    (hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop) :
    (∃ κ > 0, ∃ t : ℕ → ℕ,
        Tendsto (fun k => (t k : ℝ) / (A.n k : ℝ) ^ 2) (𝓕 : Filter ℕ) (𝓝 0) ∧
        ∀ᶠ k in (𝓕 : Filter ℕ), κ * (A.n k : ℝ) ≤ Dmax (A.δ k) (t k)) ∨
      (∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ),
        (lam (A.δ k) (A.n k - 1) : ℝ) ≤ ε * (A.n k : ℝ) ^ 3) := by
  refine or_iff_not_imp_left.2 (fun hno => ?_)
  have ha := sec21_step_a A 𝓕 hbig hno
  have hR : ∀ ζ > 0, ∀ b > 0, ∃ a > 0, a ≤ b ∧ ∀ᶠ k in (𝓕 : Filter ℕ), RoundP A ζ b a k :=
    fun ζ hζ b hb => sec21_round A 𝓕 hbig ha ζ hζ b hb
  intro ε hε
  have hC := sec21_compress A 𝓕 hbig hR ε (ε / 2) hε (by positivity)
  filter_upwards [hC, ev_n_ge A 𝓕 hbig 1] with k hk hn1
  set nn : ℝ := (A.n k : ℝ) with hnn
  have hnpos : 0 < nn := lt_of_lt_of_le one_pos hn1
  have : Nonempty (A.Q k) := by
    have h0 : (0 : ℝ) < (A.n k : ℝ) := hnpos
    have : 0 < A.n k := by exact_mod_cast h0
    exact Fintype.card_pos_iff.1 this
  have hb := lam_bound (A.sync k) ⌊ε * nn⌋₊ ⌊ε / 2 * nn ^ 2⌋₊ (fun S hS => hk S (by
    have := Nat.lt_floor_add_one (ε * nn)
    have h2 : ((⌊ε * nn⌋₊ : ℕ) : ℝ) + 1 ≤ S.card := by exact_mod_cast hS
    linarith))
  have hbR : 2 * (lam (A.δ k) (A.n k - 1) : ℝ) ≤
      2 * nn * (⌊ε / 2 * nn ^ 2⌋₊ : ℝ) + (⌊ε * nn⌋₊ : ℝ) * nn ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).2 hb
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have h1 : (⌊ε / 2 * nn ^ 2⌋₊ : ℝ) ≤ ε / 2 * nn ^ 2 := Nat.floor_le (by positivity)
  have h2 : (⌊ε * nn⌋₊ : ℝ) ≤ ε * nn := Nat.floor_le (by positivity)
  have h3 : 2 * nn * (⌊ε / 2 * nn ^ 2⌋₊ : ℝ) ≤ 2 * nn * (ε / 2 * nn ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (⌊ε * nn⌋₊ : ℝ) * nn ^ 2 ≤ ε * nn * nn ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  nlinarith

end Cerny
