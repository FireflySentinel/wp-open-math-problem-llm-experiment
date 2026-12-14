import Cerny.SetupSeq
import Cerny.Section45

/-!
# Statement (2) of Section 3 along the sequence
-/

open Filter Topology Finset

namespace Cerny

universe u

/-- The data of Section 2.2 along a sequence. -/
structure SeqData (A : AutSeq.{u}) (𝓕 : Ultrafilter ℕ) where
  Su : ∀ k, Setup (A.δ k)
  J : ℕ → ℕ
  hbig : Tendsto A.n (𝓕 : Filter ℕ) atTop
  hP : ∀ M : ℝ, ∀ᶠ k in (𝓕 : Filter ℕ), M * A.n k ≤ (Su k).P
  he : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).e : ℝ) ≤ ε * A.n k
  hB : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), ((Su k).B : ℝ) ≤ ε * (A.n k : ℝ) ^ 2
  hJ : ∀ N : ℕ, ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ J k
  hJB : ∀ ε > 0, ∀ᶠ k in (𝓕 : Filter ℕ), (2 : ℝ) ^ (J k) * J k * (Su k).B ≤ ε * (A.n k : ℝ) ^ 2

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ} (D : SeqData A 𝓕)

lemma n_ge (D : SeqData A 𝓕) (N : ℕ) : ∀ᶠ k in (𝓕 : Filter ℕ), N ≤ A.n k :=
  D.hbig.eventually (eventually_ge_atTop N)

lemma hL (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in (𝓕 : Filter ℕ), ((D.Su k).L : ℝ) ≤ ε * (A.n k : ℝ) ^ 2 := by
  filter_upwards [D.hB ε hε] with k hk
  have : ((D.Su k).L : ℝ) ≤ (D.Su k).B := by
    show ((D.Su k).L : ℝ) ≤ (((D.Su k).L + (D.Su k).P : ℕ) : ℝ); push_cast; linarith [Nat.cast_nonneg (α := ℝ) (D.Su k).P]
  linarith

lemma hPs (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in (𝓕 : Filter ℕ), ((D.Su k).P : ℝ) ≤ ε * (A.n k : ℝ) ^ 2 := by
  filter_upwards [D.hB ε hε] with k hk
  have : ((D.Su k).P : ℝ) ≤ (D.Su k).B := by
    show ((D.Su k).P : ℝ) ≤ (((D.Su k).L + (D.Su k).P : ℕ) : ℝ); push_cast; linarith [Nat.cast_nonneg (α := ℝ) (D.Su k).L]
  linarith

lemma P_ge (D : SeqData A 𝓕) (k : ℕ) : A.n k - 1 ≤ (D.Su k).P := (D.Su k).hP

/-- The room estimate: with gap (β' - β) n², the number of intervals of length J B is large. -/
lemma nint_large (D : SeqData A 𝓕) (β β' : ℝ) (hβ : 0 < β) (hββ' : β < β') (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in (𝓕 : Filter ℕ),
      1 ≤ (⌊β' * (A.n k : ℝ) ^ 2⌋₊ - (D.Su k).L -
          (⌊β * (A.n k : ℝ) ^ 2⌋₊ + 2 * (D.Su k).P + (D.Su k).B)) / (D.J k * (D.Su k).B) ∧
      (⌊β * (A.n k : ℝ) ^ 2⌋₊ + 2 * (D.Su k).P + (D.Su k).B) +
          (⌊β' * (A.n k : ℝ) ^ 2⌋₊ - (D.Su k).L -
            (⌊β * (A.n k : ℝ) ^ 2⌋₊ + 2 * (D.Su k).P + (D.Su k).B)) / (D.J k * (D.Su k).B) *
            (D.J k * (D.Su k).B) + (D.Su k).L ≤ ⌊β' * (A.n k : ℝ) ^ 2⌋₊ ∧
      (2 : ℝ) ^ (D.J k) * A.n k /
          (((⌊β' * (A.n k : ℝ) ^ 2⌋₊ - (D.Su k).L -
            (⌊β * (A.n k : ℝ) ^ 2⌋₊ + 2 * (D.Su k).P + (D.Su k).B)) / (D.J k * (D.Su k).B) : ℕ) : ℝ)
          ≤ ε * A.n k := by
  set γ := β' - β with hγ
  have hγ0 : 0 < γ := by linarith
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 4 / γ ≤ N0 := exists_nat_ge _
  filter_upwards [D.hB (γ / 16) (by positivity), D.hJB (ε' * γ / 8) (by positivity), D.hJ 1,
    D.n_ge (N0 + 2), D.hL (γ / 16) (by positivity), D.hPs (γ / 16) (by positivity)]
    with k hB hJB hJ1 hn1 hLk hPk
  set n := A.n k with hndef
  set L := (D.Su k).L with hLdef
  set P := (D.Su k).P with hPdef
  set B := (D.Su k).B with hBdef
  set J := D.J k with hJdef
  set t := ⌊β * (n : ℝ) ^ 2⌋₊ with htdef
  set t' := ⌊β' * (n : ℝ) ^ 2⌋₊ with ht'def
  have hnR : ((N0 : ℝ) + 2) ≤ n := by exact_mod_cast hn1
  have hn2 : 4 ≤ γ * (n : ℝ) ^ 2 := by
    have h1 := (div_le_iff₀ hγ0).1 hN0
    have : (N0 : ℝ) ≤ n := by linarith
    nlinarith
  have hPpos : 1 ≤ P := by
    have h1 := D.P_ge k
    rw [← hndef, ← hPdef] at h1
    omega
  have hBpos : 1 ≤ B := by show 1 ≤ L + P; omega
  have hJpos : 1 ≤ J := hJ1
  have ht_le : (t : ℝ) ≤ β * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have ht'_ge : β' * (n : ℝ) ^ 2 - 1 < t' := Nat.sub_one_lt_floor _
  have h2J : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJpos
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
  have hJBle : (J : ℝ) * B ≤ ε' * γ / 8 * (n : ℝ) ^ 2 := by
    have : (J : ℝ) * B ≤ 2 ^ J * J * B := by
      calc (J : ℝ) * B = 1 * (J * B) := by ring
        _ ≤ 2 ^ J * (J * B) := mul_le_mul_of_nonneg_right h2J (by positivity)
        _ = 2 ^ J * J * B := by ring
    linarith
  -- the gap G
  have hGR : γ * (n : ℝ) ^ 2 / 2 ≤ (t' : ℝ) - L - (t + 2 * P + B) := by
    have : (B : ℝ) ≤ γ / 16 * n ^ 2 := hB
    nlinarith
  have hGnat : t + 2 * P + B + L ≤ t' := by
    have : ((t + 2 * P + B + L : ℕ) : ℝ) ≤ t' := by
      push_cast
      have : 0 ≤ γ * (n : ℝ) ^ 2 / 2 := by positivity
      linarith
    exact_mod_cast this
  set G := t' - L - (t + 2 * P + B) with hGdef
  have hGeq : (G : ℝ) = t' - L - (t + 2 * P + B) := by
    rw [hGdef]
    have h1 : L + (t + 2 * P + B) ≤ t' := by omega
    push_cast [Nat.sub_sub, Nat.cast_sub h1]
    ring
  have hJBpos : 0 < J * B := Nat.mul_pos hJpos hBpos
  set Nint := G / (J * B) with hNint
  have hdiv1 : Nint * (J * B) ≤ G := Nat.div_mul_le_self _ _
  have hdiv2 : G < (Nint + 1) * (J * B) := by
    rw [hNint, mul_comm]; exact Nat.lt_mul_div_succ G hJBpos
  have hdiv1R : (Nint : ℝ) * (J * B) ≤ G := by exact_mod_cast hdiv1
  have hdiv2R : (G : ℝ) < (Nint + 1) * (J * B) := by exact_mod_cast hdiv2
  have hJBR : (0 : ℝ) < J * B := by positivity
  have hJBle' : (J : ℝ) * B ≤ γ / 8 * (n : ℝ) ^ 2 := by
    have h0 : 0 ≤ γ / 8 * (n : ℝ) ^ 2 := by positivity
    have : ε' * γ / 8 * (n : ℝ) ^ 2 = ε' * (γ / 8 * (n : ℝ) ^ 2) := by ring
    have h1 : ε' * (γ / 8 * (n : ℝ) ^ 2) ≤ 1 * (γ / 8 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hε'1 h0
    linarith
  have hNJB : 3 * γ * (n : ℝ) ^ 2 / 8 < Nint * (J * B) := by
    have e1 : (G : ℝ) < Nint * (J * B) + J * B := by
      have : ((Nint : ℝ) + 1) * (J * B) = Nint * (J * B) + J * B := by ring
      linarith
    have e2 : γ * (n : ℝ) ^ 2 / 2 ≤ G := by rw [hGeq]; exact hGR
    linarith
  have hNint1 : 1 ≤ Nint := by
    by_contra h0
    push Not at h0
    have : Nint = 0 := Nat.lt_one_iff.1 h0
    rw [this] at hNJB
    simp at hNJB
    have : 0 ≤ γ * (n : ℝ) ^ 2 := by positivity
    linarith
  have hroom : t + 2 * P + B + Nint * (J * B) + L ≤ t' := by
    have h1 : Nint * (J * B) ≤ t' - L - (t + 2 * P + B) := hdiv1
    generalize Nint * (J * B) = X at h1 ⊢
    omega
  refine ⟨hNint1, hroom, ?_⟩
  have hNR : (1 : ℝ) ≤ Nint := by exact_mod_cast hNint1
  have hkey : (2 : ℝ) ^ J ≤ ε * Nint := by
    have h1 : (2 : ℝ) ^ J * (J * B) ≤ ε' * (Nint * (J * B)) := by
      have e0 : (2 : ℝ) ^ J * (J * B) = 2 ^ J * J * B := by ring
      have a1 : ε' * γ / 8 * (n : ℝ) ^ 2 ≤ ε' * (3 * γ * (n : ℝ) ^ 2 / 8) := by
        have : ε' * γ / 8 * (n : ℝ) ^ 2 = ε' * (γ * (n : ℝ) ^ 2 / 8) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ hε'0.le
        have : 0 ≤ γ * (n : ℝ) ^ 2 := by positivity
        linarith
      have a2 : ε' * (3 * γ * (n : ℝ) ^ 2 / 8) ≤ ε' * (Nint * (J * B)) :=
        mul_le_mul_of_nonneg_left hNJB.le hε'0.le
      rw [e0]
      linarith
    have h2 : (2 : ℝ) ^ J ≤ ε' * Nint := by
      have : (2 : ℝ) ^ J * (J * B) ≤ (ε' * Nint) * (J * B) := by linarith
      exact le_of_mul_le_mul_right this hJBR
    have h3 : ε' * (Nint : ℝ) ≤ ε * Nint := mul_le_mul_of_nonneg_right hε'ε (by positivity)
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc (2 : ℝ) ^ J * n ≤ (ε * Nint) * n := mul_le_mul_of_nonneg_right hkey hn0
    _ = ε * n * Nint := by ring

set_option maxHeartbeats 2000000 in
open Classical in
/-- Statement (2) along the sequence: for every η > 0, eventually every point of every short-word
image Y has at least min(m, 2|S|) - η n slow neighbours (threshold t + P) in Y. -/
theorem deg2_asymp (D : SeqData A 𝓕) (S : ∀ k, Finset (A.Q k)) (s : ℝ) (hs : 0 < s)
    (hSlim : Tendsto (fun k => ((S k).card : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 s))
    (β β' : ℝ) (hβ : 0 < β) (hββ' : β < β')
    (hS : ∀ᶠ k in (𝓕 : Filter ℕ), ∀ w : List (A.α k), w.length ≤ ⌊β' * (A.n k : ℝ) ^ 2⌋₊ →
      (img (A.δ k) (S k) w).card = (S k).card)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ k in (𝓕 : Filter ℕ), ∀ u : List (A.α k), u.length ≤ (D.Su k).P →
      ∀ y ∈ img (A.δ k) (D.Su k).R u,
        (min ((D.Su k).m : ℝ) (2 * (S k).card)) ≤
          (((img (A.δ k) (D.Su k).R u).filter (fun z => z ≠ y ∧
            ¬ Mergeable (A.δ k) (⌊β * (A.n k : ℝ) ^ 2⌋₊ + (D.Su k).P) y z)).card : ℝ) + η * A.n k := by
  classical
  by_cases hη1 : 1 ≤ η
  · refine Eventually.of_forall (fun k u hu y hy => ?_)
    have h1 : (min ((D.Su k).m : ℝ) (2 * (S k).card)) ≤ (D.Su k).m := min_le_left _ _
    have h2 : ((D.Su k).m : ℝ) ≤ A.n k := by exact_mod_cast (D.Su k).m_le_card
    have h3 : (A.n k : ℝ) ≤ η * A.n k := by
      have : (0 : ℝ) ≤ A.n k := Nat.cast_nonneg _
      nlinarith
    have h4 : (0 : ℝ) ≤ (((img (A.δ k) (D.Su k).R u).filter (fun z => z ≠ y ∧
        ¬ Mergeable (A.δ k) (⌊β * (A.n k : ℝ) ^ 2⌋₊ + (D.Su k).P) y z)).card : ℝ) := Nat.cast_nonneg _
    linarith
  push Not at hη1
  set η2 := η ^ 2 / 100 with hη2
  have hη20 : 0 < η2 := by positivity
  obtain ⟨NJ, hNJ⟩ : ∃ NJ : ℕ, 2 / η2 + 2 ≤ NJ := exists_nat_ge _
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℕ, 100 / η ≤ Nn := exists_nat_ge _
  filter_upwards [D.nint_large β β' hβ hββ' (η / 40) (by positivity), D.he η2 hη20, D.hJ NJ,
    D.n_ge (Nn + 1), hS] with k hroom he hJk hnk hSk
  obtain ⟨hNint1, hroom', hratio⟩ := hroom
  intro u hu y hy
  -- notation
  set n := A.n k with hndef
  set Su := D.Su k with hSudef
  set t := ⌊β * (n : ℝ) ^ 2⌋₊ with htdef
  set t' := ⌊β' * (n : ℝ) ^ 2⌋₊ with ht'def
  set J := D.J k with hJdef
  set mm := min Su.m (2 * (S k).card) with hmm
  have hmmR : (mm : ℝ) = min (Su.m : ℝ) (2 * (S k).card) := by
    rw [hmm]; push_cast; rfl
  rw [← hmmR]
  have hnR : (Nn : ℝ) + 1 ≤ n := by exact_mod_cast hnk
  have hηn : 100 ≤ η * n := by
    have := (div_le_iff₀ hη).1 hNn
    nlinarith
  set E := ⌊η / 2 * n⌋₊ with hE
  have hE1 : η / 2 * n - 1 < E := Nat.sub_one_lt_floor _
  have hE2 : (E : ℝ) ≤ η / 2 * n := Nat.floor_le (by positivity)
  have heR : (Su.e : ℝ) ≤ η2 * n := he
  have he' : (Su.e : ℝ) ≤ η / 100 * n := by
    have : η2 ≤ η / 100 := by rw [hη2]; nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hsmall : (mm : ℝ) ≤ η * n
  · have h4 : (0 : ℝ) ≤ (((img (A.δ k) Su.R u).filter (fun z => z ≠ y ∧
        ¬ Mergeable (A.δ k) (t + Su.P) y z)).card : ℝ) := Nat.cast_nonneg _
    linarith
  push Not at hsmall
  -- M and Dthr
  have hEle : 2 * Su.e ≤ E := by
    have : (2 * Su.e : ℝ) ≤ E := by push_cast; linarith
    exact_mod_cast this
  have hmmE : E ≤ mm := by
    have : (E : ℝ) ≤ mm := by linarith
    exact_mod_cast this
  set M := mm + 2 * Su.e - E with hM
  have hMm : M ≤ Su.m := by
    have : mm ≤ Su.m := min_le_left _ _
    omega
  set Dthr := Su.m + Su.e - M with hDthr
  have hMeq : Su.m + Su.e - Dthr = M := by omega
  have hMR : (M : ℝ) = mm + 2 * Su.e - E := by
    rw [hM]; push_cast [Nat.cast_sub (show E ≤ mm + 2 * Su.e by omega)]; ring
  -- J
  have hJ2 : 2 ≤ J := by
    have : (2 : ℝ) ≤ NJ := by
      have : (0 : ℝ) ≤ 2 / η2 := by positivity
      linarith
    have : 2 ≤ NJ := by exact_mod_cast this
    omega
  have hJR : (NJ : ℝ) ≤ J := by exact_mod_cast hJk
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
    linarith
  have hJbound : 2 / ((J : ℝ) - 1) ≤ η2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 2 / η2 + 1 ≤ (J : ℝ) - 1 := by linarith
    have h2 : 2 = η2 * (2 / η2) := by field_simp
    nlinarith
  -- the slow degree statement
  have hdeg := Su.slow_degree (A.sc k) (A.sync k) (S k) t t' J
    ((t' - Su.L - (t + 2 * Su.P + Su.B)) / (J * Su.B)) Dthr hSk hroom' hNint1 hJ2
  set Nint := (t' - Su.L - (t + 2 * Su.P + Su.B)) / (J * Su.B) with hNintdef
  rw [hMeq] at hdeg
  have hSm : (mm : ℝ) ≤ 2 * (S k).card := by rw [hmmR]; exact min_le_right _ _
  have hmmm : (mm : ℝ) ≤ Su.m := by rw [hmmR]; exact min_le_left _ _
  have hmn : (Su.m : ℝ) ≤ n := by exact_mod_cast Su.m_le_card
  have hratio' : (2 : ℝ) ^ J * n / Nint ≤ η / 40 * n := hratio
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hX : 2 * (n : ℝ) / ((J : ℝ) - 1) ≤ η2 * n := by
    have : 2 * (n : ℝ) / ((J : ℝ) - 1) = 2 / ((J : ℝ) - 1) * n := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hJbound hn0
  have hη2η : η2 * n ≤ η / 100 * n := by
    have : η2 ≤ η / 100 := by rw [hη2]; nlinarith
    exact mul_le_mul_of_nonneg_right this hn0
  -- blow
  have hblow : 2 * η / 5 * n ≤ 2 * ((S k).card : ℝ) - M - 2 ^ J * n / Nint := by
    rw [hMR]; linarith
  have hmM : 2 * η / 5 * n ≤ (Su.m : ℝ) - M := by
    rw [hMR]; linarith
  have hC1 : 8 * (Su.e : ℝ) + 2 * n / ((J : ℝ) - 1) <
      2 * ((S k).card : ℝ) - M - 2 ^ J * n / Nint := by linarith
  have hC3 : 4 * (Su.e : ℝ) * Su.m + 2 * n / ((J : ℝ) - 1) * M <
      (2 * ((S k).card : ℝ) - M - 2 ^ J * n / Nint) * ((Su.m : ℝ) - M) := by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hMn : (M : ℝ) ≤ n := by exact_mod_cast (le_trans hMm Su.m_le_card)
    have he0 : (0 : ℝ) ≤ Su.e := Nat.cast_nonneg _
    have hη2n : (0 : ℝ) ≤ η2 * n := by positivity
    have l1 : 4 * (Su.e : ℝ) * Su.m ≤ 4 * (η2 * n) * n := by
      have a1 : (Su.e : ℝ) * Su.m ≤ (η2 * n) * Su.m :=
        mul_le_mul_of_nonneg_right heR (Nat.cast_nonneg _)
      have a2 : (η2 * n) * (Su.m : ℝ) ≤ (η2 * n) * n := mul_le_mul_of_nonneg_left hmn hη2n
      linarith
    have l2 : 2 * (n : ℝ) / ((J : ℝ) - 1) * M ≤ η2 * n * n := by
      have hXn0 : (0 : ℝ) ≤ 2 * (n : ℝ) / ((J : ℝ) - 1) := by
        have : (0 : ℝ) < (J : ℝ) - 1 := by linarith
        positivity
      have a1 : 2 * (n : ℝ) / ((J : ℝ) - 1) * M ≤ 2 * (n : ℝ) / ((J : ℝ) - 1) * n :=
        mul_le_mul_of_nonneg_left hMn hXn0
      have a2 : 2 * (n : ℝ) / ((J : ℝ) - 1) * n ≤ η2 * n * n := mul_le_mul_of_nonneg_right hX hn0
      linarith
    have hb0 : (0 : ℝ) ≤ 2 * η / 5 * n := by positivity
    have r1 : (2 * η / 5 * n) * (2 * η / 5 * n) ≤
        (2 * ((S k).card : ℝ) - M - 2 ^ J * n / Nint) * ((Su.m : ℝ) - M) := by
      have a1 : (2 * η / 5 * n) * (2 * η / 5 * n) ≤ (2 * η / 5 * n) * ((Su.m : ℝ) - M) :=
        mul_le_mul_of_nonneg_left hmM hb0
      have a2 : (2 * η / 5 * n) * ((Su.m : ℝ) - M) ≤
          (2 * ((S k).card : ℝ) - M - 2 ^ J * n / Nint) * ((Su.m : ℝ) - M) :=
        mul_le_mul_of_nonneg_right hblow (by linarith)
      linarith
    have hcmp : 4 * (η2 * n) * n + η2 * n * n < (2 * η / 5 * n) * (2 * η / 5 * n) := by
      rw [hη2]
      have : 0 < η ^ 2 * (n : ℝ) ^ 2 := by
        have : (0 : ℝ) < n := by linarith
        positivity
      nlinarith
    linarith
  have hlt := hdeg hC1 hC3 u hu y hy
  -- conclude
  have hc := card_slow_add_degE (δ := A.δ k) (t + Su.P) (img (A.δ k) Su.R u) hy
  have hY := Su.Ru_loss u hu
  have hfin : mm ≤ ((img (A.δ k) Su.R u).filter (fun z => z ≠ y ∧
      ¬ Mergeable (A.δ k) (t + Su.P) y z)).card + E := by omega
  have hfinR : (mm : ℝ) ≤ (((img (A.δ k) Su.R u).filter (fun z => z ≠ y ∧
      ¬ Mergeable (A.δ k) (t + Su.P) y z)).card : ℝ) + E := by exact_mod_cast hfin
  linarith

end SeqData

end Cerny
