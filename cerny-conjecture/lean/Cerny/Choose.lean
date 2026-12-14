import Cerny.Ranks
import Cerny.Clique

/-!
# Section 2.2: choosing L with a small deficiency increment
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}

/-- D(t): the largest deficiency of a word of length at most t. -/
noncomputable def Dmax (δ : Q → α → Q) (t : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun d => ∃ w : List α, w.length ≤ t ∧ d ≤ defi δ w) (Fintype.card Q)

lemma Dmax_spec (t : ℕ) : ∃ w : List α, w.length ≤ t ∧ Dmax δ t ≤ defi δ w := by
  classical
  unfold Dmax
  by_cases h : Nat.findGreatest (fun d => ∃ w : List α, w.length ≤ t ∧ d ≤ defi δ w)
      (Fintype.card Q) = 0
  · rw [h]; exact ⟨[], by simp, Nat.zero_le _⟩
  · exact Nat.findGreatest_spec (P := fun d => ∃ w : List α, w.length ≤ t ∧ d ≤ defi δ w)
      (m := Nat.findGreatest (fun d => ∃ w : List α, w.length ≤ t ∧ d ≤ defi δ w)
        (Fintype.card Q)) (Nat.findGreatest_le _) (Nat.findGreatest_eq_iff.1 rfl |>.2.1 h)

lemma le_Dmax {t : ℕ} {w : List α} (hw : w.length ≤ t) : defi δ w ≤ Dmax δ t := by
  classical
  unfold Dmax
  exact Nat.le_findGreatest (defi_le w) ⟨w, hw, le_rfl⟩

lemma Dmax_le (t : ℕ) : Dmax δ t ≤ Fintype.card Q := by
  classical
  unfold Dmax; exact Nat.findGreatest_le _

lemma Dmax_mono {s t : ℕ} (h : s ≤ t) : Dmax δ s ≤ Dmax δ t := by
  obtain ⟨w, hw, hd⟩ := Dmax_spec (δ := δ) s
  exact hd.trans (le_Dmax (hw.trans h))

/-- Existence of the data of Section 2.2: for P ≥ n - 1, L0 and K ≥ 1 there is a Setup with
this P, L0 ≤ L ≤ 2^K (L0 + P), K e ≤ n and D(L) = n - m. -/
theorem exists_setup (P L0 K : ℕ) (hP : Fintype.card Q - 1 ≤ P) (hK : 1 ≤ K) :
    ∃ Su : Setup δ, Su.P = P ∧ L0 ≤ Su.L ∧ Su.L ≤ 2 ^ K * (L0 + P) ∧
      K * Su.e ≤ Fintype.card Q ∧ Dmax δ Su.L + Su.m = Fintype.card Q := by
  classical
  let Ls : ℕ → ℕ := fun i => 2 ^ i * (L0 + P) - P
  have hLs0 : Ls 0 = L0 := by simp [Ls]
  have hLs_succ : ∀ i, Ls (i + 1) = 2 * Ls i + P := by
    intro i
    simp only [Ls]
    have h1 : P ≤ 2 ^ i * (L0 + P) := by
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      nlinarith
    rw [pow_succ]
    have : 2 ^ i * 2 * (L0 + P) = 2 * (2 ^ i * (L0 + P)) := by ring
    rw [this]
    omega
  have hLs_mono : ∀ i, Ls i ≤ Ls (i + 1) := fun i => by rw [hLs_succ]; omega
  have hLs_ge : ∀ i, L0 ≤ Ls i := by
    intro i
    induction i with
    | zero => rw [hLs0]
    | succ i ih => exact ih.trans (hLs_mono i)
  let f : ℕ → ℕ := fun i => Fintype.card Q - Dmax δ (Ls i)
  obtain ⟨i, hi, hdrop⟩ := exists_small_drop f
    (fun i => by
      have := Dmax_mono (δ := δ) (hLs_mono i)
      simp only [f]; omega)
    K (Fintype.card Q) hK (by simp only [f]; omega)
  obtain ⟨v, hvl, hvd⟩ := Dmax_spec (δ := δ) (Ls i)
  have hvd' : defi δ v = Dmax δ (Ls i) := le_antisymm (le_Dmax hvl) hvd
  have hcv := card_img_add_defi (δ := δ) v
  have hDle := Dmax_le (δ := δ) (Ls i)
  have hDle' := Dmax_le (δ := δ) (Ls (i + 1))
  have hDmono := Dmax_mono (δ := δ) (hLs_mono i)
  refine ⟨{ L := Ls i, P := P, v := v, e := Dmax δ (Ls (i + 1)) - Dmax δ (Ls i), hP := hP,
            hv := hvl, hdef := ?_, hopt := ?_ }, rfl, hLs_ge i, ?_, ?_, ?_⟩
  · intro y hy
    have h1 : defi δ y ≤ Dmax δ (Ls (i + 1)) := le_Dmax (by rw [hLs_succ]; exact hy)
    have h2 := card_img_add_defi (δ := δ) y
    omega
  · intro y hy
    have h1 : defi δ y ≤ Dmax δ (Ls i) := le_Dmax hy
    have h2 := card_img_add_defi (δ := δ) y
    omega
  · show Ls i ≤ 2 ^ K * (L0 + P)
    simp only [Ls]
    have : 2 ^ i ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hi.le
    have := Nat.mul_le_mul_right (L0 + P) this
    omega
  · show K * (Dmax δ (Ls (i + 1)) - Dmax δ (Ls i)) ≤ Fintype.card Q
    have e : f i - f (i + 1) = Dmax δ (Ls (i + 1)) - Dmax δ (Ls i) := by simp only [f]; omega
    rw [← e]; exact hdrop
  · show Dmax δ (Ls i) + (img δ univ v).card = Fintype.card Q
    omega

end Cerny
