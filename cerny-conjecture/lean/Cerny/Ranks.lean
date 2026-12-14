import Cerny.Chain
import Cerny.ShortWord

/-!
# Ranks: the numbers λ_r and Δ_r, and the first half (Section 7.1)
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Deficiency of a word. -/
def defi (δ : Q → α → Q) (w : List α) : ℕ := Fintype.card Q - (img δ univ w).card

/-- λ_r: least length of a word of deficiency at least r (0 if none). -/
noncomputable def lam (δ : Q → α → Q) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ r ≤ defi δ w then Nat.find h else 0

variable {δ : Q → α → Q}

lemma defi_le (w : List α) : defi δ w ≤ Fintype.card Q := Nat.sub_le _ _

lemma card_img_add_defi (w : List α) : (img δ univ w).card + defi δ w = Fintype.card Q := by
  have := card_img_le (δ := δ) (univ : Finset Q) w
  rw [card_univ] at this
  unfold defi; omega

lemma exists_defi (hsync : Synchronizing δ) [Nonempty Q] {r : ℕ} (hr : r ≤ Fintype.card Q - 1) :
    ∃ w : List α, r ≤ defi δ w := by
  obtain ⟨w, hw⟩ := hsync
  refine ⟨w, ?_⟩
  obtain ⟨q0⟩ := ‹Nonempty Q›
  have hsub : img δ univ w ⊆ {run δ q0 w} := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := mem_img.1 hx
    rw [mem_singleton, hw p q0]
  have := card_le_card hsub
  rw [card_singleton] at this
  have := card_img_add_defi (δ := δ) w
  omega

lemma lam_spec (hsync : Synchronizing δ) [Nonempty Q] {r : ℕ} (hr : r ≤ Fintype.card Q - 1) :
    ∃ w : List α, w.length = lam δ r ∧ r ≤ defi δ w := by
  classical
  have h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ r ≤ defi δ w := by
    obtain ⟨w, hw⟩ := exists_defi hsync hr; exact ⟨_, w, rfl, hw⟩
  unfold lam
  rw [dif_pos h]
  exact Nat.find_spec h

lemma lam_le {r : ℕ} {w : List α} (hw : r ≤ defi δ w) : lam δ r ≤ w.length := by
  classical
  have h : ∃ ℓ, ∃ w : List α, w.length = ℓ ∧ r ≤ defi δ w := ⟨_, w, rfl, hw⟩
  unfold lam
  rw [dif_pos h]
  exact Nat.find_min' h ⟨w, rfl, hw⟩

lemma lam_mono (hsync : Synchronizing δ) [Nonempty Q] {r r' : ℕ} (h : r ≤ r')
    (hr' : r' ≤ Fintype.card Q - 1) : lam δ r ≤ lam δ r' := by
  obtain ⟨w, hwl, hw⟩ := lam_spec hsync hr'
  rw [← hwl]
  exact lam_le (h.trans hw)

/-- If Δ_r > 0, a word achieving λ_r has deficiency exactly r. -/
lemma defi_eq_of_lt (hsync : Synchronizing δ) [Nonempty Q] {r : ℕ}
    (hr : r + 1 ≤ Fintype.card Q - 1) (hlt : lam δ r < lam δ (r + 1)) {w : List α}
    (hwl : w.length = lam δ r) (hw : r ≤ defi δ w) : defi δ w = r := by
  by_contra hne
  have := lam_le (δ := δ) (r := r + 1) (w := w) (by omega)
  omega

/-- Compressing the image of a λ_r-word bounds λ_{r+1}. -/
lemma lam_succ_le {r : ℕ} {w w' : List α} (hw : r ≤ defi δ w)
    (hc : (img δ (img δ univ w) w').card < (img δ univ w).card) :
    lam δ (r + 1) ≤ w.length + w'.length := by
  have h1 : r + 1 ≤ defi δ (w ++ w') := by
    have a := card_img_add_defi (δ := δ) w
    have b := card_img_add_defi (δ := δ) (w ++ w')
    rw [img_append] at b
    omega
  have := lam_le h1
  simpa using this

/-- Telescoping: λ_b = λ_a + Σ_{a ≤ r < b} Δ_r. -/
lemma lam_telescope (hsync : Synchronizing δ) [Nonempty Q] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card Q - 1) :
    lam δ b = lam δ a + ∑ r ∈ Ico a b, (lam δ (r + 1) - lam δ r) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ← add_assoc, ← ih (by omega)]
    have h2 : lam δ b ≤ lam δ (b + 1) := lam_mono (δ := δ) hsync (by omega) hb
    omega

/-- A reset word of length λ_{n-1}. -/
lemma reset_of_lam (hsync : Synchronizing δ) [Nonempty Q] :
    ∃ w : List α, IsReset δ w ∧ w.length = lam δ (Fintype.card Q - 1) := by
  obtain ⟨w, hwl, hw⟩ := lam_spec (δ := δ) hsync (le_refl (Fintype.card Q - 1))
  refine ⟨w, ?_, hwl⟩
  have h1 := card_img_add_defi (δ := δ) w
  have hpos : 0 < (img δ univ w).card := card_pos.2 (img_nonempty univ_nonempty w)
  have h2 : (img δ univ w).card = 1 := by omega
  obtain ⟨x, hx⟩ := card_eq_one.1 h2
  intro p q
  have hp : run δ p w ∈ img δ univ w := run_mem_img (mem_univ p) w
  have hq : run δ q w ∈ img δ univ w := run_mem_img (mem_univ q) w
  rw [hx, mem_singleton] at hp hq
  rw [hp, hq]

/-- Δ_r ≤ C(n,2) for r ≤ n - 2. -/
lemma delta_le_choose (hsync : Synchronizing δ) [Nonempty Q] {r : ℕ}
    (hr : r + 1 ≤ Fintype.card Q - 1) :
    2 * (lam δ (r + 1) - lam δ r) ≤ Fintype.card Q * (Fintype.card Q - 1) := by
  obtain ⟨w, hwl, hw⟩ := lam_spec (δ := δ) hsync (show r ≤ Fintype.card Q - 1 by omega)
  have h1 := card_img_add_defi (δ := δ) w
  by_cases hlt : lam δ r < lam δ (r + 1)
  · have hde := defi_eq_of_lt hsync hr hlt hwl hw
    obtain ⟨w', hw'l, hw'⟩ := compress_le_choose δ hsync (img δ univ w) (by omega)
    have := lam_succ_le (δ := δ) hw hw'
    omega
  · omega

end Cerny
