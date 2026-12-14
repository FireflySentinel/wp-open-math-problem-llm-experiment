import Cerny.TauA

/-!
# The step bound (10) along the sequence
-/

open Filter Topology Finset

namespace Cerny

universe u

namespace SeqData

variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}

/-- (10): for |S_k|/n → s > 0, the compression time of S_k is at most (g_c(s) + ε) n². -/
theorem tau_bound (D : SeqData A 𝓕) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (S : ∀ k, Finset (A.Q k)) (s : ℝ) (hs : 0 < s)
    (hSlim : Tendsto (fun k => ((S k).card : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 s))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in (𝓕 : Filter ℕ), ∃ w : List (A.α k),
      (w.length : ℝ) ≤ (gc c s + ε) * (A.n k : ℝ) ^ 2 ∧
        (img (A.δ k) (S k) w).card < (S k).card := by
  by_contra hcon
  have hneg := Ultrafilter.eventually_not.2 hcon
  have hg0 : 0 ≤ gc c s := gc_nonneg hc0 hc1
  set β' := gc c s + ε with hβ'
  set β := gc c s + ε / 2 with hβ
  have hS : ∀ᶠ k in (𝓕 : Filter ℕ), ∀ w : List (A.α k), w.length ≤ ⌊β' * (A.n k : ℝ) ^ 2⌋₊ →
      (img (A.δ k) (S k) w).card = (S k).card := by
    filter_upwards [hneg] with k hk w hw
    by_contra hne
    have hlt : (img (A.δ k) (S k) w).card < (S k).card := lt_of_le_of_ne (card_img_le _ _) hne
    apply hk
    refine ⟨w, ?_, hlt⟩
    have : (w.length : ℝ) ≤ ⌊β' * (A.n k : ℝ) ^ 2⌋₊ := by exact_mod_cast hw
    exact this.trans (Nat.floor_le (by positivity))
  have hββ' : β < β' := by rw [hβ, hβ']; linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  by_cases h2s : 2 * s < 1 - c
  · have hgc : gc c s = 1/2 - s - c * max (2 * s - c) 0 / 2 := by
      unfold gc; rw [if_pos (by linarith)]
    exact D.caseB_contra S s c hs hSlim hclim hc0 hc1 h2s β β' (by rw [hβ, hgc]; linarith)
      hββ' hβ0 hS
  · push Not at h2s
    have hgc : gc c s = c ^ 2 / 2 := by
      unfold gc; rw [if_neg (by linarith)]
    exact D.caseA_contra S s c hs hSlim hclim hc0 hc1 h2s β β' (by rw [hβ, hgc]; linarith)
      hββ' hβ0 hS

end SeqData

end Cerny
