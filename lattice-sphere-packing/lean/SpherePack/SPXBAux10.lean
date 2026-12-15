import SpherePack.SPXBAux9

/-!
# Pulling back the `J_*`-part along `π_c` (proof of Proposition 6.1)
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- `(ℓ, t) ↦ (π_c ℓ, λ_c(ℓ)⁻¹ t)` -/
def σc (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (q : Yc p k 𝓛) : Yc p k (𝓛.image (B.πc c)) :=
  ⟨(B.πc c q.1.1, (B.lamc c q.1.1)⁻¹ * q.1.2), Finset.mem_image_of_mem _ q.2.1,
    mul_ne_zero (inv_ne_zero (B.lamc_ne c _)) q.2.2⟩

lemma mem_image_πc (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (ℓ : Line p k) :
    B.πc c ℓ ∈ 𝓛.image (B.πc c) ↔ ℓ ∈ 𝓛 := by
  constructor
  · intro h
    obtain ⟨ℓ₀, h₀, he⟩ := Finset.mem_image.1 h
    rwa [← B.πc_inj c he]
  · exact Finset.mem_image_of_mem _

lemma σc_bij (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) : Function.Bijective (B.σc c 𝓛) := by
  refine ⟨fun q₁ q₂ h => ?_, fun q' => ?_⟩
  · have h1 := congrArg (fun q => q.1.1) h
    have h2 := congrArg (fun q => q.1.2) h
    simp only [σc] at h1 h2
    have hl := B.πc_inj c h1
    rw [hl] at h2
    have := mul_left_cancel₀ (inv_ne_zero (B.lamc_ne c q₂.1.1)) h2
    exact Subtype.ext (Prod.ext hl this)
  · obtain ⟨⟨ℓ', t'⟩, h1, h2⟩ := q'
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 h1
    refine ⟨⟨(ℓ, B.lamc c ℓ * t'), hℓ, mul_ne_zero (B.lamc_ne c ℓ) h2⟩, ?_⟩
    apply Subtype.ext
    simp only [σc]
    rw [← mul_assoc, inv_mul_cancel₀ (B.lamc_ne c ℓ), one_mul]

lemma lf_comp (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : Yc p k (𝓛.image (B.πc c)) → ℝ)
    (ℓ : Line p k) (t : ZMod p) :
    lf 𝓛 (f ∘ B.σc c 𝓛) ℓ t = lf (𝓛.image (B.πc c)) f (B.πc c ℓ) ((B.lamc c ℓ)⁻¹ * t) := by
  have hne : ∀ t : ZMod p, t ≠ 0 →
      lf 𝓛 (f ∘ B.σc c 𝓛) ℓ t = lf (𝓛.image (B.πc c)) f (B.πc c ℓ) ((B.lamc c ℓ)⁻¹ * t) := by
    intro t ht
    have ht' : (B.lamc c ℓ)⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero (B.lamc_ne c ℓ)) ht
    unfold lf ex
    rw [if_neg ht, if_neg ht', sub_zero, sub_zero]
    by_cases hℓ : ℓ ∈ 𝓛
    · rw [dif_pos ⟨hℓ, ht⟩, dif_pos ⟨(B.mem_image_πc c 𝓛 ℓ).2 hℓ, ht'⟩]
      rfl
    · rw [dif_neg (fun h => hℓ h.1), dif_neg (fun h => hℓ ((B.mem_image_πc c 𝓛 ℓ).1 h.1))]
  by_cases ht : t = 0
  · subst ht
    refine SPAux.eq_zero_of_sum_eq (f := fun t => lf 𝓛 (f ∘ B.σc c 𝓛) ℓ t)
      (g := fun t => lf (𝓛.image (B.πc c)) f (B.πc c ℓ) ((B.lamc c ℓ)⁻¹ * t))
      (lf_sum 𝓛 _ ℓ) ?_ hne
    rw [← lf_sum (𝓛.image (B.πc c)) f (B.πc c ℓ)]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ _ (inv_ne_zero (B.lamc_ne c ℓ))) _ _ (fun t => rfl)
  · exact hne t ht

lemma gf_comp (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : Yc p k (𝓛.image (B.πc c)) → ℝ)
    (y : Fin k → ZMod p) :
    gf 𝓛 (f ∘ B.σc c 𝓛) (B.Tl c y) = gf (𝓛.image (B.πc c)) f y := by
  rw [gf_apply, gf_apply]
  simp only [lf_comp, B.dot_Tl, ← mul_assoc, inv_mul_cancel₀ (B.lamc_ne c _), one_mul]
  exact (B.πc_bij c).sum_comp (fun ℓ' => lf (𝓛.image (B.πc c)) f ℓ' (SPReg.dot p k ℓ'.1 y))

/-- pull-back of a function on the `J_*`-part -/
def pb (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : B.YJ (𝓛.image (B.πc c)) → ℝ) : B.YJ 𝓛 → ℝ :=
  fun x => f (x.1, B.σc c 𝓛 x.2)

lemma bOf_pb (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : B.YJ (𝓛.image (B.πc c)) → ℝ) (j i z) :
    B.bOf 𝓛 (B.pb c 𝓛 f) j i z = B.bOf (𝓛.image (B.πc c)) f j i ((c : Fld p k) * z) := by
  simp only [bOf, pb]
  rw [← B.Tl_symm c z]
  exact B.gf_comp c 𝓛 (fun q => f ((j, i), q)) _

lemma RJ_pb (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : B.YJ (𝓛.image (B.πc c)) → ℝ)
    (hf : f ∈ B.RJ (𝓛.image (B.πc c))) : B.pb c 𝓛 f ∈ B.RJ 𝓛 := by
  intro a y
  rw [← B.Tl_inv c y]
  have := B.gf_comp c 𝓛 (fun q => f (a, q)) (B.e.symm ((c : Fld p k) * B.e y))
  simp only [pb]
  change ∃ n : ℤ, gf 𝓛 ((fun q => f (a, q)) ∘ B.σc c 𝓛) _ = n
  rw [this]
  exact hf a _

lemma mulPerm_inv_apply (c : (Fld p k)ˣ) (f : Fin k → Fld p k → ℤ) (i z) :
    mulPerm p k c⁻¹ f i z = f i ((c : Fld p k) * z) := by
  simp [mulPerm]

lemma PJ_pb (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : B.YJ (𝓛.image (B.πc c)) → ℝ)
    (hf : f ∈ B.PJ (𝓛.image (B.πc c))) : B.pb c 𝓛 f ∈ B.PJ 𝓛 := by
  obtain ⟨hR, b, hb, hbf⟩ := hf
  refine ⟨B.RJ_pb c 𝓛 f hR, fun j => mulPerm p k c⁻¹ (b j), fun j => B.D.mul _ _ (hb j),
    fun j i z => ?_⟩
  rw [bOf_pb, hbf]
  show _ = ((mulPerm p k c⁻¹ (b j) i z : ℤ) : ℝ)
  rw [mulPerm_inv_apply]

/-- `ψ = 0` is preserved by `mulPerm` (all groups of outputs are complete since `k ∣ v`) -/
lemma ψt_mulPerm (b : Fin B.nG → Fin k → Fld p k → ℤ) (hb : ∀ j, b j ∈ B.D.J) (h0 : B.ψt b = 0)
    (c' : (Fld p k)ˣ) : B.ψt (fun j => mulPerm p k c' (b j)) = 0 := by
  classical
  funext m'
  let G : Finset (Fin B.D.m) := Finset.univ.filter (fun g => ∃ m'' : Fin v, B.oj m'' = B.oj m' ∧ B.og m'' = g)
  have hG : ∀ g ∈ G, B.D.ψ (b (B.oj m')) g = 0 := by
    intro g hg
    obtain ⟨m'', hj, hg'⟩ := (Finset.mem_filter.1 hg).2
    funext i
    have hlt : m''.1 / k * k + i.1 < v := by
      have h1 : m''.1 / k < v / k := by
        rw [Nat.div_lt_iff_lt_mul B.hk, Nat.div_mul_cancel B.hkv]; exact m''.2
      have h2 : (m''.1 / k + 1) * k ≤ v / k * k := Nat.mul_le_mul_right _ h1
      rw [Nat.div_mul_cancel B.hkv] at h2
      have := i.2
      nlinarith
    let m3 : Fin v := ⟨m''.1 / k * k + i.1, hlt⟩
    have hq : m3.1 / k = m''.1 / k := by
      show (m''.1 / k * k + i.1) / k = m''.1 / k
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.hk, Nat.div_eq_of_lt i.2, zero_add]
    have hr : m3.1 % k = i.1 := by
      show (m''.1 / k * k + i.1) % k = i.1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    have e1 : B.oj m3 = B.oj m' := by rw [← hj]; exact Fin.ext (by simp [oj, hq])
    have e2 : B.og m3 = g := by rw [← hg']; exact Fin.ext (by simp [og, hq])
    have e3 : B.oi m3 = i := Fin.ext (by simp [oi, hr])
    have := congrFun h0 m3
    simp only [ψt, Pi.zero_apply] at this
    rw [e1, e2, e3] at this
    exact this
  have := B.D.ker G c' (b (B.oj m')) (hb _) hG (B.og m')
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, m', rfl, rfl⟩)
  simp only [ψt, Pi.zero_apply]
  rw [this]; rfl

lemma KJ_pb (c : (Fld p k)ˣ) (𝓛 : Finset (Line p k)) (f : B.YJ (𝓛.image (B.πc c)) → ℝ)
    (hf : f ∈ B.KJ (𝓛.image (B.πc c))) : B.pb c 𝓛 f ∈ B.KJ 𝓛 := by
  obtain ⟨hR, b, hb, hbf, hψ⟩ := hf
  refine ⟨B.RJ_pb c 𝓛 f hR, fun j => mulPerm p k c⁻¹ (b j), fun j => B.D.mul _ _ (hb j),
    fun j i z => ?_, B.ψt_mulPerm b hb hψ c⁻¹⟩
  rw [bOf_pb, hbf]
  show _ = ((mulPerm p k c⁻¹ (b j) i z : ℤ) : ℝ)
  rw [mulPerm_inv_apply]

end BD
end SPXBAux
end SpherePack
