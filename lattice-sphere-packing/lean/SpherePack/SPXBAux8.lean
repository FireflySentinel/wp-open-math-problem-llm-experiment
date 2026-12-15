import SpherePack.SPXBAux7

/-!
# The sections of the glued lattice: trivial coordinates (proof of Proposition 6.1)

`covol (Γ ∩ fibSec 𝓛 true) = covol (NN (PJ 𝓛))` (projection, slice `ℤ^v`) and
`covol (Γ ∩ fibSec 𝓛 false) = covol (NN (KJ 𝓛))`, in Y-coordinates.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

/-- Y-points with `e = true` -/
def eTr (u v : ℕ) (𝓛 : Finset (Line p k)) : YF p k u v 𝓛 true ≃ (Fin u × Yc p k 𝓛) ⊕ Fin v where
  toFun y := match y with
    | ⟨Sum.inl (ℓ, κ, t), h⟩ => Sum.inl (κ, ⟨(ℓ, t), h⟩)
    | ⟨Sum.inr m, _⟩ => Sum.inr m
  invFun z := match z with
    | Sum.inl (κ, q) => ⟨Sum.inl (q.1.1, κ, q.1.2), q.2⟩
    | Sum.inr m => ⟨Sum.inr m, rfl⟩
  left_inv y := by
    rcases y with ⟨⟨ℓ, κ, t⟩ | m, h⟩ <;> rfl
  right_inv z := by
    rcases z with ⟨κ, ⟨⟨ℓ, t⟩, h⟩⟩ | m <;> rfl

/-- Y-points with `e = false` -/
def eFa (u v : ℕ) (𝓛 : Finset (Line p k)) : YF p k u v 𝓛 false ≃ Fin u × Yc p k 𝓛 where
  toFun y := match y with
    | ⟨Sum.inl (ℓ, κ, t), h⟩ => (κ, ⟨(ℓ, t), h⟩)
    | ⟨Sum.inr _, h⟩ => absurd h (by simp [yF])
  invFun z := ⟨Sum.inl (z.2.1.1, z.1, z.2.1.2), z.2.2⟩
  left_inv y := by
    rcases y with ⟨⟨ℓ, κ, t⟩ | m, h⟩
    · rfl
    · exact absurd h (by simp [yF])
  right_inv z := by
    rcases z with ⟨κ, ⟨⟨ℓ, t⟩, h⟩⟩; rfl

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

lemma sandw : Sandw p k u v B.Γ := ⟨B.sandwich1, B.sandwich2⟩

lemma mem_MF_iff (𝓛 : Finset (Line p k)) (e : Bool) (x : YF p k u v 𝓛 e → ℝ) :
    x ∈ MF p k u v B.Γ 𝓛 e ↔ (∀ κ y, ∃ n : ℤ, gf 𝓛 (copyF x κ) y = n) ∧
      ∃ b : Fin B.nG → Fin k → Fld p k → ℤ, (∀ j, b j ∈ B.D.J) ∧
        (∀ j i z, gf 𝓛 (copyF x (B.cp j i)) (B.e.symm z) = b j i z) ∧
        ∃ w : Fin v → ℤ, (∀ m', (p : ℝ) ^ s * extF p k u v 𝓛 e x (Sum.inr m') = w m') ∧
          ∀ m', (w m' : ZMod (p ^ s)) = B.ψt b m' := by
  rw [mem_MF]
  show B.Mem _ ↔ _
  unfold Mem
  simp only [Gc_extF]
  have h0 := ((mem_fibSec p k u v 𝓛 e _).1 (extF_mem p k u v 𝓛 e x)).1
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨h0, h2, h3⟩

theorem covol_MF_true (𝓛 : Finset (Line p k)) :
    haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 true).1
    haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 true).2
    haveI := (B.NN_lat 𝓛 (B.PJ 𝓛) (fun f hf => B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf))).1
    haveI := (B.NN_lat 𝓛 (B.PJ 𝓛) (fun f hf => B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf))).2
    ZLattice.covolume (MF p k u v B.Γ 𝓛 true) = ZLattice.covolume (B.NN 𝓛 (B.PJ 𝓛)) := by
  haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 true).1
  haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 true).2
  haveI := (B.NN_lat 𝓛 (B.PJ 𝓛) (fun f hf => B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf))).1
  haveI := (B.NN_lat 𝓛 (B.PJ 𝓛) (fun f hf => B.KJ_le 𝓛 (B.pk_mem 𝓛 f hf))).2
  classical
  let φ : ((Fin u × Yc p k 𝓛) ⊕ Fin v → ℝ) ≃ₗ[ℝ] (YF p k u v 𝓛 true → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (eTr u v 𝓛)
  let LT : Submodule ℤ ((Fin u × Yc p k 𝓛) ⊕ Fin v → ℝ) :=
    ZLattice.comap ℝ (MF p k u v B.Γ 𝓛 true) φ.toContinuousLinearEquiv.toLinearMap
  have h1 := instIsZLatticeComap ℝ (MF p k u v B.Γ 𝓛 true) φ.toContinuousLinearEquiv
  have hLT : ∀ w, w ∈ LT ↔ (fun y => w (eTr u v 𝓛 y)) ∈ MF p k u v B.Γ 𝓛 true := fun w => Iff.rfl
  have hR : ZLattice.covolume (MF p k u v B.Γ 𝓛 true) = ZLattice.covolume LT :=
    covol_reindex (eTr u v 𝓛) LT _ (fun g => by
      rw [hLT]; simp only [Equiv.symm_apply_apply])
  have hcopy : ∀ (g : Fin u × Yc p k 𝓛 → ℝ) (w : Fin v → ℝ) κ,
      copyF (fun y => Sum.elim g w (eTr u v 𝓛 y)) κ = fun q => g (κ, q) := fun g w κ => rfl
  have htriv : ∀ (g : Fin u × Yc p k 𝓛 → ℝ) (w : Fin v → ℝ) m',
      extF p k u v 𝓛 true (fun y => Sum.elim g w (eTr u v 𝓛 y)) (Sum.inr m') = w m' := by
    intro g w m'
    exact extF_Y p k u v 𝓛 true _ ⟨Sum.inr m', rfl⟩
  have hps : (0 : ℝ) < (p : ℝ) ^ s := pow_pos SPAux.p_pos' s
  have hP : ∀ g, g ∈ B.NN 𝓛 (B.PJ 𝓛) ↔ ∃ w, Sum.elim g w ∈ LT := by
    intro g
    constructor
    · rintro ⟨hc, -, b, hb, hbf⟩
      refine ⟨fun m' => (((B.ψt b m').val : ℕ) : ℝ) / (p : ℝ) ^ s, ?_⟩
      rw [hLT, mem_MF_iff]
      simp only [hcopy, htriv]
      refine ⟨fun κ y => hc κ y, b, hb, fun j i z => hbf j i z,
        fun m' => ((B.ψt b m').val : ℤ), fun m' => ?_, fun m' => ?_⟩
      · field_simp; push_cast; ring
      · simp
    · rintro ⟨w, hw⟩
      rw [hLT, mem_MF_iff] at hw
      simp only [hcopy] at hw
      obtain ⟨hc, b, hb, hbf, -⟩ := hw
      exact ⟨hc, fun a y => hc (B.cp a.1 a.2) y, b, hb, hbf⟩
  have hQ : ∀ w, w ∈ Zpi (Fin v) ↔ Sum.elim (0 : Fin u × Yc p k 𝓛 → ℝ) w ∈ LT := by
    intro w
    have hg0 : ∀ κ, gf 𝓛 (fun q : Yc p k 𝓛 => (0 : Fin u × Yc p k 𝓛 → ℝ) (κ, q)) = 0 :=
      fun κ => funext fun y => gf_zero 𝓛 y
    constructor
    · intro hw
      choose n hn using (mem_Zpi w).1 hw
      rw [hLT, mem_MF_iff]
      simp only [hcopy, htriv, hg0]
      refine ⟨fun κ y => ⟨0, by simp⟩, 0, fun j => B.D.J.zero_mem, fun j i z => by simp,
        fun m' => p ^ s * n m', fun m' => by rw [hn]; push_cast; ring, fun m' => ?_⟩
      rw [B.ψt_zero]
      have h0 : ((p : ZMod (p ^ s))) ^ s = 0 := by
        rw [← Nat.cast_pow]; exact ZMod.natCast_self _
      push_cast; rw [h0, zero_mul]; rfl
    · intro hw
      rw [hLT, mem_MF_iff] at hw
      simp only [hcopy, htriv, hg0] at hw
      obtain ⟨-, b, -, hbf, w', hw1, hw2⟩ := hw
      have hb0 : b = 0 := by
        funext j i z
        have := hbf j i z
        simp only [Pi.zero_apply] at this
        exact_mod_cast this.symm
      rw [hb0, B.ψt_zero] at hw2
      rw [mem_Zpi]
      intro m'
      have h2 := hw2 m'
      simp only [Pi.zero_apply] at h2
      have hdvd : ((p ^ s : ℕ) : ℤ) ∣ w' m' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have h1 := hw1 m'
      rw [hc] at h1
      push_cast at h1
      exact mul_left_cancel₀ hps.ne' h1
  rw [hR, covol_proj LT (B.NN 𝓛 (B.PJ 𝓛)) (Zpi (Fin v)) hP hQ, covol_Zpi, mul_one]

theorem covol_MF_false (𝓛 : Finset (Line p k)) :
    haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 false).1
    haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 false).2
    haveI := (B.NN_lat 𝓛 (B.KJ 𝓛) (fun f hf => B.pk_mem 𝓛 f hf)).1
    haveI := (B.NN_lat 𝓛 (B.KJ 𝓛) (fun f hf => B.pk_mem 𝓛 f hf)).2
    ZLattice.covolume (MF p k u v B.Γ 𝓛 false) = ZLattice.covolume (B.NN 𝓛 (B.KJ 𝓛)) := by
  haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 false).1
  haveI := (MF_lat p k u v B.Γ B.sandw 𝓛 false).2
  haveI := (B.NN_lat 𝓛 (B.KJ 𝓛) (fun f hf => B.pk_mem 𝓛 f hf)).1
  haveI := (B.NN_lat 𝓛 (B.KJ 𝓛) (fun f hf => B.pk_mem 𝓛 f hf)).2
  refine covol_reindex (eFa u v 𝓛) (B.NN 𝓛 (B.KJ 𝓛)) _ (fun x => ?_)
  have hcopy : ∀ κ, copyF x κ = fun q => x ((eFa u v 𝓛).symm (κ, q)) := fun κ => rfl
  have htriv : ∀ m', extF p k u v 𝓛 false x (Sum.inr m') = 0 := fun m' =>
    ((mem_fibSec p k u v 𝓛 false _).1 (extF_mem p k u v 𝓛 false x)).2.2 rfl m'
  rw [mem_MF_iff]
  simp only [hcopy, htriv, mul_zero]
  constructor
  · rintro ⟨hc, b, hb, hbf, w, hw1, hw2⟩
    have hw0 : w = 0 := funext fun m' => by exact_mod_cast (hw1 m').symm
    refine ⟨hc, fun a y => hc (B.cp a.1 a.2) y, b, hb, hbf, ?_⟩
    funext m'
    rw [← hw2 m', hw0]; simp
  · rintro ⟨hc, -, b, hb, hbf, hψ⟩
    exact ⟨hc, b, hb, hbf, 0, fun m' => by simp, fun m' => by rw [hψ]; simp⟩

end BD
end SPXBAux
end SpherePack
