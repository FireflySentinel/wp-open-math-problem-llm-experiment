module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import RevCA

@[expose] public section

/-!
# Proof of the statement in `Challenge.lean`

The counterexample is `RevCA.counterexampleCA` over the finite nonempty alphabet `RevCA.AlphaT`
constructed in `RevCA/CA3D.lean` from the two-dimensional subshifts of finite type `RevCA.ShiftX`
and `RevCA.ShiftY` (`RevCA/Factors2D.lean`, `RevCA/Quat.lean`, `RevCA/Positivity.lean`).
This file transports `RevCA.counterexampleCA` from `ℤ × ℤ × ℤ` to `Fin 3 → ℤ`, verifies that it is
a reversible 3D cellular automaton in the neighbourhood/local-rule sense, and bridges arbitrary
rectangular groupings and general fundamental-domain block permutations to
`RevCA.isLocallyReversible_implies_blocked_elem` and
`RevCA.counterexample_not_locally_reversible_blocked`.
-/

namespace ReversibleCellularAutomata

/-- A 3D cellular automaton on an alphabet `A`: a map on `A^{ℤ³}` given by a finite neighbourhood
`N ⊂ ℤ³` and a local rule `f : (N → A) → A`. -/
def IsCellularAutomaton {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (N : Finset (Fin 3 → ℤ)) (f : (N → A) → A),
    ∀ (c : (Fin 3 → ℤ) → A) (ξ : Fin 3 → ℤ),
      F c ξ = f (fun ν => c (ξ + ν.1))

/-- A 3D cellular automaton is reversible if it has a two-sided inverse that is also a 3D cellular
automaton. -/
def IsReversibleCA {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  IsCellularAutomaton F ∧
  ∃ G : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A),
    IsCellularAutomaton G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F

/-- Grouping cells of `ℤ³` into rectangular blocks of size `n 0 × n 1 × n 2`:
`groupConfig n c ζ ρ = c (i ↦ n i * ζ i + ρ i)`. -/
def groupConfig {A : Type*} (n : Fin 3 → ℕ) (c : (Fin 3 → ℤ) → A) :
    (Fin 3 → ℤ) → ((∀ i : Fin 3, Fin (n i)) → A) :=
  fun ζ ρ => c (fun i => (n i : ℤ) * ζ i + (ρ i : ℤ))

/-- A block permutation of `B^{ℤ³}`: given positive periods `m : Fin 3 → ℕ`, a finite set
`D ⊂ ℤ³` whose translates `D + m ⊙ κ` (`κ ∈ ℤ³`) partition `ℤ³`, and a permutation `π` of `B^D`,
`G` applies `π` independently to every block `D + m ⊙ κ`. -/
def IsBlockPermutation {B : Type*}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (m : Fin 3 → ℕ) (_ : ∀ i, 0 < m i) (D : Finset (Fin 3 → ℤ))
    (_ : Function.Bijective (fun p : (Fin 3 → ℤ) × D =>
      fun i : Fin 3 => (m i : ℤ) * p.1 i + p.2.1 i))
    (π : (D → B) ≃ (D → B)),
    ∀ (c : (Fin 3 → ℤ) → B) (κ : Fin 3 → ℤ) (ρ : D),
      G c (fun i => (m i : ℤ) * κ i + ρ.1 i) =
        π (fun ρ' => c (fun i => (m i : ℤ) * κ i + ρ'.1 i)) ρ

/-- A partial shift of `B^{ℤ³}`: given a finite track index `ι`, track alphabets `T : ι → Type`,
a bijection `χ : B ≃ ∀ i, T i`, and shift vectors `v : ι → ℤ³`, `G` shifts each track `i`
independently by `v i`. -/
def IsPartialShift {B : Type}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Type) (χ : B ≃ ∀ i, T i) (v : ι → Fin 3 → ℤ),
    ∀ (c : (Fin 3 → ℤ) → B) (ξ : Fin 3 → ℤ) (i : ι),
      χ (G c ξ) i = χ (c (ξ + v i)) i

/-- A map `F` on `A^{ℤ³}` is locally reversible if, after grouping cells into rectangular blocks
of some size `n 0 × n 1 × n 2` (`n i ≥ 1`), the grouped map `F^{[n]}` is a finite composition of
block permutations and partial shifts. -/
def IsLocallyReversible {A : Type}
    (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (n : Fin 3 → ℕ) (_ : ∀ i, 0 < n i)
    (Gs : List (((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A) →
                ((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A))),
    (∀ G ∈ Gs, IsBlockPermutation G ∨ IsPartialShift G) ∧
    ∀ c, groupConfig n (F c) = Gs.foldr (fun G acc => G ∘ acc) id (groupConfig n c)

/-! ### Bridge between `Fin 3 → ℤ` and `ℤ × ℤ × ℤ` -/

private def e3 : (Fin 3 → ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun ξ := (ξ 0, ξ 1, ξ 2)
  invFun p := fun i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  left_inv ξ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    rfl

private lemma e3_add (ξ ν : Fin 3 → ℤ) :
    e3 (ξ + ν) = ((e3 ξ).1 + (e3 ν).1, (e3 ξ).2.1 + (e3 ν).2.1, (e3 ξ).2.2 + (e3 ν).2.2) := rfl

private lemma e3_symm_add (p q : ℤ × ℤ × ℤ) :
    e3.symm (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2) = e3.symm p + e3.symm q := by
  apply e3.injective
  simp only [Equiv.apply_symm_apply, e3_add]

private def cfgEquiv {A : Type*} : ((Fin 3 → ℤ) → A) ≃ RevCA.Config3 A where
  toFun c p := c (e3.symm p)
  invFun c ξ := c (e3 ξ)
  left_inv c := by funext ξ; simp
  right_inv c := by funext p; simp

private def conjToFin3 {A : Type*} (F : RevCA.Config3 A → RevCA.Config3 A) :
    ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A) :=
  fun c => cfgEquiv.symm (F (cfgEquiv c))

private def conjToProd3 {A : Type*} (G : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) :
    RevCA.Config3 A → RevCA.Config3 A :=
  fun c => cfgEquiv (G (cfgEquiv.symm c))

private lemma ca3_to_isCellularAutomaton {A : Type*} [Nonempty A] (F : RevCA.CA3 A) :
    IsCellularAutomaton (conjToFin3 F.toFun) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let rxy : ℤ := F.xyRadius
  let rz : ℤ := F.zRadius
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-rxy) rxy ×ˢ (Finset.Icc (-rxy) rxy ×ˢ Finset.Icc (-rz) rz)
  let N : Finset (Fin 3 → ℤ) := box.map e3.symm.toEmbedding
  let f : (N → A) → A := fun u =>
    F.toFun (fun p => if h : e3.symm p ∈ N then u ⟨e3.symm p, h⟩ else a₀) (0, 0, 0)
  refine ⟨N, f, fun c ξ => ?_⟩
  change F.toFun (cfgEquiv c) (e3 ξ) = f (fun ν => c (ξ + ν.1))
  have hsh : F.toFun (cfgEquiv c) (e3 ξ) =
      F.toFun (RevCA.shift3 (e3 ξ) (cfgEquiv c)) (0, 0, 0) := by
    have := congr_fun (F.shift_eq (e3 ξ) (cfgEquiv c)) (0, 0, 0)
    simpa [RevCA.shift3_apply] using this.symm
  rw [hsh]
  apply F.local_eq
  intro dx dy dz hdx hdy hdz
  have hmem : e3.symm (0 + dx, 0 + dy, 0 + dz) ∈ N := by
    simp only [N, box, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(dx, dy, dz), ?_, by simp⟩
    exact ⟨abs_le.mp hdx, abs_le.mp hdy, abs_le.mp hdz⟩
  dsimp only [f]
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  simp only [RevCA.shift3_apply, cfgEquiv, Equiv.coe_fn_mk, zero_add]
  congr 1
  apply e3.injective
  simp [e3_add, add_comm]

private lemma revCA3_to_isReversibleCA {A : Type*} [Nonempty A] (F : RevCA.RevCA3 A) :
    IsReversibleCA (conjToFin3 F.toCA.toFun) := by
  refine ⟨ca3_to_isCellularAutomaton F.toCA, conjToFin3 F.invCA.toFun,
    ca3_to_isCellularAutomaton F.invCA, ?_, ?_⟩
  · intro c
    simp only [conjToFin3, Equiv.apply_symm_apply, F.left_inv, Equiv.symm_apply_apply]
  · intro c
    simp only [conjToFin3, Equiv.apply_symm_apply, F.right_inv, Equiv.symm_apply_apply]

/-! ### Bridging general block permutations and partial shifts to `RevCA` -/

private lemma blockPerm_to_periodicBlockPerm {B : Type}
    {G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)} (hG : IsBlockPermutation G) :
    RevCA.IsPeriodicBlockPerm (conjToProd3 G) := by
  classical
  rcases hG with ⟨m, hm, D, hbij, π, hGeq⟩
  let Φ : (Fin 3 → ℤ) × D ≃ (Fin 3 → ℤ) := Equiv.ofBijective _ hbij
  let p₁ := m 0; let p₂ := m 1; let p₃ := m 2
  have hp₁ : 0 < p₁ := hm 0
  have hp₂ : 0 < p₂ := hm 1
  have hp₃ : 0 < p₃ := hm 2
  let red : D → Fin p₁ × Fin p₂ × Fin p₃ := fun ρ =>
    (RevCA.modFin p₁ hp₁ (ρ.1 0), RevCA.modFin p₂ hp₂ (ρ.1 1), RevCA.modFin p₃ hp₃ (ρ.1 2))
  have hred_bij : Function.Bijective red := by
    constructor
    · intro ρ₁ ρ₂ hEq
      have h0 : ρ₁.1 0 % (p₁ : ℤ) = ρ₂.1 0 % (p₁ : ℤ) := by
        have := congr_arg (fun t => t.1.val) hEq
        dsimp only [red, RevCA.modFin] at this
        have h1 := Int.emod_nonneg (ρ₁.1 0) (ne_of_gt (by exact_mod_cast hp₁ : (0 : ℤ) < p₁))
        have h2 := Int.emod_nonneg (ρ₂.1 0) (ne_of_gt (by exact_mod_cast hp₁ : (0 : ℤ) < p₁))
        omega
      have h1 : ρ₁.1 1 % (p₂ : ℤ) = ρ₂.1 1 % (p₂ : ℤ) := by
        have := congr_arg (fun t => t.2.1.val) hEq
        dsimp only [red, RevCA.modFin] at this
        have h1' := Int.emod_nonneg (ρ₁.1 1) (ne_of_gt (by exact_mod_cast hp₂ : (0 : ℤ) < p₂))
        have h2' := Int.emod_nonneg (ρ₂.1 1) (ne_of_gt (by exact_mod_cast hp₂ : (0 : ℤ) < p₂))
        omega
      have h2 : ρ₁.1 2 % (p₃ : ℤ) = ρ₂.1 2 % (p₃ : ℤ) := by
        have := congr_arg (fun t => t.2.2.val) hEq
        dsimp only [red, RevCA.modFin] at this
        have h1' := Int.emod_nonneg (ρ₁.1 2) (ne_of_gt (by exact_mod_cast hp₃ : (0 : ℤ) < p₃))
        have h2' := Int.emod_nonneg (ρ₂.1 2) (ne_of_gt (by exact_mod_cast hp₃ : (0 : ℤ) < p₃))
        omega
      let κ : Fin 3 → ℤ := fun i => (ρ₁.1 i - ρ₂.1 i) / (m i : ℤ)
      have hΦeq : Φ (0, ρ₁) = Φ (κ, ρ₂) := by
        funext i
        dsimp only [Φ, Equiv.ofBijective_apply, κ]
        have hm_eq : ρ₁.1 i % (m i : ℤ) = ρ₂.1 i % (m i : ℤ) := by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        have hdvd : (m i : ℤ) ∣ ρ₁.1 i - ρ₂.1 i :=
          ⟨ρ₁.1 i / (m i : ℤ) - ρ₂.1 i / (m i : ℤ), by
            have hdiv1 := Int.mul_ediv_add_emod (ρ₁.1 i) (m i : ℤ)
            have hdiv2 := Int.mul_ediv_add_emod (ρ₂.1 i) (m i : ℤ)
            linarith⟩
        have hmul := Int.mul_ediv_cancel' hdvd
        change (m i : ℤ) * (0 : ℤ) + ρ₁.1 i = (m i : ℤ) * ((ρ₁.1 i - ρ₂.1 i) / (m i : ℤ)) + ρ₂.1 i
        linarith
      have hpair := Φ.injective hΦeq
      exact (Prod.mk.inj hpair).2
    · intro ⟨r₁, r₂, r₃⟩
      let x : Fin 3 → ℤ := e3.symm ((r₁.val : ℤ), (r₂.val : ℤ), (r₃.val : ℤ))
      obtain ⟨⟨κ, ρ⟩, hκρ⟩ := Φ.surjective x
      refine ⟨ρ, ?_⟩
      have hcoord : ∀ i : Fin 3, (m i : ℤ) * κ i + ρ.1 i = x i := fun i => congr_fun hκρ i
      dsimp only [red]
      apply Prod.ext
      · apply Fin.ext
        have h0 := hcoord 0
        have hp0 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁
        have hmod : ρ.1 0 % (p₁ : ℤ) = (r₁.val : ℤ) := by
          have : ((p₁ : ℤ) * κ 0 + ρ.1 0) % (p₁ : ℤ) = (r₁.val : ℤ) % (p₁ : ℤ) := by
            rw [show (p₁ : ℤ) * κ 0 + ρ.1 0 = x 0 from h0]; rfl
          rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r₁.isLt : (r₁.val : ℤ) < p₁)] at this
          exact this
        dsimp only [RevCA.modFin]; rw [hmod]; exact Int.toNat_natCast _
      · apply Prod.ext
        · apply Fin.ext
          have h1 := hcoord 1
          have hmod : ρ.1 1 % (p₂ : ℤ) = (r₂.val : ℤ) := by
            have : ((p₂ : ℤ) * κ 1 + ρ.1 1) % (p₂ : ℤ) = (r₂.val : ℤ) % (p₂ : ℤ) := by
              rw [show (p₂ : ℤ) * κ 1 + ρ.1 1 = x 1 from h1]; rfl
            rw [Int.mul_add_emod_self_left,
                Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r₂.isLt : (r₂.val : ℤ) < p₂)] at this
            exact this
          dsimp only [RevCA.modFin]; rw [hmod]; exact Int.toNat_natCast _
        · apply Fin.ext
          have h2 := hcoord 2
          have hmod : ρ.1 2 % (p₃ : ℤ) = (r₃.val : ℤ) := by
            have : ((p₃ : ℤ) * κ 2 + ρ.1 2) % (p₃ : ℤ) = (r₃.val : ℤ) % (p₃ : ℤ) := by
              rw [show (p₃ : ℤ) * κ 2 + ρ.1 2 = x 2 from h2]; rfl
            rw [Int.mul_add_emod_self_left,
                Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r₃.isLt : (r₃.val : ℤ) < p₃)] at this
            exact this
          dsimp only [RevCA.modFin]; rw [hmod]; exact Int.toNat_natCast _
  let eD : D ≃ Fin p₁ × Fin p₂ × Fin p₃ := Equiv.ofBijective red hred_bij
  let disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ := fun r =>
    let ρ := eD.symm r
    (ρ.1 0 / (p₁ : ℤ), ρ.1 1 / (p₂ : ℤ), ρ.1 2 / (p₃ : ℤ))
  have hdisp_eq : ∀ r : Fin p₁ × Fin p₂ × Fin p₃,
      (p₁ : ℤ) * (disp r).1 + (r.1.val : ℤ) = (eD.symm r).1 0 ∧
      (p₂ : ℤ) * (disp r).2.1 + (r.2.1.val : ℤ) = (eD.symm r).1 1 ∧
      (p₃ : ℤ) * (disp r).2.2 + (r.2.2.val : ℤ) = (eD.symm r).1 2 := by
    intro r
    have hred_symm : red (eD.symm r) = r := eD.apply_symm_apply r
    have h0 : (r.1.val : ℤ) = (eD.symm r).1 0 % (p₁ : ℤ) := by
      have := congr_arg (fun t => t.1.val) hred_symm
      dsimp only [red, RevCA.modFin] at this
      have hnn := Int.emod_nonneg ((eD.symm r).1 0) (ne_of_gt (by exact_mod_cast hp₁ : (0 : ℤ) < p₁))
      omega
    have h1 : (r.2.1.val : ℤ) = (eD.symm r).1 1 % (p₂ : ℤ) := by
      have := congr_arg (fun t => t.2.1.val) hred_symm
      dsimp only [red, RevCA.modFin] at this
      have hnn := Int.emod_nonneg ((eD.symm r).1 1) (ne_of_gt (by exact_mod_cast hp₂ : (0 : ℤ) < p₂))
      omega
    have h2 : (r.2.2.val : ℤ) = (eD.symm r).1 2 % (p₃ : ℤ) := by
      have := congr_arg (fun t => t.2.2.val) hred_symm
      dsimp only [red, RevCA.modFin] at this
      have hnn := Int.emod_nonneg ((eD.symm r).1 2) (ne_of_gt (by exact_mod_cast hp₃ : (0 : ℤ) < p₃))
      omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [disp]; rw [h0]; exact Int.mul_ediv_add_emod _ _
    · dsimp only [disp]; rw [h1]; exact Int.mul_ediv_add_emod _ _
    · dsimp only [disp]; rw [h2]; exact Int.mul_ediv_add_emod _ _
  let π' : (Fin p₁ × Fin p₂ × Fin p₃ → B) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → B) :=
    (Equiv.arrowCongr eD.symm (Equiv.refl B)).trans (π.trans (Equiv.arrowCongr eD (Equiv.refl B)))
  refine ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, (0, 0, 0), disp, π', ?_⟩
  funext c ⟨x, y, z⟩
  obtain ⟨⟨κ, ρ⟩, hκρ⟩ := Φ.surjective (e3.symm (x, y, z))
  have hx : x = (p₁ : ℤ) * κ 0 + ρ.1 0 := by
    have := congr_fun hκρ 0; simpa [Φ, e3, p₁] using this.symm
  have hy : y = (p₂ : ℤ) * κ 1 + ρ.1 1 := by
    have := congr_fun hκρ 1; simpa [Φ, e3, p₂] using this.symm
  have hz : z = (p₃ : ℤ) * κ 2 + ρ.1 2 := by
    have := congr_fun hκρ 2; simpa [Φ, e3, p₃] using this.symm
  have hLHS : conjToProd3 G c (x, y, z) =
      π (fun ρ' => c ((p₁ : ℤ) * κ 0 + ρ'.1 0, (p₂ : ℤ) * κ 1 + ρ'.1 1, (p₃ : ℤ) * κ 2 + ρ'.1 2)) ρ := by
    change G (cfgEquiv.symm c) (e3.symm (x, y, z)) = _
    rw [← hκρ]
    change G (cfgEquiv.symm c) (fun i => (m i : ℤ) * κ i + ρ.1 i) = _
    rw [hGeq (cfgEquiv.symm c) κ ρ]
    rfl
  rw [hLHS]
  let r : Fin p₁ × Fin p₂ × Fin p₃ := eD ρ
  have hr_symm : eD.symm r = ρ := eD.symm_apply_apply ρ
  have hd := hdisp_eq r
  rw [hr_symm] at hd
  have hx' : x = (p₁ : ℤ) * (κ 0 + (disp r).1) + (r.1.val : ℤ) := by linarith [hx, hd.1]
  have hy' : y = (p₂ : ℤ) * (κ 1 + (disp r).2.1) + (r.2.1.val : ℤ) := by linarith [hy, hd.2.1]
  have hz' : z = (p₃ : ℤ) * (κ 2 + (disp r).2.2) + (r.2.2.val : ℤ) := by linarith [hz, hd.2.2]
  have hmodx : RevCA.modFin p₁ hp₁ x = r.1 := by
    apply Fin.ext
    rw [hx']; dsimp only [RevCA.modFin]
    rw [RevCA.emod_mul_add_fin hp₁]
    exact Int.toNat_natCast r.1.val
  have hmody : RevCA.modFin p₂ hp₂ y = r.2.1 := by
    apply Fin.ext
    rw [hy']; dsimp only [RevCA.modFin]
    rw [RevCA.emod_mul_add_fin hp₂]
    exact Int.toNat_natCast r.2.1.val
  have hmodz : RevCA.modFin p₃ hp₃ z = r.2.2 := by
    apply Fin.ext
    rw [hz']; dsimp only [RevCA.modFin]
    rw [RevCA.emod_mul_add_fin hp₃]
    exact Int.toNat_natCast r.2.2.val
  have hshift0 : ∀ f : RevCA.Config3 B, RevCA.shift3 (0, 0, 0) f = f := by
    intro f; funext ⟨a, b, d⟩; simp [RevCA.shift3]
  have hshift0' : (-((0 : ℤ)), -((0 : ℤ)), -((0 : ℤ))) = (0, 0, 0) := by norm_num
  simp only [Function.comp_apply, hshift0', hshift0]
  dsimp only [RevCA.gatherShift]
  rw [hmodx, hmody, hmodz]
  have hx_sub : x + (p₁ : ℤ) * -(disp r).1 = (p₁ : ℤ) * κ 0 + (r.1.val : ℤ) := by linarith [hx']
  have hy_sub : y + (p₂ : ℤ) * -(disp r).2.1 = (p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ) := by linarith [hy']
  have hz_sub : z + (p₃ : ℤ) * -(disp r).2.2 = (p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ) := by linarith [hz']
  rw [hx_sub, hy_sub, hz_sub]
  dsimp only [RevCA.stdBlockPerm, RevCA.block3, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  rw [RevCA.ediv_mul_add_fin hp₁, RevCA.ediv_mul_add_fin hp₂, RevCA.ediv_mul_add_fin hp₃]
  have hmod_r1 : (⟨(((p₁ : ℤ) * κ 0 + (r.1.val : ℤ)) % (p₁ : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁
      have := Int.emod_nonneg ((p₁ : ℤ) * κ 0 + (r.1.val : ℤ)) (ne_of_gt hp0)
      have := Int.emod_lt_of_pos ((p₁ : ℤ) * κ 0 + (r.1.val : ℤ)) hp0; omega⟩ : Fin p₁) = r.1 := by
    apply Fin.ext; dsimp only; rw [RevCA.emod_mul_add_fin hp₁]; exact Int.toNat_natCast _
  have hmod_r2 : (⟨(((p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ)) % (p₂ : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < p₂ := by exact_mod_cast hp₂
      have := Int.emod_nonneg ((p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ)) (ne_of_gt hp0)
      have := Int.emod_lt_of_pos ((p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ)) hp0; omega⟩ : Fin p₂) = r.2.1 := by
    apply Fin.ext; dsimp only; rw [RevCA.emod_mul_add_fin hp₂]; exact Int.toNat_natCast _
  have hmod_r3 : (⟨(((p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ)) % (p₃ : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < p₃ := by exact_mod_cast hp₃
      have := Int.emod_nonneg ((p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ)) (ne_of_gt hp0)
      have := Int.emod_lt_of_pos ((p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ)) hp0; omega⟩ : Fin p₃) = r.2.2 := by
    apply Fin.ext; dsimp only; rw [RevCA.emod_mul_add_fin hp₃]; exact Int.toNat_natCast _
  simp only [hmod_r1, hmod_r2, hmod_r3]
  simp only [π', Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
  rw [show eD.symm (r.1, r.2.1, r.2.2) = ρ from hr_symm]
  apply congr_fun (congr_arg π ?_) ρ
  funext ρ'
  let r' := eD ρ'
  have hr'_symm : eD.symm r' = ρ' := eD.symm_apply_apply ρ'
  have hd' := hdisp_eq r'
  rw [hr'_symm] at hd'
  have hmr1 : RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)) = r'.1 := by
    apply Fin.ext; dsimp only [RevCA.modFin]; rw [RevCA.emod_mul_add_fin hp₁]; exact Int.toNat_natCast _
  have hmr2 : RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)) = r'.2.1 := by
    apply Fin.ext; dsimp only [RevCA.modFin]; rw [RevCA.emod_mul_add_fin hp₂]; exact Int.toNat_natCast _
  have hmr3 : RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)) = r'.2.2 := by
    apply Fin.ext; dsimp only [RevCA.modFin]; rw [RevCA.emod_mul_add_fin hp₃]; exact Int.toNat_natCast _
  change _ = c (((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)) +
      (p₁ : ℤ) * (disp (RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)),
                        RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)),
                        RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)))).1,
    ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)) +
      (p₂ : ℤ) * (disp (RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)),
                        RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)),
                        RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)))).2.1,
    ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)) +
      (p₃ : ℤ) * (disp (RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)),
                        RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)),
                        RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)))).2.2)
  rw [hmr1, hmr2, hmr3]
  congr 1
  apply Prod.ext
  · linarith [hd'.1]
  · apply Prod.ext <;> linarith [hd'.2.1, hd'.2.2]

private lemma partialShift_to_revCAPartialShift {B : Type} [Fintype B] [Nonempty B]
    {G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)} (hG : IsPartialShift G) :
    RevCA.IsPartialShift (conjToProd3 G) := by
  classical
  rcases hG with ⟨ι, hι, T, χ, v, hGeq⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hTfin : ∀ i : ι, Fintype (T i) := fun i => by
    have hinj : Function.Injective (fun x : T i => χ.symm (Function.update (χ b₀) i x)) := by
      intro x y hxy
      have := congr_fun (congr_arg χ hxy) i
      simpa using this
    have : Finite (T i) := Finite.of_injective _ hinj
    exact Fintype.ofFinite (T i)
  refine ⟨ι, hι, T, hTfin, χ, fun i => e3 (v i), ?_⟩
  funext c ⟨x, y, z⟩
  dsimp only [conjToProd3, RevCA.partialShiftCA, cfgEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  apply χ.injective
  funext i
  rw [hGeq (fun ξ => c (e3 ξ)) (e3.symm (x, y, z)) i, Equiv.apply_symm_apply]
  rfl

/-! ### Conjugation by a cellwise alphabet equivalence and nested blocking -/

private def mapCfg {A B : Type*} (e : A ≃ B) : RevCA.Config3 A ≃ RevCA.Config3 B where
  toFun c p := e (c p)
  invFun c p := e.symm (c p)
  left_inv c := by funext p; simp
  right_inv c := by funext p; simp

private def conjCell {A B : Type*} (e : A ≃ B) (f : RevCA.Config3 A → RevCA.Config3 A) :
    RevCA.Config3 B → RevCA.Config3 B :=
  fun c => mapCfg e (f ((mapCfg e).symm c))

private lemma isGeneralLocalLayer_conjCell {A B : Type} (e : A ≃ B)
    {f : RevCA.Config3 A → RevCA.Config3 A} (hf : RevCA.IsGeneralLocalLayer f) :
    RevCA.IsGeneralLocalLayer (conjCell e f) := by
  rcases hf with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, o, disp, π, rfl⟩ | ⟨ι, hι, T, hT, χ, v, rfl⟩
  · left
    let eBlk : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → B) :=
      Equiv.arrowCongr (Equiv.refl _) e
    refine ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, o, disp, eBlk.symm.trans (π.trans eBlk), ?_⟩
    funext c ⟨x, y, z⟩
    simp only [conjCell, mapCfg, Function.comp_apply, RevCA.shift3, RevCA.gatherShift,
      RevCA.stdBlockPerm, RevCA.block3, eBlk, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.arrowCongr_symm, Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    rfl
  · right
    refine ⟨ι, hι, T, hT, e.symm.trans χ, v, ?_⟩
    funext c ⟨x, y, z⟩
    simp only [conjCell, mapCfg, RevCA.partialShiftCA, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]

private lemma isCompOfElemLayers_conjCell {A B : Type} (e : A ≃ B)
    {F : RevCA.Config3 A → RevCA.Config3 A} (hF : RevCA.IsCompOfElemLayers F) :
    RevCA.IsCompOfElemLayers (conjCell e F) := by
  rcases hF with ⟨fs, hfs, rfl⟩
  refine ⟨fs.map (conjCell e), ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
    rcases hfs f hf with ⟨π, rfl⟩ | ⟨ι, hι, T, hT, χ, v, rfl⟩
    · left
      refine ⟨e.symm.trans (π.trans e), ?_⟩
      funext c p
      simp [conjCell, mapCfg, RevCA.cellPermCA]
    · right
      refine ⟨ι, hι, T, hT, e.symm.trans χ, v, ?_⟩
      funext c ⟨x, y, z⟩
      simp [conjCell, mapCfg, RevCA.partialShiftCA]
  · induction fs with
    | nil =>
      funext c p; simp [conjCell, mapCfg]
    | cons f rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))]
      funext c p
      simp [conjCell, mapCfg]

private def splitFin {n m : ℕ} (hn : 0 < n) : Fin (n * m) ≃ Fin m × Fin n where
  toFun i :=
    (⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩,
     ⟨i.val % n, Nat.mod_lt _ hn⟩)
  invFun p := ⟨n * p.1.val + p.2.val, by
    have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  left_inv i := by ext; dsimp only; exact Nat.div_add_mod i.val n
  right_inv p := by
    apply Prod.ext <;> ext <;> dsimp only
    · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private def nestedBlockEquiv {A : Type*} (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (Fin m₀ × Fin m₁ × Fin m₂ → Fin n₀ × Fin n₁ × Fin n₂ → A) ≃
    (Fin (n₀ * m₀) × Fin (n₁ * m₁) × Fin (n₂ * m₂) → A) where
  toFun g ijk :=
    let s₀ := splitFin hn₀ ijk.1
    let s₁ := splitFin hn₁ ijk.2.1
    let s₂ := splitFin hn₂ ijk.2.2
    g (s₀.1, s₁.1, s₂.1) (s₀.2, s₁.2, s₂.2)
  invFun h uvw r :=
    h ((splitFin hn₀).symm (uvw.1, r.1),
       (splitFin hn₁).symm (uvw.2.1, r.2.1),
       (splitFin hn₂).symm (uvw.2.2, r.2.2))
  left_inv g := by
    funext ⟨u, v, w⟩ ⟨r₀, r₁, r₂⟩
    dsimp only; simp
  right_inv h := by
    funext ⟨i, j, k⟩
    dsimp only; simp

private lemma nested_block3_eq {A : Type*} (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (c : RevCA.Config3 A) :
    mapCfg (nestedBlockEquiv n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂)
      (RevCA.block3 m₀ m₁ m₂ hm₀ hm₁ hm₂ (RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂ c)) =
    RevCA.block3 (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
      (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂) c := by
  funext ⟨x, y, z⟩ ⟨i, j, k⟩
  change c ((n₀ : ℤ) * ((m₀ : ℤ) * x + ((i.val / n₀ : ℕ) : ℤ)) + ((i.val % n₀ : ℕ) : ℤ),
            (n₁ : ℤ) * ((m₁ : ℤ) * y + ((j.val / n₁ : ℕ) : ℤ)) + ((j.val % n₁ : ℕ) : ℤ),
            (n₂ : ℤ) * ((m₂ : ℤ) * z + ((k.val / n₂ : ℕ) : ℤ)) + ((k.val % n₂ : ℕ) : ℤ)) =
         c (((n₀ * m₀ : ℕ) : ℤ) * x + (i.val : ℤ),
            ((n₁ * m₁ : ℕ) : ℤ) * y + (j.val : ℤ),
            ((n₂ * m₂ : ℕ) : ℤ) * z + (k.val : ℤ))
  have h1 : ∀ {n m : ℕ} (x : ℤ) (i : Fin (n * m)),
      (n : ℤ) * ((m : ℤ) * x + ((i.val / n : ℕ) : ℤ)) + ((i.val % n : ℕ) : ℤ) =
        ((n * m : ℕ) : ℤ) * x + (i.val : ℤ) := by
    intro n m x i
    have hdm : n * (i.val / n) + i.val % n = i.val := Nat.div_add_mod i.val n
    have hdmZ : (n : ℤ) * ((i.val / n : ℕ) : ℤ) + ((i.val % n : ℕ) : ℤ) = (i.val : ℤ) := by
      exact_mod_cast hdm
    push_cast; linarith
  rw [h1 x i, h1 y j, h1 z k]

/-! ### Main theorem -/

private lemma not_locallyReversible_of_not_blocked {A : Type} [Fintype A] [Nonempty A]
    (F : RevCA.RevCA3 A)
    (hnot : ∀ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
      ¬ RevCA.IsCompOfElemLayers (F.block a b c₀ ha hb hc).toCA.toFun) :
    ¬ IsLocallyReversible (conjToFin3 F.toCA.toFun) := by
  rintro ⟨n, hn, Gs, hGs, hcomp⟩
  let n₀ := n 0; let n₁ := n 1; let n₂ := n 2
  have hn₀ : 0 < n₀ := hn 0
  have hn₁ : 0 < n₁ := hn 1
  have hn₂ : 0 < n₂ := hn 2
  let eIdx : (∀ i : Fin 3, Fin (n i)) ≃ Fin n₀ × Fin n₁ × Fin n₂ :=
    { toFun := fun ρ => (ρ 0, ρ 1, ρ 2)
      invFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun ρ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨i, j, k⟩ => rfl }
  let eBlk : ((∀ i : Fin 3, Fin (n i)) → A) ≃ (Fin n₀ × Fin n₁ × Fin n₂ → A) :=
    Equiv.arrowCongr eIdx (Equiv.refl _)
  have hgroup : ∀ c : RevCA.Config3 A,
      mapCfg eBlk (cfgEquiv (groupConfig n (cfgEquiv.symm c))) =
        RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂ c := by
    intro c
    funext ⟨x, y, z⟩ ⟨i, j, k⟩
    rfl
  let fs : List (RevCA.Config3 (Fin n₀ × Fin n₁ × Fin n₂ → A) →
                 RevCA.Config3 (Fin n₀ × Fin n₁ × Fin n₂ → A)) :=
    Gs.map (fun G => conjCell eBlk (conjToProd3 G))
  have hfs_layer : ∀ f ∈ fs, RevCA.IsGeneralLocalLayer f := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨G, hGmem, rfl⟩
    apply isGeneralLocalLayer_conjCell eBlk
    rcases hGs G hGmem with hbp | hps
    · exact Or.inl (blockPerm_to_periodicBlockPerm hbp)
    · exact Or.inr (partialShift_to_revCAPartialShift hps)
  have hfs_fold : ∀ (ls : List (((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A) →
                                ((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A))) C,
      (ls.map (fun G => conjCell eBlk (conjToProd3 G))).foldr (fun f acc => f ∘ acc) id C =
        mapCfg eBlk (cfgEquiv (ls.foldr (fun G acc => G ∘ acc) id
          (cfgEquiv.symm ((mapCfg eBlk).symm C)))) := by
    intro ls C
    induction ls with
    | nil =>
      simp
    | cons G rest ih =>
      simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
      rw [ih]
      dsimp only [conjCell, conjToProd3]
      simp only [Equiv.symm_apply_apply]
  have hBlockedLoc :
      RevCA.IsLocallyReversible (F.block n₀ n₁ n₂ hn₀ hn₁ hn₂).toCA.toFun := by
    refine ⟨fs, hfs_layer, ?_⟩
    funext C
    rw [hfs_fold Gs C]
    set c : RevCA.Config3 A := (RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂).symm C
    have hC : C = RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂ c := (Equiv.apply_symm_apply _ C).symm
    have hpre : cfgEquiv.symm ((mapCfg eBlk).symm C) = groupConfig n (cfgEquiv.symm c) := by
      rw [hC, ← hgroup c, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hpre, ← hcomp (cfgEquiv.symm c)]
    have hFc : conjToFin3 F.toCA.toFun (cfgEquiv.symm c) =
        cfgEquiv.symm (F.toCA.toFun c) := by
      simp [conjToFin3]
    rw [hFc, hgroup]
    rfl
  obtain ⟨m₀, m₁, m₂, hm₀, hm₁, hm₂, hElem⟩ :=
    RevCA.isLocallyReversible_implies_blocked_elem hBlockedLoc
  let eNest := nestedBlockEquiv (A := A) n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂
  have hElem' := isCompOfElemLayers_conjCell eNest hElem
  have hEqCA :
      conjCell eNest (RevCA.blockConj m₀ m₁ m₂ hm₀ hm₁ hm₂
        (F.block n₀ n₁ n₂ hn₀ hn₁ hn₂).toCA.toFun) =
      (F.block (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
        (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂)).toCA.toFun := by
    funext C
    set c : RevCA.Config3 A :=
      (RevCA.block3 (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
        (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂)).symm C
    have hC : C = RevCA.block3 (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
        (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂) c :=
      (Equiv.apply_symm_apply _ C).symm
    dsimp only [conjCell, RevCA.blockConj, RevCA.RevCA3.block, RevCA.CA3.block]
    conv_lhs =>
      rw [hC, ← nested_block3_eq n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂ hm₀ hm₁ hm₂ c]
    conv_rhs => rw [hC]
    simp only [eNest, Equiv.symm_apply_apply]
    exact nested_block3_eq n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂ hm₀ hm₁ hm₂ (F.toCA.toFun c)
  rw [hEqCA] at hElem'
  exact hnot (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
    (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂) hElem'

theorem exists_non_locally_reversible_3d_ca :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)),
      IsReversibleCA F ∧ ¬ IsLocallyReversible F :=
  ⟨RevCA.AlphaT, inferInstance, inferInstance,
    conjToFin3 RevCA.counterexampleCA.toCA.toFun,
    revCA3_to_isReversibleCA RevCA.counterexampleCA,
    not_locallyReversible_of_not_blocked RevCA.counterexampleCA
      RevCA.counterexample_not_locally_reversible_blocked⟩

end ReversibleCellularAutomata
