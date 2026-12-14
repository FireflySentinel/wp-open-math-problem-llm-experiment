import SpherePack.Params
import SpherePack.LatFib
import SpherePack.LatY

/-!
# The global lattice of `4.1 (auxiliary for `Lat.lean`)

The multiplicity space of a component `i` of `V Pm.mult` is identified (by an arbitrary bijection)
with `Copies i`: `R b` copies of `Fin (u_{l})` for each prefix length `b` beyond which `i` is
trivial, plus `R₀ U + R₋₁` extra copies for the all-trivial component. At the prime `j`, a fibre
`(b, ρ, i', σ)` (`j < b`, `i' j = none`) collects the copies `ρ` of the prefix lattice `Λ_b` on the
components `update i' j (some ℓ)` and `i'` at the other coordinates `σ`; `Lj j` asks every fibre
slice to lie in `fibLatQ` and all other coordinates to be integers.
-/

open Module MeasureTheory Real Submodule ZSpan
noncomputable section
namespace SpherePack
namespace LatL
open LatGen LatY LatFib Config SP

variable (Pm : Params)

/-- prefix lengths -/
abbrev Blk := {b : ℕ // b ∈ Finset.Icc 1 Pm.c.n}

/-- number of trivial coordinates of `i` among the first `b` primes -/
def cnt (c : Config) (b : ℕ) (i : c.Comp) : ℕ :=
  (Finset.univ.filter (fun j : Fin c.n => j.val < b ∧ i j = none)).card

abbrev CopiesB (i : Pm.c.Comp) :=
  {x : Σ b : Blk Pm, Fin (Pm.R b.1) × Fin (Pm.Ly.u (cnt Pm.c b.1 i)) // Pm.c.TrivFrom x.1.1 i}
abbrev CopiesE (i : Pm.c.Comp) := {_m : Fin (Pm.R0 * Pm.Ly.U + Pm.Rm1) // i = Pm.c.allTriv}
abbrev Copies (i : Pm.c.Comp) := CopiesB Pm i ⊕ CopiesE Pm i

instance (i : Pm.c.Comp) : Fintype (CopiesB Pm i) :=
  Subtype.fintype (fun x : Σ b : Blk Pm, Fin (Pm.R b.1) × Fin (Pm.Ly.u (cnt Pm.c b.1 i)) =>
    Pm.c.TrivFrom x.1.1 i)
instance (i : Pm.c.Comp) : Fintype (CopiesE Pm i) :=
  Subtype.fintype (fun _ : Fin (Pm.R0 * Pm.Ly.U + Pm.Rm1) => i = Pm.c.allTriv)

theorem card_CopiesB (i : Pm.c.Comp) : Fintype.card (CopiesB Pm i) =
    ∑ b ∈ Finset.Icc 1 Pm.c.n, if Pm.c.TrivFrom b i then Pm.R b * Pm.Ly.u (cnt Pm.c b i) else 0 := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (Finset.Icc 1 Pm.c.n)]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h <;> simp [h]

theorem card_CopiesE (i : Pm.c.Comp) : Fintype.card (CopiesE Pm i) =
    if i = Pm.c.allTriv then Pm.R0 * Pm.Ly.U + Pm.Rm1 else 0 := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  split_ifs with h <;> simp [h]

theorem card_Copies (i : Pm.c.Comp) : Fintype.card (Copies Pm i) = Pm.mult i := by
  rw [Fintype.card_sum, card_CopiesB, card_CopiesE]
  rfl

/-- decoding of the multiplicity index -/
def dec (i : Pm.c.Comp) : Fin (Pm.mult i) ≃ Copies Pm i :=
  (Fintype.equivFinOfCardEq (card_Copies Pm i)).symm

def enc (i : Pm.c.Comp) : Copies Pm i → Fin (Pm.mult i) := (dec Pm i).symm

@[simp] theorem dec_enc (i : Pm.c.Comp) (x : Copies Pm i) : dec Pm i (enc Pm i x) = x :=
  (dec Pm i).apply_symm_apply x

@[simp] theorem enc_dec (i : Pm.c.Comp) (κ : Fin (Pm.mult i)) : enc Pm i (dec Pm i κ) = κ :=
  (dec Pm i).symm_apply_apply κ

theorem enc_injective (i : Pm.c.Comp) : Function.Injective (enc Pm i) := (dec Pm i).symm.injective

theorem enc_val_congr {i₁ i₂ : Pm.c.Comp} (h : i₁ = i₂) (b : Blk Pm) (ρ : Fin (Pm.R b.1))
    (κ₁ : Fin (Pm.Ly.u (cnt Pm.c b.1 i₁))) (κ₂ : Fin (Pm.Ly.u (cnt Pm.c b.1 i₂)))
    (hκ : (κ₁ : ℕ) = κ₂) (h₁ : Pm.c.TrivFrom b.1 i₁) (h₂ : Pm.c.TrivFrom b.1 i₂) :
    ((enc Pm i₁ (Sum.inl ⟨⟨b, (ρ, κ₁)⟩, h₁⟩) : Fin (Pm.mult i₁)) : ℕ) =
      (enc Pm i₂ (Sum.inl ⟨⟨b, (ρ, κ₂)⟩, h₂⟩) : Fin (Pm.mult i₂)) := by
  subst h
  rw [Fin.ext hκ]

/-! ### Counting trivial coordinates and the layers -/

theorem cnt_update_some (b : ℕ) (i : Pm.c.Comp) (j : Fin Pm.c.n) (hjb : j.val < b)
    (hi : i j = none) (ℓ : Line (Pm.c.p j) Pm.c.k) :
    cnt Pm.c b (Function.update i j (some ℓ)) + 1 = cnt Pm.c b i := by
  classical
  unfold cnt
  have : Finset.univ.filter (fun j' : Fin Pm.c.n => j'.val < b ∧ i j' = none) =
      insert j (Finset.univ.filter
        (fun j' : Fin Pm.c.n => j'.val < b ∧ Function.update i j (some ℓ) j' = none)) := by
    ext j'
    by_cases h : j' = j
    · subst h; simp [hjb, hi]
    · simp [h, Function.update_of_ne h]
  rw [this, Finset.card_insert_of_notMem (by simp)]

theorem cnt_pos (b : ℕ) (i : Pm.c.Comp) (j : Fin Pm.c.n) (hjb : j.val < b) (hi : i j = none) :
    1 ≤ cnt Pm.c b i := by
  classical
  unfold cnt
  exact Finset.card_pos.2 ⟨j, by simp [hjb, hi]⟩

theorem u_succ (Ly : Layers) (l : ℕ) (hl : 1 ≤ l) : Ly.u l = Ly.u (l - 1) * Ly.g l := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  simp only [Layers.u, Nat.add_sub_cancel]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ l' + 1), mul_assoc]

theorem trivFrom_update (b : ℕ) (i : Pm.c.Comp) (j : Fin Pm.c.n) (hjb : j.val < b)
    (hT : Pm.c.TrivFrom b i) (o : Option (Line (Pm.c.p j) Pm.c.k)) :
    Pm.c.TrivFrom b (Function.update i j o) := by
  intro j' hj'
  have : j' ≠ j := fun h => by subst h; omega
  rw [Function.update_of_ne this]; exact hT j' hj'

/-! ### Fibre slices -/

variable {Pm}

/-- the fibre level -/
abbrev lF (b : Blk Pm) (i : Pm.c.Comp) : ℕ := cnt Pm.c b.1 i

theorem castL_eq (b : Blk Pm) (i : Pm.c.Comp) (j : Fin Pm.c.n) (hjb : j.val < b.1) (hi : i j = none)
    (ℓ : Line (Pm.c.p j) Pm.c.k) :
    Pm.Ly.u (lF b i - 1) = Pm.Ly.u (cnt Pm.c b.1 (Function.update i j (some ℓ))) := by
  unfold lF; rw [← cnt_update_some Pm b.1 i j hjb hi ℓ, Nat.add_sub_cancel]

theorem castT_eq (b : Blk Pm) (i : Pm.c.Comp) (j : Fin Pm.c.n) (hjb : j.val < b.1) (hi : i j = none) :
    Pm.Ly.u (lF b i - 1) * Pm.Ly.g (lF b i) = Pm.Ly.u (cnt Pm.c b.1 i) :=
  (u_succ Pm.Ly _ (cnt_pos Pm b.1 i j hjb hi)).symm

/-- the slice of a fibre -/
def sliceF (j : Fin Pm.c.n) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.E Pm.mult) :
    FibX (Pm.c.p j) Pm.c.k (Pm.Ly.u (lF b i - 1)) (Pm.Ly.g (lF b i)) → ℝ
  | Sum.inl y => x ⟨Function.update i j (some y.1),
      (enc Pm _ (Sum.inl ⟨⟨b, (ρ, Fin.cast (castL_eq b i j hjb hi y.1) y.2.1)⟩,
        trivFrom_update Pm b.1 i j hjb hT _⟩), Function.update σ j y.2.2)⟩
  | Sum.inr m => x ⟨i, (enc Pm i (Sum.inl ⟨⟨b, (ρ, Fin.cast (castT_eq b i j hjb hi) m)⟩, hT⟩), σ)⟩

def slice (j : Fin Pm.c.n) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) :
    Pm.c.E Pm.mult →ₗ[ℝ] FibE (Pm.c.p j) Pm.c.k (Pm.Ly.u (lF b i - 1)) (Pm.Ly.g (lF b i)) where
  toFun x := WithLp.toLp 2 (sliceF j b ρ i σ hjb hi hT x)
  map_add' x x' := by ext y; cases y <;> rfl
  map_smul' r x := by ext y; cases y <;> rfl

theorem slice_inl (j : Fin Pm.c.n) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.E Pm.mult)
    (ℓ : Line (Pm.c.p j) Pm.c.k) (κ : Fin (Pm.Ly.u (lF b i - 1))) (s : ZMod (Pm.c.p j)) :
    slice j b ρ i σ hjb hi hT x (Sum.inl (ℓ, κ, s)) = x ⟨Function.update i j (some ℓ),
      (enc Pm _ (Sum.inl ⟨⟨b, (ρ, Fin.cast (castL_eq b i j hjb hi ℓ) κ)⟩,
        trivFrom_update Pm b.1 i j hjb hT _⟩), Function.update σ j s)⟩ := rfl

theorem slice_inr (j : Fin Pm.c.n) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.E Pm.mult)
    (m : Fin (Pm.Ly.u (lF b i - 1) * Pm.Ly.g (lF b i))) :
    slice j b ρ i σ hjb hi hT x (Sum.inr m) =
      x ⟨i, (enc Pm i (Sum.inl ⟨⟨b, (ρ, Fin.cast (castT_eq b i j hjb hi) m)⟩, hT⟩), σ)⟩ := rfl

/-- `z` is a coordinate of a copy of a prefix lattice containing the prime `j` -/
def InJ (j : Fin Pm.c.n) (z : Pm.c.X Pm.mult) : Prop :=
  ∃ x : CopiesB Pm z.1, dec Pm z.1 z.2.1 = Sum.inl x ∧ j.val < x.1.1.1

/-- the lattice at the prime `j` -/
def Lj (j : Fin Pm.c.n) : Submodule ℤ (Pm.c.V Pm.mult) where
  carrier := {x | (∀ (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
      (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i),
      slice j b ρ i σ hjb hi hT (x : Pm.c.E Pm.mult) ∈
        fibLatQ (Pm.c.p j) Pm.c.k (lF b i) (Pm.Ly.u (lF b i - 1)) (Pm.Ly.g (lF b i))
          (Pm.Ly.s (lF b i))) ∧
    ∀ z, ¬ InJ j z → ∃ m : ℤ, (x : Pm.c.E Pm.mult) z = m}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun b ρ i σ hjb hi hT => ?_, fun z hz => ?_⟩
    · simp only [Submodule.coe_add, map_add]
      exact add_mem (hx1 b ρ i σ hjb hi hT) (hy1 b ρ i σ hjb hi hT)
    · obtain ⟨m, hm⟩ := hx2 z hz
      obtain ⟨m', hm'⟩ := hy2 z hz
      exact ⟨m + m', by simp [hm, hm']⟩
  zero_mem' := ⟨fun b ρ i σ hjb hi hT => by simp, fun z _ => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro n x ⟨hx1, hx2⟩
    refine ⟨fun b ρ i σ hjb hi hT => ?_, fun z hz => ?_⟩
    · have : ((n • x : Pm.c.V Pm.mult) : Pm.c.E Pm.mult) = (n : ℝ) • (x : Pm.c.E Pm.mult) := by
        rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
      rw [this, map_smul]
      exact intsmul_mem _ (hx1 b ρ i σ hjb hi hT) n
    · obtain ⟨m, hm⟩ := hx2 z hz
      exact ⟨n * m, by simp [hm]⟩


/-! ### Sandwich and invariance of `Lj` -/

theorem slice_fibR (j : Fin Pm.c.n) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (x : Pm.c.V Pm.mult)
    (hx : x ∈ Pm.c.Zint Pm.mult) :
    slice j b ρ i σ hjb hi hT (x : Pm.c.E Pm.mult) ∈
      fibR (Pm.c.p j) Pm.c.k (Pm.Ly.u (lF b i - 1)) (Pm.Ly.g (lF b i)) := by
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [slice_inl]
    exact ((mem_V Pm.c Pm.mult _).1 x.2 _ _ σ j).1 (by simp)
  · cases y with
    | inl y => exact hx _
    | inr m => exact hx _

theorem Zint_le_Lj (j : Fin Pm.c.n) (x : Pm.c.V Pm.mult) (hx : x ∈ Pm.c.Zint Pm.mult) :
    x ∈ Lj j :=
  ⟨fun b ρ i σ hjb hi hT => fibR_le _ _ _ _ _ _ _ (slice_fibR j b ρ i σ hjb hi hT x hx),
    fun z _ => hx z⟩

/-- every coordinate of a copy containing `j` is a coordinate of some slice (line case) -/
theorem cover_line (j : Fin Pm.c.n) (x : Pm.c.E Pm.mult) (i : Pm.c.Comp) (κ : Fin (Pm.mult i))
    (t : Pm.c.Pt) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (κb : Fin (Pm.Ly.u (cnt Pm.c b.1 i)))
    (hT : Pm.c.TrivFrom b.1 i) (hdec : dec Pm i κ = Sum.inl ⟨⟨b, (ρ, κb)⟩, hT⟩) (hjb : j.val < b.1)
    (ℓ : Line (Pm.c.p j) Pm.c.k) (hij : i j = some ℓ) :
    ∃ κ' : Fin (Pm.Ly.u (lF b (Function.update i j none) - 1)),
      slice j b ρ (Function.update i j none) t hjb (by simp)
        (trivFrom_update Pm b.1 i j hjb hT none) x (Sum.inl (ℓ, κ', t j)) = x ⟨i, κ, t⟩ := by
  have hcomp : Function.update (Function.update i j none) j (some ℓ) = i := by
    rw [Function.update_idem]; exact Function.update_eq_self_iff.2 hij.symm
  have hcnt : lF b (Function.update i j none) - 1 = cnt Pm.c b.1 i := by
    have := cnt_update_some Pm b.1 (Function.update i j none) j hjb (by simp) ℓ
    rw [hcomp] at this
    unfold lF; omega
  refine ⟨Fin.cast (by rw [hcnt]) κb, ?_⟩
  rw [slice_inl]
  refine congrArg (fun w : Pm.c.X Pm.mult => x w) ?_
  rw [X_eq_iff]
  refine ⟨hcomp, ?_, Function.update_eq_self j t⟩
  conv_rhs => rw [← enc_dec Pm i κ, hdec]
  exact enc_val_congr Pm hcomp b ρ _ _ (by simp) _ _

theorem cover_triv (j : Fin Pm.c.n) (x : Pm.c.E Pm.mult) (i : Pm.c.Comp) (κ : Fin (Pm.mult i))
    (t : Pm.c.Pt) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (κb : Fin (Pm.Ly.u (cnt Pm.c b.1 i)))
    (hT : Pm.c.TrivFrom b.1 i) (hdec : dec Pm i κ = Sum.inl ⟨⟨b, (ρ, κb)⟩, hT⟩) (hjb : j.val < b.1)
    (hij : i j = none) :
    slice j b ρ i t hjb hij hT x (Sum.inr (Fin.cast (castT_eq b i j hjb hij).symm κb)) =
      x ⟨i, κ, t⟩ := by
  rw [slice_inr]
  refine congrArg (fun w : Pm.c.X Pm.mult => x w) ?_
  have h1 : Fin.cast (castT_eq b i j hjb hij) (Fin.cast (castT_eq b i j hjb hij).symm κb) = κb :=
    Fin.ext rfl
  rw [h1]
  conv_rhs => rw [← enc_dec Pm i κ, hdec]

theorem Lj_le (j : Fin Pm.c.n) (x : Pm.c.V Pm.mult) (hx : x ∈ Lj j) :
    ((Pm.c.p j ^ Pm.c.k : ℕ) : ℝ) • x ∈ Pm.c.Zint Pm.mult := by
  intro z
  obtain ⟨i, κ, t⟩ := z
  show ∃ m : ℤ, ((Pm.c.p j ^ Pm.c.k : ℕ) : ℝ) * (x : Pm.c.E Pm.mult) ⟨i, κ, t⟩ = m
  by_cases hz : InJ j ⟨i, κ, t⟩
  · obtain ⟨⟨⟨b, ρ, κb⟩, hT⟩, hdec, hjb⟩ := hz
    simp only at hdec hjb hT
    cases hij : i j with
    | none =>
      have hs := (fibLatQ_le _ _ _ _ _ _ _ (hx.1 b ρ i t hjb hij hT)).2
        (Sum.inr (Fin.cast (castT_eq b i j hjb hij).symm κb))
      obtain ⟨m, hm⟩ := hs
      refine ⟨m, ?_⟩
      rw [← cover_triv j _ i κ t b ρ κb hT hdec hjb hij, ← hm]
      push_cast; rfl
    | some ℓ =>
      obtain ⟨κ', hκ'⟩ := cover_line j (x : Pm.c.E Pm.mult) i κ t b ρ κb hT hdec hjb ℓ hij
      have hs := (fibLatQ_le _ _ _ _ _ _ _ (hx.1 b ρ (Function.update i j none) t hjb (by simp)
        (trivFrom_update Pm b.1 i j hjb hT none))).2 (Sum.inl (ℓ, κ', t j))
      obtain ⟨m, hm⟩ := hs
      refine ⟨m, ?_⟩
      rw [← hκ', ← hm]
      push_cast; rfl
  · obtain ⟨m, hm⟩ := hx.2 _ hz
    exact ⟨(Pm.c.p j ^ Pm.c.k : ℕ) * m, by rw [hm]; push_cast; ring⟩

theorem slice_actE (j : Fin Pm.c.n) (b : Blk Pm) (ρ : Fin (Pm.R b.1)) (i : Pm.c.Comp) (σ : Pm.c.Pt)
    (hjb : j.val < b.1) (hi : i j = none) (hT : Pm.c.TrivFrom b.1 i) (a : Pm.c.Grp)
    (x : Pm.c.E Pm.mult) :
    slice j b ρ i σ hjb hi hT (Pm.c.actE Pm.mult a x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl (Pm.c.p j) Pm.c.k _ _ (a j))
        (slice j b ρ i (σ - Pm.c.shift i a) hjb hi hT x) := by
  ext y
  rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  cases y with
  | inl y =>
    obtain ⟨ℓ, κ, s⟩ := y
    show slice j b ρ i σ hjb hi hT (Pm.c.actE Pm.mult a x) (Sum.inl (ℓ, κ, s)) =
      slice j b ρ i (σ - Pm.c.shift i a) hjb hi hT x (Sum.inl (ℓ, κ, s - lin ℓ (a j)))
    rw [slice_inl, slice_inl, actE_eval]
    refine congrArg (fun w : Pm.c.X Pm.mult => x w) ?_
    dsimp only
    rw [X_eq_iff]
    refine ⟨rfl, rfl, ?_⟩
    funext j'
    by_cases h : j' = j
    · subst h
      simp [Config.shift]
    · simp [Function.update_of_ne h, Config.shift]
  | inr m =>
    show slice j b ρ i σ hjb hi hT (Pm.c.actE Pm.mult a x) (Sum.inr m) =
      slice j b ρ i (σ - Pm.c.shift i a) hjb hi hT x (Sum.inr m)
    rw [slice_inr, slice_inr, actE_eval]

theorem InJ_congr (j : Fin Pm.c.n) (z : Pm.c.X Pm.mult) (t : Pm.c.Pt) :
    InJ j ⟨z.1, z.2.1, t⟩ ↔ InJ j z := Iff.rfl

theorem Lj_actV (j : Fin Pm.c.n) (a : Multiplicative Pm.c.Grp) (x : Pm.c.V Pm.mult) (hx : x ∈ Lj j) :
    Pm.c.actV Pm.mult a x ∈ Lj j := by
  refine ⟨fun b ρ i σ hjb hi hT => ?_, fun z hz => ?_⟩
  · rw [actV_apply, slice_actE]
    exact fibLatQ_transl _ _ _ _ _ _ _ _ (hx.1 b ρ i _ hjb hi hT)
  · rw [actV_apply, actE_eval]
    exact hx.2 _ hz

theorem Zint_actV (a : Multiplicative Pm.c.Grp) (x : Pm.c.V Pm.mult)
    (hx : x ∈ Pm.c.Zint Pm.mult) : Pm.c.actV Pm.mult a x ∈ Pm.c.Zint Pm.mult := by
  intro z
  rw [actV_apply, actE_eval]
  exact hx _

/-! ### The glued lattice -/

def qj (Pm : Params) (j : Fin Pm.c.n) : ℕ := Pm.c.p j ^ Pm.c.k

variable (Pm)

/-- `Λ = ⊕_b Λ_b^{R_b} ⊕ ℤ^{…}` before the metric: `Q x ∈ Zint`, `(Q/q_j) x ∈ Lj j` -/
def Λtot : Submodule ℤ (Pm.c.V Pm.mult) where
  carrier := {x | ((∏ j, qj Pm j : ℕ) : ℝ) • x ∈ Pm.c.Zint Pm.mult ∧
    ∀ j, ((∏ j' ∈ Finset.univ.erase j, qj Pm j' : ℕ) : ℝ) • x ∈ Lj j}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [smul_add]; exact add_mem hx1 hy1,
      fun j => by rw [smul_add]; exact add_mem (hx2 j) (hy2 j)⟩
  zero_mem' := ⟨by simp, fun j => by simp⟩
  smul_mem' := by
    rintro n x ⟨hx1, hx2⟩
    refine ⟨?_, fun j => ?_⟩
    · rw [smul_comm]; exact Submodule.smul_mem _ n hx1
    · rw [smul_comm]; exact Submodule.smul_mem _ n (hx2 j)

variable {Pm}

theorem qj_pos (Pm : Params) (j : Fin Pm.c.n) : 0 < qj Pm j := pow_pos (Pm.c.prime j).pos _

theorem Λtot_sandwich :
    (∀ x ∈ Pm.c.Zint Pm.mult, ((∏ j, qj Pm j : ℕ) : ℝ) • x ∈ Λtot Pm) ∧
      (∀ x ∈ Λtot Pm, ((∏ j, qj Pm j : ℕ) : ℝ) • x ∈ Pm.c.Zint Pm.mult) := by
  refine ⟨fun x hx => ⟨?_, fun j => ?_⟩, fun x hx => hx.1⟩
  · rw [smul_smul, ← Nat.cast_mul]; exact natsmul_mem _ hx _
  · rw [smul_smul, ← Nat.cast_mul]
    exact natsmul_mem _ (Zint_le_Lj j x hx) _

theorem Λtot_lat : ∃ _ : DiscreteTopology (Λtot Pm), IsZLattice ℝ (Λtot Pm) := by
  obtain ⟨_, _⟩ := Zint_lat Pm.c Pm.mult
  exact sandwich _ _ _ (Finset.prod_pos fun j _ => qj_pos Pm j) Λtot_sandwich.1 Λtot_sandwich.2

theorem Λtot_actV (a : Multiplicative Pm.c.Grp) (x : Pm.c.V Pm.mult) (hx : x ∈ Λtot Pm) :
    Pm.c.actV Pm.mult a x ∈ Λtot Pm := by
  have hs : ∀ r : ℝ, r • Pm.c.actV Pm.mult a x = Pm.c.actV Pm.mult a (r • x) :=
    fun r => (map_smul (Pm.c.actV Pm.mult a) r x).symm
  refine ⟨?_, fun j => ?_⟩
  · rw [hs]; exact Zint_actV a _ hx.1
  · rw [hs]; exact Lj_actV j a _ (hx.2 j)

/-! ### Metric scaling -/

/-- diagonal scaling, constant on every copy -/
def scaleE (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) : Pm.c.E Pm.mult →ₗ[ℝ] Pm.c.E Pm.mult where
  toFun F := WithLp.toLp 2 (fun z => τ z.1 z.2.1 * F z)
  map_add' F G := by ext z; simp [mul_add]
  map_smul' r F := by ext z; simp; ring

theorem scaleE_apply (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (F : Pm.c.E Pm.mult)
    (z : Pm.c.X Pm.mult) : scaleE τ F z = τ z.1 z.2.1 * F z := rfl

theorem scaleE_mem (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (F : Pm.c.E Pm.mult)
    (hF : F ∈ Pm.c.V Pm.mult) : scaleE τ F ∈ Pm.c.V Pm.mult := by
  rw [mem_V] at hF ⊢
  intro i κ t j
  refine ⟨fun hj => ?_, fun hj s => ?_⟩
  · simp only [scaleE_apply]
    rw [← Finset.mul_sum, (hF i κ t j).1 hj, mul_zero]
  · simp only [scaleE_apply]
    rw [(hF i κ t j).2 hj s]

/-- the metric as an automorphism of `V` -/
def scaleV (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    Pm.c.V Pm.mult ≃ₗ[ℝ] Pm.c.V Pm.mult :=
  LinearEquiv.ofLinear ((scaleE τ).restrict fun F hF => scaleE_mem τ F hF)
    ((scaleE (fun i κ => (τ i κ)⁻¹)).restrict fun F hF => scaleE_mem _ F hF)
    (by ext x z; simp [LinearMap.restrict_apply, scaleE_apply, ← mul_assoc, mul_inv_cancel₀ (hτ _ _)])
    (by ext x z; simp [LinearMap.restrict_apply, scaleE_apply, ← mul_assoc, inv_mul_cancel₀ (hτ _ _)])

theorem scaleV_apply (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (x : Pm.c.V Pm.mult) : ((scaleV τ hτ x : Pm.c.V Pm.mult) : Pm.c.E Pm.mult) = scaleE τ x := rfl

theorem scaleV_symm_apply (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (x : Pm.c.V Pm.mult) : (((scaleV τ hτ).symm x : Pm.c.V Pm.mult) : Pm.c.E Pm.mult) =
      scaleE (fun i κ => (τ i κ)⁻¹) x := rfl

theorem scaleV_actV (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (a : Multiplicative Pm.c.Grp) (x : Pm.c.V Pm.mult) :
    scaleV τ hτ (Pm.c.actV Pm.mult a x) = Pm.c.actV Pm.mult a (scaleV τ hτ x) := by
  apply Subtype.ext
  ext z
  rw [scaleV_apply, actV_apply, actV_apply, scaleE_apply, actE_eval, actE_eval, scaleV_apply,
    scaleE_apply]

theorem scaleV_compSub (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (i : Pm.c.Comp) (x : Pm.c.V Pm.mult) (hx : x ∈ Pm.c.compSub Pm.mult i) :
    scaleV τ hτ x ∈ Pm.c.compSub Pm.mult i := by
  intro i' hi'
  have h := hx i' hi'
  ext z
  have hz := congrArg (fun F : Pm.c.E Pm.mult => F z) h
  simp only [cproj_apply] at hz ⊢
  split_ifs at hz ⊢ with h1
  · rw [scaleV_apply, scaleE_apply, hz]; simp
  · rfl

variable (Pm)

/-- `Γ₀` for a given metric -/
def GammaT (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    Submodule ℤ (Pm.c.V Pm.mult) :=
  (Λtot Pm).map ((scaleV τ hτ).toLinearMap.restrictScalars ℤ)

variable {Pm}

theorem GammaT_eq (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    GammaT Pm τ hτ = ZLattice.comap ℝ (Λtot Pm)
      (scaleV τ hτ).symm.toContinuousLinearEquiv.toLinearMap := by
  ext x
  rw [GammaT, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show (scaleV τ hτ).symm (scaleV τ hτ y) ∈ Λtot Pm
    rwa [LinearEquiv.symm_apply_apply]
  · intro hx
    exact ⟨(scaleV τ hτ).symm x, hx, (scaleV τ hτ).apply_symm_apply x⟩

theorem GammaT_lat (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    ∃ _ : DiscreteTopology (GammaT Pm τ hτ), IsZLattice ℝ (GammaT Pm τ hτ) := by
  obtain ⟨_, _⟩ := Λtot_lat (Pm := Pm)
  have := instIsZLatticeComap ℝ (Λtot Pm) (scaleV τ hτ).symm.toContinuousLinearEquiv
  exact zlat_of_eq (GammaT_eq τ hτ)

theorem GammaT_actV (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0)
    (a : Multiplicative Pm.c.Grp) (x : Pm.c.V Pm.mult) (hx : x ∈ GammaT Pm τ hτ) :
    Pm.c.actV Pm.mult a x ∈ GammaT Pm τ hτ := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  exact Submodule.mem_map.2 ⟨_, Λtot_actV a y hy, scaleV_actV τ hτ a y⟩

theorem GammaT_rat (τ : (i : Pm.c.Comp) → Fin (Pm.mult i) → ℝ) (hτ : ∀ i κ, τ i κ ≠ 0) :
    Pm.c.IsRatLattice Pm.mult (GammaT Pm τ hτ) :=
  ⟨Λtot Pm, ∏ j, qj Pm j, scaleV τ hτ, Finset.prod_pos fun j _ => qj_pos Pm j,
    Λtot_sandwich.1, Λtot_sandwich.2, Λtot_actV, scaleV_actV τ hτ, scaleV_compSub τ hτ, rfl⟩

end LatL
end SpherePack
