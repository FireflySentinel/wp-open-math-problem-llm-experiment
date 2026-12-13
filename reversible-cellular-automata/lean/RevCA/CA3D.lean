module

public import RevCA.Shifts2D
public import RevCA.Factors2D
public import RevCA.StripCount

@[expose] public section

namespace RevCA

/-! ## Section 5: The 3D reversible cellular automaton and non-local-reversibility -/

/-! ### Part 1: 3D configurations, shifts, reversible CAs, and 3D blocking -/

abbrev Config3 (A : Type*) := (ℤ × ℤ × ℤ) → A

def shift3 {A : Type*} (v : ℤ × ℤ × ℤ) (c : Config3 A) : Config3 A :=
  fun p => c (p.1 + v.1, p.2.1 + v.2.1, p.2.2 + v.2.2)

@[simp] lemma shift3_apply {A : Type*} (v p : ℤ × ℤ × ℤ) (c : Config3 A) :
    shift3 v c p = c (p.1 + v.1, p.2.1 + v.2.1, p.2.2 + v.2.2) := rfl

lemma shift3_add {A : Type*} (v w : ℤ × ℤ × ℤ) (c : Config3 A) :
    shift3 v (shift3 w c) = shift3 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) c := by
  ext ⟨x, y, z⟩; simp [shift3, add_assoc]

def AgreeOnBox3 {A : Type*} (rxy rz : ℕ) (p : ℤ × ℤ × ℤ) (c₁ c₂ : Config3 A) : Prop :=
  ∀ dx dy dz : ℤ, |dx| ≤ rxy → |dy| ≤ rxy → |dz| ≤ rz →
    c₁ (p.1 + dx, p.2.1 + dy, p.2.2 + dz) = c₂ (p.1 + dx, p.2.1 + dy, p.2.2 + dz)

lemma agreeOnBox3_mono {A : Type*} {rxy₁ rxy₂ rz₁ rz₂ : ℕ}
    (hxy : rxy₁ ≤ rxy₂) (hz : rz₁ ≤ rz₂) {p : ℤ × ℤ × ℤ} {c₁ c₂ : Config3 A}
    (ha : AgreeOnBox3 rxy₂ rz₂ p c₁ c₂) : AgreeOnBox3 rxy₁ rz₁ p c₁ c₂ :=
  fun dx dy dz hdx hdy hdz =>
    ha dx dy dz (le_trans hdx (by exact_mod_cast hxy))
      (le_trans hdy (by exact_mod_cast hxy))
      (le_trans hdz (by exact_mod_cast hz))

/-- A 3D cellular automaton (shift-equivariant local map on `A^{ℤ³}`). -/
structure CA3 (A : Type*) where
  toFun : Config3 A → Config3 A
  shift_eq : ∀ v c, toFun (shift3 v c) = shift3 v (toFun c)
  xyRadius : ℕ
  zRadius : ℕ
  local_eq : ∀ c₁ c₂ p, AgreeOnBox3 xyRadius zRadius p c₁ c₂ → toFun c₁ p = toFun c₂ p

/-- A 3D reversible cellular automaton (bijective 3D CA whose inverse is also a 3D CA). -/
structure RevCA3 (A : Type*) where
  toCA : CA3 A
  invCA : CA3 A
  left_inv : ∀ c, invCA.toFun (toCA.toFun c) = c
  right_inv : ∀ c, toCA.toFun (invCA.toFun c) = c

namespace CA3

def id (A : Type*) : CA3 A where
  toFun c := c
  shift_eq _ _ := rfl
  xyRadius := 0
  zRadius := 0
  local_eq _ _ _ h := by simpa using h 0 0 0 (by simp) (by simp) (by simp)

def comp {A : Type*} (g f : CA3 A) : CA3 A where
  toFun c := g.toFun (f.toFun c)
  shift_eq v c := by rw [f.shift_eq v c, g.shift_eq v (f.toFun c)]
  xyRadius := f.xyRadius + g.xyRadius
  zRadius := f.zRadius + g.zRadius
  local_eq c₁ c₂ p h := by
    apply g.local_eq _ _ p
    intro dx dy dz hdx hdy hdz
    apply f.local_eq c₁ c₂ (p.1 + dx, p.2.1 + dy, p.2.2 + dz)
    intro ex ey ez hex hey hez
    have h1 := h (dx + ex) (dy + ey) (dz + ez)
      (by have := abs_add_le dx ex; push_cast; linarith)
      (by have := abs_add_le dy ey; push_cast; linarith)
      (by have := abs_add_le dz ez; push_cast; linarith)
    simpa [add_assoc] using h1

end CA3

namespace RevCA3

def zBound {A : Type*} (G : RevCA3 A) (r : ℕ) : Prop :=
  G.toCA.zRadius ≤ r ∧ G.invCA.zRadius ≤ r

def id (A : Type*) : RevCA3 A where
  toCA := CA3.id A
  invCA := CA3.id A
  left_inv _ := rfl
  right_inv _ := rfl

def comp {A : Type*} (G₂ G₁ : RevCA3 A) : RevCA3 A where
  toCA := G₂.toCA.comp G₁.toCA
  invCA := G₁.invCA.comp G₂.invCA
  left_inv c := by simp only [CA3.comp]; rw [G₂.left_inv, G₁.left_inv]
  right_inv c := by simp only [CA3.comp]; rw [G₁.right_inv, G₂.right_inv]

lemma zBound_comp {A : Type*} {G₁ G₂ : RevCA3 A} {r s : ℕ}
    (h₁ : G₁.zBound r) (h₂ : G₂.zBound s) : (G₂.comp G₁).zBound (r + s) :=
  ⟨by dsimp [zBound, comp, CA3.comp] at h₁ h₂ ⊢; omega,
   by dsimp [zBound, comp, CA3.comp] at h₁ h₂ ⊢; omega⟩

def listComp {A : Type*} : List (RevCA3 A) → RevCA3 A
  | [] => RevCA3.id A
  | G :: Gs => G.comp (listComp Gs)

end RevCA3

/-! ### 3D spatial blocking `block3` -/

lemma ediv_diff_bound3 {a r : ℕ} (ha : 0 < a) (x dx : ℤ) (i : Fin a) (hdx : |dx| ≤ r) :
    |((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x| ≤ (r + 1 : ℕ) := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  have hrew : ((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x = ((i : ℤ) + dx) / (a : ℤ) := by
    have : (a : ℤ) * x + (i : ℤ) + dx = (a : ℤ) * x + ((i : ℤ) + dx) := by ring
    rw [this, Int.mul_add_ediv_left x ((i : ℤ) + dx) (ne_of_gt ha0)]
    ring
  rw [hrew, abs_le]
  have hdx1 : -(r : ℤ) ≤ dx := (abs_le.mp hdx).1
  have hdx2 : dx ≤ (r : ℤ) := (abs_le.mp hdx).2
  constructor
  · have hlo : -((r + 1 : ℕ) : ℤ) * (a : ℤ) ≤ (i : ℤ) + dx := by push_cast; nlinarith
    have := Int.ediv_le_ediv ha0 hlo
    rwa [Int.mul_ediv_cancel _ (ne_of_gt ha0)] at this
  · have hhi : (i : ℤ) + dx < ((r + 1 : ℕ) : ℤ) * (a : ℤ) + (a : ℤ) := by push_cast; nlinarith
    have : ((i : ℤ) + dx) / (a : ℤ) < ((r + 1 : ℕ) : ℤ) + 1 := by
      rw [Int.ediv_lt_iff_lt_mul ha0]; linarith
    omega

def block3 {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) :
    Config3 A ≃ Config3 (Fin a × Fin b × Fin c₀ → A) where
  toFun c p ijk :=
    c ((a : ℤ) * p.1 + (ijk.1 : ℤ), (b : ℤ) * p.2.1 + (ijk.2.1 : ℤ), (c₀ : ℤ) * p.2.2 + (ijk.2.2 : ℤ))
  invFun C q :=
    C (q.1 / (a : ℤ), q.2.1 / (b : ℤ), q.2.2 / (c₀ : ℤ))
      (⟨(q.1 % (a : ℤ)).toNat, by
          have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
          have h1 := Int.emod_nonneg q.1 (ne_of_gt ha0)
          have h2 := Int.emod_lt_of_pos q.1 ha0; omega⟩,
       ⟨(q.2.1 % (b : ℤ)).toNat, by
          have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
          have h1 := Int.emod_nonneg q.2.1 (ne_of_gt hb0)
          have h2 := Int.emod_lt_of_pos q.2.1 hb0; omega⟩,
       ⟨(q.2.2 % (c₀ : ℤ)).toNat, by
          have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
          have h1 := Int.emod_nonneg q.2.2 (ne_of_gt hc0)
          have h2 := Int.emod_lt_of_pos q.2.2 hc0; omega⟩)
  left_inv c := by
    ext ⟨u, v, w⟩
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
    have hdu : (a : ℤ) * (u / (a : ℤ)) + ↑(u % (a : ℤ)).toNat = u := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg u (ne_of_gt ha0))]; exact Int.mul_ediv_add_emod u a
    have hdv : (b : ℤ) * (v / (b : ℤ)) + ↑(v % (b : ℤ)).toNat = v := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg v (ne_of_gt hb0))]; exact Int.mul_ediv_add_emod v b
    have hdw : (c₀ : ℤ) * (w / (c₀ : ℤ)) + ↑(w % (c₀ : ℤ)).toNat = w := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg w (ne_of_gt hc0))]; exact Int.mul_ediv_add_emod w c₀
    dsimp only; rw [hdu, hdv, hdw]
  right_inv C := by
    ext ⟨x, y, z⟩ ⟨i, j, k⟩
    dsimp only
    rw [ediv_mul_add_fin ha x i, ediv_mul_add_fin hb y j, ediv_mul_add_fin hc z k]
    congr 1
    apply Prod.ext
    · apply Fin.ext; simp [emod_mul_add_fin ha x i]
    · apply Prod.ext
      · apply Fin.ext; simp [emod_mul_add_fin hb y j]
      · apply Fin.ext; simp [emod_mul_add_fin hc z k]

lemma block3_shift {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (v : ℤ × ℤ × ℤ) (c : Config3 A) :
    block3 a b c₀ ha hb hc (shift3 ((a : ℤ) * v.1, (b : ℤ) * v.2.1, (c₀ : ℤ) * v.2.2) c) =
      shift3 v (block3 a b c₀ ha hb hc c) := by
  ext ⟨x, y, z⟩ ⟨i, j, k⟩
  simp only [block3, Equiv.coe_fn_mk, shift3_apply]
  congr 1; apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

lemma block3_symm_shift {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (v : ℤ × ℤ × ℤ) (C : Config3 (Fin a × Fin b × Fin c₀ → A)) :
    (block3 a b c₀ ha hb hc).symm (shift3 v C) =
      shift3 ((a : ℤ) * v.1, (b : ℤ) * v.2.1, (c₀ : ℤ) * v.2.2) ((block3 a b c₀ ha hb hc).symm C) := by
  apply (block3 a b c₀ ha hb hc).injective
  rw [Equiv.apply_symm_apply, block3_shift, Equiv.apply_symm_apply]

def CA3.block {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (f : CA3 A) :
    CA3 (Fin a × Fin b × Fin c₀ → A) where
  toFun C := block3 a b c₀ ha hb hc (f.toFun ((block3 a b c₀ ha hb hc).symm C))
  shift_eq v C := by
    rw [block3_symm_shift, f.shift_eq, block3_shift]
  xyRadius := f.xyRadius + 1
  zRadius := f.zRadius + 1
  local_eq C₁ C₂ p h := by
    rcases p with ⟨x, y, z⟩
    funext ⟨i, j, k⟩
    dsimp only [block3, Equiv.coe_fn_mk]
    apply f.local_eq
    intro dx dy dz hdx hdy hdz
    dsimp only [block3, Equiv.coe_fn_symm_mk]
    have hX := ediv_diff_bound3 ha x dx i hdx
    have hY := ediv_diff_bound3 hb y dy j hdy
    have hZ := ediv_diff_bound3 hc z dz k hdz
    have hEq := h
      (((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x)
      (((b : ℤ) * y + (j : ℤ) + dy) / (b : ℤ) - y)
      (((c₀ : ℤ) * z + (k : ℤ) + dz) / (c₀ : ℤ) - z) hX hY hZ
    have hx' : x + (((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x) =
        ((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) := by ring
    have hy' : y + (((b : ℤ) * y + (j : ℤ) + dy) / (b : ℤ) - y) =
        ((b : ℤ) * y + (j : ℤ) + dy) / (b : ℤ) := by ring
    have hz' : z + (((c₀ : ℤ) * z + (k : ℤ) + dz) / (c₀ : ℤ) - z) =
        ((c₀ : ℤ) * z + (k : ℤ) + dz) / (c₀ : ℤ) := by ring
    rw [hx', hy', hz'] at hEq
    exact congr_fun hEq _

def RevCA3.block {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (G : RevCA3 A) :
    RevCA3 (Fin a × Fin b × Fin c₀ → A) where
  toCA := G.toCA.block a b c₀ ha hb hc
  invCA := G.invCA.block a b c₀ ha hb hc
  left_inv C := by
    simp only [CA3.block, Equiv.symm_apply_apply, G.left_inv, Equiv.apply_symm_apply]
  right_inv C := by
    simp only [CA3.block, Equiv.symm_apply_apply, G.right_inv, Equiv.apply_symm_apply]

/-! ### Part 2: Elementary reversible layers (cell permutations and partial shifts) -/

/-- A cell permutation CA applying a bijection `π : A ≃ A` independently at every cell. -/
def cellPermCA {A : Type*} (π : A ≃ A) : RevCA3 A where
  toCA :=
    { toFun := fun c p => π (c p)
      shift_eq := fun _ _ => rfl
      xyRadius := 0
      zRadius := 0
      local_eq := fun _ _ _ h => by
        have := h 0 0 0 (by simp) (by simp) (by simp)
        simp at this; rw [this] }
  invCA :=
    { toFun := fun c p => π.symm (c p)
      shift_eq := fun _ _ => rfl
      xyRadius := 0
      zRadius := 0
      local_eq := fun _ _ _ h => by
        have := h 0 0 0 (by simp) (by simp) (by simp)
        simp at this; rw [this] }
  left_inv c := by ext p; simp
  right_inv c := by ext p; simp

def maxXYRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) : ℕ :=
  Finset.univ.sup (fun i => max (v i).1.natAbs (v i).2.1.natAbs)

def maxZRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) : ℕ :=
  Finset.univ.sup (fun i => (v i).2.2.natAbs)

lemma abs_fst_le_maxXYRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) (i : ι) :
    |(v i).1| ≤ (maxXYRad v : ℤ) := by
  have h1 : (v i).1.natAbs ≤ max (v i).1.natAbs (v i).2.1.natAbs := le_max_left _ _
  have h2 : max (v i).1.natAbs (v i).2.1.natAbs ≤ maxXYRad v :=
    Finset.le_sup (f := fun j => max (v j).1.natAbs (v j).2.1.natAbs) (Finset.mem_univ i)
  have h3 : ((v i).1.natAbs : ℤ) ≤ (maxXYRad v : ℤ) := by exact_mod_cast le_trans h1 h2
  rwa [Int.natCast_natAbs] at h3

lemma abs_snd1_le_maxXYRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) (i : ι) :
    |(v i).2.1| ≤ (maxXYRad v : ℤ) := by
  have h1 : (v i).2.1.natAbs ≤ max (v i).1.natAbs (v i).2.1.natAbs := le_max_right _ _
  have h2 : max (v i).1.natAbs (v i).2.1.natAbs ≤ maxXYRad v :=
    Finset.le_sup (f := fun j => max (v j).1.natAbs (v j).2.1.natAbs) (Finset.mem_univ i)
  have h3 : ((v i).2.1.natAbs : ℤ) ≤ (maxXYRad v : ℤ) := by exact_mod_cast le_trans h1 h2
  rwa [Int.natCast_natAbs] at h3

lemma abs_snd2_le_maxZRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) (i : ι) :
    |(v i).2.2| ≤ (maxZRad v : ℤ) := by
  have h2 : (v i).2.2.natAbs ≤ maxZRad v :=
    Finset.le_sup (f := fun j => (v j).2.2.natAbs) (Finset.mem_univ i)
  have h3 : ((v i).2.2.natAbs : ℤ) ≤ (maxZRad v : ℤ) := by exact_mod_cast h2
  rwa [Int.natCast_natAbs] at h3

/-- A generalized partial shift CA shifting each track `i ∈ ι` of a product decomposition `A ≃ ∀ i, B i`
    by an arbitrary displacement `v i ∈ ℤ³`. -/
def partialShiftCA {A : Type*} {ι : Type} [Fintype ι] {B : ι → Type}
    (e : A ≃ ∀ i, B i) (v : ι → ℤ × ℤ × ℤ) : RevCA3 A where
  toCA :=
    { toFun := fun c p => e.symm (fun i => e (c (p.1 + (v i).1, p.2.1 + (v i).2.1, p.2.2 + (v i).2.2)) i)
      shift_eq := fun w c => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        congr 1; funext i; congr 1
        have h1 : x + (v i).1 + w.1 = x + w.1 + (v i).1 := by ring
        have h2 : y + (v i).2.1 + w.2.1 = y + w.2.1 + (v i).2.1 := by ring
        have h3 : z + (v i).2.2 + w.2.2 = z + w.2.2 + (v i).2.2 := by ring
        rw [h1, h2, h3]
      xyRadius := maxXYRad v
      zRadius := maxZRad v
      local_eq := fun c₁ c₂ p h => by
        congr 1; funext i
        exact congr_fun (congr_arg e (h (v i).1 (v i).2.1 (v i).2.2
          (abs_fst_le_maxXYRad v i) (abs_snd1_le_maxXYRad v i) (abs_snd2_le_maxZRad v i))) i }
  invCA :=
    { toFun := fun c p => e.symm (fun i => e (c (p.1 - (v i).1, p.2.1 - (v i).2.1, p.2.2 - (v i).2.2)) i)
      shift_eq := fun w c => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        congr 1; funext i; congr 1
        have h1 : x - (v i).1 + w.1 = x + w.1 - (v i).1 := by ring
        have h2 : y - (v i).2.1 + w.2.1 = y + w.2.1 - (v i).2.1 := by ring
        have h3 : z - (v i).2.2 + w.2.2 = z + w.2.2 - (v i).2.2 := by ring
        rw [h1, h2, h3]
      xyRadius := maxXYRad v
      zRadius := maxZRad v
      local_eq := fun c₁ c₂ p h => by
        congr 1; funext i
        have h1 : |-(v i).1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_fst_le_maxXYRad v i
        have h2 : |-(v i).2.1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_snd1_le_maxXYRad v i
        have h3 : |-(v i).2.2| ≤ (maxZRad v : ℤ) := by rw [abs_neg]; exact abs_snd2_le_maxZRad v i
        have heq := h (-(v i).1) (-(v i).2.1) (-(v i).2.2) h1 h2 h3
        simp only [← sub_eq_add_neg] at heq
        exact congr_fun (congr_arg e heq) i }
  left_inv c := by
    funext ⟨x, y, z⟩
    dsimp only
    simp only [Equiv.apply_symm_apply]
    have : (fun i => e (c (x - (v i).1 + (v i).1, y - (v i).2.1 + (v i).2.1, z - (v i).2.2 + (v i).2.2)) i) =
        e (c (x, y, z)) := by
      funext i; simp only [sub_add_cancel]
    rw [this, Equiv.symm_apply_apply]
  right_inv c := by
    funext ⟨x, y, z⟩
    dsimp only
    simp only [Equiv.apply_symm_apply]
    have : (fun i => e (c (x + (v i).1 - (v i).1, y + (v i).2.1 - (v i).2.1, z + (v i).2.2 - (v i).2.2)) i) =
        e (c (x, y, z)) := by
      funext i; simp only [add_sub_cancel_right]
    rw [this, Equiv.symm_apply_apply]

/-- Predicate: a map on `Config3 A` is a cell permutation. -/
def IsCellPerm {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  ∃ π : A ≃ A, f = (cellPermCA π).toCA.toFun

/-- Predicate: a map on `Config3 A` is a generalized partial shift (arbitrary track decomposition). -/
def IsPartialShift {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : ι → Type) (_ : ∀ i, Fintype (B i))
    (e : A ≃ ∀ i, B i) (v : ι → ℤ × ℤ × ℤ),
    f = (partialShiftCA e v).toCA.toFun

/-- Predicate: a map on `Config3 A` is an elementary reversible layer (cell permutation or partial shift). -/
def IsElemLayer {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  IsCellPerm f ∨ IsPartialShift f

/-- Predicate: a map on `Config3 A` is a finite composition of cell permutations and partial shifts. -/
def IsCompOfElemLayers {A : Type*} (F : Config3 A → Config3 A) : Prop :=
  ∃ fs : List (Config3 A → Config3 A),
    (∀ f ∈ fs, IsElemLayer f) ∧
    fs.foldr (fun f acc => f ∘ acc) id = F

/-! ### Part 3: Slice space `ℛ_r(G)`, elementary layers, and composition theorem (17) -/

/-- The 2D horizontal slice space `ℛ_r(G) = {(w_{[0, 2r)}, (Gw)_{[-r, r)}) : w ∈ A^{ℤ³}}`. -/
def SliceSpace {A : Type*} (r : ℕ) (G : RevCA3 A) :
    Set (Config2 ((Fin (2 * r) → A) × (Fin (2 * r) → A))) :=
  { c | ∃ w : Config3 A, ∀ x y : ℤ,
      (∀ i : Fin (2 * r), (c (x, y)).1 i = w (x, y, (i.val : ℤ))) ∧
      (∀ j : Fin (2 * r), (c (x, y)).2 j = G.toCA.toFun w (x, y, (j.val : ℤ) - (r : ℤ))) }

lemma sliceSpace_congr {A : Type*} (r : ℕ) {G₁ G₂ : RevCA3 A}
    (h : G₁.toCA.toFun = G₂.toCA.toFun) : SliceSpace r G₁ = SliceSpace r G₂ := by
  ext c; simp only [SliceSpace, Set.mem_setOf_eq, h]

/-- For a cell permutation `π`, `ℛ_r(π)` is conjugate to the full 2D shift on `Fin (3r) → A`. -/
def sliceSpace_cellPerm {A : Type*} [Nonempty A] (r : ℕ) (π : A ≃ A) :
    Conj2 (SliceSpace r (cellPermCA π)) (FullShift2 (Fin (3 * r) → A)) where
  toMap :=
    { toFun := fun c p k =>
        if hk : k.val < r then
          π.symm ((c p).2 ⟨k.val, by omega⟩)
        else
          (c p).1 ⟨k.val - r, by omega⟩
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun c₁ _ c₂ _ p h => by
        have hp : c₁ p = c₂ p := by simpa using h 0 0 (by simp) (by simp)
        funext k; rw [hp] }
  invMap :=
    { toFun := fun f p =>
        (fun i => f p ⟨i.val + r, by omega⟩,
         fun j => π (f p ⟨j.val, by omega⟩))
      mapsTo := fun f _ => by
        obtain ⟨a₀⟩ := ‹Nonempty A›
        refine ⟨fun ⟨x, y, z⟩ =>
          if hz : -(r : ℤ) ≤ z ∧ z < 2 * (r : ℤ) then
            f (x, y) ⟨(z + (r : ℤ)).toNat, by omega⟩
          else a₀, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
        · have hi : -(r : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) < 2 * (r : ℤ) := by
            have := i.isLt; constructor <;> omega
          dsimp only
          rw [dif_pos hi]
          exact congr_arg (f (x, y)) (Fin.ext (by dsimp only; omega))
        · have hj : -(r : ℤ) ≤ (j.val : ℤ) - (r : ℤ) ∧ (j.val : ℤ) - (r : ℤ) < 2 * (r : ℤ) := by
            have := j.isLt; constructor <;> omega
          dsimp only [cellPermCA]
          rw [dif_pos hj]
          exact congr_arg π (congr_arg (f (x, y)) (Fin.ext (by dsimp only; simp only [sub_add_cancel, Int.toNat_natCast])))
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun f₁ _ f₂ _ p h => by
        have hp : f₁ p = f₂ p := by simpa using h 0 0 (by simp) (by simp)
        rw [hp] }
  left_inv := fun c ⟨w, hw⟩ => by
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext <;> funext k <;> dsimp only
    · have h1 : ¬ (k.val + r < r) := by omega
      rw [dif_neg h1]
      exact congr_arg (c (x, y)).1 (Fin.ext (by dsimp only; omega))
    · by_cases hk : k.val < r
      · rw [dif_pos hk, Equiv.apply_symm_apply]
      · rw [dif_neg hk]
        have h1 := (hw x y).1 ⟨k.val - r, by omega⟩
        have h2 := (hw x y).2 k
        dsimp only [cellPermCA] at h2
        have hz : ((k.val - r : ℕ) : ℤ) = (k.val : ℤ) - (r : ℤ) := by omega
        rw [h1, h2, hz]
  right_inv := fun f _ => by
    funext ⟨x, y⟩ k
    dsimp only
    split_ifs with hk
    · rw [Equiv.symm_apply_apply]
    · exact congr_arg (f (x, y)) (Fin.ext (by dsimp only; omega))

/-- Index set of z-layers visible on track `i` in `ℛ_r(partialShiftCA e v)`. -/
abbrev TrackDom (r : ℕ) (dz : ℤ) : Type :=
  { z : ℤ // (0 ≤ z ∧ z < 2 * (r : ℤ)) ∨ (-(r : ℤ) + dz ≤ z ∧ z < (r : ℤ) + dz) }

lemma finite_trackDom (r : ℕ) (dz : ℤ) : Finite (TrackDom r dz) := by
  let S : Finset ℤ := Finset.Ico (min 0 (-(r : ℤ) + dz)) (max (2 * (r : ℤ)) ((r : ℤ) + dz))
  refine Finite.of_injective (fun x : TrackDom r dz => (⟨x.1, ?_⟩ : { z : ℤ // z ∈ S })) ?_
  · simp only [S, Finset.mem_Ico]
    rcases x.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
  · intro x y h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)

/-- For a generalized partial shift `partialShiftCA e v`, `ℛ_r` is conjugate to a full 2D shift. -/
noncomputable def sliceSpace_partialShift {A : Type*} [Nonempty A]
    {ι : Type} [Fintype ι] {B : ι → Type} (e : A ≃ ∀ i, B i) (v : ι → ℤ × ℤ × ℤ) (r : ℕ) :
    Conj2 (SliceSpace r (partialShiftCA e v))
          (FullShift2 (∀ i : ι, TrackDom r (v i).2.2 → B i)) where
  toMap :=
    { toFun := fun c ⟨x, y⟩ i ⟨z, hz⟩ =>
        if h0 : 0 ≤ z ∧ z < 2 * (r : ℤ) then
          e ((c (x, y)).1 ⟨z.toNat, by omega⟩) i
        else
          have h1 : -(r : ℤ) + (v i).2.2 ≤ z ∧ z < (r : ℤ) + (v i).2.2 := hz.resolve_left h0
          e ((c (x - (v i).1, y - (v i).2.1)).2 ⟨(z - (v i).2.2 + (r : ℤ)).toNat, by omega⟩) i
      mapsTo := fun _ _ => trivial
      shift_eq := fun ⟨vx, vy⟩ c _ => by
        funext ⟨x, y⟩ i ⟨z, hz⟩
        dsimp only [shift2]
        split_ifs
        · rfl
        · have hx : x - (v i).1 + vx = x + vx - (v i).1 := by ring
          have hy : y - (v i).2.1 + vy = y + vy - (v i).2.1 := by ring
          rw [hx, hy]
      radius := maxXYRad v
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        funext i ⟨z, hz⟩
        dsimp only
        split_ifs
        · have h0 := h 0 0 (by simp) (by simp)
          simp only [add_zero] at h0; rw [h0]
        · have h1 : |-(v i).1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_fst_le_maxXYRad v i
          have h2 : |-(v i).2.1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_snd1_le_maxXYRad v i
          have hp := h (-(v i).1) (-(v i).2.1) h1 h2
          simp only [← sub_eq_add_neg] at hp
          rw [hp] }
  invMap :=
    { toFun := fun f ⟨x, y⟩ =>
        (fun k => e.symm (fun i =>
            f (x, y) i ⟨(k.val : ℤ), Or.inl ⟨by positivity, by have := k.isLt; omega⟩⟩),
         fun k => e.symm (fun i =>
            f (x + (v i).1, y + (v i).2.1) i
              ⟨(k.val : ℤ) - (r : ℤ) + (v i).2.2, Or.inr ⟨by have := k.isLt; omega, by have := k.isLt; omega⟩⟩))
      mapsTo := fun f _ => by
        classical
        obtain ⟨a₀⟩ := ‹Nonempty A›
        let w : Config3 A := fun ⟨x, y, z⟩ =>
          e.symm (fun i =>
            if hz : (0 ≤ z ∧ z < 2 * (r : ℤ)) ∨ (-(r : ℤ) + (v i).2.2 ≤ z ∧ z < (r : ℤ) + (v i).2.2) then
              f (x, y) i ⟨z, hz⟩
            else e a₀ i)
        refine ⟨w, fun x y => ⟨fun k => ?_, fun k => ?_⟩⟩
        · dsimp only [w]
          congr 1; funext i
          have hz : (0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < 2 * (r : ℤ)) ∨
              (-(r : ℤ) + (v i).2.2 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < (r : ℤ) + (v i).2.2) :=
            Or.inl ⟨by positivity, by have := k.isLt; omega⟩
          rw [dif_pos hz]
        · dsimp only [partialShiftCA, w]
          congr 1; funext i
          simp only [Equiv.apply_symm_apply]
          have hz : (0 ≤ (k.val : ℤ) - (r : ℤ) + (v i).2.2 ∧ (k.val : ℤ) - (r : ℤ) + (v i).2.2 < 2 * (r : ℤ)) ∨
              (-(r : ℤ) + (v i).2.2 ≤ (k.val : ℤ) - (r : ℤ) + (v i).2.2 ∧ (k.val : ℤ) - (r : ℤ) + (v i).2.2 < (r : ℤ) + (v i).2.2) :=
            Or.inr ⟨by have := k.isLt; omega, by have := k.isLt; omega⟩
          rw [dif_pos hz]
      shift_eq := fun ⟨vx, vy⟩ f _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        apply Prod.ext
        · rfl
        · funext k; dsimp only; congr 1; funext i
          have hx : x + (v i).1 + vx = x + vx + (v i).1 := by ring
          have hy : y + (v i).2.1 + vy = y + vy + (v i).2.1 := by ring
          rw [hx, hy]
      radius := maxXYRad v
      local_eq := fun f₁ _ f₂ _ ⟨x, y⟩ h => by
        apply Prod.ext <;> (funext k; dsimp only; congr 1; funext i)
        · have h0 := h 0 0 (by simp) (by simp)
          simp only [add_zero] at h0; rw [h0]
        · have hp := h (v i).1 (v i).2.1 (abs_fst_le_maxXYRad v i) (abs_snd1_le_maxXYRad v i)
          rw [hp] }
  left_inv := fun c ⟨w, hw⟩ => by
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext <;> funext k <;> dsimp only
    · trans e.symm (e ((c (x, y)).1 k))
      · congr 1; funext i
        have h0 : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < 2 * (r : ℤ) := ⟨by positivity, by have := k.isLt; omega⟩
        rw [dif_pos h0]
        have hk : (⟨(k.val : ℤ).toNat, by omega⟩ : Fin (2 * r)) = k := by apply Fin.ext; dsimp only; simp
        rw [hk]
      · exact Equiv.symm_apply_apply _ _
    · trans e.symm (e ((c (x, y)).2 k))
      · congr 1; funext i
        split_ifs with h0
        · rw [(hw (x + (v i).1) (y + (v i).2.1)).1, (hw x y).2]
          dsimp only [partialShiftCA]
          rw [Equiv.apply_symm_apply]
          have hnat : ((((k.val : ℤ) - (r : ℤ) + (v i).2.2).toNat : ℕ) : ℤ) =
              (k.val : ℤ) - (r : ℤ) + (v i).2.2 := Int.toNat_of_nonneg h0.1
          rw [hnat]
        · have hx : x + (v i).1 - (v i).1 = x := add_sub_cancel_right _ _
          have hy : y + (v i).2.1 - (v i).2.1 = y := add_sub_cancel_right _ _
          have hk : (⟨((k.val : ℤ) - (r : ℤ) + (v i).2.2 - (v i).2.2 + (r : ℤ)).toNat, by omega⟩ : Fin (2 * r)) = k := by
            apply Fin.ext; dsimp only
            have hz : (k.val : ℤ) - (r : ℤ) + (v i).2.2 - (v i).2.2 + (r : ℤ) = (k.val : ℤ) := by ring
            rw [hz, Int.toNat_natCast]
          rw [hx, hy, hk]
      · exact Equiv.symm_apply_apply _ _
  right_inv := fun f _ => by
    funext ⟨x, y⟩ i ⟨z, hz⟩
    dsimp only
    split_ifs with h0
    · simp only [Equiv.apply_symm_apply]
      congr 1; apply Subtype.ext; dsimp only; exact Int.toNat_of_nonneg h0.1
    · simp only [Equiv.apply_symm_apply, sub_add_cancel]
      congr 1; apply Subtype.ext; dsimp only
      have h1 : -(r : ℤ) + (v i).2.2 ≤ z ∧ z < (r : ℤ) + (v i).2.2 := hz.resolve_left h0
      have hnat : ((z - (v i).2.2 + (r : ℤ)).toNat : ℤ) = z - (v i).2.2 + (r : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      rw [hnat]; ring

/-- Composition theorem (Equation 17): if `G₁, G₂` have forward/inverse z-radius ≤ `r, s`, then
    `ℛ_{r+s}(G₂ ∘ G₁) ≃ ℛ_r(G₁) × ℛ_s(G₂)`. -/
noncomputable def sliceSpace_comp {A : Type*} [Nonempty A]
    (G₁ G₂ : RevCA3 A) (r s : ℕ) (h₁ : G₁.zBound r) (h₂ : G₂.zBound s) :
    Conj2 (SliceSpace (r + s) (G₂.comp G₁))
          (ProdShift2 (SliceSpace r G₁) (SliceSpace s G₂)) := by
  let a₀ : A := Classical.choice ‹Nonempty A›
  let wPad (c : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if h : 0 ≤ z ∧ z < 2 * ((r + s : ℕ) : ℤ) then
        (c (x, y)).1 ⟨z.toNat, by omega⟩
      else a₀
  let vPad (c : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if h : -((r + s : ℕ) : ℤ) ≤ z ∧ z < ((r + s : ℕ) : ℤ) then
        (c (x, y)).2 ⟨(z + ((r + s : ℕ) : ℤ)).toNat, by omega⟩
      else a₀
  let uFull (c : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if z < (r : ℤ) then G₂.invCA.toFun (vPad c) (x, y, z)
      else G₁.toCA.toFun (wPad c) (x, y, z)
  have huFull_shift : ∀ (v : ℤ × ℤ) c,
      uFull (shift2 v c) = shift3 (v.1, v.2, 0) (uFull c) := by
    intro ⟨vx, vy⟩ c
    funext ⟨x, y, z⟩
    have hwS : wPad (shift2 (vx, vy) c) = shift3 (vx, vy, 0) (wPad c) := by
      funext ⟨x', y', z'⟩; dsimp only [wPad, shift2, shift3]; rw [add_zero]
    have hvS : vPad (shift2 (vx, vy) c) = shift3 (vx, vy, 0) (vPad c) := by
      funext ⟨x', y', z'⟩; dsimp only [vPad, shift2, shift3]; rw [add_zero]
    dsimp only [uFull, shift3]
    rw [add_zero, hwS, hvS, G₂.invCA.shift_eq, G₁.toCA.shift_eq]
    dsimp only [shift3]; rw [add_zero]
  have huFull_local : ∀ c₁ c₂ (x y z : ℤ),
      AgreeOnBox2 (max G₁.toCA.xyRadius G₂.invCA.xyRadius) (x, y) c₁ c₂ →
      uFull c₁ (x, y, z) = uFull c₂ (x, y, z) := by
    intro c₁ c₂ x y z h
    dsimp only [uFull]
    split_ifs
    · apply G₂.invCA.local_eq
      intro dx dy dz hdx hdy _
      have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_right _ _))
                           (le_trans hdy (by exact_mod_cast le_max_right _ _))
      dsimp only [vPad]; rw [hbox]
    · apply G₁.toCA.local_eq
      intro dx dy dz hdx hdy _
      have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_left _ _))
                           (le_trans hdy (by exact_mod_cast le_max_left _ _))
      dsimp only [wPad]; rw [hbox]
  have huFull_eq : ∀ c (w : Config3 A),
      (∀ x y : ℤ,
        (∀ i : Fin (2 * (r + s)), (c (x, y)).1 i = w (x, y, (i.val : ℤ))) ∧
        (∀ j : Fin (2 * (r + s)), (c (x, y)).2 j = (G₂.comp G₁).toCA.toFun w (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)))) →
      ∀ x y z : ℤ, -(r : ℤ) ≤ z → z < (r : ℤ) + 2 * (s : ℤ) →
        uFull c (x, y, z) = G₁.toCA.toFun w (x, y, z) := by
    intro c w hw x y z hzlo hzhi
    dsimp only [uFull]
    split_ifs with hzr
    · have hinv : G₂.invCA.toFun ((G₂.comp G₁).toCA.toFun w) = G₁.toCA.toFun w := by
        dsimp only [RevCA3.comp, CA3.comp]; exact G₂.left_inv (G₁.toCA.toFun w)
      rw [← hinv]
      apply G₂.invCA.local_eq
      intro dx dy dz _ _ hdz
      have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.2)
      have hz_in : -((r + s : ℕ) : ℤ) ≤ z + dz ∧ z + dz < ((r + s : ℕ) : ℤ) := by
        have := abs_le.mp hdz'; push_cast; constructor <;> omega
      dsimp only [vPad]
      rw [dif_pos hz_in, (hw (x + dx) (y + dy)).2]
      have hz : ((z + dz + ((r + s : ℕ) : ℤ)).toNat : ℤ) - ((r + s : ℕ) : ℤ) = z + dz := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hz]
    · apply G₁.toCA.local_eq
      intro dx dy dz _ _ hdz
      have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.1)
      have hz_in : 0 ≤ z + dz ∧ z + dz < 2 * ((r + s : ℕ) : ℤ) := by
        have := abs_le.mp hdz'; push_cast; constructor <;> omega
      dsimp only [wPad]
      rw [dif_pos hz_in, (hw (x + dx) (y + dy)).1]
      have hz : ((z + dz).toNat : ℤ) = z + dz := Int.toNat_of_nonneg hz_in.1
      rw [hz]
  let uGlue (d : Config2 (((Fin (2 * r) → A) × (Fin (2 * r) → A)) × ((Fin (2 * s) → A) × (Fin (2 * s) → A)))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if h1 : -(r : ℤ) ≤ z ∧ z < 2 * (s : ℤ) - (r : ℤ) then
        (d (x, y)).2.1 ⟨(z + (r : ℤ)).toNat, by omega⟩
      else if h2 : 2 * (s : ℤ) - (r : ℤ) ≤ z ∧ z < 2 * (s : ℤ) + (r : ℤ) then
        (d (x, y)).1.2 ⟨(z - (2 * (s : ℤ) - (r : ℤ))).toNat, by omega⟩
      else a₀
  have huGlue_shift : ∀ (v : ℤ × ℤ) d,
      uGlue (shift2 v d) = shift3 (v.1, v.2, 0) (uGlue d) := by
    intro ⟨vx, vy⟩ d
    funext ⟨x, y, z⟩
    dsimp only [uGlue, shift2, shift3]; rw [add_zero]
  have huGlue_eq : ∀ d (uStar : Config3 A),
      (∀ x y : ℤ,
        (∀ i : Fin (2 * s), (d (x, y)).2.1 i = uStar (x, y, (i.val : ℤ) - (r : ℤ))) ∧
        (∀ j : Fin (2 * r), (d (x, y)).1.2 j = uStar (x, y, (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ)))) →
      ∀ x y z : ℤ, -(r : ℤ) ≤ z → z < 2 * (s : ℤ) + (r : ℤ) →
        uGlue d (x, y, z) = uStar (x, y, z) := by
    intro d uStar hu x y z hzlo hzhi
    dsimp only [uGlue]
    split_ifs with h1 h2
    · rw [(hu x y).1]
      have hz : ((z + (r : ℤ)).toNat : ℤ) - (r : ℤ) = z := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hz]
    · rw [(hu x y).2]
      have hz : ((z - (2 * (s : ℤ) - (r : ℤ))).toNat : ℤ) + 2 * (s : ℤ) - (r : ℤ) = z := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hz]
    · omega
  refine
    { toMap :=
        { toFun := fun c ⟨x, y⟩ =>
            ((fun i : Fin (2 * r) => (c (x, y)).1 ⟨2 * s + i.val, by omega⟩,
              fun j : Fin (2 * r) => uFull c (x, y, 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ))),
             (fun i : Fin (2 * s) => uFull c (x, y, -(r : ℤ) + (i.val : ℤ)),
              fun j : Fin (2 * s) => (c (x, y)).2 ⟨j.val, by omega⟩))
          mapsTo := fun c ⟨w, hw⟩ => by
            constructor
            · refine ⟨shift3 (0, 0, 2 * (s : ℤ)) w, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
              · dsimp only [shift3]; rw [add_zero, add_zero, (hw x y).1]
                have hz : ((2 * s + i.val : ℕ) : ℤ) = (i.val : ℤ) + 2 * (s : ℤ) := by push_cast; ring
                rw [hz]
              · dsimp only
                rw [huFull_eq c w hw x y _ (by omega) (by have := j.isLt; omega)]
                rw [G₁.toCA.shift_eq]; dsimp only [shift3]; rw [add_zero, add_zero]
                have hz : 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ) = (j.val : ℤ) - (r : ℤ) + 2 * (s : ℤ) := by ring
                rw [hz]
            · refine ⟨shift3 (0, 0, -(r : ℤ)) (G₁.toCA.toFun w), fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
              · dsimp only
                rw [huFull_eq c w hw x y _ (by omega) (by have := i.isLt; omega)]
                dsimp only [shift3]; rw [add_zero, add_zero]
                have hz : -(r : ℤ) + (i.val : ℤ) = (i.val : ℤ) + -(r : ℤ) := by ring
                rw [hz]
              · dsimp only
                rw [(hw x y).2, G₂.toCA.shift_eq]
                dsimp only [RevCA3.comp, CA3.comp, shift3]; rw [add_zero, add_zero]
                have hz : (j.val : ℤ) - ((r + s : ℕ) : ℤ) = (j.val : ℤ) - (s : ℤ) + -(r : ℤ) := by push_cast; ring
                rw [hz]
          shift_eq := fun ⟨vx, vy⟩ c _ => by
            funext ⟨x, y⟩
            dsimp only [shift2]
            rw [huFull_shift]
            dsimp only [shift3]
            simp only [add_zero]
          radius := max G₁.toCA.xyRadius G₂.invCA.xyRadius
          local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
            have h0 : c₁ (x, y) = c₂ (x, y) := by
              have := h 0 0 (by simp) (by simp); simpa using this
            dsimp only
            apply Prod.ext <;> apply Prod.ext <;> funext k
            · rw [h0]
            · exact huFull_local c₁ c₂ x y _ h
            · exact huFull_local c₁ c₂ x y _ h
            · rw [h0] }
      invMap :=
        { toFun := fun d ⟨x, y⟩ =>
            (fun i : Fin (2 * (r + s)) =>
              if hi : i.val < 2 * s then
                G₁.invCA.toFun (uGlue d) (x, y, (i.val : ℤ))
              else
                (d (x, y)).1.1 ⟨i.val - 2 * s, by omega⟩,
             fun j : Fin (2 * (r + s)) =>
              if hj : j.val < 2 * s then
                (d (x, y)).2.2 ⟨j.val, hj⟩
              else
                G₂.toCA.toFun (uGlue d) (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)))
          mapsTo := fun d ⟨⟨w₁, hw₁⟩, ⟨u₂, hu₂⟩⟩ => by
            let u₁ : Config3 A := shift3 (0, 0, -2 * (s : ℤ)) (G₁.toCA.toFun w₁)
            let u₂' : Config3 A := shift3 (0, 0, (r : ℤ)) u₂
            let uStar : Config3 A := fun ⟨x, y, z⟩ =>
              if z < 2 * (s : ℤ) - (r : ℤ) then u₂' (x, y, z) else u₁ (x, y, z)
            let wStar : Config3 A := G₁.invCA.toFun uStar
            have huStar_eq : ∀ x y : ℤ,
                (∀ i : Fin (2 * s), (d (x, y)).2.1 i = uStar (x, y, (i.val : ℤ) - (r : ℤ))) ∧
                (∀ j : Fin (2 * r), (d (x, y)).1.2 j = uStar (x, y, (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ))) := by
              intro x y
              constructor
              · intro i
                dsimp only [uStar]
                have hlt : (i.val : ℤ) - (r : ℤ) < 2 * (s : ℤ) - (r : ℤ) := by have := i.isLt; omega
                rw [if_pos hlt]
                dsimp only [u₂', shift3]; rw [add_zero, add_zero, sub_add_cancel]
                exact (hu₂ x y).1 i
              · intro j
                dsimp only [uStar]
                have hge : ¬ ((j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) < 2 * (s : ℤ) - (r : ℤ)) := by omega
                rw [if_neg hge]
                dsimp only [u₁, shift3]; rw [add_zero, add_zero]
                have hz : (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) + -2 * (s : ℤ) = (j.val : ℤ) - (r : ℤ) := by ring
                rw [hz]; exact (hw₁ x y).2 j
            refine ⟨wStar, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
            · dsimp only
              split_ifs with hi
              · apply G₁.invCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
                have := abs_le.mp hdz'
                exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy) ((i.val : ℤ) + dz) (by omega) (by omega)
              · have hw1_inv : G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) = w₁ (x, y, (i.val : ℤ) - 2 * (s : ℤ)) := by
                  dsimp only [u₁]
                  rw [G₁.invCA.shift_eq, G₁.left_inv]
                  dsimp only [shift3]; rw [add_zero, add_zero]
                  have hz : (i.val : ℤ) + -2 * (s : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by ring
                  rw [hz]
                have heq : wStar (x, y, (i.val : ℤ)) = G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) := by
                  apply G₁.invCA.local_eq
                  intro dx dy dz _ _ hdz
                  have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
                  have := abs_le.mp hdz'
                  dsimp only [uStar]
                  rw [if_neg (by omega)]
                rw [heq, hw1_inv, (hw₁ x y).1]
                have hz : ((i.val - 2 * s : ℕ) : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by omega
                rw [hz]
            · dsimp only
              have hcomp_wStar : (G₂.comp G₁).toCA.toFun wStar = G₂.toCA.toFun uStar := by
                dsimp only [RevCA3.comp, CA3.comp, wStar]; rw [G₁.right_inv]
              rw [hcomp_wStar]
              split_ifs with hj
              · have hv2 : G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                    G₂.toCA.toFun u₂ (x, y, (j.val : ℤ) - (s : ℤ)) := by
                  dsimp only [u₂']
                  rw [G₂.toCA.shift_eq]; dsimp only [shift3]; rw [add_zero, add_zero]
                  have hz : (j.val : ℤ) - ((r + s : ℕ) : ℤ) + (r : ℤ) = (j.val : ℤ) - (s : ℤ) := by push_cast; ring
                  rw [hz]
                have heq : G₂.toCA.toFun uStar (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                    G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) := by
                  apply G₂.toCA.local_eq
                  intro dx dy dz _ _ hdz
                  have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
                  have := abs_le.mp hdz'
                  dsimp only [uStar]
                  rw [if_pos (by push_cast; omega)]
                rw [heq, hv2, (hu₂ x y).2 ⟨j.val, hj⟩]
              · apply G₂.toCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
                have := abs_le.mp hdz'
                exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy)
                  ((j.val : ℤ) - ((r + s : ℕ) : ℤ) + dz) (by push_cast; omega) (by have := j.isLt; push_cast; omega)
          shift_eq := fun ⟨vx, vy⟩ d _ => by
            funext ⟨x, y⟩
            dsimp only [shift2]
            rw [huGlue_shift, G₁.invCA.shift_eq, G₂.toCA.shift_eq]
            dsimp only [shift3]
            apply Prod.ext <;> (funext k; dsimp only; split_ifs <;> simp only [add_zero])
          radius := max G₁.invCA.xyRadius G₂.toCA.xyRadius
          local_eq := fun d₁ _ d₂ _ ⟨x, y⟩ h => by
            have h0 : d₁ (x, y) = d₂ (x, y) := by
              have := h 0 0 (by simp) (by simp); simpa using this
            dsimp only
            apply Prod.ext <;> (funext k; dsimp only; split_ifs)
            · apply G₁.invCA.local_eq
              intro dx dy dz hdx hdy _
              have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_left _ _))
                                   (le_trans hdy (by exact_mod_cast le_max_left _ _))
              dsimp only [uGlue]; rw [hbox]
            · rw [h0]
            · rw [h0]
            · apply G₂.toCA.local_eq
              intro dx dy dz hdx hdy _
              have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_right _ _))
                                   (le_trans hdy (by exact_mod_cast le_max_right _ _))
              dsimp only [uGlue]; rw [hbox] }
      left_inv := fun c ⟨w, hw⟩ => by
        funext ⟨x, y⟩
        dsimp only
        let dImg : Config2 (((Fin (2 * r) → A) × (Fin (2 * r) → A)) × ((Fin (2 * s) → A) × (Fin (2 * s) → A))) :=
          fun p =>
            ((fun i : Fin (2 * r) => (c (p.1, p.2)).1 ⟨2 * s + i.val, by omega⟩,
              fun j : Fin (2 * r) => uFull c (p.1, p.2, 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ))),
             (fun i : Fin (2 * s) => uFull c (p.1, p.2, -(r : ℤ) + (i.val : ℤ)),
              fun j : Fin (2 * s) => (c (p.1, p.2)).2 ⟨j.val, by omega⟩))
        have huG_eq : ∀ x' y' z' : ℤ, -(r : ℤ) ≤ z' → z' < 2 * (s : ℤ) + (r : ℤ) →
            uGlue dImg (x', y', z') = G₁.toCA.toFun w (x', y', z') := by
          intro x' y' z' hzlo hzhi
          apply huGlue_eq dImg (G₁.toCA.toFun w) _ x' y' z' hzlo hzhi
          intro a b
          refine ⟨fun i => ?_, fun j => ?_⟩
          · dsimp only [dImg]
            rw [huFull_eq c w hw a b _ (by omega) (by have := i.isLt; omega)]
            have hz : -(r : ℤ) + (i.val : ℤ) = (i.val : ℤ) - (r : ℤ) := by ring
            rw [hz]
          · dsimp only [dImg]
            rw [huFull_eq c w hw a b _ (by omega) (by have := j.isLt; omega)]
            have hz : 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ) = (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) := by ring
            rw [hz]
        apply Prod.ext <;> (funext k; dsimp only; split_ifs with hk)
        · rw [(hw x y).1, ← G₁.left_inv w]
          apply G₁.invCA.local_eq
          intro dx dy dz _ _ hdz
          have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
          have := abs_le.mp hdz'
          exact huG_eq (x + dx) (y + dy) ((k.val : ℤ) + dz) (by omega) (by omega)
        · exact congr_arg (c (x, y)).1 (Fin.ext (by dsimp only; omega))
        · rfl
        · rw [(hw x y).2]
          dsimp only [RevCA3.comp, CA3.comp]
          apply G₂.toCA.local_eq
          intro dx dy dz _ _ hdz
          have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
          have := abs_le.mp hdz'
          exact huG_eq (x + dx) (y + dy) ((k.val : ℤ) - ((r + s : ℕ) : ℤ) + dz)
            (by push_cast; omega) (by have := k.isLt; push_cast; omega)
      right_inv := fun d ⟨⟨w₁, hw₁⟩, ⟨u₂, hu₂⟩⟩ => by
        let u₁ : Config3 A := shift3 (0, 0, -2 * (s : ℤ)) (G₁.toCA.toFun w₁)
        let u₂' : Config3 A := shift3 (0, 0, (r : ℤ)) u₂
        let uStar : Config3 A := fun ⟨x, y, z⟩ =>
          if z < 2 * (s : ℤ) - (r : ℤ) then u₂' (x, y, z) else u₁ (x, y, z)
        let wStar : Config3 A := G₁.invCA.toFun uStar
        have huStar_eq : ∀ x y : ℤ,
            (∀ i : Fin (2 * s), (d (x, y)).2.1 i = uStar (x, y, (i.val : ℤ) - (r : ℤ))) ∧
            (∀ j : Fin (2 * r), (d (x, y)).1.2 j = uStar (x, y, (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ))) := by
          intro x y
          constructor
          · intro i; dsimp only [uStar]
            rw [if_pos (by have := i.isLt; omega)]
            dsimp only [u₂', shift3]; rw [add_zero, add_zero, sub_add_cancel]; exact (hu₂ x y).1 i
          · intro j; dsimp only [uStar]
            rw [if_neg (by omega)]
            dsimp only [u₁, shift3]; rw [add_zero, add_zero]
            have hz : (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) + -2 * (s : ℤ) = (j.val : ℤ) - (r : ℤ) := by ring
            rw [hz]; exact (hw₁ x y).2 j
        -- cInv is the image of d under invMap, witnessed by wStar
        let cInv : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A)) :=
          fun ⟨x, y⟩ =>
            (fun i : Fin (2 * (r + s)) =>
              if hi : i.val < 2 * s then G₁.invCA.toFun (uGlue d) (x, y, (i.val : ℤ))
              else (d (x, y)).1.1 ⟨i.val - 2 * s, by omega⟩,
             fun j : Fin (2 * (r + s)) =>
              if hj : j.val < 2 * s then (d (x, y)).2.2 ⟨j.val, hj⟩
              else G₂.toCA.toFun (uGlue d) (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)))
        have hcInv_wit : ∀ x y : ℤ,
            (∀ i : Fin (2 * (r + s)), (cInv (x, y)).1 i = wStar (x, y, (i.val : ℤ))) ∧
            (∀ j : Fin (2 * (r + s)), (cInv (x, y)).2 j = (G₂.comp G₁).toCA.toFun wStar (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ))) := by
          intro x y
          constructor
          · intro i; dsimp only [cInv]
            split_ifs with hi
            · apply G₁.invCA.local_eq
              intro dx dy dz _ _ hdz
              have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
              have := abs_le.mp hdz'
              exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy) ((i.val : ℤ) + dz) (by omega) (by omega)
            · have hw1_inv : G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) = w₁ (x, y, (i.val : ℤ) - 2 * (s : ℤ)) := by
                dsimp only [u₁]; rw [G₁.invCA.shift_eq, G₁.left_inv]
                dsimp only [shift3]; rw [add_zero, add_zero]
                have hz : (i.val : ℤ) + -2 * (s : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by ring
                rw [hz]
              have heq : wStar (x, y, (i.val : ℤ)) = G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) := by
                apply G₁.invCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
                have := abs_le.mp hdz'
                dsimp only [uStar]; rw [if_neg (by omega)]
              rw [heq, hw1_inv, (hw₁ x y).1]
              have hz : ((i.val - 2 * s : ℕ) : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by omega
              rw [hz]
          · intro j; dsimp only [cInv]
            have hcomp : (G₂.comp G₁).toCA.toFun wStar = G₂.toCA.toFun uStar := by
              dsimp only [RevCA3.comp, CA3.comp, wStar]; rw [G₁.right_inv]
            rw [hcomp]
            split_ifs with hj
            · have hv2 : G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                  G₂.toCA.toFun u₂ (x, y, (j.val : ℤ) - (s : ℤ)) := by
                dsimp only [u₂']; rw [G₂.toCA.shift_eq]; dsimp only [shift3]
                rw [add_zero, add_zero]
                have hz : (j.val : ℤ) - ((r + s : ℕ) : ℤ) + (r : ℤ) = (j.val : ℤ) - (s : ℤ) := by push_cast; ring
                rw [hz]
              have heq : G₂.toCA.toFun uStar (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                  G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) := by
                apply G₂.toCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
                have := abs_le.mp hdz'
                dsimp only [uStar]; rw [if_pos (by push_cast; omega)]
              rw [heq, hv2, (hu₂ x y).2 ⟨j.val, hj⟩]
            · apply G₂.toCA.local_eq
              intro dx dy dz _ _ hdz
              have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
              have := abs_le.mp hdz'
              exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy)
                ((j.val : ℤ) - ((r + s : ℕ) : ℤ) + dz) (by push_cast; omega) (by have := j.isLt; push_cast; omega)
        funext ⟨x, y⟩
        dsimp only
        apply Prod.ext <;> apply Prod.ext <;> (funext k; dsimp only)
        · have hnot : ¬ (2 * s + k.val < 2 * s) := by omega
          rw [dif_neg hnot]
          exact congr_arg (d (x, y)).1.1 (Fin.ext (by dsimp only; omega))
        · change uFull cInv (x, y, 2 * (s : ℤ) - (r : ℤ) + (k.val : ℤ)) = (d (x, y)).1.2 k
          rw [huFull_eq cInv wStar hcInv_wit x y _ (by omega) (by have := k.isLt; omega)]
          have : G₁.toCA.toFun wStar = uStar := G₁.right_inv uStar
          rw [this, (huStar_eq x y).2 k]
          have hz : 2 * (s : ℤ) - (r : ℤ) + (k.val : ℤ) = (k.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) := by ring
          rw [hz]
        · change uFull cInv (x, y, -(r : ℤ) + (k.val : ℤ)) = (d (x, y)).2.1 k
          rw [huFull_eq cInv wStar hcInv_wit x y _ (by omega) (by have := k.isLt; omega)]
          have : G₁.toCA.toFun wStar = uStar := G₁.right_inv uStar
          rw [this, (huStar_eq x y).1 k]
          have hz : -(r : ℤ) + (k.val : ℤ) = (k.val : ℤ) - (r : ℤ) := by ring
          rw [hz]
        · rw [dif_pos k.isLt] }

/-- Every finite composition of cell permutations and generalized partial shifts has a slice space
    `ℛ_r` (for some `r ≥ 1`) conjugate to a 2D full shift over a finite nonempty alphabet. -/
theorem sliceSpace_of_compOfElemLayers {A : Type*} [Fintype A] [Nonempty A]
    (G : RevCA3 A) (hG : IsCompOfElemLayers G.toCA.toFun) :
    ∃ (r : ℕ) (_ : 0 < r) (B : Type) (_ : Fintype B) (_ : Nonempty B),
      Nonempty (Conj2 (SliceSpace r G) (FullShift2 B)) := by
  classical
  rcases hG with ⟨fs, hfs, hcomp⟩
  suffices h : ∀ (ls : List (Config3 A → Config3 A)), (∀ f ∈ ls, IsElemLayer f) →
      ∃ (H : RevCA3 A) (r : ℕ) (_ : 0 < r),
        H.toCA.toFun = ls.foldr (fun f acc => f ∘ acc) id ∧
        H.zBound r ∧
        ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B),
          Nonempty (Conj2 (SliceSpace r H) (FullShift2 B)) by
    rcases h fs hfs with ⟨H, r, hr, hHfun, _, B, hBfin, hBne, ⟨e⟩⟩
    have hEq : SliceSpace r G = SliceSpace r H := sliceSpace_congr r (hcomp.symm.trans hHfun.symm)
    refine ⟨r, hr, B, hBfin, hBne, ?_⟩
    rw [hEq]
    exact ⟨e⟩
  intro ls
  induction ls with
  | nil =>
    intro _
    refine ⟨cellPermCA (Equiv.refl A), 1, Nat.one_pos, rfl, ⟨by simp [cellPermCA], by simp [cellPermCA]⟩,
      Fin (3 * 1) → ULift (Fin (Fintype.card A)), inferInstance, ?_, ?_⟩
    · have : Nonempty (Fin (Fintype.card A)) := ⟨⟨0, Fintype.card_pos⟩⟩
      exact ⟨fun _ => ULift.up ⟨0, Fintype.card_pos⟩⟩
    · let eA : A ≃ ULift (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
      exact ⟨(sliceSpace_cellPerm 1 (Equiv.refl A)).trans
        (Conj2.ofEquiv (Equiv.arrowCongr (Equiv.refl _) eA))⟩
  | cons f rest ih =>
    intro hmem
    have hf : IsElemLayer f := hmem f List.mem_cons_self
    have hrest : ∀ g ∈ rest, IsElemLayer g := fun g hg => hmem g (List.mem_cons_of_mem f hg)
    rcases ih hrest with ⟨H₁, r₁, hr₁, hH₁fun, hH₁z, B₁, hB₁fin, hB₁ne, ⟨e₁⟩⟩
    -- Build canonical RevCA3 H₂ for f with zBound r₂ and Conj2 to a full shift FullShift2 B₂
    have hlayer : ∃ (H₂ : RevCA3 A) (r₂ : ℕ) (_ : 0 < r₂),
        H₂.toCA.toFun = f ∧ H₂.zBound r₂ ∧
        ∃ (B₂ : Type) (_ : Fintype B₂) (_ : Nonempty B₂),
          Nonempty (Conj2 (SliceSpace r₂ H₂) (FullShift2 B₂)) := by
      rcases hf with ⟨π, rfl⟩ | ⟨ι, hι, B, hBfin, e, v, rfl⟩
      · refine ⟨cellPermCA π, 1, Nat.one_pos, rfl, ⟨by simp [cellPermCA], by simp [cellPermCA]⟩,
          Fin (3 * 1) → ULift (Fin (Fintype.card A)), inferInstance, ?_, ?_⟩
        · exact ⟨fun _ => ULift.up ⟨0, Fintype.card_pos⟩⟩
        · let eA : A ≃ ULift (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
          exact ⟨(sliceSpace_cellPerm 1 π).trans
            (Conj2.ofEquiv (Equiv.arrowCongr (Equiv.refl _) eA))⟩
      · let r₂ := max 1 (maxZRad v)
        have hr₂ : 0 < r₂ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
        have hz₂ : (partialShiftCA e v).zBound r₂ :=
          ⟨le_max_right _ _, le_max_right _ _⟩
        haveI : ∀ i : ι, Finite (TrackDom r₂ (v i).2.2) := fun i => finite_trackDom r₂ (v i).2.2
        letI : ∀ i : ι, Fintype (TrackDom r₂ (v i).2.2) := fun i => Fintype.ofFinite _
        obtain ⟨a₀⟩ := ‹Nonempty A›
        refine ⟨partialShiftCA e v, r₂, hr₂, rfl, hz₂,
          ∀ i : ι, TrackDom r₂ (v i).2.2 → B i, inferInstance, ⟨fun i _ => e a₀ i⟩,
          ⟨sliceSpace_partialShift e v r₂⟩⟩
    rcases hlayer with ⟨H₂, r₂, hr₂, hH₂fun, hH₂z, B₂, hB₂fin, hB₂ne, ⟨e₂⟩⟩
    refine ⟨H₂.comp H₁, r₁ + r₂, by omega, ?_, RevCA3.zBound_comp hH₁z hH₂z,
      B₁ × B₂, inferInstance, ⟨⟨Classical.arbitrary B₁, Classical.arbitrary B₂⟩⟩, ?_⟩
    · funext c
      change H₂.toCA.toFun (H₁.toCA.toFun c) = f (List.foldr (fun f acc => f ∘ acc) id rest c)
      rw [hH₁fun, hH₂fun]
    · exact ⟨(sliceSpace_comp H₁ H₂ r₁ r₂ hH₁z hH₂z).trans
        ((e₁.prod e₂).trans (Conj2.prodFull B₁ B₂))⟩

/-! ### Part 4: The 3D counterexample CA (Equation 16) and its slice space -/

/-- Layerwise 2D slice of a 3D configuration at height `z`. -/
abbrev layer2 {A : Type*} (w : Config3 A) (z : ℤ) : Config2 A :=
  fun p => w (p.1, p.2, z)

section AbstractLayerCA

variable {SymX' SymY' T' : Type*} {SX : Set (Config2 SymX')} {SY : Set (Config2 SymY')}
  (Φ : Conj2 (ProdShift2 SX SY) (FullShift2 T'))

/-- Apply `Φ⁻¹` to horizontal layer `z` of `w`, returning the `(X, Y)` pair at `(x, y)`. -/
def invLayer (w : Config3 T') (z : ℤ) : Config2 (SymX' × SymY') :=
  Φ.invMap.toFun (layer2 w z)

/-- Abstract layer-shift 3D reversible CA built from a 2D conjugacy `Φ : SX × SY ≃ FullShift2 T'`:
    `(Fw)_z = Φ(X_z, Y_{z+1})` where `(X_z, Y_z) = Φ⁻¹(w_z)`. -/
def layerShiftCA : RevCA3 T' where
  toCA :=
    { toFun := fun w ⟨x, y, z⟩ =>
        Φ.toMap.toFun
          (fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z + 1) p).2)) (x, y)
      shift_eq := fun ⟨vx, vy, vz⟩ w => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        have h1 : (fun p : ℤ × ℤ =>
            ((invLayer Φ (shift3 (vx, vy, vz) w) z p).1,
             (invLayer Φ (shift3 (vx, vy, vz) w) (z + 1) p).2)) =
            shift2 (vx, vy) (fun p =>
              ((invLayer Φ w (z + vz) p).1,
               (invLayer Φ w (z + vz + 1) p).2)) := by
          funext p
          dsimp only [invLayer, shift2]
          have hl1 : layer2 (shift3 (vx, vy, vz) w) z = shift2 (vx, vy) (layer2 w (z + vz)) := rfl
          have hl2 : layer2 (shift3 (vx, vy, vz) w) (z + 1) = shift2 (vx, vy) (layer2 w (z + vz + 1)) := by
            funext q; dsimp only [layer2, shift3, shift2]; rw [show z + 1 + vz = z + vz + 1 by ring]
          rw [hl1, hl2]
          have hL := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz)) trivial) p
          have hR := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz + 1)) trivial) p
          apply Prod.ext
          · dsimp only; exact congr_arg Prod.fst hL
          · dsimp only; exact congr_arg Prod.snd hR
        rw [h1]
        have hmem : (fun p => ((invLayer Φ w (z + vz) p).1, (invLayer Φ w (z + vz + 1) p).2)) ∈
            ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w (z + vz)) trivial).1,
           (Φ.invMap.mapsTo (layer2 w (z + vz + 1)) trivial).2⟩
        exact congr_fun (Φ.toMap.shift_eq (vx, vy) _ hmem) (x, y)
      xyRadius := Φ.invMap.radius + Φ.toMap.radius
      zRadius := 1
      local_eq := fun w₁ w₂ ⟨x, y, z⟩ h => by
        have hmem₁ : (fun p => ((invLayer Φ w₁ z p).1, (invLayer Φ w₁ (z + 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₁ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₁ (z + 1)) trivial).2⟩
        have hmem₂ : (fun p => ((invLayer Φ w₂ z p).1, (invLayer Φ w₂ (z + 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₂ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₂ (z + 1)) trivial).2⟩
        apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ (x, y)
        intro dx dy hdx hdy
        dsimp only [invLayer]
        apply Prod.ext
        · dsimp only
          apply congr_arg Prod.fst
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) 0
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by simp)
          simpa [layer2, add_assoc] using hbox
        · dsimp only
          apply congr_arg Prod.snd
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) 1
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by norm_num)
          simpa [layer2, add_assoc] using hbox }
  invCA :=
    { toFun := fun w ⟨x, y, z⟩ =>
        Φ.toMap.toFun
          (fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z - 1) p).2)) (x, y)
      shift_eq := fun ⟨vx, vy, vz⟩ w => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        have h1 : (fun p : ℤ × ℤ =>
            ((invLayer Φ (shift3 (vx, vy, vz) w) z p).1,
             (invLayer Φ (shift3 (vx, vy, vz) w) (z - 1) p).2)) =
            shift2 (vx, vy) (fun p =>
              ((invLayer Φ w (z + vz) p).1,
               (invLayer Φ w (z + vz - 1) p).2)) := by
          funext p
          dsimp only [invLayer, shift2]
          have hl1 : layer2 (shift3 (vx, vy, vz) w) z = shift2 (vx, vy) (layer2 w (z + vz)) := rfl
          have hl2 : layer2 (shift3 (vx, vy, vz) w) (z - 1) = shift2 (vx, vy) (layer2 w (z + vz - 1)) := by
            funext q; dsimp only [layer2, shift3, shift2]; rw [show z - 1 + vz = z + vz - 1 by ring]
          rw [hl1, hl2]
          have hL := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz)) trivial) p
          have hR := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz - 1)) trivial) p
          apply Prod.ext
          · dsimp only; exact congr_arg Prod.fst hL
          · dsimp only; exact congr_arg Prod.snd hR
        rw [h1]
        have hmem : (fun p => ((invLayer Φ w (z + vz) p).1, (invLayer Φ w (z + vz - 1) p).2)) ∈
            ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w (z + vz)) trivial).1,
           (Φ.invMap.mapsTo (layer2 w (z + vz - 1)) trivial).2⟩
        exact congr_fun (Φ.toMap.shift_eq (vx, vy) _ hmem) (x, y)
      xyRadius := Φ.invMap.radius + Φ.toMap.radius
      zRadius := 1
      local_eq := fun w₁ w₂ ⟨x, y, z⟩ h => by
        have hmem₁ : (fun p => ((invLayer Φ w₁ z p).1, (invLayer Φ w₁ (z - 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₁ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₁ (z - 1)) trivial).2⟩
        have hmem₂ : (fun p => ((invLayer Φ w₂ z p).1, (invLayer Φ w₂ (z - 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₂ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₂ (z - 1)) trivial).2⟩
        apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ (x, y)
        intro dx dy hdx hdy
        dsimp only [invLayer]
        apply Prod.ext
        · dsimp only
          apply congr_arg Prod.fst
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) 0
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by simp)
          simpa [layer2, add_assoc] using hbox
        · dsimp only
          apply congr_arg Prod.snd
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) (-1)
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by norm_num)
          simpa [layer2, add_assoc, sub_eq_add_neg] using hbox }
  left_inv w := by
    funext ⟨x, y, z⟩
    dsimp only
    have hLayer : ∀ z' : ℤ,
        invLayer Φ (fun ⟨x', y', z''⟩ =>
          Φ.toMap.toFun (fun p => ((invLayer Φ w z'' p).1, (invLayer Φ w (z'' + 1) p).2)) (x', y')) z' =
        fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' + 1) p).2) := by
      intro z'
      have hmem : (fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' + 1) p).2)) ∈ ProdShift2 SX SY :=
        ⟨(Φ.invMap.mapsTo (layer2 w z') trivial).1,
         (Φ.invMap.mapsTo (layer2 w (z' + 1)) trivial).2⟩
      exact Φ.left_inv _ hmem
    rw [hLayer z, hLayer (z - 1)]
    dsimp only
    rw [sub_add_cancel]
    have hpair : (fun p => ((invLayer Φ w z p).1, (invLayer Φ w z p).2)) = invLayer Φ w z := rfl
    rw [hpair]
    exact congr_fun (Φ.right_inv (layer2 w z) trivial) (x, y)
  right_inv w := by
    funext ⟨x, y, z⟩
    dsimp only
    have hLayer : ∀ z' : ℤ,
        invLayer Φ (fun ⟨x', y', z''⟩ =>
          Φ.toMap.toFun (fun p => ((invLayer Φ w z'' p).1, (invLayer Φ w (z'' - 1) p).2)) (x', y')) z' =
        fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' - 1) p).2) := by
      intro z'
      have hmem : (fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' - 1) p).2)) ∈ ProdShift2 SX SY :=
        ⟨(Φ.invMap.mapsTo (layer2 w z') trivial).1,
         (Φ.invMap.mapsTo (layer2 w (z' - 1)) trivial).2⟩
      exact Φ.left_inv _ hmem
    rw [hLayer z, hLayer (z + 1)]
    dsimp only
    rw [add_sub_cancel_right]
    have hpair : (fun p => ((invLayer Φ w z p).1, (invLayer Φ w z p).2)) = invLayer Φ w z := rfl
    rw [hpair]
    exact congr_fun (Φ.right_inv (layer2 w z) trivial) (x, y)

/-- Helper: `invLayer Φ ((layerShiftCA Φ).toCA.toFun w) z` splits into `(X_z, Y_{z+1})`. -/
lemma invLayer_layerShift (w : Config3 T') (z : ℤ) :
    invLayer Φ ((layerShiftCA Φ).toCA.toFun w) z =
      fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z + 1) p).2) := by
  have hmem : (fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z + 1) p).2)) ∈ ProdShift2 SX SY :=
    ⟨(Φ.invMap.mapsTo (layer2 w z) trivial).1,
     (Φ.invMap.mapsTo (layer2 w (z + 1)) trivial).2⟩
  exact Φ.left_inv _ hmem

/-- Fine-grid slice space of `layerShiftCA Φ`:
    `ℛ_p(F) ≃ SX × ℱ_{T'^{3p - 1}}` for every `p ≥ 1`. -/
def sliceSpace_layerShift_fine (defX : SymX') (defY : SymY')
    (hdefY : (fun _ : ℤ × ℤ => defY) ∈ SY) (p : ℕ) (hp : 0 < p) :
    Conj2 (SliceSpace p (layerShiftCA Φ))
          (ProdShift2 SX (FullShift2 (Fin (3 * p - 1) → T'))) where
  toMap :=
    { toFun := fun c pos =>
        ((Φ.invMap.toFun (fun q => (c q).2 ⟨0, by omega⟩) pos).1,
         fun k =>
          if hk : k.val < p - 1 then
            Φ.toMap.toFun
              (fun q =>
                ((Φ.invMap.toFun (fun r => (c r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c r).2 ⟨k.val, by omega⟩) q).2)) pos
          else
            (c pos).1 ⟨k.val - (p - 1), by omega⟩)
      mapsTo := fun c _ => by
        refine ⟨?_, trivial⟩
        exact (Φ.invMap.mapsTo (fun q => (c q).2 ⟨0, by omega⟩) trivial).1
      shift_eq := fun v c _ => by
        funext pos
        dsimp only [shift2]
        apply Prod.ext
        · dsimp only
          exact congr_arg Prod.fst (congr_fun (Φ.invMap.shift_eq v (fun q => (c q).2 ⟨0, by omega⟩) trivial) pos)
        · funext k; dsimp only
          split_ifs with hk
          · have hsh : (fun q =>
                ((Φ.invMap.toFun (fun r => (c (r.1 + v.1, r.2 + v.2)).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c (r.1 + v.1, r.2 + v.2)).2 ⟨k.val, by omega⟩) q).2)) =
                shift2 v (fun q =>
                  ((Φ.invMap.toFun (fun r => (c r).2 ⟨k.val + 1, by omega⟩) q).1,
                   (Φ.invMap.toFun (fun r => (c r).2 ⟨k.val, by omega⟩) q).2)) := by
              funext q
              dsimp only [shift2]
              have h1 := congr_fun (Φ.invMap.shift_eq v (fun r => (c r).2 ⟨k.val + 1, by omega⟩) trivial) q
              have h2 := congr_fun (Φ.invMap.shift_eq v (fun r => (c r).2 ⟨k.val, by omega⟩) trivial) q
              apply Prod.ext
              · dsimp only; exact congr_arg Prod.fst h1
              · dsimp only; exact congr_arg Prod.snd h2
            rw [hsh]
            have hmem : (fun q =>
                ((Φ.invMap.toFun (fun r => (c r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c r).2 ⟨k.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY :=
              ⟨(Φ.invMap.mapsTo _ trivial).1, (Φ.invMap.mapsTo _ trivial).2⟩
            exact congr_fun (Φ.toMap.shift_eq v _ hmem) pos
          · rfl
      radius := Φ.invMap.radius + Φ.toMap.radius
      local_eq := fun c₁ _ c₂ _ pos h => by
        apply Prod.ext
        · dsimp only
          apply congr_arg Prod.fst
          apply Φ.invMap.local_eq _ trivial _ trivial pos
          intro dx dy hdx hdy
          exact congr_arg (fun x => x.2 ⟨0, by omega⟩)
            (h dx dy (le_trans hdx (by exact_mod_cast Nat.le_add_right _ _))
                     (le_trans hdy (by exact_mod_cast Nat.le_add_right _ _)))
        · funext k; dsimp only
          split_ifs with hk
          · have hmem₁ : (fun q =>
                ((Φ.invMap.toFun (fun r => (c₁ r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c₁ r).2 ⟨k.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY :=
              ⟨(Φ.invMap.mapsTo _ trivial).1, (Φ.invMap.mapsTo _ trivial).2⟩
            have hmem₂ : (fun q =>
                ((Φ.invMap.toFun (fun r => (c₂ r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c₂ r).2 ⟨k.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY :=
              ⟨(Φ.invMap.mapsTo _ trivial).1, (Φ.invMap.mapsTo _ trivial).2⟩
            apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ pos
            intro dx dy hdx hdy
            dsimp only
            apply Prod.ext
            · dsimp only
              apply congr_arg Prod.fst
              apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
              intro ex ey hex hey
              have hbox := h (dx + ex) (dy + ey)
                (by have := abs_add_le dx ex; push_cast; linarith)
                (by have := abs_add_le dy ey; push_cast; linarith)
              simpa [add_assoc] using congr_arg (fun x => x.2 ⟨k.val + 1, by omega⟩) hbox
            · dsimp only
              apply congr_arg Prod.snd
              apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
              intro ex ey hex hey
              have hbox := h (dx + ex) (dy + ey)
                (by have := abs_add_le dx ex; push_cast; linarith)
                (by have := abs_add_le dy ey; push_cast; linarith)
              simpa [add_assoc] using congr_arg (fun x => x.2 ⟨k.val, by omega⟩) hbox
          · have h0 := h 0 0 (by simp; positivity) (by simp; positivity)
            simp only [add_zero] at h0; rw [h0] }
  invMap :=
    { toFun := fun d pos =>
        (fun i => (d pos).2 ⟨i.val + (p - 1), by omega⟩,
         fun j =>
          Φ.toMap.toFun
            (fun q =>
              (if hj : j.val = 0 then (d q).1
               else (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val, by omega⟩) q).2)) pos)
      mapsTo := fun d ⟨hdX, _⟩ => by
        let t0 : Config2 T' :=
          Φ.toMap.toFun (fun q => ((d q).1, defY))
        let tDef : Config2 T' :=
          Φ.toMap.toFun (fun _ => (defX, defY))
        let w : Config3 T' := fun ⟨x, y, z⟩ =>
          if h1 : 1 - (p : ℤ) ≤ z ∧ z < 2 * (p : ℤ) then
            (d (x, y)).2 ⟨(z + (p : ℤ) - 1).toNat, by omega⟩
          else if z = -(p : ℤ) then
            t0 (x, y)
          else
            tDef (x, y)
        have ht0_inv : Φ.invMap.toFun t0 = fun q => ((d q).1, defY) :=
          Φ.left_inv _ ⟨hdX, hdefY⟩
        refine ⟨w, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
        · dsimp only [w]
          have h1 : 1 - (p : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) < 2 * (p : ℤ) := by
            have := i.isLt; constructor <;> omega
          rw [dif_pos h1]
          exact congr_arg (d (x, y)).2 (Fin.ext (by dsimp only; omega))
        · dsimp only [layerShiftCA]
          congr 1; funext q
          apply Prod.ext
          · split_ifs with hj
            · have hzm : (j.val : ℤ) - (p : ℤ) = -(p : ℤ) := by omega
              have hlay : layer2 w ((j.val : ℤ) - (p : ℤ)) = t0 := by
                funext r; dsimp only [layer2, w]; rw [hzm]
                have hnot : ¬ (1 - (p : ℤ) ≤ -(p : ℤ) ∧ -(p : ℤ) < 2 * (p : ℤ)) := by omega
                rw [dif_neg hnot, if_pos rfl]
              dsimp only [invLayer]; rw [hlay, ht0_inv]
            · have h1 : 1 - (p : ℤ) ≤ (j.val : ℤ) - (p : ℤ) ∧ (j.val : ℤ) - (p : ℤ) < 2 * (p : ℤ) := by
                have := j.isLt; constructor <;> omega
              have hlay : layer2 w ((j.val : ℤ) - (p : ℤ)) = fun r => (d r).2 ⟨j.val - 1, by omega⟩ := by
                funext r; dsimp only [layer2, w]
                rw [dif_pos h1]
                exact congr_arg (d r).2 (Fin.ext (by dsimp only; omega))
              dsimp only [invLayer]; rw [hlay]
          · have h1 : 1 - (p : ℤ) ≤ (j.val : ℤ) - (p : ℤ) + 1 ∧ (j.val : ℤ) - (p : ℤ) + 1 < 2 * (p : ℤ) := by
              have := j.isLt; constructor <;> omega
            have hlay : layer2 w ((j.val : ℤ) - (p : ℤ) + 1) = fun r => (d r).2 ⟨j.val, by omega⟩ := by
              funext r; dsimp only [layer2, w]
              rw [dif_pos h1]
              exact congr_arg (d r).2 (Fin.ext (by dsimp only; omega))
            dsimp only [invLayer]; rw [hlay]
      shift_eq := fun v d ⟨hdX, _⟩ => by
        funext pos
        dsimp only [shift2]
        apply Prod.ext
        · rfl
        · funext j; dsimp only
          have hsh : (fun q =>
              (if hj : j.val = 0 then (d (q.1 + v.1, q.2 + v.2)).1
               else (Φ.invMap.toFun (fun r => (d (r.1 + v.1, r.2 + v.2)).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d (r.1 + v.1, r.2 + v.2)).2 ⟨j.val, by omega⟩) q).2)) =
              shift2 v (fun q =>
                (if hj : j.val = 0 then (d q).1
                 else (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val - 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val, by omega⟩) q).2)) := by
            funext q
            dsimp only [shift2]
            have h2 := congr_fun (Φ.invMap.shift_eq v (fun r => (d r).2 ⟨j.val, by omega⟩) trivial) q
            apply Prod.ext
            · dsimp only
              split_ifs with hj
              · rfl
              · exact congr_arg Prod.fst (congr_fun (Φ.invMap.shift_eq v (fun r => (d r).2 ⟨j.val - 1, by omega⟩) trivial) q)
            · dsimp only
              exact congr_arg Prod.snd h2
          rw [hsh]
          have hmem : (fun q =>
              (if hj : j.val = 0 then (d q).1
               else (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY := by
            refine ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
            by_cases hj : j.val = 0
            · simpa [hj] using hdX
            · simpa [hj] using (Φ.invMap.mapsTo (fun r => (d r).2 ⟨j.val - 1, by omega⟩) trivial).1
          exact congr_fun (Φ.toMap.shift_eq v _ hmem) pos
      radius := Φ.invMap.radius + Φ.toMap.radius
      local_eq := fun d₁ ⟨hd₁, _⟩ d₂ ⟨hd₂, _⟩ pos h => by
        apply Prod.ext
        · funext i; dsimp only
          have h0 := h 0 0 (by simp; positivity) (by simp; positivity)
          simp only [add_zero] at h0; rw [h0]
        · funext j; dsimp only
          have hmem₁ : (fun q =>
              (if hj : j.val = 0 then (d₁ q).1
               else (Φ.invMap.toFun (fun r => (d₁ r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d₁ r).2 ⟨j.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY := by
            refine ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
            by_cases hj : j.val = 0
            · simpa [hj] using hd₁
            · simpa [hj] using (Φ.invMap.mapsTo (fun r => (d₁ r).2 ⟨j.val - 1, by omega⟩) trivial).1
          have hmem₂ : (fun q =>
              (if hj : j.val = 0 then (d₂ q).1
               else (Φ.invMap.toFun (fun r => (d₂ r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d₂ r).2 ⟨j.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY := by
            refine ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
            by_cases hj : j.val = 0
            · simpa [hj] using hd₂
            · simpa [hj] using (Φ.invMap.mapsTo (fun r => (d₂ r).2 ⟨j.val - 1, by omega⟩) trivial).1
          apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ pos
          intro dx dy hdx hdy
          dsimp only
          apply Prod.ext
          · dsimp only
            split_ifs with hj
            · exact congr_arg Prod.fst (h dx dy
                (le_trans hdx (by exact_mod_cast Nat.le_add_left _ _))
                (le_trans hdy (by exact_mod_cast Nat.le_add_left _ _)))
            · apply congr_arg Prod.fst
              apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
              intro ex ey hex hey
              have hbox := h (dx + ex) (dy + ey)
                (by have := abs_add_le dx ex; push_cast; linarith)
                (by have := abs_add_le dy ey; push_cast; linarith)
              simpa [add_assoc] using congr_arg (fun x => x.2 ⟨j.val - 1, by omega⟩) hbox
          · dsimp only
            apply congr_arg Prod.snd
            apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
            intro ex ey hex hey
            have hbox := h (dx + ex) (dy + ey)
              (by have := abs_add_le dx ex; push_cast; linarith)
              (by have := abs_add_le dy ey; push_cast; linarith)
            simpa [add_assoc] using congr_arg (fun x => x.2 ⟨j.val, by omega⟩) hbox }
  left_inv := fun c ⟨w, hw⟩ => by
    have hc2 : ∀ j : Fin (2 * p), (fun q => (c q).2 j) = layer2 ((layerShiftCA Φ).toCA.toFun w) ((j.val : ℤ) - (p : ℤ)) :=
      fun j => funext fun ⟨x, y⟩ => (hw x y).2 j
    have hinv_c2 : ∀ j : Fin (2 * p),
        Φ.invMap.toFun (fun q => (c q).2 j) =
          fun q => ((invLayer Φ w ((j.val : ℤ) - (p : ℤ)) q).1,
                    (invLayer Φ w ((j.val : ℤ) - (p : ℤ) + 1) q).2) := by
      intro j; rw [hc2 j]; exact invLayer_layerShift Φ w ((j.val : ℤ) - (p : ℤ))
    have hT : ∀ (m : ℕ) (hm : m < 3 * p - 1),
        (fun q =>
          if hk : m < p - 1 then
            Φ.toMap.toFun
              (fun q' =>
                ((Φ.invMap.toFun (fun r => (c r).2 ⟨m + 1, by omega⟩) q').1,
                 (Φ.invMap.toFun (fun r => (c r).2 ⟨m, by omega⟩) q').2)) q
          else
            (c q).1 ⟨m - (p - 1), by omega⟩) =
        layer2 w ((m : ℤ) + 1 - (p : ℤ)) := by
      intro m hm
      funext q
      split_ifs with hk
      · rw [hinv_c2 ⟨m + 1, by omega⟩, hinv_c2 ⟨m, by omega⟩]
        dsimp only
        have hz1 : ((m + 1 : ℕ) : ℤ) - (p : ℤ) = (m : ℤ) + 1 - (p : ℤ) := by push_cast; ring
        have hz2 : (m : ℤ) - (p : ℤ) + 1 = (m : ℤ) + 1 - (p : ℤ) := by ring
        rw [hz1, hz2]
        have hpair : (fun q' => ((invLayer Φ w ((m : ℤ) + 1 - (p : ℤ)) q').1,
                                  (invLayer Φ w ((m : ℤ) + 1 - (p : ℤ)) q').2)) =
            Φ.invMap.toFun (layer2 w ((m : ℤ) + 1 - (p : ℤ))) := rfl
        rw [hpair]
        exact congr_fun (Φ.right_inv (layer2 w ((m : ℤ) + 1 - (p : ℤ))) trivial) q
      · rw [(hw q.1 q.2).1]
        have hz : ((m - (p - 1) : ℕ) : ℤ) = (m : ℤ) + 1 - (p : ℤ) := by omega
        dsimp only [layer2]; rw [hz]
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext <;> funext k <;> dsimp only
    · have hnot : ¬ (k.val + (p - 1) < p - 1) := by omega
      rw [dif_neg hnot]
      exact congr_arg (c (x, y)).1 (Fin.ext (by dsimp only; omega))
    · trans Φ.toMap.toFun (Φ.invMap.toFun (fun r => (c r).2 k)) (x, y)
      · congr 1; funext q
        rw [hinv_c2 k]
        apply Prod.ext
        · dsimp only
          by_cases hk0 : k.val = 0
          · rw [dif_pos hk0, hinv_c2 ⟨0, by omega⟩]; dsimp only; rw [hk0]
          · rw [dif_neg hk0, hT (k.val - 1) (by omega)]
            dsimp only [invLayer]
            have hz : ((k.val - 1 : ℕ) : ℤ) + 1 - (p : ℤ) = (k.val : ℤ) - (p : ℤ) := by omega
            rw [hz]
        · dsimp only
          rw [hT k.val (by omega)]
          dsimp only [invLayer]
          have hz : (k.val : ℤ) + 1 - (p : ℤ) = (k.val : ℤ) - (p : ℤ) + 1 := by ring
          rw [hz]
      · exact congr_fun (Φ.right_inv (fun r => (c r).2 k) trivial) (x, y)
  right_inv := fun d ⟨hdX, _⟩ => by
    have hinv_img : ∀ (m : ℕ) (hm : m < 2 * p),
        Φ.invMap.toFun (fun r =>
          Φ.toMap.toFun (fun q =>
            (if hj : m = 0 then (d q).1
             else (Φ.invMap.toFun (fun r' => (d r').2 ⟨m - 1, by omega⟩) q).1,
             (Φ.invMap.toFun (fun r' => (d r').2 ⟨m, by omega⟩) q).2)) r) =
          fun q =>
            (if hj : m = 0 then (d q).1
             else (Φ.invMap.toFun (fun r' => (d r').2 ⟨m - 1, by omega⟩) q).1,
             (Φ.invMap.toFun (fun r' => (d r').2 ⟨m, by omega⟩) q).2) := by
      intro m hm
      refine Φ.left_inv _ ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
      by_cases hj : m = 0
      · simpa [hj] using hdX
      · simpa [hj] using (Φ.invMap.mapsTo (fun r' => (d r').2 ⟨m - 1, by omega⟩) trivial).1
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext
    · dsimp only
      rw [hinv_img 0 (by omega)]; simp
    · funext k; dsimp only
      by_cases hk : k.val < p - 1
      · rw [dif_pos hk, hinv_img (k.val + 1) (by omega), hinv_img k.val (by omega)]
        dsimp only
        have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
        have hpair : (fun q => ((Φ.invMap.toFun (fun r => (d r).2 k) q).1,
                                (Φ.invMap.toFun (fun r => (d r).2 k) q).2)) =
            Φ.invMap.toFun (fun r => (d r).2 k) := rfl
        rw [hpair]
        exact congr_fun (Φ.right_inv (fun r => (d r).2 k) trivial) (x, y)
      · rw [dif_neg hk]
        exact congr_arg (d (x, y)).2 (Fin.ext (by dsimp only; omega))

end AbstractLayerCA

/-- The 3D reversible cellular automaton `F` of Equation (16):
    `(Fw)_z = Φ(X_z, Y_{z+1})` where `(X_z, Y_z) = Φ⁻¹(w_z)`. -/
noncomputable def counterexampleCA : RevCA3 AlphaT :=
  layerShiftCA PhiConj

/-- Fine-grid slice space of `counterexampleCA`:
    `ℛ_p(F) ≃ X × ℱ_{T^{3p - 1}}` for every `p ≥ 1`. -/
noncomputable def sliceSpace_counterexample_fine (p : ℕ) (hp : 0 < p) :
    Conj2 (SliceSpace p counterexampleCA)
          (ProdShift2 ShiftX (FullShift2 (Fin (3 * p - 1) → AlphaT))) :=
  sliceSpace_layerShift_fine PhiConj defaultSymX defaultSymX const_defaultSymX_mem_Y p hp

/-- Blocking commutes with taking slice spaces:
    `ℛ_r(G^{[a, b, c₀]}) ≃ (ℛ_{r * c₀}(G))^{[a, b]}`. -/
def sliceSpace_block_conj {A : Type*} (a b c₀ r : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (G : RevCA3 A) :
    Conj2 (SliceSpace r (G.block a b c₀ ha hb hc))
          (BlockShift2 a b ha hb (SliceSpace (r * c₀) G)) where
  toMap :=
    { toFun := fun C ⟨X, Y⟩ ⟨i, j⟩ =>
        (fun s : Fin (2 * (r * c₀)) =>
           (C (X, Y)).1 ⟨s.val / c₀, Nat.div_lt_of_lt_mul (by have := s.isLt; linarith)⟩
             (i, j, ⟨s.val % c₀, Nat.mod_lt _ hc⟩),
         fun t : Fin (2 * (r * c₀)) =>
           (C (X, Y)).2 ⟨t.val / c₀, Nat.div_lt_of_lt_mul (by have := t.isLt; linarith)⟩
             (i, j, ⟨t.val % c₀, Nat.mod_lt _ hc⟩))
      mapsTo := fun C ⟨W, hW⟩ => by
        change (block2 a b ha hb).symm _ ∈ SliceSpace (r * c₀) G
        refine ⟨(block3 a b c₀ ha hb hc).symm W, fun x y => ⟨fun s => ?_, fun t => ?_⟩⟩
        · dsimp only [block2, Equiv.coe_fn_symm_mk]
          rw [(hW (x / (a : ℤ)) (y / (b : ℤ))).1]
          dsimp only [block3, Equiv.coe_fn_symm_mk]
          have hdiv : (s.val : ℤ) / (c₀ : ℤ) = ((s.val / c₀ : ℕ) : ℤ) := rfl
          have hmod : ((s.val : ℤ) % (c₀ : ℤ)).toNat = s.val % c₀ := by
            have : (s.val : ℤ) % (c₀ : ℤ) = ((s.val % c₀ : ℕ) : ℤ) := rfl
            rw [this, Int.toNat_natCast]
          rw [hdiv]
          apply congr_arg (W (x / (a : ℤ), y / (b : ℤ), ((s.val / c₀ : ℕ) : ℤ)))
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · apply Fin.ext; dsimp only; exact hmod.symm
        · dsimp only [block2, Equiv.coe_fn_symm_mk]
          rw [(hW (x / (a : ℤ)) (y / (b : ℤ))).2]
          dsimp only [RevCA3.block, CA3.block, block3, Equiv.coe_fn_mk]
          have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
          have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
          have hx : (a : ℤ) * (x / (a : ℤ)) + ↑(x % (a : ℤ)).toNat = x := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt ha0))]; exact Int.mul_ediv_add_emod x a
          have hy : (b : ℤ) * (y / (b : ℤ)) + ↑(y % (b : ℤ)).toNat = y := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt hb0))]; exact Int.mul_ediv_add_emod y b
          have hz : (c₀ : ℤ) * (((t.val / c₀ : ℕ) : ℤ) - (r : ℤ)) + ((t.val % c₀ : ℕ) : ℤ) =
              (t.val : ℤ) - ((r * c₀ : ℕ) : ℤ) := by
            have hdm : c₀ * (t.val / c₀) + t.val % c₀ = t.val := Nat.div_add_mod t.val c₀
            have hdmZ : (c₀ : ℤ) * ((t.val / c₀ : ℕ) : ℤ) + ((t.val % c₀ : ℕ) : ℤ) = (t.val : ℤ) := by
              exact_mod_cast hdm
            push_cast; linarith
          rw [hx, hy, hz]
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun C₁ _ C₂ _ ⟨X, Y⟩ h => by
        have hp : C₁ (X, Y) = C₂ (X, Y) := by simpa using h 0 0 (by simp) (by simp)
        funext ⟨i, j⟩; dsimp only; rw [hp] }
  invMap :=
    { toFun := fun D ⟨X, Y⟩ =>
        (fun u ⟨i, j, k⟩ => (D (X, Y) (i, j)).1 ⟨u.val * c₀ + k.val, by have := u.isLt; have := k.isLt; nlinarith⟩,
         fun v ⟨i, j, k⟩ => (D (X, Y) (i, j)).2 ⟨v.val * c₀ + k.val, by have := v.isLt; have := k.isLt; nlinarith⟩)
      mapsTo := fun D ⟨w, hw⟩ => by
        refine ⟨block3 a b c₀ ha hb hc w, fun X Y => ⟨fun u => ?_, fun v => ?_⟩⟩
        · funext ⟨i, j, k⟩; dsimp only
          have hbl : D (X, Y) (i, j) =
              (block2 a b ha hb).symm D ((a : ℤ) * X + (i.val : ℤ), (b : ℤ) * Y + (j.val : ℤ)) :=
            (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) D) (X, Y)) (i, j)).symm
          rw [hbl, (hw _ _).1]
          dsimp only [block3, Equiv.coe_fn_mk]
          have hz : ((u.val * c₀ + k.val : ℕ) : ℤ) = (c₀ : ℤ) * (u.val : ℤ) + (k.val : ℤ) := by push_cast; ring
          rw [hz]
        · funext ⟨i, j, k⟩; dsimp only
          have hbl : D (X, Y) (i, j) =
              (block2 a b ha hb).symm D ((a : ℤ) * X + (i.val : ℤ), (b : ℤ) * Y + (j.val : ℤ)) :=
            (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) D) (X, Y)) (i, j)).symm
          rw [hbl, (hw _ _).2]
          dsimp only [RevCA3.block, CA3.block]
          rw [Equiv.symm_apply_apply]
          dsimp only [block3, Equiv.coe_fn_mk]
          have hz : ((v.val * c₀ + k.val : ℕ) : ℤ) - ((r * c₀ : ℕ) : ℤ) =
              (c₀ : ℤ) * ((v.val : ℤ) - (r : ℤ)) + (k.val : ℤ) := by push_cast; ring
          rw [hz]
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun D₁ _ D₂ _ ⟨X, Y⟩ h => by
        have hp : D₁ (X, Y) = D₂ (X, Y) := by simpa using h 0 0 (by simp) (by simp)
        dsimp only; rw [hp] }
  left_inv := fun C _ => by
    funext ⟨X, Y⟩
    dsimp only
    apply Prod.ext <;> (funext u ⟨i, j, k⟩; dsimp only)
    · have hdiv : (u.val * c₀ + k.val) / c₀ = u.val := by
        rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmod : (u.val * c₀ + k.val) % c₀ = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hu : ∀ h, (⟨(u.val * c₀ + k.val) / c₀, h⟩ : Fin (2 * r)) = u := fun _ => Fin.ext hdiv
      have hk : ∀ h, (⟨(u.val * c₀ + k.val) % c₀, h⟩ : Fin c₀) = k := fun _ => Fin.ext hmod
      rw [hu, hk]
    · have hdiv : (u.val * c₀ + k.val) / c₀ = u.val := by
        rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmod : (u.val * c₀ + k.val) % c₀ = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hu : ∀ h, (⟨(u.val * c₀ + k.val) / c₀, h⟩ : Fin (2 * r)) = u := fun _ => Fin.ext hdiv
      have hk : ∀ h, (⟨(u.val * c₀ + k.val) % c₀, h⟩ : Fin c₀) = k := fun _ => Fin.ext hmod
      rw [hu, hk]
  right_inv := fun D _ => by
    funext ⟨X, Y⟩ ⟨i, j⟩
    dsimp only
    apply Prod.ext <;> (funext s; dsimp only)
    · have hdm : s.val / c₀ * c₀ + s.val % c₀ = s.val := by
        rw [mul_comm]; exact Nat.div_add_mod s.val c₀
      have hs : ∀ h, (⟨s.val / c₀ * c₀ + s.val % c₀, h⟩ : Fin (2 * (r * c₀))) = s := fun _ => Fin.ext hdm
      rw [hs]
    · have hdm : s.val / c₀ * c₀ + s.val % c₀ = s.val := by
        rw [mul_comm]; exact Nat.div_add_mod s.val c₀
      have hs : ∀ h, (⟨s.val / c₀ * c₀ + s.val % c₀, h⟩ : Fin (2 * (r * c₀))) = s := fun _ => Fin.ext hdm
      rw [hs]

/-- Slice space of any blocked version `counterexampleCA.block a b c₀`:
    `ℛ_r(F^{[a, b, c₀]}) ≃ X^{[a, b]} × ℱ_C` with finite nonempty `C`. -/
noncomputable def sliceSpace_counterexample_block (a b c₀ r : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (hr : 0 < r) :
    Conj2 (SliceSpace r (counterexampleCA.block a b c₀ ha hb hc))
          (ProdShift2 (BlockShift2 a b ha hb ShiftX)
                      (FullShift2 (Fin a × Fin b → Fin (3 * (r * c₀) - 1) → AlphaT))) :=
  let e1 := sliceSpace_block_conj a b c₀ r ha hb hc counterexampleCA
  let e2 := (sliceSpace_counterexample_fine (r * c₀) (Nat.mul_pos hr hc)).block a b ha hb
  let e3 := Conj2.blockProd a b ha hb ShiftX (FullShift2 (Fin (3 * (r * c₀) - 1) → AlphaT))
  (e1.trans e2).trans e3

/-! ### Part 5: Main Theorem (blocked local reversibility is impossible) -/

/-- **Main Theorem (Blocked Local Reversibility)**:
    Under ANY periodic blocking `a × b × c₀` (`a, b, c₀ ≥ 1`), the 3D reversible CA `counterexampleCA`
    cannot be expressed as a finite composition of cell permutations and generalized partial shifts. -/
theorem counterexample_not_locally_reversible_blocked
    (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) :
    ¬ IsCompOfElemLayers (counterexampleCA.block a b c₀ ha hb hc).toCA.toFun := by
  intro hloc
  obtain ⟨r, hr, B, hBfin, hBne, ⟨eFull⟩⟩ :=
    sliceSpace_of_compOfElemLayers (counterexampleCA.block a b c₀ ha hb hc) hloc
  let eBlock := sliceSpace_counterexample_block a b c₀ r ha hb hc hr
  let Ψ := eBlock.symm.trans eFull
  exact no_conj_fullShift a b ha hb (Fin a × Fin b → Fin (3 * (r * c₀) - 1) → AlphaT) B Ψ

/-! ### Part 6: Reduction from arbitrary periodic block permutations and partial shifts -/

/-- Standard periodic block permutation of period `(p₁, p₂, p₃)`. -/
def stdBlockPerm {A : Type*} (p₁ p₂ p₃ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (π : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → A)) :
    Config3 A → Config3 A :=
  fun c => (block3 p₁ p₂ p₃ hp₁ hp₂ hp₃).symm (fun p => π (block3 p₁ p₂ p₃ hp₁ hp₂ hp₃ c p))

/-- Periodic residue-class shift: each residue class `(i, j, k) ∈ Fin p₁ × Fin p₂ × Fin p₃`
    is shifted by `(p₁ * dx, p₂ * dy, p₃ * dz)` (preserving residue classes mod `(p₁, p₂, p₃)`). -/
def gatherShift {A : Type*} (p₁ p₂ p₃ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ) : Config3 A → Config3 A :=
  fun c ⟨x, y, z⟩ =>
    let d := disp (modFin p₁ hp₁ x, modFin p₂ hp₂ y, modFin p₃ hp₃ z)
    c (x + (p₁ : ℤ) * d.1, y + (p₂ : ℤ) * d.2.1, z + (p₃ : ℤ) * d.2.2)

/-- General periodic block permutation: allows arbitrary period `(p₁, p₂, p₃)`, arbitrary grid
    offset `o ∈ ℤ³` (covering shifted Margolus partitions), arbitrary residue-class block offsets
    `disp`, and arbitrary block permutation `π`. -/
def IsPeriodicBlockPerm {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  ∃ (p₁ p₂ p₃ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (o : ℤ × ℤ × ℤ)
    (disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ)
    (π : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → A)),
    f =
      shift3 (-o.1, -o.2.1, -o.2.2) ∘
      gatherShift p₁ p₂ p₃ hp₁ hp₂ hp₃ (fun r => (-(disp r).1, -(disp r).2.1, -(disp r).2.2)) ∘
      stdBlockPerm p₁ p₂ p₃ hp₁ hp₂ hp₃ π ∘
      gatherShift p₁ p₂ p₃ hp₁ hp₂ hp₃ disp ∘
      shift3 o

/-- A general locally reversible layer on `ℤ³`: either a periodic block permutation or a
    generalized partial shift. -/
def IsGeneralLocalLayer {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  IsPeriodicBlockPerm f ∨ IsPartialShift f

/-- A map on `Config3 A` is locally reversible if it is a finite composition of periodic block
    permutations and generalized partial shifts. -/
def IsLocallyReversible {A : Type*} (F : Config3 A → Config3 A) : Prop :=
  ∃ fs : List (Config3 A → Config3 A),
    (∀ f ∈ fs, IsGeneralLocalLayer f) ∧
    fs.foldr (fun f acc => f ∘ acc) id = F

private lemma isCompOfElemLayers_id {A : Type*} : IsCompOfElemLayers (id : Config3 A → Config3 A) :=
  ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩

private lemma isCompOfElemLayers_single {A : Type*} {f : Config3 A → Config3 A} (hf : IsElemLayer f) :
    IsCompOfElemLayers f :=
  ⟨[f], fun g hg => by rw [List.mem_singleton.mp hg]; exact hf, rfl⟩

private lemma isCompOfElemLayers_comp {A : Type*} {f g : Config3 A → Config3 A}
    (hf : IsCompOfElemLayers f) (hg : IsCompOfElemLayers g) :
    IsCompOfElemLayers (f ∘ g) := by
  rcases hf with ⟨fs, hfs, rfl⟩
  rcases hg with ⟨gs, hgs, rfl⟩
  refine ⟨fs ++ gs, fun h hh => ?_, ?_⟩
  · rcases List.mem_append.mp hh with h1 | h2
    · exact hfs h h1
    · exact hgs h h2
  · clear hfs hgs
    induction fs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.foldr_cons]
      funext c; exact congr_arg x (congr_fun ih c)

abbrev blockConj {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (f : Config3 A → Config3 A) :
    Config3 (Fin a × Fin b × Fin c₀ → A) → Config3 (Fin a × Fin b × Fin c₀ → A) :=
  fun C => block3 a b c₀ ha hb hc (f ((block3 a b c₀ ha hb hc).symm C))

private lemma blockConj_comp {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (f g : Config3 A → Config3 A) :
    blockConj a b c₀ ha hb hc (f ∘ g) =
      blockConj a b c₀ ha hb hc f ∘ blockConj a b c₀ ha hb hc g := by
  funext C; simp only [blockConj, Function.comp_apply, Equiv.symm_apply_apply]

/-- Modular translation on `Fin a` by `d : ℤ` is a bijection. -/
private def modAddEquiv (a : ℕ) (ha : 0 < a) (d : ℤ) : Fin a ≃ Fin a where
  toFun i := modFin a ha ((i.val : ℤ) + d)
  invFun i := modFin a ha ((i.val : ℤ) - d)
  left_inv i := by
    dsimp only
    rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
    ext; exact Nat.mod_eq_of_lt i.isLt
  right_inv i := by
    dsimp only
    rw [modFin_add_modFin, sub_add_cancel, modFin_nat]
    ext; exact Nat.mod_eq_of_lt i.isLt

/-- Any generalized partial shift on `A` becomes a composition of a cell permutation and a
    generalized partial shift after any `(a, b, c₀)` blocking. -/
private lemma blockConj_partialShift {A : Type*} (a b c₀ : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    {ι : Type} [Fintype ι] {B : ι → Type} [∀ t, Fintype (B t)]
    (e : A ≃ ∀ t, B t) (v : ι → ℤ × ℤ × ℤ) :
    IsCompOfElemLayers (blockConj a b c₀ ha hb hc (partialShiftCA e v).toCA.toFun) := by
  let Idx := (Fin a × Fin b × Fin c₀) × ι
  let eBlk : (Fin a × Fin b × Fin c₀ → A) ≃ (∀ idx : Idx, B idx.2) :=
    { toFun := fun blk idx => e (blk idx.1) idx.2
      invFun := fun f ijk => e.symm (fun t => f (ijk, t))
      left_inv := fun blk => by funext ijk; simp
      right_inv := fun f => by funext ⟨ijk, t⟩; simp }
  let σ : Idx ≃ Idx :=
    { toFun := fun idx =>
        ((modAddEquiv a ha (v idx.2).1 idx.1.1,
          modAddEquiv b hb (v idx.2).2.1 idx.1.2.1,
          modAddEquiv c₀ hc (v idx.2).2.2 idx.1.2.2), idx.2)
      invFun := fun idx =>
        (((modAddEquiv a ha (v idx.2).1).symm idx.1.1,
          (modAddEquiv b hb (v idx.2).2.1).symm idx.1.2.1,
          (modAddEquiv c₀ hc (v idx.2).2.2).symm idx.1.2.2), idx.2)
      left_inv := fun ⟨⟨i, j, k⟩, t⟩ => by dsimp only; simp
      right_inv := fun ⟨⟨i, j, k⟩, t⟩ => by dsimp only; simp }
  let V : Idx → ℤ × ℤ × ℤ := fun idx =>
    (((idx.1.1.val : ℤ) + (v idx.2).1) / (a : ℤ),
     ((idx.1.2.1.val : ℤ) + (v idx.2).2.1) / (b : ℤ),
     ((idx.1.2.2.val : ℤ) + (v idx.2).2.2) / (c₀ : ℤ))
  let W : Idx → ℤ × ℤ × ℤ := fun idx => V (σ.symm idx)
  let π : (Fin a × Fin b × Fin c₀ → A) ≃ (Fin a × Fin b × Fin c₀ → A) :=
    eBlk.trans
      ({ toFun := fun f idx => f (σ idx)
         invFun := fun f idx => f (σ.symm idx)
         left_inv := fun f => by
           funext ⟨⟨i, j, k⟩, t⟩
           simp only [σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           have hp :
               ((modAddEquiv a ha (v t).1) ((modAddEquiv a ha (v t).1).symm i),
                (modAddEquiv b hb (v t).2.1) ((modAddEquiv b hb (v t).2.1).symm j),
                (modAddEquiv c₀ hc (v t).2.2) ((modAddEquiv c₀ hc (v t).2.2).symm k)) = (i, j, k) := by
             simp only [Equiv.apply_symm_apply]
           let g : Fin a × Fin b × Fin c₀ → B t := fun p => f (p, t)
           exact congr_arg g hp
         right_inv := fun f => by
           funext ⟨⟨i, j, k⟩, t⟩
           simp only [σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           have hp :
               ((modAddEquiv a ha (v t).1).symm ((modAddEquiv a ha (v t).1) i),
                (modAddEquiv b hb (v t).2.1).symm ((modAddEquiv b hb (v t).2.1) j),
                (modAddEquiv c₀ hc (v t).2.2).symm ((modAddEquiv c₀ hc (v t).2.2) k)) = (i, j, k) := by
             simp only [Equiv.symm_apply_apply]
           let g : Fin a × Fin b × Fin c₀ → B t := fun p => f (p, t)
           exact congr_arg g hp } : (∀ idx : Idx, B idx.2) ≃ (∀ idx : Idx, B idx.2))
      |>.trans eBlk.symm
  have hEq : blockConj a b c₀ ha hb hc (partialShiftCA e v).toCA.toFun =
      (cellPermCA π).toCA.toFun ∘ (partialShiftCA eBlk W).toCA.toFun := by
    funext C ⟨X, Y, Z⟩ ⟨i, j, k⟩
    dsimp only [blockConj, Function.comp_apply, cellPermCA, partialShiftCA, π, Equiv.trans_apply,
      Equiv.coe_fn_mk, eBlk, block3, Equiv.coe_fn_symm_mk]
    congr 1; funext t
    simp only [Equiv.apply_symm_apply]
    have hW : W (σ ((i, j, k), t)) = V ((i, j, k), t) := by dsimp only [W]; rw [Equiv.symm_apply_apply]
    rw [hW]
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
    have hX : ((a : ℤ) * X + (i.val : ℤ) + (v t).1) / (a : ℤ) = X + ((i.val : ℤ) + (v t).1) / (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (v t).1 = (a : ℤ) * X + ((i.val : ℤ) + (v t).1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt ha0)]
    have hY : ((b : ℤ) * Y + (j.val : ℤ) + (v t).2.1) / (b : ℤ) = Y + ((j.val : ℤ) + (v t).2.1) / (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (v t).2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (v t).2.1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hb0)]
    have hZ : ((c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2) / (c₀ : ℤ) = Z + ((k.val : ℤ) + (v t).2.2) / (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (v t).2.2) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hc0)]
    have hXm : ((a : ℤ) * X + (i.val : ℤ) + (v t).1) % (a : ℤ) = ((i.val : ℤ) + (v t).1) % (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (v t).1 = (a : ℤ) * X + ((i.val : ℤ) + (v t).1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hYm : ((b : ℤ) * Y + (j.val : ℤ) + (v t).2.1) % (b : ℤ) = ((j.val : ℤ) + (v t).2.1) % (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (v t).2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (v t).2.1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hZm : ((c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2) % (c₀ : ℤ) = ((k.val : ℤ) + (v t).2.2) % (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (v t).2.2) := by ring
      rw [this, Int.mul_add_emod_self_left]
    simp only [V, σ, modAddEquiv, modFin, Equiv.coe_fn_mk]
    apply congr_fun (congr_arg e ?_) t
    rw [hX, hY, hZ]
    apply congr_arg (C _)
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [hXm]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; rw [hYm]
      · apply Fin.ext; dsimp only; rw [hZm]
  rw [hEq]
  exact isCompOfElemLayers_comp
    (isCompOfElemLayers_single (Or.inl ⟨π, rfl⟩))
    (isCompOfElemLayers_single (Or.inr ⟨Idx, inferInstance, fun idx => B idx.2, inferInstance, eBlk, W, rfl⟩))

/-- A uniform shift `shift3 o` is a single-track partial shift, hence becomes elementary layers
    under any `(a, b, c₀)` blocking. -/
private lemma blockConj_shift3 {A : Type} [Fintype A] (a b c₀ : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (o : ℤ × ℤ × ℤ) :
    IsCompOfElemLayers (blockConj a b c₀ ha hb hc (shift3 o : Config3 A → Config3 A)) := by
  let eUnit : A ≃ (Unit → A) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => by funext ⟨⟩; rfl }
  have hshift : (shift3 o : Config3 A → Config3 A) = (partialShiftCA eUnit (fun _ => o)).toCA.toFun := by
    funext c ⟨x, y, z⟩; rfl
  rw [hshift]
  exact blockConj_partialShift a b c₀ ha hb hc eUnit (fun _ => o)

/-- Any `gatherShift` of period `(p₁, p₂, p₃)` becomes `cellPermCA ∘ partialShiftCA` under any
    multiple blocking `(a, b, c₀)` with `p₁ ∣ a`, `p₂ ∣ b`, `p₃ ∣ c₀`. -/
private lemma blockConj_gatherShift {A : Type} [Fintype A]
    (a b c₀ p₁ p₂ p₃ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hd₁ : p₁ ∣ a) (hd₂ : p₂ ∣ b) (hd₃ : p₃ ∣ c₀)
    (disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ) :
    IsCompOfElemLayers (blockConj a b c₀ ha hb hc (gatherShift (A := A) p₁ p₂ p₃ hp₁ hp₂ hp₃ disp)) := by
  rcases hd₁ with ⟨q₁, hq₁⟩
  rcases hd₂ with ⟨q₂, hq₂⟩
  rcases hd₃ with ⟨q₃, hq₃⟩
  have hmod_mul : ∀ {p q : ℕ} (hp : 0 < p) (hq : 0 < p * q) (z d : ℤ),
      modFin p hp ((modFin (p * q) hq (z + (p : ℤ) * d)).val : ℤ) = modFin p hp z := by
    intro p q hp hq z d
    ext; dsimp only [modFin]
    have hne : ((p * q : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hne)]
    have hdvd : (p : ℤ) ∣ ((p * q : ℕ) : ℤ) := ⟨q, by push_cast; rfl⟩
    rw [Int.emod_emod_of_dvd _ hdvd, Int.add_mul_emod_self_left]
  let red : Fin a × Fin b × Fin c₀ → Fin p₁ × Fin p₂ × Fin p₃ := fun ⟨i, j, k⟩ =>
    (modFin p₁ hp₁ (i.val : ℤ), modFin p₂ hp₂ (j.val : ℤ), modFin p₃ hp₃ (k.val : ℤ))
  have hred_shift : ∀ (ijk : Fin a × Fin b × Fin c₀) (s : ℤ),
      let d := disp (red ijk)
      red (modFin a ha ((ijk.1.val : ℤ) + (p₁ : ℤ) * (s * d.1)),
           modFin b hb ((ijk.2.1.val : ℤ) + (p₂ : ℤ) * (s * d.2.1)),
           modFin c₀ hc ((ijk.2.2.val : ℤ) + (p₃ : ℤ) * (s * d.2.2))) = red ijk := by
    intro ⟨i, j, k⟩ s
    dsimp only [red]
    apply Prod.ext
    · subst hq₁; exact hmod_mul hp₁ ha (i.val : ℤ) _
    · apply Prod.ext
      · subst hq₂; exact hmod_mul hp₂ hb (j.val : ℤ) _
      · subst hq₃; exact hmod_mul hp₃ hc (k.val : ℤ) _
  let τ : (Fin a × Fin b × Fin c₀) ≃ (Fin a × Fin b × Fin c₀) :=
    { toFun := fun ijk =>
        let d := disp (red ijk)
        (modFin a ha ((ijk.1.val : ℤ) + (p₁ : ℤ) * d.1),
         modFin b hb ((ijk.2.1.val : ℤ) + (p₂ : ℤ) * d.2.1),
         modFin c₀ hc ((ijk.2.2.val : ℤ) + (p₃ : ℤ) * d.2.2))
      invFun := fun ijk =>
        let d := disp (red ijk)
        (modFin a ha ((ijk.1.val : ℤ) - (p₁ : ℤ) * d.1),
         modFin b hb ((ijk.2.1.val : ℤ) - (p₂ : ℤ) * d.2.1),
         modFin c₀ hc ((ijk.2.2.val : ℤ) - (p₃ : ℤ) * d.2.2))
      left_inv := fun ⟨i, j, k⟩ => by
        have hr : red (modFin a ha ((i.val : ℤ) + (p₁ : ℤ) * (disp (red (i, j, k))).1),
                       modFin b hb ((j.val : ℤ) + (p₂ : ℤ) * (disp (red (i, j, k))).2.1),
                       modFin c₀ hc ((k.val : ℤ) + (p₃ : ℤ) * (disp (red (i, j, k))).2.2)) =
            red (i, j, k) := by
          simpa using hred_shift (i, j, k) 1
        dsimp only; rw [hr]
        apply Prod.ext
        · dsimp only
          rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
          ext; exact Nat.mod_eq_of_lt i.isLt
        · apply Prod.ext
          · dsimp only
            rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
            ext; exact Nat.mod_eq_of_lt j.isLt
          · dsimp only
            rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
            ext; exact Nat.mod_eq_of_lt k.isLt
      right_inv := fun ⟨i, j, k⟩ => by
        have hr : red (modFin a ha ((i.val : ℤ) - (p₁ : ℤ) * (disp (red (i, j, k))).1),
                       modFin b hb ((j.val : ℤ) - (p₂ : ℤ) * (disp (red (i, j, k))).2.1),
                       modFin c₀ hc ((k.val : ℤ) - (p₃ : ℤ) * (disp (red (i, j, k))).2.2)) =
            red (i, j, k) := by
          have := hred_shift (i, j, k) (-1)
          simpa [sub_eq_add_neg] using this
        dsimp only; rw [hr]
        apply Prod.ext
        · dsimp only; rw [modFin_add_modFin, sub_add_cancel, modFin_nat]; ext; exact Nat.mod_eq_of_lt i.isLt
        · apply Prod.ext
          · dsimp only; rw [modFin_add_modFin, sub_add_cancel, modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
          · dsimp only; rw [modFin_add_modFin, sub_add_cancel, modFin_nat]; ext; exact Nat.mod_eq_of_lt k.isLt }
  let V : Fin a × Fin b × Fin c₀ → ℤ × ℤ × ℤ := fun ijk =>
    let d := disp (red ijk)
    (((ijk.1.val : ℤ) + (p₁ : ℤ) * d.1) / (a : ℤ),
     ((ijk.2.1.val : ℤ) + (p₂ : ℤ) * d.2.1) / (b : ℤ),
     ((ijk.2.2.val : ℤ) + (p₃ : ℤ) * d.2.2) / (c₀ : ℤ))
  let W : Fin a × Fin b × Fin c₀ → ℤ × ℤ × ℤ := fun ijk => V (τ.symm ijk)
  let π : (Fin a × Fin b × Fin c₀ → A) ≃ (Fin a × Fin b × Fin c₀ → A) :=
    { toFun := fun f ijk => f (τ ijk)
      invFun := fun f ijk => f (τ.symm ijk)
      left_inv := fun f => by funext ijk; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun f => by funext ijk; dsimp only; rw [Equiv.symm_apply_apply] }
  have hEq : blockConj a b c₀ ha hb hc (gatherShift (A := A) p₁ p₂ p₃ hp₁ hp₂ hp₃ disp) =
      (cellPermCA π).toCA.toFun ∘ (partialShiftCA (Equiv.refl (Fin a × Fin b × Fin c₀ → A)) W).toCA.toFun := by
    funext C ⟨X, Y, Z⟩ ⟨i, j, k⟩
    dsimp only [blockConj, Function.comp_apply, cellPermCA, partialShiftCA, π, Equiv.refl_apply,
      Equiv.refl_symm, Equiv.coe_fn_mk, block3, Equiv.coe_fn_symm_mk, gatherShift]
    have hW : W (τ (i, j, k)) = V (i, j, k) := by dsimp only [W]; rw [Equiv.symm_apply_apply]
    rw [hW]
    have hred_eq :
        (modFin p₁ hp₁ ((a : ℤ) * X + (i.val : ℤ)),
         modFin p₂ hp₂ ((b : ℤ) * Y + (j.val : ℤ)),
         modFin p₃ hp₃ ((c₀ : ℤ) * Z + (k.val : ℤ))) = red (i, j, k) := by
      dsimp only [red]
      apply Prod.ext
      · dsimp only; ext; dsimp only [modFin]
        have ha' : (a : ℤ) = (p₁ : ℤ) * (q₁ : ℤ) := by exact_mod_cast hq₁
        rw [ha', show (p₁ : ℤ) * (q₁ : ℤ) * X + (i.val : ℤ) = (p₁ : ℤ) * ((q₁ : ℤ) * X) + (i.val : ℤ) by ring,
            Int.mul_add_emod_self_left]
      · apply Prod.ext
        · dsimp only; ext; dsimp only [modFin]
          have hb' : (b : ℤ) = (p₂ : ℤ) * (q₂ : ℤ) := by exact_mod_cast hq₂
          rw [hb', show (p₂ : ℤ) * (q₂ : ℤ) * Y + (j.val : ℤ) = (p₂ : ℤ) * ((q₂ : ℤ) * Y) + (j.val : ℤ) by ring,
              Int.mul_add_emod_self_left]
        · dsimp only; ext; dsimp only [modFin]
          have hc' : (c₀ : ℤ) = (p₃ : ℤ) * (q₃ : ℤ) := by exact_mod_cast hq₃
          rw [hc', show (p₃ : ℤ) * (q₃ : ℤ) * Z + (k.val : ℤ) = (p₃ : ℤ) * ((q₃ : ℤ) * Z) + (k.val : ℤ) by ring,
              Int.mul_add_emod_self_left]
    rw [hred_eq]
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
    set d := disp (red (i, j, k))
    have hX : ((a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1) / (a : ℤ) = X + ((i.val : ℤ) + (p₁ : ℤ) * d.1) / (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1 = (a : ℤ) * X + ((i.val : ℤ) + (p₁ : ℤ) * d.1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt ha0)]
    have hY : ((b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1) / (b : ℤ) = Y + ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) / (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hb0)]
    have hZ : ((c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2) / (c₀ : ℤ) = Z + ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) / (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hc0)]
    have hXm : ((a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1) % (a : ℤ) = ((i.val : ℤ) + (p₁ : ℤ) * d.1) % (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1 = (a : ℤ) * X + ((i.val : ℤ) + (p₁ : ℤ) * d.1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hYm : ((b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1) % (b : ℤ) = ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) % (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hZm : ((c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2) % (c₀ : ℤ) = ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) % (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) := by ring
      rw [this, Int.mul_add_emod_self_left]
    simp only [V, τ, modFin, Equiv.coe_fn_mk]
    rw [hX, hY, hZ]
    apply congr_arg (C _)
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [hXm]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; rw [hYm]
      · apply Fin.ext; dsimp only; rw [hZm]
  rw [hEq]
  exact isCompOfElemLayers_comp
    (isCompOfElemLayers_single (Or.inl ⟨π, rfl⟩))
    (isCompOfElemLayers_single (Or.inr
      ⟨Fin a × Fin b × Fin c₀, inferInstance, fun _ => A, inferInstance,
       Equiv.refl _, W, rfl⟩))

/-- Any `stdBlockPerm` of period `(p₁, p₂, p₃)` becomes a single cell permutation under any
    multiple blocking `(a, b, c₀)` with `p₁ ∣ a`, `p₂ ∣ b`, `p₃ ∣ c₀`. -/
private lemma blockConj_stdBlockPerm {A : Type*}
    (a b c₀ p₁ p₂ p₃ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hd₁ : p₁ ∣ a) (hd₂ : p₂ ∣ b) (hd₃ : p₃ ∣ c₀)
    (π : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → A)) :
    IsCellPerm (blockConj a b c₀ ha hb hc (stdBlockPerm p₁ p₂ p₃ hp₁ hp₂ hp₃ π)) := by
  rcases hd₁ with ⟨q₁, hq₁⟩
  rcases hd₂ with ⟨q₂, hq₂⟩
  rcases hd₃ with ⟨q₃, hq₃⟩
  have hq₁pos : 0 < q₁ := by nlinarith
  have hq₂pos : 0 < q₂ := by nlinarith
  have hq₃pos : 0 < q₃ := by nlinarith
  let splitFin : ∀ {m p q : ℕ}, 0 < p → m = p * q → (Fin m ≃ Fin q × Fin p) := by
    intro m p q hp hm
    refine
      { toFun := fun i => (⟨i.val / p, Nat.div_lt_of_lt_mul (by rw [← hm]; exact i.isLt)⟩,
                           ⟨i.val % p, Nat.mod_lt _ hp⟩)
        invFun := fun ⟨u, r⟩ => ⟨p * u.val + r.val, by
          have := u.isLt; have := r.isLt; rw [hm]; nlinarith⟩
        left_inv := fun i => by ext; dsimp only; exact Nat.div_add_mod i.val p
        right_inv := fun ⟨u, r⟩ => by
          apply Prod.ext <;> ext <;> dsimp only
          · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt r.isLt, add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
  let s₁ := splitFin hp₁ hq₁
  let s₂ := splitFin hp₂ hq₂
  let s₃ := splitFin hp₃ hq₃
  let eSub : (Fin a × Fin b × Fin c₀ → A) ≃
      ((Fin q₁ × Fin q₂ × Fin q₃) → (Fin p₁ × Fin p₂ × Fin p₃ → A)) :=
    { toFun := fun blk ⟨u, v, w⟩ ⟨r₁, r₂, r₃⟩ =>
        blk (s₁.symm (u, r₁), s₂.symm (v, r₂), s₃.symm (w, r₃))
      invFun := fun g ⟨i, j, k⟩ =>
        g ((s₁ i).1, (s₂ j).1, (s₃ k).1) ((s₁ i).2, (s₂ j).2, (s₃ k).2)
      left_inv := fun blk => by funext ⟨i, j, k⟩; dsimp only; simp
      right_inv := fun g => by funext ⟨u, v, w⟩ ⟨r₁, r₂, r₃⟩; dsimp only; simp }
  let bigPerm : (Fin a × Fin b × Fin c₀ → A) ≃ (Fin a × Fin b × Fin c₀ → A) :=
    eSub.trans (Equiv.arrowCongr (Equiv.refl _) π) |>.trans eSub.symm
  refine ⟨bigPerm, ?_⟩
  funext C ⟨X, Y, Z⟩ ⟨i, j, k⟩
  simp only [blockConj, stdBlockPerm, cellPermCA, bigPerm, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.refl_symm, eSub, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  change π (fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
      ((block3 a b c₀ ha hb hc).symm C)
        ((p₁ : ℤ) * (((a : ℤ) * X + (i.val : ℤ)) / (p₁ : ℤ)) + (ijk.1.val : ℤ),
         (p₂ : ℤ) * (((b : ℤ) * Y + (j.val : ℤ)) / (p₂ : ℤ)) + (ijk.2.1.val : ℤ),
         (p₃ : ℤ) * (((c₀ : ℤ) * Z + (k.val : ℤ)) / (p₃ : ℤ)) + (ijk.2.2.val : ℤ)))
      (⟨(((a : ℤ) * X + (i.val : ℤ)) % (p₁ : ℤ)).toNat, by
          have hp0 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁
          have := Int.emod_nonneg ((a : ℤ) * X + (i.val : ℤ)) (ne_of_gt hp0)
          have := Int.emod_lt_of_pos ((a : ℤ) * X + (i.val : ℤ)) hp0; omega⟩,
       ⟨(((b : ℤ) * Y + (j.val : ℤ)) % (p₂ : ℤ)).toNat, by
          have hp0 : (0 : ℤ) < p₂ := by exact_mod_cast hp₂
          have := Int.emod_nonneg ((b : ℤ) * Y + (j.val : ℤ)) (ne_of_gt hp0)
          have := Int.emod_lt_of_pos ((b : ℤ) * Y + (j.val : ℤ)) hp0; omega⟩,
       ⟨(((c₀ : ℤ) * Z + (k.val : ℤ)) % (p₃ : ℤ)).toNat, by
          have hp0 : (0 : ℤ) < p₃ := by exact_mod_cast hp₃
          have := Int.emod_nonneg ((c₀ : ℤ) * Z + (k.val : ℤ)) (ne_of_gt hp0)
          have := Int.emod_lt_of_pos ((c₀ : ℤ) * Z + (k.val : ℤ)) hp0; omega⟩) =
    π (fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
        C (X, Y, Z) (s₁.symm ((s₁ i).1, ijk.1), s₂.symm ((s₂ j).1, ijk.2.1), s₃.symm ((s₃ k).1, ijk.2.2)))
      ((s₁ i).2, (s₂ j).2, (s₃ k).2)
  have h1 : ∀ {m p q : ℕ} (hm : 0 < m) (hp : 0 < p) (hmq : m = p * q) (X : ℤ) (i : Fin m),
      ((m : ℤ) * X + (i.val : ℤ)) / (p : ℤ) = (q : ℤ) * X + ((i.val / p : ℕ) : ℤ) ∧
      (((m : ℤ) * X + (i.val : ℤ)) % (p : ℤ)).toNat = i.val % p := by
    intro m p q hm hp hmq X i
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
    have hmZ : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hmq
    have hrew : (m : ℤ) * X + (i.val : ℤ) = (p : ℤ) * ((q : ℤ) * X) + (i.val : ℤ) := by
      rw [hmZ]; ring
    constructor
    · rw [hrew, Int.mul_add_ediv_left _ _ (ne_of_gt hp0)]; rfl
    · rw [hrew, Int.mul_add_emod_self_left]
      have : (i.val : ℤ) % (p : ℤ) = ((i.val % p : ℕ) : ℤ) := rfl
      rw [this, Int.toNat_natCast]
  have ⟨hxD, hxM⟩ := h1 ha hp₁ hq₁ X i
  have ⟨hyD, hyM⟩ := h1 hb hp₂ hq₂ Y j
  have ⟨hzD, hzM⟩ := h1 hc hp₃ hq₃ Z k
  rw [hxD, hyD, hzD]
  have hsubEq :
      (fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
        ((block3 a b c₀ ha hb hc).symm C)
          ((p₁ : ℤ) * ((q₁ : ℤ) * X + ((i.val / p₁ : ℕ) : ℤ)) + (ijk.1.val : ℤ),
           (p₂ : ℤ) * ((q₂ : ℤ) * Y + ((j.val / p₂ : ℕ) : ℤ)) + (ijk.2.1.val : ℤ),
           (p₃ : ℤ) * ((q₃ : ℤ) * Z + ((k.val / p₃ : ℕ) : ℤ)) + (ijk.2.2.val : ℤ))) =
      fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
        C (X, Y, Z) (s₁.symm ((s₁ i).1, ijk.1), s₂.symm ((s₂ j).1, ijk.2.1), s₃.symm ((s₃ k).1, ijk.2.2)) := by
    funext ⟨r₁, r₂, r₃⟩
    have hstep : ∀ {m p q : ℕ} (hm : 0 < m) (hp : 0 < p) (hmq : m = p * q) (X : ℤ)
        (i : Fin m) (r : Fin p),
        (p : ℤ) * ((q : ℤ) * X + ((i.val / p : ℕ) : ℤ)) + (r.val : ℤ) =
          (m : ℤ) * X + ((p * (i.val / p) + r.val : ℕ) : ℤ) := by
      intro m p q hm hp hmq X i r
      have hmZ : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hmq
      rw [hmZ]; push_cast; ring
    rw [hstep ha hp₁ hq₁ X i r₁, hstep hb hp₂ hq₂ Y j r₂, hstep hc hp₃ hq₃ Z k r₃]
    have hlt : ∀ {m p q : ℕ} (hp : 0 < p) (hmq : m = p * q) (i : Fin m) (r : Fin p),
        p * (i.val / p) + r.val < m := by
      intro m p q hp hmq i r
      have hdiv : i.val / p < q := Nat.div_lt_of_lt_mul (by rw [← hmq]; exact i.isLt)
      have := r.isLt; nlinarith
    let f₁ : Fin a := ⟨p₁ * (i.val / p₁) + r₁.val, hlt hp₁ hq₁ i r₁⟩
    let f₂ : Fin b := ⟨p₂ * (j.val / p₂) + r₂.val, hlt hp₂ hq₂ j r₂⟩
    let f₃ : Fin c₀ := ⟨p₃ * (k.val / p₃) + r₃.val, hlt hp₃ hq₃ k r₃⟩
    change ((block3 a b c₀ ha hb hc).symm C)
      ((a : ℤ) * X + (f₁.val : ℤ), (b : ℤ) * Y + (f₂.val : ℤ), (c₀ : ℤ) * Z + (f₃.val : ℤ)) = _
    have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block3 a b c₀ ha hb hc) C) (X, Y, Z)) (f₁, f₂, f₃)
    exact hbl
  rw [hsubEq]
  apply congr_arg (π _)
  apply Prod.ext
  · apply Fin.ext; simp only [s₁, splitFin, Equiv.coe_fn_mk]; exact hxM
  · apply Prod.ext
    · apply Fin.ext; simp only [s₂, splitFin, Equiv.coe_fn_mk]; exact hyM
    · apply Fin.ext; simp only [s₃, splitFin, Equiv.coe_fn_mk]; exact hzM

/-- Any finite composition of periodic block permutations and generalized partial shifts on
    `Config3 A` (for a finite alphabet `A`) becomes a finite composition of cell permutations and
    generalized partial shifts after blocking by a common multiple of the block-permutation periods. -/
theorem isLocallyReversible_implies_blocked_elem {A : Type} [Fintype A]
    {F : Config3 A → Config3 A} (hF : IsLocallyReversible F) :
    ∃ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
      IsCompOfElemLayers (blockConj a b c₀ ha hb hc F) := by
  rcases hF with ⟨fs, hfs, hcomp⟩
  have hex : ∀ ls : List (Config3 A → Config3 A),
      (∀ f ∈ ls, IsGeneralLocalLayer f) →
      ∃ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
        ∀ a' b' c' : ℕ, 0 < a' → 0 < b' → 0 < c' → a ∣ a' → b ∣ b' → c₀ ∣ c' →
          ∀ ha' hb' hc',
            IsCompOfElemLayers (blockConj a' b' c' ha' hb' hc' (ls.foldr (fun f acc => f ∘ acc) id)) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      refine ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, Nat.one_pos, fun a' b' c' _ _ _ _ _ _ ha' hb' hc' => ?_⟩
      have hid : blockConj a' b' c' ha' hb' hc' (id : Config3 A → Config3 A) = id := by
        funext C; exact Equiv.apply_symm_apply (block3 a' b' c' ha' hb' hc') C
      rw [List.foldr_nil, hid]
      exact isCompOfElemLayers_id
    | cons f rest ih =>
      intro hmem
      have hf := hmem f List.mem_cons_self
      have hrest := fun g hg => hmem g (List.mem_cons_of_mem f hg)
      rcases ih hrest with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hih⟩
      rcases hf with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, o, disp, π, rfl⟩ | ⟨ι, hι, B, hB, e, v, rfl⟩
      · refine ⟨a₁ * p₁, b₁ * p₂, c₁ * p₃, Nat.mul_pos ha₁ hp₁, Nat.mul_pos hb₁ hp₂, Nat.mul_pos hc₁ hp₃,
          fun a' b' c' ha' hb' hc' hda hdb hdc _ _ _ => ?_⟩
        have hda₁ : a₁ ∣ a' := dvd_trans (dvd_mul_right a₁ p₁) hda
        have hdb₁ : b₁ ∣ b' := dvd_trans (dvd_mul_right b₁ p₂) hdb
        have hdc₁ : c₁ ∣ c' := dvd_trans (dvd_mul_right c₁ p₃) hdc
        have hdp₁ : p₁ ∣ a' := dvd_trans (dvd_mul_left p₁ a₁) hda
        have hdp₂ : p₂ ∣ b' := dvd_trans (dvd_mul_left p₂ b₁) hdb
        have hdp₃ : p₃ ∣ c' := dvd_trans (dvd_mul_left p₃ c₁) hdc
        rw [List.foldr_cons, blockConj_comp]
        refine isCompOfElemLayers_comp ?_ (hih a' b' c' ha' hb' hc' hda₁ hdb₁ hdc₁ ha' hb' hc')
        rw [blockConj_comp, blockConj_comp, blockConj_comp, blockConj_comp]
        exact isCompOfElemLayers_comp (blockConj_shift3 a' b' c' ha' hb' hc' _)
          (isCompOfElemLayers_comp (blockConj_gatherShift a' b' c' p₁ p₂ p₃ ha' hb' hc' hp₁ hp₂ hp₃ hdp₁ hdp₂ hdp₃ _)
            (isCompOfElemLayers_comp
              (isCompOfElemLayers_single (Or.inl (blockConj_stdBlockPerm a' b' c' p₁ p₂ p₃ ha' hb' hc' hp₁ hp₂ hp₃ hdp₁ hdp₂ hdp₃ π)))
              (isCompOfElemLayers_comp (blockConj_gatherShift a' b' c' p₁ p₂ p₃ ha' hb' hc' hp₁ hp₂ hp₃ hdp₁ hdp₂ hdp₃ disp)
                (blockConj_shift3 a' b' c' ha' hb' hc' o))))
      · refine ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, fun a' b' c' ha' hb' hc' hda hdb hdc _ _ _ => ?_⟩
        rw [List.foldr_cons, blockConj_comp]
        exact isCompOfElemLayers_comp
          (blockConj_partialShift a' b' c' ha' hb' hc' e v)
          (hih a' b' c' ha' hb' hc' hda hdb hdc ha' hb' hc')
  rcases hex fs hfs with ⟨a, b, c₀, ha, hb, hc, hblk⟩
  refine ⟨a, b, c₀, ha, hb, hc, ?_⟩
  rw [← hcomp]
  exact hblk a b c₀ ha hb hc dvd_rfl dvd_rfl dvd_rfl ha hb hc

/-- **Main Theorem (General Local Reversibility on `ℤ³`)**:
    `counterexampleCA` cannot be written as a finite composition of arbitrary periodic block
    permutations (with arbitrary periods, arbitrary Margolus offsets, and arbitrary residue-class
    tiling offsets) and generalized partial shifts. -/
theorem counterexample_not_locally_reversible :
    ¬ IsLocallyReversible counterexampleCA.toCA.toFun := by
  intro hloc
  rcases isLocallyReversible_implies_blocked_elem hloc with ⟨a, b, c₀, ha, hb, hc, hElem⟩
  exact counterexample_not_locally_reversible_blocked a b c₀ ha hb hc hElem

/-- **Summary Theorem (Negative Answer to Toffoli–Margolus 1990 Conjecture 8.1 / Kari 2018 Problem 3)**:
    There exists a finite nonempty alphabet `A` and a 3D reversible cellular automaton `F : RevCA3 A`
    which is NOT locally reversible:
    1. Under ANY periodic blocking `a × b × c₀` (`a, b, c₀ ≥ 1`), `F^{[a, b, c₀]}` cannot be written
       as a finite composition of cell permutations and generalized partial shifts.
    2. On `ℤ³`, `F` cannot be written as a finite composition of arbitrary periodic block permutations
       and generalized partial shifts. -/
theorem exists_non_locally_reversible_3D_CA :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (F : RevCA3 A),
      (∀ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
        ¬ IsCompOfElemLayers (F.block a b c₀ ha hb hc).toCA.toFun) ∧
      ¬ IsLocallyReversible F.toCA.toFun :=
  ⟨AlphaT, inferInstance, inferInstance, counterexampleCA,
   counterexample_not_locally_reversible_blocked,
   counterexample_not_locally_reversible⟩

end RevCA
