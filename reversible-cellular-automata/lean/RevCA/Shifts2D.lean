module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic

@[expose] public section

namespace RevCA

/-! ## General 2D symbolic dynamics: shifts, sliding-block maps, conjugacies, and blocking -/

abbrev Config2 (A : Type*) := (ℤ × ℤ) → A

def shift2 {A : Type*} (v : ℤ × ℤ) (c : Config2 A) : Config2 A :=
  fun p => c (p.1 + v.1, p.2 + v.2)

@[simp] lemma shift2_apply {A : Type*} (v p : ℤ × ℤ) (c : Config2 A) :
    shift2 v c p = c (p.1 + v.1, p.2 + v.2) := rfl

lemma shift2_zero {A : Type*} (c : Config2 A) : shift2 (0, 0) c = c := by
  ext ⟨x, y⟩; simp [shift2]

lemma shift2_add {A : Type*} (v w : ℤ × ℤ) (c : Config2 A) :
    shift2 v (shift2 w c) = shift2 (v.1 + w.1, v.2 + w.2) c := by
  ext ⟨x, y⟩; simp [shift2, add_assoc]

def ShiftInv2 {A : Type*} (S : Set (Config2 A)) : Prop :=
  ∀ v c, c ∈ S → shift2 v c ∈ S

def FullShift2 (A : Type*) : Set (Config2 A) := Set.univ

lemma shiftInv2_full (A : Type*) : ShiftInv2 (FullShift2 A) := fun _ _ _ => trivial

def ProdShift2 {A B : Type*} (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) :
    Set (Config2 (A × B)) :=
  { c | (fun p => (c p).1) ∈ S₁ ∧ (fun p => (c p).2) ∈ S₂ }

lemma shiftInv2_prod {A B : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)}
    (h₁ : ShiftInv2 S₁) (h₂ : ShiftInv2 S₂) : ShiftInv2 (ProdShift2 S₁ S₂) := by
  intro v c ⟨hc₁, hc₂⟩
  exact ⟨h₁ v _ hc₁, h₂ v _ hc₂⟩

def AgreeOnBox2 {A : Type*} (r : ℕ) (p : ℤ × ℤ) (c₁ c₂ : Config2 A) : Prop :=
  ∀ dx dy : ℤ, |dx| ≤ r → |dy| ≤ r → c₁ (p.1 + dx, p.2 + dy) = c₂ (p.1 + dx, p.2 + dy)

lemma agreeOnBox2_mono {A : Type*} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {p : ℤ × ℤ} {c₁ c₂ : Config2 A}
    (ha : AgreeOnBox2 r₂ p c₁ c₂) : AgreeOnBox2 r₁ p c₁ c₂ :=
  fun dx dy hdx hdy => ha dx dy (le_trans hdx (by exact_mod_cast h)) (le_trans hdy (by exact_mod_cast h))

/-- A 2D sliding-block map (local and shift-equivariant) from `S₁` to `S₂`. -/
structure SlidingMap2 {A B : Type*} (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) where
  toFun : Config2 A → Config2 B
  mapsTo : ∀ c ∈ S₁, toFun c ∈ S₂
  shift_eq : ∀ v c, c ∈ S₁ → toFun (shift2 v c) = shift2 v (toFun c)
  radius : ℕ
  local_eq : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₁, ∀ p, AgreeOnBox2 radius p c₁ c₂ → toFun c₁ p = toFun c₂ p

/-- A 2D topological conjugacy (invertible sliding-block map with sliding-block inverse). -/
structure Conj2 {A B : Type*} (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) where
  toMap : SlidingMap2 S₁ S₂
  invMap : SlidingMap2 S₂ S₁
  left_inv : ∀ c ∈ S₁, invMap.toFun (toMap.toFun c) = c
  right_inv : ∀ c ∈ S₂, toMap.toFun (invMap.toFun c) = c

namespace SlidingMap2

def id (S : Set (Config2 A)) : SlidingMap2 S S where
  toFun c := c
  mapsTo _ hc := hc
  shift_eq _ _ _ := rfl
  radius := 0
  local_eq c₁ _ c₂ _ p h := by
    have := h 0 0 (by simp) (by simp)
    simpa using this

def comp {A B C : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} {S₃ : Set (Config2 C)}
    (g : SlidingMap2 S₂ S₃) (f : SlidingMap2 S₁ S₂) : SlidingMap2 S₁ S₃ where
  toFun c := g.toFun (f.toFun c)
  mapsTo c hc := g.mapsTo _ (f.mapsTo c hc)
  shift_eq v c hc := by rw [f.shift_eq v c hc, g.shift_eq v _ (f.mapsTo c hc)]
  radius := f.radius + g.radius
  local_eq c₁ hc₁ c₂ hc₂ p h := by
    apply g.local_eq _ (f.mapsTo c₁ hc₁) _ (f.mapsTo c₂ hc₂) p
    intro dx dy hdx hdy
    apply f.local_eq c₁ hc₁ c₂ hc₂ (p.1 + dx, p.2 + dy)
    intro ex ey hex hey
    have h1 := h (dx + ex) (dy + ey)
      (by have := abs_add_le dx ex; push_cast; linarith)
      (by have := abs_add_le dy ey; push_cast; linarith)
    simpa [add_assoc] using h1

def prod {A₁ A₂ B₁ B₂ : Type*}
    {S₁ : Set (Config2 A₁)} {S₂ : Set (Config2 A₂)}
    {T₁ : Set (Config2 B₁)} {T₂ : Set (Config2 B₂)}
    (f : SlidingMap2 S₁ S₂) (g : SlidingMap2 T₁ T₂) :
    SlidingMap2 (ProdShift2 S₁ T₁) (ProdShift2 S₂ T₂) where
  toFun := fun c p => (f.toFun (fun q => (c q).1) p, g.toFun (fun q => (c q).2) p)
  mapsTo := fun c ⟨h₁, h₂⟩ => ⟨f.mapsTo _ h₁, g.mapsTo _ h₂⟩
  shift_eq := fun v c ⟨h₁, h₂⟩ => by
    ext p
    · exact congr_fun (f.shift_eq v _ h₁) p
    · exact congr_fun (g.shift_eq v _ h₂) p
  radius := max f.radius g.radius
  local_eq := fun c₁ ⟨h₁, k₁⟩ c₂ ⟨h₂, k₂⟩ p h => by
    apply Prod.ext
    · apply f.local_eq _ h₁ _ h₂ p
      intro dx dy hdx hdy
      exact congr_arg Prod.fst (h dx dy
        (le_trans hdx (by exact_mod_cast le_max_left f.radius g.radius))
        (le_trans hdy (by exact_mod_cast le_max_left f.radius g.radius)))
    · apply g.local_eq _ k₁ _ k₂ p
      intro dx dy hdx hdy
      exact congr_arg Prod.snd (h dx dy
        (le_trans hdx (by exact_mod_cast le_max_right f.radius g.radius))
        (le_trans hdy (by exact_mod_cast le_max_right f.radius g.radius)))

end SlidingMap2

namespace Conj2

def refl {A : Type*} (S : Set (Config2 A)) : Conj2 S S where
  toMap := SlidingMap2.id S
  invMap := SlidingMap2.id S
  left_inv _ _ := rfl
  right_inv _ _ := rfl

def symm {A B : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)}
    (e : Conj2 S₁ S₂) : Conj2 S₂ S₁ where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {A B C : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} {S₃ : Set (Config2 C)}
    (e₁ : Conj2 S₁ S₂) (e₂ : Conj2 S₂ S₃) : Conj2 S₁ S₃ where
  toMap := e₂.toMap.comp e₁.toMap
  invMap := e₁.invMap.comp e₂.invMap
  left_inv c hc := by
    simp only [SlidingMap2.comp]
    rw [e₂.left_inv _ (e₁.toMap.mapsTo c hc), e₁.left_inv c hc]
  right_inv c hc := by
    simp only [SlidingMap2.comp]
    rw [e₁.right_inv _ (e₂.invMap.mapsTo c hc), e₂.right_inv c hc]

def prod {A₁ A₂ B₁ B₂ : Type*}
    {S₁ : Set (Config2 A₁)} {S₂ : Set (Config2 A₂)}
    {T₁ : Set (Config2 B₁)} {T₂ : Set (Config2 B₂)}
    (e₁ : Conj2 S₁ S₂) (e₂ : Conj2 T₁ T₂) :
    Conj2 (ProdShift2 S₁ T₁) (ProdShift2 S₂ T₂) where
  toMap := e₁.toMap.prod e₂.toMap
  invMap := e₁.invMap.prod e₂.invMap
  left_inv := fun c ⟨h₁, h₂⟩ => by
    ext p
    · exact congr_fun (e₁.left_inv _ h₁) p
    · exact congr_fun (e₂.left_inv _ h₂) p
  right_inv := fun c ⟨h₁, h₂⟩ => by
    ext p
    · exact congr_fun (e₁.right_inv _ h₁) p
    · exact congr_fun (e₂.right_inv _ h₂) p

def ofEquiv {A B : Type*} (e : A ≃ B) : Conj2 (FullShift2 A) (FullShift2 B) where
  toMap :=
    { toFun := fun c p => e (c p)
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun c₁ _ c₂ _ p h => by
        have := h 0 0 (by simp) (by simp)
        simp at this; rw [this] }
  invMap :=
    { toFun := fun c p => e.symm (c p)
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun c₁ _ c₂ _ p h => by
        have := h 0 0 (by simp) (by simp)
        simp at this; rw [this] }
  left_inv c _ := by ext p; simp
  right_inv c _ := by ext p; simp

def prodFull (A B : Type*) :
    Conj2 (ProdShift2 (FullShift2 A) (FullShift2 B)) (FullShift2 (A × B)) where
  toMap :=
    { toFun := fun c => c
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun _ _ _ _ p h => by simpa using h 0 0 (by simp) (by simp) }
  invMap :=
    { toFun := fun c => c
      mapsTo := fun _ _ => ⟨trivial, trivial⟩
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun _ _ _ _ p h => by simpa using h 0 0 (by simp) (by simp) }
  left_inv _ _ := rfl
  right_inv _ _ := rfl

end Conj2

/-! ### 2D spatial blocking `X^{[a, b]}` -/

lemma ediv_mul_add_fin {a : ℕ} (ha : 0 < a) (x : ℤ) (i : Fin a) :
    ((a : ℤ) * x + (i : ℤ)) / (a : ℤ) = x := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  rw [Int.mul_add_ediv_left x (i : ℤ) (ne_of_gt ha0), Int.ediv_eq_zero_of_lt hi0 hi1, add_zero]

lemma emod_mul_add_fin {a : ℕ} (ha : 0 < a) (x : ℤ) (i : Fin a) :
    ((a : ℤ) * x + (i : ℤ)) % (a : ℤ) = (i : ℤ) := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hi0 hi1]

def block2 {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Config2 A ≃ Config2 (Fin a × Fin b → A) where
  toFun c p ij := c ((a : ℤ) * p.1 + (ij.1 : ℤ), (b : ℤ) * p.2 + (ij.2 : ℤ))
  invFun C q :=
    C (q.1 / (a : ℤ), q.2 / (b : ℤ))
      (⟨(q.1 % (a : ℤ)).toNat, by
          have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
          have h1 := Int.emod_nonneg q.1 (ne_of_gt ha0)
          have h2 := Int.emod_lt_of_pos q.1 ha0
          omega⟩,
       ⟨(q.2 % (b : ℤ)).toNat, by
          have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
          have h1 := Int.emod_nonneg q.2 (ne_of_gt hb0)
          have h2 := Int.emod_lt_of_pos q.2 hb0
          omega⟩)
  left_inv c := by
    ext ⟨u, v⟩
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hu1 := Int.emod_nonneg u (ne_of_gt ha0)
    have hv1 := Int.emod_nonneg v (ne_of_gt hb0)
    have hdu : (a : ℤ) * (u / (a : ℤ)) + ↑(u % (a : ℤ)).toNat = u := by
      rw [Int.toNat_of_nonneg hu1]; exact Int.mul_ediv_add_emod u a
    have hdv : (b : ℤ) * (v / (b : ℤ)) + ↑(v % (b : ℤ)).toNat = v := by
      rw [Int.toNat_of_nonneg hv1]; exact Int.mul_ediv_add_emod v b
    dsimp only
    rw [hdu, hdv]
  right_inv C := by
    ext ⟨x, y⟩ ⟨i, j⟩
    dsimp only
    rw [ediv_mul_add_fin ha x i, ediv_mul_add_fin hb y j]
    congr 1
    apply Prod.ext
    · apply Fin.ext; simp [emod_mul_add_fin ha x i]
    · apply Fin.ext; simp [emod_mul_add_fin hb y j]

lemma block2_shift {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℤ × ℤ) (c : Config2 A) :
    block2 a b ha hb (shift2 ((a : ℤ) * v.1, (b : ℤ) * v.2) c) = shift2 v (block2 a b ha hb c) := by
  ext ⟨x, y⟩ ⟨i, j⟩
  simp only [block2, Equiv.coe_fn_mk, shift2_apply]
  congr 1; apply Prod.ext <;> ring

lemma block2_symm_shift {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℤ × ℤ)
    (C : Config2 (Fin a × Fin b → A)) :
    (block2 a b ha hb).symm (shift2 v C) =
      shift2 ((a : ℤ) * v.1, (b : ℤ) * v.2) ((block2 a b ha hb).symm C) := by
  apply (block2 a b ha hb).injective
  rw [Equiv.apply_symm_apply, block2_shift, Equiv.apply_symm_apply]

def BlockShift2 {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (S : Set (Config2 A)) :
    Set (Config2 (Fin a × Fin b → A)) :=
  { C | (block2 a b ha hb).symm C ∈ S }

lemma blockShift2_full {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    BlockShift2 a b ha hb (FullShift2 A) = FullShift2 (Fin a × Fin b → A) := rfl

lemma ediv_diff_bound {a r : ℕ} (ha : 0 < a) (x dx : ℤ) (i : Fin a) (hdx : |dx| ≤ r) :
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
  · have hlo : -((r + 1 : ℕ) : ℤ) * (a : ℤ) ≤ (i : ℤ) + dx := by
      push_cast
      nlinarith
    have := Int.ediv_le_ediv ha0 hlo
    rwa [Int.mul_ediv_cancel _ (ne_of_gt ha0)] at this
  · have hhi : (i : ℤ) + dx < ((r + 1 : ℕ) : ℤ) * (a : ℤ) + (a : ℤ) := by
      push_cast
      nlinarith
    have : ((i : ℤ) + dx) / (a : ℤ) < ((r + 1 : ℕ) : ℤ) + 1 := by
      rw [Int.ediv_lt_iff_lt_mul ha0]
      linarith
    omega

def SlidingMap2.block {A B : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} (f : SlidingMap2 S₁ S₂) :
    SlidingMap2 (BlockShift2 a b ha hb S₁) (BlockShift2 a b ha hb S₂) where
  toFun C := block2 a b ha hb (f.toFun ((block2 a b ha hb).symm C))
  mapsTo C hC := by
    change (block2 a b ha hb).symm (block2 a b ha hb (f.toFun ((block2 a b ha hb).symm C))) ∈ S₂
    rw [Equiv.symm_apply_apply]
    exact f.mapsTo _ hC
  shift_eq v C hC := by
    rw [block2_symm_shift, f.shift_eq _ _ hC, block2_shift]
  radius := f.radius + 1
  local_eq C₁ hC₁ C₂ hC₂ p h := by
    ext ⟨i, j⟩
    simp only [block2, Equiv.coe_fn_mk]
    apply f.local_eq _ hC₁ _ hC₂ ((a : ℤ) * p.1 + i, (b : ℤ) * p.2 + j)
    intro dx dy hdx hdy
    have hqx := ediv_diff_bound ha p.1 dx i hdx
    have hqy := ediv_diff_bound hb p.2 dy j hdy
    have hC := h (((a : ℤ) * p.1 + i + dx) / a - p.1) (((b : ℤ) * p.2 + j + dy) / b - p.2) hqx hqy
    have hp1 : p.1 + (((a : ℤ) * p.1 + i + dx) / a - p.1) = ((a : ℤ) * p.1 + i + dx) / a := by ring
    have hp2 : p.2 + (((b : ℤ) * p.2 + j + dy) / b - p.2) = ((b : ℤ) * p.2 + j + dy) / b := by ring
    rw [hp1, hp2] at hC
    exact congr_fun hC _

def Conj2.block {A B : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} (e : Conj2 S₁ S₂) :
    Conj2 (BlockShift2 a b ha hb S₁) (BlockShift2 a b ha hb S₂) where
  toMap := e.toMap.block a b ha hb
  invMap := e.invMap.block a b ha hb
  left_inv C hC := by
    simp only [SlidingMap2.block]
    rw [Equiv.symm_apply_apply, e.left_inv _ hC, Equiv.apply_symm_apply]
  right_inv C hC := by
    simp only [SlidingMap2.block]
    rw [Equiv.symm_apply_apply, e.right_inv _ hC, Equiv.apply_symm_apply]

def Conj2.blockProd {A B : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) :
    Conj2 (BlockShift2 a b ha hb (ProdShift2 S₁ S₂))
          (ProdShift2 (BlockShift2 a b ha hb S₁) (BlockShift2 a b ha hb S₂)) where
  toMap :=
    { toFun := fun C p => (fun ij => (C p ij).1, fun ij => (C p ij).2)
      mapsTo := fun C ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun C₁ _ C₂ _ p h => by
        have h0 := h 0 0 (by simp) (by simp)
        simp at h0; simp [h0] }
  invMap :=
    { toFun := fun C p ij => ((C p).1 ij, (C p).2 ij)
      mapsTo := fun C ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun C₁ _ C₂ _ p h => by
        have h0 := h 0 0 (by simp) (by simp)
        simp at h0; simp [h0] }
  left_inv := fun C _ => by ext p ij <;> rfl
  right_inv := fun C _ => by ext p <;> rfl

end RevCA
