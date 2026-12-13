module

public import RevCA.Positivity
public import RevCA.Shifts2D

@[expose] public section

namespace RevCA
open Quat

/-! ## Section 3: The 2D subshifts `X`, `Y` and explicit conjugacy `Φ : X × Y ≃ ℱ_T` -/

lemma exists_MMax :
    ∃ M : ℕ, 0 < M ∧ ∀ s t p q : Fin 4, MMat s t p q ≤ M := by
  let S : Finset ℕ := Finset.univ.image (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    MMat x.1 x.2.1 x.2.2.1 x.2.2.2)
  refine ⟨S.sup id + 1, Nat.succ_pos _, fun s t p q => ?_⟩
  have hmem : MMat s t p q ∈ S :=
    Finset.mem_image.mpr ⟨(s, t, p, q), Finset.mem_univ _, rfl⟩
  have hle : MMat s t p q ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

noncomputable def MMax : ℕ := exists_MMax.choose

lemma MMax_pos : 0 < MMax := exists_MMax.choose_spec.1

lemma MMat_le_MMax (s t p q : Fin 4) : MMat s t p q ≤ MMax :=
  exists_MMax.choose_spec.2 s t p q

/-- Safe projection `ℕ → Fin n` using a fallback `0` when out of bounds. -/
def mkFin (k n : ℕ) (hn : 0 < n) : Fin n :=
  if h : k < n then ⟨k, h⟩ else ⟨0, hn⟩

lemma mkFin_of_lt {k n : ℕ} {hn : 0 < n} (h : k < n) : mkFin k n hn = ⟨k, h⟩ := by
  simp [mkFin, h]

lemma mkFin_val_self {n : ℕ} (x : Fin n) (hn : 0 < n) : mkFin x.val n hn = x := by
  rw [mkFin_of_lt x.isLt]

/-- Symbol alphabet of `X` and `Y`: `(label, state, parallel edge index)`. -/
abbrev SymX := Fin 4 × Fin 4 × Fin MMax

/-- Default symbol `(0, 0, 0)` used in exterior boundary conditions. -/
noncomputable def defaultSymX : SymX := (0, 0, ⟨0, MMax_pos⟩)

/-- The 2D subshift of finite type `X`. -/
def ShiftX : Set (Config2 SymX) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < MMat (c (x, y)).1 (c (x + 1, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

/-- The 2D subshift of finite type `Y` (horizontal reflection of `X`). -/
def ShiftY : Set (Config2 SymX) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < MMat (c (x + 1, y)).1 (c (x, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

lemma shiftInv2_X : ShiftInv2 ShiftX := by
  intro v c hc x y
  have := hc (x + v.1) (y + v.2)
  have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
  have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
  simpa [shift2, hx, hy] using this

lemma shiftInv2_Y : ShiftInv2 ShiftY := by
  intro v c hc x y
  have := hc (x + v.1) (y + v.2)
  have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
  have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
  simpa [shift2, hx, hy] using this

lemma const_defaultSymX_mem_X : (fun _ : ℤ × ℤ => defaultSymX) ∈ ShiftX := by
  intro x y; simpa [defaultSymX] using MMat_pos 0 0 0 0

lemma const_defaultSymX_mem_Y : (fun _ : ℤ × ℤ => defaultSymX) ∈ ShiftY := by
  intro x y; simpa [defaultSymX] using MMat_pos 0 0 0 0

/-- Full-shift alphabet `T = {(p, l, t) : p ∈ Fin 4 × Fin 4, l < o_p, t < r_p}`. -/
abbrev AlphaT := Σ p : Fin 4 × Fin 4, Fin (outDeg p) × Fin (inDeg p)

noncomputable instance : Nonempty AlphaT :=
  ⟨⟨(0, 0), ⟨0, outDeg_pos (0, 0)⟩, ⟨0, inDeg_pos (0, 0)⟩⟩⟩

/-! ### Abstract four-stage conjugacy builder (prevents unfolding concrete matrices) -/

section AbstractConjugacy

variable
  (M N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ)
  (U : (Fin 4 × Fin 4) → (Fin 4 × Fin 4) → ℕ)
  (V : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (Fin 4 × Fin 4) → (Fin 4 × Fin 4) → ℕ)
  (o rDeg : Fin 4 × Fin 4 → ℕ)
  (BMax : ℕ)
  (hMpos : ∀ s t p q, 0 < M s t p q)
  (hMle : ∀ s t p q, M s t p q ≤ BMax)
  (hNpos : ∀ s t p q, 0 < N s t p q)
  (hUpos : ∀ p q, 0 < U p q)
  (hVpos : ∀ s t u v p q, 0 < V s t u v p q)
  (hoPos : ∀ p, 0 < o p)
  (hrPos : ∀ p, 0 < rDeg p)
  (e1 : ∀ s t u v (p p' : Fin 4 × Fin 4),
    Fin (M s t p.1 p'.1) × Fin (M v u p.2 p'.2) ≃
      Σ q : Fin 4 × Fin 4, Fin (V s t u v p q) × Fin (U q p'))
  (e2 : ∀ s t u v (q q' : Fin 4 × Fin 4),
    (Σ p : Fin 4 × Fin 4, Fin (U q p) × Fin (V s t u v p q')) ≃
      Fin (N s u q.1 q'.1) × Fin (N v t q.2 q'.2))
  (e3 : ∀ (p q : Fin 4 × Fin 4),
    (Σ su : Fin 4 × Fin 4, Fin (N su.1 su.2 p.1 q.1) × Fin (N su.2 su.1 p.2 q.2)) ≃
      Fin (o p) × Fin (rDeg q))

@[ext]
structure ACell1 where
  s : Fin 4
  u : Fin 4
  p : Fin 4 × Fin 4
  q : Fin 4 × Fin 4
  l : ℕ
  r : ℕ

@[ext]
structure ACell2 where
  s : Fin 4
  u : Fin 4
  q : Fin 4 × Fin 4
  a : ℕ
  b : ℕ

@[ext]
structure ACell3 where
  P : Fin 4 × Fin 4
  outE : ℕ
  inE : ℕ

def aShiftX : Set (Config2 (Fin 4 × Fin 4 × Fin BMax)) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < M (c (x, y)).1 (c (x + 1, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

def aShiftY : Set (Config2 (Fin 4 × Fin 4 × Fin BMax)) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < M (c (x + 1, y)).1 (c (x, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

def aSpace1 : Set (Config2 ACell1) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).l < V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
        (c (x, y)).p (c (x, y)).q ∧
      (c (x, y)).r < U (c (x, y)).q (c (x, y + 1)).p }

def aSpace2 : Set (Config2 ACell2) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).a < N (c (x, y)).s (c (x, y)).u (c (x, y - 1)).q.1 (c (x, y)).q.1 ∧
      (c (x, y)).b < N (c (x + 1, y)).u (c (x + 1, y)).s (c (x, y - 1)).q.2 (c (x, y)).q.2 }

def aSpace3 : Set (Config2 ACell3) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).outE < o (c (x, y - 1)).P ∧
      (c (x, y)).inE < rDeg (c (x, y)).P }

def aStage1FwdLocal
    (c00 c10 c01 : (Fin 4 × Fin 4 × Fin BMax) × (Fin 4 × Fin 4 × Fin BMax)) : ACell1 :=
  let s := c00.1.1; let t := c10.1.1
  let u := c00.2.1; let v := c10.2.1
  let p := (c00.1.2.1, c00.2.2.1)
  let p' := (c01.1.2.1, c01.2.2.1)
  let n := mkFin c00.1.2.2.val (M s t p.1 p'.1) (hMpos s t p.1 p'.1)
  let m := mkFin c00.2.2.2.val (M v u p.2 p'.2) (hMpos v u p.2 p'.2)
  let res := e1 s t u v p p' (n, m)
  ⟨s, u, p, res.1, res.2.1.val, res.2.2.val⟩

def aStage1InvLocal (c00 c10 c01 : ACell1) :
    (Fin 4 × Fin 4 × Fin BMax) × (Fin 4 × Fin 4 × Fin BMax) :=
  let s := c00.s; let t := c10.s
  let u := c00.u; let v := c10.u
  let p := c00.p; let p' := c01.p
  let q := c00.q
  let l := mkFin c00.l (V s t u v p q) (hVpos s t u v p q)
  let r := mkFin c00.r (U q p') (hUpos q p')
  let res := (e1 s t u v p p').symm ⟨q, l, r⟩
  ((s, p.1, Fin.castLE (hMle s t p.1 p'.1) res.1),
   (u, p.2, Fin.castLE (hMle v u p.2 p'.2) res.2))

def aConj1 : Conj2 (ProdShift2 (aShiftX M BMax) (aShiftY M BMax)) (aSpace1 U V) where
  toMap :=
    { toFun := fun c pos => aStage1FwdLocal M U V BMax hMpos e1 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2)) (c (pos.1, pos.2 + 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage1FwdLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hx, hy]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h01 := h 0 1 (by simp) (by norm_num)
        simp only [add_zero] at h00 h10 h01
        dsimp only
        rw [h00, h10, h01] }
  invMap :=
    { toFun := fun c pos => aStage1InvLocal M U V BMax hMle hUpos hVpos e1 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2)) (c (pos.1, pos.2 + 1))
      mapsTo := fun c _ => by
        constructor <;> intro x y <;> dsimp only [aStage1InvLocal] <;>
          simp only [Fin.val_castLE] <;> exact Fin.isLt _
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hx, hy]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h01 := h 0 1 (by simp) (by norm_num)
        simp only [add_zero] at h00 h10 h01
        dsimp only
        rw [h00, h10, h01] }
  left_inv := fun c ⟨hcX, hcY⟩ => by
    funext ⟨x, y⟩
    dsimp only
    have hn : (c (x, y)).1.2.2.val < M (c (x, y)).1.1 (c (x + 1, y)).1.1 (c (x, y)).1.2.1 (c (x, y + 1)).1.2.1 :=
      hcX x y
    have hm : (c (x, y)).2.2.2.val < M (c (x + 1, y)).2.1 (c (x, y)).2.1 (c (x, y)).2.2.1 (c (x, y + 1)).2.2.1 :=
      hcY x y
    dsimp only [aStage1InvLocal, aStage1FwdLocal]
    simp only [mkFin_of_lt hn, mkFin_of_lt hm, mkFin_val_self, Prod.mk.eta, Sigma.eta,
      Equiv.symm_apply_apply]
    ext <;> simp
  right_inv := fun c hc => by
    funext ⟨x, y⟩
    dsimp only
    have hl : (c (x, y)).l < V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
        (c (x, y)).p (c (x, y)).q := (hc x y).1
    have hr : (c (x, y)).r < U (c (x, y)).q (c (x, y + 1)).p := (hc x y).2
    dsimp only [aStage1FwdLocal, aStage1InvLocal]
    have haux :
        ∀ (s t u v : Fin 4) (p p' q : Fin 4 × Fin 4) (l r : ℕ)
          (hl' : l < V s t u v p q) (hr' : r < U q p'),
          let d := (e1 s t u v p p').symm
            ⟨q, mkFin l (V s t u v p q) (hVpos s t u v p q), mkFin r (U q p') (hUpos q p')⟩
          let w := e1 s t u v (p.1, p.2) (p'.1, p'.2)
            (mkFin (Fin.castLE (hMle s t p.1 p'.1) d.1).val (M s t p.1 p'.1) (hMpos s t p.1 p'.1),
             mkFin (Fin.castLE (hMle v u p.2 p'.2) d.2).val (M v u p.2 p'.2) (hMpos v u p.2 p'.2))
          ({ s := s, u := u, p := (p.1, p.2), q := w.1, l := w.2.1.val, r := w.2.2.val } : ACell1) =
            { s := s, u := u, p := p, q := q, l := l, r := r } := by
      intro s t u v ⟨p1, p2⟩ ⟨p1', p2'⟩ q l r hl' hr'
      dsimp only
      set w := e1 s t u v (p1, p2) (p1', p2')
        (mkFin (Fin.castLE (hMle s t p1 p1')
            ((e1 s t u v (p1, p2) (p1', p2')).symm
              ⟨q, mkFin l (V s t u v (p1, p2) q) (hVpos s t u v (p1, p2) q),
                  mkFin r (U q (p1', p2')) (hUpos q (p1', p2'))⟩).1).val
            (M s t p1 p1') (hMpos s t p1 p1'),
         mkFin (Fin.castLE (hMle v u p2 p2')
            ((e1 s t u v (p1, p2) (p1', p2')).symm
              ⟨q, mkFin l (V s t u v (p1, p2) q) (hVpos s t u v (p1, p2) q),
                  mkFin r (U q (p1', p2')) (hUpos q (p1', p2'))⟩).2).val
            (M v u p2 p2') (hMpos v u p2 p2'))
      have hw : w = ⟨q, ⟨l, hl'⟩, ⟨r, hr'⟩⟩ := by
        dsimp only [w]
        simp only [Fin.val_castLE, mkFin_val_self, Prod.mk.eta, mkFin_of_lt hl', mkFin_of_lt hr',
          Equiv.apply_symm_apply]
      rw [hw]
    exact haux (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
      (c (x, y)).p (c (x, y + 1)).p (c (x, y)).q (c (x, y)).l (c (x, y)).r hl hr

def aStage2FwdLocal (c00 c10 c0m : ACell1) : ACell2 :=
  let s := c00.s; let t := c10.s
  let u := c00.u; let v := c10.u
  let qPrev := c0m.q; let p := c00.p; let q := c00.q
  let rPrev := mkFin c0m.r (U qPrev p) (hUpos qPrev p)
  let lHere := mkFin c00.l (V s t u v p q) (hVpos s t u v p q)
  let res := e2 s t u v qPrev q ⟨p, rPrev, lHere⟩
  ⟨s, u, q, res.1.val, res.2.val⟩

def aStage2DecodeLocal (c00 c10 c0m : ACell2) :=
  let s := c00.s; let t := c10.s
  let u := c00.u; let v := c10.u
  let qPrev := c0m.q; let q := c00.q
  let a := mkFin c00.a (N s u qPrev.1 q.1) (hNpos s u qPrev.1 q.1)
  let b := mkFin c00.b (N v t qPrev.2 q.2) (hNpos v t qPrev.2 q.2)
  (e2 s t u v qPrev q).symm (a, b)

def aStage2InvLocal (c00 c10 c0m c01 c11 : ACell2) : ACell1 :=
  let d0 := aStage2DecodeLocal N U V hNpos e2 c00 c10 c0m
  let d1 := aStage2DecodeLocal N U V hNpos e2 c01 c11 c00
  ⟨c00.s, c00.u, d0.1, c00.q, d0.2.2.val, d1.2.1.val⟩

def aConj2 : Conj2 (aSpace1 U V) (aSpace2 N) where
  toMap :=
    { toFun := fun c pos => aStage2FwdLocal N U V hUpos hVpos e2 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2)) (c (pos.1, pos.2 - 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage2FwdLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hx, hym]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h10 h0m
        dsimp only
        rw [h00, h10, h0m] }
  invMap :=
    { toFun := fun c pos => aStage2InvLocal N U V hNpos e2 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2))
        (c (pos.1, pos.2 - 1)) (c (pos.1, pos.2 + 1)) (c (pos.1 + 1, pos.2 + 1))
      mapsTo := fun c _ x y => by
        have hsub : y + 1 - 1 = y := by ring
        dsimp only [aStage2InvLocal]
        rw [hsub]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        have hy1 : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hx, hym, hy1]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        have h01 := h 0 1 (by simp) (by norm_num)
        have h11 := h 1 1 (by norm_num) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h10 h0m h01 h11
        dsimp only
        rw [h00, h10, h0m, h01, h11] }
  left_inv := fun c hc => by
    have hdec : ∀ x y : ℤ,
        let d := aStage2DecodeLocal N U V hNpos e2
          (aStage2FwdLocal N U V hUpos hVpos e2 (c (x, y)) (c (x + 1, y)) (c (x, y - 1)))
          (aStage2FwdLocal N U V hUpos hVpos e2 (c (x + 1, y)) (c (x + 1 + 1, y)) (c (x + 1, y - 1)))
          (aStage2FwdLocal N U V hUpos hVpos e2 (c (x, y - 1)) (c (x + 1, y - 1)) (c (x, y - 1 - 1)))
        d.1 = (c (x, y)).p ∧ d.2.1.val = (c (x, y - 1)).r ∧ d.2.2.val = (c (x, y)).l := by
      intro x y
      have hl : (c (x, y)).l < V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
          (c (x, y)).p (c (x, y)).q := (hc x y).1
      have hr : (c (x, y - 1)).r < U (c (x, y - 1)).q (c (x, y)).p := by
        simpa [sub_add_cancel] using (hc x (y - 1)).2
      dsimp only [aStage2DecodeLocal, aStage2FwdLocal]
      set d := (e2 (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
          (c (x, y - 1)).q (c (x, y)).q).symm
          (mkFin (e2 (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
              (c (x, y - 1)).q (c (x, y)).q
              ⟨(c (x, y)).p,
                mkFin (c (x, y - 1)).r (U (c (x, y - 1)).q (c (x, y)).p) (hUpos _ _),
                mkFin (c (x, y)).l (V _ _ _ _ _ _) (hVpos _ _ _ _ _ _)⟩).1.val
              (N _ _ _ _) (hNpos _ _ _ _),
           mkFin (e2 (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
              (c (x, y - 1)).q (c (x, y)).q
              ⟨(c (x, y)).p,
                mkFin (c (x, y - 1)).r (U (c (x, y - 1)).q (c (x, y)).p) (hUpos _ _),
                mkFin (c (x, y)).l (V _ _ _ _ _ _) (hVpos _ _ _ _ _ _)⟩).2.val
              (N _ _ _ _) (hNpos _ _ _ _))
      have hd : d = ⟨(c (x, y)).p, ⟨(c (x, y - 1)).r, hr⟩, ⟨(c (x, y)).l, hl⟩⟩ := by
        dsimp only [d]
        simp only [mkFin_of_lt hr, mkFin_of_lt hl, mkFin_val_self, Prod.mk.eta,
          Equiv.symm_apply_apply]
      rw [hd]
      exact ⟨rfl, rfl, rfl⟩
    funext ⟨x, y⟩
    dsimp only
    have h0 := hdec x y
    have h1 := hdec x (y + 1)
    have hsub : y + 1 - 1 = y := by ring
    dsimp only at h0 h1
    rw [hsub] at h1 ⊢
    dsimp only [aStage2InvLocal]
    apply ACell1.ext
    · rfl
    · rfl
    · exact h0.1
    · rfl
    · exact h0.2.2
    · exact h1.2.1
  right_inv := fun c hc => by
    funext ⟨x, y⟩
    dsimp only
    simp only [sub_add_cancel]
    have ha : (c (x, y)).a < N (c (x, y)).s (c (x, y)).u (c (x, y - 1)).q.1 (c (x, y)).q.1 := (hc x y).1
    have hb : (c (x, y)).b < N (c (x + 1, y)).u (c (x + 1, y)).s (c (x, y - 1)).q.2 (c (x, y)).q.2 := (hc x y).2
    dsimp only [aStage2FwdLocal, aStage2InvLocal]
    generalize hd : aStage2DecodeLocal N U V hNpos e2 (c (x, y)) (c (x + 1, y)) (c (x, y - 1)) = d
    rcases d with ⟨p0, r0, l0⟩
    have harg : (⟨p0,
        mkFin r0.val (U (c (x, y - 1)).q p0) (hUpos (c (x, y - 1)).q p0),
        mkFin l0.val (V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u p0 (c (x, y)).q)
          (hVpos _ _ _ _ _ _)⟩ :
        Σ p, Fin (U (c (x, y - 1)).q p) ×
          Fin (V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u p (c (x, y)).q)) =
        ⟨p0, r0, l0⟩ := by
      simp only [mkFin_val_self]
    rw [harg, ← hd]
    dsimp only [aStage2DecodeLocal]
    simp only [mkFin_of_lt ha, mkFin_of_lt hb, Equiv.apply_symm_apply]

def aStage3FwdLocal (c00 cm0 c0m cmm : ACell2) : ACell3 :=
  let P := (c00.q.1, cm0.q.2)
  let PPrev := (c0m.q.1, cmm.q.2)
  let s := c00.s; let u := c00.u
  let a := mkFin c00.a (N s u PPrev.1 P.1) (hNpos s u PPrev.1 P.1)
  let b := mkFin cm0.b (N u s PPrev.2 P.2) (hNpos u s PPrev.2 P.2)
  let res := e3 PPrev P ⟨(s, u), a, b⟩
  ⟨P, res.1.val, res.2.val⟩

def aStage3DecodeLocal (c00 c0m : ACell3) :=
  let PPrev := c0m.P; let P := c00.P
  let oE := mkFin c00.outE (o PPrev) (hoPos PPrev)
  let iE := mkFin c00.inE (rDeg P) (hrPos P)
  (e3 PPrev P).symm (oE, iE)

def aStage3InvLocal (c00 c0m c10 c1m : ACell3) : ACell2 :=
  let d0 := aStage3DecodeLocal N o rDeg hoPos hrPos e3 c00 c0m
  let d1 := aStage3DecodeLocal N o rDeg hoPos hrPos e3 c10 c1m
  ⟨d0.1.1, d0.1.2, (c00.P.1, c10.P.2), d0.2.1.val, d1.2.2.val⟩

def aConj3 : Conj2 (aSpace2 N) (aSpace3 o rDeg) where
  toMap :=
    { toFun := fun c pos => aStage3FwdLocal N o rDeg hNpos e3
        (c (pos.1, pos.2)) (c (pos.1 - 1, pos.2)) (c (pos.1, pos.2 - 1)) (c (pos.1 - 1, pos.2 - 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage3FwdLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hxm : x - 1 + v.1 = x + v.1 - 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hxm, hym]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have hm0 := h (-1) 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        have hmm := h (-1) (-1) (by norm_num) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 hm0 h0m hmm
        dsimp only
        rw [h00, hm0, h0m, hmm] }
  invMap :=
    { toFun := fun c pos => aStage3InvLocal N o rDeg hoPos hrPos e3
        (c (pos.1, pos.2)) (c (pos.1, pos.2 - 1)) (c (pos.1 + 1, pos.2)) (c (pos.1 + 1, pos.2 - 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage3InvLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx1 : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hx1, hym]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        have h1m := h 1 (-1) (by norm_num) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h10 h0m h1m
        dsimp only
        rw [h00, h10, h0m, h1m] }
  left_inv := fun c hc => by
    have hdec : ∀ x y : ℤ,
        aStage3DecodeLocal N o rDeg hoPos hrPos e3
          (aStage3FwdLocal N o rDeg hNpos e3 (c (x, y)) (c (x - 1, y)) (c (x, y - 1)) (c (x - 1, y - 1)))
          (aStage3FwdLocal N o rDeg hNpos e3 (c (x, y - 1)) (c (x - 1, y - 1)) (c (x, y - 1 - 1)) (c (x - 1, y - 1 - 1))) =
          ⟨((c (x, y)).s, (c (x, y)).u),
           ⟨(c (x, y)).a, (hc x y).1⟩,
           ⟨(c (x - 1, y)).b, by
             dsimp only [aStage3FwdLocal]
             simpa [sub_add_cancel] using (hc (x - 1) y).2⟩⟩ := by
      intro x y
      have ha := (hc x y).1
      have hb : (c (x - 1, y)).b <
          N (c (x, y)).u (c (x, y)).s (c (x - 1, y - 1)).q.2 (c (x - 1, y)).q.2 := by
        simpa [sub_add_cancel] using (hc (x - 1) y).2
      dsimp only [aStage3DecodeLocal, aStage3FwdLocal]
      simp only [mkFin_of_lt ha, mkFin_of_lt hb, mkFin_val_self, Prod.mk.eta,
        Equiv.symm_apply_apply]
    funext ⟨x, y⟩
    dsimp only [aStage3InvLocal]
    have h0 := hdec x y
    have h1 := hdec (x + 1) y
    simp only [add_sub_cancel_right] at h1 ⊢
    rw [h0, h1]
    dsimp only [aStage3FwdLocal]
  right_inv := fun c hc => by
    funext ⟨x, y⟩
    dsimp only
    simp only [sub_add_cancel]
    have ho : (c (x, y)).outE < o (c (x, y - 1)).P := (hc x y).1
    have hi : (c (x, y)).inE < rDeg (c (x, y)).P := (hc x y).2
    dsimp only [aStage3FwdLocal, aStage3InvLocal]
    generalize hd : aStage3DecodeLocal N o rDeg hoPos hrPos e3 (c (x, y)) (c (x, y - 1)) = d
    rcases d with ⟨⟨s0, u0⟩, a0, b0⟩
    have haux :
        ∀ (PPrev P : Fin 4 × Fin 4) (s0 u0 : Fin 4)
          (a0 : Fin (N s0 u0 PPrev.1 P.1)) (b0 : Fin (N u0 s0 PPrev.2 P.2))
          (outE inE : ℕ),
          (e3 PPrev P).symm (mkFin outE (o PPrev) (hoPos PPrev), mkFin inE (rDeg P) (hrPos P)) =
            ⟨(s0, u0), a0, b0⟩ →
          outE < o PPrev → inE < rDeg P →
          let w := e3 (PPrev.1, PPrev.2) (P.1, P.2)
            ⟨(s0, u0),
             mkFin a0.val (N s0 u0 PPrev.1 P.1) (hNpos s0 u0 PPrev.1 P.1),
             mkFin b0.val (N u0 s0 PPrev.2 P.2) (hNpos u0 s0 PPrev.2 P.2)⟩
          ({ P := (P.1, P.2), outE := w.1.val, inE := w.2.val } : ACell3) =
            { P := P, outE := outE, inE := inE } := by
      intro ⟨pp1, pp2⟩ ⟨p1, p2⟩ s0 u0 a0 b0 outE inE hEq ho' hi'
      dsimp only
      simp only [mkFin_val_self]
      rw [← hEq, mkFin_of_lt ho', mkFin_of_lt hi', Equiv.apply_symm_apply]
    exact haux (c (x, y - 1)).P (c (x, y)).P s0 u0 a0 b0 (c (x, y)).outE (c (x, y)).inE hd ho hi

def aStage4FwdLocal (c00 c01 : ACell3) :
    Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p) :=
  ⟨c00.P, mkFin c01.outE (o c00.P) (hoPos c00.P), mkFin c00.inE (rDeg c00.P) (hrPos c00.P)⟩

def aStage4InvLocal (w00 w0m : Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p)) : ACell3 :=
  ⟨w00.1, w0m.2.1.val, w00.2.2.val⟩

def aConj4 :
    Conj2 (aSpace3 o rDeg) (FullShift2 (Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p))) where
  toMap :=
    { toFun := fun c pos => aStage4FwdLocal o rDeg hoPos hrPos (c (pos.1, pos.2)) (c (pos.1, pos.2 + 1))
      mapsTo := fun _ _ => trivial
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hy]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h01 := h 0 1 (by simp) (by norm_num)
        simp only [add_zero] at h00 h01
        dsimp only
        rw [h00, h01] }
  invMap :=
    { toFun := fun w pos => aStage4InvLocal o rDeg (w (pos.1, pos.2)) (w (pos.1, pos.2 - 1))
      mapsTo := fun w _ x y => by
        dsimp only [aStage4InvLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v w _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hym]
      radius := 1
      local_eq := fun w₁ _ w₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h0m
        dsimp only
        rw [h00, h0m] }
  left_inv := fun c hc => by
    funext ⟨x, y⟩
    have ho : (c (x, y)).outE < o (c (x, y - 1)).P := (hc x y).1
    have hi : (c (x, y)).inE < rDeg (c (x, y)).P := (hc x y).2
    have hsub : y - 1 + 1 = y := by ring
    dsimp only [aStage4InvLocal, aStage4FwdLocal]
    rw [hsub, mkFin_of_lt ho, mkFin_of_lt hi]
  right_inv := fun w _ => by
    funext ⟨x, y⟩
    have hsub : y + 1 - 1 = y := by ring
    dsimp only [aStage4FwdLocal, aStage4InvLocal]
    rw [hsub, mkFin_val_self, mkFin_val_self]

def buildPhiConj :
    Conj2 (ProdShift2 (aShiftX M BMax) (aShiftY M BMax))
          (FullShift2 (Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p))) :=
  ((aConj1 M U V BMax hMpos hMle hUpos hVpos e1).trans
    (aConj2 N U V hNpos hUpos hVpos e2)).trans
      ((aConj3 N o rDeg hNpos hoPos hrPos e3).trans (aConj4 o rDeg hoPos hrPos))

end AbstractConjugacy

/-! ### Instantiation on the concrete positive integer matrices of Section 2 -/

noncomputable def step1Equiv (s t u v : Fin 4) (p p' : Fin 4 × Fin 4) :
    Fin (MMat s t p.1 p'.1) × Fin (MMat v u p.2 p'.2) ≃
      Σ q : Fin 4 × Fin 4, Fin (VMat s t u v p q) × Fin (UMat q p') :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    have h := congr_fun (congr_fun (VMat_mul_UMat s t u v) p) p'
    simpa [Matrix.mul_apply, kron] using h.symm

noncomputable def step2Equiv (s t u v : Fin 4) (q q' : Fin 4 × Fin 4) :
    (Σ p : Fin 4 × Fin 4, Fin (UMat q p) × Fin (VMat s t u v p q')) ≃
      Fin (NMat s u q.1 q'.1) × Fin (NMat v t q.2 q'.2) :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    have h := congr_fun (congr_fun (UMat_mul_VMat s t u v) q) q'
    simpa [Matrix.mul_apply, kron] using h

noncomputable def colEquiv (p q : Fin 4 × Fin 4) :
    (Σ su : Fin 4 × Fin 4, Fin (NMat su.1 su.2 p.1 q.1) × Fin (NMat su.2 su.1 p.2 q.2)) ≃
      Fin (outDeg p) × Fin (inDeg q) :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    have h := WMat_eq_outDeg_mul_inDeg p q
    rw [← h]
    unfold WMat
    simp only [Matrix.sum_apply, kron, Fintype.sum_prod_type]

/-- The full 2D topological conjugacy `Φ : X × Y ≃ ℱ_T` of Equation (11). -/
noncomputable def PhiConj : Conj2 (ProdShift2 ShiftX ShiftY) (FullShift2 AlphaT) :=
  buildPhiConj MMat NMat UMat VMat outDeg inDeg MMax
    MMat_pos MMat_le_MMax NMat_pos UMat_pos VMat_pos outDeg_pos inDeg_pos
    step1Equiv step2Equiv colEquiv

end RevCA
