module

public import RevCA.Positivity
public import RevCA.Shifts2D
public import RevCA.Factors2D
public import RevCA.LinearObstruction

@[expose] public section

namespace RevCA
open Quat

/-! ## Section 4.1 & 4.2: Strip counting, vertical transfer matrices, and obstruction to full-shift conjugacy -/

/-! ### Part 1: Matrix product trace as closed walks -/

/-- Matrix product of a `Fin n`-indexed family of matrices. -/
def matProdFin {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R] :
    ∀ {n : ℕ}, (Fin n → Matrix V V R) → Matrix V V R
  | 0, _ => 1
  | _ + 1, Ms => matProdFin (fun i => Ms i.castSucc) * Ms (Fin.last _)

lemma matProdFin_eq_listProd {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R] :
    ∀ {n : ℕ} (Ms : Fin n → Matrix V V R), matProdFin Ms = (List.ofFn Ms).prod
  | 0, _ => by simp [matProdFin]
  | n + 1, Ms => by
    rw [matProdFin, matProdFin_eq_listProd, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]

lemma matProdFin_cast {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (Ms : Fin n → Matrix V V ℕ) (u w : V) :
    ((matProdFin Ms u w : ℕ) : ℚ) =
      matProdFin (fun j => (Ms j).map (Nat.cast : ℕ → ℚ)) u w := by
  induction n generalizing u w with
  | zero =>
    simp [matProdFin, Matrix.one_apply]
  | succ n ih =>
    simp only [matProdFin, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih (fun i => Ms i.castSucc) u k]
    rfl

lemma matProdFin_open_walks {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {n : ℕ} (hn : 0 < n) (Ms : Fin n → Matrix V V ℕ) (u w : V),
      matProdFin Ms u w =
        ∑ p : Fin (n - 1) → V, ∏ j : Fin n,
          Ms j (if h0 : j.val = 0 then u else p ⟨j.val - 1, by omega⟩)
               (if h1 : j.val + 1 = n then w else p ⟨j.val, by omega⟩) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ Ms u w
    cases n with
    | zero =>
      simp [matProdFin, Fin.prod_univ_one]
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      rw [matProdFin, Matrix.mul_apply]
      simp_rw [ih hk (fun i => Ms i.castSucc) u]
      simp_rw [Finset.sum_mul]
      let e : (V × (Fin k → V)) ≃ (Fin (k + 1) → V) :=
        { toFun := fun vp => Fin.snoc vp.2 vp.1
          invFun := fun p => (p (Fin.last k), fun i => p i.castSucc)
          left_inv := fun ⟨v, p⟩ => by
            ext
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun p => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ ?_
      intro ⟨v, p⟩
      conv_rhs => rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hjl : ¬ (j.castSucc.val + 1 = k + 1 + 1) := by
          have := j.isLt; simp only [Fin.val_castSucc]; omega
        simp only [hjl, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · have hj0' : j.castSucc.val = 0 := hj0
          by_cases hjk : j.val + 1 = k + 1
          · have hjk0 : 0 + 1 = k + 1 := by omega
            simp only [hj0, hj0', hjk0, ↓reduceDIte, e, Equiv.coe_fn_mk]
            have hlast : (⟨0, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]; omega
            rw [hlast, Fin.snoc_last]
          · have hjk0 : ¬ (0 + 1 = k + 1) := by omega
            simp only [hj0, hj0', hjk0, ↓reduceDIte, e, Equiv.coe_fn_mk]
            have hcs : (⟨0, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
            rw [hcs, Fin.snoc_castSucc]
        · have hj0' : j.castSucc.val ≠ 0 := hj0
          simp only [hj0, hj0', ↓reduceDIte]
          have hprev : (⟨j.castSucc.val - 1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.val - 1, by omega⟩ := rfl
          simp only [e, Equiv.coe_fn_mk, hprev, Fin.snoc_castSucc]
          by_cases hjk : j.val + 1 = k + 1
          · simp only [hjk, ↓reduceDIte]
            have hlast : (⟨j.castSucc.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]; omega
            simp only [hlast, Fin.snoc_last]
          · simp only [hjk, ↓reduceDIte]
            have hcs : (⟨j.castSucc.val, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.val, by omega⟩ := rfl
            simp only [hcs, Fin.snoc_castSucc]
      · have hne0 : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.last]
        have heq : (Fin.last (k + 1)).val + 1 = k + 2 := by simp [Fin.last]
        simp only [hne0, heq, ↓reduceDIte]
        have hlast : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp [Fin.last]
        simp only [e, Equiv.coe_fn_mk, hlast, Fin.snoc_last]

lemma trace_matProdFin_eq_closed_walks {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 0 < n) (Ms : Fin n → Matrix V V ℕ) :
    Matrix.trace (matProdFin Ms) =
      ∑ v : Fin n → V, ∏ j : Fin n,
        Ms j (v j) (v ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [matProdFin_open_walks hn Ms]
  cases n with
  | zero => omega
  | succ k =>
    let e : (V × (Fin k → V)) ≃ (Fin (k + 1) → V) :=
      { toFun := fun vp => Fin.cons vp.1 vp.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun ⟨u, p⟩ => by
          ext
          · simp [Fin.cons_zero]
          · simp [Fin.cons_succ]
        right_inv := fun v => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero]
          · intro j; simp [Fin.cons_succ] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ ?_
    intro ⟨u, p⟩
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    · by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        have : j = 0 := Fin.ext hj0
        simp only [e, Equiv.coe_fn_mk, this, Fin.cons_zero]
      · simp only [hj0, ↓reduceDIte]
        have : j = Fin.succ ⟨j.val - 1, by omega⟩ := by ext; simp; omega
        conv_rhs => rw [this]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_succ]
    · by_cases hjl : j.val + 1 = k + 1
      · have hmod : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ hn⟩ : Fin (k + 1)) = 0 := by
          ext; simp [hjl]
        rw [hmod]
        simp only [hjl, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.cons_zero]
      · simp only [hjl, ↓reduceDIte]
        have hlt : j.val + 1 < k + 1 := by omega
        have hmod : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ hn⟩ : Fin (k + 1)) =
            Fin.succ ⟨j.val, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt hlt]
        rw [hmod]; simp only [e, Equiv.coe_fn_mk, Fin.cons_succ]

/-! ### Part 2: General periodic vertical-strip transfer matrix theorem -/

/-- Canonical reduction `ℤ → Fin n` modulo `n > 0`. -/
def modFin (n : ℕ) (hn : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % (n : ℤ)).toNat, by
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
    have h1 := Int.emod_nonneg z (ne_of_gt hn0)
    have h2 := Int.emod_lt_of_pos z hn0
    omega⟩

lemma modFin_nat (n : ℕ) (hn : 0 < n) (k : ℕ) :
    modFin n hn (k : ℤ) = ⟨k % n, Nat.mod_lt k hn⟩ := by
  ext
  simp only [modFin]
  have h : ((k : ℤ) % (n : ℤ)) = ((k % n : ℕ) : ℤ) := by exact_mod_cast rfl
  rw [h, Int.toNat_natCast]

lemma modFin_add_mul (n : ℕ) (hn : 0 < n) (z q : ℤ) :
    modFin n hn (z + (n : ℤ) * q) = modFin n hn z := by
  ext; simp [modFin, Int.add_mul_emod_self_left]

lemma modFin_add_modFin (n : ℕ) (hn : 0 < n) (a b : ℤ) :
    modFin n hn (((modFin n hn a).val : ℤ) + b) = modFin n hn (a + b) := by
  ext
  simp only [modFin]
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg a (ne_of_gt hn0)
  rw [Int.toNat_of_nonneg h1]
  have h2 : (a % (n : ℤ) + b) % (n : ℤ) = (a + b) % (n : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [h2]

open Classical in
/-- Transfer matrix for a vertical strip of radius `r` (window length `2r + 1`). -/
noncomputable def stripTransferMat {Row Λ : Type*} [Fintype Row] (r : ℕ)
    (Good : (Fin (2 * r + 1) → Row) → Λ → Prop) (α : Λ) :
    Matrix (Fin (2 * r) → Row) (Fin (2 * r) → Row) ℕ :=
  fun u v => Fintype.card
    { w : Fin (2 * r + 1) → Row //
        (∀ i : Fin (2 * r), w i.castSucc = u i) ∧
        (∀ i : Fin (2 * r), w i.succ = v i) ∧
        Good w α }

open Classical in
/-- Exact trace identity for a periodic vertical strip of ANY period `n ≥ 1` (even `n < 2r`). -/
theorem trace_stripTransferMat_eq_card {Row Λ : Type*} [Fintype Row] (r : ℕ)
    (Good : (Fin (2 * r + 1) → Row) → Λ → Prop)
    {n : ℕ} (hn : 0 < n) (α : Fin n → Λ) :
    Matrix.trace (matProdFin (fun j : Fin n => stripTransferMat r Good (α j))) =
      Fintype.card
        { σ : Fin n → Row // ∀ j : Fin n,
            Good (fun k : Fin (2 * r + 1) => σ (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (α j) } := by
  -- Step A: Shift σ by r to replace centered window (j + k - r) with unshifted window (j + k)
  let eShift :
      { σ : Fin n → Row // ∀ j : Fin n,
          Good (fun k : Fin (2 * r + 1) => σ (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (α j) } ≃
      { σ : Fin n → Row // ∀ j : Fin n,
          Good (fun k : Fin (2 * r + 1) => σ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩) (α j) } :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨fun i => σ (modFin n hn ((i.val : ℤ) - (r : ℤ))), fun j => by
          have hj := hσ j
          convert hj using 1
          ext k
          dsimp only
          congr 1
          have hmod : (((j.val + k.val) % n : ℕ) : ℤ) =
              ((modFin n hn ((j.val + k.val : ℕ) : ℤ)).val : ℤ) := by
            rw [modFin_nat]
          rw [hmod, sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg]
          push_cast; rfl⟩
      invFun := fun ⟨τ, hτ⟩ =>
        ⟨fun i => τ (modFin n hn ((i.val : ℤ) + (r : ℤ))), fun j => by
          have hj := hτ j
          convert hj using 1
          ext k
          dsimp only
          congr 1
          rw [modFin_add_modFin, show ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ) + (r : ℤ)) = ((j.val + k.val : ℕ) : ℤ) by push_cast; ring]
          exact modFin_nat n hn (j.val + k.val)⟩
      left_inv := fun ⟨σ, _⟩ => by
        ext i; dsimp only
        rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg,
            show ((i.val : ℤ) + (r : ℤ) - (r : ℤ)) = (i.val : ℤ) by ring,
            modFin_nat n hn i.val]
        congr 1; ext; exact Nat.mod_eq_of_lt i.isLt
      right_inv := fun ⟨τ, _⟩ => by
        ext i; dsimp only
        rw [modFin_add_modFin, show ((i.val : ℤ) - (r : ℤ) + (r : ℤ)) = (i.val : ℤ) by ring,
            modFin_nat n hn i.val]
        congr 1; ext; exact Nat.mod_eq_of_lt i.isLt }
  rw [Fintype.card_congr eShift]
  -- Step B: Express trace as closed-walk sigma type and biject with unshifted periodic σ
  rw [trace_matProdFin_eq_closed_walks hn]
  let WalkType :=
    Σ u : Fin n → (Fin (2 * r) → Row),
      ∀ j : Fin n,
        { w : Fin (2 * r + 1) → Row //
            (∀ i : Fin (2 * r), w i.castSucc = u j i) ∧
            (∀ i : Fin (2 * r), w i.succ = u ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ i) ∧
            Good w (α j) }
  have hcardW : (∑ v : Fin n → (Fin (2 * r) → Row), ∏ j : Fin n,
      stripTransferMat r Good (α j) (v j) (v ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩)) =
      Fintype.card WalkType := by
    simp only [WalkType, Fintype.card_sigma, Fintype.card_pi, stripTransferMat]
  rw [hcardW]
  let eWalk : WalkType ≃
      { σ : Fin n → Row // ∀ j : Fin n,
          Good (fun k : Fin (2 * r + 1) => σ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩) (α j) } :=
    { toFun := fun ⟨u, ws⟩ =>
        have hstep : ∀ (m : ℕ) (hm : m < 2 * r + 1) (j : Fin n),
            (ws j).1 ⟨m, hm⟩ = (ws ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩).1 0 := by
          intro m
          induction m with
          | zero =>
            intro _ j
            have h0 : (⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
              ext; simp [Nat.mod_eq_of_lt j.isLt]
            rw [h0]; rfl
          | succ m ihm =>
            intro hm j
            have hm' : m < 2 * r := by omega
            have h1 : (ws j).1 ⟨m + 1, hm⟩ = (ws j).1 (Fin.succ ⟨m, hm'⟩) := rfl
            rw [h1, (ws j).2.2.1 ⟨m, hm'⟩, ← (ws ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩).2.1 ⟨m, hm'⟩]
            have hjEq : (⟨((j.val + 1) % n + m) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := by
              ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
            rw [← hjEq]
            exact ihm (by omega) ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
        ⟨fun j => (ws j).1 0, fun j => by
          have hEq : (fun k : Fin (2 * r + 1) => (ws ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩).1 0) = (ws j).1 := by
            ext k; exact (hstep k.val k.isLt j).symm
          rw [hEq]
          exact (ws j).2.2.2⟩
      invFun := fun ⟨σ, hσ⟩ =>
        ⟨fun j i => σ ⟨(j.val + i.val) % n, Nat.mod_lt _ hn⟩,
         fun j =>
          ⟨fun k => σ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩,
           fun i => rfl,
           fun i => by
             simp only [Fin.val_succ]
             congr 1; ext
             dsimp only
             rw [Nat.mod_add_mod]
             congr 1; omega,
           hσ j⟩⟩
      left_inv := fun ⟨u, ws⟩ => by
        have hstep : ∀ (m : ℕ) (hm : m < 2 * r + 1) (j : Fin n),
            (ws j).1 ⟨m, hm⟩ = (ws ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩).1 0 := by
          intro m
          induction m with
          | zero =>
            intro _ j
            have h0 : (⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
              ext; simp [Nat.mod_eq_of_lt j.isLt]
            rw [h0]; rfl
          | succ m ihm =>
            intro hm j
            have hm' : m < 2 * r := by omega
            have h1 : (ws j).1 ⟨m + 1, hm⟩ = (ws j).1 (Fin.succ ⟨m, hm'⟩) := rfl
            rw [h1, (ws j).2.2.1 ⟨m, hm'⟩, ← (ws ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩).2.1 ⟨m, hm'⟩]
            have hjEq : (⟨((j.val + 1) % n + m) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := by
              ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
            rw [← hjEq]
            exact ihm (by omega) ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
        have hu_eq : (fun j (i : Fin (2 * r)) => (ws ⟨(j.val + i.val) % n, Nat.mod_lt _ hn⟩).1 0) = u := by
          funext j i
          rw [← hstep i.val (by omega) j]
          exact (ws j).2.1 i
        have hheq : ∀ {f₁ f₂ : Fin n → (Fin (2 * r) → Row)} (hf : f₁ = f₂)
            (g₁ : ∀ j : Fin n, { w : Fin (2 * r + 1) → Row //
              (∀ i : Fin (2 * r), w i.castSucc = f₁ j i) ∧
              (∀ i : Fin (2 * r), w i.succ = f₁ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ i) ∧
              Good w (α j) })
            (g₂ : ∀ j : Fin n, { w : Fin (2 * r + 1) → Row //
              (∀ i : Fin (2 * r), w i.castSucc = f₂ j i) ∧
              (∀ i : Fin (2 * r), w i.succ = f₂ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ i) ∧
              Good w (α j) }),
            (∀ j, (g₁ j).1 = (g₂ j).1) → HEq g₁ g₂ := by
          intro f₁ f₂ hf g₁ g₂ h; subst hf; exact heq_of_eq (funext fun j => Subtype.ext (h j))
        refine Sigma.ext hu_eq (hheq hu_eq _ _ fun j => ?_)
        funext k
        exact (hstep k.val k.isLt j).symm
      right_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        funext j
        dsimp only
        have h0 : (⟨(j.val + (0 : Fin (2 * r + 1)).val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
          ext; simp [Nat.mod_eq_of_lt j.isLt]
        exact congr_arg σ h0 }
  exact Fintype.card_congr eWalk

/-! ### Part 3: Fine-grid strip counting `Z_l` and Equations (12)–(13) -/

/-- Number of vertical `l`-periodic paths between two adjacent columns with label words `u, v`. -/
noncomputable def ZCount (l : ℕ) (u v : Fin l → Fin 4) : ℕ :=
  Matrix.trace (matProdFin (fun j : Fin l => MMat (u j) (v j)))

/-- Equation (12): `Z_l(u, v) = L^{2l} τ(a_{u_0} ⋯ a_{u_{l-1}}) τ(b_{v_{l-1}} ⋯ b_{v_0})`. -/
lemma ZCount_cast {l : ℕ} (hl : 0 < l) (u v : Fin l → Fin 4) :
    (ZCount l u v : ℚ) =
      (LVal : ℚ) ^ (2 * l) *
      trd (List.ofFn (fun j : Fin l => aElem (u j))).prod *
      trd (List.ofFn (fun j : Fin l => bElem (v j))).reverse.prod := by
  have hprod : ∀ {k : ℕ} (hk : 0 < k) (u' v' : Fin k → Fin 4),
      matProdFin (fun j : Fin k => (MMat (u' j) (v' j)).map (Nat.cast : ℕ → ℚ)) =
        (LVal : ℚ) ^ (2 * k) •
          opMat etaVal (List.ofFn (fun j => aElem (u' j))).prod
                       (List.ofFn (fun j => bElem (v' j))).reverse.prod := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ u' v'
      cases k with
      | zero =>
        ext r c
        simp only [matProdFin, Matrix.one_mul, Matrix.map_apply, MMat_cast, KMat,
          Matrix.smul_apply, smul_eq_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, List.reverse_cons, List.reverse_nil, List.nil_append, mul_one]
        rfl
      | succ m =>
        rw [matProdFin, ih (Nat.succ_pos m) (fun i => u' i.castSucc) (fun i => v' i.castSucc)]
        have hlast : (MMat (u' (Fin.last (m + 1))) (v' (Fin.last (m + 1)))).map (Nat.cast : ℕ → ℚ) =
            (LVal : ℚ) ^ 2 • opMat etaVal (aElem (u' (Fin.last (m + 1)))) (bElem (v' (Fin.last (m + 1)))) := by
          ext r c; simp [MMat_cast, KMat]
        rw [hlast, Matrix.smul_mul, Matrix.mul_smul, smul_smul, opMat_mul etaVal_ne_zero]
        have hpow : (LVal : ℚ) ^ (2 * (m + 1)) * (LVal : ℚ) ^ 2 = (LVal : ℚ) ^ (2 * (m + 2)) := by
          ring
        rw [hpow]
        congr 2
        · conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        · conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
              List.prod_append, List.prod_singleton]
  unfold ZCount
  simp only [Matrix.trace, Matrix.diag, Nat.cast_sum]
  simp_rw [matProdFin_cast]
  change Matrix.trace (matProdFin (fun j : Fin l => (MMat (u j) (v j)).map (Nat.cast : ℕ → ℚ))) = _
  rw [hprod hl u v, Matrix.trace_smul, smul_eq_mul, trace_opMat etaVal_ne_zero]
  ring

lemma ZCount_rank_one {l : ℕ} (hl : 0 < l) (s w t : Fin l → Fin 4) :
    ZCount l s w * ZCount l w t = ZCount l s t * ZCount l w w := by
  suffices h : ((ZCount l s w * ZCount l w t : ℕ) : ℚ) = ((ZCount l s t * ZCount l w w : ℕ) : ℚ) by
    exact_mod_cast h
  simp only [Nat.cast_mul, ZCount_cast hl]
  ring

lemma sum_ZCount_diag {l : ℕ} (hl : 0 < l) :
    ∑ w : Fin l → Fin 4, ZCount l w w = lambdaVal ^ l := by
  rw [← trace_HMat_pow l hl]
  have hHpow : ∀ k : ℕ, HMat ^ k = matProdFin (fun _ : Fin k => HMat) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, matProdFin, ih]
  rw [hHpow l, trace_matProdFin_eq_closed_walks hl]
  unfold ZCount
  simp_rw [trace_matProdFin_eq_closed_walks hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hprod : ∏ j : Fin l, HMat (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩) =
      ∏ j : Fin l, ∑ s : Fin 4, MMat s s (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [HMat, Matrix.sum_apply]
  rw [hprod, Fintype.prod_sum]

lemma sum_ZCount_chain {l : ℕ} (hl : 0 < l) :
    ∀ {m : ℕ} (hm : 0 < m) (s t : Fin l → Fin 4),
      ∑ mid : Fin (m - 1) → (Fin l → Fin 4),
        ∏ c : Fin m,
          ZCount l (if h0 : c.val = 0 then s else mid ⟨c.val - 1, by omega⟩)
                   (if h1 : c.val + 1 = m then t else mid ⟨c.val, by omega⟩) =
      lambdaVal ^ (l * (m - 1)) * ZCount l s t := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ s t
    cases m with
    | zero =>
      simp [Fin.prod_univ_one]
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      let e : ((Fin l → Fin 4) × (Fin k → (Fin l → Fin 4))) ≃ (Fin (k + 1) → (Fin l → Fin 4)) :=
        { toFun := fun wp => Fin.snoc wp.2 wp.1
          invFun := fun mid => (mid (Fin.last k), fun i => mid i.castSucc)
          left_inv := fun ⟨w, p⟩ => by
            ext
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun mid => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      have hrew : (∑ mid : Fin (k + 1) → (Fin l → Fin 4),
            ∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else mid ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else mid ⟨c.val, by omega⟩)) =
          ∑ wp : (Fin l → Fin 4) × (Fin k → (Fin l → Fin 4)),
            ∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else e wp ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else e wp ⟨c.val, by omega⟩) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      change (∑ mid : Fin (k + 1) → (Fin l → Fin 4), _) = lambdaVal ^ (l * (k + 1)) * ZCount l s t
      rw [hrew, Fintype.sum_prod_type]
      have hinner : ∀ w : Fin l → Fin 4,
          (∑ p : Fin k → (Fin l → Fin 4),
            ∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else e (w, p) ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else e (w, p) ⟨c.val, by omega⟩)) =
          (lambdaVal ^ (l * k) * ZCount l s w) * ZCount l w t := by
        intro w
        have hsplit : ∀ p : Fin k → (Fin l → Fin 4),
            (∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else e (w, p) ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else e (w, p) ⟨c.val, by omega⟩)) =
            (∏ c : Fin (k + 1),
              ZCount l (if h0 : c.val = 0 then s else p ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 1 then w else p ⟨c.val, by omega⟩)) * ZCount l w t := by
          intro p
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun c _ => ?_
            have hcl : ¬ (c.castSucc.val + 1 = k + 2) := by
              have := c.isLt; simp only [Fin.val_castSucc]; omega
            rw [dif_neg hcl]
            congr 1
            · by_cases hc0 : c.val = 0
              · have hc0' : c.castSucc.val = 0 := hc0
                simp only [hc0, hc0', ↓reduceDIte]
              · have hc0' : c.castSucc.val ≠ 0 := hc0
                simp only [hc0, hc0', ↓reduceDIte]
                have hcs : (⟨c.castSucc.val - 1, by omega⟩ : Fin (k + 1)) =
                    Fin.castSucc ⟨c.val - 1, by omega⟩ := rfl
                simp only [e, Equiv.coe_fn_mk, hcs, Fin.snoc_castSucc]
            · by_cases hck : c.val + 1 = k + 1
              · simp only [hck, ↓reduceDIte]
                have hlast : (⟨c.castSucc.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
                  ext; simp [Fin.last]; omega
                simp only [e, Equiv.coe_fn_mk, hlast, Fin.snoc_last]
              · simp only [hck, ↓reduceDIte]
                have hcs : (⟨c.castSucc.val, by omega⟩ : Fin (k + 1)) =
                    Fin.castSucc ⟨c.val, by omega⟩ := rfl
                simp only [e, Equiv.coe_fn_mk, hcs, Fin.snoc_castSucc]
          · have hne0 : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.last]
            have heq : (Fin.last (k + 1)).val + 1 = k + 2 := by simp [Fin.last]
            simp only [hne0, heq, ↓reduceDIte]
            have hlast : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]
            simp only [e, Equiv.coe_fn_mk, hlast, Fin.snoc_last]
        simp_rw [hsplit, ← Finset.sum_mul]
        have hih : (∑ p : Fin k → (Fin l → Fin 4),
            ∏ c : Fin (k + 1),
              ZCount l (if h0 : c.val = 0 then s else p ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 1 then w else p ⟨c.val, by omega⟩)) =
            lambdaVal ^ (l * k) * ZCount l s w := ih hk s w
        rw [hih]
      simp_rw [hinner]
      calc ∑ w : Fin l → Fin 4, lambdaVal ^ (l * k) * ZCount l s w * ZCount l w t
          = ∑ w : Fin l → Fin 4, lambdaVal ^ (l * k) * ZCount l s t * ZCount l w w := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [mul_assoc, ZCount_rank_one hl s w t, ← mul_assoc]
        _ = lambdaVal ^ (l * k) * ZCount l s t * ∑ w : Fin l → Fin 4, ZCount l w w :=
              (Finset.mul_sum _ _ _).symm
        _ = lambdaVal ^ (l * k) * ZCount l s t * lambdaVal ^ l := by rw [sum_ZCount_diag hl]
        _ = lambdaVal ^ (l * (k + 1)) * ZCount l s t := by
              rw [mul_add, mul_one, pow_add]; ring

/-! ### Part 4: Fixed-exterior strip configurations and proof of `no_conj_fullShift` -/

/-- Flatten a coarse label sequence `α : Fin n → (Fin b → Fin 4)` to a fine word `Fin (b * n) → Fin 4`. -/
def flatWord {b n : ℕ} (hb : 0 < b) (α : Fin n → (Fin b → Fin 4)) (j : Fin (b * n)) : Fin 4 :=
  α ⟨j.val / b, by
      have := j.isLt
      exact Nat.div_lt_of_lt_mul (by linarith [mul_comm b n])⟩
    ⟨j.val % b, Nat.mod_lt _ hb⟩

lemma flatWord_block {b n : ℕ} (hb : 0 < b) (hn : 0 < n) (α : Fin n → (Fin b → Fin 4))
    (Y : ℤ) (k : Fin b) :
    flatWord hb α (modFin (b * n) (Nat.mul_pos hb hn) ((b : ℤ) * Y + (k : ℤ))) =
      α (modFin n hn Y) k := by
  have hbn : (0 : ℤ) < (b * n : ℕ) := by exact_mod_cast Nat.mul_pos hb hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  let q : ℤ := Y / (n : ℤ)
  let r : ℤ := Y % (n : ℤ)
  have hY : Y = (n : ℤ) * q + r := (Int.mul_ediv_add_emod Y n).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg Y (ne_of_gt hn0)
  have hr1 : r < n := Int.emod_lt_of_pos Y hn0
  have hrew : (b : ℤ) * Y + (k : ℤ) = ((b * n : ℕ) : ℤ) * q + ((b : ℤ) * r + (k : ℤ)) := by
    rw [hY]; push_cast; ring
  have hlo : 0 ≤ (b : ℤ) * r + (k : ℤ) := by nlinarith [k.isLt]
  have hhi : (b : ℤ) * r + (k : ℤ) < ((b * n : ℕ) : ℤ) := by
    have hk1 : (k : ℤ) < b := by exact_mod_cast k.isLt
    push_cast; nlinarith
  have hmod : ((b : ℤ) * Y + (k : ℤ)) % ((b * n : ℕ) : ℤ) = (b : ℤ) * r + (k : ℤ) := by
    rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  have hval : (modFin (b * n) (Nat.mul_pos hb hn) ((b : ℤ) * Y + (k : ℤ))).val = b * r.toNat + k.val := by
    simp only [modFin, hmod]
    have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hnat : (b : ℤ) * r + (k : ℤ) = ((b * r.toNat + k.val : ℕ) : ℤ) := by
      conv_lhs => rw [← hrn]
      push_cast; ring
    rw [hnat, Int.toNat_natCast]
  unfold flatWord
  congr 1
  · ext
    dsimp only
    rw [hval, Nat.mul_add_div hb, Nat.div_eq_of_lt k.isLt, add_zero]
    rfl
  · ext
    dsimp only
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

/-- The list product of `aElem` over `flatWord α` equals the product of block words. -/
lemma listProd_aElem_flatWord {b n : ℕ} (hb : 0 < b) (α : Fin n → (Fin b → Fin 4)) :
    (List.ofFn (fun j : Fin (b * n) => aElem (flatWord hb α j))).prod =
      (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => aElem (α i k))).prod)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (List.ofFn (fun j : Fin (b * (n + 1)) => aElem (flatWord hb α j))) =
        List.ofFn (fun j : Fin (b * n) => aElem (flatWord hb (fun i => α i.castSucc) j)) ++
        List.ofFn (fun k : Fin b => aElem (α (Fin.last n) k)) := by
      apply List.ext_getElem
      · simp [mul_add, mul_one]
      · intro idx h1 h2
        simp only [List.length_ofFn] at h1
        by_cases hlt : idx < b * n
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          congr 1
        · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]
          congr 1
          unfold flatWord
          have hbn_succ : b * (n + 1) = b * n + b := by ring
          have hsub : idx = b * n + (idx - b * n) := by omega
          have hrem : idx - b * n < b := by omega
          have hdiv : idx / b = n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
          have hmod : idx % b = idx - b * n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          congr 1
          · ext; exact hdiv
          · ext; exact hmod
    rw [hsplit, List.prod_append, ih, List.ofFn_succ', List.concat_eq_append,
        List.prod_append, List.prod_singleton]

lemma listProd_bElem_flatWord_rev {b n : ℕ} (hb : 0 < b) (β : Fin n → (Fin b → Fin 4)) :
    (List.ofFn (fun j : Fin (b * n) => bElem (flatWord hb β j))).reverse.prod =
      (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => bElem (β i k))).reverse.prod)).reverse.prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (List.ofFn (fun j : Fin (b * (n + 1)) => bElem (flatWord hb β j))) =
        List.ofFn (fun j : Fin (b * n) => bElem (flatWord hb (fun i => β i.castSucc) j)) ++
        List.ofFn (fun k : Fin b => bElem (β (Fin.last n) k)) := by
      apply List.ext_getElem
      · simp [mul_add, mul_one]
      · intro idx h1 h2
        simp only [List.length_ofFn] at h1
        by_cases hlt : idx < b * n
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          congr 1
        · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]
          congr 1; unfold flatWord
          have hbn_succ : b * (n + 1) = b * n + b := by ring
          have hsub : idx = b * n + (idx - b * n) := by omega
          have hrem : idx - b * n < b := by omega
          have hdiv : idx / b = n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
          have hmod : idx % b = idx - b * n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          congr 1
          · ext; exact hdiv
          · ext; exact hmod
    rw [hsplit, List.reverse_append, List.prod_append, ih,
        List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.prod_append, List.prod_singleton]


private lemma periodic_int_mul {α : Type*} (f : ℤ → α) (p : ℕ)
    (hstep : ∀ y : ℤ, f (y + (p : ℤ)) = f y) (y d : ℤ) :
    f (y + (p : ℤ) * d) = f y := by
  induction d using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h2 : y + (p : ℤ) * ((k : ℤ) + 1) = (y + (p : ℤ) * (k : ℤ)) + (p : ℤ) := by ring
    rw [h2, hstep, ih]
  | pred k ih =>
    have h2 : y + (p : ℤ) * (-(k : ℤ) - 1) + (p : ℤ) = y + (p : ℤ) * (-(k : ℤ)) := by ring
    rw [← hstep, h2, ih]

private lemma periodic_int_modFin {α : Type*} (f : ℤ → α) (p : ℕ) (hp : 0 < p)
    (hstep : ∀ y : ℤ, f (y + (p : ℤ)) = f y) (y : ℤ) :
    f ((modFin p hp y).val : ℤ) = f y := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hmod : ((modFin p hp y).val : ℤ) = y % (p : ℤ) := by
    simp [modFin, Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt hp0))]
  have hq : y = ((modFin p hp y).val : ℤ) + (p : ℤ) * (y / (p : ℤ)) := by
    rw [hmod]; linarith [Int.mul_ediv_add_emod y p]
  conv_rhs => rw [hq]
  exact (periodic_int_mul f p hstep _ _).symm

private lemma block2_symm_apply {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (C : Config2 (Fin a × Fin b → A)) (q : ℤ × ℤ) :
    (block2 a b ha hb).symm C q =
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
            omega⟩) := rfl

private def StripType {a b Nstar n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {C : Type*} (c₀ : C) (α β : Fin n → (Fin b → Fin 4)) : Type _ :=
  { z : Config2 ((Fin a × Fin b → SymX) × C) //
      z ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) ∧
      shift2 (0, (n : ℤ)) z = z ∧
      (∀ I < 0, ∀ J, (z (I, J)).2 = c₀) ∧
      (∀ I ≥ (Nstar : ℤ), ∀ J, (z (I, J)).2 = c₀) ∧
      (∀ i < 0, ∀ j, (block2 a b ha hb).symm (fun p => (z p).1) (i, j) = defaultSymX) ∧
      (∀ i > ((a * Nstar : ℕ) : ℤ), ∀ j,
        (block2 a b ha hb).symm (fun p => (z p).1) (i, j) = defaultSymX) ∧
      (∀ j, (block2 a b ha hb).symm (fun p => (z p).1) (((a * Nstar : ℕ) : ℤ), j) =
        (flatWord hb β (modFin (b * n) (Nat.mul_pos hb hn) j), 0, ⟨0, MMax_pos⟩)) ∧
      (∀ j, ((block2 a b ha hb).symm (fun p => (z p).1) (0, j)).1 =
        flatWord hb α (modFin (b * n) (Nat.mul_pos hb hn) j)) }

private abbrev FineDataTy {m l : ℕ} (hl : 0 < l) (Nstar n : ℕ) (C : Type*)
    (sW tW : Fin l → Fin 4) : Type _ :=
  (Fin Nstar × Fin n → C) ×
  (Σ mid : Fin (m - 1) → (Fin l → Fin 4),
    ∀ c : Fin m,
      Σ p : Fin l → Fin 4,
        ∀ j : Fin l,
          Fin (MMat (if h0 : c.val = 0 then sW j else mid ⟨c.val - 1, by omega⟩ j)
                    (if h1 : c.val + 1 = m then tW j else mid ⟨c.val, by omega⟩ j)
                    (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩)))

private noncomputable def fineToX {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4))
    (colData : ∀ c : Fin m, Σ p : Fin l → Fin 4, ∀ j : Fin l,
      Fin (MMat (if h0 : c.val = 0 then sW j else mid ⟨c.val - 1, by omega⟩ j)
                (if h1 : c.val + 1 = m then tW j else mid ⟨c.val, by omega⟩ j)
                (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩))) : Config2 SymX :=
  fun ⟨i, j⟩ =>
    let jf := modFin l hl j
    if h0 : 0 ≤ i ∧ i < (m : ℤ) then
      let cf : Fin m := ⟨i.toNat, by omega⟩
      let lbl : Fin 4 := if hc0 : cf.val = 0 then sW jf else mid ⟨cf.val - 1, by omega⟩ jf
      (lbl, (colData cf).1 jf, Fin.castLE (MMat_le_MMax _ _ _ _) ((colData cf).2 jf))
    else if i = (m : ℤ) then
      (tW jf, 0, ⟨0, MMax_pos⟩)
    else
      defaultSymX

private lemma fineToX_of_mem {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) {i j : ℤ} (h0 : 0 ≤ i ∧ i < (m : ℤ)) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j) =
      let cf : Fin m := ⟨i.toNat, by omega⟩
      let jf := modFin l hl j
      (if hc0 : cf.val = 0 then sW jf else mid ⟨cf.val - 1, by omega⟩ jf,
       (colData cf).1 jf, Fin.castLE (MMat_le_MMax _ _ _ _) ((colData cf).2 jf)) := by
  unfold fineToX; simp only [h0, and_self, ↓reduceDIte]

private lemma fineToX_of_eq_m {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) (j : ℤ) :
    fineToX hl (sW := sW) (tW := tW) mid colData ((m : ℤ), j) =
      (tW (modFin l hl j), 0, ⟨0, MMax_pos⟩) := by
  unfold fineToX
  have h0 : ¬ (0 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ)) := by omega
  simp only [h0, ↓reduceDIte, ↓reduceIte]

private lemma fineToX_of_lt_zero {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) {i j : ℤ} (hi : i < 0) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j) = defaultSymX := by
  unfold fineToX
  have h0 : ¬ (0 ≤ i ∧ i < (m : ℤ)) := by omega
  have h1 : i ≠ (m : ℤ) := by omega
  simp only [h0, h1, ↓reduceDIte, ↓reduceIte]

private lemma fineToX_of_gt_m {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) {i j : ℤ} (hi : i > (m : ℤ)) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j) = defaultSymX := by
  unfold fineToX
  have h0 : ¬ (0 ≤ i ∧ i < (m : ℤ)) := by omega
  have h1 : i ≠ (m : ℤ) := by omega
  simp only [h0, h1, ↓reduceDIte, ↓reduceIte]

private lemma fineToX_periodic {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) (i j : ℤ) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j + (l : ℤ)) =
      fineToX hl (sW := sW) (tW := tW) mid colData (i, j) := by
  have hmf : modFin l hl (j + (l : ℤ)) = modFin l hl j := by simpa using modFin_add_mul l hl j 1
  by_cases h0 : 0 ≤ i ∧ i < (m : ℤ)
  · rw [fineToX_of_mem hl mid colData h0, fineToX_of_mem hl mid colData h0]
    dsimp only; rw [hmf]
  · by_cases him : i = (m : ℤ)
    · rw [him, fineToX_of_eq_m hl mid colData, fineToX_of_eq_m hl mid colData, hmf]
    · have hout : i < 0 ∨ i > (m : ℤ) := by omega
      rcases hout with hlt | hgt
      · rw [fineToX_of_lt_zero hl mid colData hlt, fineToX_of_lt_zero hl mid colData hlt]
      · rw [fineToX_of_gt_m hl mid colData hgt, fineToX_of_gt_m hl mid colData hgt]

private def fineToC {Nstar n : ℕ} (hn : 0 < n) {C : Type*} (c₀ : C)
    (cData : Fin Nstar × Fin n → C) : Config2 C :=
  fun ⟨I, J⟩ =>
    if hI : 0 ≤ I ∧ I < (Nstar : ℤ) then
      cData (⟨I.toNat, by omega⟩, modFin n hn J)
    else c₀

private lemma card_stripType_eq_fine
    {a b Nstar n : ℕ} (ha : 0 < a) (hb : 0 < b) (hNstar : 0 < Nstar) (hn : 0 < n)
    {C : Type*} [Fintype C] (c₀ : C) (α β : Fin n → (Fin b → Fin 4)) :
    ∃ e : StripType (Nstar := Nstar) ha hb hn c₀ α β ≃
      FineDataTy (m := a * Nstar) (Nat.mul_pos hb hn) Nstar n C (flatWord hb α) (flatWord hb β),
      Fintype.card (FineDataTy (m := a * Nstar) (Nat.mul_pos hb hn) Nstar n C (flatWord hb α) (flatWord hb β)) =
        Fintype.card C ^ (Nstar * n) * lambdaVal ^ (b * n * (a * Nstar - 1)) *
          ZCount (b * n) (flatWord hb α) (flatWord hb β) := by
  classical
  let m : ℕ := a * Nstar
  have hm : 0 < m := Nat.mul_pos ha hNstar
  let l : ℕ := b * n
  have hl : 0 < l := Nat.mul_pos hb hn
  let sW : Fin l → Fin 4 := flatWord hb α
  let tW : Fin l → Fin 4 := flatWord hb β
  have hcardFine : Fintype.card (FineDataTy (m := m) hl Nstar n C sW tW) =
      Fintype.card C ^ (Nstar * n) * lambdaVal ^ (l * (m - 1)) * ZCount l sW tW := by
    simp only [FineDataTy, Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma,
      Fintype.card_pi, Fintype.card_fin]
    rw [mul_assoc, ← sum_ZCount_chain hl hm sW tW]
    congr 1
    refine Finset.sum_congr rfl fun mid _ => ?_
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold ZCount
    rw [trace_matProdFin_eq_closed_walks hl]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  let toFine : StripType (Nstar := Nstar) ha hb hn c₀ α β → FineDataTy (m := m) hl Nstar n C sW tW :=
    fun ⟨z, hzMem, hzPer, _, _, _, _, hxm, hx0⟩ =>
      let xF := (block2 a b ha hb).symm (fun p => (z p).1)
      have hxPer : ∀ i j : ℤ, xF (i, j + (l : ℤ)) = xF (i, j) := by
        intro i j
        have h1 : shift2 (0, (n : ℤ)) (fun p => (z p).1) = (fun p => (z p).1) := by
          funext p; exact congr_arg Prod.fst (congr_fun hzPer p)
        have h2 := congr_arg (block2 a b ha hb).symm h1
        rw [block2_symm_shift] at h2
        simpa [xF, shift2, l] using congr_fun h2 (i, j)
      have hxInX : xF ∈ ShiftX := hzMem.1
      (fun ⟨I, J⟩ => (z ((I.val : ℤ), (J.val : ℤ))).2,
       ⟨fun c j => (xF ((c.val + 1 : ℤ), (j.val : ℤ))).1,
        fun c =>
          ⟨fun j => (xF ((c.val : ℤ), (j.val : ℤ))).2.1,
           fun j =>
            ⟨(xF ((c.val : ℤ), (j.val : ℤ))).2.2.val, by
              have hlt := hxInX (c.val : ℤ) (j.val : ℤ)
              have hjmod : modFin l hl (j.val : ℤ) = j := by
                rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
              have hstU : (xF ((c.val : ℤ), (j.val : ℤ) + 1)).2.1 =
                  (xF ((c.val : ℤ), (((j.val + 1) % l : ℕ) : ℤ))).2.1 := by
                by_cases hjl : j.val + 1 = l
                · have h1 : (j.val : ℤ) + 1 = 0 + (l : ℤ) := by omega
                  rw [h1, hxPer, hjl, Nat.mod_self]; rfl
                · have hlt_j : j.val + 1 < l := by omega
                  rw [Nat.mod_eq_of_lt hlt_j]; push_cast; rfl
              have hL : (xF ((c.val : ℤ), (j.val : ℤ))).1 =
                  if h0 : c.val = 0 then sW j else (xF (((c.val - 1 : ℕ) : ℤ) + 1, (j.val : ℤ))).1 := by
                split_ifs with h0
                · rw [h0]; change (xF (0, (j.val : ℤ))).1 = sW j
                  have h := hx0 (j.val : ℤ)
                  dsimp only [xF, sW] at h ⊢
                  rw [h, hjmod]
                · have hsub : ((c.val - 1 : ℕ) : ℤ) + 1 = (c.val : ℤ) := by omega
                  rw [hsub]
              have hR : (xF ((c.val : ℤ) + 1, (j.val : ℤ))).1 =
                  if h1 : c.val + 1 = m then tW j else (xF ((c.val : ℤ) + 1, (j.val : ℤ))).1 := by
                split_ifs with h1
                · have hm_eq : (c.val : ℤ) + 1 = (m : ℤ) := by exact_mod_cast h1
                  rw [hm_eq]
                  have h := congr_arg Prod.fst (hxm (j.val : ℤ))
                  dsimp only [xF, m, tW] at h ⊢
                  rw [h, hjmod]
                · rfl
              dsimp only
              rw [← hL, ← hR, ← hstU]
              exact hlt⟩⟩⟩)
  let ofFine : FineDataTy (m := m) hl Nstar n C sW tW → StripType (Nstar := Nstar) ha hb hn c₀ α β :=
    fun ⟨cData, ⟨mid, colData⟩⟩ =>
      let xF := fineToX hl (sW := sW) (tW := tW) mid colData
      let cCfg := fineToC hn c₀ cData
      let z : Config2 ((Fin a × Fin b → SymX) × C) := fun p => (block2 a b ha hb xF p, cCfg p)
      ⟨z, by
        have hxF_eq : (block2 a b ha hb).symm (fun p => (z p).1) = xF :=
          Equiv.symm_apply_apply (block2 a b ha hb) xF
        have hxF_inX : xF ∈ ShiftX := by
          intro i j
          by_cases h0 : 0 ≤ i ∧ i < (m : ℤ)
          · let cf : Fin m := ⟨i.toNat, by omega⟩
            let jf := modFin l hl j
            have hnext_j : modFin l hl (j + 1) = ⟨(jf.val + 1) % l, Nat.mod_lt _ hl⟩ := by
              rw [← modFin_nat l hl (jf.val + 1)]; push_cast
              exact (modFin_add_modFin l hl j 1).symm
            have hval_here : xF (i, j) =
                (if hc0 : cf.val = 0 then sW jf else mid ⟨cf.val - 1, by omega⟩ jf,
                 (colData cf).1 jf, Fin.castLE (MMat_le_MMax _ _ _ _) ((colData cf).2 jf)) :=
              fineToX_of_mem hl mid colData h0
            have hlblR : (xF (i + 1, j)).1 =
                if h1 : cf.val + 1 = m then tW jf else mid ⟨cf.val, by omega⟩ jf := by
              dsimp only [xF]
              by_cases h1 : cf.val + 1 = m
              · have him : i + 1 = (m : ℤ) := by dsimp [cf] at h1; omega
                rw [him, fineToX_of_eq_m hl mid colData j]
                simp only [h1, ↓reduceDIte, jf]
              · have h0' : 0 ≤ i + 1 ∧ i + 1 < (m : ℤ) := by dsimp [cf] at h1; omega
                rw [fineToX_of_mem hl mid colData h0']
                have hne : (i + 1).toNat ≠ 0 := by omega
                have hidx : (⟨(i + 1).toNat - 1, by omega⟩ : Fin (m - 1)) = ⟨cf.val, by omega⟩ := by
                  ext; dsimp [cf]; omega
                simp only [h1, hne, ↓reduceDIte, hidx, jf]
            have hstU : (xF (i, j + 1)).2.1 = (colData cf).1 ⟨(jf.val + 1) % l, Nat.mod_lt _ hl⟩ := by
              dsimp only [xF]
              rw [fineToX_of_mem hl mid colData h0]
              dsimp only; rw [hnext_j]
            rw [hval_here, hlblR, hstU]
            simpa [Fin.val_castLE] using ((colData cf).2 jf).isLt
          · dsimp only [xF]
            by_cases him : i = (m : ℤ)
            · rw [him, fineToX_of_eq_m hl mid colData j]; exact MMat_pos _ _ _ _
            · have hout : i < 0 ∨ i > (m : ℤ) := by omega
              rcases hout with hlt | hgt
              · rw [fineToX_of_lt_zero hl mid colData hlt]; exact MMat_pos _ _ _ _
              · rw [fineToX_of_gt_m hl mid colData hgt]; exact MMat_pos _ _ _ _
        have hzMem : z ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) := by
          refine ⟨?_, trivial⟩
          change (block2 a b ha hb).symm (fun p => (z p).1) ∈ ShiftX
          rw [hxF_eq]; exact hxF_inX
        refine ⟨hzMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · funext ⟨I, J⟩
          apply Prod.ext
          · funext ⟨ik, jk⟩
            simp only [z, shift2, block2, Equiv.coe_fn_mk]
            have hadd : (b : ℤ) * (J + (n : ℤ)) + (jk : ℤ) =
                ((b : ℤ) * J + (jk : ℤ)) + (l : ℤ) := by dsimp [l]; push_cast; ring
            rw [add_zero, hadd]
            exact fineToX_periodic hl mid colData _ _
          · dsimp only [z, shift2, cCfg, fineToC]
            have hmf : modFin n hn (J + (n : ℤ)) = modFin n hn J := by
              simpa using modFin_add_mul n hn J 1
            rw [add_zero, hmf]
        · intro I hI J
          dsimp only [z, cCfg, fineToC]
          have h : ¬ (0 ≤ I ∧ I < (Nstar : ℤ)) := by omega
          simp only [h, ↓reduceDIte]
        · intro I hI J
          dsimp only [z, cCfg, fineToC]
          have h : ¬ (0 ≤ I ∧ I < (Nstar : ℤ)) := by omega
          simp only [h, ↓reduceDIte]
        · intro i hi j; rw [hxF_eq]; exact fineToX_of_lt_zero hl mid colData hi
        · intro i hi j; rw [hxF_eq]; exact fineToX_of_gt_m hl mid colData hi
        · intro j; rw [hxF_eq]; exact fineToX_of_eq_m hl mid colData j
        · intro j; rw [hxF_eq]; dsimp only [xF]
          have h0m : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (m : ℤ) := ⟨le_rfl, by exact_mod_cast hm⟩
          rw [fineToX_of_mem hl mid colData h0m]
          simp [sW]; rfl⟩
  let eStripFine : StripType (Nstar := Nstar) ha hb hn c₀ α β ≃ FineDataTy (m := m) hl Nstar n C sW tW :=
    { toFun := toFine
      invFun := ofFine
      left_inv := fun ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩ => by
        apply Subtype.ext
        funext ⟨I, J⟩
        have hzPer_mod : z (I, ((modFin n hn J).val : ℤ)) = z (I, J) :=
          periodic_int_modFin (fun y => z (I, y)) n hn (fun y => by simpa [shift2] using congr_fun hzPer (I, y)) J
        apply Prod.ext
        · let xF := (block2 a b ha hb).symm (fun p => (z p).1)
          have hxPer_mod : ∀ i j : ℤ, xF (i, ((modFin l hl j).val : ℤ)) = xF (i, j) := by
            intro i j
            refine periodic_int_modFin (fun y => xF (i, y)) l hl (fun y => ?_) j
            have h1 : shift2 (0, (n : ℤ)) (fun p => (z p).1) = (fun p => (z p).1) := by
              funext p; exact congr_arg Prod.fst (congr_fun hzPer p)
            have h2 := congr_arg (block2 a b ha hb).symm h1
            rw [block2_symm_shift] at h2
            simpa [xF, shift2, l] using congr_fun h2 (i, y)
          funext ⟨ik, jk⟩
          have hbl : (z (I, J)).1 (ik, jk) = xF ((a : ℤ) * I + (ik : ℤ), (b : ℤ) * J + (jk : ℤ)) :=
            (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (I, J)) (ik, jk)).symm
          rw [hbl]
          dsimp only [ofFine, block2, Equiv.coe_fn_mk]
          set i := (a : ℤ) * I + (ik : ℤ)
          set j := (b : ℤ) * J + (jk : ℤ)
          by_cases h0 : 0 ≤ i ∧ i < (m : ℤ)
          · rw [fineToX_of_mem hl _ _ h0]
            have hi_nat : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg h0.1
            rw [← hxPer_mod i j]
            apply Prod.ext
            · dsimp only [toFine]
              split_ifs with hi0
              · have hi_eq : i = 0 := by omega
                rw [hi_eq, hxPer_mod 0 j]
                exact (hx0 j).symm
              · have hsub : ((i.toNat - 1 : ℕ) : ℤ) + 1 = i := by omega
                rw [hsub]
            · apply Prod.ext
              · dsimp only [toFine]; rw [hi_nat]
              · apply Fin.ext; dsimp only [toFine, Fin.val_castLE]; rw [hi_nat]
          · by_cases him : i = (m : ℤ)
            · rw [him, fineToX_of_eq_m hl _ _ j]; exact (hxm j).symm
            · have hout : i < 0 ∨ i > (m : ℤ) := by omega
              rcases hout with hlt | hgt
              · rw [fineToX_of_lt_zero hl _ _ hlt]; exact (hxlo i hlt j).symm
              · rw [fineToX_of_gt_m hl _ _ hgt]; exact (hxhi i hgt j).symm
        · dsimp only [ofFine]
          unfold fineToC
          by_cases hI : 0 ≤ I ∧ I < (Nstar : ℤ)
          · simp only [hI, and_self, ↓reduceDIte]
            have hI_nat : ((I.toNat : ℕ) : ℤ) = I := Int.toNat_of_nonneg hI.1
            dsimp only [toFine]
            rw [hI_nat]
            exact congr_arg Prod.snd hzPer_mod
          · simp only [hI, ↓reduceDIte]
            have hout : I < 0 ∨ I ≥ (Nstar : ℤ) := by omega
            rcases hout with hlt | hge
            · exact (hzClo I hlt J).symm
            · exact (hzChi I hge J).symm
      right_inv := fun ⟨cData, ⟨mid, colData⟩⟩ => by
        apply Prod.ext
        · funext ⟨I, J⟩
          change fineToC hn c₀ cData ((I.val : ℤ), (J.val : ℤ)) = cData (I, J)
          unfold fineToC
          have hI : 0 ≤ (I.val : ℤ) ∧ (I.val : ℤ) < (Nstar : ℤ) := ⟨by positivity, by exact_mod_cast I.isLt⟩
          simp only [hI, and_self, ↓reduceDIte]
          congr 1; apply Prod.ext
          · ext; simp
          · rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt J.isLt
        · have hsymm : (block2 a b ha hb).symm (block2 a b ha hb (fineToX hl (sW := sW) (tW := tW) mid colData)) =
              fineToX hl (sW := sW) (tW := tW) mid colData :=
            Equiv.symm_apply_apply (block2 a b ha hb) _
          have hmid : (fun (c : Fin (m - 1)) (j : Fin l) =>
              ((block2 a b ha hb).symm (block2 a b ha hb (fineToX hl (sW := sW) (tW := tW) mid colData))
                ((c.val : ℤ) + 1, (j.val : ℤ))).1) = mid := by
            rw [hsymm]
            funext c j
            have hc : 0 ≤ (c.val : ℤ) + 1 ∧ (c.val : ℤ) + 1 < (m : ℤ) := by
              have := c.isLt; constructor <;> omega
            rw [fineToX_of_mem hl mid colData hc]
            have hne0 : ((c.val : ℤ) + 1).toNat ≠ 0 := by omega
            have hj : modFin l hl (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            have hc' : (⟨((c.val : ℤ) + 1).toNat - 1, by omega⟩ : Fin (m - 1)) = c := by ext; dsimp only; omega
            simp only [hne0, ↓reduceDIte, hj, hc']
          dsimp only [toFine, ofFine]
          have hheq : ∀ {f₁ f₂ : Fin (m - 1) → Fin l → Fin 4} (hf : f₁ = f₂)
              (g₁ : ∀ c : Fin m, Σ p : Fin l → Fin 4, ∀ j : Fin l,
                Fin (MMat (if h0 : c.val = 0 then sW j else f₁ ⟨c.val - 1, by omega⟩ j)
                          (if h1 : c.val + 1 = m then tW j else f₁ ⟨c.val, by omega⟩ j)
                          (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩)))
              (g₂ : ∀ c : Fin m, Σ p : Fin l → Fin 4, ∀ j : Fin l,
                Fin (MMat (if h0 : c.val = 0 then sW j else f₂ ⟨c.val - 1, by omega⟩ j)
                          (if h1 : c.val + 1 = m then tW j else f₂ ⟨c.val, by omega⟩ j)
                          (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩))),
              (∀ c, (g₁ c).1 = (g₂ c).1 ∧ ∀ j, ((g₁ c).2 j).val = ((g₂ c).2 j).val) →
              HEq g₁ g₂ := by
            intro f₁ f₂ hf g₁ g₂ h; subst hf
            refine heq_of_eq (funext fun c => ?_)
            rcases hg1 : g₁ c with ⟨p₁, e₁⟩; rcases hg2 : g₂ c with ⟨p₂, e₂⟩
            have ⟨hp, he⟩ := h c
            rw [hg1, hg2] at hp he
            dsimp only at hp he
            subst hp
            exact congr_arg (Sigma.mk p₁) (funext fun j => Fin.ext (he j))
          refine Sigma.ext hmid (hheq hmid _ _ fun c => ?_)
          have hc : 0 ≤ (c.val : ℤ) ∧ (c.val : ℤ) < (m : ℤ) := ⟨by positivity, by exact_mod_cast c.isLt⟩
          constructor
          · funext j
            dsimp only
            rw [hsymm, fineToX_of_mem hl mid colData hc]
            have hj : modFin l hl (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            have hc' : (⟨(c.val : ℤ).toNat, by omega⟩ : Fin m) = c := by ext; simp
            dsimp only; rw [hj]
            exact congr_arg (fun c' : Fin m => (colData c').1 j) hc'
          · intro j
            dsimp only
            rw [hsymm, fineToX_of_mem hl mid colData hc]
            have hj : modFin l hl (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            have hc' : (⟨(c.val : ℤ).toNat, by omega⟩ : Fin m) = c := by ext; simp
            dsimp only; rw [Fin.val_castLE, hj]
            exact congr_arg (fun c' : Fin m => ((colData c').2 j).val) hc' }
  exact ⟨eStripFine, hcardFine⟩

private def padL {B : Type*} (r : ℕ) (b₀ : B) (wL : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) : Config2 B :=
  fun ⟨X, Y⟩ =>
    if hX : -(r : ℤ) ≤ X ∧ X ≤ (r : ℤ) then
      if hY : -(r : ℤ) ≤ Y ∧ Y ≤ (r : ℤ) then
        wL ⟨(Y + r).toNat, by omega⟩ ⟨(X + r).toNat, by omega⟩
      else b₀
    else b₀

private def padR {B : Type*} (r : ℕ) (b₀ : B) (wR : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) : Config2 B :=
  fun ⟨X, Y⟩ =>
    if hX : (r : ℤ) + 1 ≤ X ∧ X ≤ 3 * (r : ℤ) + 1 then
      if hY : -(r : ℤ) ≤ Y ∧ Y ≤ (r : ℤ) then
        wR ⟨(Y + r).toNat, by omega⟩ ⟨(X - (r + 1)).toNat, by omega⟩
      else b₀
    else b₀

private def GoodL {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {C B : Type*}
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B))
    (r : ℕ) (c₀ : C) (b₀ : B)
    (wL : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) (α₀ : Fin b → Fin 4) : Prop :=
  (∀ X : ℤ, -2 * (r : ℤ) ≤ X → X < 0 →
    Ψ.invMap.toFun (padL r b₀ wL) (X, 0) = (fun _ => defaultSymX, c₀)) ∧
  (∀ k : Fin b,
    ((Ψ.invMap.toFun (padL r b₀ wL) (0, 0)).1 (⟨0, ha⟩, k)).1 = α₀ k)

private def GoodR {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {C B : Type*}
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B))
    (r : ℕ) (c₀ : C) (b₀ : B)
    (wR : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) (β₀ : Fin b → Fin 4) : Prop :=
  ((Ψ.invMap.toFun (padR r b₀ wR) (((2 * r + 1 : ℕ) : ℤ), 0)).2 = c₀) ∧
  (∀ (i : Fin a) (k : Fin b),
    (Ψ.invMap.toFun (padR r b₀ wR) (((2 * r + 1 : ℕ) : ℤ), 0)).1 (i, k) =
      if i.val = 0 then (β₀ k, 0, ⟨0, MMax_pos⟩) else defaultSymX) ∧
  (∀ X : ℤ, ((2 * r + 1 : ℕ) : ℤ) < X → X ≤ ((2 * r + 1 : ℕ) : ℤ) + 2 * (r : ℤ) →
    Ψ.invMap.toFun (padR r b₀ wR) (X, 0) = (fun _ => defaultSymX, c₀))

private noncomputable def strip_equiv_bands
    {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {C B : Type*} (c₀ : C)
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B))
    (α β : Fin n → (Fin b → Fin 4)) :
    let r := max Ψ.toMap.radius Ψ.invMap.radius
    let b₀ := Ψ.toMap.toFun (fun _ => (fun _ => defaultSymX, c₀)) (0, 0)
    StripType (Nstar := 2 * r + 1) ha hb hn c₀ α β ≃
      ({ u : Fin n → (Fin (2 * r + 1) → B) // ∀ j : Fin n,
          GoodL ha hb Ψ r c₀ b₀
            (fun k : Fin (2 * r + 1) => u (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (α j) } ×
       { v : Fin n → (Fin (2 * r + 1) → B) // ∀ j : Fin n,
          GoodR ha hb Ψ r c₀ b₀
            (fun k : Fin (2 * r + 1) => v (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (β j) }) := by
  intro r b₀
  have hr_fwd : Ψ.toMap.radius ≤ r := le_max_left _ _
  have hr_inv : Ψ.invMap.radius ≤ r := le_max_right _ _
  let Nstar : ℕ := 2 * r + 1
  let m : ℕ := a * Nstar
  let l : ℕ := b * n
  have hl : 0 < l := Nat.mul_pos hb hn
  let sW : Fin l → Fin 4 := flatWord hb α
  let tW : Fin l → Fin 4 := flatWord hb β
  let zLeft : Config2 ((Fin a × Fin b → SymX) × C) := fun _ => (fun _ => defaultSymX, c₀)
  have hzLeft_mem : zLeft ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) := by
    refine ⟨?_, trivial⟩
    change (block2 a b ha hb).symm (fun _ _ => defaultSymX) ∈ ShiftX
    intro x y
    simpa [block2_symm_apply, defaultSymX] using MMat_pos 0 0 0 0
  have hPsi_zLeft : Ψ.toMap.toFun zLeft = fun _ => b₀ := by
    funext ⟨X, Y⟩
    have hsh : shift2 (X, Y) zLeft = zLeft := rfl
    have h1 := congr_fun (Ψ.toMap.shift_eq (X, Y) zLeft hzLeft_mem) (0, 0)
    rw [hsh] at h1
    simpa [b₀, shift2] using h1.symm
  have hPsiInv_b0 : Ψ.invMap.toFun (fun _ => b₀) = zLeft := by
    rw [← hPsi_zLeft]; exact Ψ.left_inv zLeft hzLeft_mem
  let assembleB (u v : Fin n → (Fin (2 * r + 1) → B)) : Config2 B :=
    fun ⟨X, Y⟩ =>
      let jf := modFin n hn Y
      if hL : -(r : ℤ) ≤ X ∧ X ≤ (r : ℤ) then
        u jf ⟨(X + r).toNat, by omega⟩
      else if hR : (r : ℤ) + 1 ≤ X ∧ X ≤ 3 * (r : ℤ) + 1 then
        v jf ⟨(X - (r + 1)).toNat, by omega⟩
      else b₀
  have hassemble_per : ∀ u v, shift2 (0, (n : ℤ)) (assembleB u v) = assembleB u v := by
    intro u v; funext ⟨X, Y⟩
    dsimp only [shift2, assembleB]
    have hmf : modFin n hn (Y + (n : ℤ)) = modFin n hn Y := by
      simpa using modFin_add_mul n hn Y 1
    rw [add_zero, hmf]
  have hassemble_left_agree : ∀ u v (Y : ℤ) (X : ℤ),
      -2 * (r : ℤ) ≤ X → X ≤ 0 →
      AgreeOnBox2 Ψ.invMap.radius (X, 0) (shift2 (0, Y) (assembleB u v))
        (padL r b₀ (fun k : Fin (2 * r + 1) => u (modFin n hn (((modFin n hn Y).val : ℤ) + (k.val : ℤ) - (r : ℤ))))) := by
    intro u v Y X hXlo hXhi dx dy hdx hdy
    have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
    have hdy' : |dy| ≤ (r : ℤ) := le_trans hdy (by exact_mod_cast hr_inv)
    have hdy_lo : -(r : ℤ) ≤ dy := (abs_le.mp hdy').1
    have hdy_hi : dy ≤ (r : ℤ) := (abs_le.mp hdy').2
    have hXdx_hi : X + dx ≤ (r : ℤ) := by linarith [(abs_le.mp hdx').2]
    dsimp only [shift2, assembleB, padL]
    rw [zero_add, add_zero]
    split_ifs <;> try omega
    · congr 1
      rw [add_sub_assoc, modFin_add_modFin]
      have hnat : ((dy + (r : ℤ)).toNat : ℤ) = dy + (r : ℤ) := Int.toNat_of_nonneg (by omega)
      rw [hnat]; congr 1; ring
    · rfl
  have hassemble_right_agree : ∀ u v (Y : ℤ) (X : ℤ),
      (Nstar : ℤ) ≤ X → X ≤ (Nstar : ℤ) + 2 * (r : ℤ) →
      AgreeOnBox2 Ψ.invMap.radius (X, 0) (shift2 (0, Y) (assembleB u v))
        (padR r b₀ (fun k : Fin (2 * r + 1) => v (modFin n hn (((modFin n hn Y).val : ℤ) + (k.val : ℤ) - (r : ℤ))))) := by
    intro u v Y X hXlo hXhi dx dy hdx hdy
    have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
    have hdy' : |dy| ≤ (r : ℤ) := le_trans hdy (by exact_mod_cast hr_inv)
    have hdy_lo : -(r : ℤ) ≤ dy := (abs_le.mp hdy').1
    have hdy_hi : dy ≤ (r : ℤ) := (abs_le.mp hdy').2
    have hXdx_lo : (r : ℤ) + 1 ≤ X + dx := by dsimp [Nstar] at hXlo; linarith [(abs_le.mp hdx').1]
    dsimp only [shift2, assembleB, padR]
    rw [zero_add, add_zero]
    split_ifs <;> try omega
    · congr 1
      rw [add_sub_assoc, modFin_add_modFin]
      have hnat : ((dy + (r : ℤ)).toNat : ℤ) = dy + (r : ℤ) := Int.toNat_of_nonneg (by omega)
      rw [hnat]; congr 1; ring
    · rfl
  have hw_assemble_of_strip :
      ∀ (z : StripType (Nstar := Nstar) ha hb hn c₀ α β),
        let w := Ψ.toMap.toFun z.1
        assembleB (fun j c => w ((c.val : ℤ) - (r : ℤ), (j.val : ℤ)))
                  (fun j c => w ((c.val : ℤ) + (r : ℤ) + 1, (j.val : ℤ))) = w := by
    intro ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, _, _⟩
    dsimp only
    let w := Ψ.toMap.toFun z
    have hwPer : shift2 (0, (n : ℤ)) w = w := by
      dsimp [w]; rw [← Ψ.toMap.shift_eq (0, (n : ℤ)) z hzMem, hzPer]
    have hwPer_mod : ∀ X Y : ℤ, w (X, ((modFin n hn Y).val : ℤ)) = w (X, Y) :=
      fun X Y => periodic_int_modFin (fun y => w (X, y)) n hn (fun y => by simpa [shift2] using congr_fun hwPer (X, y)) Y
    funext ⟨X, Y⟩
    dsimp only [assembleB]
    split_ifs with hL hR
    · have hX : ((X + (r : ℤ)).toNat : ℤ) - (r : ℤ) = X := by omega
      rw [hX]; exact hwPer_mod X Y
    · have hX : ((X - ((r : ℤ) + 1)).toNat : ℤ) + (r : ℤ) + 1 = X := by omega
      rw [hX]; exact hwPer_mod X Y
    · have hout : X < -(r : ℤ) ∨ X > 3 * (r : ℤ) + 1 := by omega
      rcases hout with hlt | hgt
      · have hbox : AgreeOnBox2 Ψ.toMap.radius (X, Y) z zLeft := by
          intro dx dy hdx hdy
          have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_fwd)
          have hXdx : X + dx < 0 := by linarith [(abs_le.mp hdx').2]
          apply Prod.ext
          · funext ⟨ik, jk⟩
            have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X + dx, Y + dy)) (ik, jk)
            rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk, zLeft]
            have hfine : (a : ℤ) * (X + dx) + (ik : ℤ) < 0 := by
              have hik : (ik : ℤ) < a := by exact_mod_cast ik.isLt
              nlinarith
            exact hxlo _ hfine _
          · exact hzClo (X + dx) hXdx (Y + dy)
        have := Ψ.toMap.local_eq z hzMem zLeft hzLeft_mem (X, Y) hbox
        rw [hPsi_zLeft] at this; exact this.symm
      · have hbox : AgreeOnBox2 Ψ.toMap.radius (X, Y) z zLeft := by
          intro dx dy hdx hdy
          have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_fwd)
          have hXdx : (Nstar : ℤ) < X + dx := by dsimp [Nstar]; linarith [(abs_le.mp hdx').1]
          apply Prod.ext
          · funext ⟨ik, jk⟩
            have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X + dx, Y + dy)) (ik, jk)
            rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk, zLeft]
            have hfine : (a : ℤ) * (X + dx) + (ik : ℤ) > ((a * Nstar : ℕ) : ℤ) := by
              have hik : (0 : ℤ) ≤ ik := by positivity
              push_cast; nlinarith
            exact hxhi _ hfine _
          · exact hzChi (X + dx) (le_of_lt hXdx) (Y + dy)
        have := Ψ.toMap.local_eq z hzMem zLeft hzLeft_mem (X, Y) hbox
        rw [hPsi_zLeft] at this; exact this.symm
  refine
    { toFun := fun ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩ =>
        let w := Ψ.toMap.toFun z
        let u : Fin n → (Fin (2 * r + 1) → B) := fun j c => w ((c.val : ℤ) - (r : ℤ), (j.val : ℤ))
        let v : Fin n → (Fin (2 * r + 1) → B) := fun j c => w ((c.val : ℤ) + (r : ℤ) + 1, (j.val : ℤ))
        have hw_eq : assembleB u v = w :=
          hw_assemble_of_strip ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩
        have hinv_eq : ∀ X Y : ℤ, Ψ.invMap.toFun (shift2 (0, Y) (assembleB u v)) (X, 0) = z (X, Y) := by
          intro X Y
          rw [hw_eq, Ψ.invMap.shift_eq (0, Y) w trivial]
          have h1 := congr_fun (Ψ.left_inv z hzMem) (X, Y)
          simpa [w, shift2] using h1
        (⟨u, fun j => by
            have hjmod : modFin n hn (j.val : ℤ) = j := by
              rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            constructor
            · intro X hXlo hXhi
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
                (hassemble_left_agree u v (j.val : ℤ) X hXlo (le_of_lt hXhi))
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq X (j.val : ℤ)]
              apply Prod.ext
              · funext ⟨ik, jk⟩
                have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X, (j.val : ℤ))) (ik, jk)
                rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk]
                have hfine : (a : ℤ) * X + (ik : ℤ) < 0 := by
                  have hik : (ik : ℤ) < a := by exact_mod_cast ik.isLt
                  nlinarith
                exact hxlo _ hfine _
              · exact hzClo X hXhi (j.val : ℤ)
            · intro k
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial (0, 0)
                (hassemble_left_agree u v (j.val : ℤ) 0 (by omega) le_rfl)
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq 0 (j.val : ℤ)]
              have hbl : (z (0, (j.val : ℤ))).1 (⟨0, ha⟩, k) =
                  (block2 a b ha hb).symm (fun p => (z p).1) ((a : ℤ) * 0 + (0 : ℕ), (b : ℤ) * (j.val : ℤ) + (k : ℤ)) :=
                (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (0, (j.val : ℤ))) (⟨0, ha⟩, k)).symm
              rw [hbl]
              have h0 : (a : ℤ) * 0 + (0 : ℕ) = 0 := by simp
              rw [h0, hx0, flatWord_block hb hn α (j.val : ℤ) k, hjmod]⟩,
         ⟨v, fun j => by
            have hjmod : modFin n hn (j.val : ℤ) = j := by
              rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            refine ⟨?_, ?_, ?_⟩
            · have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
                (hassemble_right_agree u v (j.val : ℤ) (Nstar : ℤ) le_rfl (by omega))
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq (Nstar : ℤ) (j.val : ℤ)]
              exact hzChi (Nstar : ℤ) le_rfl (j.val : ℤ)
            · intro i k
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
                (hassemble_right_agree u v (j.val : ℤ) (Nstar : ℤ) le_rfl (by omega))
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq (Nstar : ℤ) (j.val : ℤ)]
              have hbl : (z ((Nstar : ℤ), (j.val : ℤ))).1 (i, k) =
                  (block2 a b ha hb).symm (fun p => (z p).1) ((a : ℤ) * (Nstar : ℤ) + (i : ℤ), (b : ℤ) * (j.val : ℤ) + (k : ℤ)) :=
                (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) ((Nstar : ℤ), (j.val : ℤ))) (i, k)).symm
              rw [hbl]
              by_cases hi0 : i.val = 0
              · rw [if_pos hi0, hi0]
                have hm_eq : (a : ℤ) * (Nstar : ℤ) + (0 : ℕ) = ((a * Nstar : ℕ) : ℤ) := by push_cast; ring
                rw [hm_eq, hxm, flatWord_block hb hn β (j.val : ℤ) k, hjmod]
              · rw [if_neg hi0]
                have hgt : (a : ℤ) * (Nstar : ℤ) + (i.val : ℤ) > ((a * Nstar : ℕ) : ℤ) := by push_cast; omega
                exact hxhi _ hgt _
            · intro X hXlo hXhi
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
                (hassemble_right_agree u v (j.val : ℤ) X (le_of_lt hXlo) hXhi)
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq X (j.val : ℤ)]
              apply Prod.ext
              · funext ⟨ik, jk⟩
                have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X, (j.val : ℤ))) (ik, jk)
                rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk]
                have hgt : (a : ℤ) * X + (ik : ℤ) > ((a * Nstar : ℕ) : ℤ) := by
                  have hik : (0 : ℤ) ≤ ik := by positivity
                  push_cast; nlinarith
                exact hxhi _ hgt _
              · exact hzChi X (le_of_lt hXlo) (j.val : ℤ)⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        let w := assembleB u v
        let z := Ψ.invMap.toFun w
        have hzMem : z ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) :=
          Ψ.invMap.mapsTo w trivial
        have hzPer : shift2 (0, (n : ℤ)) z = z := by
          dsimp [z]; rw [← Ψ.invMap.shift_eq (0, (n : ℤ)) w trivial, hassemble_per]
        have hfarL : ∀ X < -2 * (r : ℤ), ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          have hbox : AgreeOnBox2 Ψ.invMap.radius (X, Y) w (fun _ => b₀) := by
            intro dx dy hdx hdy
            have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
            have hlt : X + dx < -(r : ℤ) := by linarith [(abs_le.mp hdx').2]
            have h1 : ¬ (-(r : ℤ) ≤ X + dx ∧ X + dx ≤ (r : ℤ)) := by omega
            have h2 : ¬ ((r : ℤ) + 1 ≤ X + dx ∧ X + dx ≤ 3 * (r : ℤ) + 1) := by omega
            dsimp only [w, assembleB]
            rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
                dite_eq_right_iff.mpr (fun h => absurd h h2)]
          have := Ψ.invMap.local_eq w trivial (fun _ => b₀) trivial (X, Y) hbox
          rw [hPsiInv_b0] at this; exact this
        have hfarR : ∀ X > (Nstar : ℤ) + 2 * (r : ℤ), ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          have hbox : AgreeOnBox2 Ψ.invMap.radius (X, Y) w (fun _ => b₀) := by
            intro dx dy hdx hdy
            have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
            have hgt : 3 * (r : ℤ) + 1 < X + dx := by dsimp [Nstar] at hX; linarith [(abs_le.mp hdx').1]
            have h1 : ¬ (-(r : ℤ) ≤ X + dx ∧ X + dx ≤ (r : ℤ)) := by omega
            have h2 : ¬ ((r : ℤ) + 1 ≤ X + dx ∧ X + dx ≤ 3 * (r : ℤ) + 1) := by omega
            dsimp only [w, assembleB]
            rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
                dite_eq_right_iff.mpr (fun h => absurd h h2)]
          have := Ψ.invMap.local_eq w trivial (fun _ => b₀) trivial (X, Y) hbox
          rw [hPsiInv_b0] at this; exact this
        have hnearL : ∀ X Y : ℤ, -2 * (r : ℤ) ≤ X → X < 0 → z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X Y hXlo hXhi
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) (X, 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
            (hassemble_left_agree u v Y X hXlo (le_of_lt hXhi))
          have hgood := (hu (modFin n hn Y)).1 X hXlo hXhi
          simpa [z, w, shift2] using hsh.symm.trans (hloc.trans hgood)
        have hnearR : ∀ X Y : ℤ, (Nstar : ℤ) < X → X ≤ (Nstar : ℤ) + 2 * (r : ℤ) → z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X Y hXlo hXhi
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) (X, 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
            (hassemble_right_agree u v Y X (le_of_lt hXlo) hXhi)
          have hgood := (hv (modFin n hn Y)).2.2 X hXlo hXhi
          simpa [z, w, shift2] using hsh.symm.trans (hloc.trans hgood)
        have hcolL : ∀ Y : ℤ, ∀ k : Fin b, ((z (0, Y)).1 (⟨0, ha⟩, k)).1 = α (modFin n hn Y) k := by
          intro Y k
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) (0, 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial (0, 0)
            (hassemble_left_agree u v Y 0 (by omega) le_rfl)
          have hgood := (hu (modFin n hn Y)).2 k
          have hz0 : z (0, Y) = Ψ.invMap.toFun (padL r b₀ (fun k' : Fin (2 * r + 1) =>
              u (modFin n hn (((modFin n hn Y).val : ℤ) + (k'.val : ℤ) - (r : ℤ))))) (0, 0) := by
            simpa [z, w, shift2] using hsh.symm.trans hloc
          rw [hz0]; exact hgood
        have hcolR_C : ∀ Y : ℤ, (z ((Nstar : ℤ), Y)).2 = c₀ := by
          intro Y
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) ((Nstar : ℤ), 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
            (hassemble_right_agree u v Y (Nstar : ℤ) le_rfl (by omega))
          have hgood := (hv (modFin n hn Y)).1
          have hzN : z ((Nstar : ℤ), Y) = Ψ.invMap.toFun (padR r b₀ (fun k' : Fin (2 * r + 1) =>
              v (modFin n hn (((modFin n hn Y).val : ℤ) + (k'.val : ℤ) - (r : ℤ))))) ((Nstar : ℤ), 0) := by
            simpa [z, w, shift2] using hsh.symm.trans hloc
          rw [hzN]; exact hgood
        have hcolR_X : ∀ Y : ℤ, ∀ (i : Fin a) (k : Fin b),
            (z ((Nstar : ℤ), Y)).1 (i, k) = if i.val = 0 then (β (modFin n hn Y) k, 0, ⟨0, MMax_pos⟩) else defaultSymX := by
          intro Y i k
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) ((Nstar : ℤ), 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
            (hassemble_right_agree u v Y (Nstar : ℤ) le_rfl (by omega))
          have hgood := (hv (modFin n hn Y)).2.1 i k
          have hzN : z ((Nstar : ℤ), Y) = Ψ.invMap.toFun (padR r b₀ (fun k' : Fin (2 * r + 1) =>
              v (modFin n hn (((modFin n hn Y).val : ℤ) + (k'.val : ℤ) - (r : ℤ))))) ((Nstar : ℤ), 0) := by
            simpa [z, w, shift2] using hsh.symm.trans hloc
          rw [hzN]; exact hgood
        have hallL : ∀ X < 0, ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          by_cases h : X < -2 * (r : ℤ)
          · exact hfarL X h Y
          · exact hnearL X Y (by omega) hX
        have hallR : ∀ X > (Nstar : ℤ), ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          by_cases h : X > (Nstar : ℤ) + 2 * (r : ℤ)
          · exact hfarR X h Y
          · exact hnearR X Y hX (by omega)
        ⟨z, hzMem, hzPer,
         fun I hI J => congr_arg Prod.snd (hallL I hI J),
         fun I hI J => by
           by_cases hEq : I = (Nstar : ℤ)
           · subst hEq; exact hcolR_C J
           · exact congr_arg Prod.snd (hallR I (by omega) J),
         fun i hi j => by
           rw [block2_symm_apply]
           have hdiv : i / (a : ℤ) < 0 := Int.ediv_lt_of_lt_mul (by exact_mod_cast ha) (by omega)
           exact congr_fun (congr_arg Prod.fst (hallL _ hdiv _)) _,
         fun i hi j => by
           rw [block2_symm_apply]
           have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
           have hm_eq : ((a * Nstar : ℕ) : ℤ) = (a : ℤ) * (Nstar : ℤ) := by push_cast; rfl
           have hdiv_ge : (Nstar : ℤ) ≤ i / (a : ℤ) := by
             have : (Nstar : ℤ) * (a : ℤ) ≤ i := by rw [hm_eq] at hi; linarith
             have := Int.ediv_le_ediv ha0 this
             rwa [Int.mul_ediv_cancel _ (ne_of_gt ha0)] at this
           by_cases hEq : i / (a : ℤ) = (Nstar : ℤ)
           · rw [hEq]
             have hrem_pos : (i % (a : ℤ)).toNat ≠ 0 := by
               have hdivmod := Int.mul_ediv_add_emod i a
               rw [hEq] at hdivmod
               have h0 := Int.emod_nonneg i (ne_of_gt ha0)
               rw [hm_eq] at hi
               have hrem_gt : 0 < i % (a : ℤ) := by linarith
               omega
             rw [hcolR_X _ _ _, if_neg hrem_pos]
           · exact congr_fun (congr_arg Prod.fst (hallR _ (lt_of_le_of_ne hdiv_ge (Ne.symm hEq)) _)) _,
         fun j => by
           rw [block2_symm_apply]
           have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
           have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
           have hdiv : ((a * Nstar : ℕ) : ℤ) / (a : ℤ) = (Nstar : ℤ) := by
             push_cast; rw [mul_comm, Int.mul_ediv_cancel _ (ne_of_gt ha0)]
           have hmod : ((a * Nstar : ℕ) : ℤ) % (a : ℤ) = 0 := by
             push_cast; rw [Int.mul_emod_right]
           rw [hdiv]
           have h0 : (((a * Nstar : ℕ) : ℤ) % (a : ℤ)).toNat = 0 := by rw [hmod]; rfl
           rw [hcolR_X _ _ _, if_pos h0]
           have hj_eq : j = (b : ℤ) * (j / (b : ℤ)) + ((j % (b : ℤ)).toNat : ℤ) := by
             rw [Int.toNat_of_nonneg (Int.emod_nonneg j (ne_of_gt hb0))]
             exact (Int.mul_ediv_add_emod j b).symm
           have hfw : β (modFin n hn (j / (b : ℤ)))
               ⟨(j % (b : ℤ)).toNat, by
                 have h1 := Int.emod_nonneg j (ne_of_gt hb0)
                 have h2 := Int.emod_lt_of_pos j hb0; omega⟩ =
               flatWord hb β (modFin (b * n) (Nat.mul_pos hb hn) j) := by
             conv_rhs => rw [hj_eq]
             exact (flatWord_block hb hn β (j / (b : ℤ)) _).symm
           dsimp only
           rw [hfw],
         fun j => by
           rw [block2_symm_apply]
           have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
           have h0 : (0 : ℤ) / (a : ℤ) = 0 := Int.zero_ediv _
           rw [h0]
           have hfin0 : (⟨((0 : ℤ) % (a : ℤ)).toNat, by
               have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
               have h1 := Int.emod_nonneg 0 (ne_of_gt ha0)
               have h2 := Int.emod_lt_of_pos 0 ha0
               omega⟩ : Fin a) = ⟨0, ha⟩ := by ext; simp
           rw [hfin0, hcolL]
           have hj_eq : j = (b : ℤ) * (j / (b : ℤ)) + ((j % (b : ℤ)).toNat : ℤ) := by
             rw [Int.toNat_of_nonneg (Int.emod_nonneg j (ne_of_gt hb0))]
             exact (Int.mul_ediv_add_emod j b).symm
           conv_rhs => rw [hj_eq]
           exact (flatWord_block hb hn α (j / (b : ℤ)) _).symm⟩
      left_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext
        dsimp only
        rw [hw_assemble_of_strip ⟨z, hz⟩]
        exact Ψ.left_inv z hz.1
      right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have hr_inv_eq := Ψ.right_inv (assembleB u v) trivial
        apply Prod.ext <;> apply Subtype.ext <;> funext j c
        · dsimp only
          rw [hr_inv_eq]
          have hL : -(r : ℤ) ≤ (c.val : ℤ) - (r : ℤ) ∧ (c.val : ℤ) - (r : ℤ) ≤ (r : ℤ) := by
            have := c.isLt; constructor <;> omega
          dsimp only [assembleB]
          split_ifs
          have hj : modFin n hn (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
          have hc : (⟨((c.val : ℤ) - (r : ℤ) + (r : ℤ)).toNat, by omega⟩ : Fin (2 * r + 1)) = c := by
            ext; simp only [sub_add_cancel, Int.toNat_natCast]
          rw [hj, hc]
        · dsimp only
          rw [hr_inv_eq]
          have hL : ¬ (-(r : ℤ) ≤ (c.val : ℤ) + (r : ℤ) + 1 ∧ (c.val : ℤ) + (r : ℤ) + 1 ≤ (r : ℤ)) := by omega
          have hR : (r : ℤ) + 1 ≤ (c.val : ℤ) + (r : ℤ) + 1 ∧ (c.val : ℤ) + (r : ℤ) + 1 ≤ 3 * (r : ℤ) + 1 := by
            have := c.isLt; constructor <;> omega
          dsimp only [assembleB]
          split_ifs
          have hj : modFin n hn (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
          have hc : (⟨((c.val : ℤ) + (r : ℤ) + 1 - ((r : ℤ) + 1)).toNat, by omega⟩ : Fin (2 * r + 1)) = c := by
            apply Fin.ext
            dsimp only
            have : (c.val : ℤ) + (r : ℤ) + 1 - ((r : ℤ) + 1) = (c.val : ℤ) := by ring
            rw [this, Int.toNat_natCast]
          rw [hj, hc] }

private lemma no_trace_splitting_from_block_count
    {b : ℕ} (hb : 0 < b) {V : Type*} [Fintype V] [DecidableEq V]
    (PL QR : (Fin b → Fin 4) → Matrix V V ℕ)
    (cBase : ℚ) (hcBase_pos : 0 < cBase)
    (hcountQ : ∀ {n : ℕ} (hn : 0 < n) (α β : Fin n → (Fin b → Fin 4)),
      cBase ^ n * (ZCount (b * n) (flatWord hb α) (flatWord hb β) : ℚ) =
        ((Matrix.trace (matProdFin (fun j : Fin n => PL (α j))) : ℕ) : ℚ) *
        ((Matrix.trace (matProdFin (fun j : Fin n => QR (β j))) : ℕ) : ℚ)) :
    False := by
  let eIdx := Fintype.equivFin V
  let d := Fintype.card V
  let cScale : ℚ := cBase * (LVal : ℚ) ^ (2 * b)
  have hcScale_pos : 0 < cScale := by
    have hL : (0 : ℚ) < LVal := by exact_mod_cast LVal_pos
    dsimp [cScale]; positivity
  let PLQ (w : Fin b → Fin 4) : Matrix (Fin d) (Fin d) ℚ :=
    (1 / cScale) • Matrix.reindex eIdx eIdx ((PL w).map (Nat.cast : ℕ → ℚ))
  let QRQ (w : Fin b → Fin 4) : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.reindex eIdx eIdx ((QR w).map (Nat.cast : ℕ → ℚ))
  let wordA (s : Fin 4) : Fin b → Fin 4 := fun k => if k.val = 0 then s else 0
  let wordB (s : Fin 4) : Fin b → Fin 4 := fun k => if k.val = 0 then s else 0
  let uA : Quat := (aElem 0) ^ (b - 1)
  let uB : Quat := (bElem 0) ^ (b - 1)
  have huA_ne : uA ≠ 0 := pow_ne_zero _ (aElem_ne_zero 0)
  have huB_ne : uB ≠ 0 := pow_ne_zero _ (bElem_ne_zero 0)
  have hwordA_prod : ∀ s : Fin 4,
      (List.ofFn (fun k : Fin b => aElem (wordA s k))).prod = aElem s * uA := by
    intro s
    cases b with
    | zero => omega
    | succ b' =>
      rw [List.ofFn_succ, List.prod_cons]
      have h0 : wordA s 0 = s := by simp [wordA]
      rw [h0]; congr 1
      have htail : (fun i : Fin b' => aElem (wordA s i.succ)) = fun _ => aElem 0 := by
        funext i; simp [wordA]
      rw [htail, List.ofFn_const, List.prod_replicate]; rfl
  have hwordB_prod : ∀ s : Fin 4,
      (List.ofFn (fun k : Fin b => bElem (wordB s k))).reverse.prod = uB * bElem s := by
    intro s
    cases b with
    | zero => omega
    | succ b' =>
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
      have h0 : wordB s 0 = s := by simp [wordB]
      rw [h0]; congr 1
      have htail : (fun i : Fin b' => bElem (wordB s i.succ)) = fun _ => bElem 0 := by
        funext i; simp [wordB]
      rw [htail, List.ofFn_const, List.reverse_replicate, List.prod_replicate]; rfl
  have hbase_eq : ∀ {n : ℕ} (hn : 0 < n) (ss ts : Fin n → Fin 4),
      Matrix.trace ((List.ofFn (fun j => PLQ (wordA (ss j)))).prod) *
      Matrix.trace ((List.ofFn (fun j => QRQ (wordB (ts j)))).prod) =
      trd (List.ofFn (fun j => aElem (ss j) * uA)).prod *
      trd (List.ofFn (fun j => uB * bElem (ts j))).reverse.prod := by
    intro n hn ss ts
    let α : Fin n → (Fin b → Fin 4) := fun j => wordA (ss j)
    let β : Fin n → (Fin b → Fin 4) := fun j => wordB (ts j)
    have hcnt := hcountQ hn α β
    rw [ZCount_cast (Nat.mul_pos hb hn), listProd_aElem_flatWord hb α, listProd_bElem_flatWord_rev hb β] at hcnt
    have hA : (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => aElem (α i k))).prod)) =
        List.ofFn (fun i : Fin n => aElem (ss i) * uA) := by
      congr 1; funext i; exact hwordA_prod (ss i)
    have hB : (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => bElem (β i k))).reverse.prod)) =
        List.ofFn (fun i : Fin n => uB * bElem (ts i)) := by
      congr 1; funext i; exact hwordB_prod (ts i)
    rw [hA, hB] at hcnt
    have hreind : ∀ {k : ℕ} (f : Fin k → Matrix V V ℕ),
        matProdFin (fun j : Fin k => Matrix.reindex eIdx eIdx ((f j).map (Nat.cast : ℕ → ℚ))) =
          Matrix.reindex eIdx eIdx ((matProdFin f).map (Nat.cast : ℕ → ℚ)) := by
      intro k
      induction k with
      | zero => intro f; ext i j; simp [matProdFin, Matrix.one_apply]
      | succ k ih =>
        intro f
        rw [matProdFin, ih, matProdFin]
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Nat.cast_sum, Nat.cast_mul]
        exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    have hreindS : ∀ {k : ℕ} (f : Fin k → Matrix V V ℕ),
        matProdFin (fun j : Fin k => (1 / cScale) • Matrix.reindex eIdx eIdx ((f j).map (Nat.cast : ℕ → ℚ))) =
          (1 / cScale) ^ k • Matrix.reindex eIdx eIdx ((matProdFin f).map (Nat.cast : ℕ → ℚ)) := by
      intro k
      induction k with
      | zero => intro f; ext i j; simp [matProdFin, Matrix.one_apply]
      | succ k ih =>
        intro f
        rw [matProdFin, ih, matProdFin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
        congr 1
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Nat.cast_sum, Nat.cast_mul]
        exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    have htrP : Matrix.trace (List.ofFn (fun j : Fin n => PLQ (α j))).prod =
        (1 / cScale) ^ n * ((Matrix.trace (matProdFin (fun j : Fin n => PL (α j))) : ℕ) : ℚ) := by
      rw [← matProdFin_eq_listProd]
      change Matrix.trace (matProdFin (fun j : Fin n => (1 / cScale) • Matrix.reindex eIdx eIdx ((PL (α j)).map (Nat.cast : ℕ → ℚ)))) = _
      rw [hreindS, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Nat.cast_sum]
      exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    have htrQ : Matrix.trace (List.ofFn (fun j : Fin n => QRQ (β j))).prod =
        ((Matrix.trace (matProdFin (fun j : Fin n => QR (β j))) : ℕ) : ℚ) := by
      rw [← matProdFin_eq_listProd]
      change Matrix.trace (matProdFin (fun j : Fin n => Matrix.reindex eIdx eIdx ((QR (β j)).map (Nat.cast : ℕ → ℚ)))) = _
      rw [hreind]
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Nat.cast_sum]
      exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    rw [htrP, htrQ, mul_assoc, ← hcnt]
    have hcPow : cScale ^ n = cBase ^ n * (LVal : ℚ) ^ (2 * (b * n)) := by
      dsimp [cScale]
      rw [mul_pow, ← pow_mul]
      have e2 : 2 * b * n = 2 * (b * n) := by ring
      rw [e2]
    have hcancel : (1 / cScale) ^ n * cScale ^ n = 1 := by
      rw [← mul_pow, one_div_mul_cancel (ne_of_gt hcScale_pos), one_pow]
    set t1 := trd (List.ofFn fun i => aElem (ss i) * uA).prod
    set t2 := trd (List.ofFn fun i => uB * bElem (ts i)).reverse.prod
    calc (1 / cScale) ^ n * (cBase ^ n * ((LVal : ℚ) ^ (2 * (b * n)) * t1 * t2))
        = ((1 / cScale) ^ n * (cBase ^ n * (LVal : ℚ) ^ (2 * (b * n)))) * (t1 * t2) := by ring
      _ = ((1 / cScale) ^ n * cScale ^ n) * (t1 * t2) := by rw [← hcPow]
      _ = t1 * t2 := by rw [hcancel, one_mul]
  let bCoordsLin (s : Fin 4) : Quat →ₗ[ℚ] ℚ :=
    { toFun := fun x => bCoords x s
      map_add' := fun x y => by simp [bCoords]; ring
      map_smul' := fun q x => by simp [bCoords]; ring }
  let P_lin : Quat →ₗ[ℚ] Matrix (Fin d) (Fin d) ℚ :=
    { toFun := fun x => ∑ s : Fin 4, coords hVal (x * uA⁻¹) s • PLQ (wordA s)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [add_mul, show coords hVal (x * uA⁻¹ + y * uA⁻¹) s =
            coordsLin hVal s (x * uA⁻¹ + y * uA⁻¹) from rfl, map_add, add_smul]
        rfl
      map_smul' := fun q x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.smul_mul_assoc, show coords hVal (q • (x * uA⁻¹)) s =
            q * coords hVal (x * uA⁻¹) s from map_smul (coordsLin hVal s) q (x * uA⁻¹), mul_smul]
        rfl }
  let Q_lin : Quat →ₗ[ℚ] Matrix (Fin d) (Fin d) ℚ :=
    { toFun := fun y => ∑ s : Fin 4, bCoords (uB⁻¹ * y) s • QRQ (wordB s)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_add, show bCoords (uB⁻¹ * x + uB⁻¹ * y) s =
            bCoordsLin s (uB⁻¹ * x + uB⁻¹ * y) from rfl, map_add, add_smul]
        rfl
      map_smul' := fun q x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.mul_smul_comm, show bCoords (q • (uB⁻¹ * x)) s =
            q * bCoords (uB⁻¹ * x) s from map_smul (bCoordsLin s) q (uB⁻¹ * x), mul_smul]
        rfl }
  have hdecomP : ∀ x : Quat, x = ∑ s : Fin 4, coords hVal (x * uA⁻¹) s • (aElem s * uA) := by
    intro x
    have h1 := eq_sum_aElem (x * uA⁻¹)
    calc x = (x * uA⁻¹) * uA := by rw [mul_assoc, inv_mul_cancel₀ huA_ne, mul_one]
      _ = (∑ s : Fin 4, coords hVal (x * uA⁻¹) s • aElem s) * uA := by rw [← h1]
      _ = ∑ s : Fin 4, coords hVal (x * uA⁻¹) s • (aElem s * uA) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => Algebra.smul_mul_assoc _ _ _
  have hdecomQ : ∀ y : Quat, y = ∑ s : Fin 4, bCoords (uB⁻¹ * y) s • (uB * bElem s) := by
    intro y
    have h1 := eq_sum_bElem (uB⁻¹ * y)
    calc y = uB * (uB⁻¹ * y) := by rw [← mul_assoc, mul_inv_cancel₀ huB_ne, one_mul]
      _ = uB * (∑ s : Fin 4, bCoords (uB⁻¹ * y) s • bElem s) := by rw [← h1]
      _ = ∑ s : Fin 4, bCoords (uB⁻¹ * y) s • (uB * bElem s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => Algebra.mul_smul_comm _ _ _
  have hmultilin : ∀ (xs ys : List Quat), xs ≠ [] → xs.length = ys.length →
      Matrix.trace (xs.map P_lin).prod * Matrix.trace (ys.map Q_lin).prod =
        trd xs.prod * trd ys.reverse.prod := by
    intro xs ys hne hlen
    let n := xs.length
    have hn : 0 < n := List.length_pos_of_ne_nil hne
    let xf : Fin n → Quat := fun j => xs[j.val]
    let yf : Fin n → Quat := fun j => ys[j.val]'(by omega)
    have hxs_eq : xs = List.ofFn xf := (List.ofFn_getElem (xs := xs)).symm
    have hys_eq : ys = List.ofFn yf := by
      apply List.ext_getElem
      · simp [n, hlen]
      · intro i hi _; simp [yf]
    have hexpP : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn (fun j => P_lin (f j))).prod =
          ∑ ss : Fin k → Fin 4,
            (∏ j : Fin k, coords hVal (f j * uA⁻¹) (ss j)) •
              (List.ofFn (fun j => PLQ (wordA (ss j)))).prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, ih]
        change (∑ s : Fin 4, coords hVal (f 0 * uA⁻¹) s • PLQ (wordA s)) * _ = _
        rw [Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨s, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨s, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e]
    have hexpQ : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn (fun j => Q_lin (f j))).prod =
          ∑ ts : Fin k → Fin 4,
            (∏ j : Fin k, bCoords (uB⁻¹ * f j) (ts j)) •
              (List.ofFn (fun j => QRQ (wordB (ts j)))).prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, ih]
        change (∑ t : Fin 4, bCoords (uB⁻¹ * f 0) t • QRQ (wordB t)) * _ = _
        rw [Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨s, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨t, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e]
    have hexpA : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn f).prod =
          ∑ ss : Fin k → Fin 4,
            (∏ j : Fin k, coords hVal (f j * uA⁻¹) (ss j)) •
              (List.ofFn (fun j => aElem (ss j) * uA)).prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, ih]
        conv_lhs => rw [hdecomP (f 0)]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨s, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨s, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e]
    have hexpB : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn f).reverse.prod =
          ∑ ts : Fin k → Fin 4,
            (∏ j : Fin k, bCoords (uB⁻¹ * f j) (ts j)) •
              (List.ofFn (fun j => uB * bElem (ts j))).reverse.prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, ih]
        conv_lhs => rw [hdecomQ (f 0)]
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨t, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨t, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
        simp [e, mul_comm]
    rw [hxs_eq, hys_eq]
    have hmp : (List.ofFn xf).map P_lin = List.ofFn (fun j => P_lin (xf j)) := by
      rw [List.map_ofFn]; rfl
    have hmq : (List.ofFn yf).map Q_lin = List.ofFn (fun j => Q_lin (yf j)) := by
      rw [List.map_ofFn]; rfl
    rw [hmp, hmq, hexpP xf, hexpQ yf, hexpA xf, hexpB yf]
    rw [Matrix.trace_sum, Matrix.trace_sum]
    have htrd_sum : ∀ {ι : Type} [Fintype ι] (g : ι → Quat), trd (∑ i, g i) = ∑ i, trd (g i) :=
      fun g => map_sum trdLin g Finset.univ
    have htrd_smul : ∀ (q : ℚ) (x : Quat), trd (q • x) = q * trd x :=
      fun q x => map_smul trdLin q x
    rw [htrd_sum, htrd_sum]
    simp_rw [Matrix.trace_smul, smul_eq_mul, htrd_smul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ss _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ts _ => ?_
    have hb_eq := hbase_eq hn ss ts
    calc (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) *
            Matrix.trace (List.ofFn fun j => PLQ (wordA (ss j))).prod *
          ((∏ j, bCoords (uB⁻¹ * yf j) (ts j)) *
            Matrix.trace (List.ofFn fun j => QRQ (wordB (ts j))).prod)
        = (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) * (∏ j, bCoords (uB⁻¹ * yf j) (ts j)) *
          (Matrix.trace (List.ofFn fun j => PLQ (wordA (ss j))).prod *
           Matrix.trace (List.ofFn fun j => QRQ (wordB (ts j))).prod) := by ring
      _ = (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) * (∏ j, bCoords (uB⁻¹ * yf j) (ts j)) *
          (trd (List.ofFn fun j => aElem (ss j) * uA).prod *
           trd (List.ofFn fun j => uB * bElem (ts j)).reverse.prod) := by rw [hb_eq]
      _ = (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) * trd (List.ofFn fun j => aElem (ss j) * uA).prod *
          ((∏ j, bCoords (uB⁻¹ * yf j) (ts j)) * trd (List.ofFn fun j => uB * bElem (ts j)).reverse.prod) := by ring
  exact no_trace_splitting P_lin Q_lin hmultilin

/-- Main theorem of Section 4: `X^{[a,b]} × ℱ_C` is not conjugate to any full shift `ℱ_B`. -/
theorem no_conj_fullShift
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (C B : Type*) [Fintype C] [Nonempty C] [Fintype B] [Nonempty B]
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B)) :
    False := by
  classical
  obtain ⟨c₀⟩ := ‹Nonempty C›
  let r : ℕ := max Ψ.toMap.radius Ψ.invMap.radius
  let Nstar : ℕ := 2 * r + 1
  have hNstar : 0 < Nstar := Nat.succ_pos _
  let b₀ : B := Ψ.toMap.toFun (fun _ => (fun _ => defaultSymX, c₀)) (0, 0)
  let PL := stripTransferMat r (GoodL ha hb Ψ r c₀ b₀)
  let QR := stripTransferMat r (GoodR ha hb Ψ r c₀ b₀)
  let cBase : ℚ := (Fintype.card C : ℚ) ^ Nstar * (lambdaVal : ℚ) ^ (b * (a * Nstar - 1))
  have hcBase_pos : 0 < cBase := by
    have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
    have hlam : (0 : ℚ) < lambdaVal := by exact_mod_cast lambdaVal_pos
    dsimp [cBase]; positivity
  refine no_trace_splitting_from_block_count hb PL QR cBase hcBase_pos ?_
  intro n hn α β
  obtain ⟨eFine, hcardFine⟩ := card_stripType_eq_fine ha hb hNstar hn c₀ α β
  let eBands := strip_equiv_bands ha hb hn c₀ Ψ α β
  have hnat : Fintype.card C ^ (Nstar * n) * lambdaVal ^ (b * n * (a * Nstar - 1)) *
        ZCount (b * n) (flatWord hb α) (flatWord hb β) =
      Matrix.trace (matProdFin (fun j : Fin n => PL (α j))) *
      Matrix.trace (matProdFin (fun j : Fin n => QR (β j))) := by
    rw [← hcardFine, Fintype.card_congr (eFine.symm.trans eBands), Fintype.card_prod]
    have hL := trace_stripTransferMat_eq_card r (GoodL ha hb Ψ r c₀ b₀) hn α
    have hR := trace_stripTransferMat_eq_card r (GoodR ha hb Ψ r c₀ b₀) hn β
    convert congr_arg₂ (· * ·) hL.symm hR.symm
  have hq := congr_arg (Nat.cast : ℕ → ℚ) hnat
  push_cast at hq
  rw [← hq]
  dsimp only [cBase]
  rw [mul_pow, ← pow_mul, ← pow_mul]
  have e1 : b * (a * Nstar - 1) * n = b * n * (a * Nstar - 1) := by ring
  rw [e1]

end RevCA
