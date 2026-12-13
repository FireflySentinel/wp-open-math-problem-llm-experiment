module

public import Mathlib
public import GrahamPebbling.Sec3.Bridge
public import GrahamPebbling.Graph

@[expose] public section

/-!
# The concrete graph H satisfies Peb3.Hyp

lev = Vtx.lev, x = .x, s = .s, hub = the level-(L-1) vertex of the line u_{p*}.
-/

namespace Peb3.Concrete

open PebblingLean

variable {P : Params}

lemma L3 (P : Params) : 3 ≤ P.L := P.three_le_L

lemma n_ge (P : Params) : 107 ≤ P.n := by rw [P.hn, P.hy]; norm_num

lemma r_ge (P : Params) : 7 ≤ P.r - 1 := by
  simp only [Params.r, Params.b, P.hn, P.hy, P.hm]; norm_num

lemma c_ge (P : Params) : 1 ≤ P.c := by rw [P.c_eq]; norm_num

lemma t_le (P : Params) : P.t + 3 ≤ P.n := by rw [P.ht, P.hn, P.hy]; norm_num

/-- A small gate of type 1. -/
def gate1 (A : Finset (Fin P.n)) (I : Finset (Fin P.y)) (B : Finset (Fin P.z))
    (hA : pstar P ∈ A) (hAc : A.card ≤ 2) (hI : I.card ≤ 1) (hB : B.card ≤ 1) : Gate P :=
  ⟨(A, I, B), hA, by have := r_ge P; simp only; omega,
    Or.inl ⟨by have := c_ge P; simp only; omega, by have := t_le P; simp only; omega⟩⟩

lemma card_pair (a b : Fin P.n) : ({a, b} : Finset (Fin P.n)).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

/-- A gate through a given low line. -/
def lineGate : Line P → Gate P
  | .up i => gate1 {pstar P, i} ∅ ∅ (by simp) (card_pair _ _) (by simp) (by simp)
  | .uz i => gate1 {pstar P} ∅ {i} (by simp) (by simp) (by simp) (by simp)
  | .k q p => gate1 {pstar P, p} {q} ∅ (by simp) (card_pair _ _) (by simp) (by simp)

/-- A level-1 neighbour of a low line. -/
def lineBase : Line P → Base P
  | .up i => .p i
  | .uz i => .z i
  | .k q _ => .q q

/-- A low line starting at a given level-1 vertex. -/
def baseLine : Base P → Line P
  | .p i => .up i
  | .q i => .k i (pstar P)
  | .z i => .uz i

lemma lineBase_ok (l : Line P) : l.base (lineBase l) := by
  cases l <;> simp [Line.base, lineBase]

lemma baseLine_ok (b : Base P) : (baseLine b).base b := by
  cases b <;> simp [Line.base, baseLine]

lemma lineGate_ok (l : Line P) : l.through (lineGate l) := by
  cases l <;> simp [Line.through, lineGate, gate1, Gate.A, Gate.I, Gate.B]

lemma up_through (g : Gate P) : (Line.up (pstar P)).through g := g.pstar_mem

lemma up_base : (Line.up (pstar P)).base (.p (pstar P)) := rfl

/-- The layered walk x, b, the line l (levels 2..L-1), the gate g (levels L..D-1), s. -/
def mkPath (b : Base P) (l : Line P) (g : Gate P) (j : ℕ) : Vtx P :=
  if h0 : j = 0 then .x
  else if h1 : j = 1 then .one b
  else if h : j < P.L then .low l ⟨j - 2, by omega⟩
  else if h' : j < P.D then .high g ⟨j - P.L, by omega⟩
  else .s

lemma mkPath_lev (b : Base P) (l : Line P) (g : Gate P) (j : ℕ) (hj : j ≤ P.D) :
    (mkPath b l g j).lev = j := by
  have := L3 P
  unfold mkPath
  split_ifs <;> simp only [Vtx.lev] <;> omega

lemma mkPath_adj (b : Base P) (l : Line P) (g : Gate P) (hb : l.base b) (hg : l.through g)
    (j : ℕ) (hj : j < P.D) : (H P).Adj (mkPath b l g j) (mkPath b l g (j + 1)) := by
  have := L3 P
  have hD := P.hD
  unfold mkPath
  split_ifs <;> first
    | contradiction
    | omega
    | exact adj_x_one _
    | (refine adj_one_low hb _ ?_; (try simp only [Fin.val_mk]); omega)
    | (refine adj_low_succ _ _ _ ?_; (try simp only [Fin.val_mk]); omega)
    | (refine adj_low_high hg _ ?_ _ ?_ <;> (try simp only [Fin.val_mk]) <;> omega)
    | (refine adj_high_succ _ _ _ ?_; (try simp only [Fin.val_mk]); omega)
    | (refine adj_high_s _ _ ?_; (try simp only [Fin.val_mk]); omega)

lemma mkPath_layered (b : Base P) (l : Line P) (g : Gate P) (hb : l.base b) (hg : l.through g) :
    IsLayered (H P) Vtx.lev P.D (mkPath b l g) :=
  ⟨fun j hj => mkPath_lev b l g j hj, fun j hj => mkPath_adj b l g hb hg j hj⟩

lemma mkPath_low (b : Base P) (l : Line P) (g : Gate P) (j : Fin (P.L - 2)) :
    mkPath b l g (j.val + 2) = .low l j := by
  have := j.isLt
  unfold mkPath
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1

lemma mkPath_high (b : Base P) (l : Line P) (g : Gate P) (j : Fin (P.D - P.L)) :
    mkPath b l g (P.L + j.val) = .high g j := by
  have := j.isLt
  have := L3 P
  unfold mkPath
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1
  ext; simp

lemma mkPath_D (b : Base P) (l : Line P) (g : Gate P) : mkPath b l g P.D = .s := by
  have := L3 P
  have := P.L_lt_D
  unfold mkPath
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

lemma path_exists (v : Vtx P) :
    ∃ p, IsLayered (H P) Vtx.lev P.D p ∧ p v.lev = v := by
  have := L3 P
  cases v with
  | x =>
    exact ⟨_, mkPath_layered _ _ _ up_base (lineGate_ok _), by simp [Vtx.lev, mkPath]⟩
  | one b =>
    exact ⟨_, mkPath_layered _ _ _ (baseLine_ok b) (lineGate_ok _), by simp [Vtx.lev, mkPath]⟩
  | low l j =>
    exact ⟨_, mkPath_layered _ _ _ (lineBase_ok l) (lineGate_ok l), mkPath_low _ _ _ j⟩
  | high g j =>
    exact ⟨_, mkPath_layered _ _ _ up_base (up_through g), mkPath_high _ _ _ j⟩
  | s =>
    exact ⟨_, mkPath_layered _ _ _ up_base (lineGate_ok (.up (pstar P))), mkPath_D _ _ _⟩

/-- The hub: u_{p*} on level L-1. -/
def hub (P : Params) : Vtx P := .low (.up (pstar P)) ⟨P.L - 3, by have := L3 P; omega⟩

lemma hub_path (v : Vtx P) (h1 : P.L ≤ v.lev) (h2 : v.lev < P.D) :
    ∃ p, IsLayered (H P) Vtx.lev P.D p ∧ p v.lev = v ∧ p (P.L - 1) = hub P := by
  have := L3 P
  cases v with
  | high g j =>
    refine ⟨_, mkPath_layered _ _ _ up_base (up_through g), mkPath_high _ _ _ j, ?_⟩
    have e := mkPath_low (.p (pstar P)) (.up (pstar P)) g ⟨P.L - 3, by omega⟩
    rw [show P.L - 3 + 2 = P.L - 1 by omega] at e
    exact e
  | x => simp [Vtx.lev] at h1; omega
  | one => simp [Vtx.lev] at h1; omega
  | low l j => simp only [Vtx.lev] at h1; have := j.isLt; omega
  | s => simp [Vtx.lev] at h2

lemma lev_le (v : Vtx P) : v.lev ≤ P.D := by
  have := L3 P
  have := P.L_lt_D
  cases v with
  | x => simp [Vtx.lev]
  | one => simp only [Vtx.lev]; omega
  | low l j => simp only [Vtx.lev]; have := j.isLt; omega
  | high g j => simp only [Vtx.lev]; have := j.isLt; omega
  | s => simp [Vtx.lev]

lemma eq_x (v : Vtx P) (h : v.lev = 0) : v = .x := by
  have := L3 P
  have := P.L_lt_D
  cases v with
  | x => rfl
  | one => simp [Vtx.lev] at h
  | low l j => simp [Vtx.lev] at h
  | high g j => simp only [Vtx.lev] at h; omega
  | s => simp only [Vtx.lev] at h; omega

lemma eq_s (v : Vtx P) (h : v.lev = P.D) : v = .s := by
  have := L3 P
  have := P.L_lt_D
  cases v with
  | x => simp only [Vtx.lev] at h; omega
  | one => simp only [Vtx.lev] at h; omega
  | low l j => simp only [Vtx.lev] at h; have := j.isLt; omega
  | high g j => simp only [Vtx.lev] at h; have := j.isLt; omega
  | s => rfl

lemma edge_lev {u v : Vtx P} (h : Edge u v) : v.lev ≤ u.lev + 1 ∧ u.lev ≤ v.lev + 1 := by
  have := L3 P
  have := P.L_lt_D
  cases u <;> cases v <;> simp only [Edge] at h <;> simp only [Vtx.lev]
  all_goals omega

lemma adj_lev (u v : Vtx P) (h : (H P).Adj u v) : v.lev ≤ u.lev + 1 := by
  rcases (H_adj.1 h).2 with h | h
  · exact (edge_lev h).1
  · exact (edge_lev h).2

lemma clique (u v : Vtx P) (h2 : 2 ≤ u.lev) (hD : u.lev < P.D) (he : u.lev = v.lev)
    (hne : u ≠ v) : (H P).Adj u v := by
  have := L3 P
  have := P.L_lt_D
  cases u with
  | x => simp [Vtx.lev] at h2
  | one => simp [Vtx.lev] at h2
  | s => simp [Vtx.lev] at hD
  | low l j =>
    cases v with
    | low l' j' =>
      have hj : j = j' := Fin.ext (by simp only [Vtx.lev] at he; omega)
      subst hj
      exact adj_low_same (fun e => hne (by rw [e])) j
    | x => simp only [Vtx.lev] at he; omega
    | one => simp only [Vtx.lev] at he; omega
    | high g j' => simp only [Vtx.lev] at he; have := j.isLt; omega
    | s => simp only [Vtx.lev] at he; have := j.isLt; omega
  | high g j =>
    cases v with
    | high g' j' =>
      have hj : j = j' := Fin.ext (by simp only [Vtx.lev] at he; omega)
      subst hj
      exact adj_high_same (fun e => hne (by rw [e])) j
    | x => simp only [Vtx.lev] at he; omega
    | one => simp only [Vtx.lev] at he; omega
    | low l j' => simp only [Vtx.lev] at he; have := j'.isLt; omega
    | s => simp only [Vtx.lev] at he; have := j.isLt; omega

/-! ## The vertex count: 3 N^2 < 2^(L-1) -/

def toSum : Vtx P → Unit ⊕ (Base P ⊕ ((Line P × Fin (P.L - 2)) ⊕ ((Gate P × Fin (P.D - P.L)) ⊕ Unit)))
  | .x => .inl ()
  | .one b => .inr (.inl b)
  | .low l j => .inr (.inr (.inl (l, j)))
  | .high g j => .inr (.inr (.inr (.inl (g, j))))
  | .s => .inr (.inr (.inr (.inr ())))

lemma toSum_inj : Function.Injective (toSum (P := P)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

def baseSum : Base P → Fin P.n ⊕ (Fin P.y ⊕ Fin P.z)
  | .p i => .inl i
  | .q i => .inr (.inl i)
  | .z i => .inr (.inr i)

lemma baseSum_inj : Function.Injective (baseSum (P := P)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [baseSum]

def lineSum : Line P → Fin P.n ⊕ (Fin P.z ⊕ (Fin P.y × Fin P.n))
  | .up i => .inl i
  | .uz i => .inr (.inl i)
  | .k q p => .inr (.inr (q, p))

lemma lineSum_inj : Function.Injective (lineSum (P := P)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [lineSum]

lemma card_Vtx_le : Fintype.card (Vtx P) ≤ 1 + (Fintype.card (Base P) +
    (Fintype.card (Line P) * (P.L - 2) + (Fintype.card (Gate P) * (P.D - P.L) + 1))) := by
  have := Fintype.card_le_of_injective _ (toSum_inj (P := P))
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin] using this

lemma card_Base_le : Fintype.card (Base P) ≤ P.n + (P.y + P.z) := by
  have := Fintype.card_le_of_injective _ (baseSum_inj (P := P))
  simpa only [Fintype.card_sum, Fintype.card_fin] using this

lemma card_Line_le : Fintype.card (Line P) ≤ P.n + (P.z + P.y * P.n) := by
  have := Fintype.card_le_of_injective _ (lineSum_inj (P := P))
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this

lemma card_Gate_le : Fintype.card (Gate P) ≤ 2 ^ P.n * (2 ^ P.y * 2 ^ P.z) := by
  have := Fintype.card_le_of_injective (fun g : Gate P => g.1) Subtype.val_injective
  simpa only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] using this

lemma card_bound (P : Params) : 3 * Fintype.card (Vtx P) ^ 2 < 2 ^ (P.L - 1) := by
  set K := 2 ^ P.n with hK
  have hn107 := n_ge P
  have hnK : P.n ≤ K := (Nat.lt_two_pow_self).le
  have hyn : P.y ≤ P.n := by rw [P.hn, P.hy]; norm_num
  have hzn : P.z ≤ P.n := Nat.sub_le _ _
  have hDK : P.D ≤ K := by
    have h1 : P.D < 2 ^ 107 := by rw [P.hD, P.hL, P.hn, P.hy]; norm_num
    have h2 : 2 ^ 107 ≤ K := Nat.pow_le_pow_right (by norm_num) hn107
    omega
  have hLD := P.L_lt_D
  have hyK : 2 ^ P.y ≤ K := Nat.pow_le_pow_right (by norm_num) hyn
  have hzK : 2 ^ P.z ≤ K := Nat.pow_le_pow_right (by norm_num) hzn
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hB := card_Base_le (P := P)
  have hLi := card_Line_le (P := P)
  have hG := card_Gate_le (P := P)
  have hV := card_Vtx_le (P := P)
  have e1 : Fintype.card (Base P) ≤ 3 * K := by omega
  have e2 : Fintype.card (Line P) ≤ 2 * K + K * K := by
    have := Nat.mul_le_mul (hyn.trans hnK) hnK
    omega
  have e3 : Fintype.card (Line P) * (P.L - 2) ≤ (2 * K + K * K) * K :=
    Nat.mul_le_mul e2 (by omega)
  have e4 : Fintype.card (Gate P) * (P.D - P.L) ≤ K * (K * K) * K :=
    Nat.mul_le_mul (hG.trans (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hyK hzK))) (by omega)
  have k2 : K ≤ K * K := Nat.le_mul_of_pos_left _ hK1
  have k3 : K * K ≤ K * K * K := Nat.le_mul_of_pos_right _ hK1
  have k4 : K * K * K ≤ K * K * K * K := Nat.le_mul_of_pos_right _ hK1
  have hN : Fintype.card (Vtx P) ≤ 9 * (K * K * K * K) := by nlinarith
  have hN2 : Fintype.card (Vtx P) ^ 2 ≤ (9 * (K * K * K * K)) ^ 2 := Nat.pow_le_pow_left hN 2
  have hK8 : (K * K * K * K) ^ 2 = 2 ^ (8 * P.n) := by
    rw [hK, ← pow_add, ← pow_add, ← pow_add, ← pow_mul]; ring_nf
  have hpos : 0 < 2 ^ (8 * P.n) := by positivity
  have h3 : 3 * Fintype.card (Vtx P) ^ 2 < 2 ^ 8 * 2 ^ (8 * P.n) := by
    have : (9 * (K * K * K * K)) ^ 2 = 81 * 2 ^ (8 * P.n) := by rw [mul_pow, hK8]; norm_num
    rw [this] at hN2
    omega
  have h4 : 2 ^ 8 * 2 ^ (8 * P.n) ≤ 2 ^ (P.L - 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [P.hL]; omega)
  omega

/-! ## The instance -/

theorem hyp (P : Params) : Peb3.Hyp (H P) Vtx.lev .x .s (hub P) P.D P.L where
  lev_x := rfl
  lev_s := rfl
  lev_le := lev_le
  eq_x := eq_x
  eq_s := eq_s
  adj_lev := adj_lev
  clique := clique
  path := path_exists
  hub_lev := by have := L3 P; simp only [hub, Vtx.lev]; omega
  hub_path := hub_path
  two_le_L := by have := L3 P; omega
  twoL_le_D := by rw [P.hD]; omega
  card_bound := card_bound P

end Peb3.Concrete

namespace Peb3.Concrete

open PebblingLean PebblingNumberConjecture

/-- pi(H) = 2^D for the concrete H, given the statement of Sections 4-6 for the root s. -/
theorem pebblingNumber_H (P : Params)
    (hS : ∀ C : Vtx P → ℕ, ∑ v, C v = 2 ^ P.D →
      ∑ v ∈ Finset.univ.erase Vtx.x, C v < 3 * Fintype.card (Vtx P) ^ 2 →
      (∀ v, v ≠ Vtx.x → 0 < C v → v.lev ≤ P.L - 2) → ∃ B, IsReachable (H P) C B ∧ 1 ≤ B Vtx.s) :
    PebblingNumber (H P) = 2 ^ P.D :=
  (hyp P).pebblingNumber_eq hS

end Peb3.Concrete
