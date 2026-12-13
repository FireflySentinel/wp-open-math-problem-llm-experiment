module

public import Mathlib
public import GrahamPebbling.Graph
public import GrahamPebbling.Tokens

@[expose] public section

/-!
# Section 2: an unsolvable distribution of 2Q pebbles on K₂ □ H
-/

namespace PebblingLean
open PebblingNumberConjecture
open scoped Classical

noncomputable section

variable {P : Params}

/-! ### Numerical values -/

namespace Params
variable (P : Params)
lemma m_val : P.m = 20 := P.hm
lemma t_val : P.t = 10 := P.ht
lemma y_val : P.y = 100000000000000000000 := by rw [P.hy]; norm_num
lemma n_val : P.n = 100000000000000000000000000000 := by rw [P.hn, P.hy]; norm_num
lemma z_val : P.z = 99999999999999999999999999960 := by rw [z, P.n_val, P.m_val]
lemma b_val : P.b = 99999999999999999980 := by rw [b, P.y_val, P.m_val]
lemma r_val : P.r = 100000000099999999999999999980 := by rw [r, P.n_val, P.b_val]
lemma c_val : P.c = 36000000000000000000 := by rw [c, P.y_val]
lemma c'_val : P.c' = 63999999999999999979 := by rw [c', P.b_val, P.c_val]
lemma L_eq : P.L = 100 * P.n := P.hL
lemma D_eq : P.D = 10 * P.L := P.hD

/-- 16 n < 2 ^ L -/
lemma sixteen_n_lt : 16 * P.n < 2 ^ P.L := by
  have h1 : P.n < 2 ^ P.n := Nat.lt_two_pow_self
  have h2 : 2 ^ (P.n + 4) ≤ 2 ^ P.L := Nat.pow_le_pow_right (by norm_num) (by rw [P.hL]; have := P.n_pos; omega)
  rw [pow_add] at h2; omega

lemma two_pow_L_le_D (j : ℕ) (hj : P.L + j ≤ P.D) : 2 ^ P.L ≤ 2 ^ P.D :=
  Nat.pow_le_pow_right (by norm_num) (by omega)
end Params

/-! ### Sums over Base and Vtx -/

/-- Base P ≃ Fin n ⊕ Fin y ⊕ Fin z -/
def Base.equiv : Base P ≃ Fin P.n ⊕ Fin P.y ⊕ Fin P.z where
  toFun
    | .p i => .inl i
    | .q i => .inr (.inl i)
    | .z i => .inr (.inr i)
  invFun
    | .inl i => .p i
    | .inr (.inl i) => .q i
    | .inr (.inr i) => .z i
  left_inv b := by cases b <;> rfl
  right_inv s := by rcases s with i | i | i <;> rfl

lemma sum_base {M : Type*} [AddCommMonoid M] (f : Base P → M) :
    ∑ b, f b = ∑ i, f (.p i) + ∑ i, f (.q i) + ∑ i, f (.z i) := by
  rw [← (Base.equiv (P := P)).symm.sum_comp f]
  simp [Fintype.sum_sum_type, Base.equiv, add_assoc]

lemma sum_vtx_of_supp {M : Type*} [AddCommMonoid M] (f : Vtx P → M)
    (hf : ∀ v, (∀ b, v ≠ .one b) → v ≠ .x → f v = 0) :
    ∑ v, f v = f .x + ∑ b, f (.one b) := by
  let e : Option (Base P) → Vtx P := fun o => o.elim .x .one
  have he : Function.Injective e := by
    intro a b h; cases a <;> cases b <;> simp_all [e]
  rw [← Fintype.sum_of_injective e he (fun o => f (e o)) f ?_ (fun _ => rfl)]
  · simp [Fintype.sum_option, e]
  · intro v hv
    apply hf
    · intro b hb; exact hv ⟨some b, hb.symm⟩
    · intro hx; exact hv ⟨none, hx.symm⟩

lemma sum_ite_card' {α : Type*} [Fintype α] (p : α → Prop) {inst : DecidablePred p}
    (A : Finset α) (hA : ∀ i, p i ↔ i ∈ A) (c : ℕ) :
    (∑ i, @ite ℕ (p i) (inst i) c 0) = c * A.card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext i; simp [Finset.mem_filter, hA]

/-! ### The product graph, prices, the distribution C0 -/

/-- Vertices of K₂ □ H. -/
abbrev V2 (P : Params) := Fin 2 × Vtx P

/-- K₂ □ H -/
abbrev G2 (P : Params) : SimpleGraph (V2 P) := K2 □ H P

/-- price 2 ^ (ε + ℓ(v)) -/
def pr (w : V2 P) : ℕ := 2 ^ (w.1.val + w.2.lev)

/-- the source (0, x) -/
def src : V2 P := (0, .x)
/-- the target (1, s) -/
def tgt : V2 P := (1, .s)

/-- the positions of the helpers -/
def helperB : Fin 2 → Base P → Prop
  | ε, .p _ => ε = 0
  | _, .q _ => True
  | ε, .z _ => ε = 1

/-- The unsolvable distribution: 2Q - 2r on (0,x), one on each of {0}×(P ∪ R) and {1}×(R ∪ Z). -/
noncomputable def C0 (w : V2 P) : ℕ :=
  match w.2 with
  | .x => if w.1 = 0 then 2 * P.Q - 2 * P.r else 0
  | .one b => if helperB w.1 b then 1 else 0
  | _ => 0

@[simp] lemma C0_src : C0 (src : V2 P) = 2 * P.Q - 2 * P.r := by simp [C0, src]
@[simp] lemma C0_x0 : C0 (((0 : Fin 2), Vtx.x) : V2 P) = 2 * P.Q - 2 * P.r := by simp [C0]
@[simp] lemma C0_x1 : C0 ((1, .x) : V2 P) = 0 := by simp [C0]
@[simp] lemma C0_one (ε : Fin 2) (b : Base P) : C0 ((ε, .one b) : V2 P) = if helperB ε b then 1 else 0 := by
  simp [C0]
@[simp] lemma C0_low (ε : Fin 2) (l : Line P) (j) : C0 ((ε, .low l j) : V2 P) = 0 := by simp [C0]
@[simp] lemma C0_high (ε : Fin 2) (g : Gate P) (j) : C0 ((ε, .high g j) : V2 P) = 0 := by simp [C0]
@[simp] lemma C0_s (ε : Fin 2) : C0 ((ε, .s) : V2 P) = 0 := by simp [C0]

lemma r_le_Q : P.r ≤ P.Q := by
  have h1 : P.r ≤ 2 * P.n := by rw [P.r_val, P.n_val]; norm_num
  have h2 : 2 * P.n < 2 ^ P.L := by have := P.sixteen_n_lt; omega
  have h3 := P.two_pow_L_le_D 0 (by have := P.L_lt_D; omega)
  unfold Params.Q; omega

lemma sum_C0 : ∑ w : V2 P, C0 w = 2 * P.Q := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [sum_vtx_of_supp (fun v => C0 ((0 : Fin 2), v)), sum_vtx_of_supp (fun v => C0 ((1 : Fin 2), v))]
  · simp only [C0_one, C0_x0, C0_x1]
    rw [sum_base, sum_base]
    simp [helperB, Finset.card_univ, Fintype.card_fin]
    have := (r_le_Q (P := P))
    have hr : P.r = P.n + P.y - P.m := by rw [Params.r, Params.b]; have := P.y_val; have := P.m_val; omega
    have hz : P.z = P.n - 2 * P.m := rfl
    have := P.y_val; have := P.m_val; have := P.n_val
    omega
  all_goals
    intro v h1 h2
    rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> simp_all


/-! ### Cones -/

/-- the base vertices whose helpers can advance to a vertex -/
def GB (g : Gate P) : Base P → Prop
  | .p i => i ∈ g.A
  | .q i => i ∈ g.I
  | .z i => i ∈ g.B

/-- base set of a vertex of H -/
def Bset : Vtx P → Base P → Prop
  | .x, _ => False
  | .one a, b => b = a
  | .low l _, b => l.base b
  | .high g _, b => GB g b
  | .s, _ => True

/-- the helper positions (ε', one b) with ε' ≤ ε and B b -/
def coneP (ε : Fin 2) (B : Base P → Prop) (w : V2 P) : Prop :=
  match w.2 with
  | .one b => w.1 ≤ ε ∧ B b
  | _ => False

/-- the cone of a vertex -/
def inCone (u : V2 P) : V2 P → Prop := coneP u.1 (Bset u.2)

lemma not_coneP_src (ε : Fin 2) (B : Base P → Prop) : ¬ coneP ε B (src : V2 P) := by
  simp [coneP, src]

/-- price of a distribution -/
def price (L : V2 P → ℕ) : ℕ := ∑ w, L w * pr w

/-- price of the part inside a cone -/
def sumIn (K : V2 P → Prop) (L : V2 P → ℕ) : ℕ := ∑ w, if K w then L w * pr w else 0

/-- price of the helpers outside a cone -/
def sumOut (K : V2 P → Prop) (L : V2 P → ℕ) : ℕ := ∑ w, if w ≠ src ∧ ¬ K w then L w * pr w else 0

lemma pr_src : pr (src : V2 P) = 1 := by simp [pr, src, Vtx.lev]

lemma price_add (L₁ L₂ : V2 P → ℕ) : price (L₁ + L₂) = price L₁ + price L₂ := by
  simp [price, add_mul, Finset.sum_add_distrib]

lemma sumOut_add (K : V2 P → Prop) (L₁ L₂ : V2 P → ℕ) :
    sumOut K (L₁ + L₂) = sumOut K L₁ + sumOut K L₂ := by
  simp only [sumOut, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [add_mul]

lemma sumIn_add (K : V2 P → Prop) (L₁ L₂ : V2 P → ℕ) :
    sumIn K (L₁ + L₂) = sumIn K L₁ + sumIn K L₂ := by
  simp only [sumIn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [add_mul]

lemma sumIn_mono (K : V2 P → Prop) {L L' : V2 P → ℕ} (h : L ≤ L') : sumIn K L ≤ sumIn K L' := by
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · exact Nat.mul_le_mul_right _ (h w)
  · exact le_rfl

lemma sumIn_mono_K {K K' : V2 P → Prop} (hK : ∀ w, K w → K' w) (L : V2 P → ℕ) :
    sumIn K L ≤ sumIn K' L := by
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : K w
  · simp [h, hK w h]
  · simp [h]

lemma price_split (K : V2 P → Prop) (hK : ¬ K src) (L : V2 P → ℕ) :
    price L = L src + sumIn K L + sumOut K L := by
  have : ∀ w, L w * pr w = (if w = src then L w * pr w else 0) + (if K w then L w * pr w else 0)
      + (if w ≠ src ∧ ¬ K w then L w * pr w else 0) := by
    intro w
    by_cases h1 : w = src
    · subst h1; simp [hK]
    · by_cases h2 : K w <;> simp [h1, h2]
  rw [price, Finset.sum_congr rfl (fun w _ => this w), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [pr_src, sumIn, sumOut]

lemma sumOut_le (K K' : V2 P → Prop) (L : V2 P → ℕ) :
    sumOut K' L ≤ sumOut K L + sumIn (fun w => K w ∧ ¬ K' w) L := by
  rw [sumOut, sumOut, sumIn, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h1 : w ≠ src <;> by_cases h2 : K w <;> by_cases h3 : K' w <;> simp [h1, h2, h3]

/-- the per-base weight of the helpers in columns ≤ ε -/
noncomputable def bw (ε : Fin 2) (b : Base P) : ℕ :=
  ∑ ε' : Fin 2, if ε' ≤ ε then C0 ((ε', .one b) : V2 P) * pr ((ε', .one b) : V2 P) else 0

lemma sumIn_coneP_C0 (ε : Fin 2) (B : Base P → Prop) :
    sumIn (coneP ε B) C0 = ∑ b, if B b then bw ε b else 0 := by
  rw [sumIn, Fintype.sum_prod_type]
  have h : ∀ ε' : Fin 2, (∑ v : Vtx P, if coneP ε B ((ε', v) : V2 P) then C0 ((ε', v) : V2 P) * pr ((ε', v) : V2 P) else 0)
      = ∑ b, if ε' ≤ ε ∧ B b then C0 ((ε', .one b) : V2 P) * pr ((ε', .one b) : V2 P) else 0 := by
    intro ε'
    rw [sum_vtx_of_supp]
    · simp [coneP]
    · intro v h1 h2
      rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> simp_all [coneP]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : B b <;> simp [hb, bw]

lemma bw_p (ε : Fin 2) (i : Fin P.n) : bw ε (.p i) = 2 := by
  fin_cases ε <;> simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_q0 (i : Fin P.y) : bw 0 (.q i) = 2 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_q1 (i : Fin P.y) : bw 1 (.q i) = 6 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_z0 (i : Fin P.z) : bw 0 (.z i) = 0 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]
lemma bw_z1 (i : Fin P.z) : bw 1 (.z i) = 4 := by simp [bw, Fin.sum_univ_two, helperB, pr, Vtx.lev]

lemma bw_le (ε : Fin 2) (b : Base P) : bw ε b ≤ 6 := by
  fin_cases ε <;> rcases b with i | i | i <;>
    simp [bw_p, bw_q0, bw_q1, bw_z0, bw_z1]

lemma bw_mono (b : Base P) (ε : Fin 2) : bw ε b ≤ bw 1 b := by
  fin_cases ε <;> rcases b with i | i | i <;>
    simp [bw_p, bw_q0, bw_q1, bw_z0, bw_z1]

/-- total price of all helpers -/
def Wt (P : Params) : ℕ := 2 * P.n + 6 * P.y + 4 * P.z

lemma sum_bw1 : ∑ b : Base P, bw 1 b = Wt P := by
  rw [sum_base]; simp [bw_p, bw_q1, bw_z1, Wt]; ring

lemma Wt_lt : Wt P < 2 ^ P.L := by
  have := P.sixteen_n_lt
  have := P.n_val; have := P.y_val; have := P.z_val
  unfold Wt; omega

lemma sumIn_coneP_C0_le_Wt (ε : Fin 2) (B : Base P → Prop) : sumIn (coneP ε B) C0 ≤ Wt P := by
  rw [sumIn_coneP_C0, ← sum_bw1]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs
  · exact bw_mono b ε
  · exact Nat.zero_le _

/-- every helper is in the full cone of column 1 -/
lemma sumOut_le_Wt (K : V2 P → Prop) {L : V2 P → ℕ} (hL : L ≤ C0) : sumOut K L ≤ Wt P := by
  refine le_trans ?_ (sumIn_coneP_C0_le_Wt 1 (fun _ => True))
  refine le_trans ?_ (sumIn_mono _ hL)
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : w ≠ src ∧ ¬ K w
  · rw [if_pos h]
    rcases w with ⟨ε, v⟩
    rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
    · fin_cases ε
      · exact absurd rfl h.1
      · have := hL (1, .x); simp at this; simp [this]
    · simp only [coneP]; fin_cases ε <;> simp
    · have := hL (ε, .low l j); simp at this; simp [this]
    · have := hL (ε, .high g j); simp at this; simp [this]
    · have := hL (ε, .s); simp at this; simp [this]
  · rw [if_neg h]; exact Nat.zero_le _


/-! ### Cone weights of single vertices -/

lemma inCone_C0_eq (u : V2 P) :
    sumIn (inCone u) C0 = ∑ b, if Bset u.2 b then bw u.1 b else 0 :=
  sumIn_coneP_C0 _ _

lemma cone_x (ε : Fin 2) : sumIn (inCone ((ε, .x) : V2 P)) C0 = 0 := by
  rw [inCone_C0_eq]; simp [Bset]

lemma cone_one (ε : Fin 2) (a : Base P) : sumIn (inCone ((ε, .one a) : V2 P)) C0 = bw ε a := by
  rw [inCone_C0_eq, Fintype.sum_eq_single a (fun b hb => by simp [Bset, hb])]
  simp [Bset]

lemma cone_low (ε : Fin 2) (l : Line P) (j : Fin (P.L - 2)) :
    sumIn (inCone ((ε, .low l j) : V2 P)) C0 ≤ 4 * 2 ^ ε.val := by
  rw [inCone_C0_eq]
  rcases l with i | i | ⟨q, p⟩
  · rw [Fintype.sum_eq_single (Base.p i) (fun b hb => by simp [Bset, Line.base, hb])]
    simp only [Bset, Line.base, if_true, bw_p]
    fin_cases ε <;> simp
  · rw [Fintype.sum_eq_single (Base.z i) (fun b hb => by simp [Bset, Line.base, hb])]
    simp only [Bset, Line.base, if_true]
    fin_cases ε <;> simp [bw_z0, bw_z1]
  · rw [Fintype.sum_eq_add (Base.q q) (Base.p p) (by simp)
      (fun b hb => by simp [Bset, Line.base, hb.1, hb.2])]
    simp only [Bset, Line.base, true_or, or_true, if_true, bw_p]
    fin_cases ε <;> simp [bw_q0, bw_q1]

lemma cone_high (ε : Fin 2) (g : Gate P) (j : Fin (P.D - P.L)) :
    sumIn (inCone ((ε, .high g j) : V2 P)) C0 ≤ Wt P :=
  sumIn_coneP_C0_le_Wt _ _

lemma pr_mk (ε : Fin 2) (v : Vtx P) : pr ((ε, v) : V2 P) = 2 ^ (ε.val + v.lev) := rfl

/-- (VB1) cone weight ≤ 3/2 of the price -/
lemma VB1 (ε : Fin 2) (a : Vtx P) (ha : a ≠ .s) :
    2 * sumIn (inCone ((ε, a) : V2 P)) C0 ≤ 3 * pr ((ε, a) : V2 P) := by
  rw [pr_mk]
  rcases a with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
  · rw [cone_x]; omega
  · rw [cone_one]; simp only [Vtx.lev]
    fin_cases ε <;> rcases b with i | i | i <;> simp [bw_p, bw_q0, bw_q1, bw_z0, bw_z1]
  · have h1 := cone_low ε l j
    have h2 : 2 ^ ε.val * 4 ≤ 2 ^ (ε.val + (j.val + 2)) := by
      rw [pow_add, pow_add]; have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow; nlinarith
    simp only [Vtx.lev]; omega
  · have h1 := cone_high ε g j
    have h2 := (Wt_lt (P := P))
    have h3 : 2 ^ P.L ≤ 2 ^ (ε.val + (P.L + j.val)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Vtx.lev]; omega
  · exact absurd rfl ha

/-- (VB2) cone weight ≤ the price, away from R -/
lemma VB2 (ε : Fin 2) (a : Vtx P) (ha : a ≠ .s) (hq : ∀ i, a ≠ .one (.q i)) :
    sumIn (inCone ((ε, a) : V2 P)) C0 ≤ pr ((ε, a) : V2 P) := by
  rw [pr_mk]
  rcases a with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
  · rw [cone_x]; exact Nat.zero_le _
  · rw [cone_one]; simp only [Vtx.lev]
    rcases b with i | i | i
    · fin_cases ε <;> simp [bw_p]
    · exact absurd rfl (hq i)
    · fin_cases ε <;> simp [bw_z0, bw_z1]
  · have h1 := cone_low ε l j
    have h2 : 2 ^ ε.val * 4 ≤ 2 ^ (ε.val + (j.val + 2)) := by
      rw [pow_add, pow_add]; have : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow; nlinarith
    simp only [Vtx.lev]; omega
  · have h1 := cone_high ε g j
    have h2 := (Wt_lt (P := P))
    have h3 : 2 ^ P.L ≤ 2 ^ (ε.val + (P.L + j.val)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Vtx.lev]; omega
  · exact absurd rfl ha

/-! ### Edges of H -/

lemma base_through {l : Line P} {g : Gate P} (h : l.through g) {c : Base P} (hc : l.base c) :
    GB g c := by
  rcases l with i | i | ⟨q, p⟩ <;> simp only [Line.base, Line.through] at h hc
  · subst hc; exact h
  · subst hc; exact h
  · rcases hc with rfl | rfl
    · exact h.1
    · exact h.2

lemma edge_fwd {a b : Vtx P} (h : Edge a b) (hb : b ≠ .s) :
    (b.lev = a.lev + 1 ∧ ∀ c, Bset a c → Bset b c) ∨ (b.lev = a.lev ∧ ∀ i, a ≠ .one (.q i)) := by
  rcases a with _ | a | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> rcases b with _ | b | ⟨l', j'⟩ | ⟨g', j'⟩ | _ <;>
    simp only [Edge] at h
  · exact Or.inl ⟨rfl, fun c hc => hc.elim⟩
  · refine Or.inr ⟨rfl, fun i hi => ?_⟩
    cases hi; exact h.1
  · refine Or.inl ⟨by simp [Vtx.lev, h.1], fun c hc => ?_⟩
    simp only [Bset] at hc ⊢; subst hc; exact h.2
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl ⟨by simp [Vtx.lev, hj], fun c hc => hc⟩
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · refine Or.inl ⟨by simp only [Vtx.lev]; omega, fun c hc => base_through h.2.2 hc⟩
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl ⟨by simp only [Vtx.lev]; omega, fun c hc => hc⟩
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · exact absurd rfl hb

lemma edge_bwd {a b : Vtx P} (h : Edge b a) (ha : a ≠ .s) :
    (b.lev + 1 = a.lev) ∨ (b.lev = a.lev ∧ ∀ i, a ≠ .one (.q i)) := by
  rcases b with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> rcases a with _ | a | ⟨l', j'⟩ | ⟨g', j'⟩ | _ <;>
    simp only [Edge] at h
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun i hi => ?_⟩
    cases hi; exact h.2
  · exact Or.inl (by simp [Vtx.lev, h.1])
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl (by simp [Vtx.lev, hj])
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · exact Or.inl (by simp only [Vtx.lev]; omega)
  · rcases h with ⟨rfl, hj⟩ | rfl
    · exact Or.inl (by simp only [Vtx.lev]; omega)
    · exact Or.inr ⟨rfl, fun i hi => by cases hi⟩
  · exact absurd rfl ha

lemma edge_class {a b : Vtx P} (h : (H P).Adj a b) (ha : a ≠ .s) (hb : b ≠ .s) :
    (b.lev = a.lev + 1 ∧ ∀ c, Bset a c → Bset b c) ∨ (b.lev = a.lev ∧ ∀ i, a ≠ .one (.q i)) ∨
      b.lev + 1 = a.lev := by
  rcases (H_adj.1 h).2 with h | h
  · rcases edge_fwd h hb with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases edge_bwd h ha with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- the top index of the high part -/
def topJ (P : Params) : Fin (P.D - P.L) := ⟨P.D - P.L - 1, by have := P.L_lt_D; omega⟩

lemma adj_to_s {a : Vtx P} (h : (H P).Adj a .s) : ∃ g, a = .high g (topJ P) := by
  rcases (H_adj.1 h).2 with h | h
  · rcases a with _ | a | ⟨l, j⟩ | ⟨g, j⟩ | _ <;> simp only [Edge] at h
    refine ⟨g, ?_⟩
    congr 1; ext; simp only [topJ]; omega
  · simp [Edge] at h

lemma lev_topJ (g : Gate P) : (Vtx.high g (topJ P)).lev + 1 = P.D := by
  simp only [Vtx.lev, topJ]; have := P.L_lt_D; omega

/-! ### Two gates: inequality (3) -/

lemma gate_union (g₁ g₂ : Gate P) : (g₁.A ∪ g₂.A).card + (g₁.I ∪ g₂.I).card ≤ P.r - 1 := by
  have hAU : (g₁.A ∪ g₂.A).card ≤ P.n := by
    simpa using Finset.card_le_univ (g₁.A ∪ g₂.A)
  have hIU : (g₁.I ∪ g₂.I).card ≤ P.y := by
    simpa using Finset.card_le_univ (g₁.I ∪ g₂.I)
  have hA : (g₁.A ∪ g₂.A).card + 1 ≤ g₁.A.card + g₂.A.card := by
    rw [← Finset.card_union_add_card_inter]
    have : 0 < (g₁.A ∩ g₂.A).card :=
      Finset.card_pos.2 ⟨pstar P, Finset.mem_inter.2 ⟨g₁.pstar_mem, g₂.pstar_mem⟩⟩
    omega
  have hI : (g₁.I ∪ g₂.I).card ≤ g₁.I.card + g₂.I.card := Finset.card_union_le _ _
  have c1 := g₁.cls; have c2 := g₂.cls
  simp only [P.r_val, P.c_val, P.n_val, P.m_val, P.t_val, P.c'_val, P.b_val, P.y_val] at c1 c2 hAU hIU ⊢
  omega

/-! ### The invariant -/

/-- (0, s) -/
def s0 : V2 P := (0, .s)

/-- The invariant on tokens. -/
def Good (u : V2 P) (L : V2 P → ℕ) : Prop :=
  if u = tgt then False
  else if u = s0 then
    ∃ g : Gate P, pr (s0 : V2 P) + sumOut (inCone ((0, .high g (topJ P)) : V2 P)) L ≤ price L
  else pr u + sumOut (inCone u) L ≤ price L

lemma not_inCone_src (u : V2 P) : ¬ inCone u src := not_coneP_src _ _

lemma good_leaf (w : V2 P) (hw : 1 ≤ C0 w) : Good w (Pi.single w 1) := by
  have hprice : price (Pi.single w 1) = pr w := by
    simp [price, Pi.single_apply]
  have hout : sumOut (inCone w) (Pi.single w 1) = 0 := by
    rw [sumOut, Finset.sum_eq_single w]
    · rcases w with ⟨ε, v⟩
      rcases v with _ | b | ⟨l, j⟩ | ⟨g, j⟩ | _
      · fin_cases ε
        · simp [src]
        · simp at hw
      · simp [inCone, coneP, Bset]
      · simp at hw
      · simp at hw
      · simp at hw
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have h1 : w ≠ tgt := by rintro rfl; simp [tgt] at hw
  have h2 : w ≠ s0 := by rintro rfl; simp [s0] at hw
  simp [Good, h1, h2, hprice, hout]

lemma cone_gate1 (g : Gate P) (j : Fin (P.D - P.L)) :
    sumIn (inCone ((1, .high g j) : V2 P)) C0 = 2 * g.A.card + 6 * g.I.card + 4 * g.B.card := by
  rw [inCone_C0_eq, sum_base]
  simp only [bw_p, bw_q1, bw_z1]
  rw [sum_ite_card' (fun i => Bset (Vtx.high g j) (Base.p i)) g.A (fun _ => Iff.rfl),
    sum_ite_card' (fun i => Bset (Vtx.high g j) (Base.q i)) g.I (fun _ => Iff.rfl),
    sum_ite_card' (fun i => Bset (Vtx.high g j) (Base.z i)) g.B (fun _ => Iff.rfl)]

lemma cone_gates0 (g₁ g₂ : Gate P) :
    sumIn (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) C0 =
      2 * (g₁.A ∪ g₂.A).card + 2 * (g₁.I ∪ g₂.I).card := by
  rw [sumIn_coneP_C0, sum_base]
  simp only [bw_p, bw_q0, bw_z0, ite_self, Finset.sum_const_zero, add_zero]
  rw [sum_ite_card' (fun i => GB g₁ (Base.p i) ∨ GB g₂ (Base.p i)) (g₁.A ∪ g₂.A)
      (fun _ => Finset.mem_union.symm),
    sum_ite_card' (fun i => GB g₁ (Base.q i) ∨ GB g₂ (Base.q i)) (g₁.I ∪ g₂.I)
      (fun _ => Finset.mem_union.symm)]

lemma one_le_r : 1 ≤ P.r := by rw [P.r_val]; norm_num

lemma pr_high_top (ε : Fin 2) (g : Gate P) :
    2 * pr ((ε, .high g (topJ P)) : V2 P) = 2 ^ (ε.val + P.D) := by
  rw [pr_mk, ← lev_topJ g, ← pow_succ']; congr 1

lemma good_step {u v : V2 P} {L₁ L₂ : V2 P → ℕ} (hadj : (G2 P).Adj u v) (h1 : Good u L₁)
    (h2 : Good u L₂) (hle : L₁ + L₂ ≤ C0) : Good v (L₁ + L₂) := by
  have hL : ∀ w, L₁ w + L₂ w ≤ C0 w := fun w => hle w
  have hL1 : L₁ ≤ C0 := fun w => le_trans (Nat.le_add_right _ _) (hL w)
  have hL2 : L₂ ≤ C0 := fun w => le_trans (Nat.le_add_left _ _) (hL w)
  have hsrc : L₁ src + L₂ src ≤ 2 * P.Q - 2 * P.r := by have := hL src; simpa using this
  have hrQ := (r_le_Q (P := P)); have hr1 := (one_le_r (P := P))
  have hQ : P.Q = 2 ^ P.D := rfl
  rw [SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at hadj
  rcases u with ⟨εu, a⟩; rcases v with ⟨εv, b⟩
  simp only at hadj
  by_cases hut : ((εu, a) : V2 P) = tgt
  · simp [Good, hut] at h1
  by_cases hus : ((εu, a) : V2 P) = s0
  · -- u = (0, s)
    simp only [Good, hut, hus, if_false, if_true] at h1 h2
    obtain ⟨g₁, hg₁⟩ := h1; obtain ⟨g₂, hg₂⟩ := h2
    simp only [s0, Prod.mk.injEq] at hus; obtain ⟨rfl, rfl⟩ := hus
    have hp1 := price_split _ (not_inCone_src ((0, .high g₁ (topJ P)) : V2 P)) L₁
    have hp2 := price_split _ (not_inCone_src ((0, .high g₂ (topJ P)) : V2 P)) L₂
    have hprs0 : pr (s0 : V2 P) = 2 ^ P.D := by simp [pr, s0, Vtx.lev]
    by_cases hvt : ((εv, b) : V2 P) = tgt
    · exfalso
      have hK : sumIn (inCone ((0, .high g₁ (topJ P)) : V2 P)) L₁ +
          sumIn (inCone ((0, .high g₂ (topJ P)) : V2 P)) L₂ ≤ 2 * (P.r - 1) := by
        have e1 : sumIn (inCone ((0, .high g₁ (topJ P)) : V2 P)) L₁ ≤
            sumIn (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) L₁ :=
          sumIn_mono_K (fun w hw => by
            simp only [inCone, coneP, Bset] at hw ⊢
            split at hw <;> simp_all) _
        have e2 : sumIn (inCone ((0, .high g₂ (topJ P)) : V2 P)) L₂ ≤
            sumIn (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) L₂ :=
          sumIn_mono_K (fun w hw => by
            simp only [inCone, coneP, Bset] at hw ⊢
            split at hw <;> simp_all) _
        have e3 := sumIn_mono (coneP 0 (fun b => GB g₁ b ∨ GB g₂ b)) hle
        rw [sumIn_add, cone_gates0] at e3
        have := gate_union g₁ g₂
        omega
      have : 2 * 2 ^ P.D ≤ 2 * P.Q - 2 * P.r + 2 * (P.r - 1) := by
        rw [hprs0] at hg₁ hg₂; omega
      omega
    · have hvs : ((εv, b) : V2 P) ≠ s0 := by
        rintro h; simp only [s0, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
        · exact h rfl
        · exact SimpleGraph.irrefl _ h
      simp only [Good, hvt, hvs, if_false]
      have hb : b ≠ .s := by
        rintro rfl
        rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
        · fin_cases εv
          · exact h rfl
          · exact hvt rfl
        · exact SimpleGraph.irrefl _ h
      obtain ⟨g, rfl⟩ : ∃ g, b = .high g (topJ P) := by
        rcases hadj with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h.symm hb
        · exact adj_to_s h.symm
      have hεv : εv = 0 := by
        rcases hadj with ⟨-, h⟩ | ⟨-, h⟩
        · simp at h
        · exact h.symm
      subst hεv
      have hpr := pr_high_top 0 g
      have hout := sumOut_le_Wt (inCone ((0, .high g (topJ P)) : V2 P)) hle
      have hW := (Wt_lt (P := P))
      have hLD := P.two_pow_L_le_D 0 (by have := P.L_lt_D; omega)
      rw [price_add]
      simp only [Fin.val_zero, zero_add] at hpr
      rw [hprs0] at hg₁ hg₂
      omega
  · -- u generic
    have ha : a ≠ .s := by
      rintro rfl
      fin_cases εu
      · exact hus rfl
      · exact hut rfl
    simp only [Good, hut, hus, if_false] at h1 h2
    have hp1 := price_split _ (not_inCone_src ((εu, a) : V2 P)) L₁
    have hp2 := price_split _ (not_inCone_src ((εu, a) : V2 P)) L₂
    by_cases hvt : ((εv, b) : V2 P) = tgt
    · exfalso
      simp only [tgt, Prod.mk.injEq] at hvt; obtain ⟨rfl, rfl⟩ := hvt
      rcases hadj with ⟨-, h⟩ | ⟨h, hε⟩
      · exact ha h
      obtain ⟨g, rfl⟩ := adj_to_s h
      subst hε
      have hpr := pr_high_top 1 g
      have hc := cone_gate1 g (topJ P)
      have hcard := g.card_le
      have e3 := sumIn_mono (inCone ((1, .high g (topJ P)) : V2 P)) hle
      rw [sumIn_add, hc] at e3
      simp only [Fin.val_one] at hpr
      have : 2 ^ (1 + P.D) = 2 * P.Q := by rw [hQ, pow_add]; norm_num
      omega
    by_cases hvs : ((εv, b) : V2 P) = s0
    · simp only [s0, Prod.mk.injEq] at hvs; obtain ⟨rfl, rfl⟩ := hvs
      rcases hadj with ⟨-, h⟩ | ⟨h, hε⟩
      · exact absurd h ha
      obtain ⟨g, rfl⟩ := adj_to_s h
      subst hε
      simp only [Good, s0, tgt, if_true, Prod.mk.injEq, Fin.zero_eq_one_iff, false_and, if_false]
      refine ⟨g, ?_⟩
      have hpr := pr_high_top 0 g
      have hprs0 : pr ((0, .s) : V2 P) = 2 ^ P.D := by simp [pr, Vtx.lev]
      simp only [Fin.val_zero, zero_add] at hpr
      rw [sumOut_add, price_add]
      omega
    · have hb : b ≠ .s := by
        rintro rfl
        fin_cases εv
        · exact hvs rfl
        · exact hvt rfl
      simp only [Good, hvt, hvs, if_false]
      -- the edge condition
      have hdiff := sumOut_le (inCone ((εu, a) : V2 P)) (inCone ((εv, b) : V2 P)) (L₁ + L₂)
      have hdiff2 := sumIn_mono (fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w) hle
      have hsub := sumIn_mono_K (L := C0) (K := fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w)
        (K' := inCone ((εu, a) : V2 P)) (fun w hw => hw.1)
      have EC : pr ((εv, b) : V2 P) +
          sumIn (fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w) C0 ≤
          2 * pr ((εu, a) : V2 P) := by
        have hzero : (∀ w, inCone ((εu, a) : V2 P) w → inCone ((εv, b) : V2 P) w) →
            sumIn (fun w => inCone ((εu, a) : V2 P) w ∧ ¬ inCone ((εv, b) : V2 P) w) C0 = 0 := by
          intro hsub
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [if_neg]; exact fun h => h.2 (hsub w h.1)
        have v1 := VB1 εu a ha
        rcases hadj with ⟨hne, rfl⟩ | ⟨h, rfl⟩
        · rcases (show εu = 0 ∨ εu = 1 by fin_cases εu <;> simp) with rfl | rfl <;>
            rcases (show εv = 0 ∨ εv = 1 by fin_cases εv <;> simp) with rfl | rfl
          · exact absurd rfl hne
          · rw [hzero]
            · simp only [pr_mk, Fin.val_zero, Fin.val_one, zero_add]
              rw [pow_add]; omega
            · intro w hw
              simp only [inCone, coneP] at hw ⊢
              split at hw
              · exact ⟨Fin.le_def.2 (by have := w.1.isLt; simp; omega), hw.2⟩
              · exact hw.elim
          · simp only [pr_mk, Fin.val_zero, Fin.val_one, zero_add] at v1 ⊢
            have : 2 ^ (1 + a.lev) = 2 * 2 ^ a.lev := by rw [pow_add]; norm_num
            omega
          · exact absurd rfl hne
        · rcases edge_class h ha hb with ⟨hlev, hB⟩ | ⟨hlev, hq⟩ | hlev
          · rw [hzero]
            · simp only [pr_mk, hlev, add_zero]
              rw [← add_assoc, pow_succ]; omega
            · intro w hw
              simp only [inCone, coneP] at hw ⊢
              split at hw
              · exact ⟨hw.1, hB _ hw.2⟩
              · exact hw.elim
          · have v2 := VB2 εu a ha hq
            simp only [pr_mk, hlev] at v2 ⊢
            omega
          · simp only [pr_mk] at v1 ⊢
            rw [← hlev] at v1 ⊢
            have : 2 ^ (εu.val + (b.lev + 1)) = 2 * 2 ^ (εu.val + b.lev) := by
              rw [← add_assoc, pow_succ]; ring
            omega
      rw [price_add]
      have := sumOut_add (inCone ((εu, a) : V2 P)) L₁ L₂
      omega

/-! ### Section 2 main result -/

theorem C0_unsolvable {D : PebbleDistribution (V2 P)} (h : IsReachable (G2 P) C0 D) :
    D tgt = 0 := by
  by_contra hD
  obtain ⟨L, -, hg⟩ := token_invariant (G := G2 P) C0 Good good_leaf
    (fun u v L₁ L₂ hadj h1 h2 hle => good_step hadj h1 h2 hle) h (Nat.one_le_iff_ne_zero.2 hD)
  simp [Good] at hg

end

end PebblingLean
