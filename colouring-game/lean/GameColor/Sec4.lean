module

public import GameColor.BlockGame
public import GameColor.Block2

@[expose] public section

/-!
# Section 4: Bob wins in a second-kind block when the matching has at least s - 1 edges

We work in the block game BWin on one second-kind block (W2). The special points and the
auxiliary endpoints may use exactly the three colours F, a, b (the set S3); the ordinary points
may use the colours Λo, which contain a and b but not F.

Bob's strategy:
* Bob plays L0 = F.
* While Alice plays an ordinary point with a colour other than a, b, Bob plays the same colour on
  the other point of the same position (P1).
* At Alice's first other move:
  1. L_i = a: Bob plays b on another empty ordinary left point; R0 is dead.
  2. R0 = a: Bob plays R_i = b; R_i = b: Bob plays R0 = a (SA).
  3. otherwise Bob plays R0 = a (P3), and then R_i = b (at the same position if Alice has just
     played L_i = b).
* Then Bob plays R_j = a in a new zone (SB), and x = F on a clean auxiliary edge between the
  zones of i and j (SC); its y is dead.
-/

namespace GameColor
namespace Sec4

open W2

section Proof

variable {h : ℕ} {C : Type*} [DecidableEq C]

/-- The block game on a second-kind block. -/
abbrev Win (S3 Λo : Finset C) (f : W2 h → Option C) (t : Bool) : Prop :=
  BWin (W2.Adj (h := h)) (W2.lam S3 Λo) f t

/-- The colour hypotheses of Section 4. -/
structure Hyp (S3 Λo : Finset C) (F a b : C) : Prop where
  hS3 : ∀ c, c ∈ S3 ↔ c = F ∨ c = a ∨ c = b
  hFa : F ≠ a
  hFb : F ≠ b
  hab : a ≠ b
  hF : F ∉ Λo
  ha : a ∈ Λo
  hb : b ∈ Λo

variable {S3 Λo : Finset C} {F a b : C}

theorem Hyp.swap (H : Hyp S3 Λo F a b) : Hyp S3 Λo F b a where
  hS3 c := by rw [H.hS3 c]; tauto
  hFa := H.hFb
  hFb := H.hFa
  hab := H.hab.symm
  hF := H.hF
  ha := H.hb
  hb := H.ha

theorem Hyp.F_mem (H : Hyp S3 Λo F a b) : F ∈ S3 := (H.hS3 F).2 (Or.inl rfl)
theorem Hyp.a_mem (H : Hyp S3 Λo F a b) : a ∈ S3 := (H.hS3 a).2 (Or.inr (Or.inl rfl))

/-- Every colour used is allowed there. -/
def Good (S3 Λo : Finset C) (f : W2 h → Option C) : Prop :=
  ∀ w c, f w = some c → c ∈ lam S3 Λo w

/-- The colouring is proper. -/
def Proper (f : W2 h → Option C) : Prop :=
  ∀ v w c, Adj v w → f v = some c → f w ≠ some c

def Inv (S3 Λo : Finset C) (f : W2 h → Option C) : Prop := Good S3 Λo f ∧ Proper f

/-- A legal move in the block game. -/
def Legal (S3 Λo : Finset C) (f : W2 h → Option C) (v : W2 h) (c : C) : Prop :=
  f v = none ∧ c ∈ lam S3 Λo v ∧ ∀ w, Adj v w → f w ≠ some c

theorem Inv.empty : Inv S3 Λo (fun _ : W2 h => (none : Option C)) :=
  ⟨fun _ _ hw => by simp at hw, fun _ _ _ _ hv => by simp at hv⟩

theorem Inv.update {f : W2 h → Option C} {v : W2 h} {c : C} (hI : Inv S3 Λo f)
    (hL : Legal S3 Λo f v c) : Inv S3 Λo (Function.update f v (some c)) := by
  obtain ⟨hG, hPr⟩ := hI
  obtain ⟨_, hc, hadj⟩ := hL
  constructor
  · intro w d hw
    by_cases hwv : w = v
    · subst hwv
      simp only [Function.update_self, Option.some.injEq] at hw
      subst hw; exact hc
    · rw [Function.update_of_ne hwv] at hw; exact hG w d hw
  · intro u w d huw hu hw
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Option.some.injEq] at hu
      subst hu
      have hwu : w ≠ u := fun e => Adj.irrefl u (by rw [e] at huw; exact huw)
      rw [Function.update_of_ne hwu] at hw
      exact hadj w huw hw
    · rw [Function.update_of_ne huv] at hu
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, Option.some.injEq] at hw
        subst hw
        exact hadj u huw.symm hu
      · rw [Function.update_of_ne hwv] at hw
        exact hPr u w d huw hu hw

theorem upd_keep {f : W2 h → Option C} {v w : W2 h} {c x : C} (hw : f w = some x)
    (hv : f v = none) : Function.update f v (some c) w = some x := by
  have hne : w ≠ v := by rintro rfl; rw [hv] at hw; exact absurd hw (by simp)
  rw [Function.update_of_ne hne]; exact hw

theorem ord_ne_of_pos {z z' : Fin 10} {i i' : Fin h} {r r' : Bool} (hp : ¬ (z' = z ∧ i' = i)) :
    (ord z' i' r' : W2 h) ≠ ord z i r := by
  intro e; cases e; exact hp ⟨rfl, rfl⟩

/-! ### Positions that have been touched -/

def dirty (f : W2 h → Option C) : Finset (Fin 10 × Fin h) :=
  Finset.univ.filter (fun p => f (ord p.1 p.2 false) ≠ none ∨ f (ord p.1 p.2 true) ≠ none)

def posOf : W2 h → Finset (Fin 10 × Fin h)
  | L0 => ∅
  | R0 => ∅
  | ord z i _ => {(z, i)}
  | aux _ _ _ => ∅

theorem posOf_card (v : W2 h) : (posOf v).card ≤ 1 := by cases v <;> simp [posOf]

theorem dirty_update (f : W2 h → Option C) (v : W2 h) (c : C) :
    dirty (Function.update f v (some c)) ⊆ dirty f ∪ posOf v := by
  intro p hp
  simp only [dirty, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
  by_cases h1 : ord p.1 p.2 false = v
  · right; subst h1; simp [posOf]
  · by_cases h2 : ord p.1 p.2 true = v
    · right; subst h2; simp [posOf]
    · left; rwa [Function.update_of_ne h1, Function.update_of_ne h2] at hp

theorem dirty_card_update (f : W2 h → Option C) (v : W2 h) (c : C) :
    (dirty (Function.update f v (some c))).card ≤ (dirty f).card + 1 :=
  calc _ ≤ (dirty f ∪ posOf v).card := Finset.card_le_card (dirty_update f v c)
    _ ≤ (dirty f).card + (posOf v).card := Finset.card_union_le _ _
    _ ≤ _ := by have := posOf_card v; omega

theorem dirty_card_update_nonord (f : W2 h → Option C) (v : W2 h) (c : C) (hv : posOf v = ∅) :
    (dirty (Function.update f v (some c))).card ≤ (dirty f).card := by
  have := Finset.card_le_card (dirty_update f v c)
  rwa [hv, Finset.union_empty] at this

theorem exists_clean (f : W2 h → Option C) (z : Fin 10) (hd : (dirty f).card < h) :
    ∃ i : Fin h, f (ord z i false) = none ∧ f (ord z i true) = none := by
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ.image (fun i : Fin h => (z, i))) ⊆ dirty f := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    simp only [dirty, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : f (ord z i false) = none
    · exact Or.inr (hcon i h0)
    · exact Or.inl h0
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun i j hij => by simpa using hij), Finset.card_univ,
    Fintype.card_fin] at this
  omega

theorem exists_zone (Z : Finset (Fin 10)) (hZ : Z.card < 10) : ∃ z, z ∉ Z := by
  by_contra hcon
  push_neg at hcon
  have : (Finset.univ : Finset (Fin 10)) ⊆ Z := fun z _ => hcon z
  have := Finset.card_le_card this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-! ### Auxiliary endpoints that have been touched -/

def AuxIn (f : W2 h → Option C) (Z : Finset (Fin 10)) : Prop :=
  ∀ zp j r, f (aux zp j r) ≠ none → zp.1.1 ∈ Z ∧ zp.1.2 ∈ Z

def zonesOf : W2 h → Finset (Fin 10)
  | L0 => ∅
  | R0 => ∅
  | ord _ _ _ => ∅
  | aux zp _ _ => {zp.1.1, zp.1.2}

theorem zonesOf_card (v : W2 h) : (zonesOf v).card ≤ 2 := by
  cases v with
  | aux zp _ _ => exact Finset.card_le_two
  | _ => simp [zonesOf]

theorem AuxIn.update {f : W2 h → Option C} {Z : Finset (Fin 10)} (hA : AuxIn f Z) (v : W2 h)
    (c : C) : AuxIn (Function.update f v (some c)) (Z ∪ zonesOf v) := by
  intro zp j r hne
  by_cases hv : aux zp j r = v
  · subst hv; simp [zonesOf]
  · rw [Function.update_of_ne hv] at hne
    have := hA zp j r hne
    exact ⟨Finset.mem_union_left _ this.1, Finset.mem_union_left _ this.2⟩

theorem AuxIn.update_ord {f : W2 h → Option C} {Z : Finset (Fin 10)} (hA : AuxIn f Z)
    (z : Fin 10) (i : Fin h) (r : Bool) (c : C) :
    AuxIn (Function.update f (ord z i r) (some c)) Z := by
  simpa [zonesOf] using hA.update (ord z i r) c

theorem AuxIn.none {f : W2 h → Option C} {Z : Finset (Fin 10)} (hA : AuxIn f Z)
    {zp : ZonePair} {z : Fin 10} (hz : z ∉ Z) (hzp : inZ zp z) (j : Fin 5) (r : Bool) :
    f (aux zp j r) = none := by
  by_contra hne
  have := hA zp j r hne
  rcases hzp with e | e
  · exact hz (e ▸ this.1)
  · exact hz (e ▸ this.2)

/-- The zone pair of two distinct zones. -/
def pr (z z' : Fin 10) (hne : z ≠ z') : ZonePair := ⟨(min z z', max z z'), min_lt_max.2 hne⟩

theorem inZ_pr_left {z z' : Fin 10} (hne : z ≠ z') : inZ (pr z z' hne) z := by
  unfold inZ pr
  rcases le_total z z' with hle | hle
  · left; exact (min_eq_left hle).symm
  · right; exact (max_eq_left hle).symm

theorem inZ_pr_right {z z' : Fin 10} (hne : z ≠ z') : inZ (pr z z' hne) z' := by
  unfold inZ pr
  rcases le_total z z' with hle | hle
  · right; exact (max_eq_right hle).symm
  · left; exact (min_eq_right hle).symm

/-- An auxiliary edge number avoiding the one just touched. -/
def pick : W2 h → Fin 5
  | L0 => 0
  | R0 => 0
  | ord _ _ _ => 0
  | aux _ k0 _ => if k0 = 0 then 1 else 0

theorem pick_ne (v : W2 h) (P : ZonePair) (r : Bool) : aux P (pick v) r ≠ v := by
  cases v with
  | aux zp k0 r0 =>
    intro e
    simp only [aux.injEq] at e
    obtain ⟨-, hk, -⟩ := e
    simp only [pick] at hk
    split_ifs at hk with h0
    · rw [h0] at hk; exact absurd hk (by decide)
    · exact h0 hk.symm
  | _ => simp

/-! ### The final stages -/

/-- R_i = b, R_j = a in different zones, a clean auxiliary edge between them:
Bob plays its x = F and its y is dead. -/
theorem SC_bob (H : Hyp S3 Λo F a b) {f : W2 h → Option C} (hI : Inv S3 Λo f)
    {z z' : Fin 10} {i j : Fin h} (hne : z ≠ z') (hb : f (ord z i true) = some b)
    (ha : f (ord z' j true) = some a) (k : Fin 5)
    (hx : f (aux (pr z z' hne) k false) = none) (hy : f (aux (pr z z' hne) k true) = none) :
    Win S3 Λo f true := by
  refine BWin.bob (aux (pr z z' hne) k false) F hx H.F_mem ?_ ?_
  · intro w hw hwF
    cases w with
    | L0 => simp [Adj] at hw
    | R0 => simp [Adj] at hw
    | ord z'' i'' r'' => exact H.hF (hI.1 _ _ hwF)
    | aux zp' j' r' =>
      simp only [Adj] at hw
      obtain ⟨hr, rfl, rfl⟩ := hw
      cases r'
      · exact absurd rfl hr
      · rw [hy] at hwF; exact absurd hwF (by simp)
  · refine BWin.dead (aux (pr z z' hne) k true)
      (by rw [Function.update_of_ne (by simp)]; exact hy) ?_
    intro c hc
    rcases (H.hS3 c).1 hc with rfl | rfl | rfl
    · exact ⟨aux (pr z z' hne) k false, by simp [Adj], by simp⟩
    · exact ⟨ord z' j true, by simp [Adj, inZ_pr_right],
        by rw [Function.update_of_ne (by simp)]; exact ha⟩
    · exact ⟨ord z i true, by simp [Adj, inZ_pr_left],
        by rw [Function.update_of_ne (by simp)]; exact hb⟩

/-- Alice to move; afterwards at most one auxiliary edge between the two zones is touched. -/
theorem SC_alice (H : Hyp S3 Λo F a b) {f : W2 h → Option C} (hI : Inv S3 Λo f)
    {z z' : Fin 10} {i j : Fin h} (hne : z ≠ z') (hb : f (ord z i true) = some b)
    (ha : f (ord z' j true) = some a)
    (hclean : ∀ zp k r, inZ zp z' → f (aux zp k r) = none) : Win S3 Λo f false := by
  refine BWin.alice (SC_bob H hI hne hb ha 0 (hclean _ _ _ (inZ_pr_right hne))
    (hclean _ _ _ (inZ_pr_right hne))) ?_
  intro v c hv hc hadj
  have hL : Legal S3 Λo f v c := ⟨hv, hc, hadj⟩
  refine SC_bob H (hI.update hL) hne (upd_keep hb hv) (upd_keep ha hv) (pick v) ?_ ?_
  · rw [Function.update_of_ne (pick_ne v _ _)]; exact hclean _ _ _ (inZ_pr_right hne)
  · rw [Function.update_of_ne (pick_ne v _ _)]; exact hclean _ _ _ (inZ_pr_right hne)

/-- R0 = a, R_i = b: Bob plays R_j = a in a zone other than z that no touched auxiliary
endpoint sees. -/
theorem SB_bob (H : Hyp S3 Λo F a b) {f : W2 h → Option C} (hI : Inv S3 Λo f)
    (hR0 : f R0 = some a) {z : Fin 10} {i : Fin h} (hb : f (ord z i true) = some b)
    {Z : Finset (Fin 10)} (hA : AuxIn f Z) (hZ : Z.card ≤ 6) (hd : (dirty f).card < h) :
    Win S3 Λo f true := by
  obtain ⟨z', hz'⟩ := exists_zone (insert z Z)
    (by have := Finset.card_insert_le z Z; omega)
  have hzz' : z ≠ z' := fun e => hz' (by rw [← e]; exact Finset.mem_insert_self _ _)
  have hz'Z : z' ∉ Z := fun e => hz' (Finset.mem_insert_of_mem e)
  obtain ⟨j, -, hjR⟩ := exists_clean f z' hd
  have hL : Legal S3 Λo f (ord z' j true) a := by
    refine ⟨hjR, H.ha, ?_⟩
    intro w hw hwa
    cases w with
    | L0 => exact hI.2 R0 L0 a (by simp [Adj]) hR0 hwa
    | R0 => simp [Adj] at hw
    | ord z'' i'' r'' =>
      cases r''
      · exact hI.2 R0 _ a (by simp [Adj]) hR0 hwa
      · simp at hw
    | aux zp k r =>
      simp only [Adj] at hw
      rw [hA.none hz'Z hw.2 k r] at hwa; exact absurd hwa (by simp)
  refine BWin.bob _ _ hL.1 hL.2.1 hL.2.2 ?_
  refine SC_alice H (hI.update hL) hzz' (j := j) (upd_keep hb hjR) (by simp) ?_
  intro zp k r hzp
  rw [Function.update_of_ne (by simp)]
  exact hA.none hz'Z hzp k r

/-- Alice to move with R0 = a, R_i = b. -/
theorem SA_alice (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hI : Inv S3 Λo f) (hR0 : f R0 = some a) {z : Fin 10} {i : Fin h}
    (hb : f (ord z i true) = some b) {Z : Finset (Fin 10)} (hA : AuxIn f Z) (hZ : Z.card ≤ 4)
    (hd : (dirty f).card ≤ Λo.card + 2) : Win S3 Λo f false := by
  refine BWin.alice (SB_bob H hI hR0 hb hA (by omega) (by omega)) ?_
  intro v c hv hc hadj
  have hL : Legal S3 Λo f v c := ⟨hv, hc, hadj⟩
  have h1 := Finset.card_union_le Z (zonesOf v)
  have h2 := zonesOf_card v
  have h3 := dirty_card_update f v c
  exact SB_bob H (hI.update hL) (upd_keep hR0 hv) (upd_keep hb hv) (hA.update v c) (by omega)
    (by omega)

/-- L0 = F, R0 = a, no left point has b: Bob plays R_i = b in a zone that no touched auxiliary
endpoint sees. -/
theorem Q3_bob (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hI : Inv S3 Λo f) (hL0 : f L0 = some F) (hR0 : f R0 = some a)
    (hnoLb : ∀ z i, f (ord z i false) ≠ some b) {Z : Finset (Fin 10)} (hA : AuxIn f Z)
    (hZ : Z.card ≤ 4) (hd : (dirty f).card ≤ Λo.card + 1) : Win S3 Λo f true := by
  obtain ⟨z, hz⟩ := exists_zone Z (by omega)
  obtain ⟨i, -, hiR⟩ := exists_clean f z (by omega)
  have hL : Legal S3 Λo f (ord z i true) b := by
    refine ⟨hiR, H.hb, ?_⟩
    intro w hw hwb
    cases w with
    | L0 => rw [hL0] at hwb; exact H.hFb (Option.some.inj hwb)
    | R0 => simp [Adj] at hw
    | ord z' i' r' =>
      cases r'
      · exact hnoLb _ _ hwb
      · simp at hw
    | aux zp k r =>
      simp only [Adj] at hw
      rw [hA.none hz hw.2 k r] at hwb; exact absurd hwb (by simp)
  refine BWin.bob _ _ hL.1 hL.2.1 hL.2.2 ?_
  have h3 := dirty_card_update f (ord z i true) b
  exact SA_alice H hh (hI.update hL) (upd_keep hR0 hiR) (z := z) (i := i) (by simp)
    (hA.update_ord z i true b) hZ
    (by omega)

/-- After R0 = a, with the positions still paired. -/
structure P3 (S3 Λo : Finset C) (F a b : C) (f : W2 h → Option C) : Prop where
  inv : Inv S3 Λo f
  hL0 : f L0 = some F
  hR0 : f R0 = some a
  hsym : ∀ z i, f (ord z i false) = f (ord z i true)
  hcolab : ∀ z i c, f (ord z i false) = some c → c ≠ a ∧ c ≠ b
  hnoYb : ∀ zp k, f (aux zp k true) ≠ some b
  hdirty : (dirty f).card ≤ Λo.card

theorem P3_alice (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hP : P3 S3 Λo F a b f) {Z : Finset (Fin 10)} (hA : AuxIn f Z) (hZ : Z.card ≤ 2) :
    Win S3 Λo f false := by
  have hd0 := hP.hdirty
  refine BWin.alice (Q3_bob H hh hP.inv hP.hL0 hP.hR0 (fun z i e => (hP.hcolab z i b e).2 rfl) hA
    (by omega) (by omega)) ?_
  intro v c hv hc hadj
  have hL : Legal S3 Λo f v c := ⟨hv, hc, hadj⟩
  by_cases hcase : ∃ z i, v = ord z i false ∧ c = b
  · obtain ⟨z, i, rfl, hcb⟩ := hcase
    rw [hcb] at hL ⊢
    have hRi : f (ord z i true) = none := by rw [← hP.hsym]; exact hL.1
    have hL2 : Legal S3 Λo (Function.update f (ord z i false) (some b)) (ord z i true) b := by
      refine ⟨by rw [Function.update_of_ne (by simp)]; exact hRi, H.hb, ?_⟩
      intro w hw hwb
      cases w with
      | L0 =>
        rw [Function.update_of_ne (by simp), hP.hL0] at hwb
        exact H.hFb (Option.some.inj hwb)
      | R0 => simp [Adj] at hw
      | ord z' i' r' =>
        cases r'
        · rw [adj_ord_ord] at hw
          have hne : (ord z' i' false : W2 h) ≠ ord z i false := by
            intro e; cases e; simp at hw
          rw [Function.update_of_ne hne] at hwb
          exact (hP.hcolab z' i' b hwb).2 rfl
        · simp at hw
      | aux zp k r =>
        cases r
        · simp [Adj] at hw
        · rw [Function.update_of_ne (by simp)] at hwb; exact hP.hnoYb zp k hwb
    refine BWin.bob _ _ hL2.1 hL2.2.1 hL2.2.2 ?_
    have h3 := dirty_card_update f (ord z i false) b
    have h4 := dirty_card_update (Function.update f (ord z i false) (some b)) (ord z i true) b
    exact SA_alice H hh ((hP.inv.update hL).update hL2) (upd_keep (upd_keep hP.hR0 hL.1) hL2.1)
      (z := z) (i := i) (by simp) ((hA.update_ord z i false b).update_ord z i true b) (by omega) (by omega)
  · push_neg at hcase
    have h3 := dirty_card_update f v c
    have h1 := Finset.card_union_le Z (zonesOf v)
    have h2 := zonesOf_card v
    refine Q3_bob H hh (hP.inv.update hL) (upd_keep hP.hL0 hv) (upd_keep hP.hR0 hv) ?_
      (hA.update v c) (by omega) (by omega)
    intro z i hzb
    by_cases hvz : ord z i false = v
    · subst hvz
      simp only [Function.update_self, Option.some.injEq] at hzb
      exact hcase z i rfl hzb
    · rw [Function.update_of_ne hvz] at hzb
      exact (hP.hcolab z i b hzb).2 rfl

/-- Bob plays R0 = a, reaching P3. -/
theorem R0_to_P3 (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hI : Inv S3 Λo f) (hL0 : f L0 = some F) (hR0 : f R0 = none)
    (hsym : ∀ z i, f (ord z i false) = f (ord z i true))
    (hcolab : ∀ z i c, f (ord z i false) = some c → c ≠ a ∧ c ≠ b)
    (hnoYb : ∀ zp k, f (aux zp k true) ≠ some b) {Z : Finset (Fin 10)} (hA : AuxIn f Z)
    (hZ : Z.card ≤ 2) (hd : (dirty f).card ≤ Λo.card) : Win S3 Λo f true := by
  have hL : Legal S3 Λo f R0 a := by
    refine ⟨hR0, H.a_mem, ?_⟩
    intro w hw hwa
    cases w with
    | L0 => rw [hL0] at hwa; exact H.hFa (Option.some.inj hwa)
    | R0 => simp [Adj] at hw
    | ord z i r =>
      cases r
      · exact (hcolab z i a hwa).1 rfl
      · simp [Adj] at hw
    | aux zp k r => simp [Adj] at hw
  refine BWin.bob _ _ hL.1 hL.2.1 hL.2.2 ?_
  have hd' := dirty_card_update_nonord f R0 a rfl
  refine P3_alice H hh ?_ (Z := Z) (by simpa [zonesOf] using hA.update R0 a) hZ
  exact { inv := hI.update hL
          hL0 := upd_keep hL0 hR0
          hR0 := by simp
          hsym := fun z i => by
            rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; exact hsym z i
          hcolab := fun z i c e => hcolab z i c (by rwa [Function.update_of_ne (by simp)] at e)
          hnoYb := fun zp k e => hnoYb zp k (by rwa [Function.update_of_ne (by simp)] at e)
          hdirty := hd'.trans hd }

/-! ### Phase 1: same-colour answers -/

structure P1 (S3 Λo : Finset C) (F a b : C) (f : W2 h → Option C) : Prop where
  inv : Inv S3 Λo f
  hL0 : f L0 = some F
  hR0 : f R0 = none
  haux : ∀ zp j r, f (aux zp j r) = none
  hsym : ∀ z i, f (ord z i false) = f (ord z i true)
  hcolab : ∀ z i c, f (ord z i false) = some c → c ≠ a ∧ c ≠ b
  hinj : ∀ z i z' i' c, f (ord z i false) = some c → f (ord z' i' false) = some c →
    z = z' ∧ i = i'

theorem P1.swap {f : W2 h → Option C} (hP : P1 S3 Λo F a b f) : P1 S3 Λo F b a f :=
  { hP with hcolab := fun z i c e => (hP.hcolab z i c e).symm }

theorem P1.auxIn {f : W2 h → Option C} (hP : P1 S3 Λo F a b f) : AuxIn f ∅ :=
  fun zp j r e => absurd (hP.haux zp j r) e

theorem P1.dirty_le {f : W2 h → Option C} (hP : P1 S3 Λo F a b f) :
    (dirty f).card ≤ Λo.card := by
  apply Finset.card_le_card_of_injOn (fun p => (f (ord p.1 p.2 false)).getD F)
  · intro p hp
    simp only [Finset.mem_coe, dirty, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [← hP.hsym] at hp
    obtain ⟨c, hcf⟩ := Option.ne_none_iff_exists'.1 (hp.elim id id)
    have hc := hP.inv.1 _ _ hcf
    simp only [hcf, Option.getD_some, Finset.mem_coe]
    exact hc
  · intro p hp p' hp' hpp'
    simp only [Finset.mem_coe, dirty, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    rw [← hP.hsym] at hp hp'
    obtain ⟨c, hcf⟩ := Option.ne_none_iff_exists'.1 (hp.elim id id)
    obtain ⟨c', hcf'⟩ := Option.ne_none_iff_exists'.1 (hp'.elim id id)
    simp only [hcf, hcf', Option.getD_some] at hpp'
    subst hpp'
    obtain ⟨h1, h2⟩ := hP.hinj _ _ _ _ _ hcf hcf'
    exact Prod.ext h1 h2

/-- A colour Alice can put on a position is not used at any other position. -/
theorem P1.fresh {f : W2 h → Option C} (hP : P1 S3 Λo F a b f) {z : Fin 10} {i : Fin h}
    {r : Bool} {c : C} (hL : Legal S3 Λo f (ord z i r) c) {z' : Fin 10} {i' : Fin h}
    (hne : z' ≠ z ∨ i' ≠ i) (r' : Bool) : f (ord z' i' r') ≠ some c := by
  intro hc'
  have h0 : f (ord z' i' false) = some c := by
    cases r'
    · exact hc'
    · rw [hP.hsym]; exact hc'
  have h1 : f (ord z' i' true) = some c := by rw [← hP.hsym]; exact h0
  cases r
  · exact hL.2.2 (ord z' i' true) (adj_ord_ord.2 ⟨by decide, hne.imp Ne.symm Ne.symm⟩) h1
  · exact hL.2.2 (ord z' i' false) (adj_ord_ord.2 ⟨by decide, hne.imp Ne.symm Ne.symm⟩) h0

/-- Positions whose left point is empty. -/
def undone (f : W2 h → Option C) : Finset (Fin 10 × Fin h) :=
  Finset.univ.filter (fun p => f (ord p.1 p.2 false) = none)

/-- Alice played R0 = a: Bob plays R_i = b. -/
theorem P1_R0 (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hP : P1 S3 Λo F a b f) (hL : Legal S3 Λo f R0 a) :
    Win S3 Λo (Function.update f R0 (some a)) true := by
  have hd1 := (dirty_card_update_nonord f R0 a rfl).trans hP.dirty_le
  obtain ⟨i, -, hiR⟩ := exists_clean (Function.update f R0 (some a)) 0 (by omega)
  have hL2 : Legal S3 Λo (Function.update f R0 (some a)) (ord 0 i true) b := by
    refine ⟨hiR, H.hb, ?_⟩
    intro w hw hwb
    cases w with
    | L0 =>
      rw [Function.update_of_ne (by simp), hP.hL0] at hwb
      exact H.hFb (Option.some.inj hwb)
    | R0 => simp [Adj] at hw
    | ord z' i' r' =>
      cases r'
      · rw [Function.update_of_ne (by simp)] at hwb
        exact (hP.hcolab _ _ _ hwb).2 rfl
      · simp at hw
    | aux zp k r =>
      rw [Function.update_of_ne (by simp), hP.haux] at hwb; exact absurd hwb (by simp)
  refine BWin.bob _ _ hL2.1 hL2.2.1 hL2.2.2 ?_
  have h3 := dirty_card_update (Function.update f R0 (some a)) (ord 0 i true) b
  refine SA_alice H hh ((hP.inv.update hL).update hL2) (upd_keep (by simp) hiR)
    (z := 0) (i := i) (by simp) (Z := ∅) ?_ (by simp) (by omega)
  have := (hP.auxIn.update R0 a).update (ord 0 i true) b
  simpa [zonesOf] using this

/-- Alice played R_i = b on an empty position: Bob plays R0 = a. -/
theorem P1_Rb (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hP : P1 S3 Λo F a b f) {z : Fin 10} {i : Fin h} (hL : Legal S3 Λo f (ord z i true) b) :
    Win S3 Λo (Function.update f (ord z i true) (some b)) true := by
  have hL2 : Legal S3 Λo (Function.update f (ord z i true) (some b)) R0 a := by
    refine ⟨by rw [Function.update_of_ne (by simp)]; exact hP.hR0, H.a_mem, ?_⟩
    intro w hw hwa
    cases w with
    | L0 =>
      rw [Function.update_of_ne (by simp), hP.hL0] at hwa
      exact H.hFa (Option.some.inj hwa)
    | R0 => simp [Adj] at hw
    | ord z' i' r' =>
      cases r'
      · rw [Function.update_of_ne (by simp)] at hwa
        exact (hP.hcolab _ _ _ hwa).1 rfl
      · simp [Adj] at hw
    | aux zp k r => simp [Adj] at hw
  refine BWin.bob _ _ hL2.1 hL2.2.1 hL2.2.2 ?_
  have h3 := dirty_card_update f (ord z i true) b
  have h4 := dirty_card_update_nonord (Function.update f (ord z i true) (some b)) R0 a rfl
  have h5 := hP.dirty_le
  refine SA_alice H hh ((hP.inv.update hL).update hL2) (by simp)
    (z := z) (i := i) (upd_keep (by simp) hL2.1) (Z := ∅) ?_ (by simp) (by omega)
  have := (hP.auxIn.update (ord z i true) b).update R0 a
  simpa [zonesOf] using this

/-- Alice played L_i = a: Bob plays b on another empty left point and R0 is dead. -/
theorem P1_La (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hP : P1 S3 Λo F a b f) {z : Fin 10} {i : Fin h} (hL : Legal S3 Λo f (ord z i false) a) :
    Win S3 Λo (Function.update f (ord z i false) (some a)) true := by
  have hd1 := dirty_card_update f (ord z i false) a
  have hd0 := hP.dirty_le
  obtain ⟨i', hiL, -⟩ := exists_clean (Function.update f (ord z i false) (some a)) 0 (by omega)
  have hne : (ord (0 : Fin 10) i' false : W2 h) ≠ ord z i false := by
    intro e; rw [e] at hiL; simp at hiL
  have hL2 : Legal S3 Λo (Function.update f (ord z i false) (some a)) (ord 0 i' false) b := by
    refine ⟨hiL, H.hb, ?_⟩
    intro w hw hwb
    cases w with
    | L0 => simp [Adj] at hw
    | R0 =>
      rw [Function.update_of_ne (by simp), hP.hR0] at hwb; exact absurd hwb (by simp)
    | ord z'' i'' r'' =>
      cases r''
      · simp at hw
      · rw [Function.update_of_ne (by simp), ← hP.hsym] at hwb
        exact (hP.hcolab _ _ _ hwb).2 rfl
    | aux zp k r =>
      rw [Function.update_of_ne (by simp), hP.haux] at hwb; exact absurd hwb (by simp)
  refine BWin.bob _ _ hL2.1 hL2.2.1 hL2.2.2 ?_
  refine BWin.dead R0 (by simp [hP.hR0]) ?_
  intro c hc
  rcases (H.hS3 c).1 hc with rfl | rfl | rfl
  · exact ⟨L0, by simp [Adj], by simp [hP.hL0]⟩
  · exact ⟨ord z i false, by simp [Adj], by rw [Function.update_of_ne hne.symm]; simp⟩
  · exact ⟨ord 0 i' false, by simp [Adj], by simp⟩

/-- Alice played an auxiliary endpoint: Bob plays R0 = a (a chosen so that no y has b). -/
theorem P1_aux (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hP : P1 S3 Λo F a b f) {zp : ZonePair} {k : Fin 5} {r : Bool} {c : C}
    (hL : Legal S3 Λo f (aux zp k r) c) (hnb : ¬ (r = true ∧ c = b)) :
    Win S3 Λo (Function.update f (aux zp k r) (some c)) true := by
  have hd := dirty_card_update_nonord f (aux zp k r) c rfl
  refine R0_to_P3 H hh (hP.inv.update hL)
    (by rw [Function.update_of_ne (by simp)]; exact hP.hL0)
    (by rw [Function.update_of_ne (by simp)]; exact hP.hR0) ?_ ?_ ?_
    (hP.auxIn.update (aux zp k r) c)
    (by rw [Finset.empty_union]; exact zonesOf_card _) (hd.trans hP.dirty_le)
  · intro z i
    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; exact hP.hsym z i
  · intro z i c' e
    rw [Function.update_of_ne (by simp)] at e; exact hP.hcolab z i c' e
  · intro zp' k' e
    by_cases hv : (aux zp' k' true : W2 h) = aux zp k r
    · rw [hv, Function.update_self] at e
      simp only [aux.injEq] at hv
      exact hnb ⟨hv.2.2.symm, Option.some.inj e⟩
    · rw [Function.update_of_ne hv, hP.haux] at e; exact absurd e (by simp)

/-- Alice played a new colour (not a, b) on an empty position: Bob answers with the same
colour on the other point of that position. -/
theorem P1_mirror (H : Hyp S3 Λo F a b) {f : W2 h → Option C} (hP : P1 S3 Λo F a b f)
    {z : Fin 10} {i : Fin h} {r : Bool} {c : C} (hL : Legal S3 Λo f (ord z i r) c)
    (hca : c ≠ a) (hcb : c ≠ b)
    (rec : ∀ f' : W2 h → Option C, P1 S3 Λo F a b f' → (undone f').card < (undone f).card → Win S3 Λo f' false) :
    Win S3 Λo (Function.update f (ord z i r) (some c)) true := by
  have hrr : (ord z i (!r) : W2 h) ≠ ord z i r := by cases r <;> simp
  have hLf : f (ord z i false) = none := by
    cases r
    · exact hL.1
    · rw [hP.hsym]; exact hL.1
  have hRf : f (ord z i true) = none := by rw [← hP.hsym]; exact hLf
  have hother : f (ord z i (!r)) = none := by
    cases r
    · exact hRf
    · exact hLf
  have hcF : c ≠ F := fun e => H.hF (by have := hL.2.1; rw [e] at this; exact this)
  have hL2 : Legal S3 Λo (Function.update f (ord z i r) (some c)) (ord z i (!r)) c := by
    refine ⟨by rw [Function.update_of_ne hrr]; exact hother, hL.2.1, ?_⟩
    intro w hw hwc
    cases w with
    | L0 =>
      rw [Function.update_of_ne (by simp), hP.hL0] at hwc
      exact hcF (Option.some.inj hwc).symm
    | R0 =>
      rw [Function.update_of_ne (by simp), hP.hR0] at hwc
      exact absurd hwc (by simp)
    | ord z' i' r' =>
      rw [adj_ord_ord] at hw
      have hne : z' ≠ z ∨ i' ≠ i := hw.2.imp Ne.symm Ne.symm
      have hwne : (ord z' i' r' : W2 h) ≠ ord z i r := by
        intro e; cases e; simp at hne
      rw [Function.update_of_ne hwne] at hwc
      exact hP.fresh hL hne r' hwc
    | aux zp k r'' =>
      rw [Function.update_of_ne (by simp), hP.haux] at hwc
      exact absurd hwc (by simp)
  refine BWin.bob _ _ hL2.1 hL2.2.1 hL2.2.2 ?_
  have hvalL : Function.update (Function.update f (ord z i r) (some c)) (ord z i (!r)) (some c)
      (ord z i false) = some c := by cases r <;> simp
  have hvalR : Function.update (Function.update f (ord z i r) (some c)) (ord z i (!r)) (some c)
      (ord z i true) = some c := by cases r <;> simp
  have hkeep : ∀ z' i' r', ¬ (z' = z ∧ i' = i) →
      Function.update (Function.update f (ord z i r) (some c)) (ord z i (!r)) (some c)
        (ord z' i' r') = f (ord z' i' r') := by
    intro z' i' r' hp
    rw [Function.update_of_ne (ord_ne_of_pos hp), Function.update_of_ne (ord_ne_of_pos hp)]
  apply rec
  · refine ⟨(hP.inv.update hL).update hL2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hP.hL0]
    · simp [hP.hR0]
    · intro zp j r'; simp [hP.haux]
    · intro z' i'
      by_cases hp : z' = z ∧ i' = i
      · rw [hp.1, hp.2, hvalL, hvalR]
      · rw [hkeep _ _ _ hp, hkeep _ _ _ hp]; exact hP.hsym z' i'
    · intro z' i' c' e
      by_cases hp : z' = z ∧ i' = i
      · rw [hp.1, hp.2, hvalL] at e
        rw [← Option.some.inj e]; exact ⟨hca, hcb⟩
      · rw [hkeep _ _ _ hp] at e; exact hP.hcolab z' i' c' e
    · intro z1 i1 z2 i2 c1 e1 e2
      by_cases hp1 : z1 = z ∧ i1 = i
      · by_cases hp2 : z2 = z ∧ i2 = i
        · exact ⟨hp1.1.trans hp2.1.symm, hp1.2.trans hp2.2.symm⟩
        · rw [hp1.1, hp1.2, hvalL] at e1
          rw [hkeep _ _ _ hp2, ← Option.some.inj e1] at e2
          exact absurd e2 (hP.fresh hL (not_and_or.1 hp2) false)
      · by_cases hp2 : z2 = z ∧ i2 = i
        · rw [hp2.1, hp2.2, hvalL] at e2
          rw [hkeep _ _ _ hp1, ← Option.some.inj e2] at e1
          exact absurd e1 (hP.fresh hL (not_and_or.1 hp1) false)
        · rw [hkeep _ _ _ hp1] at e1
          rw [hkeep _ _ _ hp2] at e2
          exact hP.hinj _ _ _ _ _ e1 e2
  · have hsub : undone (Function.update (Function.update f (ord z i r) (some c)) (ord z i (!r))
        (some c)) ⊆ undone f := by
      intro p hp
      simp only [undone, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hne
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
      rw [upd_keep (upd_keep hd hL.1) hL2.1] at hp
      exact absurd hp (by simp)
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨(z, i), ?_, ?_⟩
    · simp [undone, hLf]
    · simp [undone, hvalL]

theorem P1_step (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) {f : W2 h → Option C}
    (hP : P1 S3 Λo F a b f)
    (rec : ∀ f' : W2 h → Option C, P1 S3 Λo F a b f' → (undone f').card < (undone f).card → Win S3 Λo f' false) :
    Win S3 Λo f false := by
  refine BWin.alice ?_ ?_
  · exact R0_to_P3 H hh hP.inv hP.hL0 hP.hR0 hP.hsym hP.hcolab
      (fun zp k e => by rw [hP.haux] at e; exact absurd e (by simp)) hP.auxIn (by simp)
      hP.dirty_le
  · intro v c hv hc hadj
    have hL : Legal S3 Λo f v c := ⟨hv, hc, hadj⟩
    cases v with
    | L0 => rw [hP.hL0] at hv; exact absurd hv (by simp)
    | R0 =>
      rcases (H.hS3 c).1 hc with hcF | hca | hcb
      · exact absurd hP.hL0 (by rw [← hcF]; exact hadj L0 (by simp [Adj]))
      · rw [hca] at hL ⊢; exact P1_R0 H hh hP hL
      · rw [hcb] at hL ⊢; exact P1_R0 H.swap hh hP.swap hL
    | ord z i r =>
      by_cases hca : c = a
      · rw [hca] at hL ⊢
        cases r
        · exact P1_La H hh hP hL
        · exact P1_Rb H.swap hh hP.swap hL
      · by_cases hcb : c = b
        · rw [hcb] at hL ⊢
          cases r
          · exact P1_La H.swap hh hP.swap hL
          · exact P1_Rb H hh hP hL
        · exact P1_mirror H hP hL hca hcb rec
    | aux zp k r =>
      by_cases hrb : r = true ∧ c = b
      · exact P1_aux H.swap hh hP.swap hL (fun hra => H.hab (hra.2.symm.trans hrb.2))
      · exact P1_aux H hh hP hL hrb

theorem P1_alice (H : Hyp S3 Λo F a b) (hh : Λo.card + 10 < h) :
    ∀ (n : ℕ) (f : W2 h → Option C), P1 S3 Λo F a b f → (undone f).card ≤ n →
      Win S3 Λo f false := by
  intro n
  induction n with
  | zero =>
    intro f hP hn
    exact P1_step H hh hP (fun f' _ hlt => absurd hlt (by omega))
  | succ n ih =>
    intro f hP hn
    exact P1_step H hh hP (fun f' hP' hlt => ih f' hP' (by omega))

end Proof

/-- Section 4. In a second-kind block where the special points and auxiliary endpoints may use
exactly F, a, b and the ordinary points may use a, b but not F, Bob (to move) wins. -/
theorem typeII_bob_wins {C : Type*} [DecidableEq C] (h : ℕ) (F a b : C) (S3 Λo : Finset C)
    (hS3 : ∀ c, c ∈ S3 ↔ c = F ∨ c = a ∨ c = b) (hFa : F ≠ a) (hFb : F ≠ b) (hab : a ≠ b)
    (hF : F ∉ Λo) (ha : a ∈ Λo) (hb : b ∈ Λo) (hh : Λo.card + 10 < h) :
    BWin (W2.Adj (h := h)) (W2.lam S3 Λo) (fun _ => none) true := by
  have H : Hyp S3 Λo F a b := ⟨hS3, hFa, hFb, hab, hF, ha, hb⟩
  have hL : Legal S3 Λo (fun _ : W2 h => (none : Option C)) L0 F :=
    ⟨rfl, H.F_mem, fun _ _ => by simp⟩
  refine BWin.bob L0 F hL.1 hL.2.1 hL.2.2 ?_
  refine P1_alice H hh _ _ ?_ le_rfl
  exact { inv := Inv.empty.update hL
          hL0 := by simp
          hR0 := by simp
          haux := fun _ _ _ => by simp
          hsym := fun _ _ => by simp
          hcolab := fun _ _ _ e => by simp at e
          hinj := fun _ _ _ _ _ e => by simp at e }

end Sec4
end GameColor
