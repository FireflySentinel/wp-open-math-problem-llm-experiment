import Cerny.Closure
import Cerny.Relations

/-!
# Sections 4.2 and 5: a stable layer, and counting fast pairs inside the closed sets
-/

open Finset

namespace Cerny

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- In a monotone chain of finsets, the number of strict steps is bounded by the growth. -/
lemma card_changes_le (s : ℕ → Finset Q) (N : ℕ) (hs : ∀ i < N, s i ⊆ s (i + 1)) :
    ((range N).filter (fun i => s i ≠ s (i + 1))).card + (s 0).card ≤ (s N).card := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun i hi => hs i (by omega))
    have hsub := hs N (by omega)
    rw [range_add_one, filter_insert]
    split_ifs with h
    · have hlt : (s N).card < (s (N + 1)).card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, h⟩)
      have := card_insert_le N ((range N).filter (fun i => s i ≠ s (i + 1)))
      omega
    · have := card_le_card hsub
      omega

/-- With few classes and many layers, some layer is stable for all classes. -/
lemma exists_stable (K P n : ℕ) (U : ℕ → Fin K → Finset Q)
    (hmono : ∀ i < P, ∀ j, U i j ⊆ U (i + 1) j) (hn : ∀ i j, (U i j).card ≤ n)
    (hP : K * n < P) : ∃ i < P, ∀ j, U i j = U (i + 1) j := by
  classical
  by_contra hno
  push Not at hno
  have hsub : range P ⊆ (univ : Finset (Fin K)).biUnion
      (fun j => (range P).filter (fun i => U i j ≠ U (i + 1) j)) := by
    intro i hi
    obtain ⟨j, hj⟩ := hno i (mem_range.1 hi)
    exact mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨hi, hj⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := (univ : Finset (Fin K)))
    (t := fun j => (range P).filter (fun i => U i j ≠ U (i + 1) j))
  have h3 : ∀ j ∈ (univ : Finset (Fin K)),
      ((range P).filter (fun i => U i j ≠ U (i + 1) j)).card ≤ n := by
    intro j _
    have := card_changes_le (fun i => U i j) P (fun i hi => hmono i hi j)
    have := hn P j
    omega
  have h4 := sum_le_sum h3
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
  rw [card_range] at h1
  omega

variable {δ : Q → α → Q}

/-- Ordered fast pairs inside X are bounded by |X| times a degree bound. -/
lemma card_pairsE_le (a : ℕ) (X : Finset Q) (D : ℕ) (hD : ∀ y ∈ X, degE δ a X y ≤ D) :
    (pairsE δ a X).card ≤ X.card * D := by
  classical
  have hsub : pairsE δ a X ⊆ X.biUnion
      (fun y => (X.filter (fun z => z ≠ y ∧ Mergeable δ a y z)).image (Prod.mk y)) := by
    intro pq hpq
    rw [mem_pairsE] at hpq
    rw [mem_biUnion]
    refine ⟨pq.1, hpq.1.1, mem_image.2 ⟨pq.2, mem_filter.2 ⟨hpq.1.2, Ne.symm hpq.2.1, hpq.2.2⟩,
      Prod.mk.eta⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ y ∈ X, ((X.filter (fun z => z ≠ y ∧ Mergeable δ a y z)).image (Prod.mk y)).card
      ≤ ∑ y ∈ X, D := sum_le_sum (fun y hy => card_image_le.trans (by
          have := hD y hy; unfold degE at this; convert this))
    _ = X.card * D := by simp

open Classical in
/-- Closed neighbourhood minus the point itself. -/
lemma card_slow_add_degE (a : ℕ) (X : Finset Q) {y : Q} (hy : y ∈ X) :
    (X.filter (fun z => z ≠ y ∧ ¬ Mergeable δ a y z)).card + degE δ a X y + 1 = X.card := by
  classical
  have h := card_NF_add_degE (δ := δ) a X y
  have e : NF δ a X y = insert y (X.filter (fun z => z ≠ y ∧ ¬ Mergeable δ a y z)) := by
    ext z
    simp only [mem_NF, mem_insert, mem_filter]
    constructor
    · rintro ⟨hz, h | h⟩
      · exact Or.inl h
      · by_cases hzy : z = y
        · exact Or.inl hzy
        · exact Or.inr ⟨hz, hzy, h⟩
    · rintro (rfl | ⟨hz, hzy, h⟩)
      · exact ⟨hy, Or.inl rfl⟩
      · exact ⟨hz, Or.inr h⟩
  rw [e, card_insert_of_notMem (by simp)] at h
  omega

namespace Setup

variable (Su : Setup δ)

open Classical in
/-- Sections 4 and 5, finitary form (the case 2s ≥ 1 - c): if S is not compressed within t'
steps, short-word images have small internal fast degrees, and the short-word images fall into
K classes in which few points miss the threshold b, then
2t ≤ 2 C(n - D0, 2) + K n Dthr' with D0 = b - e. -/
theorem sec45_count (hsc : StronglyConnected δ) (hsync : Synchronizing δ) (S : Finset Q)
    (t t' b K Dthr' ex : ℕ) (cls : Finset Q → Fin K)
    (hS : ∀ w : List α, w.length ≤ t' → (img δ S w).card = S.card) (hk : 2 ≤ S.card)
    (htL : t + Su.L ≤ t')
    (hint : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      degE δ (t + Su.P) (img δ Su.R u) y < Dthr')
    (hcls : ∀ u u' : List α, u.length ≤ Su.P → u'.length ≤ Su.P →
      cls (img δ Su.R u) = cls (img δ Su.R u') →
      ((img δ Su.R u').filter (fun y => ((img δ Su.R u).filter
        (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card < b)).card ≤ ex)
    (hnum : b + ex + (Su.e + Dthr') ≤ Su.m)
    (hP : K * Fintype.card Q < Su.P)
    (hD0 : 1 ≤ b - Su.e) :
    2 * t ≤ 2 * Nat.choose (Fintype.card Q - (b - Su.e)) 2 + K * (Fintype.card Q * Dthr') := by
  classical
  obtain ⟨s0, -⟩ := card_pos.1 (by omega : 0 < S.card)
  haveI : Nonempty Q := ⟨s0⟩
  -- internal slow degrees
  have hdegY : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      Su.m ≤ ((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card +
        (Su.e + Dthr') := by
    intro u hu y hy
    have h1 := hint u hu y hy
    have h2 := Su.Ru_loss u hu
    have h3 := card_slow_add_degE (δ := δ) (t + Su.P) (img δ Su.R u) hy
    omega
  -- classes and their first representatives
  have hex : ∀ j : Fin K, ∃ (lev : ℕ) (u : List α),
      ((∃ u : List α, u.length ≤ Su.P ∧ cls (img δ Su.R u) = j) →
        (u.length = lev ∧ lev ≤ Su.P ∧ cls (img δ Su.R u) = j ∧
          ∀ u' : List α, u'.length ≤ Su.P → cls (img δ Su.R u') = j → lev ≤ u'.length)) ∧
      (¬ (∃ u : List α, u.length ≤ Su.P ∧ cls (img δ Su.R u) = j) → lev = Su.P + 1) := by
    intro j
    by_cases hav : ∃ u : List α, u.length ≤ Su.P ∧ cls (img δ Su.R u) = j
    · have hP' : ∃ ℓ, ∃ u : List α, u.length = ℓ ∧ ℓ ≤ Su.P ∧ cls (img δ Su.R u) = j := by
        obtain ⟨u, hu, hc⟩ := hav; exact ⟨_, u, rfl, hu, hc⟩
      obtain ⟨u, hul, hP1, hc⟩ := Nat.find_spec hP'
      exact ⟨Nat.find hP', u, fun _ => ⟨hul, hP1, hc,
        fun u' hu' hc' => Nat.find_min' hP' ⟨u', rfl, hu', hc'⟩⟩, fun h => absurd hav h⟩
    · exact ⟨Su.P + 1, [], fun h => absurd h hav, fun _ => rfl⟩
  choose lev uj hspec using hex
  have lev_spec : ∀ j, lev j ≤ Su.P → (uj j).length = lev j ∧ cls (img δ Su.R (uj j)) = j := by
    intro j hj
    by_cases hav : ∃ u : List α, u.length ≤ Su.P ∧ cls (img δ Su.R u) = j
    · obtain ⟨a1, -, a3, -⟩ := (hspec j).1 hav; exact ⟨a1, a3⟩
    · have := (hspec j).2 hav; omega
  have lev_le : ∀ u : List α, u.length ≤ Su.P → lev (cls (img δ Su.R u)) ≤ u.length := by
    intro u hu
    have hav : ∃ u' : List α, u'.length ≤ Su.P ∧ cls (img δ Su.R u') = cls (img δ Su.R u) :=
      ⟨u, hu, rfl⟩
    exact ((hspec _).1 hav).2.2.2 u hu rfl
  -- same class gives inclusion
  have HC : ∀ i, i ≤ Su.P → ∀ u u' : List α, u.length ≤ i → u'.length ≤ i →
      cls (img δ Su.R u) = cls (img δ Su.R u') →
      Su.Ucl t b i (img δ Su.R u') ⊆ Su.Ucl t b i (img δ Su.R u) := by
    intro i hi u u' hu hu' hc
    have h := Su.subset_Ucl_of_close (t := t) (b := b) hi hu hu' (Su.e + Dthr') ex
      (hdegY u' (hu'.trans hi)) (hcls u u' (hu.trans hi) (hu'.trans hi) hc) hnum
    exact Su.Ucl_min h (Su.Ucl_closed i _)
  -- the layered family
  let U : ℕ → Fin K → Finset Q := fun i j =>
    if lev j ≤ i then Su.Ucl t b i (img δ Su.R (uj j)) else ∅
  have hmono : ∀ i < Su.P, ∀ j, U i j ⊆ U (i + 1) j := by
    intro i hi j
    simp only [U]
    split_ifs with h1 h2
    · exact Su.Ucl_layer_mono hi _
    · omega
    · exact empty_subset _
    · exact empty_subset _
  obtain ⟨i, hiP, hst⟩ := exists_stable K Su.P (Fintype.card Q) U hmono
    (fun i j => card_le_univ _) hP
  -- every image Rw lies in a set of the stable layer
  have hinv : ∀ w : List α, ∃ j, lev j ≤ i ∧
      img δ Su.R w ⊆ Su.Ucl t b i (img δ Su.R (uj j)) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have h0 := lev_le [] (by simp)
      simp only [List.length_nil] at h0
      refine ⟨cls (img δ Su.R []), by omega, ?_⟩
      obtain ⟨hl, hc⟩ := lev_spec (cls (img δ Su.R [])) (by omega)
      have := HC i hiP.le (uj (cls (img δ Su.R []))) [] (by omega) (by simp) hc
      exact (Su.subset_Ucl i _).trans this
    | append_singleton w a ih =>
      obtain ⟨j, hj, hw⟩ := ih
      obtain ⟨hl, hc⟩ := lev_spec j (by omega)
      have hlen' : (uj j ++ [a]).length ≤ i + 1 := by simp; omega
      have hlj' : lev (cls (img δ Su.R (uj j ++ [a]))) ≤ i + 1 :=
        (lev_le _ (by omega)).trans hlen'
      obtain ⟨hl', hc'⟩ := lev_spec (cls (img δ Su.R (uj j ++ [a]))) (by omega)
      set j' := cls (img δ Su.R (uj j ++ [a])) with hj'
      have step1 : img δ Su.R (w ++ [a]) ⊆ Su.Ucl t b (i + 1) (img δ Su.R (uj j ++ [a])) := by
        rw [img_append]
        calc img δ (img δ Su.R w) [a] ⊆ img δ (Su.Ucl t b i (img δ Su.R (uj j))) [a] :=
              img_mono hw _
          _ ⊆ Su.Ucl t b (i + 1) (img δ (img δ Su.R (uj j)) [a]) := Su.Ucl_letter hiP _ a
          _ = Su.Ucl t b (i + 1) (img δ Su.R (uj j ++ [a])) := by rw [img_append]
      have step2 : Su.Ucl t b (i + 1) (img δ Su.R (uj j ++ [a])) ⊆
          Su.Ucl t b (i + 1) (img δ Su.R (uj j')) :=
        HC (i + 1) hiP (uj j') (uj j ++ [a]) (by omega) hlen' hc'
      have hU1 : U (i + 1) j' = Su.Ucl t b (i + 1) (img δ Su.R (uj j')) := by
        simp only [U]; rw [if_pos hlj']
      have hlj'i : lev j' ≤ i := by
        by_contra hcon
        have hU0 : U i j' = ∅ := by simp only [U]; rw [if_neg hcon]
        have h := hst j'
        rw [hU0, hU1] at h
        obtain ⟨z, hz⟩ := img_nonempty (δ := δ) Su.R_nonempty (uj j')
        have := Su.subset_Ucl (t := t) (b := b) (i + 1) _ hz
        rw [← h] at this
        simp at this
      have hU0 : U i j' = Su.Ucl t b i (img δ Su.R (uj j')) := by
        simp only [U]; rw [if_pos hlj'i]
      refine ⟨j', hlj'i, ?_⟩
      rw [← hU0, hst j', hU1]
      exact step1.trans step2
  -- the closed sets of the stable layer and Section 5
  let ι := {j : Fin K // lev j ≤ i}
  let X : ι → Finset Q := fun j => img δ Su.R (uj j.1)
  let Uj : ι → Finset Q := fun j => Su.Ucl t b i (X j)
  let Fs : Q → Q → Prop := fun p q => ¬ Mergeable δ t p q ∨ ∃ j : ι, p ∈ X j ∧ q ∈ X j
  have hFs : ∀ p q, Fs p q → Fs q p := by
    rintro p q (h | ⟨j, hp, hq⟩)
    · exact Or.inl (fun hm => h hm.symm)
    · exact Or.inr ⟨j, hq, hp⟩
  have hbm : b ≤ Su.m := by omega
  have hlenj : ∀ j : ι, (uj j.1).length ≤ Su.P := by
    intro j
    have h1 := j.2
    have h2 := (lev_spec j.1 (by omega)).1
    omega
  have hX : ∀ j : ι, b - Su.e ≤ (X j).card := by
    intro j
    have := Su.Ru_loss (uj j.1) (hlenj j)
    simp only [X]
    omega
  have hXF : ∀ j : ι, ∀ p ∈ X j, ∀ q ∈ X j, p ≠ q → Fs p q :=
    fun j p hp q hq _ => Or.inr ⟨j, hp, hq⟩
  have hU : ∀ j : ι, ∀ Z : Finset Q, X j ⊆ Z →
      (∀ y, b - Su.e ≤ (Z.filter (fun z => z ≠ y ∧ Fs y z)).card → y ∈ Z) → Uj j ⊆ Z := by
    intro j Z hXZ hZ
    apply Su.Ucl_subset_of_closed hiP.le hXZ
    intro y hy
    apply hZ y
    refine hy.trans (card_le_card ?_)
    intro z hz
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1, Or.inl (fun hm => hz.2.2 (hm.mono (by omega)))⟩
  have hrel := relations_bound Fs hFs (b - Su.e) hD0
    (by have := Su.m_le_card; omega) X Uj hX hXF hU
  -- the compression chain of Sv
  set Sv := img δ S Su.v with hSv
  have hLt' : Su.L ≤ t' := by omega
  have hSv_card : Sv.card = S.card := hS Su.v (Su.hv.trans hLt')
  have hSvR : Sv ⊆ Su.R := img_mono (subset_univ S) Su.v
  have hSvinc : ∀ w : List α, w.length ≤ t → (img δ Sv w).card = Sv.card := by
    intro w hw
    rw [hSv_card, hSv, ← img_append]
    exact hS _ (by simp only [List.length_append]; have := Su.hv; omega)
  have hSvcomp : ∃ w : List α, (img δ Sv w).card < Sv.card := by
    obtain ⟨w0, hw0⟩ := hsync
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < Sv.card)
    exact ⟨w0, card_img_lt_of_ne hp hq hpq (hw0 p q)⟩
  obtain ⟨τ, -, ⟨w1, hw1l, hw1⟩, ⟨C⟩⟩ := exists_chain δ Sv hSvcomp
  have hτ : t ≤ τ := by
    by_contra hlt
    push Not at hlt
    have := hSvinc w1 (by omega)
    omega
  let E : Finset (Q × Q) := univ.filter (fun pq => pq.1 ≠ pq.2 ∧ Mergeable δ t pq.1 pq.2 ∧
    ∃ j : ι, pq.1 ∈ Uj j ∧ pq.2 ∈ Uj j)
  have h2t : 2 * t ≤ E.card := by
    apply C.two_mul_le_of_mem t hτ E
    intro k hk hkt
    have hm : Mergeable δ t (C.e1 k) (C.e2 k) := (C.merge k hk).mono (by omega)
    have hne := C.ne k hk
    obtain ⟨j, hj, hsub⟩ := hinv (C.word k)
    have hin : ∀ x ∈ C.sets k, x ∈ Uj ⟨j, hj⟩ := by
      intro x hx
      rw [C.sets_eq] at hx
      exact hsub (img_mono hSvR _ hx)
    have h1 := hin _ (C.mem1 k hk)
    have h2 := hin _ (C.mem2 k hk)
    constructor
    · simp only [E, mem_filter, mem_univ, true_and]
      exact ⟨hne, hm, ⟨j, hj⟩, h1, h2⟩
    · simp only [E, mem_filter, mem_univ, true_and]
      exact ⟨Ne.symm hne, hm.symm, ⟨j, hj⟩, h2, h1⟩
  have hsplit : E ⊆ (univ.filter (fun pq : Q × Q => pq.1 ≠ pq.2 ∧
      (∃ j, pq.1 ∈ Uj j ∧ pq.2 ∈ Uj j) ∧ ¬ Fs pq.1 pq.2)) ∪
      (univ : Finset ι).biUnion (fun j => pairsE δ t (X j)) := by
    intro pq hpq
    simp only [E, mem_filter, mem_univ, true_and] at hpq
    obtain ⟨hne, hm, hU'⟩ := hpq
    by_cases hF : Fs pq.1 pq.2
    · rcases hF with h | ⟨j, h1, h2⟩
      · exact absurd hm h
      · exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, mem_pairsE.2 ⟨⟨h1, h2⟩, hne, hm⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hne, hU', hF⟩)
  have hpairs : ∀ j : ι, (pairsE δ t (X j)).card ≤ Fintype.card Q * Dthr' := by
    intro j
    refine (card_pairsE_le t (X j) Dthr' ?_).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    intro y hy
    have h1 := hint (uj j.1) (hlenj j) y hy
    have h2 := degE_mono (δ := δ) (show t ≤ t + Su.P by omega) (X j) y
    simp only [X] at h2 ⊢
    omega
  have hbig : ((univ : Finset ι).biUnion (fun j => pairsE δ t (X j))).card ≤
      K * (Fintype.card Q * Dthr') := by
    refine card_biUnion_le.trans ?_
    calc ∑ j : ι, (pairsE δ t (X j)).card ≤ ∑ j : ι, Fintype.card Q * Dthr' :=
          sum_le_sum (fun j _ => hpairs j)
      _ = Fintype.card ι * (Fintype.card Q * Dthr') := by simp
      _ ≤ K * (Fintype.card Q * Dthr') := by
          apply Nat.mul_le_mul_right
          have := Fintype.card_subtype_le (fun j : Fin K => lev j ≤ i)
          simpa using this
  have c1 := card_le_card hsplit
  have c2 := card_union_le (univ.filter (fun pq : Q × Q => pq.1 ≠ pq.2 ∧
      (∃ j, pq.1 ∈ Uj j ∧ pq.2 ∈ Uj j) ∧ ¬ Fs pq.1 pq.2))
      ((univ : Finset ι).biUnion (fun j => pairsE δ t (X j)))
  omega

end Setup

end Cerny
