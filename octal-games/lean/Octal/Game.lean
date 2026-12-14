import Octal.Bitwise

/-!
# Octal Games, Sprague–Grundy Theory, and Eventual Periodicity

This module formalizes finite octal games under normal play from first principles:
* octal codes (`FiniteOctalGame` and `digitOfList`)
* legal multi-heap moves (`SingleHeapMove`, `OctalStep`)
* computable `mex` and the Sprague–Grundy value `grundy` of any multi-heap position
* the Sprague–Grundy theorem (`grundy_append`, `grundy_cons`)
* the single-heap `nimValue` recursion and the certificate principle for games defined by
  `(E, U, S)`
* eventual periodicity and its boundedness consequence (`not_eventuallyPeriodic_of_unbounded`)
-/

namespace Octal.Game

open Octal.Bitwise

/-! ## 1. Finite octal games and digit bits -/

/-- A finite octal game specified by digits `d_k ∈ {0, …, 7}` with `d_0 = 0` and finite support. -/
structure FiniteOctalGame where
  digit : Nat → Fin 8
  digit_zero : digit 0 = 0
  bound : Nat
  finite_support : ∀ k > bound, digit k = 0

/-- Interpret a finite list of octal digits `[d_1, d_2, …, d_K]` as the octal code `0.d_1 d_2 … d_K`. -/
def digitOfList (code : List (Fin 8)) : Nat → Fin 8
  | 0 => 0
  | k + 1 => code.getD k 0

/-- Bit 0 (value 1): removing `k` tokens may leave `0` heaps (remove the whole heap). -/
def allowZero (d : Fin 8) : Bool := d.val % 2 == 1

/-- Bit 1 (value 2): removing `k` tokens may leave `1` positive heap. -/
def allowOne (d : Fin 8) : Bool := (d.val / 2) % 2 == 1

/-- Bit 2 (value 4): removing `k` tokens may split the remainder into `2` positive heaps. -/
def allowTwo (d : Fin 8) : Bool := (d.val / 4) % 2 == 1

/-- Every `FiniteOctalGame` has an equivalent finite list of octal digits `0.d_1 … d_K`. -/
theorem exists_list_of_finiteOctalGame (G : FiniteOctalGame) :
    ∃ code : List (Fin 8), ∀ k, digitOfList code k = G.digit k := by
  refine ⟨List.ofFn (fun i : Fin G.bound => G.digit (i.val + 1)), ?_⟩
  intro k
  cases k with
  | zero => exact G.digit_zero.symm
  | succ j =>
    simp only [digitOfList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hj : j < G.bound
    · simp [hj]
    · simp only [hj, ↓reduceDIte, Option.getD_none]
      exact (G.finite_support (j + 1) (by omega)).symm

/-- Build an octal digit from three Boolean flags `(bit0, bit1, bit2)`. -/
def mkDigit (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

theorem allowZero_mkDigit (b0 b1 b2 : Bool) : allowZero (mkDigit b0 b1 b2) = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem allowOne_mkDigit (b0 b1 b2 : Bool) : allowOne (mkDigit b0 b1 b2) = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem allowTwo_mkDigit (b0 b1 b2 : Bool) : allowTwo (mkDigit b0 b1 b2) = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-! ## 2. Computable `mex` on `List Nat` -/

def mexFrom (xs : List Nat) : Nat → Nat → Nat
  | start, 0 => start
  | start, fuel + 1 => if start ∈ xs then mexFrom xs (start + 1) fuel else start

/-- The minimum excluded natural number of a list `xs`. -/
def mex (xs : List Nat) : Nat :=
  mexFrom xs 0 (xs.length + 1)

private theorem mexFrom_ge (xs : List Nat) (start fuel : Nat) :
    start ≤ mexFrom xs start fuel := by
  induction fuel generalizing start with
  | zero => exact Nat.le_refl start
  | succ f ih =>
    simp only [mexFrom]
    split
    · exact Nat.le_trans (Nat.le_succ start) (ih (start + 1))
    · exact Nat.le_refl start

private theorem mem_of_lt_mexFrom (xs : List Nat) (start fuel t : Nat)
    (hs : start ≤ t) (ht : t < mexFrom xs start fuel) : t ∈ xs := by
  induction fuel generalizing start with
  | zero =>
    simp only [mexFrom] at ht
    omega
  | succ f ih =>
    simp only [mexFrom] at ht
    split at ht
    · rename_i hmem
      by_cases heq : t = start
      · subst heq; exact hmem
      · exact ih (start + 1) (by omega) ht
    · omega

theorem mexFrom_not_mem :
    ∀ (fuel start : Nat) (xs : List Nat),
      xs.length < fuel → mexFrom xs start fuel ∉ xs
  | 0, _, _, hf => by omega
  | fuel + 1, start, xs, hf => by
    simp only [mexFrom]
    split
    · rename_i hmem
      have hlen : (xs.erase start).length < fuel := by
        have := List.length_erase_of_mem hmem
        have hpos : 0 < xs.length := List.length_pos_of_mem hmem
        omega
      have heq : ∀ (f s : Nat), start < s → mexFrom xs s f = mexFrom (xs.erase start) s f := by
        intro f
        induction f with
        | zero => intro s _; rfl
        | succ f' ih =>
          intro s hs
          simp only [mexFrom]
          have hne : s ≠ start := by omega
          have hiff : s ∈ xs ↔ s ∈ xs.erase start := (List.mem_erase_of_ne hne).symm
          by_cases h1 : s ∈ xs
          · simp [h1, hiff.mp h1, ih (s + 1) (by omega)]
          · simp [h1, mt hiff.mpr h1]
      rw [heq fuel (start + 1) (by omega)]
      have hnot := mexFrom_not_mem fuel (start + 1) (xs.erase start) hlen
      have hge := mexFrom_ge (xs.erase start) (start + 1) fuel
      have hne : mexFrom (xs.erase start) (start + 1) fuel ≠ start := by omega
      exact fun hm => hnot ((List.mem_erase_of_ne hne).mpr hm)
    · rename_i hnot
      exact hnot

theorem mex_not_mem (xs : List Nat) : mex xs ∉ xs :=
  mexFrom_not_mem (xs.length + 1) 0 xs (Nat.lt_succ_self _)

theorem mem_of_lt_mex {xs : List Nat} {t : Nat} (ht : t < mex xs) : t ∈ xs :=
  mem_of_lt_mexFrom xs 0 (xs.length + 1) t (Nat.zero_le _) ht

theorem mex_eq_of_spec {xs : List Nat} {v : Nat}
    (hv_not : v ∉ xs) (hv_lt : ∀ t < v, t ∈ xs) : mex xs = v := by
  have h1 : ¬ mex xs < v := fun hlt => mex_not_mem xs (hv_lt (mex xs) hlt)
  have h2 : ¬ v < mex xs := fun hlt => hv_not (mem_of_lt_mex hlt)
  omega

/-! ## 3. Multi-heap octal moves and Sprague–Grundy value -/

/-- Legal single-heap move in octal game `d`: replace a heap of size `m` by `next`. -/
inductive SingleHeapMove (d : Nat → Fin 8) (m : Nat) : List Nat → Prop where
  | leaveZero (hm : 1 ≤ m) (hbit : allowZero (d m) = true) :
      SingleHeapMove d m []
  | leaveOne (k : Nat) (hk : 1 ≤ k) (hkm : k < m) (hbit : allowOne (d k) = true) :
      SingleHeapMove d m [m - k]
  | leaveTwo (k a b : Nat) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
      (hsum : a + b + k = m) (hbit : allowTwo (d k) = true) :
      SingleHeapMove d m [a, b]

theorem sum_lt_of_singleHeapMove {d : Nat → Fin 8} {m : Nat} {next : List Nat}
    (h : SingleHeapMove d m next) : next.sum < m := by
  cases h with
  | leaveZero hm _ => simp; omega
  | leaveOne k hk hkm _ => simp; omega
  | leaveTwo k a b hk ha hb hsum _ => simp; omega

/-- Explicit finite enumeration of all legal single-heap moves from heap size `m`. -/
def singleHeapMoves (d : Nat → Fin 8) (m : Nat) : List (List Nat) :=
  (if 1 ≤ m ∧ allowZero (d m) = true then [[]] else []) ++
  ((List.range m).filterMap fun k =>
    if 1 ≤ k ∧ allowOne (d k) = true then some [m - k] else none) ++
  ((List.range m).flatMap fun k =>
    if 1 ≤ k ∧ allowTwo (d k) = true then
      (List.range m).filterMap fun a =>
        if 1 ≤ a ∧ a + 1 + k ≤ m then some [a, m - k - a] else none
    else [])

theorem mem_singleHeapMoves {d : Nat → Fin 8} {m : Nat} {next : List Nat} :
    next ∈ singleHeapMoves d m ↔ SingleHeapMove d m next := by
  simp only [singleHeapMoves, List.mem_append, List.mem_filterMap, List.mem_flatMap,
    List.mem_range]
  constructor
  · intro h
    rcases h with (h0 | ⟨k, hkm, hk⟩) | ⟨k, hkm, hk⟩
    · split at h0
      · rename_i hc
        simp only [List.mem_singleton] at h0
        subst h0
        exact SingleHeapMove.leaveZero hc.1 hc.2
      · simp at h0
    · split at hk
      · rename_i hc
        simp only [Option.some.injEq] at hk
        subst hk
        exact SingleHeapMove.leaveOne k hc.1 hkm hc.2
      · simp at hk
    · split at hk
      · rename_i hc
        rw [List.mem_filterMap] at hk
        rcases hk with ⟨a, ham, ha⟩
        split at ha
        · rename_i hca
          simp only [Option.some.injEq] at ha
          subst ha
          exact SingleHeapMove.leaveTwo k a (m - k - a) hc.1 hca.1 (by omega) (by omega) hc.2
        · simp at ha
      · simp at hk
  · intro h
    cases h with
    | leaveZero hm hbit =>
      left; left
      simp [hm, hbit]
    | leaveOne k hk hkm hbit =>
      left; right
      refine ⟨k, hkm, ?_⟩
      simp [hk, hbit]
    | leaveTwo k a b hk ha hb hsum hbit =>
      right
      refine ⟨k, by omega, ?_⟩
      simp only [hk, hbit, and_self, ↓reduceIte, List.mem_filterMap, List.mem_range]
      refine ⟨a, by omega, ?_⟩
      have h1 : 1 ≤ a := ha
      have h2 : a + 1 + k ≤ m := by omega
      simp only [h1, h2, and_self, ↓reduceIte, Option.some.injEq, List.cons.injEq, true_and,
        and_true]
      omega

/-- Legal multi-heap move: choose one heap in the list and replace it using `SingleHeapMove`. -/
def OctalStep (d : Nat → Fin 8) (heaps heaps' : List Nat) : Prop :=
  ∃ pre m suf next,
    heaps = pre ++ m :: suf ∧ SingleHeapMove d m next ∧ heaps' = pre ++ next ++ suf

theorem sum_lt_of_octalStep {d : Nat → Fin 8} {heaps heaps' : List Nat}
    (h : OctalStep d heaps heaps') : heaps'.sum < heaps.sum := by
  rcases h with ⟨pre, m, suf, next, rfl, hmove, rfl⟩
  have hlt := sum_lt_of_singleHeapMove hmove
  simp only [List.sum_append, List.sum_cons]
  omega

/-- Explicit finite enumeration of all legal multi-heap successor positions. -/
def allSteps (d : Nat → Fin 8) : List Nat → List (List Nat)
  | [] => []
  | m :: suf =>
    ((singleHeapMoves d m).map fun next => next ++ suf) ++
    ((allSteps d suf).map fun suf' => m :: suf')

theorem mem_allSteps {d : Nat → Fin 8} {heaps heaps' : List Nat} :
    heaps' ∈ allSteps d heaps ↔ OctalStep d heaps heaps' := by
  induction heaps generalizing heaps' with
  | nil =>
    simp only [allSteps, List.not_mem_nil, false_iff]
    rintro ⟨pre, m, suf, next, h, _, _⟩
    cases pre <;> simp at h
  | cons m suf ih =>
    simp only [allSteps, List.mem_append, List.mem_map, mem_singleHeapMoves, ih]
    constructor
    · rintro (⟨next, hmove, rfl⟩ | ⟨suf', ⟨pre, m', suf'', next, hsuf, hmove, rfl⟩, rfl⟩)
      · exact ⟨[], m, suf, next, rfl, hmove, rfl⟩
      · exact ⟨m :: pre, m', suf'', next, by simp [hsuf], hmove, by simp⟩
    · rintro ⟨pre, m', suf'', next, hEq, hmove, rfl⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        left
        exact ⟨next, hmove, rfl⟩
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        right
        exact ⟨tl ++ next ++ suf'', ⟨tl, m', suf'', next, rfl, hmove, rfl⟩, rfl⟩

theorem sum_lt_of_mem_allSteps {d : Nat → Fin 8} {heaps heaps' : List Nat}
    (h : heaps' ∈ allSteps d heaps) : heaps'.sum < heaps.sum :=
  sum_lt_of_octalStep (mem_allSteps.mp h)

/-- The Sprague–Grundy (nim) value of any multi-heap position in the octal game `d`. -/
def grundy (d : Nat → Fin 8) (heaps : List Nat) : Nat :=
  mex ((allSteps d heaps).attach.map fun ⟨h', hh'⟩ =>
    have : h'.sum < heaps.sum := sum_lt_of_mem_allSteps hh'
    grundy d h')
termination_by heaps.sum

private theorem grundy_unfold (d : Nat → Fin 8) (heaps : List Nat) :
    grundy d heaps = mex ((allSteps d heaps).map (grundy d)) := by
  conv => lhs; unfold grundy
  congr 1
  rw [List.map_attach_eq_pmap]
  exact List.pmap_eq_map _

theorem grundy_ne_of_step {d : Nat → Fin 8} {heaps heaps' : List Nat}
    (h : OctalStep d heaps heaps') : grundy d heaps' ≠ grundy d heaps := by
  intro heq
  have hmem : grundy d heaps ∈ (allSteps d heaps).map (grundy d) := by
    rw [← heq]
    exact List.mem_map_of_mem (mem_allSteps.mpr h)
  have hnot := mex_not_mem ((allSteps d heaps).map (grundy d))
  rw [← grundy_unfold] at hnot
  exact hnot hmem

theorem exists_step_of_lt_grundy {d : Nat → Fin 8} {heaps : List Nat} {t : Nat}
    (ht : t < grundy d heaps) :
    ∃ heaps', OctalStep d heaps heaps' ∧ grundy d heaps' = t := by
  rw [grundy_unfold] at ht
  have hmem := mem_of_lt_mex ht
  rw [List.mem_map] at hmem
  rcases hmem with ⟨heaps', hmem', heq⟩
  exact ⟨heaps', mem_allSteps.mp hmem', heq⟩

theorem grundy_eq_of_spec {d : Nat → Fin 8} {heaps : List Nat} {v : Nat}
    (hno : ∀ heaps', OctalStep d heaps heaps' → grundy d heaps' ≠ v)
    (hlt : ∀ t < v, ∃ heaps', OctalStep d heaps heaps' ∧ grundy d heaps' = t) :
    grundy d heaps = v := by
  rw [grundy_unfold]
  apply mex_eq_of_spec
  · intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨heaps', hmem', heq⟩
    exact hno heaps' (mem_allSteps.mp hmem') heq
  · intro t ht
    rcases hlt t ht with ⟨heaps', hstep, heq⟩
    rw [List.mem_map]
    exact ⟨heaps', mem_allSteps.mpr hstep, heq⟩

theorem grundy_nil (d : Nat → Fin 8) : grundy d [] = 0 := by
  apply grundy_eq_of_spec
  · intro h' hstep
    have := sum_lt_of_octalStep hstep
    simp at this
  · intro t ht; omega

private theorem octalStep_append_iff {d : Nat → Fin 8} {xs ys zs : List Nat} :
    OctalStep d (xs ++ ys) zs ↔
      (∃ xs', OctalStep d xs xs' ∧ zs = xs' ++ ys) ∨
      (∃ ys', OctalStep d ys ys' ∧ zs = xs ++ ys') := by
  constructor
  · rintro ⟨pre, m, suf, next, hEq, hmove, rfl⟩
    induction xs generalizing pre with
    | nil =>
      right
      exact ⟨pre ++ next ++ suf, ⟨pre, m, suf, next, hEq, hmove, rfl⟩, rfl⟩
    | cons x tl ih =>
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        left
        refine ⟨next ++ tl, ⟨[], x, tl, next, rfl, hmove, rfl⟩, ?_⟩
        simp [List.append_assoc]
      | cons p ptl =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, htail⟩
        rcases ih ptl htail with ⟨xs', ⟨pre', m', suf', next', htl, hmv', rfl⟩, hzs⟩ |
            ⟨ys', hstepY, hzs⟩
        · left
          refine ⟨x :: (pre' ++ next' ++ suf'),
            ⟨x :: pre', m', suf', next', by simp [htl], hmv', by simp⟩, ?_⟩
          simpa [List.cons_append] using congrArg (x :: ·) hzs
        · right
          refine ⟨ys', hstepY, ?_⟩
          simpa [List.cons_append] using congrArg (x :: ·) hzs
  · rintro (⟨xs', ⟨pre, m, suf, next, rfl, hmove, rfl⟩, rfl⟩ |
        ⟨ys', ⟨pre, m, suf, next, rfl, hmove, rfl⟩, rfl⟩)
    · exact ⟨pre, m, suf ++ ys, next, by simp [List.append_assoc], hmove, by simp [List.append_assoc]⟩
    · exact ⟨xs ++ pre, m, suf, next, by simp [List.append_assoc], hmove, by simp [List.append_assoc]⟩

/-- **Sprague–Grundy theorem** for octal games: disjoint sum of heaps corresponds to bitwise XOR. -/
theorem grundy_append (d : Nat → Fin 8) (xs ys : List Nat) :
    grundy d (xs ++ ys) = grundy d xs ^^^ grundy d ys := by
  have key : ∀ n xs ys, xs.sum + ys.sum = n →
      grundy d (xs ++ ys) = grundy d xs ^^^ grundy d ys := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ys hsum
      apply grundy_eq_of_spec
      · intro zs hstep
        rw [octalStep_append_iff] at hstep
        rcases hstep with ⟨xs', hxs, rfl⟩ | ⟨ys', hys, rfl⟩
        · have hlt := sum_lt_of_octalStep hxs
          rw [ih (xs'.sum + ys.sum) (by omega) xs' ys rfl]
          intro heq
          have hcancel : grundy d xs' = grundy d xs := by
            have := congrArg (· ^^^ grundy d ys) heq
            simpa [xor_cancel_right] using this
          exact grundy_ne_of_step hxs hcancel
        · have hlt := sum_lt_of_octalStep hys
          rw [ih (xs.sum + ys'.sum) (by omega) xs ys' rfl]
          intro heq
          have hcancel : grundy d ys' = grundy d ys := by
            have := congrArg (grundy d xs ^^^ ·) heq
            simpa [xor_cancel_left] using this
          exact grundy_ne_of_step hys hcancel
      · intro t ht
        rcases xor_descent ht with hltX | hltY
        · obtain ⟨xs', hxs, hgx⟩ := exists_step_of_lt_grundy hltX
          have hlt := sum_lt_of_octalStep hxs
          refine ⟨xs' ++ ys, octalStep_append_iff.mpr (Or.inl ⟨xs', hxs, rfl⟩), ?_⟩
          rw [ih (xs'.sum + ys.sum) (by omega) xs' ys rfl, hgx, xor_cancel_right]
        · obtain ⟨ys', hys, hgy⟩ := exists_step_of_lt_grundy hltY
          have hlt := sum_lt_of_octalStep hys
          refine ⟨xs ++ ys', octalStep_append_iff.mpr (Or.inr ⟨ys', hys, rfl⟩), ?_⟩
          rw [ih (xs.sum + ys'.sum) (by omega) xs ys' rfl, hgy, xor_cancel_left]
  exact key (xs.sum + ys.sum) xs ys rfl

theorem grundy_cons (d : Nat → Fin 8) (m : Nat) (rest : List Nat) :
    grundy d (m :: rest) = grundy d [m] ^^^ grundy d rest := by
  simpa using grundy_append d [m] rest

/-- Single-heap nim-value (Grundy value) of a heap of size `m`. -/
def nimValue (d : Nat → Fin 8) (m : Nat) : Nat :=
  grundy d [m]

theorem nimValue_zero (d : Nat → Fin 8) : nimValue d 0 = 0 := by
  apply grundy_eq_of_spec
  · intro h' hstep
    have := sum_lt_of_octalStep hstep
    simp at this
  · intro t ht; omega

theorem grundy_pair (d : Nat → Fin 8) (a b : Nat) :
    grundy d [a, b] = nimValue d a ^^^ nimValue d b := by
  have h := grundy_append d [a] [b]
  simpa [nimValue] using h

private theorem octalStep_singleton_iff {d : Nat → Fin 8} {m : Nat} {heaps' : List Nat} :
    OctalStep d [m] heaps' ↔ SingleHeapMove d m heaps' := by
  constructor
  · rintro ⟨pre, m', suf, next, hEq, hmove, rfl⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      simpa using hmove
    | cons x tl =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      cases tl <;> simp at hEq
  · intro hmove
    exact ⟨[], m, [], heaps', rfl, hmove, by simp⟩

/-! ## 4. Certificate verification principle for `(E, U, S)` games -/

/-- Octal code defined from three predicates `(E, U, S)` as in Section 1:
`d_k = 1_{k ≥ 1, k - 1 ∈ E} + 2 · 1_{k ∈ U} + 4 · 1_{k + 1 ∈ S}`. -/
def codeOfEUS (inE inU inS : Nat → Bool) (k : Nat) : Fin 8 :=
  mkDigit (decide (1 ≤ k) && inE (k - 1)) (inU k) (inS (k + 1))

theorem codeOfEUS_zero {inE inU inS : Nat → Bool}
    (hU0 : inU 0 = false) (hS1 : inS 1 = false) :
    codeOfEUS inE inU inS 0 = 0 := by
  simp [codeOfEUS, mkDigit, hU0, hS1]

/-- **Certificate principle**: for a game built from `(E, U, S)` (with `0 ∉ U` and `0, 1 ∉ S`),
if `g : Nat → Nat` satisfies the no-target and all-smaller conditions for all `j : Nat`,
then `nimValue (codeOfEUS inE inU inS) (j + 1) = g j` for all `j : Nat`. -/
theorem nimValue_eq_of_cert
    {inE inU inS : Nat → Bool} {g : Nat → Nat}
    (hnoE : ∀ j, inE j = true → g j ≠ 0)
    (hnoU : ∀ j u, inU u = true → u ≤ j → g (j - u) ≠ g j)
    (hnoS : ∀ j s x y, inS s = true → x + y + s = j → g x ^^^ g y ≠ g j)
    (hall : ∀ j t, t < g j →
      (t = 0 ∧ inE j = true) ∨
      (∃ u, inU u = true ∧ u ≤ j ∧ g (j - u) = t) ∨
      (∃ s x y, inS s = true ∧ x + y + s = j ∧ g x ^^^ g y = t))
    (hU0 : inU 0 = false)
    (hS0 : inS 0 = false)
    (hS1 : inS 1 = false) :
    ∀ j, nimValue (codeOfEUS inE inU inS) (j + 1) = g j := by
  let d := codeOfEUS inE inU inS
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    show grundy d [j + 1] = g j
    apply grundy_eq_of_spec
    · intro heaps' hstep
      rw [octalStep_singleton_iff] at hstep
      cases hstep with
      | leaveZero _ hbit =>
        simp only [d, codeOfEUS, allowZero_mkDigit, Bool.and_eq_true, decide_eq_true_eq,
          Nat.add_sub_cancel] at hbit
        rw [grundy_nil]
        exact (hnoE j hbit.2).symm
      | leaveOne k hk hkm hbit =>
        simp only [d, codeOfEUS, allowOne_mkDigit] at hbit
        have hlt : j - k < j := by omega
        have heq : j + 1 - k = (j - k) + 1 := by omega
        rw [heq]
        show nimValue d ((j - k) + 1) ≠ g j
        rw [ih (j - k) hlt]
        exact hnoU j k hbit (by omega)
      | leaveTwo k a b hk ha hb hsum hbit =>
        simp only [d, codeOfEUS, allowTwo_mkDigit] at hbit
        have ha' : a - 1 < j := by omega
        have hb' : b - 1 < j := by omega
        have ha1 : a = (a - 1) + 1 := by omega
        have hb1 : b = (b - 1) + 1 := by omega
        rw [grundy_pair, ha1, hb1, ih (a - 1) ha', ih (b - 1) hb']
        exact hnoS j (k + 1) (a - 1) (b - 1) hbit (by omega)
    · intro t ht
      rcases hall j t ht with ⟨rfl, hE⟩ | ⟨u, hU, huj, hgu⟩ | ⟨s, x, y, hS, hsum, hgxy⟩
      · refine ⟨[], octalStep_singleton_iff.mpr ?_, grundy_nil d⟩
        apply SingleHeapMove.leaveZero (by omega)
        simp [d, codeOfEUS, allowZero_mkDigit, hE]
      · have hu_pos : 1 ≤ u := by
          by_cases hu0 : u = 0
          · subst hu0; simp [hU0] at hU
          · omega
        have hlt : j - u < j := by omega
        have heq : j + 1 - u = (j - u) + 1 := by omega
        refine ⟨[j + 1 - u], octalStep_singleton_iff.mpr ?_, ?_⟩
        · exact SingleHeapMove.leaveOne u hu_pos (by omega) (by simpa [d, codeOfEUS, allowOne_mkDigit] using hU)
        · rw [heq]
          show nimValue d ((j - u) + 1) = t
          rw [ih (j - u) hlt, hgu]
      · have hs_gt1 : 2 ≤ s := by
          by_cases hs0 : s = 0
          · subst hs0; simp [hS0] at hS
          · by_cases hs1 : s = 1
            · subst hs1; simp [hS1] at hS
            · omega
        have hx_lt : x < j := by omega
        have hy_lt : y < j := by omega
        refine ⟨[x + 1, y + 1], octalStep_singleton_iff.mpr ?_, ?_⟩
        · apply SingleHeapMove.leaveTwo (s - 1) (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega)
          have hs1' : s - 1 + 1 = s := by omega
          simpa [d, codeOfEUS, allowTwo_mkDigit, hs1'] using hS
        · rw [grundy_pair, ih x hx_lt, ih y hy_lt, hgxy]

/-! ## 5. Eventual periodicity implies boundedness -/

/-- A sequence `f : Nat → Nat` is eventually periodic if there exist a preperiod `N₀`
and a positive period `P > 0` such that `f (n + P) = f n` for all `n ≥ N₀`. -/
def EventuallyPeriodic (f : Nat → Nat) : Prop :=
  ∃ N₀ P, 0 < P ∧ ∀ n ≥ N₀, f (n + P) = f n

private theorem eventuallyPeriodic_mod {f : Nat → Nat} {N₀ P : Nat}
    (hP : 0 < P) (hper : ∀ n ≥ N₀, f (n + P) = f n) :
    ∀ k, f (N₀ + k) = f (N₀ + k % P) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < P
    · rw [Nat.mod_eq_of_lt hk]
    · have hkP : k - P < k := by omega
      have h1 : N₀ + k = (N₀ + (k - P)) + P := by omega
      have h2 : k % P = (k - P) % P := by
        have := Nat.add_mod_right (k - P) P
        have hk' : k - P + P = k := by omega
        rw [hk'] at this
        exact this
      rw [h1, hper _ (by omega), ih (k - P) hkP, h2]

private theorem exists_bound_prefix (f : Nat → Nat) (M : Nat) :
    ∃ B, ∀ n < M, f n ≤ B := by
  induction M with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ m ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max B (f m), fun n hn => ?_⟩
    by_cases hnm : n < m
    · exact Nat.le_trans (hB n hnm) (Nat.le_max_left _ _)
    · have : n = m := by omega
      subst this
      exact Nat.le_max_right _ _

theorem bounded_of_eventuallyPeriodic {f : Nat → Nat} (hf : EventuallyPeriodic f) :
    ∃ B, ∀ n, f n ≤ B := by
  rcases hf with ⟨N₀, P, hP, hper⟩
  rcases exists_bound_prefix f (N₀ + P) with ⟨B, hB⟩
  refine ⟨B, fun n => ?_⟩
  by_cases hn : n < N₀
  · exact hB n (by omega)
  · have hn' : n = N₀ + (n - N₀) := by omega
    rw [hn', eventuallyPeriodic_mod hP hper (n - N₀)]
    have hlt : (n - N₀) % P < P := Nat.mod_lt _ hP
    exact hB (N₀ + (n - N₀) % P) (by omega)

theorem not_eventuallyPeriodic_of_unbounded {f : Nat → Nat}
    (hunb : ∀ B, ∃ n, B < f n) : ¬ EventuallyPeriodic f := by
  intro hf
  rcases bounded_of_eventuallyPeriodic hf with ⟨B, hB⟩
  rcases hunb B with ⟨n, hn⟩
  have := hB n
  omega

end Octal.Game
