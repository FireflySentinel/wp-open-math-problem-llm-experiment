import CFree.Theorem1.TreePrimrecC
import CFree.Theorem2.TM2ToCounter
import CFree.Theorem2.KleenePi11
import CFree.Theorem2.CliqueEncoding
import Mathlib.Computability.Halting

/-!
# Theorem 2: the exact complexity of the criterion

* `theorem2`: for every computable tree `D ⊆ ℕ^{<ω}` there is a finite list `C_D` of finite
  connected graphs such that `D` is well-founded iff the class of countable `C_D`-free graphs has
  a strong universal member; if `D` has an infinite branch there is not even a weak universal
  member.
* `theorem2_uniform`: the same, uniformly and computably in an index of `D`.
* `strongUniversalIndex_pi11_complete`: the index set of finite forbidden families with a
  countable strong universal graph is `Π¹₁`-complete, and the hardness already holds for
  families of connected graphs.
* `not_computable_strongUniversal`: no algorithm decides strong universality, even when all
  forbidden graphs are connected.
-/

namespace CFree

open Nat.Partrec

/-! ### The reduction `D ↦ C_D` (Sections 3–5) -/

lemma rawOfCounterMachine_eq_toRaw (M : CounterMachine) :
    rawOfCounterMachine M = M.toRaw := by
  unfold rawOfCounterMachine CounterMachine.toRaw
  congr 2
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨s, d, op⟩
  cases op <;> rfl

/-- The finite list `C_D` of finite connected forbidden graphs built from the code `e` of a
total `0/1`-valued program deciding membership in a tree `D`. -/
noncomputable def treeForbidden (e : ℕ) : List FinGraph := encodeMachine (univTreeMachine e)

theorem primrec_treeForbidden : Primrec treeForbidden := by
  have h : treeForbidden = fun e => encodeRawMachine (univTreeMachine e).toRaw := by
    funext e
    simp only [treeForbidden, encodeMachine, rawOfCounterMachine_eq_toRaw]
  rw [h]
  exact primrec_encodeRawMachine.comp primrec_univTreeMachine_raw

/-- Sections 3–5 for a wrapped tree-checking machine. -/
theorem theorem2_of_wrap {D : List ℕ → Bool} (hTree : IsNatTree fun s => D s = true)
    (M : CounterMachine) (sub : TreeSubroutine D) (hM : M = sub.wrap) :
    (∀ F ∈ encodeMachine M, F.Connected ∧ F.HasEdge) ∧
    (IsWellFoundedTree (fun s => D s = true) ↔ HasStrongUniversal (encodeMachine M)) ∧
    (HasBranch (fun s => D s = true) → ¬ HasWeakUniversal (encodeMachine M)) := by
  subst hM
  have hneg : HasBranch (fun s => D s = true) → ¬ HasWeakUniversal (encodeMachine sub.wrap) := by
    intro hb
    obtain ⟨runs, hinj⟩ := wrap_branch_runs hb sub
    exact not_hasWeakUniversal_encodeMachine _ runs hinj
  refine ⟨encodeMachine_connected _, ⟨fun hwf => ?_, fun hU hb => ?_⟩, hneg⟩
  · exact hasStrongUniversal_encodeMachine _ (wrap_infRun_countable hTree hwf sub)
  · exact hneg hb (hasStrongUniversal_imp_weak hU)

/-- Sections 3–5 for a program code `e` deciding `D ∘ decodeSeq`. -/
theorem theorem2_of_code (e : ℕ) {D : List ℕ → Bool} (hTree : IsNatTree fun s => D s = true)
    (hEval : ∀ a : ℕ, (Code.ofNatCode e).eval a =
      Part.some (if D (decodeSeq a) then 1 else 0)) :
    (∀ F ∈ treeForbidden e, F.Connected ∧ F.HasEdge) ∧
    (IsWellFoundedTree (fun s => D s = true) ↔ HasStrongUniversal (treeForbidden e)) ∧
    (HasBranch (fun s => D s = true) → ¬ HasWeakUniversal (treeForbidden e)) := by
  obtain ⟨sub, hsub⟩ := univTreeMachine_spec e D hEval
  exact theorem2_of_wrap hTree _ sub hsub

/-- **Theorem 2.** For every computable tree `D ⊆ ℕ^{<ω}` there is a finite list `C_D` of
finite connected graphs (each with at least one edge) such that `D` is well-founded iff the class
of countable `C_D`-free graphs has a countable strong universal member. If `D` has an infinite
branch, there is not even a countable weak universal member. -/
theorem theorem2 (D : List ℕ → Bool) (hD : Computable D)
    (hTree : IsNatTree fun s => D s = true) :
    ∃ C : List FinGraph,
      (∀ F ∈ C, F.Connected ∧ F.HasEdge) ∧
      (IsWellFoundedTree (fun s => D s = true) ↔ HasStrongUniversal C) ∧
      (HasBranch (fun s => D s = true) → ¬ HasWeakUniversal C) := by
  obtain ⟨e, sub, hsub⟩ := exists_univTreeMachine_of_computable D hD
  exact ⟨_, theorem2_of_wrap hTree _ sub hsub⟩

/-- **Theorem 2, uniform form.** The list `C_D` is obtained computably from an index of `D`. -/
theorem theorem2_uniform (T : ℕ → List ℕ → Bool)
    (hT : Computable fun p : ℕ × List ℕ => T p.1 p.2)
    (hTree : ∀ n, IsNatTree fun s => T n s = true) :
    ∃ f : ℕ → List FinGraph, Computable f ∧ ∀ n,
      (∀ F ∈ f n, F.Connected ∧ F.HasEdge) ∧
      (IsWellFoundedTree (fun s => T n s = true) ↔ HasStrongUniversal (f n)) ∧
      (HasBranch (fun s => T n s = true) → ¬ HasWeakUniversal (f n)) := by
  let g : ℕ → ℕ := fun p => if T p.unpair.1 (decodeSeq p.unpair.2) then 1 else 0
  have hg : Computable g := by
    have h1 : Computable fun p : ℕ => T p.unpair.1 (decodeSeq p.unpair.2) :=
      hT.comp ((Computable.fst.comp Computable.unpair).pair
        (primrec_decodeSeq.to_comp.comp (Computable.snd.comp Computable.unpair)))
    exact (Computable.cond h1 (Computable.const 1) (Computable.const 0)).of_eq fun p => by
      dsimp only [g]; cases T p.unpair.1 (decodeSeq p.unpair.2) <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  let code : ℕ → ℕ := fun n => Encodable.encode (Code.curry c n)
  have hcode : Primrec code :=
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)
  refine ⟨fun n => treeForbidden (code n), (primrec_treeForbidden.comp hcode).to_comp,
    fun n => theorem2_of_code (code n) (hTree n) fun a => ?_⟩
  have hof : Code.ofNatCode (code n) = Code.curry c n := by
    change Denumerable.ofNat Code (Encodable.encode (Code.curry c n)) = Code.curry c n
    exact Denumerable.ofNat_encode _
  rw [hof, Code.eval_curry, hc]
  change Part.some (g (Nat.pair n a)) = _
  simp only [g, Nat.unpair_pair]

/-! ### `Π¹₁`-completeness -/

/-- The index set of finite lists of finite forbidden graphs (coded through the `Primcodable`
instance of `List FinGraph`) whose class of countable `C`-free graphs has a countable strong
universal member. -/
def StrongUniversalIndex (n : ℕ) : Prop :=
  ∃ C : List FinGraph, Encodable.decode n = some C ∧ HasStrongUniversal C

/-- The upper bound: `StrongUniversalIndex` is `Π¹₁` (from the effective form of Theorem 1). -/
theorem strongUniversalIndex_isPi11 : IsPi11 StrongUniversalIndex := by
  let T : ℕ → List ℕ → Bool := fun n s =>
    Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := List FinGraph) n) true
      (fun C => criterionTree C s)
  have hT : Computable fun p : ℕ × List ℕ => T p.1 p.2 :=
    Computable.option_casesOn (Computable.decode.comp Computable.fst) (Computable.const true)
      ((computable_criterionTree.comp
        (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂)
  refine isPi11_iff_computableTree.mpr ⟨T, hT, fun n => ?_, fun n => ?_⟩
  · rcases h : (Encodable.decode n : Option (List FinGraph)) with _ | C
    · intro s t _ _
      simp only [T, h]
    · intro s t hts hs
      simp only [T, h] at hs ⊢
      exact isNatTree_criterionTree C s t hts hs
  · rcases h : (Encodable.decode n : Option (List FinGraph)) with _ | C
    · have hT' : (fun s => T n s = true) = fun _ => True := by
        funext s; simp only [T, h]
      rw [hT']
      constructor
      · rintro ⟨C, hC, _⟩
        rw [h] at hC
        exact absurd hC (by simp)
      · intro hwf
        exact absurd ⟨fun _ => 0, fun _ => trivial⟩ hwf
    · have hT' : (fun s => T n s = true) = fun s => criterionTree C s = true := by
        funext s; simp only [T, h]
      rw [hT', ← theorem1_wellFoundedTree C]
      constructor
      · rintro ⟨C', hC', hU⟩
        rw [h] at hC'
        cases hC'
        exact hU
      · intro hU
        exact ⟨C, h, hU⟩

/-- The hardness: every `Π¹₁` set reduces computably to strong universality for finite lists of
finite connected graphs. -/
theorem pi11_reduces_to_strongUniversal (A : ℕ → Prop) (hA : IsPi11 A) :
    ∃ f : ℕ → List FinGraph, Computable f ∧
      (∀ n, ∀ F ∈ f n, F.Connected ∧ F.HasEdge) ∧
      (∀ n, A n ↔ HasStrongUniversal (f n)) := by
  obtain ⟨T, hT, hTree, hiff⟩ := isPi11_iff_computableTree.mp hA
  obtain ⟨f, hf, hspec⟩ := theorem2_uniform T hT hTree
  exact ⟨f, hf, fun n => (hspec n).1, fun n => (hiff n).trans (hspec n).2.1⟩

/-- **Theorem 2 (`Π¹₁`-completeness).** The index set of finite forbidden families with a
countable strong universal graph is `Π¹₁`, and every `Π¹₁` set many-one reduces to it through
families consisting of finite connected graphs. -/
theorem strongUniversalIndex_pi11_complete :
    IsPi11 StrongUniversalIndex ∧
    ∀ A : ℕ → Prop, IsPi11 A →
      ∃ g : ℕ → List FinGraph, Computable g ∧
        (∀ n, ∀ F ∈ g n, F.Connected ∧ F.HasEdge) ∧
        (∀ n, A n ↔ StrongUniversalIndex (Encodable.encode (g n))) ∧
        ManyOneReducible A StrongUniversalIndex := by
  refine ⟨strongUniversalIndex_isPi11, fun A hA => ?_⟩
  obtain ⟨g, hg, hconn, hiff⟩ := pi11_reduces_to_strongUniversal A hA
  have hidx : ∀ n, A n ↔ StrongUniversalIndex (Encodable.encode (g n)) := by
    intro n
    rw [hiff n]
    constructor
    · intro hU
      exact ⟨g n, Encodable.encodek _, hU⟩
    · rintro ⟨C, hC, hU⟩
      rw [Encodable.encodek] at hC
      cases hC
      exact hU
  exact ⟨g, hg, hconn, hidx, ⟨fun n => Encodable.encode (g n), Computable.encode.comp hg, hidx⟩⟩

/-! ### Undecidability -/

/-- The tree `{[]} ∪ {0^d : program c has not halted on input 0 within d steps}`. -/
def haltTree (c : ℕ) (s : List ℕ) : Bool :=
  s.all (fun x => x == 0) && (Code.evaln s.length (Denumerable.ofNat Code c) 0).isNone

theorem computable_haltTree : Computable fun p : ℕ × List ℕ => haltTree p.1 p.2 := by
  have h1 : Primrec fun p : ℕ × List ℕ => p.2.all (fun x => x == 0) := by
    have h : ∀ l : List ℕ, l.all (fun x => x == 0) =
        l.foldr (fun b s => (b == 0) && s) true := by
      intro l; induction l <;> simp [*]
    simp_rw [h]
    exact Primrec.list_foldr Primrec.snd (Primrec.const true)
      ((Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
        (Primrec.snd.comp Primrec.snd)).to₂)
  have h2 : Primrec fun p : ℕ × List ℕ =>
      (Code.evaln p.2.length (Denumerable.ofNat Code p.1) 0).isNone :=
    (Primrec.option_casesOn (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.list_length.comp Primrec.snd)
        ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0)))
      (Primrec.const true) (Primrec.const false).to₂).of_eq fun p => by
        cases Code.evaln p.2.length (Denumerable.ofNat Code p.1) 0 <;> rfl
  exact (Primrec.and.comp h1 h2).to_comp

theorem isNatTree_haltTree (c : ℕ) : IsNatTree fun s => haltTree c s = true := by
  intro s t hts hs
  simp only [haltTree, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hs ⊢
  refine ⟨fun x hx => hs.1 x (hts.subset hx), ?_⟩
  cases ht : Code.evaln t.length (Denumerable.ofNat Code c) 0 with
  | none => rfl
  | some x =>
    have := Code.evaln_mono (hts.length_le) (show x ∈ Code.evaln t.length _ 0 from ht)
    rw [hs.2] at this
    exact absurd this (by simp)

theorem haltTree_wellFounded_iff (c : ℕ) :
    IsWellFoundedTree (fun s => haltTree c s = true) ↔
      (Code.eval (Denumerable.ofNat Code c) 0).Dom := by
  constructor
  · intro hwf
    by_contra hdom
    refine hwf ⟨fun _ => 0, fun d => ?_⟩
    simp only [haltTree, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, List.length_ofFn,
      Option.isNone_iff_eq_none]
    refine ⟨?_, ?_⟩
    · rintro x ⟨i, rfl⟩
      rfl
    · cases h : Code.evaln d (Denumerable.ofNat Code c) 0 with
      | none => rfl
      | some x =>
        exact absurd (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound h⟩) hdom
  · intro hdom ⟨f, hf⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    have := hf k
    simp only [haltTree, Bool.and_eq_true, List.length_ofFn, Option.isNone_iff_eq_none] at this
    rw [show Code.evaln k (Denumerable.ofNat Code c) 0 = some x from hk] at this
    exact absurd this.2 (by simp)

/-- **Theorem 2 (undecidability).** No algorithm decides, for finite lists of finite connected
forbidden graphs, whether the class of countable `C`-free graphs has a countable strong universal
member. -/
theorem not_computable_strongUniversal :
    ¬ ∃ dec : List FinGraph → Bool, Computable dec ∧
      ∀ C : List FinGraph, (∀ F ∈ C, F.Connected ∧ F.HasEdge) →
        (dec C = true ↔ HasStrongUniversal C) := by
  rintro ⟨dec, hdec, hspec⟩
  obtain ⟨f, hf, hfspec⟩ := theorem2_uniform haltTree computable_haltTree isNatTree_haltTree
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c => dec (f (Encodable.encode c)), hdec.comp (hf.comp Computable.encode), ?_⟩
  funext c
  apply propext
  rw [hspec _ (hfspec _).1, ← (hfspec _).2.1, haltTree_wellFounded_iff, Denumerable.ofNat_encode]

/-- Corollary: strong universality is not a computable predicate on finite lists of finite
graphs. -/
theorem not_computablePred_hasStrongUniversal :
    ¬ ComputablePred fun C : List FinGraph => HasStrongUniversal C := by
  intro h
  obtain ⟨dec, hdec, hdecEq⟩ := ComputablePred.computable_iff.mp h
  exact not_computable_strongUniversal ⟨dec, hdec, fun C _ => Iff.of_eq (congrFun hdecEq C).symm⟩

end CFree
