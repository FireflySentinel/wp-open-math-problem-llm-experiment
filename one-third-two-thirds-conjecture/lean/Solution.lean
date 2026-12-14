import OneThird
import OneThird.Transfer

/-!
# Main results

For a finite poset `β` (`[PartialOrder β] [Fintype β]`), `(ofPO β).prec a b` is the probability that
`a` precedes `b` in a uniformly random linear extension of `β`; linear extensions are
duplicate-free lists of the elements of `β` in which no element appears after one of its strict
successors (`OneThird/Basic.lean`, `OneThird/Ext.lean`).

* `OneThird.main`: if `β` is a finite poset that is not a chain, there are incomparable `a, b` with
  `6141/20000 < (ofPO β).prec a b < 13859/20000`.
* `OneThird.main_FP`: the same statement for a finite strict partial order given as a ground set
  `S : Finset α` with a strict order (`FP α`).
* `OneThird.prec_eq_ratio`: `(ofPO β).prec x y` equals the ratio
  `|{σ ∈ total_ext | σ x < σ y}| / |total_ext|`, where `total_ext` is the set of order-preserving
  maps `σ : β →o ℕ` with range `{1, …, |β|}`; this is the formulation of the 1/3–2/3 conjecture in
  google-deepmind/formal-conjectures (`Wikipedia/conjecture_1_3_to_2_3.lean`).

`OneThird.Inputs` (`OneThird/Inputs.lean`) packages seven statements of Kahn–Saks (Order 1 (1984),
Theorem 2.5) and Bai–Chan that rest on continuous convex-geometric or correlation inequalities
(Aleksandrov–Fenchel, Prékopa, FKG, Brunn–Minkowski, Fishburn): the Kahn–Saks inequality, the
inequality `p (b₂ - b₁) ≤ b₁²` from the proof of Bai–Chan Lemma 6.5, and Bai–Chan Lemmas 6.3, 8.1,
12.2, 12.3 and 15.2 (first assertion).  They are the hypotheses `I : Inputs` of `main` and
`main_FP`.  All the other steps of the proof are proved in Lean.

The section numbers §1–§5 in the comments of the files refer to the proof from which the
formalization was made; they correspond to Sections 3–7 of the paper
(`one-third-two-thirds-conjecture/paper`).
-/
