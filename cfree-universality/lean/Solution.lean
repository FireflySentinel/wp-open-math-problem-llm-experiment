import CFree

/-!
# Main results

Finite sets of finite forbidden graphs:
* `CFree.theorem1_criterion`: the class of countable `C`-free graphs has a strong universal
  member iff `profileTree C 0` has exactly one node at every level and no `profileTree C n`
  contains a binary subdivision of `2^{<ω}`.
* `CFree.theorem1_wellFoundedTree`: equivalently, the tree `criterionTree C ⊆ ℕ^{<ω}` is
  well-founded.
* `CFree.isNatTree_criterionTree`, `CFree.computable_criterionTree`: `criterionTree C` is a tree,
  computable uniformly in `C`.

Π¹₁-completeness and undecidability:
* `CFree.theorem2`: for every computable tree `D ⊆ ℕ^{<ω}` there is a finite list `C_D` of finite
  connected graphs, each with an edge, such that `D` is well-founded iff the class of countable
  `C_D`-free graphs has a strong universal member; if `D` has an infinite branch, there is not
  even a weak universal member.
* `CFree.theorem2_uniform`: `C_D` is obtained computably from an index of `D`.
* `CFree.strongUniversalIndex_pi11_complete`: the index set of finite forbidden families with a
  strong universal graph is Π¹₁, and every Π¹₁ set many-one reduces to it through families of
  finite connected graphs.
* `CFree.not_computable_strongUniversal`, `CFree.not_computablePred_hasStrongUniversal`: no
  algorithm decides, even for finite lists of finite connected graphs, whether a strong universal
  `C`-free graph exists.

Forbidden graphs of infinite size:
* `CFree.hasStrongUniversalGen_discard_uncountable`: uncountable forbidden graphs can be dropped.
* `CFree.theorem3_infinite_forbidden`, `CFree.theorem3_general`: the criterion for finite
  forbidden lists containing a countably infinite graph.

Countably infinite universal graphs:
* `CFree.section7_edgeless`, `CFree.section7_edgeless_gen`, `CFree.section7_finite_stripIsolated`,
  `CFree.section7_connected_iff`, `CFree.section7_infinite_forbidden`,
  `CFree.hasInfStrongUniversalGen_discard_uncountable`.

The statements are in `CFree/Theorem1/Criterion.lean`, `CFree/Theorem1/CriterionTree.lean`,
`CFree/Theorem1/TreePrimrecC.lean`, `CFree/Theorem2.lean`, `CFree/Theorem3.lean` and
`CFree/Section7.lean`.
-/
