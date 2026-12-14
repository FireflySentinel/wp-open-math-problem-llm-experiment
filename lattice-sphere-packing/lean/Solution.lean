import SpherePack

/-!
# Main results

A lattice packing in `ℝ^d` is a full-rank lattice `L` all of whose non-zero vectors have norm at least
`1` (`LatticePacking`, `SpherePack/Main.lean`); its density is `vol(B(1/2)) / covol(L)`, and
`SpherePack.latticeDensity d` is the supremum `Δ_d^L` of these densities.  A packing is a set of
centres at mutual distance at least `1` (`BallPacking`, `SpherePack/General.lean`); its density is the
upper density `limsup_{R → ∞} vol((⋃_x B(x, 1/2)) ∩ B(0, R)) / vol(B(0, R))`, and
`SpherePack.packingDensity d` is the supremum `Δ_d` of these densities.

* `SpherePack.main`: there are `C > 0` and `d₀` such that
  `Δ_d^L ≥ 2^{-d} d³ exp(-C (log d)^{2/3} (log log d)^{1/3})` for all `d ≥ d₀`.
* `SpherePack.main_general`: for all `d ≥ d₀`, the same lower bound holds for `Δ_d^L`, and
  `Δ_d^L ≤ Δ_d`; hence it holds for `Δ_d`.
* `SpherePack.latticeDensity_le_packingDensity`: `Δ_d^L ≤ Δ_d` for every `d > 0`.
* `SpherePack.X.main_explicit`: with `C_* = 3 (169π/336)^{1/3}` (`SpherePack.X.Cstar`, `SpherePack/ParamsX.lean`),
  `T = log d` and `H = log T`, there are `C₂` and `d₀` such that
  `Δ_d^L ≥ 2^{-d} d³ exp(-C_* T^{2/3} H^{1/3} (1 - (76/273) log H / H + (32/91) log log H / H + C₂ / H))`
  for all `d ≥ d₀`.
* `SpherePack.X.main_explicit_clean`: there is `d₀` such that
  `Δ_d^L ≥ 2^{-d} d³ exp(-C_* (log d)^{2/3} (log log d)^{1/3})` for all `d ≥ d₀`.

The section, lemma and equation numbers in the comments of the files (§1–§6, Lemmas 1–6, (1)–(27)) refer
to the written proof from which the formalization was made; they do not coincide with the numbering of
the paper (`lattice-sphere-packing/paper`).
-/
