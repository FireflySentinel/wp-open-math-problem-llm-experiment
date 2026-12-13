module

public import Mathlib

@[expose] public section

/-!
# The graph of the counterexample (Section 1)

Parameters `s M h` (in the counterexample `s = 50`, `M = 100000`, `h = 1000`, `q = 2s+1`).

Vertices:
* `ctr` : the centre `p`;
* `pt i r` : the two points of the pair `B_i` (`r : Bool`);
* `one I k S j r` : first-kind block: `I` a `q`-subset of `[M]`, copy `k : Fin h`;
  position `(S, j)` with `S ⊆ I`, `|S| ≤ s - 1`, `j : Fin h`; side `r` (`false` = `L`, `true` = `R`);
* `sp D e k r` : second-kind block `(D, e)` (`|D| = s - 1`, `e ∉ D`), copy `k`, special point
  `L_0` (`r = false`) / `R_0` (`r = true`);
* `od D e k z j r` : ordinary position `j : Fin h` in zone `z : Fin 10`, side `r`;
* `ax D e k zp m r` : auxiliary edge number `m : Fin 5` of the unordered pair of distinct zones
  `zp = (a, b)`, `a < b` (`ZonePair`), endpoint `x` (`r = false`) / `y` (`r = true`).

Every non-centre vertex carries a `Bool` `r`; flipping it is the involution `τ` of Section 2.

Edges (`Vtx.adj`):
* `p` is adjacent to every block vertex (all vertices except `p` and the pair points);
* a block vertex joined to `S` (`Vtx.conn`) is adjacent to both points of every
  `B_i`, `i ∈ S`; `conn` is `S` for `one`, `D` for `sp` and `ax`, `{e}` for `od`;
* first-kind block: `L_a ~ R_b` iff `a ≠ b` (positions `a = (S, j)`);
* second-kind block: all `L_a R_b` among special and ordinary positions except the ordinary
  `L_i R_i` (`L_0 R_0` is kept); `x ~ y` for each auxiliary edge; `x` is adjacent to every ordinary
  left point of the two zones of its pair, `y` to every ordinary right point of these zones;
* no other edges (in particular different blocks and different copies are not adjacent).
-/

namespace GameColor

/-- Unordered pairs of distinct zones, written `(a, b)` with `a < b`. -/
abbrev ZonePair : Type := {p : Fin 10 × Fin 10 // p.1 < p.2}

/-- The vertices of the graph (see the module docstring). -/
inductive Vtx (s M h : ℕ) : Type
  | ctr : Vtx s M h
  | pt (i : Fin M) (r : Bool) : Vtx s M h
  | one (I : Finset (Fin M)) (k : Fin h) (S : Finset (Fin M)) (j : Fin h) (r : Bool)
      (hI : I.card = 2 * s + 1) (hS : S ⊆ I) (hSc : S.card ≤ s - 1) : Vtx s M h
  | sp (D : Finset (Fin M)) (e : Fin M) (k : Fin h) (r : Bool)
      (hD : D.card = s - 1) (he : e ∉ D) : Vtx s M h
  | od (D : Finset (Fin M)) (e : Fin M) (k : Fin h) (z : Fin 10) (j : Fin h) (r : Bool)
      (hD : D.card = s - 1) (he : e ∉ D) : Vtx s M h
  | ax (D : Finset (Fin M)) (e : Fin M) (k : Fin h) (zp : ZonePair) (m : Fin 5) (r : Bool)
      (hD : D.card = s - 1) (he : e ∉ D) : Vtx s M h
  deriving DecidableEq

namespace Vtx

variable {s M h : ℕ}

/-- The set `S` a block vertex is joined to; empty for `p` and the pair points. -/
def conn : Vtx s M h → Finset (Fin M)
  | .ctr => ∅
  | .pt _ _ => ∅
  | .one _ _ S .. => S
  | .sp D .. => D
  | .od _ e .. => {e}
  | .ax D .. => D

/-- The adjacency relation of the graph. -/
def adj : Vtx s M h → Vtx s M h → Prop
  -- the centre
  | .ctr, .ctr => False
  | .ctr, .pt .. => False
  | .ctr, .one .. => True
  | .ctr, .sp .. => True
  | .ctr, .od .. => True
  | .ctr, .ax .. => True
  -- the pair points
  | .pt .., .ctr => False
  | .pt .., .pt .. => False
  | .pt i _, .one _ _ S .. => i ∈ S
  | .pt i _, .sp D .. => i ∈ D
  | .pt i _, .od _ e .. => i = e
  | .pt i _, .ax D .. => i ∈ D
  -- first-kind blocks
  | .one .., .ctr => True
  | .one _ _ S .., .pt i _ => i ∈ S
  | .one I k S j r .., .one I' k' S' j' r' .. => I = I' ∧ k = k' ∧ r ≠ r' ∧ (S ≠ S' ∨ j ≠ j')
  | .one .., .sp .. => False
  | .one .., .od .. => False
  | .one .., .ax .. => False
  -- second-kind blocks: special points
  | .sp .., .ctr => True
  | .sp D .., .pt i _ => i ∈ D
  | .sp .., .one .. => False
  | .sp D e k r .., .sp D' e' k' r' .. => D = D' ∧ e = e' ∧ k = k' ∧ r ≠ r'
  | .sp D e k r .., .od D' e' k' _ _ r' .. => D = D' ∧ e = e' ∧ k = k' ∧ r ≠ r'
  | .sp .., .ax .. => False
  -- second-kind blocks: ordinary points
  | .od .., .ctr => True
  | .od _ e .., .pt i _ => i = e
  | .od .., .one .. => False
  | .od D e k _ _ r .., .sp D' e' k' r' .. => D = D' ∧ e = e' ∧ k = k' ∧ r ≠ r'
  | .od D e k z j r .., .od D' e' k' z' j' r' .. =>
      D = D' ∧ e = e' ∧ k = k' ∧ r ≠ r' ∧ (z ≠ z' ∨ j ≠ j')
  | .od D e k z _ r .., .ax D' e' k' zp _ r' .. =>
      D = D' ∧ e = e' ∧ k = k' ∧ (z = zp.1.1 ∨ z = zp.1.2) ∧ r = r'
  -- second-kind blocks: auxiliary edges
  | .ax .., .ctr => True
  | .ax D .., .pt i _ => i ∈ D
  | .ax .., .one .. => False
  | .ax .., .sp .. => False
  | .ax D e k zp _ r .., .od D' e' k' z _ r' .. =>
      D = D' ∧ e = e' ∧ k = k' ∧ (z = zp.1.1 ∨ z = zp.1.2) ∧ r = r'
  | .ax D e k zp m r .., .ax D' e' k' zp' m' r' .. =>
      D = D' ∧ e = e' ∧ k = k' ∧ zp = zp' ∧ m = m' ∧ r ≠ r'

theorem adj_symm : ∀ v w : Vtx s M h, adj v w → adj w v := by
  intro v w
  cases v <;> cases w <;> simp only [adj] <;> grind

theorem adj_irrefl : ∀ v : Vtx s M h, ¬ adj v v := by
  intro v
  cases v <;> simp [adj]

/-- Forgetting the proof fields: an injection into a finite type. -/
def code : Vtx s M h →
    Unit ⊕ (Fin M × Bool) ⊕ (Finset (Fin M) × Fin h × Finset (Fin M) × Fin h × Bool) ⊕
      (Finset (Fin M) × Fin M × Fin h × Bool) ⊕
      (Finset (Fin M) × Fin M × Fin h × Fin 10 × Fin h × Bool) ⊕
      (Finset (Fin M) × Fin M × Fin h × ZonePair × Fin 5 × Bool)
  | .ctr => .inl ()
  | .pt i r => .inr (.inl (i, r))
  | .one I k S j r .. => .inr (.inr (.inl (I, k, S, j, r)))
  | .sp D e k r .. => .inr (.inr (.inr (.inl (D, e, k, r))))
  | .od D e k z j r .. => .inr (.inr (.inr (.inr (.inl (D, e, k, z, j, r)))))
  | .ax D e k zp m r .. => .inr (.inr (.inr (.inr (.inr (D, e, k, zp, m, r)))))

theorem code_injective : Function.Injective (code (s := s) (M := M) (h := h)) := by
  intro v w hvw
  cases v <;> cases w <;> simp_all [code]

/-- The graph is finite. -/
noncomputable instance : Fintype (Vtx s M h) := Fintype.ofInjective code code_injective

end Vtx

/-- The graph `G` of Section 1 with parameters `s M h`. -/
def graph (s M h : ℕ) : SimpleGraph (Vtx s M h) where
  Adj := Vtx.adj
  symm := ⟨Vtx.adj_symm⟩
  loopless := ⟨Vtx.adj_irrefl⟩

@[simp] theorem graph_adj {s M h : ℕ} (v w : Vtx s M h) : (graph s M h).Adj v w ↔ Vtx.adj v w :=
  Iff.rfl

instance {s M h : ℕ} : DecidableRel (graph s M h).Adj := fun v w => by
  cases v <;> cases w <;> simp only [graph_adj, Vtx.adj] <;> infer_instance

end GameColor
