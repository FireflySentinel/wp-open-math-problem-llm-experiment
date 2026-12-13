module

public import GameColor.Graph
public import GameColor.Transfer
public import GameColor.Block2

@[expose] public section

/-!
# Blocks of the graph as block games

First-kind block `(I, k)`: local coordinates `((S, j), r)` with `S` a set of indices in `I`
(subtype `{i // i ∈ I}`), `|S| ≤ s - 1`, `j : Fin h`, side `r`. This is the vertex type of
`Sec5.typeI_bob_wins` with `ι = {i // i ∈ I}`.
-/

namespace GameColor

open Function

variable {s M h : ℕ}

/-- The colours, other than `c₀`, on the two points of the pair `B_i`. -/
def grpCols {n : ℕ} (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n) (i : Fin M) : Finset (Fin n) :=
  (Finset.univ.filter (fun c => ∃ b, F (.pt i b) = some c)).erase c₀

theorem mem_grpCols {n : ℕ} {F : Vtx s M h → Option (Fin n)} {c₀ c : Fin n} {i : Fin M} :
    c ∈ grpCols F c₀ i ↔ c ≠ c₀ ∧ ∃ b, F (.pt i b) = some c := by
  simp [grpCols]

/-- Block vertices: all vertices other than the centre and the pair points. -/
def Vtx.IsBlk : Vtx s M h → Prop
  | .ctr => False
  | .pt .. => False
  | _ => True

theorem adj_ctr_iff (v : Vtx s M h) : (graph s M h).Adj v .ctr ↔ v.IsBlk := by
  cases v <;> simp [Vtx.adj, Vtx.IsBlk]

theorem adj_pt_iff {v : Vtx s M h} (hv : v.IsBlk) (i : Fin M) (b : Bool) :
    (graph s M h).Adj v (.pt i b) ↔ i ∈ v.conn := by
  cases v <;> simp_all [Vtx.adj, Vtx.IsBlk, Vtx.conn]

/-- Entering a block: `ι` maps a local vertex type onto a set of block vertices containing every
block-vertex neighbour of its members (a whole block). If `p` has colour `c₀` and every pair
joined to the block is coloured, the colours available from outside to `ι a` are
`univ.erase c₀ \ ⋃_{i ∈ conn (ι a)} grpCols F c₀ i`. -/
theorem matches_of_block {n : ℕ} {W : Type*} [DecidableEq W] {ι : W → Vtx s M h}
    (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n) (hp : F .ctr = some c₀)
    (hblk : ∀ a, (ι a).IsBlk)
    (hclosed : ∀ a u, (graph s M h).Adj (ι a) u → u.IsBlk → u ∈ Set.range ι)
    (hcol : ∀ a, ∀ i ∈ (ι a).conn, ∀ b, F (.pt i b) ≠ none)
    {g : W → Option (Fin n)} (hagree : ∀ a, F (ι a) = g a) :
    Matches (graph s M h) ι (fun a => Finset.univ.erase c₀ \ (ι a).conn.biUnion (grpCols F c₀))
      g F := by
  have hctr : (Vtx.ctr : Vtx s M h) ∉ Set.range ι := by
    rintro ⟨a, ha⟩; have := hblk a; rw [ha] at this; exact this
  have hpt : ∀ i b, (Vtx.pt i b : Vtx s M h) ∉ Set.range ι := by
    rintro i b ⟨a, ha⟩; have := hblk a; rw [ha] at this; exact this
  refine ⟨hagree, ?_, ?_⟩
  · intro a u hu hadj
    cases u with
    | ctr => rw [hp]; simp
    | pt i b => exact hcol a i ((adj_pt_iff (hblk a) i b).1 hadj) b
    | _ => exact absurd (hclosed a _ hadj trivial) hu
  · intro a c
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_biUnion, not_exists, not_and]
    constructor
    · rintro ⟨hc0, hcS⟩ u hu hadj hFu
      cases u with
      | ctr => rw [hp] at hFu; exact hc0 (Option.some.inj hFu).symm
      | pt i b =>
        exact hcS i ((adj_pt_iff (hblk a) i b).1 hadj) (mem_grpCols.2 ⟨hc0, b, hFu⟩)
      | _ => exact absurd (hclosed a _ hadj trivial) hu
    · intro H
      refine ⟨fun hc => H .ctr hctr ((adj_ctr_iff _).2 (hblk a)) (by rw [hp, hc]),
        fun i hi hcE => ?_⟩
      obtain ⟨_, b, hb⟩ := mem_grpCols.1 hcE
      exact H (.pt i b) (hpt i b) ((adj_pt_iff (hblk a) i b).2 hi) hb

section Block1

variable (I : Finset (Fin M)) (hI : I.card = 2 * s + 1) (k : Fin h)

/-- Local vertex type of a first-kind block. -/
abbrev Pos1 (s h : ℕ) (I : Finset (Fin M)) : Type :=
  ({S : Finset {i // i ∈ I} // S.card ≤ s - 1} × Fin h) × Bool

/-- A set of indices in `I` as a subset of `Fin M`. -/
def liftS (S : Finset {i // i ∈ I}) : Finset (Fin M) := S.map (Embedding.subtype _)

theorem liftS_subset (S : Finset {i // i ∈ I}) : liftS I S ⊆ I := by
  intro x hx
  simp only [liftS, Finset.mem_map, Embedding.coe_subtype] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

theorem mem_liftS {S : Finset {i // i ∈ I}} {x : Fin M} :
    x ∈ liftS I S ↔ ∃ y ∈ S, (y : Fin M) = x := by
  simp [liftS]

/-- The first-kind block `(I, k)` inside the graph. -/
def emb1 : Pos1 s h I → Vtx s M h := fun a =>
  .one I k (liftS I a.1.1.1) a.1.2 a.2 hI (liftS_subset I _) (by simpa [liftS] using a.1.1.2)

theorem emb1_injective : Injective (emb1 I hI k) := by
  rintro ⟨⟨⟨S, hS⟩, j⟩, r⟩ ⟨⟨⟨S', hS'⟩, j'⟩, r'⟩ hh
  simp only [emb1, Vtx.one.injEq, liftS, Finset.map_inj, true_and] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  rfl

theorem emb1_adj (a b : Pos1 s h I) :
    (graph s M h).Adj (emb1 I hI k a) (emb1 I hI k b) ↔ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  obtain ⟨⟨⟨S, hS⟩, j⟩, r⟩ := a
  obtain ⟨⟨⟨S', hS'⟩, j'⟩, r'⟩ := b
  simp only [graph_adj, emb1, Vtx.adj, liftS, Finset.map_inj, ne_eq, Prod.mk.injEq,
    Subtype.mk.injEq, true_and]
  tauto

theorem one_mem_range_emb1 {S : Finset (Fin M)} {j : Fin h} {r : Bool} {hI' : I.card = 2 * s + 1}
    {hS : S ⊆ I} {hSc : S.card ≤ s - 1} :
    Vtx.one I k S j r hI' hS hSc ∈ Set.range (emb1 I hI k) := by
  have hmap : (S.subtype (· ∈ I)).map (Embedding.subtype _) = S := Finset.subtype_map_of_mem hS
  refine ⟨⟨⟨⟨S.subtype (· ∈ I), ?_⟩, j⟩, r⟩, ?_⟩
  · rw [← Finset.card_map (Embedding.subtype _), hmap]; exact hSc
  · simp only [emb1, liftS, hmap]

theorem ctr_not_mem_range_emb1 : (Vtx.ctr : Vtx s M h) ∉ Set.range (emb1 I hI k) := by
  rintro ⟨a, ha⟩
  simp [emb1] at ha

theorem pt_not_mem_range_emb1 (i : Fin M) (b : Bool) :
    (Vtx.pt i b : Vtx s M h) ∉ Set.range (emb1 I hI k) := by
  rintro ⟨a, ha⟩
  simp [emb1] at ha

/-- Entering an untouched first-kind block `(I, k)` when `p` has colour `c₀` and all pairs `B_i`,
`i ∈ I`, are coloured: the colours available from outside are `Q \ ⋃_{i ∈ S} E_i` with
`Q = univ.erase c₀` and `E_i = grpCols F c₀ i`. -/
theorem matches_emb1 {n : ℕ} (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n)
    (hp : F .ctr = some c₀) (hcol : ∀ i ∈ I, ∀ b, F (.pt i b) ≠ none)
    (hempty : ∀ a, F (emb1 I hI k a) = none) :
    Matches (graph s M h) (emb1 I hI k)
      (fun a => (Finset.univ.erase c₀) \ a.1.1.1.biUnion (fun i => grpCols F c₀ i))
      (fun _ => none) F := by
  refine ⟨hempty, ?_, ?_⟩
  · rintro ⟨⟨⟨S, hS⟩, j⟩, r⟩ u hu hadj
    cases u with
    | ctr => rw [hp]; simp
    | pt i b =>
      simp only [graph_adj, emb1, Vtx.adj] at hadj
      exact hcol i (liftS_subset I S hadj) b
    | one I' k' S' j' r' hI' hS' hSc' =>
      simp only [graph_adj, emb1, Vtx.adj] at hadj
      obtain ⟨rfl, rfl, -⟩ := hadj
      exact absurd (one_mem_range_emb1 I hI k) hu
    | sp => simp [emb1, Vtx.adj] at hadj
    | od => simp [emb1, Vtx.adj] at hadj
    | ax => simp [emb1, Vtx.adj] at hadj
  · rintro ⟨⟨⟨S, hS⟩, j⟩, r⟩ c
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_biUnion, not_exists, not_and]
    constructor
    · rintro ⟨hc0, hcS⟩ u hu hadj hFu
      cases u with
      | ctr => rw [hp] at hFu; exact hc0 (Option.some.inj hFu).symm
      | pt i b =>
        simp only [graph_adj, emb1, Vtx.adj, mem_liftS] at hadj
        obtain ⟨i', hi', rfl⟩ := hadj
        exact hcS i' hi' (mem_grpCols.2 ⟨hc0, b, hFu⟩)
      | one I' k' S' j' r' hI' hS' hSc' =>
        simp only [graph_adj, emb1, Vtx.adj] at hadj
        obtain ⟨rfl, rfl, -⟩ := hadj
        exact absurd (one_mem_range_emb1 I hI k) hu
      | sp => simp [emb1, Vtx.adj] at hadj
      | od => simp [emb1, Vtx.adj] at hadj
      | ax => simp [emb1, Vtx.adj] at hadj
    · intro H
      refine ⟨fun hc => H .ctr (ctr_not_mem_range_emb1 I hI k) (by simp [emb1, Vtx.adj])
        (by rw [hp, hc]), fun i hi hcE => ?_⟩
      obtain ⟨_, b, hb⟩ := mem_grpCols.1 hcE
      exact H (.pt i b) (pt_not_mem_range_emb1 I hI k _ _)
        (by simp only [graph_adj, emb1, Vtx.adj, mem_liftS]; exact ⟨i, hi, rfl⟩) hb

end Block1

section Block2

variable (D : Finset (Fin M)) (e : Fin M) (k : Fin h) (hD : D.card = s - 1) (he : e ∉ D)

/-- The second-kind block `(D, e, k)` inside the graph, in the local coordinates `W2`. -/
def emb2 : W2 h → Vtx s M h
  | .L0 => .sp D e k false hD he
  | .R0 => .sp D e k true hD he
  | .ord z j r => .od D e k z j r hD he
  | .aux zp m r => .ax D e k zp m r hD he

theorem emb2_injective : Injective (emb2 D e k hD he) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [emb2]

theorem emb2_adj (a b : W2 h) :
    (graph s M h).Adj (emb2 D e k hD he a) (emb2 D e k hD he b) ↔ W2.Adj a b := by
  cases a <;> cases b <;> simp [emb2, Vtx.adj, W2.Adj, W2.inZ] <;> tauto

theorem sp_mem_range_emb2 {r : Bool} {hD' : D.card = s - 1} {he' : e ∉ D} :
    Vtx.sp D e k r hD' he' ∈ Set.range (emb2 D e k hD he) := by
  cases r
  · exact ⟨.L0, rfl⟩
  · exact ⟨.R0, rfl⟩

theorem od_mem_range_emb2 {z : Fin 10} {j : Fin h} {r : Bool} {hD' : D.card = s - 1}
    {he' : e ∉ D} : Vtx.od D e k z j r hD' he' ∈ Set.range (emb2 D e k hD he) :=
  ⟨.ord z j r, rfl⟩

theorem ax_mem_range_emb2 {zp : ZonePair} {m : Fin 5} {r : Bool} {hD' : D.card = s - 1}
    {he' : e ∉ D} : Vtx.ax D e k zp m r hD' he' ∈ Set.range (emb2 D e k hD he) :=
  ⟨.aux zp m r, rfl⟩

theorem emb2_isBlk (a : W2 h) : (emb2 D e k hD he a).IsBlk := by
  cases a <;> trivial

theorem emb2_closed (a : W2 h) (u : Vtx s M h)
    (hadj : (graph s M h).Adj (emb2 D e k hD he a) u) (hu : u.IsBlk) :
    u ∈ Set.range (emb2 D e k hD he) := by
  cases u with
  | ctr => exact absurd hu id
  | pt => exact absurd hu id
  | one => cases a <;> simp [emb2, Vtx.adj] at hadj
  | sp D' e' k' r' hD' he' =>
    have : D = D' ∧ e = e' ∧ k = k' := by
      cases a <;> simp [emb2, Vtx.adj] at hadj <;> tauto
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact sp_mem_range_emb2 D e k hD he
  | od D' e' k' z j r' hD' he' =>
    have : D = D' ∧ e = e' ∧ k = k' := by
      cases a <;> simp [emb2, Vtx.adj] at hadj <;> tauto
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact od_mem_range_emb2 D e k hD he
  | ax D' e' k' zp m r' hD' he' =>
    have : D = D' ∧ e = e' ∧ k = k' := by
      cases a <;> simp [emb2, Vtx.adj] at hadj <;> tauto
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ax_mem_range_emb2 D e k hD he

/-- Entering an untouched second-kind block `(D, e, k)` when `p` has colour `c₀` and all pairs
`B_i`, `i ∈ D ∪ {e}`, are coloured. -/
theorem matches_emb2 {n : ℕ} (F : Vtx s M h → Option (Fin n)) (c₀ : Fin n)
    (hp : F .ctr = some c₀) (hcolD : ∀ i ∈ D, ∀ b, F (.pt i b) ≠ none)
    (hcole : ∀ b, F (.pt e b) ≠ none) {g : W2 h → Option (Fin n)}
    (hagree : ∀ a, F (emb2 D e k hD he a) = g a) :
    Matches (graph s M h) (emb2 D e k hD he)
      (W2.lam ((Finset.univ.erase c₀) \ D.biUnion (grpCols F c₀))
        ((Finset.univ.erase c₀) \ grpCols F c₀ e)) g F := by
  have hΛ : (fun a => Finset.univ.erase c₀ \ (emb2 D e k hD he a).conn.biUnion (grpCols F c₀)) =
      W2.lam ((Finset.univ.erase c₀) \ D.biUnion (grpCols F c₀))
        ((Finset.univ.erase c₀) \ grpCols F c₀ e) := by
    funext a
    cases a <;> simp [emb2, Vtx.conn, W2.lam]
  rw [← hΛ]
  refine matches_of_block F c₀ hp (emb2_isBlk D e k hD he) (emb2_closed D e k hD he) ?_ hagree
  intro a i hi b
  cases a <;> simp only [emb2, Vtx.conn, Finset.mem_singleton] at hi
  · exact hcolD i hi b
  · exact hcolD i hi b
  · subst hi; exact hcole b
  · exact hcolD i hi b

end Block2

end GameColor
