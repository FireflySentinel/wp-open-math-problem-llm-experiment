module

public import GNW.DiscBasic

@[expose] public section

/-!
# 2.5 的一般部分：四连通排除遗漏分支（纯图论）
-/

open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

/-- 同一遗漏分支中的点都未选、都不是 `ω`。 -/
theorem spansFC_sameComp_unsel {F : Finset D} {v w : M.Vertex} (hv : v ≠ K.ω)
    (hs : ¬ K.Sel F v) (h : K.SameComp F v w) : w ≠ K.ω ∧ ¬ K.Sel F w := by
  induction h with
  | refl => exact ⟨hv, hs⟩
  | tail _ hst _ =>
    obtain ⟨d, hd, _, hhead, _, hc⟩ := hst
    exact ⟨hhead ▸ hd.2, hc⟩

/-- 对相邻封闭的性质沿可达关系传递。 -/
theorem spansFC_reach_closed {α : Type*} {H : SimpleGraph α} (Q : α → Prop)
    (hQ : ∀ x y, H.Adj x y → Q x → Q y) {a b : α} (h : H.Reachable a b) (ha : Q a) : Q b := by
  obtain ⟨q⟩ := h
  revert ha
  induction q with
  | nil => exact id
  | cons hadj _ ih => exact fun ha => ih (hQ _ _ hadj ha)

/-- 见 GNW/DiscPublic.lean 的 `Disc.spans_of_fourConn`（同一陈述）。 -/
theorem spans_of_fourConn_core {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    (hG : G.IsKVertexConnected 4) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card) :
    K.Spans F := by
  intro v hvω
  by_contra hsel
  set Z : Set V0 := {u | ∃ w, K.SameComp F v w ∧ p w = u} with hZ
  set N : Set V0 := {u | u ∉ Z ∧ ∃ z ∈ Z, G.Adj z u} with hN
  have hNsub : N ⊆ p '' (K.attach F v) := by
    rintro u ⟨huZ, z, ⟨w, hw, rfl⟩, hadj⟩
    obtain ⟨hwω, hws⟩ := spansFC_sameComp_unsel K hvω hsel hw
    obtain ⟨d, hdv, hdd, hdu⟩ := (hcopy w hwω hws).2 u hadj
    by_cases hh : K.Sel F (M.head d)
    · exact ⟨M.head d, ⟨hh, w, d, hw, hdd, hdv, rfl⟩, hdu⟩
    · exfalso
      apply huZ
      exact ⟨M.head d, Relation.ReflTransGen.tail hw ⟨d, hdd, hdv, rfl, hws, hh⟩, hdu⟩
  have hNcard : N.encard ≤ 3 := by
    calc N.encard ≤ (p '' K.attach F v).encard := Set.encard_le_encard hNsub
      _ ≤ (K.attach F v).encard := Set.encard_image_le p _
      _ = ((K.attach F v).ncard : ℕ∞) := (Set.toFinite _).cast_ncard_eq.symm
      _ ≤ 3 := by exact_mod_cast hT v hvω hsel
  have h34 : (3 : ℕ∞) < ((4 : ℕ) : ℕ∞) := by
    exact_mod_cast (show (3 : ℕ) < 4 by norm_num)
  have hconn := hG.2 N (lt_of_le_of_lt hNcard h34)
  obtain ⟨u0, hu0Z, hu0N⟩ : ∃ u0, u0 ∉ Z ∧ u0 ∉ N := by
    by_contra hcon
    push_neg at hcon
    have h2 := hbig v hvω hsel
    set T := (Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u with hTdef
    have hTsub : (↑T : Set V0) ⊆ N := by
      intro u hu
      apply hcon
      rintro ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 w hw rfl
    have h1 : (T.card : ℕ∞) ≤ 3 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hTsub).trans hNcard
    have h3 : T.card ≤ 3 := by exact_mod_cast h1
    omega
  have hpvN : p v ∉ N := fun h => h.1 ⟨v, Relation.ReflTransGen.refl, rfl⟩
  have hreach := hconn.preconnected (⟨p v, hpvN⟩ : ↥Nᶜ) ⟨u0, hu0N⟩
  refine hu0Z (spansFC_reach_closed (H := G.induce Nᶜ) (fun x => x.1 ∈ Z) ?_ hreach
    ⟨v, Relation.ReflTransGen.refl, rfl⟩)
  intro x y hxy hx
  by_contra hy
  exact y.2 ⟨hy, x.1, hx, hxy⟩

end Disc

end GNW
