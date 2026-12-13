module

public import GNW.TorusFiveDiscFrame
public import GNW.DiscSpansPDisc

@[expose] public section

/-!
# PROOF.md 5.5：两盘行段内点全被覆盖的前提（W3 = `PDisc.Linkage.spans_of_fourConn'` 用）

普覆接口 `Fr : CoverFrame Rg G`，改接点 `h : Rg.RewiringPoints Pm Qm`，`P = next Pm`、`Q = next Qm`。

* `JP g`：`P ⇝ g ⇝ Q`（`J₊`）；`JM g`：`P₋ ⇝ g ⇝ Q₋`（`J₋`）。顶点用出间隙 `u` 表示，入间隙是 `prv u`。
  `Inner u`：`u` 的两个行间隙在同一个 `J` 里，即 `u` 是某个行段的内点。
* `covers_T`：有 4 个互异原顶点，没有行段内点投影到它们（PROOF.md「各行段内点……也不能投影到另一行段的端点」
  「这 k 行各有两个不同的段端点」）。取 `x = P`、`y = Q` 与 `J₊` 在 `x`、`y` 两行的右端点：同行两点由 5.4 与
  `J₊ ∩ J₋ = ∅` 分开，异行两点因行差 `k − 1` 不被 `k` 整除（`Acls_dvd`）而分开；行段内点与这些端点不同投影，同样由
  5.4（非零平移）与 `J₊ ∩ J₋ = ∅`（零平移）。这给出 W3 的 `T`、`hT4`，`hTout` 只需再加上「盘上不在 `L.S` 里的点
  都是 `Inner`」。
* `inner_proj_inj`：行段内点投影两两不同。
* `covers_spans`：W3 直接用在盘上。盘 `D : PDisc Rg.X n`、Tutte 接线 `L`，只要（i）盘上不在 `L.S` 里的点都是
  `Inner`，（ii）这些点在普覆中的邻点都是它在盘中的邻点，则 `L` 覆盖全盘。
* `inner_nbr_P`、`inner_nbr_M`：行段内点在普覆中的邻点 `w` 满足 `P ⇝ w`、`w⁻ ⇝ Q`（`J₋` 同样），即 PROOF.md
  「`g_* ⇝ z⁻ → w⁺`，`w⁻ → z⁺ ⇝ g^*`」；盘的点集含这些 `w` 时，W3 的 `hlift` 由 `lift_adj` 得到。
-/

open Classical

namespace GNW.Five

open GNW

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace RowGraph

lemma prv_add (g : Rg.X) (w : ℤ × ℤ) : Rg.prv (Rg.add g w) = Rg.add (Rg.prv g) w := by
  have h := Rg.next_add (Rg.prv g) w
  rw [next_prv] at h
  rw [← h, prv_next]

variable (Rg)

/-- `J₊`：`P ⇝ g ⇝ Q`。 -/
def JP (Pm Qm g : Rg.X) : Prop := Rg.Reach (Rg.next Pm) g ∧ Rg.Reach g (Rg.next Qm)

/-- `J₋`：`P₋ ⇝ g ⇝ Q₋`。 -/
def JM (Pm Qm g : Rg.X) : Prop := Rg.Reach Pm g ∧ Rg.Reach g Qm

/-- 行段内点：两个行间隙在同一个 `J` 里。 -/
def Inner (Pm Qm u : Rg.X) : Prop :=
  (Rg.JP Pm Qm u ∧ Rg.JP Pm Qm (Rg.prv u)) ∨ (Rg.JM Pm Qm u ∧ Rg.JM Pm Qm (Rg.prv u))

variable {Rg}

section Rewiring

variable {Pm Qm : Rg.X} (h : Rg.RewiringPoints Pm Qm)
include h

lemma rw_not_reach : ¬ Rg.Reach (Rg.next Pm) Qm := by
  obtain ⟨-, -, -, h3, -⟩ := h
  exact h3

lemma rw_reach_PQ : Rg.Reach (Rg.next Pm) (Rg.next Qm) := by
  obtain ⟨-, -, h2, -⟩ := h
  exact h2

lemma rw_reach_PmQm : Rg.Reach Pm Qm := by
  obtain ⟨-, h1, -⟩ := h
  exact h1

lemma rw_row : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := by
  obtain ⟨h0, -⟩ := h
  exact h0

/-- `J₊ ∩ J₋ = ∅`（由 (9)）。 -/
lemma jp_jm_disj {g : Rg.X} (h1 : Rg.JP Pm Qm g) (h2 : Rg.JM Pm Qm g) : False :=
  rw_not_reach h (Relation.ReflTransGen.trans h1.1 h2.2)

/-- 5.4：`J₊ ∪ J₋` 与它的非零平移没有公共间隙。 -/
lemma no_shift {w : ℤ × ℤ} (hw : w ≠ 0) {g : Rg.X} (hg : Rg.JP Pm Qm g ∨ Rg.JM Pm Qm g)
    (hgw : Rg.JP Pm Qm (Rg.add g w) ∨ Rg.JM Pm Qm (Rg.add g w)) : False := by
  obtain ⟨-, -, -, -, -, -, h54, -⟩ := h
  exact h54 w hw g hg hgw

lemma inner_mem {u : Rg.X} (hu : Rg.Inner Pm Qm u) : Rg.JP Pm Qm u ∨ Rg.JM Pm Qm u := by
  rcases hu with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1

lemma inner_mem_prv {u : Rg.X} (hu : Rg.Inner Pm Qm u) :
    Rg.JP Pm Qm (Rg.prv u) ∨ Rg.JM Pm Qm (Rg.prv u) := by
  rcases hu with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl h1
  · exact Or.inr h1

end Rewiring

end RowGraph

open RowGraph

namespace CoverFrame

variable (Fr : CoverFrame Rg G)

/-- 投影相同的两个间隙，行号模 `k` 同余。 -/
lemma dvd_row_of_proj {g g' : Rg.X} (hp : Fr.proj g = Fr.proj g') :
    (Rg.k : ℤ) ∣ Rg.row g' - Rg.row g := by
  obtain ⟨w, hw⟩ := Fr.proj_eq g g' hp
  rw [hw, Rg.row_add, add_sub_cancel_left]
  exact Fr.Acls_dvd w

/-- 行号相差 `k − 1` 的两个间隙投影不同。 -/
lemma proj_ne_of_row {g g' : Rg.X} (hr : Rg.row g' = Rg.row g + ((Rg.k : ℤ) - 1)) :
    Fr.proj g ≠ Fr.proj g' := by
  intro hp
  have hd := Fr.dvd_row_of_proj hp
  rw [hr, add_sub_cancel_left] at hd
  have hk : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have := Int.le_of_dvd (by omega) hd
  omega

lemma w₀_ne_zero : Fr.w₀ ≠ 0 := by
  intro h0
  obtain ⟨g, -⟩ := Rg.cycΓ
  obtain ⟨L, hL0, hL⟩ := Fr.shift g
  rw [h0, Rg.add_zero] at hL
  exact Rg.next_pow_ne g L (by exact_mod_cast hL0.ne') (by rw [zpow_natCast]; exact hL)

variable {Pm Qm : Rg.X} (h : Rg.RewiringPoints Pm Qm)
include h

/-- 端点（某个行间隙在 `J` 里、但不是内点）与任何行段内点投影不同。 -/
lemma proj_ne_inner {e : Rg.X}
    (he : (Rg.JP Pm Qm e ∨ Rg.JM Pm Qm e) ∨ (Rg.JP Pm Qm (Rg.prv e) ∨ Rg.JM Pm Qm (Rg.prv e)))
    (hne : ¬ Rg.Inner Pm Qm e) {u : Rg.X} (hu : Rg.Inner Pm Qm u) : Fr.proj u ≠ Fr.proj e := by
  intro hp
  obtain ⟨w, hw⟩ := Fr.proj_eq e u hp.symm
  by_cases hw0 : w = 0
  · rw [hw0, Rg.add_zero] at hw
    subst hw
    exact hne hu
  · rcases he with he | he
    · have hu' := inner_mem h hu
      rw [hw] at hu'
      exact no_shift h hw0 he hu'
    · have hu' := inner_mem_prv h hu
      rw [hw, prv_add] at hu'
      exact no_shift h hw0 he hu'

/-- 行段内点投影两两不同。 -/
theorem inner_proj_inj {u u' : Rg.X} (hu : Rg.Inner Pm Qm u) (hu' : Rg.Inner Pm Qm u')
    (hp : Fr.proj u = Fr.proj u') : u = u' := by
  obtain ⟨w, hw⟩ := Fr.proj_eq u u' hp
  by_cases hw0 : w = 0
  · rw [hw0, Rg.add_zero] at hw
    exact hw.symm
  · have h1 := inner_mem h hu
    have h2 := inner_mem h hu'
    rw [hw] at h2
    exact (no_shift h hw0 h1 h2).elim

include Fr in
/-- `J₊` 在 `g` 所在行、`g` 右边的右端点 `a`：`a⁻ ∈ J₊`，`a⁺ ∉ J₊`。 -/
lemma exists_right_end {g : Rg.X} (hg : Rg.JP Pm Qm g) :
    ∃ a, Rg.row a = Rg.row g ∧ Rg.JP Pm Qm (Rg.prv a) ∧ ¬ Rg.JP Pm Qm a := by
  obtain ⟨L, -, hL⟩ := Fr.shift g
  have hex : ∃ j : ℕ, ¬ Rg.JP Pm Qm ((Rg.next ^ j) g) :=
    ⟨L, fun hJ => no_shift h Fr.w₀_ne_zero (Or.inl hg) (Or.inl (by rw [← hL]; exact hJ))⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, ¬ Rg.JP Pm Qm ((Rg.next ^ j) g) ∧
      ∀ i < j, Rg.JP Pm Qm ((Rg.next ^ i) g) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact absurd (by simpa using hg) hj
    · exact ⟨j - 1, by omega⟩
  refine ⟨(Rg.next ^ (j' + 1)) g, Rew.row_pow _ g, ?_, hj⟩
  rw [pow_succ', Equiv.Perm.mul_apply, prv_next]
  exact hmin j' (by omega)

/-- **4 个互异原顶点，没有行段内点投影到它们**。 -/
theorem covers_T : ∃ T : Finset V0, 4 ≤ T.card ∧ ∀ u, Rg.Inner Pm Qm u → Fr.proj u ∉ T := by
  have hnr := rw_not_reach h
  have hPQ := rw_reach_PQ h
  have hPmQm := rw_reach_PmQm h
  have hrow := rw_row h
  set P := Rg.next Pm with hPdef
  set Q := Rg.next Qm with hQdef
  have hJP_P : Rg.JP Pm Qm P := ⟨Relation.ReflTransGen.refl, hPQ⟩
  have hJP_Q : Rg.JP Pm Qm Q := ⟨hPQ, Relation.ReflTransGen.refl⟩
  have hJM_Pm : Rg.JM Pm Qm Pm := ⟨Relation.ReflTransGen.refl, hPmQm⟩
  have hJM_Qm : Rg.JM Pm Qm Qm := ⟨hPmQm, Relation.ReflTransGen.refl⟩
  have hprvP : Rg.prv P = Pm := prv_next Pm
  have hprvQ : Rg.prv Q = Qm := prv_next Qm
  obtain ⟨a, harow, haJ, hanJ⟩ := Fr.exists_right_end h hJP_P
  obtain ⟨b, hbrow, hbJ, hbnJ⟩ := Fr.exists_right_end h hJP_Q
  -- 都不是内点
  have nP : ¬ Rg.Inner Pm Qm P := by
    rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · rw [hprvP] at h2
      exact hnr (h2.1.trans hPmQm)
    · exact hnr h1.2
  have nQ : ¬ Rg.Inner Pm Qm Q := by
    rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · rw [hprvQ] at h2
      exact hnr h2.1
    · exact hnr (hPQ.trans h1.2)
  have na : ¬ Rg.Inner Pm Qm a := by
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hanJ h1
    · exact jp_jm_disj h haJ h2
  have nb : ¬ Rg.Inner Pm Qm b := by
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hbnJ h1
    · exact jp_jm_disj h hbJ h2
  -- 行号
  have hrP : Rg.row P = Rg.row Pm := Rg.row_next Pm
  have hrQ : Rg.row Q = Rg.row P + ((Rg.k : ℤ) - 1) := by
    rw [Rg.row_next, hrP, hrow]
  -- 同行的两点分开
  have same_row : ∀ {x xm c : Rg.X}, x = Rg.next xm → Rg.JP Pm Qm x → Rg.JM Pm Qm xm →
      Rg.JP Pm Qm (Rg.prv c) → ¬ Rg.JP Pm Qm c → Fr.proj x ≠ Fr.proj c := by
    intro x xm c hx hxJ hxmJ hcJ hcnJ hp
    obtain ⟨w, hw⟩ := Fr.proj_eq x c hp
    by_cases hw0 : w = 0
    · rw [hw0, Rg.add_zero] at hw
      exact hcnJ (hw ▸ hxJ)
    · rw [hw, prv_add, hx, prv_next] at hcJ
      exact no_shift h hw0 (Or.inr hxmJ) (Or.inl hcJ)
  have dPa : Fr.proj P ≠ Fr.proj a := same_row hPdef hJP_P hJM_Pm haJ hanJ
  have dQb : Fr.proj Q ≠ Fr.proj b := same_row hQdef hJP_Q hJM_Qm hbJ hbnJ
  have dPQ : Fr.proj P ≠ Fr.proj Q := Fr.proj_ne_of_row hrQ
  have dPb : Fr.proj P ≠ Fr.proj b := Fr.proj_ne_of_row (by rw [hbrow, hrQ])
  have daQ : Fr.proj a ≠ Fr.proj Q := Fr.proj_ne_of_row (by rw [harow, hrQ])
  have dab : Fr.proj a ≠ Fr.proj b := Fr.proj_ne_of_row (by rw [hbrow, harow, hrQ])
  refine ⟨{Fr.proj P, Fr.proj Q, Fr.proj a, Fr.proj b}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair dab]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨daQ.symm, dQb⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨dPQ, dPa, dPb⟩
  · intro u hu hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hm | hm | hm | hm
    · exact Fr.proj_ne_inner h (Or.inl (Or.inl hJP_P)) nP hu hm
    · exact Fr.proj_ne_inner h (Or.inl (Or.inl hJP_Q)) nQ hu hm
    · exact Fr.proj_ne_inner h (Or.inr (Or.inl haJ)) na hu hm
    · exact Fr.proj_ne_inner h (Or.inr (Or.inl hbJ)) nb hu hm

omit h in
/-- `J₊` 行段内点在普覆中的邻点 `w`：`P ⇝ w` 且 `w⁻ ⇝ Q`。 -/
theorem inner_nbr_P {u w : Rg.X} (hu : Rg.JP Pm Qm u) (hu' : Rg.JP Pm Qm (Rg.prv u))
    (huw : Fr.adj u w) : Rg.Reach (Rg.next Pm) w ∧ Rg.Reach (Rg.prv w) (Rg.next Qm) := by
  have h1 := (Fr.adj_iff u w).1 huw
  have h2 := (Fr.adj_iff w u).1 (Fr.adj_symm u w huw)
  exact ⟨hu'.1.tail h1.2, (Relation.ReflTransGen.single h2.2).trans hu.2⟩

omit h in
/-- `J₋` 行段内点在普覆中的邻点 `w`：`P₋ ⇝ w` 且 `w⁻ ⇝ Q₋`。 -/
theorem inner_nbr_M {u w : Rg.X} (hu : Rg.JM Pm Qm u) (hu' : Rg.JM Pm Qm (Rg.prv u))
    (huw : Fr.adj u w) : Rg.Reach Pm w ∧ Rg.Reach (Rg.prv w) Qm := by
  have h1 := (Fr.adj_iff u w).1 huw
  have h2 := (Fr.adj_iff w u).1 (Fr.adj_symm u w huw)
  exact ⟨hu'.1.tail h1.2, (Relation.ReflTransGen.single h2.2).trans hu.2⟩

include h in
/-- **W3 用在 5.5 的盘上**：盘上不在 `L.S` 里的点都是行段内点，且它们在普覆中的邻点都是盘中的邻点，
则 Tutte 接线 `L` 覆盖全盘。 -/
theorem covers_spans (hG : G.IsKVertexConnected 4) {n : ℕ} {D : PDisc Rg.X n} {π : Pairing n}
    (L : D.Linkage π) (hT : L.IsTutte)
    (hin : ∀ v ∈ D.Γ.verts, v ∉ L.S → Rg.Inner Pm Qm v)
    (hadj : ∀ v ∈ D.Γ.verts, v ∉ L.S → ∀ w, Fr.adj v w → D.Γ.adj v w) :
    ∀ v ∈ D.Γ.verts, v ∈ L.S := by
  obtain ⟨T, hT4, hTout⟩ := Fr.covers_T h
  refine L.spans_of_fourConn' hT G hG Fr.proj (fun v hv hvS y hy => ?_) T hT4
    (fun w hw hwS => hTout w (hin w hw hwS))
  obtain ⟨w, hvw, hpw⟩ := Fr.lift_adj v y hy
  exact ⟨w, hadj v hv hvS w hvw, hpw⟩

end CoverFrame

end GNW.Five
