module

public import GameColor.Graph
public import GameColor.Sec2Abstract

@[expose] public section

/-!
# 第 2 节：用 2s+1 色（s ≥ 47，特别是 s = 50 即 101 色）时 Alice 必胜

τ 翻转每个非中心点所带的 Bool：交换每组 B_i 的两点、每个位置的左右两点、每条辅助边的两端，
固定中心 p。对每类点验证 Pairing.local_cond，再套用抽象定理 Pairing.aliceWinsGame。
-/

namespace GameColor.Sec2

open Finset

variable {s M h : ℕ}

/-- 对合 τ：翻转每个非中心点的 Bool。 -/
def flip : Vtx s M h → Vtx s M h
  | .ctr => .ctr
  | .pt i r => .pt i (!r)
  | .one I k S j r hI hS hSc => .one I k S j (!r) hI hS hSc
  | .sp D e k r hD he => .sp D e k (!r) hD he
  | .od D e k z j r hD he => .od D e k z j (!r) hD he
  | .ax D e k zp m r hD he => .ax D e k zp m (!r) hD he

@[simp] lemma flip_flip (v : Vtx s M h) : flip (flip v) = v := by
  cases v <;> simp [flip]

lemma flip_adj {v w : Vtx s M h} (hvw : (graph s M h).Adj v w) :
    (graph s M h).Adj (flip v) (flip w) := by
  rw [graph_adj] at hvw ⊢
  cases v <;> cases w <;> simp only [flip, Vtx.adj] at hvw ⊢ <;> grind

lemma flip_eq_self (v : Vtx s M h) : flip v = v ↔ v = .ctr := by
  cases v <;> simp [flip]

/-- 第一类块 (I, k) 中 r 侧的位置点。 -/
def oneSide (I : Finset (Fin M)) (k : Fin h) (r : Bool) : Vtx s M h → Prop
  | .one I' k' _ _ r' .. => I' = I ∧ k' = k ∧ r' = r
  | _ => False

/-- 第二类块 (D, e, k) 中 r 侧的特殊点与普通点。 -/
def twoSide (D : Finset (Fin M)) (e : Fin M) (k : Fin h) (r : Bool) : Vtx s M h → Prop
  | .sp D' e' k' r' .. => D' = D ∧ e' = e ∧ k' = k ∧ r' = r
  | .od D' e' k' _ _ r' .. => D' = D ∧ e' = e ∧ k' = k ∧ r' = r
  | _ => False

/-- 同一块同侧的两个不同位置点 a, a'，a 与 τ a' 相邻。 -/
lemma oneSide_cond {I : Finset (Fin M)} {k : Fin h} {r : Bool} (a a' : Vtx s M h)
    (ha : oneSide I k r a) (ha' : oneSide I k r a') (hne : a ≠ a') :
    (graph s M h).Adj a (flip a') := by
  rw [graph_adj]
  cases a <;> cases a' <;> simp only [oneSide] at ha ha'
  obtain ⟨rfl, rfl, rfl⟩ := ha
  obtain ⟨rfl, rfl, rfl⟩ := ha'
  simp only [flip, Vtx.adj]
  by_contra hc
  apply hne
  simp_all

lemma twoSide_cond {D : Finset (Fin M)} {e : Fin M} {k : Fin h} {r : Bool} (a a' : Vtx s M h)
    (ha : twoSide D e k r a) (ha' : twoSide D e k r a') (hne : a ≠ a') :
    (graph s M h).Adj a (flip a') := by
  rw [graph_adj]
  cases a <;> cases a' <;> simp only [twoSide] at ha ha'
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha'
    simp only [flip, Vtx.adj]
    first
    | (simp; done)
    | (by_contra hc; apply hne; simp_all)

lemma pt_mem {S : Finset (Fin M)} {i : Fin M} (hi : i ∈ S) (b : Bool) :
    ∃ x ∈ S.image (fun i => (Vtx.pt i false : Vtx s M h)),
      Vtx.pt i b = x ∨ Vtx.pt i b = flip x :=
  ⟨.pt i false, mem_image_of_mem _ hi, by cases b <;> simp [flip]⟩

/-- 含区 z 的区对。 -/
def zoneNbrs (z : Fin 10) : Finset ZonePair :=
  univ.filter (fun zp => z = zp.1.1 ∨ z = zp.1.2)

lemma card_zoneNbrs (z : Fin 10) : (zoneNbrs z).card = 9 := by
  revert z; decide

lemma bool_eq_not {r r' : Bool} (h : r ≠ r') : r' = !r := by
  cases r <;> cases r' <;> simp_all

/-- 逐类验证结构条件。 -/
lemma local_cond (hs : 47 ≤ s) (u : Vtx s M h) (hu : u ≠ .ctr) :
    (¬ (graph s M h).Adj u .ctr ∧ ∀ w, (graph s M h).Adj u w → (graph s M h).Adj w .ctr) ∨
    ((graph s M h).Adj u .ctr ∧ ∃ (A : Vtx s M h → Prop) (R : Finset (Vtx s M h)), R.card < s ∧
       (∀ a a', A a → A a' → a ≠ a' → (graph s M h).Adj a (flip a')) ∧
       ∀ w, (graph s M h).Adj u w →
         w = .ctr ∨ w = flip u ∨ A w ∨ ∃ x ∈ R, w = x ∨ w = flip x) := by
  cases u with
  | ctr => exact absurd rfl hu
  | pt i r =>
    left
    refine ⟨by simp [Vtx.adj], fun w hw => ?_⟩
    rw [graph_adj] at hw ⊢
    cases w <;> simp_all [Vtx.adj]
  | one I k S j r hI hS hSc =>
    right
    refine ⟨by simp [Vtx.adj], oneSide I k (!r), S.image (fun i => Vtx.pt i false),
      lt_of_le_of_lt card_image_le (by omega), oneSide_cond, fun w hw => ?_⟩
    rw [graph_adj] at hw
    cases w with
    | ctr => exact Or.inl rfl
    | pt i' b =>
      simp only [Vtx.adj] at hw
      exact Or.inr (Or.inr (Or.inr (pt_mem hw b)))
    | one I' k' S' j' r' hI' hS' hSc' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, hr, -⟩ := hw
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bool_eq_not hr⟩))
    | sp => simp [Vtx.adj] at hw
    | od => simp [Vtx.adj] at hw
    | ax => simp [Vtx.adj] at hw
  | sp D e k r hD he =>
    right
    refine ⟨by simp [Vtx.adj], twoSide D e k (!r), D.image (fun i => Vtx.pt i false),
      lt_of_le_of_lt card_image_le (by omega), twoSide_cond, fun w hw => ?_⟩
    rw [graph_adj] at hw
    cases w with
    | ctr => exact Or.inl rfl
    | pt i' b =>
      simp only [Vtx.adj] at hw
      exact Or.inr (Or.inr (Or.inr (pt_mem hw b)))
    | one => simp [Vtx.adj] at hw
    | sp D' e' k' r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, hr⟩ := hw
      have := bool_eq_not hr
      subst this
      exact Or.inr (Or.inl rfl)
    | od D' e' k' z j r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, hr⟩ := hw
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, bool_eq_not hr⟩))
    | ax => simp [Vtx.adj] at hw
  | od D e k z j r hD he =>
    right
    refine ⟨by simp [Vtx.adj], twoSide D e k (!r),
      insert (Vtx.pt e false)
        (((zoneNbrs z) ×ˢ (univ : Finset (Fin 5))).image
          (fun x => Vtx.ax D e k x.1 x.2 r hD he)), ?_, twoSide_cond, fun w hw => ?_⟩
    · have h1 := card_insert_le (Vtx.pt e false : Vtx s M h)
        (((zoneNbrs z) ×ˢ (univ : Finset (Fin 5))).image
          (fun x => (Vtx.ax D e k x.1 x.2 r hD he : Vtx s M h)))
      have h2 := card_image_le (s := (zoneNbrs z) ×ˢ (univ : Finset (Fin 5)))
        (f := fun x => (Vtx.ax D e k x.1 x.2 r hD he : Vtx s M h))
      rw [card_product, card_zoneNbrs, card_univ, Fintype.card_fin] at h2
      omega
    rw [graph_adj] at hw
    cases w with
    | ctr => exact Or.inl rfl
    | pt i' b =>
      simp only [Vtx.adj] at hw
      subst hw
      exact Or.inr (Or.inr (Or.inr ⟨.pt i' false, mem_insert_self _ _,
        by cases b <;> simp [flip]⟩))
    | one => simp [Vtx.adj] at hw
    | sp D' e' k' r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, hr⟩ := hw
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, bool_eq_not hr⟩))
    | od D' e' k' z' j' r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, hr, -⟩ := hw
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, bool_eq_not hr⟩))
    | ax D' e' k' zp m r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, hz, rfl⟩ := hw
      refine Or.inr (Or.inr (Or.inr ⟨Vtx.ax D e k zp m r hD he, mem_insert_of_mem
        (mem_image.2 ⟨(zp, m), mem_product.2 ⟨?_, mem_univ m⟩, rfl⟩), Or.inl rfl⟩))
      simp only [zoneNbrs, mem_filter, mem_univ, true_and]
      exact hz
  | ax D e k zp m r hD he =>
    right
    refine ⟨by simp [Vtx.adj], twoSide D e k r, D.image (fun i => Vtx.pt i false),
      lt_of_le_of_lt card_image_le (by omega), twoSide_cond, fun w hw => ?_⟩
    rw [graph_adj] at hw
    cases w with
    | ctr => exact Or.inl rfl
    | pt i' b =>
      simp only [Vtx.adj] at hw
      exact Or.inr (Or.inr (Or.inr (pt_mem hw b)))
    | one => simp [Vtx.adj] at hw
    | sp => simp [Vtx.adj] at hw
    | od D' e' k' z j r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hw
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    | ax D' e' k' zp' m' r' hD' he' =>
      simp only [Vtx.adj] at hw
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hr⟩ := hw
      have := bool_eq_not hr
      subst this
      exact Or.inr (Or.inl rfl)

/-- 第 2 节的配对数据。 -/
def pairing (hs : 47 ≤ s) : Pairing (graph s M h) s where
  τ := flip
  τ_τ := flip_flip
  τ_adj := flip_adj
  p := .ctr
  τ_eq_self := flip_eq_self
  local_cond := local_cond hs

/-- s ≥ 47 时，用 2s+1 色 Alice 必胜。 -/
theorem aliceWinsGame_graph (hs : 47 ≤ s) : AliceWinsGame (graph s M h) (2 * s + 1) :=
  (pairing hs).aliceWinsGame

/-- 第 2 节：s = 50 时用 101 色 Alice 必胜（对任意 M, h）。 -/
theorem aliceWins_101 (M h : ℕ) : AliceWinsGame (graph 50 M h) 101 :=
  aliceWinsGame_graph (by norm_num)

end GameColor.Sec2

/-- 第 2 节（总装用）：反例的图 graph 50 100000 1000 上用 101 色 Alice 必胜。 -/
theorem GameColor.alice_wins_101 : GameColor.AliceWinsGame (GameColor.graph 50 100000 1000) 101 :=
  GameColor.Sec2.aliceWins_101 100000 1000
