module

public import Scholz.S2_4.Sec6Chain

@[expose] public section

/-!
# 第 4–8 节链上路径基础设施：`Sec4PathA`

为 `Scholz/S2_4/Sec4Path.lean` 构造 `PathData` 提供全部链上路径与压缩图子路径引理：
* `SkelStep`、`IsSkelChain`、`SkelWalks v u`（从 `v` 下降到 `u` 的有限骨架子路径集合），
  以及 `Skel u = SkelWalks u 0`；
* `stitch`（拼接）、`takeTo`/`dropTo`（定点切分）、`passGEdge`（按边统计经过的普通门）及其可加性；
* `OnLFull k₀` 的骨架刻画：`IsTop` 必在 `OnLFull k₀` 上，非 `OnLFull k₀` 的非内部点必属 `Special` 且非 `IsTop`，
  以及 `OnLFull k₀ u ↔ ∃ w ∈ SkelWalks N u, passNonOrdF w ⊆ Iset k₀`；
* `Lpath_far` 层界穿越引理：相距超过坏层总宽度的两 `𝓛`-节点间存在 `𝓛`-子路径；
* 沿 `bigSkel` 与外出段（全为特殊步）的 `specHVec` 在 `relSpace` 中的分解；
* 骨架路径到 `𝓛`-子路径与外出段的典范交替分解 `decompDown` 及其与拼接的互逆性。
-/

namespace Scholz

open Finset Chain

namespace Setting

variable (P : Setting)

/-! ## 一、骨架步、骨架子路径与 `SkelWalks` -/

open Classical in
/-- 压缩图中的单步下降边 `a → b`。 -/
def SkelStep (a b : ℕ) : Prop :=
  0 < a ∧ a ≤ P.C.N ∧
  if P.IsTop a then b = P.C.sp (P.segOf a)
  else b = P.C.bp a ∨ b = P.C.sp a

lemma SkelStep_lt {a b : ℕ} (h : P.SkelStep a b) : b < a := by
  obtain ⟨ha0, haN, hstep⟩ := h
  split_ifs at hstep with ht
  · rw [hstep]; exact P.segOf_lt ht
  · rcases hstep with rfl | rfl
    · exact P.C.bp_lt a ha0 haN
    · exact P.C.sp_lt ha0 haN

lemma SkelStep_not_inner {a b : ℕ} (h : P.SkelStep a b) (hIa : ¬ P.Inner a) : ¬ P.Inner b := by
  obtain ⟨ha0, haN, hstep⟩ := h
  split_ifs at hstep with ht
  · rw [hstep]; exact P.not_inner_sp (P.segOf_spec ht).1
  · rcases hstep with rfl | rfl
    · exact (P.not_inner_parents ha0 haN hIa ht).1
    · exact (P.not_inner_parents ha0 haN hIa ht).2

/-- 节点列表构成一条合法的压缩图下降链。 -/
def IsSkelChain : List ℕ → Prop
  | a :: b :: t => P.SkelStep a b ∧ IsSkelChain (b :: t)
  | _ => True

lemma IsSkelChain_cons_iff {a b : ℕ} {t : List ℕ} :
    P.IsSkelChain (a :: b :: t) ↔ P.SkelStep a b ∧ P.IsSkelChain (b :: t) := Iff.rfl

lemma IsSkelChain_tail {a : ℕ} {t : List ℕ} (h : P.IsSkelChain (a :: t)) : P.IsSkelChain t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

lemma IsSkelChain_pairwise_gt : ∀ w, P.IsSkelChain w → w.Pairwise (· > ·) := by
  intro w
  induction w with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
    intro h
    cases t with
    | nil => simp
    | cons b t' =>
      have hpw := ih h.2
      have hba : b < a := P.SkelStep_lt h.1
      rw [List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hba
      · exact lt_trans ((List.pairwise_cons.mp hpw).1 x hx') hba

lemma IsSkelChain_nodup {w : List ℕ} (h : P.IsSkelChain w) : w.Nodup :=
  (P.IsSkelChain_pairwise_gt w h).imp (fun h => ne_of_gt h)

lemma IsSkelChain_head_ge {w : List ℕ} {v : ℕ} (hc : P.IsSkelChain w) (hh : w.head? = some v) :
    ∀ x ∈ w, x ≤ v := by
  cases w with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp (P.IsSkelChain_pairwise_gt _ hc)).1 x hx')

lemma IsSkelChain_last_le {w : List ℕ} {u : ℕ} (hc : P.IsSkelChain w) (hl : w.getLast? = some u) :
    ∀ x ∈ w, u ≤ x := by
  induction w with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl; intro x hx; rw [List.mem_singleton.mp hx]
    | cons b t' =>
      have hl' : (b :: t').getLast? = some u := by simpa using hl
      have hrec := ih hc.2 hl'
      have hba := P.SkelStep_lt hc.1
      have hub : u ≤ b := hrec b List.mem_cons_self
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hrec x hx'

lemma IsSkelChain_not_inner {w : List ℕ} {v : ℕ} (hc : P.IsSkelChain w) (hh : w.head? = some v)
    (hI : ¬ P.Inner v) : ∀ x ∈ w, ¬ P.Inner x := by
  induction w generalizing v with
  | nil => simp at hh
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hI
    · cases t with
      | nil => simp at hx'
      | cons b t' =>
        exact ih hc.2 rfl (P.SkelStep_not_inner hc.1 hI) x hx'

lemma IsSkelChain_le_N {w : List ℕ} {v : ℕ} (hc : P.IsSkelChain w) (hh : w.head? = some v)
    (hvN : v ≤ P.C.N) : ∀ x ∈ w, x ≤ P.C.N :=
  fun x hx => le_trans (P.IsSkelChain_head_ge hc hh x hx) hvN

open Classical in
/-- 从 `v` 下降到 `u` 的全部合法骨架子路径构成的有限集。 -/
noncomputable def SkelWalks (v u : ℕ) : Finset (List ℕ) :=
  if hvu : v = u then {[u]}
  else if hlt : u < v then
    if ht : P.IsTop v then
      have : P.C.sp (P.segOf v) < v := P.segOf_lt ht
      (SkelWalks (P.C.sp (P.segOf v)) u).image (List.cons v)
    else if hN : v ≤ P.C.N then
      have : P.C.bp v < v := P.C.bp_lt v (by omega) hN
      have : P.C.sp v < v := P.C.sp_lt (by omega) hN
      (SkelWalks (P.C.bp v) u ∪ SkelWalks (P.C.sp v) u).image (List.cons v)
    else ∅
  else ∅
termination_by v

lemma SkelWalks_self (u : ℕ) : P.SkelWalks u u = {[u]} := by
  rw [SkelWalks]; simp

lemma SkelWalks_top {v u : ℕ} (hlt : u < v) (ht : P.IsTop v) :
    P.SkelWalks v u = (P.SkelWalks (P.C.sp (P.segOf v)) u).image (List.cons v) := by
  have hne : v ≠ u := by omega
  rw [SkelWalks]; simp [hne, hlt, ht]

lemma SkelWalks_norm {v u : ℕ} (hlt : u < v) (ht : ¬ P.IsTop v) (hN : v ≤ P.C.N) :
    P.SkelWalks v u = (P.SkelWalks (P.C.bp v) u ∪ P.SkelWalks (P.C.sp v) u).image (List.cons v) := by
  have hne : v ≠ u := by omega
  rw [SkelWalks]; simp [hne, hlt, ht, hN]

lemma mem_SkelWalks_iff {v u : ℕ} (hvN : v ≤ P.C.N) {w : List ℕ} :
    w ∈ P.SkelWalks v u ↔ w.head? = some v ∧ w.getLast? = some u ∧ P.IsSkelChain w := by
  classical
  induction v using Nat.strong_induction_on generalizing w with
  | _ v ih =>
    by_cases hvu : v = u
    · subst hvu
      rw [P.SkelWalks_self, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, rfl, trivial⟩
      · rintro ⟨hh, hl, hc⟩
        cases w with
        | nil => simp at hh
        | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          cases t with
          | nil => rfl
          | cons b t' =>
            have hba := P.SkelStep_lt hc.1
            have hlast : (b :: t').getLast? = some a := by simpa using hl
            have hle := P.IsSkelChain_last_le hc.2 hlast b List.mem_cons_self
            omega
    · by_cases hlt : u < v
      · have hv0 : 0 < v := by omega
        by_cases ht : P.IsTop v
        · rw [P.SkelWalks_top hlt ht, Finset.mem_image]
          have hlt' := P.segOf_lt ht
          constructor
          · rintro ⟨q, hq, rfl⟩
            obtain ⟨hhq, hlq, hcq⟩ := (ih _ hlt' (by omega)).mp hq
            cases q with
            | nil => simp at hhq
            | cons b t' =>
              simp only [List.head?_cons, Option.some.injEq] at hhq
              subst hhq
              refine ⟨rfl, by simpa using hlq, ⟨⟨hv0, hvN, by simp [ht]⟩, hcq⟩⟩
          · rintro ⟨hh, hl, hc⟩
            cases w with
            | nil => simp at hh
            | cons a t =>
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              cases t with
              | nil => simp at hl; omega
              | cons b t' =>
                have hb : b = P.C.sp (P.segOf a) := by
                  have hst := hc.1.2.2; simp [ht] at hst; exact hst
                subst hb
                refine ⟨_, (ih _ hlt' (by omega)).mpr ⟨rfl, by simpa using hl, hc.2⟩, rfl⟩
        · rw [P.SkelWalks_norm hlt ht hvN, Finset.mem_image]
          have hbp := P.C.bp_lt v hv0 hvN
          have hsp := P.C.sp_lt hv0 hvN
          constructor
          · rintro ⟨q, hq, rfl⟩
            rcases Finset.mem_union.mp hq with hq | hq
            · obtain ⟨hhq, hlq, hcq⟩ := (ih _ hbp (by omega)).mp hq
              cases q with
              | nil => simp at hhq
              | cons b t' =>
                simp only [List.head?_cons, Option.some.injEq] at hhq
                subst hhq
                refine ⟨rfl, by simpa using hlq, ⟨⟨hv0, hvN, by simp [ht]⟩, hcq⟩⟩
            · obtain ⟨hhq, hlq, hcq⟩ := (ih _ hsp (by omega)).mp hq
              cases q with
              | nil => simp at hhq
              | cons b t' =>
                simp only [List.head?_cons, Option.some.injEq] at hhq
                subst hhq
                refine ⟨rfl, by simpa using hlq, ⟨⟨hv0, hvN, by simp [ht]⟩, hcq⟩⟩
          · rintro ⟨hh, hl, hc⟩
            cases w with
            | nil => simp at hh
            | cons a t =>
              simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              cases t with
              | nil => simp at hl; omega
              | cons b t' =>
                have hst := hc.1.2.2; simp [ht] at hst
                rcases hst with rfl | rfl
                · exact ⟨_, Finset.mem_union_left _
                    ((ih _ hbp (by omega)).mpr ⟨rfl, by simpa using hl, hc.2⟩), rfl⟩
                · exact ⟨_, Finset.mem_union_right _
                    ((ih _ hsp (by omega)).mpr ⟨rfl, by simpa using hl, hc.2⟩), rfl⟩
      · have hem : P.SkelWalks v u = ∅ := by rw [SkelWalks]; simp [hvu, hlt]
        rw [hem]; simp only [Finset.notMem_empty, false_iff]
        rintro ⟨hh, hl, hc⟩
        have hmem : u ∈ w := List.mem_of_getLast? hl
        have hle := P.IsSkelChain_head_ge hc hh u hmem
        omega

lemma Skel_eq_SkelWalks_zero {u : ℕ} (huN : u ≤ P.C.N) : P.Skel u = P.SkelWalks u 0 := by
  classical
  revert huN
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    by_cases h0 : u = 0
    · subst h0; rw [P.Skel_zero, P.SkelWalks_self]
    · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
      by_cases ht : P.IsTop u
      · have hlt := P.segOf_lt ht
        rw [P.Skel_top h0 ht, P.SkelWalks_top hu0 ht, ih _ hlt (by omega)]
      · have hbp := P.C.bp_lt u hu0 huN
        have hsp := P.C.sp_lt hu0 huN
        rw [P.Skel_norm h0 ht huN, P.SkelWalks_norm hu0 ht huN,
          ih _ hbp (by omega), ih _ hsp (by omega)]

lemma SkelWalks_le {v u : ℕ} (hvN : v ≤ P.C.N) {w : List ℕ} (hw : w ∈ P.SkelWalks v u) : u ≤ v := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff hvN).mp hw
  exact P.IsSkelChain_head_ge hc hh u (List.mem_of_getLast? hl)

/-! ## 二、子路径拼接 `stitch`、切分 `takeTo`/`dropTo` 与各统计量的可加性 -/

/-- 在公共端点处拼接两条子路径。 -/
def stitch (w₁ w₂ : List ℕ) : List ℕ := w₁ ++ w₂.tail

lemma stitch_cons_cons (a b : ℕ) (t w₂ : List ℕ) :
    stitch (a :: b :: t) w₂ = a :: stitch (b :: t) w₂ := rfl

lemma stitch_singleton (a : ℕ) {w₂ : List ℕ} (hh : w₂.head? = some a) :
    stitch [a] w₂ = w₂ := by
  cases w₂ with
  | nil => simp at hh
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh; rfl

lemma stitch_head? {w₁ w₂ : List ℕ} {v : ℕ} (hh : w₁.head? = some v) :
    (stitch w₁ w₂).head? = some v := by
  cases w₁ with
  | nil => simp at hh
  | cons a t => simpa [stitch] using hh

lemma stitch_getLast? {w₁ w₂ : List ℕ} {z u : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) (hl₂ : w₂.getLast? = some u) :
    (stitch w₁ w₂).getLast? = some u := by
  cases w₂ with
  | nil => simp at hh₂
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hh₂
    subst hh₂
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₂
      subst hl₂; simpa [stitch] using hl₁
    | cons c t' =>
      have hne : c :: t' ≠ [] := List.cons_ne_nil _ _
      simp only [stitch, List.tail_cons, List.getLast?_append_of_ne_nil _ hne]
      simpa using hl₂

lemma IsSkelChain_stitch {w₁ w₂ : List ℕ} {z : ℕ}
    (hc₁ : P.IsSkelChain w₁) (hc₂ : P.IsSkelChain w₂)
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    P.IsSkelChain (stitch w₁ w₂) := by
  induction w₁ with
  | nil => simp at hl₁
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁; rwa [stitch_singleton _ hh₂]
    | cons b t' =>
      have hrec := ih hc₁.2 (by simpa using hl₁)
      have hh_st : (stitch (b :: t') w₂).head? = some b := stitch_head? rfl
      cases hs : stitch (b :: t') w₂ with
      | nil => rw [hs] at hh_st; simp at hh_st
      | cons b' r =>
        rw [hs] at hh_st hrec
        simp only [List.head?_cons, Option.some.injEq] at hh_st
        subst hh_st
        rw [stitch_cons_cons, hs]
        exact ⟨hc₁.1, hrec⟩

lemma stitch_mem_SkelWalks {v z u : ℕ} (hvN : v ≤ P.C.N) {w₁ w₂ : List ℕ}
    (hw₁ : w₁ ∈ P.SkelWalks v z) (hw₂ : w₂ ∈ P.SkelWalks z u) :
    stitch w₁ w₂ ∈ P.SkelWalks v u := by
  have hzN : z ≤ P.C.N := le_trans (P.SkelWalks_le hvN hw₁) hvN
  obtain ⟨hh₁, hl₁, hc₁⟩ := (P.mem_SkelWalks_iff hvN).mp hw₁
  obtain ⟨hh₂, hl₂, hc₂⟩ := (P.mem_SkelWalks_iff hzN).mp hw₂
  exact (P.mem_SkelWalks_iff hvN).mpr
    ⟨stitch_head? hh₁, stitch_getLast? hl₁ hh₂ hl₂, P.IsSkelChain_stitch hc₁ hc₂ hl₁ hh₂⟩

lemma stitch_dropLast {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    (stitch w₁ w₂).dropLast = w₁.dropLast ++ w₂.dropLast := by
  induction w₁ with
  | nil => simp at hl₁
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁; rw [stitch_singleton _ hh₂]; simp
    | cons b t' =>
      have hrec := ih (by simpa using hl₁)
      have hne : stitch (b :: t') w₂ ≠ [] := by simp [stitch]
      rw [stitch_cons_cons, List.dropLast_cons_of_ne_nil hne, hrec]
      simp

lemma mem_stitch_iff {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) (x : ℕ) :
    x ∈ stitch w₁ w₂ ↔ x ∈ w₁ ∨ x ∈ w₂ := by
  cases w₂ with
  | nil => simp at hh₂
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hh₂
    subst hh₂
    simp only [stitch, List.tail_cons, List.mem_append, List.mem_cons]
    have hz : b ∈ w₁ := List.mem_of_getLast? hl₁
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl hz
      · exact Or.inr h

/-- 切分出从开头到首次出现 `z` 为止的前缀。 -/
def takeTo (z : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => if a = z then [a] else a :: takeTo z t

/-- 切分出从首次出现 `z` 开始的后缀。 -/
def dropTo (z : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: t => if a = z then a :: t else dropTo z t

lemma takeTo_head? {z : ℕ} {w : List ℕ} (hw : w ≠ []) :
    (takeTo z w).head? = w.head? := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a t => simp only [takeTo]; split_ifs <;> rfl

lemma takeTo_getLast? {z : ℕ} : ∀ {w : List ℕ}, z ∈ w → (takeTo z w).getLast? = some z := by
  intro w
  induction w with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    simp only [takeTo]
    by_cases haz : a = z
    · subst haz; simp
    · rw [if_neg haz]
      have hzt : z ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm haz)
      have hne : takeTo z t ≠ [] := by
        intro he; have := ih hzt; rw [he] at this; simp at this
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih hzt

lemma dropTo_head? {z : ℕ} : ∀ {w : List ℕ}, z ∈ w → (dropTo z w).head? = some z := by
  intro w
  induction w with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    simp only [dropTo]
    by_cases haz : a = z
    · subst haz; simp
    · rw [if_neg haz]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm haz))

lemma dropTo_getLast? {z : ℕ} : ∀ {w : List ℕ}, z ∈ w → (dropTo z w).getLast? = w.getLast? := by
  intro w
  induction w with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    simp only [dropTo]
    by_cases haz : a = z
    · rw [if_pos haz]
    · rw [if_neg haz]
      have hzt : z ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm haz)
      have hne : t ≠ [] := List.ne_nil_of_mem hzt
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih hzt

lemma stitch_takeTo_dropTo {z : ℕ} : ∀ {w : List ℕ}, z ∈ w → stitch (takeTo z w) (dropTo z w) = w := by
  intro w
  induction w with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    simp only [takeTo, dropTo]
    by_cases haz : a = z
    · rw [if_pos haz, if_pos haz]; simp [stitch]
    · rw [if_neg haz, if_neg haz]
      have hzt : z ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm haz)
      simp only [stitch, List.cons_append]
      congr 1
      exact ih hzt

lemma IsSkelChain_takeTo {z : ℕ} : ∀ {w : List ℕ}, P.IsSkelChain w → z ∈ w →
    P.IsSkelChain (takeTo z w) := by
  intro w
  induction w with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hc h
    simp only [takeTo]
    by_cases haz : a = z
    · rw [if_pos haz]; trivial
    · rw [if_neg haz]
      have hzt : z ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm haz)
      cases t with
      | nil => simp at hzt
      | cons b t' =>
        have hrec := ih hc.2 hzt
        have hh : (takeTo z (b :: t')).head? = some b := takeTo_head? (List.cons_ne_nil _ _)
        cases htk : takeTo z (b :: t') with
        | nil => rw [htk] at hh; simp at hh
        | cons b' r =>
          rw [htk] at hh hrec
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact ⟨hc.1, hrec⟩

lemma IsSkelChain_dropTo {z : ℕ} : ∀ {w : List ℕ}, P.IsSkelChain w → z ∈ w →
    P.IsSkelChain (dropTo z w) := by
  intro w
  induction w with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hc h
    simp only [dropTo]
    by_cases haz : a = z
    · rw [if_pos haz]; exact hc
    · rw [if_neg haz]
      exact ih (P.IsSkelChain_tail hc) ((List.mem_cons.mp h).resolve_left (Ne.symm haz))

lemma split_SkelWalks {v u z : ℕ} (hvN : v ≤ P.C.N) {w : List ℕ}
    (hw : w ∈ P.SkelWalks v u) (hz : z ∈ w) :
    takeTo z w ∈ P.SkelWalks v z ∧ dropTo z w ∈ P.SkelWalks z u ∧
      stitch (takeTo z w) (dropTo z w) = w := by
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff hvN).mp hw
  have hne : w ≠ [] := List.ne_nil_of_mem hz
  have hzN : z ≤ P.C.N := P.IsSkelChain_le_N hc hh hvN z hz
  refine ⟨(P.mem_SkelWalks_iff hvN).mpr ⟨(takeTo_head? hne).trans hh, takeTo_getLast? hz,
      P.IsSkelChain_takeTo hc hz⟩,
    (P.mem_SkelWalks_iff hzN).mpr ⟨dropTo_head? hz, (dropTo_getLast? hz).trans hl,
      P.IsSkelChain_dropTo hc hz⟩,
    stitch_takeTo_dropTo hz⟩

open Classical in
/-- 按边统计子路径经过的普通门（排除末节点）。 -/
noncomputable def passGEdge (w : List ℕ) : Finset ℕ :=
  P.OrdGates.filter (fun g => P.topOf g ∈ w.dropLast)

lemma passGEdge_eq_passG_of_last_zero {w : List ℕ} (hl : w.getLast? = some 0) :
    P.passGEdge w = P.passG w := by
  classical
  ext g
  simp only [passGEdge, passG, Finset.mem_filter]
  refine ⟨fun ⟨hg, hm⟩ => ⟨hg, List.dropLast_subset _ hm⟩, fun ⟨hg, hm⟩ => ⟨hg, ?_⟩⟩
  have hg' := (P.mem_OrdGates).mp hg
  have hpos : 0 < P.topOf g := by have := P.sp_lt_g hg'; have := P.top_ge hg'; omega
  have hne : w ≠ [] := List.ne_nil_of_mem hm
  have hsplit : w = w.dropLast ++ [0] := by
    have h1 := List.dropLast_append_getLast hne
    have h2 : w.getLast hne = 0 := by
      rw [List.getLast?_eq_some_getLast hne] at hl
      exact Option.some.inj hl
    rw [h2] at h1; exact h1.symm
  rw [hsplit, List.mem_append, List.mem_singleton] at hm
  exact hm.resolve_right (by omega)

lemma passGEdge_stitch {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    P.passGEdge (stitch w₁ w₂) = P.passGEdge w₁ ∪ P.passGEdge w₂ := by
  classical
  ext g
  simp only [passGEdge, Finset.mem_filter, Finset.mem_union,
    stitch_dropLast hl₁ hh₂, List.mem_append]
  tauto

lemma passGEdge_disjoint_of_chain {w₁ w₂ : List ℕ} {z : ℕ}
    (hc₁ : P.IsSkelChain w₁) (hc₂ : P.IsSkelChain w₂)
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    Disjoint (P.passGEdge w₁) (P.passGEdge w₂) := by
  classical
  rw [Finset.disjoint_left]
  intro g h1 h2
  have hm1 : P.topOf g ∈ w₁.dropLast := (Finset.mem_filter.mp h1).2
  have hm2 : P.topOf g ∈ w₂.dropLast := (Finset.mem_filter.mp h2).2
  have hle2 : P.topOf g ≤ z := P.IsSkelChain_head_ge hc₂ hh₂ _ (List.dropLast_subset _ hm2)
  have hne1 : w₁ ≠ [] := by intro h; rw [h] at hl₁; simp at hl₁
  have hlast1 : w₁.getLast hne1 = z := by
    rw [List.getLast?_eq_some_getLast hne1] at hl₁; exact Option.some.inj hl₁
  have hgt1 : z < P.topOf g := by
    have hpw := P.IsSkelChain_pairwise_gt w₁ hc₁
    have hsp : w₁ = w₁.dropLast ++ [z] := by rw [← hlast1]; exact (List.dropLast_append_getLast hne1).symm
    rw [hsp, List.pairwise_append] at hpw
    exact hpw.2.2 _ hm1 z (List.mem_singleton_self z)
  omega

lemma passNonOrdF_stitch {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    P.passNonOrdF (stitch w₁ w₂) = P.passNonOrdF w₁ ∪ P.passNonOrdF w₂ := by
  classical
  induction w₁ with
  | nil => simp at hl₁
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁; rw [stitch_singleton _ hh₂]; simp [passNonOrdF]
    | cons b t' =>
      have hrec := ih (by simpa using hl₁)
      have hh_st : (stitch (b :: t') w₂).head? = some b := stitch_head? rfl
      cases hs : stitch (b :: t') w₂ with
      | nil => rw [hs] at hh_st; simp at hh_st
      | cons b' r =>
        rw [hs] at hh_st hrec
        simp only [List.head?_cons, Option.some.injEq] at hh_st
        subst hh_st
        rw [stitch_cons_cons, hs]
        simp only [passNonOrdF, hrec, Finset.union_assoc]

lemma dbl_stitch {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    P.dbl (stitch w₁ w₂) = P.dbl w₁ + P.dbl w₂ := by
  classical
  induction w₁ with
  | nil => simp at hl₁
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁; rw [stitch_singleton _ hh₂]; simp [dbl]
    | cons b t' =>
      have hrec := ih (by simpa using hl₁)
      have hh_st : (stitch (b :: t') w₂).head? = some b := stitch_head? rfl
      cases hs : stitch (b :: t') w₂ with
      | nil => rw [hs] at hh_st; simp at hh_st
      | cons b' r =>
        rw [hs] at hh_st hrec
        simp only [List.head?_cons, Option.some.injEq] at hh_st
        subst hh_st
        rw [stitch_cons_cons, hs]
        simp only [dbl, hrec, add_assoc]

lemma specH_stitch {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    P.specH (stitch w₁ w₂) = P.specH w₁ + P.specH w₂ := by
  classical
  induction w₁ with
  | nil => simp at hl₁
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁; rw [stitch_singleton _ hh₂]; simp [specH]
    | cons b t' =>
      have hrec := ih (by simpa using hl₁)
      have hh_st : (stitch (b :: t') w₂).head? = some b := stitch_head? rfl
      cases hs : stitch (b :: t') w₂ with
      | nil => rw [hs] at hh_st; simp at hh_st
      | cons b' r =>
        rw [hs] at hh_st hrec
        simp only [List.head?_cons, Option.some.injEq] at hh_st
        subst hh_st
        rw [stitch_cons_cons, hs]
        simp only [specH, hrec, add_assoc]

lemma passNonOrdF_sub_NonOrdF : ∀ w, P.passNonOrdF w ⊆ P.NonOrdF := by
  classical
  intro w
  induction w with
  | nil => simp [passNonOrdF]
  | cons a t ih =>
    cases t with
    | nil => simp [passNonOrdF]
    | cons b t' =>
      simp only [passNonOrdF]
      apply Finset.union_subset _ ih
      split_ifs with h
      · exact Finset.singleton_subset_iff.mpr h.2.1
      · exact Finset.empty_subset _

lemma passNonOrdF_mem_dropLast : ∀ w, ∀ g ∈ P.passNonOrdF w, g ∈ w.dropLast := by
  classical
  intro w
  induction w with
  | nil => intro g hg; simp [passNonOrdF] at hg
  | cons a t ih =>
    cases t with
    | nil => intro g hg; simp [passNonOrdF] at hg
    | cons b t' =>
      intro g hg
      simp only [passNonOrdF, Finset.mem_union] at hg
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons]
      rcases hg with h | h
      · split_ifs at h with hc
        · left; exact (Finset.mem_singleton.mp h)
        · simp at h
      · right; exact ih g h

lemma passNonOrdF_sp_mem : ∀ w, ∀ g ∈ P.passNonOrdF w, P.C.sp g ∈ w := by
  classical
  intro w
  induction w with
  | nil => intro g hg; simp [passNonOrdF] at hg
  | cons a t ih =>
    cases t with
    | nil => intro g hg; simp [passNonOrdF] at hg
    | cons b t' =>
      intro g hg
      simp only [passNonOrdF, Finset.mem_union] at hg
      rcases hg with h | h
      · split_ifs at h with hc
        · rw [Finset.mem_singleton.mp h, ← hc.2.2]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · simp at h
      · exact List.mem_cons_of_mem _ (ih g h)

lemma passNonOrdF_skips_between_chain : ∀ w, P.IsSkelChain w →
    ∀ g ∈ P.passNonOrdF w, ∀ x ∈ w, ¬ (P.C.sp g < x ∧ x < g) := by
  classical
  intro w
  induction w with
  | nil => intro _ g hg; simp [passNonOrdF] at hg
  | cons a t ih =>
    intro hc g hg x hx
    cases t with
    | nil => simp [passNonOrdF] at hg
    | cons b t' =>
      have hpw := P.IsSkelChain_pairwise_gt (a :: b :: t') hc
      simp only [passNonOrdF, Finset.mem_union] at hg
      rcases hg with h1 | h1
      · split_ifs at h1 with hc1
        · rw [Finset.mem_singleton.mp h1]
          rw [← hc1.2.2]
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · omega
            · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 x hx''
              omega
        · simp at h1
      · rcases List.mem_cons.mp hx with rfl | hx'
        · have hg_in : g ∈ b :: t' := List.dropLast_subset _ (P.passNonOrdF_mem_dropLast _ g h1)
          have hlt := (List.pairwise_cons.mp hpw).1 g hg_in
          omega
        · exact ih hc.2 g h1 x hx'

/-- 沿任意骨架子路径，若跨过普通段 `(sp g, topOf g]`（`wOf g > 22`）而未经过 `g`，则必取了跨越它的非普通 F 小槽。 -/
lemma jump_over_ord_walk {g : ℕ} (hg : P.OrdG g) (hw_big : 22 < P.wOf g) :
    ∀ w, P.IsSkelChain w → ∀ v u, w.head? = some v → w.getLast? = some u →
      ¬ P.Inner v → u ≤ P.C.sp g → P.topOf g ≤ v → g ∉ P.passGEdge w →
      ∃ x ∈ P.passNonOrdF w, P.topOf g < x ∧ P.C.sp x ≤ P.C.sp g := by
  classical
  intro w
  induction w with
  | nil => intro _ _ _ hh; simp at hh
  | cons a t ih =>
    intro hc v u hh hl hIv hu_le hv_ge hnotg
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      have := P.sp_lt_g hg; have := P.top_ge hg; omega
    | cons b t' =>
      have ha0 : 0 < a := hc.1.1
      have haN : a ≤ P.C.N := hc.1.2.1
      have hIb : ¬ P.Inner b := P.SkelStep_not_inner hc.1 hIv
      have ha_gt : P.topOf g < a := by
        rcases eq_or_lt_of_le hv_ge with rfl | hlt
        · exfalso
          apply hnotg
          refine Finset.mem_filter.mpr ⟨(P.mem_OrdGates).mpr hg, ?_⟩
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_cons_self
        · exact hlt
      have hnotg' : g ∉ P.passGEdge (b :: t') := fun hm => by
        apply hnotg
        obtain ⟨hgM, hmem⟩ := Finset.mem_filter.mp hm
        refine Finset.mem_filter.mpr ⟨hgM, ?_⟩
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        exact List.mem_cons_of_mem _ hmem
      have hl' : (b :: t').getLast? = some u := by simpa using hl
      by_cases hb_ge : P.topOf g ≤ b
      · obtain ⟨x, hx, h1, h2⟩ := ih hc.2 b u rfl hl' hIb hu_le hb_ge hnotg'
        refine ⟨x, ?_, h1, h2⟩
        simp only [passNonOrdF, Finset.mem_union]
        exact Or.inr hx
      · push Not at hb_ge
        have hb_le : b ≤ P.C.sp g := by
          by_contra hgt; push Not at hgt
          exact hIb ⟨g, hg, hgt, hb_ge⟩
        have hnotT : ¬ P.IsTop a := by
          intro ht
          obtain ⟨hg', htop'⟩ := P.segOf_spec ht
          have hb_eq : b = P.C.sp (P.segOf a) := by
            have := hc.1.2.2; simp [ht] at this; exact this
          have hgt_g : g < P.segOf a := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | hlt'
            · omega
            · have := P.seg_disjoint hg' hg hlt'
              have := P.top_ge hg'; have := P.sp_lt_g hg'; have := P.top_ge hg; have := P.sp_lt_g hg; omega
          have hdisj := P.seg_disjoint hg hg' hgt_g
          have := P.top_ge hg; have := P.sp_lt_g hg
          omega
        have hstep : b = P.C.bp a ∨ b = P.C.sp a := by
          have := hc.1.2.2; simp [hnotT] at this; exact this
        have hspan : P.wOf g ≤ P.C.h 10 a - P.C.h 10 b := by
          have h1 := P.w_eq_h hg
          have h2 := P.C.h_mono 10 ha_gt.le
          have h3 := P.C.h_mono 10 hb_le
          omega
        have hne_bp : b ≠ P.C.bp a := by
          intro hbp
          have := P.C.bp_layer_le 10 ha0 haN
          rw [← hbp] at this; omega
        have hb_sp : b = P.C.sp a := hstep.resolve_left hne_bp
        have hF : a ∈ P.C.Fset 10 := by
          rcases P.mem_F_or_B_or_G (by omega) haN with hF | hB | hG
          · exact hF
          · exfalso; have := P.C.B_sp_layer hB; rw [← hb_sp] at this; omega
          · exfalso; have := P.C.G_sp_layer hG; rw [← hb_sp] at this; omega
        have hNO := P.not_ord_of_F_not_top_not_inner hF hIv hnotT
        refine ⟨a, ?_, ha_gt, hb_sp ▸ hb_le⟩
        simp [passNonOrdF, hnotT, hNO, hb_sp]

/-! ## 三、`OnLFull k₀` 的骨架与结构刻画 -/

/-- `IsTop u` 的节点在 `bigSkel N` 上，从而属于 `OnLFull k₀`。 -/
lemma OnLFull_of_SkelStep {k₀ a b : ℕ} (hstep : P.SkelStep a b) (ha : P.OnLFull k₀ a)
    (hnotHigh : ¬ (¬ P.IsTop a ∧ a ∈ P.NonOrdF \ P.Iset k₀ ∧ b = P.C.sp a)) :
    P.OnLFull k₀ b := by
  obtain ⟨ha0, haN, hs⟩ := hstep
  split_ifs at hs with ht
  · subst hs
    obtain ⟨hg, htop⟩ := P.segOf_spec ht
    have hnotNO : P.segOf a ∉ P.NonOrdF \ P.Iset k₀ := fun h =>
      ((P.mem_NonOrdF).mp (Finset.mem_sdiff.mp h).1).2 hg
    have hg0 : 0 < P.segOf a := (P.Cl_pos (P.OrdG_Cl hg)).1
    have hgN : P.segOf a ≤ P.C.N := (P.Cl_pos (P.OrdG_Cl hg)).2
    rcases P.OrdG_eps hg with he | he
    · have ha_eq : a = P.segOf a + 1 := by unfold topOf at htop; rw [if_neg (by omega)] at htop; exact htop.symm
      have hbp : P.C.bp a = P.segOf a := by conv_lhs => rw [ha_eq]; exact (P.top_par hg).1
      have hgL : P.OnLFull k₀ (P.segOf a) := hbp ▸ OnLFull.bp ha0 haN ha
      exact OnLFull.sp hg0 hgN hgL hnotNO
    · have ha_eq : a = P.segOf a := by unfold topOf at htop; rw [if_pos he] at htop; exact htop.symm
      exact OnLFull.sp hg0 hgN (ha_eq ▸ ha) hnotNO
  · rcases hs with rfl | rfl
    · exact OnLFull.bp ha0 haN ha
    · have hnotNO : a ∉ P.NonOrdF \ P.Iset k₀ := fun h => hnotHigh ⟨ht, h, rfl⟩
      exact OnLFull.sp ha0 haN ha hnotNO

lemma OnLFull_along_walk {k₀ v u : ℕ} (hvN : v ≤ P.C.N) {w : List ℕ}
    (hw : w ∈ P.SkelWalks v u) (hLv : P.OnLFull k₀ v) (hsub : P.passNonOrdF w ⊆ P.Iset k₀) :
    ∀ x ∈ w, P.OnLFull k₀ x := by
  classical
  obtain ⟨hh, -, hc⟩ := (P.mem_SkelWalks_iff hvN).mp hw
  clear hw
  induction w generalizing v with
  | nil => simp at hh
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hLv
    · cases t with
      | nil => simp at hx'
      | cons b t' =>
        simp only [passNonOrdF] at hsub
        have h1 : (if ¬ P.IsTop a ∧ a ∈ P.NonOrdF ∧ b = P.C.sp a then ({a} : Finset ℕ) else ∅) ⊆ P.Iset k₀ :=
          Finset.subset_union_left.trans hsub
        have h2 : P.passNonOrdF (b :: t') ⊆ P.Iset k₀ := Finset.subset_union_right.trans hsub
        have hnotH : ¬ (¬ P.IsTop a ∧ a ∈ P.NonOrdF \ P.Iset k₀ ∧ b = P.C.sp a) := by
          rintro ⟨hnt, hno, hsp⟩
          obtain ⟨hno1, hno2⟩ := Finset.mem_sdiff.mp hno
          rw [if_pos ⟨hnt, hno1, hsp⟩] at h1
          exact hno2 (h1 (Finset.mem_singleton_self a))
        have hLb := P.OnLFull_of_SkelStep hc.1 hLv hnotH
        exact ih (le_trans (P.SkelStep_lt hc.1).le hvN) hLb h2 rfl hc.2 x hx'

lemma IsTop_OnLFull {k₀ u : ℕ} (ht : P.IsTop u) : P.OnLFull k₀ u := by
  obtain ⟨g, hg, rfl⟩ := ht
  have hpass := P.bigSkel_passes_all_OrdGates g ((P.mem_OrdGates).mpr hg)
  have hmem : P.topOf g ∈ P.bigSkel P.C.N := (Finset.mem_filter.mp hpass).2
  have hsk := P.bigSkel_mem_Skel P.C.N le_rfl P.not_inner_N
  rw [P.Skel_eq_SkelWalks_zero le_rfl] at hsk
  have hno := P.bigSkel_passNonOrdF P.C.N le_rfl P.not_inner_N
  exact P.OnLFull_along_walk le_rfl hsk OnLFull.top (hno ▸ Finset.empty_subset _) _ hmem

/-- 关键结构定理：非内部且不在 `OnLFull k₀` 上的节点必属 `Special` 且非 `IsTop`。 -/
lemma not_OnLFull_mem_Special {k₀ u : ℕ} (huN : u ≤ P.C.N) (hI : ¬ P.Inner u)
    (hnotL : ¬ P.OnLFull k₀ u) : u ∈ P.Special ∧ ¬ P.IsTop u := by
  have hnt : ¬ P.IsTop u := fun ht => hnotL (P.IsTop_OnLFull ht)
  refine ⟨?_, hnt⟩
  have hu0 : 0 < u := by
    by_contra h0
    have heq : u = 0 := by omega
    rw [heq] at hnotL
    exact hnotL (P.mem_BigWalk_OnLFull P.zero_mem_BigWalk)
  by_contra hns
  obtain ⟨hG, -⟩ := P.nonSpec_step hu0 huN hI hnt hns
  have hnNBG : u ∉ P.NonBigG := fun h => hns (Finset.mem_union_right _ h)
  have huBW : u ∈ P.BigWalk := by
    by_contra hnb
    exact hnNBG (Finset.mem_sdiff.mpr ⟨hG, hnb⟩)
  exact hnotL (P.mem_BigWalk_OnLFull huBW)

/-- 普通段内部点或段顶的父必 `≥ sp g`。 -/
lemma seg_parents_ge_sp {g x : ℕ} (hg : P.OrdG g) (h1 : P.C.sp g < x) (h2 : x ≤ P.topOf g) :
    P.C.sp g ≤ P.C.bp x ∧ P.C.sp g ≤ P.C.sp x := by
  have hc := P.OrdG_Cl hg
  have hje := P.Cl_j_eq hc
  have hspan := P.Cl_span hc
  have htg := P.top_ge hg
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · obtain ⟨hbT, hT1, hT2⟩ := P.top_par hg
    rcases P.OrdG_eps hg with he | he
    · unfold topOf; rw [if_neg (by omega)]
      rw [hbT, hT1 he]; omega
    · unfold topOf; rw [if_pos he]
      rw [P.Cl_bp hc]; omega
  · by_cases hxg : x = g
    · subst hxg; rw [P.Cl_bp hc]; omega
    · have hltg : x < g := by omega
      by_cases hx1 : x = P.C.sp g + 1
      · subst hx1
        obtain ⟨hb, hs⟩ := P.OrdG_ent hg
        rw [hb, hs]; omega
      · set m := x - P.C.sp g
        have hm2 : 2 ≤ m := by omega
        have hmle : m ≤ P.C.h 10 g - P.C.h 10 (P.C.sp g) := by omega
        have hxe : x = P.C.sp g + m := by omega
        rw [hxe]
        obtain ⟨hb, hs⟩ := P.Cl_double hc hm2 hmle
        rw [hb, hs]; omega

/-- `OnLFull k₀` 与压缩图 `𝓛`-子路径可达性等价（对非内部点）。 -/
lemma exists_Lwalk_of_OnLFull {k₀ u : ℕ} (hL : P.OnLFull k₀ u) (hI : ¬ P.Inner u) :
    ∃ w ∈ P.SkelWalks P.C.N u, P.passNonOrdF w ⊆ P.Iset k₀ := by
  classical
  let Good : ℕ → Prop := fun x =>
    (∃ w ∈ P.SkelWalks P.C.N x, P.passNonOrdF w ⊆ P.Iset k₀) ∨
    (∃ g, P.OrdG g ∧ P.C.sp g < x ∧ x < P.topOf g ∧
      ∃ w ∈ P.SkelWalks P.C.N (P.topOf g), P.passNonOrdF w ⊆ P.Iset k₀)
  have hGood : ∀ x, P.OnLFull k₀ x → Good x := by
    intro x hx
    induction hx with
    | top =>
      left; exact ⟨[P.C.N], by rw [P.SkelWalks_self]; exact Finset.mem_singleton_self _, by simp [passNonOrdF]⟩
    | @bp x hx0 hxN hxL ih =>
      have hbp_lt := P.C.bp_lt x hx0 hxN
      rcases ih with ⟨w, hw, hsub⟩ | ⟨g, hg, h1, h2, w, hw, hsub⟩
      · by_cases ht : P.IsTop x
        · have ht' : P.IsTop x := ht
          obtain ⟨g, hg, htop⟩ := ht
          have hseg : P.segOf x = g := by rw [← htop]; exact P.segOf_top hg
          have hge := (P.seg_parents_ge_sp hg (by have := P.sp_lt_g hg; have := P.top_ge hg; omega)
            (le_of_eq htop.symm)).1
          rcases eq_or_lt_of_le hge with heq | hlt
          · left
            have hstep : [x, P.C.bp x] ∈ P.SkelWalks x (P.C.bp x) := by
              rw [P.mem_SkelWalks_iff hxN]
              refine ⟨rfl, rfl, ⟨⟨hx0, hxN, ?_⟩, trivial⟩⟩
              simp [ht', hseg, ← heq]
            refine ⟨stitch w [x, P.C.bp x], P.stitch_mem_SkelWalks le_rfl hw hstep, ?_⟩
            obtain ⟨-, hlw, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw
            rw [P.passNonOrdF_stitch hlw rfl]
            exact Finset.union_subset hsub (by simp [passNonOrdF, ht'])
          · right
            exact ⟨g, hg, hlt, by omega, w, htop ▸ hw, hsub⟩
        · left
          have hstep : [x, P.C.bp x] ∈ P.SkelWalks x (P.C.bp x) := by
            rw [P.mem_SkelWalks_iff hxN]
            refine ⟨rfl, rfl, ⟨⟨hx0, hxN, by simp [ht]⟩, trivial⟩⟩
          refine ⟨stitch w [x, P.C.bp x], P.stitch_mem_SkelWalks le_rfl hw hstep, ?_⟩
          obtain ⟨-, hlw, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw
          rw [P.passNonOrdF_stitch hlw rfl]
          apply Finset.union_subset hsub
          simp only [passNonOrdF, Finset.union_empty]
          split_ifs with hc
          · exfalso; exact P.Fset_bp_ne_sp ((P.mem_NonOrdF).mp hc.2.1).1 hc.2.2
          · exact Finset.empty_subset _
      · have hge := (P.seg_parents_ge_sp hg h1 h2.le).1
        rcases eq_or_lt_of_le hge with heq | hlt
        · left
          have ht : P.IsTop (P.topOf g) := ⟨g, hg, rfl⟩
          have hstep : [P.topOf g, P.C.bp x] ∈ P.SkelWalks (P.topOf g) (P.C.bp x) := by
            rw [P.mem_SkelWalks_iff (P.top_le_N hg)]
            have ht0 : 0 < P.topOf g := by have := P.sp_lt_g hg; have := P.top_ge hg; omega
            refine ⟨rfl, rfl, ⟨⟨ht0, P.top_le_N hg, ?_⟩, trivial⟩⟩
            simp [ht, P.segOf_top hg, ← heq]
          refine ⟨stitch w [P.topOf g, P.C.bp x], P.stitch_mem_SkelWalks le_rfl hw hstep, ?_⟩
          obtain ⟨-, hlw, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw
          rw [P.passNonOrdF_stitch hlw rfl]
          exact Finset.union_subset hsub (by simp [passNonOrdF, ht])
        · right
          exact ⟨g, hg, hlt, lt_trans hbp_lt h2, w, hw, hsub⟩
    | @sp x hx0 hxN hxL hnotH ih =>
      have hsp_lt := P.C.sp_lt hx0 hxN
      rcases ih with ⟨w, hw, hsub⟩ | ⟨g, hg, h1, h2, w, hw, hsub⟩
      · by_cases ht : P.IsTop x
        · have ht' : P.IsTop x := ht
          obtain ⟨g, hg, htop⟩ := ht
          have hseg : P.segOf x = g := by rw [← htop]; exact P.segOf_top hg
          have hge := (P.seg_parents_ge_sp hg (by have := P.sp_lt_g hg; have := P.top_ge hg; omega)
            (le_of_eq htop.symm)).2
          rcases eq_or_lt_of_le hge with heq | hlt
          · left
            have hstep : [x, P.C.sp x] ∈ P.SkelWalks x (P.C.sp x) := by
              rw [P.mem_SkelWalks_iff hxN]
              refine ⟨rfl, rfl, ⟨⟨hx0, hxN, ?_⟩, trivial⟩⟩
              simp [ht', hseg, ← heq]
            refine ⟨stitch w [x, P.C.sp x], P.stitch_mem_SkelWalks le_rfl hw hstep, ?_⟩
            obtain ⟨-, hlw, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw
            rw [P.passNonOrdF_stitch hlw rfl]
            exact Finset.union_subset hsub (by simp [passNonOrdF, ht'])
          · right
            exact ⟨g, hg, hlt, by omega, w, htop ▸ hw, hsub⟩
        · left
          have hstep : [x, P.C.sp x] ∈ P.SkelWalks x (P.C.sp x) := by
            rw [P.mem_SkelWalks_iff hxN]
            refine ⟨rfl, rfl, ⟨⟨hx0, hxN, by simp [ht]⟩, trivial⟩⟩
          refine ⟨stitch w [x, P.C.sp x], P.stitch_mem_SkelWalks le_rfl hw hstep, ?_⟩
          obtain ⟨-, hlw, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw
          rw [P.passNonOrdF_stitch hlw rfl]
          apply Finset.union_subset hsub
          simp only [passNonOrdF, Finset.union_empty]
          split_ifs with hc
          · rw [Finset.singleton_subset_iff]
            by_contra hni
            exact hnotH (Finset.mem_sdiff.mpr ⟨hc.2.1, hni⟩)
          · exact Finset.empty_subset _
      · have hge := (P.seg_parents_ge_sp hg h1 h2.le).2
        rcases eq_or_lt_of_le hge with heq | hlt
        · left
          have ht : P.IsTop (P.topOf g) := ⟨g, hg, rfl⟩
          have hstep : [P.topOf g, P.C.sp x] ∈ P.SkelWalks (P.topOf g) (P.C.sp x) := by
            rw [P.mem_SkelWalks_iff (P.top_le_N hg)]
            have ht0 : 0 < P.topOf g := by have := P.sp_lt_g hg; have := P.top_ge hg; omega
            refine ⟨rfl, rfl, ⟨⟨ht0, P.top_le_N hg, ?_⟩, trivial⟩⟩
            simp [ht, P.segOf_top hg, ← heq]
          refine ⟨stitch w [P.topOf g, P.C.sp x], P.stitch_mem_SkelWalks le_rfl hw hstep, ?_⟩
          obtain ⟨-, hlw, -⟩ := (P.mem_SkelWalks_iff le_rfl).mp hw
          rw [P.passNonOrdF_stitch hlw rfl]
          exact Finset.union_subset hsub (by simp [passNonOrdF, ht])
        · right
          exact ⟨g, hg, hlt, lt_trans hsp_lt h2, w, hw, hsub⟩
  rcases hGood u hL with h | ⟨g, hg, h1, h2, -⟩
  · exact h
  · exact absurd ⟨g, hg, h1, h2⟩ hI

/-! ## 四、`Lpath_far` 层界穿越引理 -/

open Classical in
/-- `𝓛`-子路径上非普通 F 小槽和 B 门可能跨越的坏层集合。 -/
noncomputable def LBadLayers (k₀ : ℕ) : Finset ℕ :=
  (P.NonOrdF ∩ P.Iset k₀).biUnion (fun g => Ioc (P.C.h 10 (P.C.sp g)) (P.C.h 10 g)) ∪
  (P.C.Bset 10).biUnion (fun b => Ioc (P.C.h 10 (P.C.sp b)) (P.C.h 10 b))

/-- 任何 `𝓛`-子路径跨越干净层 `s ∉ LBadLayers k₀` 时，必经过该层唯一确定的必经节点。 -/
lemma Lwalk_hits_clean_layer {k₀ s : ℕ} (hs1 : 1 ≤ s) (hsH : s ≤ P.C.H 10)
    (hclean : s ∉ P.LBadLayers k₀) :
    ∃ z : ℕ, ∀ v u, v ≤ P.C.N → ¬ P.Inner v →
      ∀ w ∈ P.SkelWalks v u, P.passNonOrdF w ⊆ P.Iset k₀ →
        P.C.h 10 u < s → s ≤ P.C.h 10 v → z ∈ w := by
  classical
  obtain ⟨g₀, hg₀G, hg₀h⟩ := P.exists_G_of_layer hs1 hsH
  let z := if h : ∃ g, P.OrdG g ∧ P.C.sp g < g₀ ∧ g₀ ≤ P.topOf g then P.topOf h.choose else g₀
  refine ⟨z, ?_⟩
  intro v u hvN hIv w hw hsub hu_lt hv_ge
  obtain ⟨hh, hl, hc⟩ := (P.mem_SkelWalks_iff hvN).mp hw
  have hnotNO : ∀ g ∈ P.NonOrdF ∩ P.Iset k₀, ¬ (P.C.h 10 (P.C.sp g) < s ∧ s ≤ P.C.h 10 g) := by
    intro g hg hbet
    apply hclean
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_Ioc.mpr hbet⟩)
  have hnotB : ∀ b ∈ P.C.Bset 10, ¬ (P.C.h 10 (P.C.sp b) < s ∧ s ≤ P.C.h 10 b) := by
    intro b hb hbet
    apply hclean
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_Ioc.mpr hbet⟩)
  -- 对 w 归纳找跨过 s 的那一步 a → b
  clear hw
  induction w generalizing v with
  | nil => simp at hh
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl; omega
    | cons b t' =>
      have ha0 : 0 < a := hc.1.1
      have haN : a ≤ P.C.N := hc.1.2.1
      have hIb : ¬ P.Inner b := P.SkelStep_not_inner hc.1 hIv
      have hbN : b ≤ P.C.N := le_trans (P.SkelStep_lt hc.1).le haN
      by_cases hbs : s ≤ P.C.h 10 b
      · have hsub' : P.passNonOrdF (b :: t') ⊆ P.Iset k₀ := by
          simp only [passNonOrdF] at hsub
          exact Finset.subset_union_right.trans hsub
        exact List.mem_cons_of_mem _ (ih b hbN hIb hsub' hbs rfl (by simpa using hl) hc.2)
      · push Not at hbs
        -- a → b 恰好跨过层 s：h b < s ≤ h a
        rw [List.mem_cons]; left
        by_cases ht : P.IsTop a
        · have ht' : P.IsTop a := ht
          obtain ⟨g', hg', htop'⟩ := ht
          have hseg' : P.segOf a = g' := by rw [← htop']; exact P.segOf_top hg'
          have hb_eq : b = P.C.sp g' := by
            have := hc.1.2.2; simp [ht', hseg'] at this; exact this
          rw [hb_eq] at hbs
          -- g₀ 落在 (sp g', topOf g']
          have hsp_lt : P.C.sp g' < g₀ := by
            by_contra hle; push Not at hle
            have := P.C.h_mono 10 hle; omega
          have hle_top : g₀ ≤ P.topOf g' := by
            by_contra hgt; push Not at hgt
            have hm := P.C.h_mono 10 (show P.topOf g' ≤ g₀ - 1 by omega)
            have hgG := P.C.h_of_mem_G hg₀G
            rw [htop'] at hm; omega
          have hex : ∃ g, P.OrdG g ∧ P.C.sp g < g₀ ∧ g₀ ≤ P.topOf g := ⟨g', hg', hsp_lt, hle_top⟩
          simp only [z, dif_pos hex]
          have hspec := hex.choose_spec
          have heq_g : hex.choose = g' := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have := P.seg_disjoint hspec.1 hg' hlt; omega
            · have := P.seg_disjoint hg' hspec.1 hlt; omega
          rw [heq_g, htop']
        · have hstep : b = P.C.bp a ∨ b = P.C.sp a := by
            have := hc.1.2.2; simp [ht] at this; exact this
          have haG : a ∈ P.C.Gset 10 := by
            rcases P.mem_F_or_B_or_G (by omega) haN with hF | hB | hG
            · exfalso
              rcases hstep with rfl | rfl
              · have := P.C.F_bp_layer (by norm_num) hF; omega
              · have hNO := P.not_ord_of_F_not_top_not_inner hF hIv ht
                have haI : a ∈ P.Iset k₀ := by
                  apply hsub
                  simp [passNonOrdF, ht, hNO]
                exact hnotNO a (Finset.mem_inter.mpr ⟨hNO, haI⟩) ⟨hbs, hv_ge⟩
            · exfalso
              have hle : P.C.h 10 (P.C.sp a) ≤ P.C.h 10 b := by
                rcases hstep with rfl | rfl
                · exact P.C.h_mono 10 (P.C.sp_le_bp a ha0 haN)
                · exact le_rfl
              exact hnotB a hB ⟨by omega, hv_ge⟩
            · exact hG
          have hha : P.C.h 10 a = s := by
            rcases hstep with rfl | rfl
            · have := P.C.G_bp_layer haG; omega
            · have := P.C.G_sp_layer haG; omega
          have hag₀ : a = g₀ := P.C.G_unique 10 haG hg₀G (by omega)
          subst hag₀
          have hnoex : ¬ ∃ g, P.OrdG g ∧ P.C.sp g < a ∧ a ≤ P.topOf g := by
            rintro ⟨g, hg, h1, h2⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · exact ht ⟨g, hg, rfl⟩
            · exact hIv ⟨g, hg, h1, hlt⟩
          simp [z, dif_neg hnoex]

/-- 若 `u ≤ v` 均在 `OnLFull k₀` 上且层距大于 `|LBadLayers k₀|`，则存在从 `v` 到 `u` 的 `𝓛`-子路径。 -/
lemma exists_Lwalk_of_far {k₀ u v : ℕ} (hLu : P.OnLFull k₀ u) (hLv : P.OnLFull k₀ v)
    (hIu : ¬ P.Inner u) (hIv : ¬ P.Inner v)
    (hfar : (P.LBadLayers k₀).card < P.C.h 10 v - P.C.h 10 u) :
    ∃ w ∈ P.SkelWalks v u, P.passNonOrdF w ⊆ P.Iset k₀ := by
  classical
  have huN : u ≤ P.C.N := P.OnLFull_le_N hLu
  have hvN : v ≤ P.C.N := P.OnLFull_le_N hLv
  have hex_s : ∃ s ∈ Ioc (P.C.h 10 u) (P.C.h 10 v), s ∉ P.LBadLayers k₀ := by
    by_contra hall; push Not at hall
    have hcard := Finset.card_le_card (show Ioc (P.C.h 10 u) (P.C.h 10 v) ⊆ P.LBadLayers k₀ from hall)
    rw [Nat.card_Ioc] at hcard; omega
  obtain ⟨s, hsI, hclean⟩ := hex_s
  obtain ⟨hs_gt, hs_le⟩ := Finset.mem_Ioc.mp hsI
  have hsH : s ≤ P.C.H 10 := le_trans hs_le (P.C.h_mono 10 hvN)
  obtain ⟨z, hz⟩ := P.Lwalk_hits_clean_layer (by omega) hsH hclean
  -- w₁ = bigSkel v（v → 0），w₂ = N → u 的 𝓛-子路径
  have hw₁ : P.bigSkel v ∈ P.SkelWalks v 0 := by
    rw [← P.Skel_eq_SkelWalks_zero hvN]; exact P.bigSkel_mem_Skel v hvN hIv
  have hsub₁ : P.passNonOrdF (P.bigSkel v) ⊆ P.Iset k₀ := by
    rw [P.bigSkel_passNonOrdF v hvN hIv]; exact Finset.empty_subset _
  obtain ⟨w₂, hw₂, hsub₂⟩ := P.exists_Lwalk_of_OnLFull hLu hIu
  have hz₁ : z ∈ P.bigSkel v := hz v 0 hvN hIv _ hw₁ hsub₁ (by rw [P.C.h_zero]; omega) hs_le
  have hz₂ : z ∈ w₂ := hz P.C.N u le_rfl P.not_inner_N w₂ hw₂ hsub₂ hs_gt hsH
  obtain ⟨h1a, -, h1st⟩ := P.split_SkelWalks hvN hw₁ hz₁
  obtain ⟨-, h2b, h2st⟩ := P.split_SkelWalks le_rfl hw₂ hz₂
  refine ⟨stitch (takeTo z (P.bigSkel v)) (dropTo z w₂),
    P.stitch_mem_SkelWalks hvN h1a h2b, ?_⟩
  have hsub1a : P.passNonOrdF (takeTo z (P.bigSkel v)) ⊆ P.Iset k₀ := by
    have := P.passNonOrdF_stitch (takeTo_getLast? hz₁) (dropTo_head? hz₁)
    rw [h1st] at this
    exact (Finset.subset_union_left.trans (this ▸ hsub₁))
  have hsub2b : P.passNonOrdF (dropTo z w₂) ⊆ P.Iset k₀ := by
    have := P.passNonOrdF_stitch (takeTo_getLast? hz₂) (dropTo_head? hz₂)
    rw [h2st] at this
    exact (Finset.subset_union_right.trans (this ▸ hsub₂))
  rw [P.passNonOrdF_stitch (takeTo_getLast? hz₁) (dropTo_head? hz₂)]
  exact Finset.union_subset hsub1a hsub2b

/-! ## 五、骨架路径到 `𝓛`-子路径与外出段的典范分解 -/

open Classical in
/-- 从满足 `OnLFull k₀` 的起点出发，切出极大 `𝓛`-前缀（停在首个高端非普通 F 步或末节点）。 -/
noncomputable def takeLPref (k₀ : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: t =>
      if ¬ P.IsTop a ∧ a ∈ P.NonOrdF \ P.Iset k₀ ∧ b = P.C.sp a then
        ([a], a :: b :: t)
      else
        let r := takeLPref k₀ (b :: t)
        (a :: r.1, r.2)

open Classical in
/-- 从外出段起点 `a :: b :: t` 出发，切到首个满足 `OnLFull k₀` 的节点为止。 -/
noncomputable def takeExcPref (k₀ : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: t =>
      if P.OnLFull k₀ b then ([a, b], b :: t)
      else
        let r := takeExcPref k₀ (b :: t)
        (a :: r.1, r.2)

lemma takeLPref_spec (k₀ : ℕ) : ∀ w, w ≠ [] →
    let (wL, rest) := P.takeLPref k₀ w
    wL.head? = w.head? ∧
    P.passNonOrdF wL ⊆ P.Iset k₀ ∧
    ((rest = [] ∧ wL = w) ∨
      (∃ a b t, rest = a :: b :: t ∧
        wL.getLast? = some a ∧ stitch wL rest = w ∧
        ¬ P.IsTop a ∧ a ∈ P.NonOrdF \ P.Iset k₀ ∧ b = P.C.sp a ∧
        rest.length ≤ w.length)) := by
  classical
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    cases t with
    | nil =>
      dsimp only [takeLPref]
      exact ⟨rfl, by simp [passNonOrdF], Or.inl ⟨rfl, rfl⟩⟩
    | cons b t' =>
      rw [takeLPref]
      by_cases hcond : ¬ P.IsTop a ∧ a ∈ P.NonOrdF \ P.Iset k₀ ∧ b = P.C.sp a
      · rw [if_pos hcond]
        exact ⟨rfl, by simp [passNonOrdF],
          Or.inr ⟨a, b, t', rfl, rfl, by simp [stitch], hcond.1, hcond.2.1, hcond.2.2, le_rfl⟩⟩
      · rw [if_neg hcond]
        have hih := ih (List.cons_ne_nil _ _)
        dsimp only at hih ⊢
        obtain ⟨hh1, hsub1, hdisj⟩ := hih
        have hpass : P.passNonOrdF (a :: (P.takeLPref k₀ (b :: t')).1) ⊆ P.Iset k₀ := by
          cases hwL : (P.takeLPref k₀ (b :: t')).1 with
          | nil => rw [hwL] at hh1; simp at hh1
          | cons b' r =>
            rw [hwL] at hh1 hsub1
            simp only [List.head?_cons, Option.some.injEq] at hh1
            subst hh1
            simp only [passNonOrdF]
            apply Finset.union_subset _ hsub1
            split_ifs with hc
            · rw [Finset.singleton_subset_iff]
              by_contra hni
              exact hcond ⟨hc.1, Finset.mem_sdiff.mpr ⟨hc.2.1, hni⟩, hc.2.2⟩
            · exact Finset.empty_subset _
        refine ⟨rfl, hpass, ?_⟩
        rcases hdisj with ⟨h1, h2⟩ | ⟨a', b', r', hrest, hlast, hst, hnt, hno, hsp, hlen⟩
        · left; exact ⟨h1, congrArg (List.cons a) h2⟩
        · right
          have hneL : (P.takeLPref k₀ (b :: t')).1 ≠ [] := by
            intro he; rw [he] at hh1; simp at hh1
          have hlen' : (P.takeLPref k₀ (b :: t')).2.length ≤ (a :: b :: t').length := by
            simp only [List.length_cons] at hlen ⊢; omega
          refine ⟨a', b', r', hrest, ?_, ?_, hnt, hno, hsp, hlen'⟩
          · rw [List.getLast?_cons_of_ne_nil hneL]; exact hlast
          · cases hwL : (P.takeLPref k₀ (b :: t')).1 with
            | nil => exact absurd hwL hneL
            | cons x xs =>
              rw [hwL] at hst
              simpa [stitch] using congrArg (List.cons a) hst

lemma takeExcPref_spec (k₀ : ℕ) : ∀ a b t u, (a :: b :: t).getLast? = some u → P.OnLFull k₀ u →
    let (wE, rest) := P.takeExcPref k₀ (a :: b :: t)
    wE.head? = some a ∧
    (∃ z, wE.getLast? = some z ∧ rest.head? = some z ∧ P.OnLFull k₀ z) ∧
    (∀ x ∈ wE.tail.dropLast, ¬ P.OnLFull k₀ x) ∧
    wE.tail.head? = some b ∧
    stitch wE rest = a :: b :: t ∧
    rest.length < (a :: b :: t).length := by
  classical
  intro a b t
  induction t generalizing a b with
  | nil =>
    intro u hl hLu
    have hbu : b = u := by simpa using hl
    subst hbu
    rw [takeExcPref, if_pos hLu]
    exact ⟨rfl, ⟨b, rfl, rfl, hLu⟩, by simp, rfl, by simp [stitch], by simp⟩
  | cons c t' ih =>
    intro u hl hLu
    rw [takeExcPref]
    by_cases hLb : P.OnLFull k₀ b
    · rw [if_pos hLb]
      exact ⟨rfl, ⟨b, rfl, rfl, hLb⟩, by simp, rfl, by simp [stitch], by simp⟩
    · rw [if_neg hLb]
      have hl' : (b :: c :: t').getLast? = some u := by simpa using hl
      have hih := ih b c u hl' hLu
      dsimp only at hih ⊢
      obtain ⟨hh1, ⟨z, hlE, hrH, hLz⟩, hint, hth, hst, hlen⟩ := hih
      have hneE : (P.takeExcPref k₀ (b :: c :: t')).1 ≠ [] := by
        intro he; rw [he] at hh1; simp at hh1
      have hlen' : (P.takeExcPref k₀ (b :: c :: t')).2.length < (a :: b :: c :: t').length := by
        simp only [List.length_cons] at hlen ⊢; omega
      refine ⟨rfl, ⟨z, ?_, hrH, hLz⟩, ?_, ?_, ?_, hlen'⟩
      · rw [List.getLast?_cons_of_ne_nil hneE]; exact hlE
      · intro x hx
        cases hwE : (P.takeExcPref k₀ (b :: c :: t')).1 with
        | nil => exact absurd hwE hneE
        | cons b' r =>
          rw [hwE] at hh1 hth hint hx
          simp only [List.head?_cons, Option.some.injEq] at hh1
          subst hh1
          cases r with
          | nil => simp at hth
          | cons c' r' =>
            simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hLb
            · exact hint x hx'
      · exact hh1
      · cases hwE : (P.takeExcPref k₀ (b :: c :: t')).1 with
        | nil => exact absurd hwE hneE
        | cons x xs =>
          rw [hwE] at hst
          simpa [stitch] using congrArg (List.cons a) hst

lemma takeLPref_stitch_exc (k₀ : ℕ) {wL rest : List ℕ} {a b : ℕ} {t : List ℕ}
    (hl : wL.getLast? = some a) (hsub : P.passNonOrdF wL ⊆ P.Iset k₀)
    (hrest : rest = a :: b :: t)
    (hnt : ¬ P.IsTop a) (hno : a ∈ P.NonOrdF \ P.Iset k₀) (hsp : b = P.C.sp a) :
    P.takeLPref k₀ (stitch wL rest) = (wL, rest) := by
  classical
  induction wL with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      rw [stitch_singleton _ (by rw [hrest]; rfl), hrest]
      simp [takeLPref, hnt, hno, hsp]
    | cons y ys =>
      have hl' : (y :: ys).getLast? = some a := by simpa using hl
      simp only [passNonOrdF] at hsub
      have h1 : (if ¬ P.IsTop x ∧ x ∈ P.NonOrdF ∧ y = P.C.sp x then ({x} : Finset ℕ) else ∅) ⊆ P.Iset k₀ :=
        Finset.subset_union_left.trans hsub
      have h2 : P.passNonOrdF (y :: ys) ⊆ P.Iset k₀ := Finset.subset_union_right.trans hsub
      have hnotH : ¬ (¬ P.IsTop x ∧ x ∈ P.NonOrdF \ P.Iset k₀ ∧ y = P.C.sp x) := by
        rintro ⟨hx1, hx2, hx3⟩
        obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp hx2
        rw [if_pos ⟨hx1, hxa, hx3⟩] at h1
        exact hxb (h1 (Finset.mem_singleton_self x))
      have hh_st : (stitch (y :: ys) rest).head? = some y := stitch_head? rfl
      cases hs : stitch (y :: ys) rest with
      | nil => rw [hs] at hh_st; simp at hh_st
      | cons y' r =>
        rw [hs] at hh_st
        simp only [List.head?_cons, Option.some.injEq] at hh_st
        subst hh_st
        have hih := ih hl' h2
        rw [hs] at hih
        rw [stitch_cons_cons, hs]
        simp only [takeLPref, if_neg hnotH, hih]

lemma takeLPref_of_pure (k₀ : ℕ) {wL : List ℕ} (hw : wL ≠ []) (hsub : P.passNonOrdF wL ⊆ P.Iset k₀) :
    P.takeLPref k₀ wL = (wL, []) := by
  classical
  induction wL with
  | nil => exact absurd rfl hw
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [passNonOrdF] at hsub
      have h1 : (if ¬ P.IsTop x ∧ x ∈ P.NonOrdF ∧ y = P.C.sp x then ({x} : Finset ℕ) else ∅) ⊆ P.Iset k₀ :=
        Finset.subset_union_left.trans hsub
      have h2 : P.passNonOrdF (y :: ys) ⊆ P.Iset k₀ := Finset.subset_union_right.trans hsub
      have hnotH : ¬ (¬ P.IsTop x ∧ x ∈ P.NonOrdF \ P.Iset k₀ ∧ y = P.C.sp x) := by
        rintro ⟨hx1, hx2, hx3⟩
        obtain ⟨hxa, hxb⟩ := Finset.mem_sdiff.mp hx2
        rw [if_pos ⟨hx1, hxa, hx3⟩] at h1
        exact hxb (h1 (Finset.mem_singleton_self x))
      simp only [takeLPref, if_neg hnotH, ih (List.cons_ne_nil _ _) h2]

lemma takeExcPref_stitch (k₀ : ℕ) {wE rest : List ℕ} {z : ℕ}
    (hlen : 2 ≤ wE.length) (hl : wE.getLast? = some z) (hh : rest.head? = some z)
    (hLz : P.OnLFull k₀ z) (hint : ∀ x ∈ wE.tail.dropLast, ¬ P.OnLFull k₀ x) :
    P.takeExcPref k₀ (stitch wE rest) = (wE, rest) := by
  classical
  induction wE with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      cases t' with
      | nil =>
        have hbz : b = z := by simpa using hl
        subst hbz
        cases rest with
        | nil => simp at hh
        | cons z' r =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          simp [stitch, takeExcPref, hLz]
      | cons c t'' =>
        have hnb : ¬ P.OnLFull k₀ b := hint b (by simp)
        have hint' : ∀ x ∈ (b :: c :: t'').tail.dropLast, ¬ P.OnLFull k₀ x := by
          intro x hx
          exact hint x (by simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.mem_cons]; exact Or.inr hx)
        have hih := ih (by simp) (by simpa using hl) hint'
        have hh_st : (stitch (b :: c :: t'') rest).head? = some b := stitch_head? rfl
        cases hs : stitch (b :: c :: t'') rest with
        | nil => rw [hs] at hh_st; simp at hh_st
        | cons b' r =>
          rw [hs] at hh_st hih
          simp only [List.head?_cons, Option.some.injEq] at hh_st
          subst hh_st
          rw [stitch_cons_cons, hs]
          simp only [takeExcPref, if_neg hnb, hih]

open Classical in
/-- 骨架子路径的典范交替分解：`decompDown k₀ w = ([(wL_k, wE_k), ..., (wL_1, wE_1)], wL_0)`。 -/
noncomputable def decompDown (k₀ : ℕ) (w : List ℕ) : List (List ℕ × List ℕ) × List ℕ :=
  let p := P.takeLPref k₀ w
  match p.2 with
  | [] => ([], p.1)
  | [_] => ([], p.1)
  | a :: b :: t =>
      let q := P.takeExcPref k₀ (a :: b :: t)
      if hlt : q.2.length < w.length then
        let res := decompDown k₀ q.2
        ((p.1, q.1) :: res.1, res.2)
      else
        ([], p.1)
termination_by w.length

/-- 按分解重新拼成原列表（自顶向下）。 -/
def stitchDown : List (List ℕ × List ℕ) → List ℕ → List ℕ
  | [], w0 => w0
  | (wL, wE) :: segs, w0 => stitch wL (stitch wE (stitchDown segs w0))

lemma decompDown_pure (k₀ : ℕ) {w : List ℕ} (hw : w ≠ []) (hsub : P.passNonOrdF w ⊆ P.Iset k₀) :
    P.decompDown k₀ w = ([], w) := by
  rw [decompDown]
  have hp := P.takeLPref_of_pure k₀ hw hsub
  simp only [hp]

lemma decompDown_step (k₀ : ℕ) {wL wE rest : List ℕ} {a b z : ℕ}
    (hlL : wL.getLast? = some a) (hsubL : P.passNonOrdF wL ⊆ P.Iset k₀)
    (hwE_head : wE.head? = some a) (hwE_tail : wE.tail.head? = some b)
    (hwE_len : 2 ≤ wE.length) (hlE : wE.getLast? = some z) (hhR : rest.head? = some z)
    (hLz : P.OnLFull k₀ z) (hint : ∀ x ∈ wE.tail.dropLast, ¬ P.OnLFull k₀ x)
    (hnt : ¬ P.IsTop a) (hno : a ∈ P.NonOrdF \ P.Iset k₀) (hsp : b = P.C.sp a) :
    P.decompDown k₀ (stitch wL (stitch wE rest)) =
      ((wL, wE) :: (P.decompDown k₀ rest).1, (P.decompDown k₀ rest).2) := by
  have hstE_eq : ∃ t', stitch wE rest = a :: b :: t' := by
    cases wE with
    | nil => simp at hwE_len
    | cons a' r =>
      simp only [List.head?_cons, Option.some.injEq] at hwE_head
      subst hwE_head
      cases r with
      | nil => simp at hwE_len
      | cons b' r' =>
        simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hwE_tail
        subst hwE_tail
        exact ⟨r' ++ rest.tail, by simp [stitch]⟩
  obtain ⟨t', ht'⟩ := hstE_eq
  have htakeL : P.takeLPref k₀ (stitch wL (stitch wE rest)) = (wL, stitch wE rest) :=
    P.takeLPref_stitch_exc k₀ hlL hsubL ht' hnt hno hsp
  have htakeE : P.takeExcPref k₀ (a :: b :: t') = (wE, rest) := by
    rw [← ht']; exact P.takeExcPref_stitch k₀ hwE_len hlE hhR hLz hint
  have hlen_lt : rest.length < (stitch wL (stitch wE rest)).length := by
    have h1 : 1 ≤ wL.length := by
      cases wL with | nil => simp at hlL | cons _ _ => simp
    have h2 : 1 ≤ rest.length := by
      cases rest with | nil => simp at hhR | cons _ _ => simp
    simp only [stitch, List.length_append, List.length_tail]
    omega
  have hlen_lt' : rest.length < (stitch wL (a :: b :: t')).length := by
    rw [← ht']; exact hlen_lt
  conv_lhs => rw [decompDown]
  dsimp only
  rw [htakeL]
  dsimp only
  rw [ht']
  dsimp only
  rw [htakeE]
  dsimp only
  rw [dif_pos hlen_lt']

end Setting

/-! ## 六、`LongStr` 上的 `specHVec` 拼接、外出段与 `bigSkel` 关系 -/

namespace Setting.LongStr

variable {P : Setting} (LS : P.LongStr)

lemma specHVec_stitch {w₁ w₂ : List ℕ} {z : ℕ}
    (hl₁ : w₁.getLast? = some z) (hh₂ : w₂.head? = some z) :
    LS.specHVec (stitch w₁ w₂) = LS.specHVec w₁ + LS.specHVec w₂ := by
  classical
  induction w₁ with
  | nil => simp at hl₁
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁; rw [stitch_singleton _ hh₂]; simp [specHVec]
    | cons b t' =>
      have hrec := ih (by simpa using hl₁)
      have hh_st : (stitch (b :: t') w₂).head? = some b := stitch_head? rfl
      cases hs : stitch (b :: t') w₂ with
      | nil => rw [hs] at hh_st; simp at hh_st
      | cons b' r =>
        rw [hs] at hh_st hrec
        simp only [List.head?_cons, Option.some.injEq] at hh_st
        subst hh_st
        rw [stitch_cons_cons, hs]
        simp only [specHVec, hrec, add_assoc]

lemma evZ_specHVec_chain : ∀ w, P.IsSkelChain w → ∀ v, w.head? = some v → ¬ P.Inner v →
    S58.evZ LS.symVal (LS.specHVec w) = P.specH w := by
  classical
  intro w
  induction w with
  | nil => intro _ _ hh; simp at hh
  | cons a t ih =>
    intro hc v hh hIv
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil => simp [specHVec, specH, S58.evZ]
    | cons b t' =>
      have hIb := P.SkelStep_not_inner hc.1 hIv
      have hrec := ih hc.2 b rfl hIb
      simp only [specHVec, specH, S58.evZ_add, hrec]
      congr 1
      by_cases ht : P.IsTop a
      · simp [ht, S58.evZ]
      · by_cases hsp : a ∈ P.Special
        · have haK : a ∈ LS.KeyNodes := LS.Special_sub_KeyNodes hsp
          have hbK : b ∈ LS.KeyNodes := by
            have hst := hc.1.2.2; simp [ht] at hst
            rcases hst with rfl | rfl
            · exact LS.bp_mem_KeyNodes hsp
            · exact LS.sp_mem_KeyNodes hsp
          have hc1 : ¬ P.IsTop a ∧ a ∈ P.Special ∧ a ∈ LS.KeyNodes ∧ b ∈ LS.KeyNodes :=
            ⟨ht, hsp, haK, hbK⟩
          simp only [hc1, ht, hsp, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte]
          rw [S58.evZ_sub, S58.evZ_sub, S58.evZ_single, S58.evZ_single]
          simp only [S58.valO, Option.elim_some, symVal]
          split_ifs
          · rw [S58.evZ_oneZ]
          · simp [S58.evZ]
        · simp [ht, hsp, S58.evZ]

lemma abs_specHVec_chain : ∀ w, P.IsSkelChain w → ∀ o : Option LS.Sym,
    |LS.specHVec w o| ≤ 2 * (w.toFinset ∩ P.Special).card := by
  classical
  intro w
  induction w with
  | nil => intro _ o; simp [specHVec]
  | cons a t ih =>
    intro hc o
    cases t with
    | nil => simp [specHVec]
    | cons b t' =>
      have hpw := P.IsSkelChain_pairwise_gt (a :: b :: t') hc
      have ha_notin : a ∉ b :: t' := fun hm => lt_irrefl a ((List.pairwise_cons.mp hpw).1 a hm)
      have hih := ih hc.2 o
      simp only [specHVec, Pi.add_apply]
      by_cases hsp : ¬ P.IsTop a ∧ a ∈ P.Special ∧ a ∈ LS.KeyNodes ∧ b ∈ LS.KeyNodes
      · rw [dif_pos hsp]
        let stepV : S58.ZV LS.Sym :=
          (Pi.single (some (Sym.symH ⟨a, hsp.2.2.1⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
          (Pi.single (some (Sym.symH ⟨b, hsp.2.2.2⟩)) 1 : S58.ZV LS.Sym) -
          (if P.C.bp a = b ∧ P.C.sp a = b then S58.oneZ else 0)
        have h1 : |stepV o| ≤ 2 := by
          simp only [stepV, Pi.sub_apply, Pi.single_apply, S58.oneZ]
          by_cases hon : o = none
          · subst hon; split_ifs <;> simp
          · split_ifs <;> simp [hon]
        have hcard : ((a :: b :: t').toFinset ∩ P.Special).card =
            ((b :: t').toFinset ∩ P.Special).card + 1 := by
          have heq : (a :: b :: t').toFinset ∩ P.Special =
              insert a ((b :: t').toFinset ∩ P.Special) := by
            ext x; simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxS⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxS⟩
            · rintro (rfl | ⟨hx, hxS⟩); exact ⟨Or.inl rfl, hsp.2.1⟩; exact ⟨Or.inr hx, hxS⟩
          rw [heq, Finset.card_insert_of_notMem (fun h => ha_notin (List.mem_toFinset.mp (Finset.mem_inter.mp h).1))]
        have htri := abs_add_le (stepV o) (LS.specHVec (b :: t') o)
        change |stepV o + LS.specHVec (b :: t') o| ≤ _
        omega
      · rw [dif_neg hsp, Pi.zero_apply, zero_add]
        have hsub : (b :: t').toFinset ∩ P.Special ⊆ (a :: b :: t').toFinset ∩ P.Special := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx1)), hx2⟩
        have := Finset.card_le_card hsub
        omega

/-- 单个小常系数差向量落在 `relSpace LS.symVal (LS.Rs 3)` 中。 -/
lemma diff_hZ_mem_relSpace {a b : ℕ} (haK : a ∈ LS.KeyNodes) (hbK : b ∈ LS.KeyNodes)
    {c : ℤ} (hval : (P.C.h 10 a : ℤ) - (P.C.h 10 b : ℤ) = c) (hc : |c| ≤ (LS.Rs 3 : ℤ)) :
    S58.toQ ((Pi.single (some (Sym.symH ⟨a, haK⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
      (Pi.single (some (Sym.symH ⟨b, hbK⟩)) 1 : S58.ZV LS.Sym) - c • S58.oneZ) ∈
      S58.relSpace LS.symVal (LS.Rs 3) := by
  have hR3 : 16 ≤ LS.Rs 3 := LS.sixteen_le_Rs 3
  apply Submodule.subset_span
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · intro o
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, S58.oneZ]
    by_cases hon : o = none
    · subst hon; simp [abs_neg]; exact hc
    · split_ifs <;> simp [hon] <;> omega
  · rw [S58.evZ_sub, S58.evZ_sub, S58.evZ_single, S58.evZ_single, S58.evZ_smul, S58.evZ_oneZ]
    simp only [S58.valO, Option.elim_some, symVal]
    linarith

/-- `bigSkel u` 的 `specHVec` 模 `relSpace` 等于整数倍 `oneZ`。 -/
lemma specHVec_bigSkel_rel : ∀ u, u ≤ P.C.N → ¬ P.Inner u →
    ∃ κ : ℤ, S58.toQ (LS.specHVec (P.bigSkel u) - κ • S58.oneZ) ∈
      S58.relSpace LS.symVal (LS.Rs 3) := by
  classical
  have hR3 : 16 ≤ LS.Rs 3 := LS.sixteen_le_Rs 3
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hI
    by_cases h0 : u = 0
    · subst h0
      refine ⟨0, ?_⟩
      have hbs : P.bigSkel 0 = [0] := by rw [bigSkel]; simp
      have hz : S58.toQ (LS.specHVec (P.bigSkel 0) - (0 : ℤ) • S58.oneZ) = 0 := by
        rw [hbs]; funext s; simp [specHVec, S58.toQ]
      rw [hz]; exact (S58.relSpace LS.symVal (LS.Rs 3)).zero_mem
    · by_cases ht : P.IsTop u
      · obtain ⟨hg, -⟩ := P.segOf_spec ht
        have hlt := P.segOf_lt ht
        have hbs : P.bigSkel u = u :: P.bigSkel (P.C.sp (P.segOf u)) := by rw [bigSkel]; simp [h0, ht]
        have hmem := P.bigSkel_mem_Skel _ (by omega) (P.not_inner_sp hg)
        obtain ⟨κ, hκ⟩ := ih _ hlt (by omega) (P.not_inner_sp hg)
        refine ⟨κ, ?_⟩
        rw [hbs, LS.specHVec_cons_of_mem hmem]
        simp only [ht, not_true_eq_false, false_and, ↓reduceDIte, zero_add]
        exact hκ
      · have hu0 : 0 < u := Nat.pos_of_ne_zero h0
        have hlt := P.C.bp_lt u hu0 huN
        have hIb := (P.not_inner_parents hu0 huN hI ht).1
        have hbs : P.bigSkel u = u :: P.bigSkel (P.C.bp u) := by rw [bigSkel]; simp [h0, ht, huN]
        have hmem := P.bigSkel_mem_Skel _ (by omega) hIb
        obtain ⟨κ, hκ⟩ := ih _ hlt (by omega) hIb
        rw [hbs, LS.specHVec_cons_of_mem hmem]
        by_cases hsp : ¬ P.IsTop u ∧ u ∈ P.Special ∧ u ∈ LS.KeyNodes ∧ P.C.bp u ∈ LS.KeyNodes
        · rw [dif_pos hsp]
          set c : ℤ := (P.C.h 10 u : ℤ) - (P.C.h 10 (P.C.bp u) : ℤ)
          have hc_bd : |c| ≤ (LS.Rs 3 : ℤ) := by
            have h1 := P.C.bp_layer_le 10 hu0 huN
            have h2 := P.C.h_mono 10 hlt.le
            have : 0 ≤ c ∧ c ≤ 1 := by omega
            rw [abs_of_nonneg this.1]; omega
          have hrel1 := LS.diff_hZ_mem_relSpace hsp.2.2.1 hsp.2.2.2 rfl hc_bd
          set δ : ℤ := if P.C.bp u = P.C.bp u ∧ P.C.sp u = P.C.bp u then 1 else 0
          refine ⟨c - δ + κ, ?_⟩
          have hadd := (S58.relSpace LS.symVal (LS.Rs 3)).add_mem hrel1 hκ
          rw [← S58.toQ_add] at hadd
          convert hadd using 2
          ext o
          simp only [c, δ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> (try simp only [Pi.zero_apply]) <;> ring
        · rw [dif_neg hsp, zero_add]
          exact ⟨κ, hκ⟩

/-- 若子路径每个出边点都非 `IsTop` 且在 `Special` 中（外出段情形），则 `specHVec` 精确伸缩为 `hZ v - hZ u - dbl · 1`。 -/
lemma specHVec_all_special : ∀ w, P.IsSkelChain w →
    ∀ v u (hv : v ∈ LS.KeyNodes) (hu : u ∈ LS.KeyNodes),
      w.head? = some v → w.getLast? = some u →
      (∀ x ∈ w.dropLast, ¬ P.IsTop x ∧ x ∈ P.Special) →
      LS.specHVec w =
        (Pi.single (some (Sym.symH ⟨v, hv⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
        (Pi.single (some (Sym.symH ⟨u, hu⟩)) 1 : S58.ZV LS.Sym) -
        (P.dbl w : ℤ) • S58.oneZ := by
  classical
  intro w
  induction w with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons a t ih =>
    intro hc v u hv hu hh hl hall
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      simp [specHVec, dbl]
    | cons b t' =>
      have ha_spec := hall a (by simp)
      have hbK : b ∈ LS.KeyNodes := by
        have hst := hc.1.2.2; simp [ha_spec.1] at hst
        rcases hst with rfl | rfl
        · exact LS.bp_mem_KeyNodes ha_spec.2
        · exact LS.sp_mem_KeyNodes ha_spec.2
      have hall' : ∀ x ∈ (b :: t').dropLast, ¬ P.IsTop x ∧ x ∈ P.Special := by
        intro x hx; exact hall x (by
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_cons_of_mem _ hx)
      have hih := ih hc.2 b u hbK hu rfl (by simpa using hl) hall'
      have hcond : ¬ P.IsTop a ∧ a ∈ P.Special ∧ a ∈ LS.KeyNodes ∧ b ∈ LS.KeyNodes :=
        ⟨ha_spec.1, ha_spec.2, hv, hbK⟩
      unfold specHVec
      rw [dif_pos hcond]
      simp only [dbl, ha_spec.1, not_false_eq_true, true_and, hih]
      have hsubA : (⟨a, hcond.2.2.1⟩ : {x // x ∈ LS.KeyNodes}) = ⟨a, hv⟩ := rfl
      have hsubB : (⟨b, hcond.2.2.2⟩ : {x // x ∈ LS.KeyNodes}) = ⟨b, hbK⟩ := rfl
      rw [hsubA, hsubB]
      ext o
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> push_cast <;> (try simp only [Pi.zero_apply]) <;> ring

/-- 外出段层距减去所有小槽跨度之和模 `relSpace` 等于整数倍 `oneZ`。 -/
lemma hZ_sub_slots_rel : ∀ w, P.IsSkelChain w →
    ∀ v u (hv : v ∈ LS.KeyNodes) (hu : u ∈ LS.KeyNodes),
      w.head? = some v → w.getLast? = some u → ¬ P.Inner v →
      (∀ x ∈ w.dropLast, ¬ P.IsTop x ∧ x ∈ P.Special) →
      ∃ κ : ℤ, S58.toQ (
        (Pi.single (some (Sym.symH ⟨v, hv⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
        (Pi.single (some (Sym.symH ⟨u, hu⟩)) 1 : S58.ZV LS.Sym) -
        (∑ g ∈ (P.passNonOrdF w).attach,
          ((Pi.single (some (Sym.symH ⟨g.1, LS.Special_sub_KeyNodes
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (P.passNonOrdF_sub_NonOrdF w g.2))))⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
           (Pi.single (some (Sym.symH ⟨P.C.sp g.1, LS.sp_mem_KeyNodes
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (P.passNonOrdF_sub_NonOrdF w g.2))))⟩)) 1 : S58.ZV LS.Sym))) -
        κ • S58.oneZ) ∈ S58.relSpace LS.symVal (LS.Rs 3) := by
  classical
  have hR3 : 16 ≤ LS.Rs 3 := LS.sixteen_le_Rs 3
  have h22_le : (22 : ℤ) ≤ (LS.Rs 3 : ℤ) := by
    have h1 : 16 ≤ LS.F := LS.sixteen_le_F
    have h2 : 22 < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]
      have : 22 < 2 ^ 5 := by norm_num
      have h5 : 5 < LS.F ^ 20 := lt_of_lt_of_le (by omega : 5 < LS.F) (Nat.le_self_pow (by norm_num) _)
      exact lt_trans this (two_pow_lt_E h5)
    have h3 : LS.Rs 1 ≤ LS.Rs 3 := LS.Rs_mono (by norm_num)
    omega
  -- 写成无 attach 的 spanFun 形式再转换
  let spanFun : ℕ → S58.ZV LS.Sym := fun g =>
    if h : g ∈ P.NonOrdF then
      let hs : g ∈ P.Special := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      (Pi.single (some (Sym.symH ⟨g, LS.Special_sub_KeyNodes hs⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
      (Pi.single (some (Sym.symH ⟨P.C.sp g, LS.sp_mem_KeyNodes hs⟩)) 1 : S58.ZV LS.Sym)
    else 0
  suffices hmain : ∀ w, P.IsSkelChain w →
      ∀ v u (hv : v ∈ LS.KeyNodes) (hu : u ∈ LS.KeyNodes),
        w.head? = some v → w.getLast? = some u → ¬ P.Inner v →
        (∀ x ∈ w.dropLast, ¬ P.IsTop x ∧ x ∈ P.Special) →
        ∃ κ : ℤ, S58.toQ (
          (Pi.single (some (Sym.symH ⟨v, hv⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
          (Pi.single (some (Sym.symH ⟨u, hu⟩)) 1 : S58.ZV LS.Sym) -
          (∑ g ∈ P.passNonOrdF w, spanFun g) -
          κ • S58.oneZ) ∈ S58.relSpace LS.symVal (LS.Rs 3) by
    intro w hc v u hv hu hh hl hIv hall
    obtain ⟨κ, hκ⟩ := hmain w hc v u hv hu hh hl hIv hall
    refine ⟨κ, ?_⟩
    have hsum_eq :
        ∑ g ∈ (P.passNonOrdF w).attach,
          ((Pi.single (some (Sym.symH ⟨g.1, LS.Special_sub_KeyNodes
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (P.passNonOrdF_sub_NonOrdF w g.2))))⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
           (Pi.single (some (Sym.symH ⟨P.C.sp g.1, LS.sp_mem_KeyNodes
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (P.passNonOrdF_sub_NonOrdF w g.2))))⟩)) 1 : S58.ZV LS.Sym)) =
        ∑ g ∈ P.passNonOrdF w, spanFun g := by
      rw [← Finset.sum_attach (P.passNonOrdF w) spanFun]
      apply Finset.sum_congr rfl
      intro g _
      simp [spanFun, P.passNonOrdF_sub_NonOrdF w g.2]
    rwa [hsum_eq]
  intro w
  induction w with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons a t ih =>
    intro hc v u hv hu hh hl hIv hall
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      refine ⟨0, ?_⟩
      have hz : S58.toQ ((Pi.single (some (Sym.symH ⟨a, hv⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
          (Pi.single (some (Sym.symH ⟨a, hu⟩)) 1 : S58.ZV LS.Sym) -
          (∑ g ∈ P.passNonOrdF [a], spanFun g) - (0 : ℤ) • S58.oneZ) = 0 := by
        funext s; simp [passNonOrdF, S58.toQ]
      rw [hz]; exact (S58.relSpace LS.symVal (LS.Rs 3)).zero_mem
    | cons b t' =>
      have ha0 : 0 < a := hc.1.1
      have haN : a ≤ P.C.N := hc.1.2.1
      have hIb := P.SkelStep_not_inner hc.1 hIv
      have ha_spec := hall a (by simp)
      have hstep : b = P.C.bp a ∨ b = P.C.sp a := by
        have := hc.1.2.2; simp [ha_spec.1] at this; exact this
      have hbK : b ∈ LS.KeyNodes := by
        rcases hstep with rfl | rfl
        · exact LS.bp_mem_KeyNodes ha_spec.2
        · exact LS.sp_mem_KeyNodes ha_spec.2
      have hall' : ∀ x ∈ (b :: t').dropLast, ¬ P.IsTop x ∧ x ∈ P.Special := fun x hx =>
        hall x (by rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hx)
      obtain ⟨κ, hκ⟩ := ih hc.2 b u hbK hu rfl (by simpa using hl) hIb hall'
      have ha_notin : a ∉ P.passNonOrdF (b :: t') := fun hm => by
        have hmem := List.dropLast_subset _ (P.passNonOrdF_mem_dropLast _ a hm)
        have hpw := P.IsSkelChain_pairwise_gt (a :: b :: t') hc
        exact lt_irrefl a ((List.pairwise_cons.mp hpw).1 a hmem)
      simp only [passNonOrdF]
      by_cases hNOsp : ¬ P.IsTop a ∧ a ∈ P.NonOrdF ∧ b = P.C.sp a
      · rw [if_pos hNOsp, Finset.singleton_union, Finset.sum_insert ha_notin]
        refine ⟨κ, ?_⟩
        convert hκ using 2
        have hsf : spanFun a =
            (Pi.single (some (Sym.symH ⟨a, hv⟩)) (1 : ℤ) : S58.ZV LS.Sym) -
            (Pi.single (some (Sym.symH ⟨b, hbK⟩)) 1 : S58.ZV LS.Sym) := by
          simp only [spanFun, dif_pos hNOsp.2.1]
          have hsub : (⟨P.C.sp a, LS.sp_mem_KeyNodes (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ hNOsp.2.1)))⟩ :
              {x // x ∈ LS.KeyNodes}) = ⟨b, hbK⟩ := Subtype.ext hNOsp.2.2.symm
          rw [hsub]
        rw [hsf]
        ext o; simp; ring
      · rw [if_neg hNOsp, Finset.empty_union]
        -- 非 NonOrdF-sp 步：层差 0 ≤ h a - h b ≤ 22
        set c : ℤ := (P.C.h 10 a : ℤ) - (P.C.h 10 b : ℤ)
        have hc_bd : |c| ≤ (LS.Rs 3 : ℤ) := by
          have hmono := P.C.h_mono 10 (P.SkelStep_lt hc.1).le
          have hle22 : P.C.h 10 a ≤ P.C.h 10 b + 22 := by
            rcases hstep with rfl | rfl
            · have := P.C.bp_layer_le 10 ha0 haN; omega
            · rcases P.mem_F_or_B_or_G (by omega) haN with hF | hB | hG
              · exfalso; exact hNOsp ⟨ha_spec.1, P.not_ord_of_F_not_top_not_inner hF hIv ha_spec.1, rfl⟩
              · have := P.C.B_sp_layer hB; omega
              · have := P.C.G_sp_layer hG; omega
          have h0 : 0 ≤ c := by omega
          rw [abs_of_nonneg h0]; omega
        have hrel1 := LS.diff_hZ_mem_relSpace hv hbK rfl hc_bd
        refine ⟨c + κ, ?_⟩
        have hadd := (S58.relSpace LS.symVal (LS.Rs 3)).add_mem hrel1 hκ
        rw [← S58.toQ_add] at hadd
        convert hadd using 2
        ext o
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring

end Setting.LongStr

end Scholz
