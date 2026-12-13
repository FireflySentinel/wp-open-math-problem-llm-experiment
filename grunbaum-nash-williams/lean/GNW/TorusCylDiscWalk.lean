module

public import GNW.TorusCylDiscBasic
public import GNW.TorusCylDiscCyc

@[expose] public section

/-!
# 边界面 `B` 上切口角的次序

记号见 GNW/TorusCylDiscDefs.lean。`Next x y`：从 `Δ.σ x` 起沿 `Δ.φ` 走，第一个碰到的切口角（的 `α`）
是 `α y`。由 `walkTo_iff`，这可以在 `M` 里看：`M` 的每个面里的切口角是已知的几个，
* `S.face i` 里：`S.outC i`、`S.inC (i+1)`，以及（若 `pL = i`）`a.inC 0`、（若 `pR = i`）`a.outC last`；
* 弧的内部面 `M.cornerFace (a.outC k)`（`k < m`）里：`a.outC k`、`a.inC (k+1)`。
`S.face i` 的 `φ` 圈上，从 `α (outC i)` 之后到 `α (inC (i+1))` 是 `hIn` 一半，从 `α (inC (i+1))` 之后到
`α (outC i)` 是 `hOut` 一半（`VFCurve.cut_face_eq_inC_iff`、`cut_face_eq_outC_iff`）；不是切口角的弧端角
落在它所在的洞的那一半。次序用 `HitB`（GNW/TorusCylDiscCyc.lean）。
-/

open Equiv Function Fin.NatCast

set_option linter.unusedSectionVars false

namespace GNW

/-! ### 圈上次序的几条直接事实（只用 `HitB` 的定义） -/

section WalkAux

variable {β : Type*} [Fintype β] [DecidableEq β] {f : Perm β}

private lemma wk_pow_pow (a b : ℕ) (z : β) : (f ^ a) ((f ^ b) z) = (f ^ (a + b)) z := by
  rw [pow_add, Perm.mul_apply]

/-- 从 `z` 到 `u` 的路上（没碰 `v`），每一点出发都先到 `u` 后到 `v`。 -/
private lemma wk_tail {z u v : β} {t : ℕ} (ht : (f ^ t) z = u) (hv : ∀ k < t, (f ^ k) z ≠ v)
    {k : ℕ} (hk : k ≤ t) : HitB f ((f ^ k) z) u v := by
  refine ⟨t - k, ?_, fun j hj => ?_⟩
  · rw [wk_pow_pow, Nat.sub_add_cancel hk, ht]
  · rw [wk_pow_pow]
    exact hv _ (by omega)

/-- 接起来走。 -/
private lemma wk_concat {z w u v : β} (h1 : HitB f z w v) (h2 : HitB f w u v) : HitB f z u v := by
  obtain ⟨s, hs, hsv⟩ := h1
  obtain ⟨t, ht, htv⟩ := h2
  refine ⟨t + s, by rw [← wk_pow_pow, hs, ht], fun k hk => ?_⟩
  by_cases hks : k < s
  · exact hsv k hks
  · have e : (f ^ k) z = (f ^ (k - s)) w := by
      rw [← hs, wk_pow_pow, Nat.sub_add_cancel (by omega)]
    rw [e]
    exact htv _ (by omega)

private lemma wk_after {a b : β} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hmin⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk => (hmin k hk).1⟩

private lemma wk_step {z u v : β} (hzu : z ≠ u) (h : HitB f z u v) : HitB f (f z) u v := by
  obtain ⟨t, ht, htv⟩ := h
  cases t with
  | zero => exact absurd ht (by simpa using hzu)
  | succ t =>
    refine ⟨t, ?_, fun k hk => ?_⟩
    · rw [← ht, pow_succ, Perm.mul_apply]
    · have := htv (k + 1) (by omega)
      rwa [pow_succ, Perm.mul_apply] at this

private lemma wk_antisymm {z a b : β} (hab : a ≠ b) (h1 : HitB f z a b) (h2 : HitB f z b a) :
    False := by
  obtain ⟨s, hs, hsb⟩ := h1
  obtain ⟨t, ht, hta⟩ := h2
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact hta s hst hs
  · exact hab (hs.symm.trans ht)
  · exact hsb t hst ht

/-- 从 `d` 先到 `u`（没碰 `Q`），从 `u` 先到 `P`（没碰 `Q`）；不满足“先 `P` 后 `Q`”的 `v`
不在 `d` 到 `u` 之间。 -/
private lemma wk_side {d u P Q v : β} (h1 : HitB f d u Q) (h2 : HitB f u P Q)
    (hv : ¬ HitB f v P Q) : HitB f d u v := by
  obtain ⟨s, hs, hsQ⟩ := h1
  refine ⟨s, hs, fun k hk heq => hv ?_⟩
  rw [← heq]
  exact wk_concat (wk_tail hs hsQ hk.le) h2

/-- 首个记号（同 `firstMark_of_hitB`）。 -/
private lemma wk_firstMark {T : β → Prop} {z u : β} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  classical
  have hex : ∃ t : ℕ, (f ^ t) z = u := hzu.exists_nat_pow_eq
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨t', ht', ht'v⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  exact ht'v k (lt_of_lt_of_le hk (Nat.find_min' hex ht')) rfl

/-- 一步：圈里除 `P` 外的记号都不满足“先 `P` 后 `Q`”，则从 `f Q` 出发第一个记号是 `P`。 -/
private lemma wk_gl1 {T : β → Prop} {P Q : β} (hPQ : f.SameCycle Q P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  refine wk_firstMark (hQ.trans hPQ) (fun v hv hzv hvP => ?_)
  exact wk_side (wk_after hPQ) (hitB_self P Q) (hT v hv (hQ.symm.trans hzv) hvP)

/-- 插入的前一半：`Y` 满足“先 `P` 后 `Q`”，圈里除 `P`、`Y` 外的记号都不满足，则从 `f Q` 出发
第一个记号是 `Y`。 -/
private lemma wk_gl2 {T : β → Prop} {P Q Y : β} (hPQ : P ≠ Q) (hQY : f.SameCycle Q Y)
    (hY : HitB f Y P Q) (hYP : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = Y ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  have hAfter : HitB f (f Q) Y Q := wk_after hQY
  refine wk_firstMark (hQ.trans hQY) (fun v hv hzv hvY => ?_)
  by_cases hvP : v = P
  · rw [hvP] at hzv ⊢
    have hvQ : f.SameCycle P Q := (hQ.symm.trans hzv).symm
    obtain ⟨s, hs, hsQ⟩ := hAfter
    refine ⟨s, hs, fun k hk heq => ?_⟩
    have h1 : HitB f P Y Q := by rw [← heq]; exact wk_tail hs hsQ hk.le
    exact wk_antisymm hPQ (wk_concat (wk_step (Ne.symm hYP) h1) hY) (wk_after hvQ)
  · exact wk_side hAfter hY (hT v hv (hQ.symm.trans hzv) hvP hvY)

/-- 插入的后一半：从 `f Y` 出发第一个记号是 `P`。 -/
private lemma wk_gl3 {T : β → Prop} {P Q Y : β} (hYP : f.SameCycle Y P)
    (hY : HitB f Y P Q) (hYP' : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Y v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Y) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Y)) := by
  have hY' : f.SameCycle (f Y) Y := (Perm.SameCycle.refl f Y).apply_left
  refine wk_firstMark (hY'.trans hYP) (fun v hv hzv hvP => ?_)
  by_cases hvY : v = Y
  · rw [hvY]; exact wk_after hYP
  · exact wk_side (wk_step hYP' hY) (hitB_self P Q) (hT v hv (hY'.symm.trans hzv) hvP hvY)

end WalkAux

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

private lemma σ_eq_φα (c : D) : M.σ c = M.φ (M.α c) := by
  rw [φ_apply, α_α']

namespace VFCurve

/-! ### 洞 `o` 在面 `i` 里的出入口 -/

variable (S) in
/-- 洞 `o` 在 `S.face i` 里的出口角：`o = true` 时 `outC i`，否则 `inC (i+1)`。 -/
private def nxP (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC i else S.inC (i + 1)

variable (S) in
/-- 洞 `o` 在 `S.face i` 里的入口角（的另一侧）：`o = true` 时 `inC (i+1)`，否则 `outC i`。 -/
private def nxQ (o : Bool) (i : Fin (n + 1)) : D := if o then S.inC (i + 1) else S.outC i

variable (S) in
/-- 洞 `o` 上走进 `S.face i` 的切口角：`o = true` 时 `outC (i+1)`，否则 `inC i`。 -/
private def nxX (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC (i + 1) else S.inC i

/-- `holeC o p t` 之后走进的面。 -/
private def nxF (o : Bool) (p : Fin (n + 1)) (t : ℕ) : Fin (n + 1) :=
  if o then p - (t : Fin (n + 1)) - 1 else p + 1 + (t : Fin (n + 1))

private lemma face_nxP (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxP o i)) = S.face i := by
  cases o
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]
  · exact face_α_outC S i

private lemma face_nxQ (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxQ o i)) = S.face i := by
  cases o
  · exact face_α_outC S i
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]

private lemma nxP_ne_nxQ (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    M.α (S.nxP o i) ≠ M.α (S.nxQ o i) := by
  intro h
  have h' := M.α.injective h
  cases o
  · exact inC_ne_outC hS (i + 1) i h'
  · exact inC_ne_outC hS (i + 1) i h'.symm

private lemma cut_σ_nxX (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    S.cut.σ (S.nxX o i) = M.φ (M.α (S.nxQ o i)) := by
  cases o
  · show S.cut.σ (S.inC i) = M.φ (M.α (S.outC i))
    rw [cut_σ_inC hS, φ_apply, α_α']
  · show S.cut.σ (S.outC (i + 1)) = M.φ (M.α (S.inC (i + 1)))
    rw [cut_σ_outC hS, φ_apply, α_α']

private lemma hole_true_ne_false (hS : S.IsSimple) : S.hole true ≠ S.hole false :=
  (cut_cornerFace_inC_ne_outC hS 0 0).symm

/-- `S.face i` 里，洞 `o` 那一半：先到出口 `P` 后到 `Q`。 -/
private lemma half_iff (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {w : D} (hw : M.face w = S.face i) :
    HitB M.φ w (M.α (S.nxP o i)) (M.α (S.nxQ o i)) ↔ S.cut.face w = S.hole o := by
  cases o
  · exact (cut_face_eq_inC_iff hS hw).symm
  · exact (cut_face_eq_outC_iff hS hw).symm

private lemma holeC_eq_nxX (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p t = S.nxX o (nxF o p t) := by
  cases o
  · rfl
  · show S.outC (p - (t : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1 + 1)
    rw [sub_add_cancel]

private lemma holeC_succ_eq_nxP (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.holeC o p (t + 1) = S.nxP o (nxF o p t) := by
  cases o
  · show S.inC (p + 1 + ((t + 1 : ℕ) : Fin (n + 1))) = S.inC (p + 1 + (t : Fin (n + 1)) + 1)
    rw [Nat.cast_succ, add_assoc (p + 1)]
  · show S.outC (p - ((t + 1 : ℕ) : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1)
    rw [Nat.cast_succ, sub_sub]

private lemma holeC_zero_eq_nxP (o : Bool) (p : Fin (n + 1)) : S.holeC o p 0 = S.nxP o p := by
  cases o
  · show S.inC (p + 1 + ((0 : ℕ) : Fin (n + 1))) = S.inC (p + 1)
    rw [Nat.cast_zero, add_zero]
  · show S.outC (p - ((0 : ℕ) : Fin (n + 1))) = S.outC p
    rw [Nat.cast_zero, sub_zero]

private lemma holeC_congr {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (h : t % (n + 1) = t' % (n + 1)) :
    S.holeC o p t = S.holeC o p t' := by
  have e : (t : Fin (n + 1)) = (t' : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, h])
  unfold holeC
  rw [e]

private lemma nxF_n (o : Bool) (p : Fin (n + 1)) : nxF o p n = p := by
  have h0 : (n : Fin (n + 1)) + 1 = 0 := by
    have e : ((n + 1 : ℕ) : Fin (n + 1)) = 0 :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero])
    rwa [Nat.cast_succ] at e
  cases o
  · show p + 1 + (n : Fin (n + 1)) = p
    rw [add_assoc, add_comm (1 : Fin (n + 1)), h0, add_zero]
  · show p - (n : Fin (n + 1)) - 1 = p
    rw [sub_sub, h0, sub_zero]

private lemma nxF_ne {o : Bool} {p : Fin (n + 1)} {t : ℕ} (ht : t < n) : nxF o p t ≠ p := by
  have h0 : (t : Fin (n + 1)) + 1 ≠ 0 := by
    intro h
    have e : ((t + 1 : ℕ) : Fin (n + 1)) = 0 := by rw [Nat.cast_succ]; exact h
    have h2 := congrArg Fin.val e
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h2
    omega
  intro h
  apply h0
  cases o
  · change p + 1 + (t : Fin (n + 1)) = p at h
    have h' : p + ((t : Fin (n + 1)) + 1) = p + 0 := by
      rw [add_zero, add_comm (t : Fin (n + 1)), ← add_assoc]; exact h
    exact add_left_cancel h'
  · change p - (t : Fin (n + 1)) - 1 = p at h
    have h' : p - ((t : Fin (n + 1)) + 1) = p - 0 := by
      rw [sub_zero, ← sub_sub]; exact h
    exact sub_right_inj.1 h'

end VFCurve

namespace CylArc

variable (CA : CylArc S)

/-- 不是 `S` 的切口角的弧端角。 -/
private def NxEnd (y : D) : Prop :=
  (y = CA.arc.inC 0 ∨ y = CA.arc.outC (Fin.last CA.m)) ∧ ∀ j, y ≠ S.inC j ∧ y ≠ S.outC j

private lemma nxEnd_ne_nxP {y : D} (hy : CA.NxEnd y) (o : Bool) (i : Fin (n + 1)) :
    y ≠ S.nxP o i := by
  cases o
  · exact (hy.2 _).1
  · exact (hy.2 _).2

/-- 两个不同的弧端角在不同的洞里。 -/
private lemma nxEnd_unique {y y' : D} (hy : CA.NxEnd y) (hy' : CA.NxEnd y')
    (h : S.cut.cornerFace y = S.cut.cornerFace y') : y = y' := by
  have hLR := CA.simple.2.2.2
  rcases hy.1 with rfl | rfl <;> rcases hy'.1 with rfl | rfl
  · rfl
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h hLR
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h.symm hLR
  · rfl

private lemma inner_ne_hole (j : Fin CA.m) :
    CA.arc.innerFace j ≠ S.hIn ∧ CA.arc.innerFace j ≠ S.hOut := by
  obtain ⟨h1, h2⟩ := CA.simple.2.2.1 j
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact ⟨by rw [← hR]; exact h2, by rw [← hL]; exact h1⟩
  · exact ⟨by rw [← hL]; exact h1, by rw [← hR]; exact h2⟩

/-- 弧的内部面不是 `S` 经过的面。 -/
private lemma inner_not_S (hS : S.IsSimple) (j : Fin CA.m) {z : D}
    (hz : S.cut.face z = CA.arc.innerFace j) (i : Fin (n + 1)) : M.face z ≠ S.face i := by
  intro h
  have hne := CA.inner_ne_hole j
  rcases VFCurve.cut_face_of_mem hS h with h' | h'
  · exact hne.1 (hz.symm.trans h')
  · exact hne.2 (hz.symm.trans h')

private lemma notS_of_face {x : D} (h : ∀ i, M.face (M.α x) ≠ S.face i) :
    ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  constructor
  · rintro rfl; exact h _ (VFCurve.face_α_inC S j)
  · rintro rfl; exact h _ (VFCurve.face_α_outC S j)

/-- `S` 的切口角在 `S.face i` 里的只有 `outC i`、`inC (i+1)`。 -/
private lemma S_corner_face (hS : S.IsSimple) {x : D} {i j : Fin (n + 1)}
    (hx : x = S.inC j ∨ x = S.outC j) (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) := by
  rcases hx with rfl | rfl
  · right
    rw [cornerFace_eq, VFCurve.face_α_inC] at hf
    rw [← hS.2 hf, sub_add_cancel]
  · left
    rw [hS.2 hf]

/-- (F) `S.face i` 里的切口角：`outC i`、`inC (i+1)`，或不是 `S` 的切口角的弧端角。 -/
private lemma cut_corner_cases (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) {i : Fin (n + 1)}
    (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) ∨ CA.NxEnd x := by
  by_cases hxS : ∃ j, x = S.inC j ∨ x = S.outC j
  · obtain ⟨j, hj⟩ := hxS
    rcases S_corner_face hS hj hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    push Not at hxS
    refine ⟨?_, hxS⟩
    have hf' : M.face (M.α x) = S.face i := (M.cornerFace_eq x).symm.trans hf
    rcases hx with ⟨j, hj⟩ | ⟨k, hk | hk⟩
    · exfalso
      rcases hj with h | h
      · exact (hxS j).1 h
      · exact (hxS j).2 h
    · subst hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
          CA.arc.face_α_inC_succ j
        exact CA.inner_not_S hS j hz i hf'
    · subst hk
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
          CA.arc.face_α_outC_castSucc j
        exact CA.inner_not_S hS j hz i hf'
      · exact Or.inr rfl

/-- (G) 弧的内部面 `M.cornerFace (a.outC k)` 里的切口角只有 `a.outC k`、`a.inC (k+1)`。 -/
private lemma inner_corner_cases (hS : S.IsSimple) {k : ℕ} (hk : k < CA.m) {x : D}
    (hx : CA.IsCutC x)
    (hf : M.face (M.α x) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1))))) :
    x = CA.arc.outC (k : Fin (CA.m + 1)) ∨ x = CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hZ : S.cut.face (M.α x) = CA.arc.innerFace ⟨k, hk⟩ := by
    rw [← hz0]; exact ((VFCurve.cut_face_eq_iff_of_not_mem hnS _).2 hf.symm).symm
  have hinj := CA.simple.2.1
  have hne := CA.simple.2.2.1 ⟨k, hk⟩
  rcases hx with ⟨j, hj | hj⟩ | ⟨k', hk' | hk'⟩
  · exfalso; rw [hj, VFCurve.face_α_inC] at hf; exact hnS _ hf.symm
  · exfalso; rw [hj, VFCurve.face_α_outC] at hf; exact hnS _ hf.symm
  · subst hk'
    rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j, rfl⟩
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.inC 0)) = CA.bL := CA.arc.face_α_inC_zero
      exact hne.1 (hZ.symm.trans h0)
    · right
      have h1 : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
        CA.arc.face_α_inC_succ j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_succ_eq_succ hk]
  · subst hk'
    rcases Fin.eq_castSucc_or_eq_last k' with ⟨j, rfl⟩ | rfl
    · left
      have h1 : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
        CA.arc.face_α_outC_castSucc j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_eq_castSucc hk]
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.outC (Fin.last CA.m))) = CA.bR := CA.arc.face_α_outC_last
      exact hne.2 (hZ.symm.trans h0)

/-- 洞 `o` 那一半里除出口外的记号，只能是该洞里的不是 `S` 切口角的弧端角。 -/
private lemma mark_side (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {v : D}
    (hvf : M.face v = S.face i) (hv : CA.IsCutC (M.α v)) (hvP : v ≠ M.α (S.nxP o i))
    (hH : HitB M.φ v (M.α (S.nxP o i)) (M.α (S.nxQ o i))) :
    CA.NxEnd (M.α v) ∧ M.cornerFace (M.α v) = S.face i ∧
      S.cut.cornerFace (M.α v) = S.hole o := by
  have hZ : S.cut.face v = S.hole o := (VFCurve.half_iff hS hvf).1 hH
  have hM : M.cornerFace (M.α v) = S.face i := by rw [cornerFace_eq, α_α']; exact hvf
  have hZc : S.cut.cornerFace (M.α v) = S.hole o := by
    rw [cornerFace_eq, VFCurve.cut_α, α_α']; exact hZ
  refine ⟨?_, hM, hZc⟩
  have hvα : ∀ c, M.α v = c → v = M.α c := fun c h => by rw [← h, α_α']
  rcases CA.cut_corner_cases hS hv hM with h | h | h
  · exfalso
    cases o
    · rw [h, VFCurve.cut_cornerFace_outC hS i 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc
    · exact hvP (hvα _ h)
  · exfalso
    cases o
    · exact hvP (hvα _ h)
    · rw [h, VFCurve.cut_cornerFace_inC hS (i + 1) 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc.symm
  · exact h

/-! ### 洞上的一步与插入 -/

/-- 洞 `o` 上走进 `S.face i`：该半没有弧端角时，第一个切口角是出口 `nxP o i`。 -/
private lemma walk_step (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1))
    (hno : ∀ y, CA.NxEnd y → M.cornerFace y = S.face i → S.cut.cornerFace y ≠ S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) (S.nxP o i) := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hPQ : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans (VFCurve.face_nxP o i).symm)
  refine wk_gl1 (T := fun v => CA.IsCutC (M.α v)) hPQ (fun v hv hQv hvP hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, h2, h3⟩ := CA.mark_side hS hvf hv hvP hH
  exact hno _ h1 h2 h3

/-- 插入的前一半：洞 `o` 上走进 `S.face i`，第一个切口角是该半里的弧端角 `y`。 -/
private lemma walk_ins1 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) y := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hQY : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α y) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans hyf.symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl2 (T := fun v => CA.IsCutC (M.α v)) (VFCurve.nxP_ne_nxQ hS o i) hQY hY hYP
    (fun v hv hQv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']

/-- 插入的后一半：从弧端角 `y` 出发（`M.σ y`），第一个切口角是出口 `nxP o i`。 -/
private lemma walk_ins2 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (M.σ y) (S.nxP o i) := by
  rw [σ_eq_φα, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hYP : M.φ.SameCycle (M.α y) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 (hyf.trans (VFCurve.face_nxP o i).symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP' : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl3 (T := fun v => CA.IsCutC (M.α v)) hYP hY hYP' (fun v hv hYv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hYv).symm.trans hyf
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']

/-! ### 两个洞 -/

private lemma eS_cases : CA.eS = 0 ∨ CA.eS = 1 := by have := CA.eS_le; omega

private lemma eE_cases : CA.eE = 0 ∨ CA.eE = 1 := by have := CA.eE_le; omega

private lemma eS_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.inC 0)) : CA.eS = 0 := by
  unfold eS
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl

private lemma eE_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.outC (Fin.last CA.m))) : CA.eE = 0 := by
  unfold eE
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl

private lemma hyZ_L (hS : S.IsSimple) : S.cut.cornerFace (CA.arc.inC 0) = S.hole CA.oL :=
  CA.arc.start.trans (CA.bL_eq_hole hS)

private lemma hyZ_R (hS : S.IsSimple) :
    S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole (!CA.oL) :=
  CA.arc.stop.trans (CA.bR_eq_hole hS)

/-- 左洞的一步（`t < n`，或 `t = n` 而左端角是 `S` 的切口角）。 -/
private lemma L_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eS = 1) :
    CA.WalkTo (S.cut.σ (S.holeC CA.oL CA.pL t)) (S.holeC CA.oL CA.pL (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL t, VFCurve.holeC_succ_eq_nxP (S := S) CA.oL CA.pL t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · have he := CA.eS_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_inC_zero hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm
  · rw [CA.arc.stop, ← CA.bL_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ.symm

/-- 右洞的一步（`t < n`，或 `t = n` 而右端角是 `S` 的切口角）。 -/
private lemma R_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eE = 1) :
    CA.WalkTo (S.cut.σ (S.holeC (!CA.oL) CA.pR t)) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR t,
    VFCurve.holeC_succ_eq_nxP (S := S) (!CA.oL) CA.pR t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · rw [CA.arc.start, ← CA.bR_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ
  · have he := CA.eE_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_outC_last hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm

/-! ### 十条 `Next` -/

/-- 沿弧：`a.inC k` 之后是 `a.inC (k+1)`。 -/
theorem next_inC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.inC (k : Fin (CA.m + 1))) (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hsc := (M.face_eq_iff _ _).1 hsame
  have h0 := (Perm.SameCycle.refl M.φ (M.α (CA.arc.outC (k : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_inC, VFCurve.cut_σ_of_ne (notS_of_face hnS), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · have e : v = M.α (CA.arc.outC (k : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc
  · exact (hvu (by rw [← h, α_α'])).elim

/-- 沿弧另一侧：`a.outC (k+1)` 之后是 `a.outC k`。 -/
theorem next_outC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.outC ((k + 1 : ℕ) : Fin (CA.m + 1))) (CA.arc.outC (k : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hnS1 : ∀ i, M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) ≠ S.face i :=
    fun i h => hnS i (hsame.trans h)
  have hsc := ((M.face_eq_iff _ _).1 hsame).symm
  have h0 :=
    (Perm.SameCycle.refl M.φ (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_outC, VFCurve.cut_σ_of_ne (notS_of_face hnS1), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm.trans hsame.symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · exact (hvu (by rw [← h, α_α'])).elim
  · have e : v = M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc

/-- 左洞：`a.outC 0` 之后是左洞上的第一个切口角。 -/
theorem next_L_first (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (CA.arc.outC 0) (S.holeC CA.oL CA.pL CA.eS) := by
  unfold Next
  rw [CA.disc_σ_outC]
  rcases CA.eS_cases with he | he
  · have hns := CA.inC_zero_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inl rfl, hns⟩ (CA.cornerFace_inC_zero hS) (CA.hyZ_L hS)
  · have hn : 0 < n := by unfold lenL at h; omega
    rw [CA.inC_zero_eq_holeC hS he, he]
    exact CA.L_walk hS (t := 0) (Or.inl hn)

/-- 左洞上没有别的切口角时：`a.outC 0` 之后是 `a.inC 0`。 -/
theorem next_L_empty (hS : S.IsSimple) (h : CA.lenL = 0) :
    CA.Next (CA.arc.outC 0) (CA.arc.inC 0) := by
  have he : CA.eS = 1 := by have := CA.eS_le; unfold lenL at h; omega
  have hn : n = 0 := by have := CA.eS_le; unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_outC]
  have hw := CA.L_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.inC_zero_eq_holeC hS he] at hw
  exact hw

theorem next_L_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t < n) :
    CA.Next (S.holeC CA.oL CA.pL t) (S.holeC CA.oL CA.pL (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS h1 h2.le)]
  exact CA.L_walk hS (Or.inl h2)

theorem next_L_last (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (S.holeC CA.oL CA.pL n) (CA.arc.inC 0) := by
  have heS : CA.eS ≤ n := by unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS heS le_rfl)]
  rcases CA.eS_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inl rfl, CA.inC_zero_not_S he⟩ (CA.cornerFace_inC_zero hS)
      (CA.hyZ_L hS)
  · have hw := CA.L_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.inC_zero_eq_holeC hS he] at hw
    exact hw

/-- 右洞：`a.inC last` 之后是右洞上的第一个切口角。 -/
theorem next_R_first (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (S.holeC (!CA.oL) CA.pR CA.eE) := by
  unfold Next
  rw [CA.disc_σ_inC]
  rcases CA.eE_cases with he | he
  · have hns := CA.outC_last_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inr rfl, hns⟩ (CA.cornerFace_outC_last hS) (CA.hyZ_R hS)
  · have hn : 0 < n := by unfold lenR at h; omega
    rw [CA.outC_last_eq_holeC hS he, he]
    exact CA.R_walk hS (t := 0) (Or.inl hn)

theorem next_R_empty (hS : S.IsSimple) (h : CA.lenR = 0) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (CA.arc.outC (Fin.last CA.m)) := by
  have he : CA.eE = 1 := by have := CA.eE_le; unfold lenR at h; omega
  have hn : n = 0 := by have := CA.eE_le; unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_inC]
  have hw := CA.R_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.outC_last_eq_holeC hS he] at hw
  exact hw

theorem next_R_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t < n) :
    CA.Next (S.holeC (!CA.oL) CA.pR t) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS h1 h2.le)]
  exact CA.R_walk hS (Or.inl h2)

theorem next_R_last (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (S.holeC (!CA.oL) CA.pR n) (CA.arc.outC (Fin.last CA.m)) := by
  have heE : CA.eE ≤ n := by unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS heE le_rfl)]
  rcases CA.eE_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inr rfl, CA.outC_last_not_S he⟩ (CA.cornerFace_outC_last hS)
      (CA.hyZ_R hS)
  · have hw := CA.R_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.outC_last_eq_holeC hS he] at hw
    exact hw

end CylArc


end CMap

end GNW
