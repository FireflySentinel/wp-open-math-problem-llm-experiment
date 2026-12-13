module

public import GNW.DiscLinkOfDigraph

@[expose] public section

/-!
# PROOF.md 5.5 的翻转：度数分析（抽象形式）

有向子图 `E`（每点入度、出度至多 1）与一列 `E` 中的边 `u j → v j`（`j ≤ t`，`u` 在 `0..t` 上互异）。
翻转：删去 `u j → v j`（`j < t`），插入 `u (j+1) → v j`（`j < t`；`u (j+1) = v j` 时是占位环，不插入）。

* `flipR E u v t`：翻转后的有向子图。
* `flip_in_iff`、`flip_out_iff`：入弧、出弧的刻画（与 `E` 相同，除去占位环处与 `u 0` 的出弧）。
* `flip_in_unique`：入度至多 1；`flip_out_unique`：出度至多 1，除了 `u t` 的两条出弧 `v t`、`v (t-1)`。
* `flip_bal`：`u 0`、`u t` 以外，`E` 中入出平衡的点仍平衡；`flip_end`：有入弧的点没有出弧，若在 `E` 中如此
  （`u 0`、`u t` 处另由 `E` 中无入弧给出）。

负盘（PROOF.md：删 `g_1 … g_t`）就是对反向的 `E` 与倒序的边列用同一构造。
-/

namespace GNW.FiveFlip

variable {V : Type*}

/-- 翻转后的有向子图。 -/
def flipR (E : V → V → Prop) (u v : ℕ → V) (t : ℕ) (a b : V) : Prop :=
  (E a b ∧ ∀ j < t, a ≠ u j) ∨ ∃ j < t, a = u (j + 1) ∧ b = v j ∧ u (j + 1) ≠ v j

variable {E : V → V → Prop} {u v : ℕ → V} {t : ℕ}
  (hout : ∀ a b c, E a b → E a c → b = c)
  (hin : ∀ a b c, E a c → E b c → a = b)
  (hE : ∀ j ≤ t, E (u j) (v j))
  (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)

include hin hE hu in
lemma v_inj {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (h : v i = v j) : i = j :=
  hu i hi j hj (hin _ _ _ (hE i hi) (h ▸ hE j hj))

include hout hin hE hu in
/-- 入弧：有翻转入弧当且仅当有 `E` 入弧且不是占位环的点。 -/
lemma flip_in_iff (c : V) :
    (∃ x, flipR E u v t x c) ↔ (∃ x, E x c) ∧ ¬ ∃ j < t, c = v j ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨x, ⟨hxc, hx⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨x, hxc⟩, ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact hx j hj (hin _ _ _ hxc (hE j hj.le))
    · refine ⟨⟨u j, hE j hj.le⟩, ?_⟩
      rintro ⟨j', hj', he, hl⟩
      have := v_inj hin hE hu hj.le hj'.le he
      subst this
      exact hne hl
  · rintro ⟨⟨x, hxc⟩, hnl⟩
    by_cases hx : ∀ j < t, x ≠ u j
    · exact ⟨x, Or.inl ⟨hxc, hx⟩⟩
    · push Not at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hc : c = v j := hout _ _ _ hxc (hE j hj.le)
      subst hc
      exact ⟨u (j + 1), Or.inr ⟨j, hj, rfl, rfl, fun h => hnl ⟨j, hj, rfl, h⟩⟩⟩

include hE hu in
/-- 出弧：有翻转出弧当且仅当有 `E` 出弧、不是 `u 0`、也不是 `t` 之前的占位环。 -/
lemma flip_out_iff (ht : 1 ≤ t) (a : V) :
    (∃ w, flipR E u v t a w) ↔
      (∃ w, E a w) ∧ a ≠ u 0 ∧ ¬ ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨w, ⟨haw, ha⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨w, haw⟩, ha 0 (by omega), ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact ha (j + 1) hj rfl
    · refine ⟨⟨v (j + 1), hE (j + 1) (by omega)⟩, fun h => ?_, ?_⟩
      · have := hu (j + 1) (by omega) 0 (by omega) h
        omega
      · rintro ⟨j', hj', he, hl⟩
        have := hu (j + 1) (by omega) (j' + 1) (by omega) he
        have hjj : j = j' := by omega
        subst hjj
        exact hne hl
  · rintro ⟨⟨w, haw⟩, ha0, hnl⟩
    by_cases ha : ∀ j < t, a ≠ u j
    · exact ⟨w, Or.inl ⟨haw, ha⟩⟩
    · push Not at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hi0 : i ≠ 0 := fun h => ha0 (by rw [h])
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨v j, Or.inr ⟨j, by omega, rfl, rfl, fun h => hnl ⟨j, hi, rfl, h⟩⟩⟩

include hout hin hE hu in
/-- 入度至多 1。 -/
lemma flip_in_unique {a b c : V} (ha : flipR E u v t a c) (hb : flipR E u v t b c) : a = b := by
  rcases ha with ⟨hac, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hb with ⟨hbc, hb⟩ | ⟨j', hj', rfl, hc, -⟩
  · exact hin _ _ _ hac hbc
  · exact absurd (hin _ _ _ hac (hc ▸ hE j' hj'.le)) (ha j' hj')
  · exact absurd (hin _ _ _ hbc (hE j hj.le)) (hb j hj)
  · rw [v_inj hin hE hu hj.le hj'.le hc]

include hout hE hu in
/-- 出度至多 1，除了 `u t` 的两条出弧 `v t`、`v (t-1)`。 -/
lemma flip_out_unique {a b c : V} (hb : flipR E u v t a b) (hc : flipR E u v t a c) :
    b = c ∨ (a = u t ∧ ((b = v t ∧ c = v (t - 1)) ∨ (b = v (t - 1) ∧ c = v t))) := by
  rcases hb with ⟨hab, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hc with ⟨hac, ha'⟩ | ⟨j', hj', he, rfl, -⟩
  · exact Or.inl (hout _ _ _ hab hac)
  · have ht : j' + 1 = t := by
      by_contra hne
      exact ha (j' + 1) (by omega) he
    subst ht
    exact Or.inr ⟨he, Or.inl ⟨hout _ _ _ hab (he ▸ hE (j' + 1) le_rfl), by simp⟩⟩
  · have ht : j + 1 = t := by
      by_contra hne
      exact ha' (j + 1) (by omega) rfl
    subst ht
    exact Or.inr ⟨rfl, Or.inr ⟨by simp, hout _ _ _ hac (hE (j + 1) le_rfl)⟩⟩
  · have := hu (j + 1) (by omega) (j' + 1) (by omega) he
    have hjj : j = j' := by omega
    subst hjj
    exact Or.inl rfl

include hout hin hE hu in
/-- 入出平衡：`u 0`、`u t` 以外，`E` 中入出平衡的点仍平衡。 -/
lemma flip_bal (ht : 1 ≤ t) {a : V} (ha0 : a ≠ u 0) (hat : a ≠ u t)
    (hbal : (∃ x, E x a) ↔ ∃ w, E a w) :
    (∃ x, flipR E u v t x a) ↔ ∃ w, flipR E u v t a w := by
  rw [flip_in_iff hout hin hE hu, flip_out_iff hE hu ht, hbal]
  have hL : (∃ j < t, a = v j ∧ u (j + 1) = v j) ↔
      ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
    constructor
    · rintro ⟨j, hj, rfl, hl⟩
      refine ⟨j, ?_, hl.symm, hl⟩
      by_contra h
      have : j + 1 = t := by omega
      subst this
      exact hat hl.symm
    · rintro ⟨j, hj, rfl, hl⟩
      exact ⟨j, by omega, hl, hl⟩
  rw [hL]
  tauto

include hout hin hE hu in
/-- 有翻转入弧的点没有翻转出弧，若它在 `E` 中如此；`u 0`、`u t` 在 `E` 中没有入弧时也成立。 -/
lemma flip_end (ht : 1 ≤ t) {c : V} (hend : (∃ x, E x c) → ∀ w, ¬ E c w)
    (hc : ∃ x, flipR E u v t x c) (w : V) : ¬ flipR E u v t c w := by
  intro hcw
  have h1 := ((flip_in_iff hout hin hE hu c).1 hc).1
  have h2 := ((flip_out_iff hE hu ht c).1 ⟨w, hcw⟩).1
  obtain ⟨w', hw'⟩ := h2
  exact hend h1 w' hw'

include hout hin hE hu in
/-- `u 0` 在 `E` 中没有入弧时，翻转后没有任何弧。 -/
lemma flip_u0 (ht : 1 ≤ t) (hx : ∀ x, ¬ E x (u 0)) :
    (∀ w, ¬ flipR E u v t (u 0) w) ∧ ∀ x, ¬ flipR E u v t x (u 0) := by
  refine ⟨fun w hw => ((flip_out_iff hE hu ht (u 0)).1 ⟨w, hw⟩).2.1 rfl, fun x hx' => ?_⟩
  obtain ⟨⟨y, hy⟩, -⟩ := (flip_in_iff hout hin hE hu (u 0)).1 ⟨x, hx'⟩
  exact hx y hy

include hout hin hE hu in
/-- `u t` 在 `E` 中没有入弧时，翻转后没有入弧，恰有两条出弧 `v t`、`v (t-1)`（二者不同）。 -/
lemma flip_ut (ht : 1 ≤ t) (hy : ∀ x, ¬ E x (u t)) :
    (∀ x, ¬ flipR E u v t x (u t)) ∧ flipR E u v t (u t) (v t) ∧
      flipR E u v t (u t) (v (t - 1)) ∧ v t ≠ v (t - 1) ∧
      ∀ w, flipR E u v t (u t) w → w = v t ∨ w = v (t - 1) := by
  have hne_u : ∀ j < t, u t ≠ u j := fun j hj h => by
    have := hu t le_rfl j hj.le h
    omega
  have hloop : u (t - 1 + 1) ≠ v (t - 1) := by
    rw [show t - 1 + 1 = t by omega]
    intro h
    exact hy (u (t - 1)) (h ▸ hE (t - 1) (by omega))
  have h1 : flipR E u v t (u t) (v t) := Or.inl ⟨hE t le_rfl, hne_u⟩
  have h2 : flipR E u v t (u t) (v (t - 1)) :=
    Or.inr ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega], rfl, hloop⟩
  refine ⟨fun x hx => ?_, h1, h2, fun h => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨y, hy'⟩, -⟩ := (flip_in_iff hout hin hE hu (u t)).1 ⟨x, hx⟩
    exact hy y hy'
  · have := v_inj hin hE hu le_rfl (by omega) h
    omega
  · rcases flip_out_unique hout hE hu hw h1 with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl h
    · rcases flip_out_unique hout hE hu hw h2 with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
      · exact Or.inr h'
      · exact Or.inl h'
      · exact Or.inr h'
    · exact Or.inr h

end GNW.FiveFlip
