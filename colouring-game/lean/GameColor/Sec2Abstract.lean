module

public import GameColor.Game

@[expose] public section

/-!
# 第 2 节（抽象部分）：对合配对策略

图 G 有对合自同构 τ，唯一不动点 p；颜色 Fin (2s+1) 上有对合 cswap s，唯一不动色 0，
其余 2s 色配成 s 对。Alice 先在 p 用 0，之后 Bob 在 v 用 c，Alice 就在 τ v 用 cswap s c。
若每个点满足 Pairing.local_cond，则任何时刻未染点都有可用色，Alice 必胜。
-/

namespace GameColor.Sec2

open Finset

/-! ### 颜色对合 -/

/-- 颜色 0 不动，2j+1 与 2j+2 互换。 -/
def cswap (s : ℕ) (c : Fin (2 * s + 1)) : Fin (2 * s + 1) :=
  ⟨if c.val = 0 then 0 else if c.val % 2 = 1 then c.val + 1 else c.val - 1, by
    have := c.isLt; split_ifs <;> omega⟩

lemma cswap_val (s : ℕ) (c : Fin (2 * s + 1)) :
    (cswap s c).val =
      if c.val = 0 then 0 else if c.val % 2 = 1 then c.val + 1 else c.val - 1 := rfl

@[simp] lemma cswap_cswap (s : ℕ) (c : Fin (2 * s + 1)) : cswap s (cswap s c) = c := by
  apply Fin.ext
  have hc := c.isLt
  rw [cswap_val, cswap_val]
  by_cases h0 : c.val = 0
  · rw [ite_eq_left h0, ite_eq_left rfl, h0]
  · by_cases h1 : c.val % 2 = 1
    · have e1 : c.val + 1 ≠ 0 := by omega
      have e2 : ¬ (c.val + 1) % 2 = 1 := by omega
      rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right e1, ite_eq_right e2]; omega
    · have e1 : c.val - 1 ≠ 0 := by omega
      have e2 : (c.val - 1) % 2 = 1 := by omega
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right e1, ite_eq_left e2]; omega

@[simp] lemma cswap_zero (s : ℕ) : cswap s 0 = 0 := by
  apply Fin.ext; rw [cswap_val]; simp

lemma cswap_ne_self (s : ℕ) {c : Fin (2 * s + 1)} (hc : c ≠ 0) : cswap s c ≠ c := by
  intro h
  apply hc
  have h2 := congrArg Fin.val h
  rw [cswap_val] at h2
  apply Fin.ext
  have := c.isLt
  rw [Fin.val_zero]
  split_ifs at h2 <;> omega

/-- 色对编号：2j+1 与 2j+2 的编号都是 j。 -/
def cidx {s : ℕ} (c : Fin (2 * s + 1)) : ℕ := (c.val - 1) / 2

lemma cidx_cswap (s : ℕ) (c : Fin (2 * s + 1)) : cidx (cswap s c) = cidx c := by
  unfold cidx; rw [cswap_val]; split_ifs <;> omega

/-! ### 部分着色与合法着 -/

variable {V : Type*}

/-- 已染部分是正常着色。 -/
def Proper (G : SimpleGraph V) {k : ℕ} (f : V → Option (Fin k)) : Prop :=
  ∀ v w c, G.Adj v w → f v = some c → f w ≠ some c

variable [DecidableEq V]

lemma proper_update {G : SimpleGraph V} {k : ℕ} {f : V → Option (Fin k)} {v : V} {c : Fin k}
    (hf : Proper G f) (hl : Legal G k f v c) : Proper G (Function.update f v (some c)) := by
  intro x y d hxy hx hy
  rw [Function.update_apply] at hx hy
  split_ifs at hx hy with h1 h2 h2
  · exact G.ne_of_adj hxy (h1.trans h2.symm)
  · subst h1; cases hx; exact hl.2 y hxy hy
  · subst h2; cases hy; exact hl.2 x hxy.symm hx
  · exact hf x y d hxy hx hy

/-! ### 配对数据 -/

/-- 第 2 节所需的全部图结构。local_cond 的第一种是组内点（不邻 p，邻点都邻 p，故永远可用 0）；
第二种是块内点：除 p、τ u 外，邻点或在同侧集 A 中（A 中不同两点 a, a' 满足 a ~ τ a'），
或在少于 s 个 τ 轨道 {r, τ r}（r ∈ R）中。 -/
structure Pairing (G : SimpleGraph V) (s : ℕ) where
  τ : V → V
  τ_τ : ∀ v, τ (τ v) = v
  τ_adj : ∀ {v w}, G.Adj v w → G.Adj (τ v) (τ w)
  p : V
  τ_eq_self : ∀ v, τ v = v ↔ v = p
  local_cond : ∀ u, u ≠ p →
    (¬ G.Adj u p ∧ ∀ w, G.Adj u w → G.Adj w p) ∨
    (G.Adj u p ∧ ∃ (A : V → Prop) (R : Finset V), R.card < s ∧
       (∀ a a', A a → A a' → a ≠ a' → G.Adj a (τ a')) ∧
       ∀ w, G.Adj u w → w = p ∨ w = τ u ∨ A w ∨ ∃ r ∈ R, w = r ∨ w = τ r)

namespace Pairing

variable {G : SimpleGraph V} {s : ℕ} (P : Pairing G s)

omit [DecidableEq V] in
lemma τ_p : P.τ P.p = P.p := (P.τ_eq_self _).2 rfl

omit [DecidableEq V] in
lemma adj_p_of_adj_τ {v : V} (h : G.Adj v (P.τ v)) : G.Adj v P.p := by
  have hvp : v ≠ P.p := by
    rintro rfl; rw [P.τ_p] at h; exact G.irrefl h
  rcases P.local_cond v hvp with ⟨-, hall⟩ | ⟨hp, -⟩
  · have := P.τ_adj (hall _ h); rwa [P.τ_τ, P.τ_p] at this
  · exact hp

/-- 每轮结束（轮到 Bob）时的不变量。 -/
def Inv (f : V → Option (Fin (2 * s + 1))) : Prop :=
  f P.p = some 0 ∧ (∀ v, f (P.τ v) = (f v).map (cswap s)) ∧ Proper G f

omit [DecidableEq V] in
/-- 在不变量下，每个未染点都有可用色。 -/
lemma exists_legal {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) {u : V}
    (hu : f u = none) : ∃ c, Legal G (2 * s + 1) f u c := by
  obtain ⟨hp, hsym, hprop⟩ := hf
  have hup : u ≠ P.p := by rintro rfl; rw [hp] at hu; cases hu
  rcases P.local_cond u hup with ⟨-, hall⟩ | ⟨-, A, R, hR, hA, hcov⟩
  · exact ⟨0, hu, fun w hw hw0 => hprop w P.p 0 (hall w hw) hw0 hp⟩
  · set T : Finset ℕ := R.image (fun r => cidx ((f r).getD 0)) with hT
    have hTc : T.card < (Finset.range s).card := by
      rw [Finset.card_range]; exact lt_of_le_of_lt Finset.card_image_le hR
    obtain ⟨j, hjs, hjT⟩ := Finset.exists_mem_notMem_of_card_lt_card hTc
    rw [Finset.mem_range] at hjs
    let c1 : Fin (2 * s + 1) := ⟨2 * j + 1, by omega⟩
    let c2 : Fin (2 * s + 1) := ⟨2 * j + 2, by omega⟩
    have hc1 : cidx c1 = j := by simp only [cidx, c1]; omega
    have hc2 : cidx c2 = j := by simp only [cidx, c2]; omega
    have hc10 : c1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [c1] at this
    have hc20 : c2 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [c2] at this
    have hsw : cswap s c2 = c1 := by
      apply Fin.ext; rw [cswap_val]; simp only [c1, c2]; split_ifs <;> omega
    have key : ∀ w c, G.Adj u w → f w = some c → c ≠ 0 → cidx c = j → A w := by
      intro w c hw hwc hc0 hcj
      rcases hcov w hw with rfl | rfl | hAw | ⟨r, hr, rfl | rfl⟩
      · rw [hp] at hwc; cases hwc; exact absurd rfl hc0
      · rw [hsym, hu] at hwc; cases hwc
      · exact hAw
      · exfalso; apply hjT; rw [hT, Finset.mem_image]
        exact ⟨_, hr, by rw [hwc]; simpa using hcj⟩
      · exfalso; apply hjT
        rw [hsym] at hwc
        cases hfr : f r with
        | none => rw [hfr] at hwc; cases hwc
        | some d =>
          rw [hfr] at hwc
          simp only [Option.map_some, Option.some.injEq] at hwc
          rw [hT, Finset.mem_image]
          refine ⟨r, hr, ?_⟩
          rw [hfr, Option.getD_some, ← hcj, ← hwc, cidx_cswap]
    by_contra hno
    have h1 : ¬ Legal G (2 * s + 1) f u c1 := fun h => hno ⟨c1, h⟩
    have h2 : ¬ Legal G (2 * s + 1) f u c2 := fun h => hno ⟨c2, h⟩
    simp only [Legal, hu, true_and, not_forall, not_not] at h1 h2
    obtain ⟨w1, hw1, hf1⟩ := h1
    obtain ⟨w2, hw2, hf2⟩ := h2
    have hA1 := key w1 c1 hw1 hf1 hc10 hc1
    have hA2 := key w2 c2 hw2 hf2 hc20 hc2
    have hne : w1 ≠ w2 := by
      rintro rfl
      rw [hf1, Option.some.injEq] at hf2
      have := congrArg Fin.val hf2
      simp [c1, c2] at this
    have hadj := hA w1 w2 hA1 hA2 hne
    have h3 : f (P.τ w2) = some c1 := by rw [hsym, hf2, Option.map_some, hsw]
    exact hprop w1 (P.τ w2) c1 hadj hf1 h3

omit [DecidableEq V] in
lemma ne_p_of_legal {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) {v : V}
    {c : Fin (2 * s + 1)} (hl : Legal G (2 * s + 1) f v c) : v ≠ P.p := by
  rintro rfl
  have := hl.1
  rw [hf.1] at this
  cases this

/-- Alice 的应手 (τ v, cswap c) 合法。 -/
lemma legal_response {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) {v : V}
    {c : Fin (2 * s + 1)} (hl : Legal G (2 * s + 1) f v c) :
    Legal G (2 * s + 1) (Function.update f v (some c)) (P.τ v) (cswap s c) := by
  have hvp := P.ne_p_of_legal hf hl
  obtain ⟨hp, hsym, hprop⟩ := hf
  have hτv : P.τ v ≠ v := fun h => hvp ((P.τ_eq_self v).1 h)
  refine ⟨?_, ?_⟩
  · rw [Function.update_of_ne hτv, hsym, hl.1]; rfl
  · intro w hw hwc
    by_cases hwv : w = v
    · subst hwv
      rw [Function.update_self] at hwc
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hl.2 P.p (P.adj_p_of_adj_τ hw.symm) hp
      exact cswap_ne_self s hc0 (Option.some_inj.1 hwc).symm
    · rw [Function.update_of_ne hwv] at hwc
      have h1 : f (P.τ w) = some c := by rw [hsym, hwc, Option.map_some, cswap_cswap]
      have h2 : G.Adj v (P.τ w) := by
        have := P.τ_adj hw; rw [P.τ_τ] at this; exact this
      exact hl.2 _ h2 h1

/-- 一轮（Bob 着、Alice 应）之后的着色。 -/
def step (f : V → Option (Fin (2 * s + 1))) (v : V) (c : Fin (2 * s + 1)) :
    V → Option (Fin (2 * s + 1)) :=
  Function.update (Function.update f v (some c)) (P.τ v) (some (cswap s c))

lemma inv_step {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) {v : V}
    {c : Fin (2 * s + 1)} (hl : Legal G (2 * s + 1) f v c) : P.Inv (P.step f v c) := by
  have hr := P.legal_response hf hl
  have hvp := P.ne_p_of_legal hf hl
  obtain ⟨hp, hsym, hprop⟩ := hf
  have hτv : P.τ v ≠ v := fun h => hvp ((P.τ_eq_self v).1 h)
  have hτvp : P.τ v ≠ P.p := fun h => hvp (by rw [← P.τ_τ v, h, P.τ_p])
  refine ⟨?_, ?_, proper_update (proper_update hprop hl) hr⟩
  · rw [step, Function.update_of_ne hτvp.symm, Function.update_of_ne hvp.symm, hp]
  · intro x
    unfold step
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self, Function.update_of_ne hτv.symm, Function.update_self,
        Option.map_some]
    · by_cases hxτ : x = P.τ v
      · subst hxτ
        rw [P.τ_τ, Function.update_self, Function.update_of_ne hτv.symm, Function.update_self,
          Option.map_some, cswap_cswap]
      · have h1 : P.τ x ≠ P.τ v := fun h => hxv (by rw [← P.τ_τ x, h, P.τ_τ])
        have h2 : P.τ x ≠ v := fun h => hxτ (by rw [← h, P.τ_τ])
        rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne hxτ,
          Function.update_of_ne hxv, hsym]

/-- Bob 刚走完一着（尚未应手）时，每个未染点也都有可用色。 -/
lemma exists_legal_after_bob {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) {v : V}
    {c : Fin (2 * s + 1)} (hl : Legal G (2 * s + 1) f v c) {u : V}
    (hu : Function.update f v (some c) u = none) :
    ∃ d, Legal G (2 * s + 1) (Function.update f v (some c)) u d := by
  by_cases huτ : u = P.τ v
  · subst huτ; exact ⟨_, P.legal_response hf hl⟩
  · have hu' : P.step f v c u = none := by rw [step, Function.update_of_ne huτ]; exact hu
    obtain ⟨d, -, hd2⟩ := P.exists_legal (P.inv_step hf hl) hu'
    refine ⟨d, hu, fun w hw hwd => ?_⟩
    by_cases hwτ : w = P.τ v
    · subst hwτ; rw [(P.legal_response hf hl).1] at hwd; cases hwd
    · exact hd2 w hw (by rw [step, Function.update_of_ne hwτ]; exact hwd)

/-- 一轮之后未染点个数严格减少。 -/
lemma card_step_lt [Fintype V] {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) {v : V}
    {c : Fin (2 * s + 1)} (hl : Legal G (2 * s + 1) f v c) :
    (uncol (P.step f v c)).card < (uncol f).card :=
  lt_trans (card_uncol_update_lt (cswap s c) (P.legal_response hf hl).1)
    (card_uncol_update_lt c hl.1)

/-- 开局：Alice 在 p 用 0 之后不变量成立。 -/
lemma inv_init : P.Inv (Function.update (empty (2 * s + 1)) P.p (some 0)) := by
  refine ⟨Function.update_self _ _ _, fun x => ?_, proper_update (fun _ _ _ _ h => by
    simp [empty] at h) ⟨rfl, fun _ _ h => by simp [empty] at h⟩⟩
  by_cases hx : x = P.p
  · subst hx; rw [P.τ_p, Function.update_self, Option.map_some, cswap_zero]
  · have : P.τ x ≠ P.p := fun h => hx (by rw [← P.τ_τ x, h, P.τ_p])
    rw [Function.update_of_ne this, Function.update_of_ne hx]; rfl

/-- 轮到 Bob 且不变量成立时，Alice 必胜。 -/
theorem aliceWins_bob [Fintype V] {f : V → Option (Fin (2 * s + 1))} (hf : P.Inv f) :
    AliceWins G (2 * s + 1) .bob f := by
  suffices H : ∀ N, ∀ f : V → Option (Fin (2 * s + 1)), (uncol f).card ≤ N → P.Inv f →
      AliceWins G (2 * s + 1) .bob f from H _ f le_rfl hf
  intro N
  induction N with
  | zero =>
    intro f hN _
    refine AliceWins.done (fun v hv => ?_)
    have hv' : v ∈ uncol f := by simp [uncol, hv]
    have := Finset.card_pos.mpr ⟨v, hv'⟩
    omega
  | succ N ih =>
    intro f hN hf
    by_cases hfull : ∀ v, f v ≠ none
    · exact AliceWins.done hfull
    push Not at hfull
    obtain ⟨u, hu⟩ := hfull
    obtain ⟨c, hc⟩ := P.exists_legal hf hu
    refine AliceWins.bob ⟨u, c, hc⟩ (fun v c hl => ?_)
    refine AliceWins.alice (P.τ v) (cswap s c) (P.legal_response hf hl) ?_
    exact ih (P.step f v c) (by have := P.card_step_lt hf hl; omega) (P.inv_step hf hl)

include P in
/-- 对合配对策略：有 Pairing 数据时，用 2s+1 色 Alice 必胜。 -/
theorem aliceWinsGame [Fintype V] : AliceWinsGame G (2 * s + 1) :=
  AliceWins.alice P.p 0 ⟨rfl, fun _ _ h => by simp [empty] at h⟩ (P.aliceWins_bob P.inv_init)

end Pairing

end GameColor.Sec2
