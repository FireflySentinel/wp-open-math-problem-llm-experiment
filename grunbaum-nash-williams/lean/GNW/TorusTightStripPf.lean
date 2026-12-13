module

public import GNW.TorusTightRows

@[expose] public section

/-!
# 紧围线：带上的握手（证明）

`exists_strip_pf`：第 `v` 层分界点 `(o, z)` 的一个高侧角与第 `v+1` 层分界点 `(o', z')` 的一个
低侧角在同一个普覆面里。

反证。`(o, z)` 处高侧角 `σ^j o`（`j < m`）上 `g` 的值从 `g (o, z)`（真）变到
`g (σ^m o, z) = g (α (rowPrev o), z)`（假），变化次数为奇数。每个普覆面上 `g` 变的角数为偶数；
`g` 变的角只在分界点，而高 `v+1` 的分界点角只在 `(o, z)` 或 `(o', z')`。若两者不同面，
按所在普覆面分组后每组都是某个面上全部 `g` 变的角，各组为偶数，矛盾。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

/-! ### `ZMod 2` 上的计数 -/

private lemma strip_two (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma strip_ind_xor (p q : Prop) [Decidable p] [Decidable q] [Decidable (¬(p ↔ q))] :
    (if ¬(p ↔ q) then (1 : ZMod 2) else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_true hp hq)
    rw [if_neg h, if_pos hp, if_pos hq]
    exact (strip_two 1).symm
  · have h : ¬(p ↔ q) := fun h => hq (h.1 hp)
    rw [if_pos h, if_pos hp, if_neg hq, add_zero]
  · have h : ¬(p ↔ q) := fun h => hp (h.2 hq)
    rw [if_pos h, if_neg hp, if_pos hq, zero_add]
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_false hp hq)
    rw [if_neg h, if_neg hp, if_neg hq, add_zero]

private lemma strip_tele (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f j + f (j + 1)) = f 0 + f n := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact (strip_two _).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination strip_two (f n)

/-- 从真变到假的 `0/1` 序列，变化处的个数为奇数。 -/
private lemma strip_card_odd (b : ℕ → Prop) (n : ℕ) (hb0 : b 0) (hbn : ¬ b n) (S : Finset ℕ)
    (hS : ∀ j, j ∈ S ↔ j < n ∧ ¬(b j ↔ b (j + 1))) : ((S.card : ℕ) : ZMod 2) = 1 := by
  classical
  have hSe : S = (Finset.range n).filter fun j => ¬(b j ↔ b (j + 1)) := by
    ext j; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  calc ∑ j ∈ Finset.range n, (if ¬(b j ↔ b (j + 1)) then (1 : ZMod 2) else 0)
      = ∑ j ∈ Finset.range n, ((fun i => if b i then (1 : ZMod 2) else 0) j +
          (fun i => if b i then (1 : ZMod 2) else 0) (j + 1)) :=
        Finset.sum_congr rfl fun j _ => strip_ind_xor _ _
    _ = (fun i => if b i then (1 : ZMod 2) else 0) 0 +
          (fun i => if b i then (1 : ZMod 2) else 0) n := strip_tele _ n
    _ = 1 := by simp [hb0, hbn]

/-! ### 普覆面上 `g` 变的角数为偶数 -/

/-- 固定普覆面（面 `Fc`，位置 `K + G e`）：角 `(σ⁻¹ e, K + G e)` 处 `g` 变的个数为偶数。 -/
private lemma strip_face_even (Fc : M.Face) (K : ℤ × ℤ) (S : Finset D)
    (hS : ∀ e, e ∈ S ↔ M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :
    ((S.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hSe : S = Finset.univ.filter fun e =>
      M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)) := by
    ext e; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  have h1 : ∀ e : D, (if (M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)))
      then (1 : ZMod 2) else 0) =
      (if M.face e = Fc then (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) +
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      exact (if_congr (and_iff_right hf) rfl rfl).trans (strip_ind_xor _ _)
    · have h : ¬(M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :=
        fun h => hf h.1
      rw [if_neg h, if_neg hf, if_neg hf, add_zero]
  have h2 : ∀ e : D,
      (if M.face (M.φ e) = Fc then
        (if T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) then (1 : ZMod 2) else 0) else 0) =
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    have hs : M.σ.symm (M.φ e) = M.α e := by
      rw [M.φ_apply, Equiv.symm_apply_apply]
    have hgα : T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) ↔ T.g (e, K + T.G e) := by
      rw [hs, T.hG, ← add_assoc]
      exact T.g_α (e, K + T.G e)
    rw [M.face_φ]
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      by_cases hg : T.g (e, K + T.G e)
      · rw [if_pos (hgα.2 hg), if_pos hg]
      · rw [if_neg (fun h => hg (hgα.1 h)), if_neg hg]
    · rw [if_neg hf, if_neg hf]
  have h3 : ∑ e, (if M.face e = Fc then
        (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) =
      ∑ e, (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    rw [← Equiv.sum_comp M.φ]
    exact Finset.sum_congr rfl fun e _ => h2 e
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, h3]
  exact strip_two _

/-! ### `g` 变的角只在分界点 -/

private lemma strip_vert_pow (j : ℕ) (d : D) : M.vert ((M.σ ^ j) d) = M.vert d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

private lemma strip_pow_succ (j : ℕ) (d : D) : (M.σ ^ (j + 1)) d = M.σ ((M.σ ^ j) d) := by
  rw [pow_succ', Perm.mul_apply]

/-- 角 `(c, w)` 处 `g` 变，则该点是分界点。 -/
private lemma strip_change_X {c : D} {w : ℤ × ℤ} (h : ¬(T.g (c, w) ↔ T.g (M.σ c, w))) :
    ∃ o₂ ∈ T.A, M.vert o₂ = M.vert c ∧ T.IsX o₂ w := by
  have hlo : T.lo (c, w) ≤ 0 := by
    by_contra hlo
    push_neg at hlo
    exact h ⟨fun _ => T.g_of_lo (by rw [T.lo_σ]; exact hlo), fun _ => T.g_of_lo hlo⟩
  have hhi : 0 < T.hi (c, w) := by
    by_contra hhi
    push_neg at hhi
    exact h ⟨fun h1 => absurd h1 (T.not_g_of_hi hhi),
      fun h1 => absurd h1 (T.not_g_of_hi (by rw [T.hi_σ]; exact hhi))⟩
  rcases hv : M.vOut T.A (M.vert c) with o₂ | u
  · obtain ⟨ho₂, hvo⟩ := vOut_spec hv
    refine ⟨o₂, ho₂, hvo, ho₂, ?_, ?_⟩
    · rw [T.lo_of_vert hvo]; exact hlo
    · rw [T.hi_of_vert hvo]; exact hhi
  · obtain ⟨rfl, -⟩ := vOut_eq_inr hv
    have hin : M.vIn T.A (M.vert c) = Sum.inr (M.vert c) := T.hA.vIn_eq_inr_iff_vOut.2 hv
    exfalso
    have hlh : T.lo (c, w) = T.hi (c, w) := by
      simp only [lo, hi, hin, hv]
      simp [nodeVolt]
    omega

/-! ### 握手 -/

/-- 一组：同一普覆面里 `(o, z)` 处 `g` 变的高侧角，个数为偶数。 -/
private lemma strip_fiber {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1)
    (hneg : ¬ ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c'))
    {m L : ℕ} (hmL : m < L)
    (hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j)
    (hsurj : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c)
    (hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z)
    (Cs : Finset ℕ)
    (hCs : ∀ j, j ∈ Cs ↔ j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))
    {j₀ : ℕ} (hj₀ : j₀ ∈ Cs) (Fib : Finset ℕ)
    (hFib : ∀ j, j ∈ Fib ↔ j ∈ Cs ∧ M.face ((M.σ ^ (j + 1)) o) = M.face ((M.σ ^ (j₀ + 1)) o) ∧
      z - T.G ((M.σ ^ (j + 1)) o) = z - T.G ((M.σ ^ (j₀ + 1)) o)) :
    ((Fib.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hj₀m : j₀ < m := ((hCs j₀).1 hj₀).1
  have hHj₀ : T.H ((M.σ ^ j₀) o, z) = v + 1 := by
    rw [hH j₀ (by omega) z, if_pos hj₀m, hl]
  have hcard : Fib.card = (Finset.univ.filter fun e =>
      M.face e = M.face ((M.σ ^ (j₀ + 1)) o) ∧
        ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e))).card := by
    refine Finset.card_bij (fun j _ => (M.σ ^ (j + 1)) o) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjC, hf, hG⟩ := (hFib j).1 hj
      obtain ⟨-, hch⟩ := (hCs j).1 hjC
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hf, ?_⟩
      have hK : z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G ((M.σ ^ (j + 1)) o) = z := by
        rw [← hG]; abel
      have hs : M.σ.symm ((M.σ ^ (j + 1)) o) = (M.σ ^ j) o := by
        rw [strip_pow_succ, Equiv.symm_apply_apply]
      rw [hK, hs]
      exact hch
    · intro a ha b hb hab
      have ha' := ((hCs a).1 ((hFib a).1 ha).1).1
      have hb' := ((hCs b).1 ((hFib b).1 hb).1).1
      have := hinj (a + 1) (b + 1) (by omega) (by omega) hab
      omega
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨-, hfe, hch⟩ := he
      have hσ : M.σ (M.σ.symm e) = e := Equiv.apply_symm_apply _ _
      have hch' : ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (M.σ (M.σ.symm e), z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) := by
        rw [hσ]; exact hch
      obtain ⟨o₂, ho₂, hvo₂, hxo₂⟩ := T.strip_change_X hch'
      -- 该角与 `(σ^j₀ o, z)` 同面，高为 `v + 1`
      have hHc : T.H (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        rw [← hHj₀]
        apply T.H_face
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← strip_pow_succ]; abel
      obtain ⟨m₂, L₂, -, -, -, -, -, hsurj₂, hH₂⟩ := T.vertex_struct ho₂
      obtain ⟨i, hi, hie⟩ := hsurj₂ (M.σ.symm e) hvo₂.symm
      have hH2 := hH₂ i hi (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)
      rw [hie, hHc] at hH2
      have hlev : T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v ∨
          T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        split_ifs at hH2 <;> omega
      rcases hlev with hlv | hlv
      · -- 就是 `(o, z)`
        have heq := (T.existsUnique_X v).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o, z)) ⟨hxo₂, hlv⟩ ⟨hx, hl⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        rw [hw] at hHc hch
        obtain ⟨j, hjL, hje⟩ := hsurj (M.σ.symm e) (by rw [← hvo₂, ho])
        have hjm : j < m := by
          by_contra hjm
          have h' := hH j hjL z
          rw [if_neg hjm, hje, hHc, hl] at h'
          omega
        have hje1 : (M.σ ^ (j + 1)) o = e := by rw [strip_pow_succ, hje, hσ]
        refine ⟨j, (hFib j).2 ⟨(hCs j).2 ⟨hjm, ?_⟩, ?_, ?_⟩, hje1⟩
        · rw [hje1, hje]; exact hch
        · rw [hje1]; exact hfe
        · rw [hje1]; linear_combination -hw
      · -- 就是 `(o', z')`：与反设矛盾
        have heq := (T.existsUnique_X (v + 1)).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o', z')) ⟨hxo₂, hlv⟩
          ⟨hx', hl'⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        exfalso
        apply hneg
        refine ⟨(M.σ ^ j₀) o, M.σ.symm e, strip_vert_pow _ _, hHj₀, ?_, ?_, ?_, ?_⟩
        · rw [← hvo₂, ho]
        · rw [← hw]; exact hHc
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← hw, ← strip_pow_succ]; abel
  rw [hcard]
  exact T.strip_face_even (M.face ((M.σ ^ (j₀ + 1)) o)) (z - T.G ((M.σ ^ (j₀ + 1)) o)) _
    fun e => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- 第 `v` 层分界点 `(o, z)` 的一个高侧角 `c`（高 `v+1`）与第 `v+1` 层分界点 `(o', z')` 的一个
低侧角 `c'`（高 `v+1`）在同一个普覆面里。 -/
theorem exists_strip_pf {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') := by
  classical
  by_contra hneg
  obtain ⟨m, L, -, hmL, -, hm, hinj, hsurj, hH⟩ := T.vertex_struct hx.1
  have hCs : ∀ j, j ∈ (Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z))) ↔
      j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
  have hodd := strip_card_odd (fun j => T.g ((M.σ ^ j) o, z)) m
    (by show T.g ((M.σ ^ 0) o, z); simpa using T.g_out hx)
    (by show ¬ T.g ((M.σ ^ m) o, z); rw [hm]; exact T.not_g_in hx) _ hCs
  have heven : ((((Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))).card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_card_image
      (fun j => (M.face ((M.σ ^ (j + 1)) o), z - T.G ((M.σ ^ (j + 1)) o))), Nat.cast_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hκ
    exact T.strip_fiber hx hl hx' hl' hneg hmL hinj hsurj hH _ hCs hj₀ _ fun j => by
      simp only [Finset.mem_filter, Prod.mk.injEq]
  rw [hodd] at heven
  exact absurd heven (by decide)

end GNW.CMap.TorusCoords.TightSetup
