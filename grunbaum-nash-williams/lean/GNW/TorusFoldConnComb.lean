module

public import GNW.TorusFoldGlue

@[expose] public section

/-!
# 折返后端点连通：组合部分（GNW/TorusFoldConn.lean 用）

端点按平行列编号：槽 `t`（`0 ≤ t < Kk`）的高端点 `p t` 是第 `t` 个端点，低端点 `q t` 是第
`2 Kk + e1 - 1 - t` 个端点。设 `τ` 是槽上的映射、`cyc` 给每个槽一个“圈号”，满足

* `q t` 与 `p (τ t)` 投影相同；
* `cyc (τ t) = cyc t`；
* 段内（`s ≤ t + 1 ≤ e`）不同的槽圈号不同；每个圈号都有段内的槽；
* 同圈号的槽 `t'` 在 `t` 的 `τ` 轨道上；
* 每个端点与某个 `p t` 投影相同，

则在折返配对与同投影下全部端点连通（由 `stripFold_conn`）。
-/

namespace GNW

/-- 段外的 `p_t` 在折返配对下仍配到 `q_t`。 -/
lemma stripFoldNat_of_out {Kk e1 s e t : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (ht : t < Kk) (hout : ¬ (s ≤ t + 1 ∧ t + 1 ≤ e)) :
    stripFoldNat Kk e1 s e t = 2 * Kk + e1 - 1 - t := by
  unfold stripFoldNat stripNat
  split_ifs <;> omega

lemma not_inBlock_of_out {Kk e1 s e t : ℕ} (heK : e ≤ Kk) (ht : t < Kk)
    (hout : ¬ (s ≤ t + 1 ∧ t + 1 ≤ e)) : ¬ InBlock Kk e1 s e t := by
  unfold InBlock
  omega

/-- **折返后端点连通（组合部分）**。 -/
theorem foldConn_of_tau {β γ : Type*} {Kk e1 e2 s e n : ℕ} (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : n = 2 * Kk + e1 + e2) (P' : Pairing n)
    (hP' : ∀ j : Fin n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j) (π : Fin n → β)
    (pF qF : Fin Kk → Fin n) (hpF : ∀ t, (pF t : ℕ) = t)
    (hqF : ∀ t, (qF t : ℕ) = 2 * Kk + e1 - 1 - t)
    (τ : Fin Kk → Fin Kk) (cyc : Fin Kk → γ)
    (h1 : ∀ t, π (qF t) = π (pF (τ t)))
    (h2 : ∀ t, cyc (τ t) = cyc t)
    (h3 : ∀ t t' : Fin Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 → t'.val + 1 ≤ e →
      cyc t = cyc t' → t = t')
    (h4 : ∀ t, ∃ t' : Fin Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧ cyc t' = cyc t)
    (h5 : ∀ t t', cyc t' = cyc t → ∃ a : ℕ, τ^[a] t = t')
    (h6 : ∀ x : Fin n, ∃ t, π x = π (pF t)) :
    ∀ a b : Fin n, Relation.ReflTransGen (fun a b : Fin n => P'.π a = b ∨ π a = π b) a b := by
  classical
  set Rout : Fin n → Fin n → Prop :=
    fun a b => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b with hRout
  have hpq : ∀ t : Fin Kk, ¬ (s ≤ t.val + 1 ∧ t.val + 1 ≤ e) → Rout (pF t) (qF t) := by
    intro t ht
    left
    refine ⟨?_, Fin.ext ?_⟩
    · rw [hpF]
      exact not_inBlock_of_out heK t.isLt ht
    · rw [hP', hpF, hqF]
      exact stripFoldNat_of_out hs hse heK t.isLt ht
  have hqp : ∀ t : Fin Kk, Rout (qF t) (pF (τ t)) := fun t => Or.inr (h1 t)
  have hchain : ∀ (a : ℕ) (t : Fin Kk),
      (∀ b < a, ¬ (s ≤ (τ^[b] t).val + 1 ∧ (τ^[b] t).val + 1 ≤ e)) →
      Relation.ReflTransGen Rout (pF t) (pF (τ^[a] t)) := by
    intro a
    induction a with
    | zero => intro t _; exact Relation.ReflTransGen.refl
    | succ a ih =>
      intro t hb
      have h0 := ih t (fun b hb' => hb b (by omega))
      have hstep : Relation.ReflTransGen Rout (pF (τ^[a] t)) (pF (τ^[a + 1] t)) := by
        rw [Function.iterate_succ_apply']
        exact (Relation.ReflTransGen.single (hpq _ (hb a (by omega)))).tail (hqp _)
      exact h0.trans hstep
  have hcyc_iter : ∀ (b : ℕ) (u : Fin Kk), cyc (τ^[b] u) = cyc u := by
    intro b
    induction b with
    | zero => intro u; rfl
    | succ b ih => intro u; rw [Function.iterate_succ_apply', h2, ih]
  refine stripFold_conn hs hse heK hn P' hP' π ?_ ?_
  · -- H1：段内 `q_i` 沿 `τ` 回到 `p_i`
    intro i hi1 hi2 hsi hie
    set t : Fin Kk := ⟨i - 1, by omega⟩ with ht
    have htb : s ≤ t.val + 1 ∧ t.val + 1 ≤ e := by
      simp only [ht]
      omega
    have eq1 : (⟨2 * Kk + e1 - i, hi2⟩ : Fin n) = qF t := Fin.ext (by rw [hqF]; simp only [ht]; omega)
    have eq2 : (⟨i - 1, hi1⟩ : Fin n) = pF t := Fin.ext (by rw [hpF])
    rw [eq1, eq2]
    have hex : ∃ a, τ^[a] (τ t) = t := h5 (τ t) t (h2 t).symm
    have ha₀ : τ^[Nat.find hex] (τ t) = t := Nat.find_spec hex
    have hmin : ∀ b < Nat.find hex,
        ¬ (s ≤ (τ^[b] (τ t)).val + 1 ∧ (τ^[b] (τ t)).val + 1 ≤ e) := by
      intro b hb hin
      have hc : cyc (τ^[b] (τ t)) = cyc t := (hcyc_iter b (τ t)).trans (h2 t)
      exact Nat.find_min hex hb (h3 _ _ hin.1 hin.2 htb.1 htb.2 hc)
    have hc := hchain (Nat.find hex) (τ t) hmin
    rw [ha₀] at hc
    exact (Relation.ReflTransGen.single (hqp t)).trans hc
  · -- H2：每个端点连到某个段内的 `p_i`
    intro x
    obtain ⟨t, ht⟩ := h6 x
    obtain ⟨t', ht'b, ht'c⟩ := h4 t
    have hex : ∃ a, s ≤ (τ^[a] t).val + 1 ∧ (τ^[a] t).val + 1 ≤ e := by
      obtain ⟨a, ha⟩ := h5 t t' ht'c
      exact ⟨a, by rw [ha]; exact ht'b⟩
    have hspec := Nat.find_spec hex
    have hc := hchain (Nat.find hex) t (fun b hb => Nat.find_min hex hb)
    refine ⟨(τ^[Nat.find hex] t).val + 1, by have := (τ^[Nat.find hex] t).isLt; omega,
      hspec.1, hspec.2, ?_⟩
    have eq : (⟨(τ^[Nat.find hex] t).val + 1 - 1, by have := (τ^[Nat.find hex] t).isLt; omega⟩ :
        Fin n) = pF (τ^[Nat.find hex] t) := Fin.ext (by rw [hpF]; simp)
    rw [eq]
    exact (Relation.ReflTransGen.single (show Rout x (pF t) from Or.inr ht)).trans hc

end GNW
