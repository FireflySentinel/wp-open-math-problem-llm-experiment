module

public import GNW.TorusSixLevelQ

@[expose] public section

/-!
# 第 6 节：层路在条带 0 中的提升（GNW/TorusSixLevel.lean 用）

第 `i` 条层路（`0 ≤ i ≤ n`）从 `S` 第 `i` 个经过点的 `L` 份（位置 `sPos i`）出发提升到条带 0：
第 `t` 条半边的提升是 `(e i t, lpos i t)`，`lpos i t = sPos i + Σ_{s<t} ω (e i s)`。

* `lift_spec`：每条提升在条带 0 中，前面的面 `h = h_Q = i - 1`，后面的面 `h = h_Q = i`
  （`h_Q` 是 `Q` 的面高，`h_Q (L[k]) = k`）。起点处由 `L[i-1]` 绕扇区转到第一条半边，途中没有 `Q` 的半边；
  之后每过一个内部顶点，`Q` 在该点只有一进一出，`h_Q` 两侧不变，`h` 的两侧由层号定下。
* `lift_end`：终点在 `S` 第 `i - 1` 个经过点的 `R` 份，位置恰是 `sPos (i-1) + a`（由 `h` 的值定下平移）。
* `cls_Q`：`cls Q = N a - Γ`，于是 `[cls Q, a] = 1`、`[cls Q, Γ] = N`。
-/

open Equiv Function

set_option linter.unusedSectionVars false

namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

/-! ## 面高绕顶点转 -/

lemma IsHeight.face_σ' {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (y : D)
    (z : ℤ × ℤ) : ψ (τ.cover.face (M.σ y, z)) = ψ (τ.cover.face (y, z)) + M.flow C y := by
  have := h.rot (M.σ.symm y, z)
  simp only [CMap.cornerFace, cover_σ_apply, Equiv.apply_symm_apply] at this
  exact this

lemma IsHeight.face_α' {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ)
    (p : D × ℤ × ℤ) : ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [τ.cover.face_α_eq_face_σ, cover_σ_apply]
  exact h.face_σ' p.1 p.2

lemma IsHeight.face_σ_pow {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (y : D)
    (z : ℤ × ℤ) : ∀ j : ℕ, ψ (τ.cover.face ((M.σ ^ j) y, z)) =
      ψ (τ.cover.face (y, z)) + ∑ l ∈ Finset.range j, M.flow C ((M.σ ^ l) y)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', Perm.mul_apply, h.face_σ', h.face_σ_pow y z j, Finset.sum_range_succ]
    ring

namespace SixData

variable (E : SixData τ)

/-- 层路第 `t` 条半边的提升位置。 -/
noncomputable def lpos (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) : ℤ × ℤ :=
  τ.sPos E.S r + ∑ s ∈ Finset.range t, τ.ω (e r s)

variable {E}

lemma lpos_zero (e : ℤ → ℕ → D) (r : ℤ) : E.lpos e r 0 = τ.sPos E.S r := by
  simp [lpos]

lemma lpos_succ (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) :
    E.lpos e r (t + 1) = E.lpos e r t + τ.ω (e r t) := by
  simp only [lpos, Finset.sum_range_succ, add_assoc]

lemma α_lift (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) :
    τ.cover.α (e r t, E.lpos e r t) = (M.α (e r t), E.lpos e r (t + 1)) := by
  rw [lpos_succ]
  rfl

section Lift

variable {m : ℤ → ℕ} {e : ℤ → ℕ → D} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
  {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight (E.Qset m e) ψ) (hψL : ∀ k, ψ (τ.lGap E.S k).1 = k)
include hτ hZ he hψ hψL

/-- 层路的提升：在条带 0 中，前面的面 `h = h_Q = i - 1`，后面的面 `h = h_Q = i`。 -/
theorem lift_spec {i : ℕ} (hi : i < E.n + 1) : ∀ t < m i,
    τ.InStripD E.S (e i t, E.lpos e i t) ∧
    E.ht (τ.sface E.S (e i t, E.lpos e i t)) = (i : ℤ) - 1 ∧
    E.ht (τ.sface E.S (τ.cover.α (e i t, E.lpos e i t))) = i ∧
    ψ (τ.cover.face (e i t, E.lpos e i t)) = (i : ℤ) - 1 ∧
    ψ (τ.cover.face (τ.cover.α (e i t, E.lpos e i t))) = i := by
  have hQf := isFamily_Q hτ hZ he
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : e i 0 ∈ E.S.sector (sIdx E.n i) := path_zero_sector hτ hZ he i
    have h0Q : e i 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he i).pos, rfl⟩
    rw [lpos_zero]
    obtain ⟨hD, hfaces⟩ := E.sector_lift hτ h0
    obtain ⟨hup, -⟩ := (E.mem_Lay_iff hτ hZ hD i).1 ((he i).mem 0 (he i).pos)
    have hb := hfaces _ (Or.inl rfl)
    have ha := hfaces _ (Or.inr rfl)
    -- `ψ` 绕扇区从 `σ (inC)` 转到 `e i 0`
    have hbefore : ψ (τ.cover.face (e i 0, τ.sPos E.S i)) = (i : ℤ) - 1 := by
      have hmem := h0
      unfold VFCurve.sector at hmem
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_range] at hj
      rw [← hje, pow_succ, Perm.mul_apply, hψ.face_σ_pow]
      have hsum : ∑ l ∈ Finset.range j, M.flow (E.Qset m e)
          ((M.σ ^ l) (M.σ (E.S.inC (sIdx E.n i)))) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [Finset.mem_range] at hl
        have e1 : (M.σ ^ l) (M.σ (E.S.inC (sIdx E.n i))) =
            (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) := by
          rw [pow_succ, Perm.mul_apply]
        rw [e1]
        have hsec : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ∈ E.S.sector (sIdx E.n i) :=
          VFCurve.pow_mem_sector (by omega) (by omega)
        have hne : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ≠ e i 0 := by
          rw [← hje]
          intro hc
          have := (E.S.sector_injOn (sIdx E.n i)) (by simp; omega) (by simp; omega) hc
          omega
        have hn1 : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ∉ E.Qset m e :=
          fun hq => hne (Q_sector_unique hτ hZ he hi hsec hq)
        have hn2 := Q_sector_noα hτ hZ he hsec
        simp [CMap.flow, hn1, hn2]
      rw [hsum, add_zero]
      have e2 := sface_σ_inC (τ := τ) E.hS ((i : ℤ) - 1)
      rw [sub_add_cancel] at e2
      have e3 := congrArg Prod.fst e2
      change τ.cover.face (M.σ (E.S.inC (sIdx E.n i)), τ.sPos E.S i) = (τ.lGap E.S ((i : ℤ) - 1)).1
        at e3
      rw [e3, hψL]
    have hflow : M.flow (E.Qset m e) (e i 0) = 1 := by
      have hn2 : M.α (e i 0) ∉ E.Qset m e := hQf.α_not_mem _ h0Q
      simp [CMap.flow, h0Q, hn2]
    refine ⟨hD, by omega, by omega, hbefore, ?_⟩
    rw [hψ.face_α', hbefore, hflow]
    ring
  | succ t ih =>
    intro ht
    obtain ⟨hD, hb, ha, hψb, hψa⟩ := ih (by omega)
    have hQt : e i t ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩
    have hQt1 : e i (t + 1) ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩
    have hv : M.vert (e i (t + 1)) = M.head (e i t) := ((he i).chain t ht).symm
    have hnS : ∀ k : ℤ, M.vert (e i (t + 1)) ≠ E.sv k := by
      intro k hk
      have := (path_vert_S hτ hZ he ht hk).1
      omega
    have hcut : E.S.cut.vert (M.α (e i t)) = E.S.cut.vert (e i (t + 1)) := by
      refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun j => ?_) _).2 hv.symm
      rw [E.q_vertex_eq_sv]
      intro hc
      exact hnS _ (hv.trans hc)
    rw [α_lift] at ha hψa
    have hDα : τ.InStripD E.S (M.α (e i t), E.lpos e i (t + 1)) := by
      have := hD.α
      rwa [α_lift] at this
    have hSV : SameSV E.S (M.α (e i t), E.lpos e i (t + 1)) (e i (t + 1), E.lpos e i (t + 1)) :=
      ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hcut⟩
    have hD1 : τ.InStripD E.S (e i (t + 1), E.lpos e i (t + 1)) :=
      hDα.cylReach (cylReach_of_sameSV hSV)
    -- `h` 的两侧
    have hαα : τ.sface E.S (τ.cover.α (M.α (e i t), E.lpos e i (t + 1))) =
        τ.sface E.S (e i t, E.lpos e i t) := by
      rw [← α_lift, τ.cover.α_α]
    have hX1 : ∀ Y, τ.SAt E.S Y (e i (t + 1), E.lpos e i (t + 1)) → E.ht Y = (i : ℤ) - 1 ∨ E.ht Y = i := by
      intro Y hY
      have h1 := E.ht_near hτ hDα hSV (Or.inl rfl) hY
      have h2 := E.ht_near hτ hDα hSV (Or.inr rfl) hY
      rw [ha] at h1
      rw [hαα, hb] at h2
      rw [abs_le] at h1 h2
      omega
    obtain ⟨hup, -⟩ := (E.mem_Lay_iff hτ hZ hD1 i).1 ((he i).mem (t + 1) ht)
    have hb1 := hX1 _ (Or.inl rfl)
    have ha1 := hX1 _ (Or.inr rfl)
    -- `ψ`：从 `α (e i t)` 绕顶点转到 `e i (t + 1)`，途中没有 `Q` 的半边
    set y₀ := M.α (e i t) with hy₀
    set y₁ := e i (t + 1) with hy₁
    set z := E.lpos e i (t + 1) with hz
    have hy₀Q : y₀ ∉ E.Qset m e := hQf.α_not_mem _ hQt
    have hsc : M.σ.SameCycle y₀ y₁ := (M.vert_eq_iff _ _).1 hv.symm
    have hex : ∃ j : ℕ, (M.σ ^ j) y₀ = y₁ := hsc.exists_nat_pow_eq
    classical
    set j := Nat.find hex with hjdef
    have hj : (M.σ ^ j) y₀ = y₁ := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Perm.one_apply] at hj
      exact hy₀Q (hj ▸ hQt1)
    have hzero : ∀ l < j - 1, M.flow (E.Qset m e) ((M.σ ^ l) (M.σ y₀)) = 0 := by
      intro l hl
      have e1 : (M.σ ^ l) (M.σ y₀) = (M.σ ^ (l + 1)) y₀ := by rw [pow_succ, Perm.mul_apply]
      rw [e1]
      set x := (M.σ ^ (l + 1)) y₀ with hx
      have hx1 : x ≠ y₁ := Nat.find_min hex (by omega)
      have hx0 : x ≠ y₀ := by
        intro hc
        apply Nat.find_min hex (m := j - (l + 1)) (by omega)
        have : (M.σ ^ j) y₀ = (M.σ ^ (j - (l + 1))) ((M.σ ^ (l + 1)) y₀) := by
          rw [← Perm.mul_apply (M.σ ^ (j - (l + 1))) (M.σ ^ (l + 1)) y₀, ← pow_add,
            Nat.sub_add_cancel (by omega)]
        rw [← hx, hc] at this
        rw [← this, hj]
      have hxv : M.vert x = M.vert y₀ := by
        rw [hx]
        exact M.vert_σ_pow (l + 1) y₀
      have hn1 : x ∉ E.Qset m e := fun hq =>
        hx1 (hQf.out_unique hq hQt1 (hxv.trans hv.symm))
      have hn2 : M.α x ∉ E.Qset m e := by
        intro hq
        have : M.α x = e i t := hQf.in_unique hq hQt (by
          show M.vert (M.α (M.α x)) = M.vert (M.α (e i t))
          rw [M.α_α']; exact hxv)
        apply hx0
        rw [hy₀, ← this, M.α_α']
      simp [CMap.flow, hn1, hn2]
    have hψ1 : ψ (τ.cover.face (y₁, z)) = (i : ℤ) - 1 := by
      have e1 : y₁ = (M.σ ^ (j - 1)) (M.σ y₀) := by
        rw [← hj, ← Perm.mul_apply (M.σ ^ (j - 1)) M.σ y₀, ← pow_succ,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      rw [e1, hψ.face_σ_pow, Finset.sum_eq_zero (fun l hl => hzero l (Finset.mem_range.1 hl)),
        add_zero, hψ.face_σ']
      have hfl : M.flow (E.Qset m e) y₀ = -1 := by
        have : M.α y₀ ∈ E.Qset m e := by rw [hy₀, M.α_α']; exact hQt
        simp [CMap.flow, hy₀Q, this]
      rw [hfl, hψa]
      ring
    have hfl1 : M.flow (E.Qset m e) y₁ = 1 := by
      have : M.α y₁ ∉ E.Qset m e := hQf.α_not_mem _ hQt1
      simp [CMap.flow, hQt1, this]
    refine ⟨hD1, by omega, by omega, hψ1, ?_⟩
    rw [hψ.face_α', hψ1, hfl1]
    ring

/-- 层路的终点在 `S` 第 `i - 1` 个经过点的 `R` 份，位置 `sPos (i-1) + a`。 -/
theorem lift_end {i : ℕ} (hi : i < E.n + 1) :
    E.lpos e i (m i) = τ.sPos E.S ((i : ℤ) - 1) + E.a := by
  have hm := (he i).pos
  obtain ⟨hD, -, ha, -, -⟩ := lift_spec hτ hZ he hψ hψL hi (m i - 1) (by omega)
  rw [α_lift, Nat.sub_add_cancel hm] at ha
  have hDα : τ.InStripD E.S (M.α (e i (m i - 1)), E.lpos e i (m i)) := by
    have := hD.α
    rwa [α_lift, Nat.sub_add_cancel hm] at this
  have hv : M.vert (M.α (e i (m i - 1))) = E.sv ((i : ℤ) - 1) := (he i).stop
  have hns := path_last_not_sector hτ hZ he (i : ℤ)
  obtain ⟨hR, hRf⟩ := E.R_lift hτ hv hns
  obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hR hDα
  have hsh := E.ht_shift_dart hτ hR k
  simp only at hsh
  rw [← hk, ha] at hsh
  have hb := hRf _ (Or.inl rfl)
  have hN := E.N_two
  have hk0 : k = 0 := by
    rcases hb with hb | hb <;> rw [hb] at hsh
    · have h1 : k * ((E.n : ℤ) + 1) = 1 := by linarith
      have : k ≥ 1 ∨ k ≤ 0 := by omega
      rcases this with h | h <;> nlinarith
    · have h1 : k * ((E.n : ℤ) + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · omega
  rw [hk, hk0, zero_smul, add_zero]

/-- `cls Q = N a - Γ`。 -/
theorem cls_Q : τ.cls (E.Qset m e) = ((E.n : ℤ) + 1) • E.a - τ.curveCls E.S := by
  have hdisj : ((Finset.range (E.n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i : ℕ => (Finset.range (m i)).image (e i)) := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hdi hdj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hdi
    obtain ⟨t', ht', h'⟩ := Finset.mem_image.1 hdj
    rw [Finset.mem_range] at ht ht'
    have hm1 := (he i).mem t ht
    have hm2 : e i t ∈ E.Lay j := h' ▸ (he j).mem t' ht'
    have := E.lay_level hτ hZ rfl (Or.inl hm1) (Or.inl hm2)
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hij (E.eq_of_dvd_lt hi hj this)
  have hpath : ∀ i ∈ Finset.range (E.n + 1),
      ∑ d ∈ (Finset.range (m i)).image (e i), τ.ω d =
        τ.sPos E.S ((i : ℤ) - 1) + E.a - τ.sPos E.S i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_image (fun s hs t ht hst => (he i).e_inj (Finset.mem_range.1 hs)
      (Finset.mem_range.1 ht) hst)]
    have := lift_end hτ hZ he hψ hψL hi
    unfold lpos at this
    rw [← this]
    abel
  unfold cls Qset
  rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl hpath, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have htel : ∑ i ∈ Finset.range (E.n + 1), (τ.sPos E.S ((i : ℤ) - 1) - τ.sPos E.S i) =
      - τ.curveCls E.S := by
    have := Finset.sum_range_sub' (fun i : ℕ => τ.sPos E.S ((i : ℤ) - 1)) (E.n + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [this]
    have h2 := τ.sPos_add E.S (-1)
    rw [show (-1 : ℤ) + ((E.n : ℤ) + 1) = E.n by ring] at h2
    rw [h2, show ((0 : ℕ) : ℤ) - 1 = -1 by simp]
    abel
  rw [Finset.sum_const, Finset.card_range, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib, htel]
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  push_cast
  abel

end Lift

end SixData

end GNW.CMap.TorusCoords
