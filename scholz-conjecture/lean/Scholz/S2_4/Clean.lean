module

public import Scholz.S2_4.Exact

@[expose] public section

/-!
# 2.1 节：路径分组，(1) 与 (2)

固定阈值 z ≥ 1，Φ = F 门，S ⊆ Φ 为一种取法。边界 b（第 b-1 层与第 b 层之间）称为
* 被 S 跨过（Scross）：有 j ∈ S，h(sp j) < b ≤ h(j)；
* B 脏（Bdirty）：有 B 门 j，h(sp j) < b ≤ h(j)（B 的边跨过它），或 h(j)+1 = b（下层含 B）；
* 干净（Clean）：两者都不是。

(a) 整除：2^{#{干净且下层无 S 门的边界}} 整除 cnt_S(N)。
(b) 上界：cnt_S(N) = 2^e · r，r ≤ 2^{M}，M = #{B 脏边界} + m_B。
由此得 (1)：ν(a N) ≤ ((2z+4) m_B + 1) · #{S : cnt_S(N) ≠ 0}；(2)：整除指数至少
H − Σ_{j∈S} l_j − |S| − (2z+3) m_B。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

/-! ## 计数谓词的辅助 -/

open Classical in
/-- 1..k 中满足 P 的边界个数。 -/
noncomputable def cntP (P : ℕ → Prop) (k : ℕ) : ℕ := ((Icc 1 k).filter P).card

lemma cntP_zero (P : ℕ → Prop) : cntP P 0 = 0 := by
  classical
  unfold cntP; simp

open Classical in
lemma cntP_succ (P : ℕ → Prop) (k : ℕ) :
    cntP P (k + 1) = cntP P k + (if P (k + 1) then 1 else 0) := by
  classical
  unfold cntP
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_Icc_succ_top (by omega)]

lemma cntP_mono (P : ℕ → Prop) {k k' : ℕ} (h : k' ≤ k) : cntP P k' ≤ cntP P k := by
  classical
  unfold cntP
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩

lemma cntP_eq_of_none (P : ℕ → Prop) {k k' : ℕ} (h : k' ≤ k)
    (hn : ∀ b, k' < b → b ≤ k → ¬ P b) : cntP P k = cntP P k' := by
  induction k with
  | zero => have : k' = 0 := by omega
            rw [this]
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · rw [cntP_succ, if_neg (hn (m + 1) (by omega) le_rfl), ih (by omega)
        (fun b hb1 hb2 => hn b hb1 (by omega))]
      simp
    · rw [h']

lemma cntP_succ_le_of (P : ℕ → Prop) {k k' b : ℕ} (h1 : k' < b) (h2 : b ≤ k) (hb : P b) :
    cntP P k' + 1 ≤ cntP P k := by
  have e1 : cntP P b = cntP P (b - 1) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [cntP_succ, if_pos hb]; simp
  have := cntP_mono P (show k' ≤ b - 1 by omega)
  have := cntP_mono P h2
  omega

lemma cntP_le (P : ℕ → Prop) (k : ℕ) : cntP P k ≤ k := by
  classical
  unfold cntP
  calc ((Icc 1 k).filter P).card ≤ (Icc 1 k).card := Finset.card_filter_le _ _
    _ = k := by simp

/-! ## 层的基本事实 -/

lemma G_lt_layer {z u x : ℕ} (hu : u ∈ C.Gset z) (hx : x < u) : C.h z x < C.h z u := by
  have := C.h_mono z (show x ≤ u - 1 by omega)
  have := C.h_of_mem_G hu
  omega

lemma G_eq_of_same_layer {z u x : ℕ} (hu : u ∈ C.Gset z) (hx : C.h z x = C.h z u) : u ≤ x := by
  by_contra h; rw [not_le] at h
  have := C.G_lt_layer hu h; omega

lemma layer_between {z p x u : ℕ} (hu : u ∈ C.Gset z) (hpx : p ≤ x) (hxu : x < u)
    (hp : C.h z p + 1 = C.h z u) : C.h z x = C.h z p := by
  have h1 := C.h_mono z hpx
  have h2 := C.h_mono z (show x ≤ u - 1 by omega)
  have h3 := C.h_of_mem_G hu
  omega

section Clean

variable (z : ℕ) (S : Finset ℕ)

/-- 边界 b 被 S 的某条小槽跨过。 -/
def Scross (b : ℕ) : Prop := ∃ j ∈ S, C.h z (C.sp j) < b ∧ b ≤ C.h z j

/-- 边界 b 被 B 的边跨过，或第 b-1 层含 B。 -/
def Bdirty (b : ℕ) : Prop :=
  ∃ j ∈ C.Bset z, (C.h z (C.sp j) < b ∧ b ≤ C.h z j) ∨ C.h z j + 1 = b

/-- 第 b-1 层含 S 的门。 -/
def Sbelow (b : ℕ) : Prop := ∃ j ∈ S, C.h z j + 1 = b

/-- 干净的边界。 -/
def Clean (b : ℕ) : Prop := ¬ C.Scross z S b ∧ ¬ C.Bdirty z b

/-- 指定取法的路径数（到起点 0）。 -/
noncomputable abbrev ec (u : ℕ) : ℕ := C.cnt (C.Fset z) S 0 u

/-! ### 各类门上的展开 -/

lemma bterm_G {u : ℕ} (hu : u ∈ C.Gset z) :
    C.bterm (C.Fset z) S 0 u =
      if Disjoint S (Ioo (C.bp u) u) then C.ec z S (C.bp u) else 0 := by
  classical
  unfold bterm
  have : ¬ (u ∈ C.Fset z ∧ u ∈ S) := fun h => C.F_not_G h.1 hu
  rw [if_neg this]

lemma sterm_G {u : ℕ} (hu : u ∈ C.Gset z) :
    C.sterm (C.Fset z) S 0 u =
      if Disjoint S (Ioo (C.sp u) u) then C.ec z S (C.sp u) else 0 := by
  classical
  unfold sterm
  have : ¬ (u ∈ C.Fset z ∧ u ∉ S) := fun h => C.F_not_G h.1 hu
  rw [if_neg this]

lemma bterm_B {u : ℕ} (hu : u ∈ C.Bset z) :
    C.bterm (C.Fset z) S 0 u =
      if Disjoint S (Ioo (C.bp u) u) then C.ec z S (C.bp u) else 0 := by
  classical
  unfold bterm
  have : ¬ (u ∈ C.Fset z ∧ u ∈ S) := fun h => C.F_not_B h.1 hu
  rw [if_neg this]

lemma sterm_B {u : ℕ} (hu : u ∈ C.Bset z) :
    C.sterm (C.Fset z) S 0 u =
      if Disjoint S (Ioo (C.sp u) u) then C.ec z S (C.sp u) else 0 := by
  classical
  unfold sterm
  have : ¬ (u ∈ C.Fset z ∧ u ∉ S) := fun h => C.F_not_B h.1 hu
  rw [if_neg this]

lemma bterm_FS {u : ℕ} (hu : u ∈ C.Fset z) (huS : u ∈ S) :
    C.bterm (C.Fset z) S 0 u = 0 := by
  classical
  unfold bterm; rw [if_pos ⟨hu, huS⟩]

lemma sterm_FS {u : ℕ} (hu : u ∈ C.Fset z) (huS : u ∈ S) :
    C.sterm (C.Fset z) S 0 u =
      if Disjoint S (Ioo (C.sp u) u) then C.ec z S (C.sp u) else 0 := by
  classical
  unfold sterm; rw [if_neg (fun h => h.2 huS)]

lemma bterm_Fn {u : ℕ} (huS : u ∉ S) :
    C.bterm (C.Fset z) S 0 u =
      if Disjoint S (Ioo (C.bp u) u) then C.ec z S (C.bp u) else 0 := by
  classical
  unfold bterm; rw [if_neg (fun h => huS h.2)]

lemma sterm_Fn {u : ℕ} (hu : u ∈ C.Fset z) (huS : u ∉ S) :
    C.sterm (C.Fset z) S 0 u = 0 := by
  classical
  unfold sterm; rw [if_pos ⟨hu, huS⟩]

lemma ite_dvd {P : Prop} [Decidable P] {d x : ℕ} (h : d ∣ x) : d ∣ (if P then x else 0) := by
  split_ifs
  · exact h
  · exact dvd_zero d

/-! ### 同层取同值 -/

/-- 第 k 层没有 S 的门和 B 门时，同层各点的路径数相同（都等于层首的）。 -/
lemma layer_const (hz : 1 ≤ z) (hS : S ⊆ C.Fset z) {k : ℕ}
    (hnoS : ∀ j ∈ S, C.h z j ≠ k) (hnoB : ∀ j ∈ C.Bset z, C.h z j ≠ k)
    {m : ℕ} (hm : C.h z m = k) (hmin : ∀ x, x ≤ C.N → C.h z x = k → m ≤ x) :
    ∀ p, p ≤ C.N → C.h z p = k → C.ec z S p = C.ec z S m := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hpN hpk
    rcases lt_or_eq_of_le (hmin p hpN hpk) with hlt | heq
    · have hp0 : 0 < p := by omega
      have hpF : p ∈ C.Fset z := by
        rcases C.trichotomy z hp0 hpN with h | h | h
        · exact h
        · exact absurd hpk (hnoB p h)
        · have := C.G_eq_of_same_layer h (show C.h z m = C.h z p by omega); omega
      have hpS : p ∉ S := fun h => hnoS p h hpk
      have hbp := C.F_bp_layer hz hpF
      have hbplt := C.bp_lt p hp0 hpN
      unfold ec
      rw [C.cnt_unfold hp0 hpN, C.bterm_Fn z S hpS, C.sterm_Fn z S hpF hpS, Nat.add_zero]
      have hd : Disjoint S (Ioo (C.bp p) p) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        rw [Finset.mem_Ioo] at hx2
        have h1 := C.h_mono z hx2.1.le
        have h2 := C.h_mono z hx2.2.le
        exact hnoS x hx (by omega)
      rw [if_pos hd]
      exact ih _ hbplt (by omega) (by omega)
    · rw [heq]

/-- 第 k 层没有 B 门；t 在第 k 层，或属于 S，或是层首；第 k 层的 S 门都不超过 t。
则第 k 层中不早于 t 的点的路径数为 0 或等于 t 的。 -/
lemma layer_zero_or (hz : 1 ≤ z) (hS : S ⊆ C.Fset z) {k : ℕ}
    (hnoB : ∀ j ∈ C.Bset z, C.h z j ≠ k) {t : ℕ} (ht : C.h z t = k)
    (ht' : t ∈ S ∨ ∀ x, x ≤ C.N → C.h z x = k → t ≤ x)
    (hlast : ∀ j ∈ S, C.h z j = k → j ≤ t) :
    ∀ p, p ≤ C.N → C.h z p = k → t ≤ p → C.ec z S p = 0 ∨ C.ec z S p = C.ec z S t := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hpN hpk htp
    rcases lt_or_eq_of_le htp with hlt | heq
    · have hp0 : 0 < p := by omega
      have hpF : p ∈ C.Fset z := by
        rcases C.trichotomy z hp0 hpN with h | h | h
        · exact h
        · exact absurd hpk (hnoB p h)
        · have := C.G_eq_of_same_layer h (show C.h z t = C.h z p by omega); omega
      have hpS : p ∉ S := fun h => by have := hlast p h hpk; omega
      have hbp := C.F_bp_layer hz hpF
      have hbplt := C.bp_lt p hp0 hpN
      unfold ec
      rw [C.cnt_unfold hp0 hpN, C.bterm_Fn z S hpS, C.sterm_Fn z S hpF hpS, Nat.add_zero]
      by_cases hd : Disjoint S (Ioo (C.bp p) p)
      · rw [if_pos hd]
        by_cases htb : t ≤ C.bp p
        · exact ih _ hbplt (by omega) (by omega) htb
        · rw [not_le] at htb
          rcases ht' with htS | htmin
          · exact absurd (Finset.mem_Ioo.mpr ⟨htb, hlt⟩)
              (Finset.disjoint_left.mp hd htS)
          · have := htmin (C.bp p) (by omega) (by omega); omega
      · rw [if_neg hd]; exact Or.inl rfl
    · rw [← heq]; exact Or.inr rfl

/-! ### (a) 整除 -/

/-- 干净且第 b-1 层没有 S 门的边界。 -/
def CleanNoS (b : ℕ) : Prop := C.Clean z S b ∧ ¬ C.Sbelow z S b

lemma not_CleanNoS_of_Scross {b : ℕ} (h : C.Scross z S b) : ¬ C.CleanNoS z S b :=
  fun hc => hc.1.1 h

lemma not_CleanNoS_of_Bdirty {b : ℕ} (h : C.Bdirty z b) : ¬ C.CleanNoS z S b :=
  fun hc => hc.1.2 h

/-- (2) 的核心：2^{#{干净且下层无 S 的边界 ≤ h(u)}} 整除 cnt_S(u)。 -/
theorem ec_dvd (hz : 1 ≤ z) (hS : S ⊆ C.Fset z) :
    ∀ u, u ≤ C.N → 2 ^ cntP (C.CleanNoS z S) (C.h z u) ∣ C.ec z S u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · rw [C.h_zero, cntP_zero]; exact one_dvd _
    have hbplt := C.bp_lt u hu0 huN
    have hsplt := C.sp_lt hu0 huN
    have hbpN : C.bp u ≤ C.N := by omega
    have hspN : C.sp u ≤ C.N := by omega
    unfold ec
    rw [C.cnt_unfold hu0 huN]
    rcases C.trichotomy z hu0 huN with hF | hB | hG
    · by_cases huS : u ∈ S
      · rw [C.bterm_FS z S hF huS, C.sterm_FS z S hF huS, Nat.zero_add]
        apply ite_dvd
        have e : cntP (C.CleanNoS z S) (C.h z u) = cntP (C.CleanNoS z S) (C.h z (C.sp u)) :=
          cntP_eq_of_none _ (C.h_mono z hsplt.le) (fun b hb1 hb2 =>
            C.not_CleanNoS_of_Scross z S ⟨u, huS, hb1, hb2⟩)
        rw [e]; exact ih _ hsplt hspN
      · rw [C.bterm_Fn z S huS, C.sterm_Fn z S hF huS, Nat.add_zero]
        apply ite_dvd
        rw [← C.F_bp_layer hz hF]; exact ih _ hbplt hbpN
    · rw [C.bterm_B z S hB, C.sterm_B z S hB]
      have hsp := C.h_mono z (C.sp_le_bp u hu0 huN)
      have hb1 := C.B_bp_layer hB
      have e1 : cntP (C.CleanNoS z S) (C.h z u) = cntP (C.CleanNoS z S) (C.h z (C.sp u)) :=
        cntP_eq_of_none _ (C.h_mono z hsplt.le) (fun b hb1 hb2 =>
          C.not_CleanNoS_of_Bdirty z S ⟨u, hB, Or.inl ⟨hb1, hb2⟩⟩)
      have e2 : cntP (C.CleanNoS z S) (C.h z u) = cntP (C.CleanNoS z S) (C.h z (C.bp u)) :=
        cntP_eq_of_none _ (C.h_mono z hbplt.le) (fun b hb1 hb2 =>
          C.not_CleanNoS_of_Bdirty z S ⟨u, hB, Or.inl ⟨by omega, hb2⟩⟩)
      apply dvd_add
      · apply ite_dvd; rw [e2]; exact ih _ hbplt hbpN
      · apply ite_dvd; rw [e1]; exact ih _ hsplt hspN
    · rw [C.bterm_G z S hG, C.sterm_G z S hG]
      have hb := C.G_bp_layer hG
      have hs := C.G_sp_layer hG
      set k := C.h z (C.bp u) with hk
      have hu_eq : C.h z u = k + 1 := by omega
      rw [hu_eq, cntP_succ]
      by_cases hc : C.CleanNoS z S (k + 1)
      · rw [if_pos hc, pow_succ]
        -- 第 k 层既无 S 门也无 B 门
        have hnoS : ∀ j ∈ S, C.h z j ≠ k := fun j hj hjk => hc.2 ⟨j, hj, by omega⟩
        have hnoB : ∀ j ∈ C.Bset z, C.h z j ≠ k :=
          fun j hj hjk => hc.1.2 ⟨j, hj, Or.inr (by omega)⟩
        -- 取第 k 层的层首
        have hex : ∃ x, x ≤ C.N ∧ C.h z x = k := ⟨C.bp u, hbpN, rfl⟩
        classical
        set m := Nat.find hex with hm
        have hmspec := Nat.find_spec hex
        have hmmin : ∀ x, x ≤ C.N → C.h z x = k → m ≤ x :=
          fun x hx hxk => Nat.find_min' hex ⟨hx, hxk⟩
        have ebp := C.layer_const z S hz hS hnoS hnoB hmspec.2 hmmin (C.bp u) hbpN rfl
        have esp := C.layer_const z S hz hS hnoS hnoB hmspec.2 hmmin (C.sp u) hspN (by omega)
        have hdisj : ∀ p, p < u → C.h z p = k → Disjoint S (Ioo p u) := by
          intro p hpu hpk
          rw [Finset.disjoint_left]
          intro x hx hx2
          rw [Finset.mem_Ioo] at hx2
          have := C.layer_between hG hx2.1.le hx2.2 (by omega : C.h z p + 1 = C.h z u)
          exact hnoS x hx (by omega)
        rw [if_pos (hdisj _ hbplt rfl), if_pos (hdisj _ hsplt (by omega))]
        rw [ebp, esp, ← two_mul, mul_comm]
        apply Nat.mul_dvd_mul_left
        have := ih m (by have := hmmin (C.bp u) hbpN rfl; omega) hmspec.1
        rw [hmspec.2] at this; exact this
      · rw [if_neg hc, Nat.add_zero]
        apply dvd_add
        · apply ite_dvd; exact ih _ hbplt hbpN
        · apply ite_dvd; rw [show k = C.h z (C.sp u) by omega]; exact ih _ hsplt hspN

end Clean

end Scholz.Chain
