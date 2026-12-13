module

public import Scholz.S2_4.Clean

@[expose] public section

/-!
# 2.1 节：(b) 上界，以及 (1)、(2)

取法 S 的路径数 cnt_S(N) = 2^e · r，r ≤ 2^{M}，M 为 B 脏边界数加 B 门数。
干净边界处，两个父槽的贡献都是 0 或同一个值（层内最后一个 S 门或层首处的路径数）。
-/

namespace Scholz.Chain

open Finset

variable (C : Chain)

section Upper

variable (z : ℕ) (S : Finset ℕ)

/-- u 不被 S 中更晚的门的小槽严格跳过。 -/
def Adm (u : ℕ) : Prop := ∀ j ∈ S, u < j → u ≤ C.sp j

/-- 干净且第 b 层的 G 门两个父槽贡献都非零的边界（此处因数恰为 2）。 -/
def Two (b : ℕ) : Prop := C.Clean z S b ∧ ∀ g ∈ C.Gset z, C.h z g = b →
    C.bterm (C.Fset z) S 0 g ≠ 0 ∧ C.sterm (C.Fset z) S 0 g ≠ 0

open Classical in
/-- 二选一次数的上界：B 脏边界数（到 h(u)）加 B 门数（到 u）。 -/
noncomputable def Mpot (u : ℕ) : ℕ :=
  cntP (C.Bdirty z) (C.h z u) + ((C.Bset z).filter (· ≤ u)).card

lemma Mpot_mono {p u : ℕ} (h : p ≤ u) : C.Mpot z p ≤ C.Mpot z u := by
  classical
  unfold Mpot
  have h1 := cntP_mono (C.Bdirty z) (C.h_mono z h)
  have h2 : ((C.Bset z).filter (· ≤ p)).card ≤ ((C.Bset z).filter (· ≤ u)).card := by
    apply Finset.card_le_card
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  omega

lemma Mpot_B {p u : ℕ} (hu : u ∈ C.Bset z) (h : p < u) : C.Mpot z p + 1 ≤ C.Mpot z u := by
  classical
  unfold Mpot
  have h1 := cntP_mono (C.Bdirty z) (C.h_mono z h.le)
  have h2 : ((C.Bset z).filter (· ≤ p)).card < ((C.Bset z).filter (· ≤ u)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [hu], by simp; omega⟩
    · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  omega

lemma Mpot_Gdirty {p u : ℕ} (hd : C.Bdirty z (C.h z u)) (hp : C.h z p < C.h z u)
    (h : p ≤ u) : C.Mpot z p + 1 ≤ C.Mpot z u := by
  classical
  unfold Mpot
  have h1 := cntP_succ_le_of (C.Bdirty z) hp le_rfl hd
  have h2 : ((C.Bset z).filter (· ≤ p)).card ≤ ((C.Bset z).filter (· ≤ u)).card := by
    apply Finset.card_le_card
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  omega

lemma adm_parent {u p : ℕ} (hu : C.Adm S u) (hp : p < u) (hd : Disjoint S (Ioo p u))
    (hsp : u ∈ S → p = C.sp u) : C.Adm S p := by
  intro j hj hpj
  rcases lt_trichotomy j u with hju | rfl | hju
  · exact absurd (Finset.mem_Ioo.mpr ⟨hpj, hju⟩) (Finset.disjoint_left.mp hd hj)
  · rw [hsp hj]
  · have := hu j hj hju; omega

lemma G_not_Scross (hS : S ⊆ C.Fset z) {u : ℕ} (hG : u ∈ C.Gset z) (hu : C.Adm S u) :
    ¬ C.Scross z S (C.h z u) := by
  rintro ⟨j, hj, h1, h2⟩
  have hspu : C.sp j < u := by
    by_contra h; rw [not_lt] at h
    have := C.h_mono z h; omega
  have hju : u < j := by
    rcases lt_trichotomy j u with h | h | h
    · have := C.G_lt_layer hG h; omega
    · exact absurd hG (h ▸ C.F_not_G (hS hj))
    · exact h
  have := hu j hj hju; omega

lemma G_unique {g u : ℕ} (hg : g ∈ C.Gset z) (hu : u ∈ C.Gset z) (h : C.h z g = C.h z u) :
    g = u := by
  have := C.G_eq_of_same_layer hg h.symm
  have := C.G_eq_of_same_layer hu h
  omega

/-- 一个父槽的贡献：Disjoint 条件下的路径数。 -/
lemma term_form {E M : ℕ} {P : Prop} [Decidable P] {x : ℕ}
    (h : P → ∃ r, x = 2 ^ E * r ∧ 2 * r ≤ 2 ^ M) :
    ∃ r, (if P then x else 0) = 2 ^ E * r ∧ 2 * r ≤ 2 ^ M := by
  split_ifs with hP
  · exact h hP
  · exact ⟨0, by simp, by simp⟩

/-- 上界的不变量。 -/
theorem ec_upper (hz : 1 ≤ z) (hS : S ⊆ C.Fset z) :
    ∀ u, u ≤ C.N → C.Adm S u →
      ∃ r, C.ec z S u = 2 ^ cntP (C.Two z S) (C.h z u) * r ∧ r ≤ 2 ^ C.Mpot z u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro huN hadm
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · refine ⟨1, ?_, Nat.one_le_two_pow⟩
      rw [C.h_zero, cntP_zero]; simp [ec, C.cnt_self]
    have hbplt := C.bp_lt u hu0 huN
    have hsplt := C.sp_lt hu0 huN
    have hbpN : C.bp u ≤ C.N := by omega
    have hspN : C.sp u ≤ C.N := by omega
    have hspbp := C.sp_le_bp u hu0 huN
    unfold ec
    rw [C.cnt_unfold hu0 huN]
    -- 对一个可用父槽的通用处理（指数不变，r 不增）
    have single : ∀ p, p < u → (u ∈ S → p = C.sp u) →
        cntP (C.Two z S) (C.h z u) = cntP (C.Two z S) (C.h z p) →
        Disjoint S (Ioo p u) →
        ∃ r, C.ec z S p = 2 ^ cntP (C.Two z S) (C.h z u) * r ∧ r ≤ 2 ^ C.Mpot z p := by
      intro p hp hsp he hd
      obtain ⟨r, hr1, hr2⟩ := ih p hp (by omega) (C.adm_parent S hadm hp hd hsp)
      exact ⟨r, by rw [he]; exact hr1, hr2⟩
    rcases C.trichotomy z hu0 huN with hF | hB | hG
    · by_cases huS : u ∈ S
      · rw [C.bterm_FS z S hF huS, C.sterm_FS z S hF huS, Nat.zero_add]
        have he : cntP (C.Two z S) (C.h z u) = cntP (C.Two z S) (C.h z (C.sp u)) :=
          cntP_eq_of_none _ (C.h_mono z hsplt.le) (fun b hb1 hb2 hT =>
            hT.1.1 ⟨u, huS, hb1, hb2⟩)
        split_ifs with hd
        · obtain ⟨r, hr1, hr2⟩ := single _ hsplt (fun _ => rfl) he hd
          exact ⟨r, hr1, le_trans hr2 (Nat.pow_le_pow_right (by norm_num)
            (C.Mpot_mono z hsplt.le))⟩
        · exact ⟨0, by simp, by simp⟩
      · rw [C.bterm_Fn z S huS, C.sterm_Fn z S hF huS, Nat.add_zero]
        have he : cntP (C.Two z S) (C.h z u) = cntP (C.Two z S) (C.h z (C.bp u)) := by
          rw [C.F_bp_layer hz hF]
        split_ifs with hd
        · obtain ⟨r, hr1, hr2⟩ := single _ hbplt (fun h => absurd h huS) he hd
          exact ⟨r, hr1, le_trans hr2 (Nat.pow_le_pow_right (by norm_num)
            (C.Mpot_mono z hbplt.le))⟩
        · exact ⟨0, by simp, by simp⟩
    · -- B 门：两个父槽，各自 r ≤ 2^{M-1}
      have huS : u ∉ S := fun h => C.F_not_B (hS h) hB
      rw [C.bterm_B z S hB, C.sterm_B z S hB]
      have hb1 := C.B_bp_layer hB
      have hspl := C.h_mono z hspbp
      have two_of : ∀ p, p < u → C.h z (C.sp u) ≤ C.h z p →
          ∃ r, (if Disjoint S (Ioo p u) then C.ec z S p else 0) =
            2 ^ cntP (C.Two z S) (C.h z u) * r ∧ 2 * r ≤ 2 ^ C.Mpot z u := by
        intro p hp hpl
        apply term_form
        intro hd
        have he : cntP (C.Two z S) (C.h z u) = cntP (C.Two z S) (C.h z p) :=
          cntP_eq_of_none _ (C.h_mono z hp.le) (fun b hb1 hb2 hT =>
            hT.1.2 ⟨u, hB, Or.inl ⟨by omega, hb2⟩⟩)
        obtain ⟨r, hr1, hr2⟩ := single p hp (fun h => absurd h huS) he hd
        refine ⟨r, hr1, ?_⟩
        have := C.Mpot_B z hB hp
        calc 2 * r ≤ 2 * 2 ^ C.Mpot z p := by omega
          _ = 2 ^ (C.Mpot z p + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ C.Mpot z u := Nat.pow_le_pow_right (by norm_num) this
      obtain ⟨r1, e1, b1⟩ := two_of _ hbplt hspl
      obtain ⟨r2, e2, b2⟩ := two_of _ hsplt le_rfl
      exact ⟨r1 + r2, by rw [e1, e2]; ring, by omega⟩
    · -- G 门
      have huS : u ∉ S := fun h => C.F_not_G (hS h) hG
      rw [C.bterm_G z S hG, C.sterm_G z S hG]
      have hb := C.G_bp_layer hG
      have hs := C.G_sp_layer hG
      set k := C.h z (C.bp u) with hk
      have hu_eq : C.h z u = k + 1 := by omega
      by_cases hc : C.Clean z S (k + 1)
      · -- 干净：取第 k 层最后一个 S 门或层首 t
        have hnoB : ∀ j ∈ C.Bset z, C.h z j ≠ k :=
          fun j hj hjk => hc.2 ⟨j, hj, Or.inr (by omega)⟩
        classical
        have tex : ∃ t, t ≤ C.N ∧ t < u ∧ C.h z t = k ∧
            (t ∈ S ∨ ∀ x, x ≤ C.N → C.h z x = k → t ≤ x) ∧
            (∀ j ∈ S, C.h z j = k → j ≤ t) := by
          by_cases hSk : (S.filter (fun j => C.h z j = k)).Nonempty
          · have htm := Finset.max'_mem _ hSk
            have hle : ∀ j ∈ S, C.h z j = k → j ≤ (S.filter (fun j => C.h z j = k)).max' hSk :=
              fun j hj hjk => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hj, hjk⟩)
            generalize (S.filter (fun j => C.h z j = k)).max' hSk = t at htm hle
            simp only [Finset.mem_filter] at htm
            have htF := C.mem_Fset.mp (hS htm.1)
            refine ⟨t, htF.1.2, ?_, htm.2, Or.inl htm.1, hle⟩
            by_contra h; rw [not_lt] at h
            have := C.h_mono z h; omega
          · have hex : ∃ x, x ≤ C.N ∧ C.h z x = k := ⟨C.bp u, hbpN, rfl⟩
            refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
              Or.inr (fun x hx hxk => Nat.find_min' hex ⟨hx, hxk⟩), ?_⟩
            · have := Nat.find_min' hex ⟨hbpN, rfl⟩; omega
            · intro j hj hjk
              exact absurd ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩⟩ hSk
        obtain ⟨t, htN, htu, htk, ht', hlast⟩ := tex
        -- t 可用
        have hadmt : C.Adm S t := by
          intro j hj htj
          by_contra hcon; rw [not_le] at hcon
          have hjk : k ≤ C.h z j := htk ▸ C.h_mono z htj.le
          rcases lt_or_eq_of_le hjk with hlt | heq
          · have := C.h_mono z hcon.le
            exact hc.1 ⟨j, hj, by omega, by omega⟩
          · have := hlast j hj heq.symm; omega
        obtain ⟨r, hr1, hr2⟩ := ih t htu htN hadmt
        rw [htk] at hr1
        -- 每个父槽贡献为 0 或 ec t
        have hterm : ∀ p, p < u → C.h z p = k →
            (if Disjoint S (Ioo p u) then C.ec z S p else 0) = 0 ∨
            (if Disjoint S (Ioo p u) then C.ec z S p else 0) = C.ec z S t := by
          intro p hpu hpk
          by_cases htp : t ≤ p
          · have hd : Disjoint S (Ioo p u) := by
              rw [Finset.disjoint_left]
              intro x hx hx2
              rw [Finset.mem_Ioo] at hx2
              have := C.layer_between hG hx2.1.le hx2.2 (by omega : C.h z p + 1 = C.h z u)
              have := hlast x hx (by omega); omega
            rw [if_pos hd]
            exact C.layer_zero_or z S hz hS hnoB htk ht' hlast p (by omega) hpk htp
          · rw [not_le] at htp
            rcases ht' with htS | htmin
            · left
              have : ¬ Disjoint S (Ioo p u) := fun hd =>
                Finset.disjoint_left.mp hd htS (Finset.mem_Ioo.mpr ⟨htp, htu⟩)
              rw [if_neg this]
            · have := htmin p (by omega) hpk; omega
        have tb := hterm _ hbplt rfl
        have ts := hterm _ hsplt (by omega)
        have hMt : r ≤ 2 ^ C.Mpot z u :=
          le_trans hr2 (Nat.pow_le_pow_right (by norm_num) (C.Mpot_mono z htu.le))
        rw [hu_eq, cntP_succ]
        by_cases hT : C.Two z S (k + 1)
        · rw [if_pos hT]
          obtain ⟨hnb, hns⟩ := hT.2 u hG hu_eq
          rw [C.bterm_G z S hG] at hnb
          rw [C.sterm_G z S hG] at hns
          have e1 := tb.resolve_left hnb
          have e2 := ts.resolve_left hns
          exact ⟨r, by rw [e1, e2, hr1, pow_succ]; ring, hMt⟩
        · rw [if_neg hT, Nat.add_zero]
          have hzero : (if Disjoint S (Ioo (C.bp u) u) then C.ec z S (C.bp u) else 0) = 0 ∨
              (if Disjoint S (Ioo (C.sp u) u) then C.ec z S (C.sp u) else 0) = 0 := by
            by_contra hcon
            push_neg at hcon
            apply hT
            refine ⟨hc, fun g hg hgk => ?_⟩
            have := C.G_unique z hg hG (by omega)
            subst this
            rw [C.bterm_G z S hg, C.sterm_G z S hg]
            exact hcon
          rcases hzero with h0 | h0 <;> rw [h0]
          · rcases ts with h | h <;> rw [h]
            · exact ⟨0, by simp, by simp⟩
            · exact ⟨r, by rw [hr1]; ring, hMt⟩
          · rcases tb with h | h <;> rw [h]
            · exact ⟨0, by simp, by simp⟩
            · exact ⟨r, by rw [hr1]; ring, hMt⟩
      · -- 不干净：由可用性，必为 B 脏
        have hnS := C.G_not_Scross z S hS hG hadm
        rw [hu_eq] at hnS
        have hBd : C.Bdirty z (k + 1) := by
          by_contra h; exact hc ⟨hnS, h⟩
        have he : ∀ p, C.h z p = k →
            cntP (C.Two z S) (C.h z u) = cntP (C.Two z S) (C.h z p) := by
          intro p hpk
          rw [hu_eq, hpk, cntP_succ, if_neg (fun hT => hc hT.1)]; simp
        have two_of : ∀ p, p < u → C.h z p = k →
            ∃ r, (if Disjoint S (Ioo p u) then C.ec z S p else 0) =
              2 ^ cntP (C.Two z S) (C.h z u) * r ∧ 2 * r ≤ 2 ^ C.Mpot z u := by
          intro p hp hpk
          apply term_form
          intro hd
          obtain ⟨r, hr1, hr2⟩ := single p hp (fun h => absurd h huS) (he p hpk) hd
          refine ⟨r, hr1, ?_⟩
          have := C.Mpot_Gdirty z (hu_eq ▸ hBd) (by omega) hp.le
          calc 2 * r ≤ 2 * 2 ^ C.Mpot z p := by omega
            _ = 2 ^ (C.Mpot z p + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ C.Mpot z u := Nat.pow_le_pow_right (by norm_num) this
        obtain ⟨r1, e1, b1⟩ := two_of _ hbplt rfl
        obtain ⟨r2, e2, b2⟩ := two_of _ hsplt (by omega)
        exact ⟨r1 + r2, by rw [e1, e2]; ring, by omega⟩

end Upper

end Scholz.Chain
