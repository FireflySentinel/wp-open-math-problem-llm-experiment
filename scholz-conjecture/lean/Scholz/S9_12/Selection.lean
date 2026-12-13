module

public import Mathlib

@[expose] public section

/-!
# 第 12.1 节用到的平均选取

在每个行侧键上从 `NR` 个值中独立均匀取一个，在每个列侧键上从 `NC` 个值中独立均匀取一个。
一条边在其行键、列键都取到指定值时保留，一个顶点在其键取到指定值时计入。

本文件对所有取法求和（即求平均），得到正文 12.1 节所需的存在性：存在一种取法，
计入的顶点数不超过 `X`，且保留的边数减去同时保留的相近对数不小于给定的下界。
-/

namespace Scholz.S9_12

open Finset

section Count

variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}

/-- 在集合 `S` 上取定值的函数个数。 -/
lemma card_filter_agree (S : Finset X) (g : X → Fin N) :
    (univ.filter fun f : X → Fin N => ∀ x ∈ S, f x = g x).card * N ^ S.card =
      N ^ Fintype.card X := by
  have h : (univ.filter fun f : X → Fin N => ∀ x ∈ S, f x = g x) =
      Fintype.piFinset (fun x => if x ∈ S then ({g x} : Finset (Fin N)) else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf x
      split_ifs with hx
      · simp [hf x hx]
      · simp
    · intro hf x hx
      have := hf x
      rw [if_pos hx] at this
      simpa using this
  rw [h, Fintype.card_piFinset]
  have : ∏ x, (if x ∈ S then ({g x} : Finset (Fin N)) else univ).card =
      ∏ x, (if x ∈ S then 1 else N) := by
    apply Finset.prod_congr rfl
    intro x _
    split_ifs <;> simp
  rw [this, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← pow_add]
  congr 1
  have hS : (univ.filter fun x => x ∉ S) = Sᶜ := by ext; simp
  rw [hS, Finset.card_compl]
  have := Finset.card_le_univ S
  omega

lemma card_eval_one (x : X) (u : Fin N) :
    (univ.filter fun f : X → Fin N => f x = u).card * N = N ^ Fintype.card X := by
  have := card_filter_agree (X := X) (N := N) {x} (fun _ => u)
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
  exact this

lemma card_eval_two (x x' : X) (hx : x ≠ x') (u u' : Fin N) :
    (univ.filter fun f : X → Fin N => f x = u ∧ f x' = u').card * N ^ 2 =
      N ^ Fintype.card X := by
  have := card_filter_agree (X := X) (N := N) {x, x'} (fun y => if y = x then u else u')
  rw [Finset.card_pair hx] at this
  have hset : (univ.filter fun f : X → Fin N => ∀ y ∈ ({x, x'} : Finset X),
      f y = (fun y => if y = x then u else u') y) =
      (univ.filter fun f : X → Fin N => f x = u ∧ f x' = u') := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, ite_true, if_neg (Ne.symm hx)]
  rw [hset] at this
  exact this

/-- 两个坐标同时取定值的函数个数（实数形式）。 -/
lemma card_eval_pair_real (hN : 0 < N) (x x' : X) (u u' : Fin N) :
    ((univ.filter fun f : X → Fin N => f x = u ∧ f x' = u').card : ℝ) ≤
      (N : ℝ) ^ Fintype.card X / N * (1 / N + if x = x' ∧ u = u' then 1 else 0) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hxx : x = x'
  · subst hxx
    by_cases huu : u = u'
    · subst huu
      have h1 := card_eval_one (X := X) x u
      simp only [and_self, ite_true]
      have : ((univ.filter fun f : X → Fin N => f x = u).card : ℝ) = (N : ℝ) ^ Fintype.card X / N := by
        rw [eq_div_iff hNr.ne']; exact_mod_cast h1
      rw [this]
      have : (0 : ℝ) ≤ (N : ℝ) ^ Fintype.card X / N := by positivity
      nlinarith [one_div_pos.mpr hNr]
    · have hempty : (univ.filter fun f : X → Fin N => f x = u ∧ f x = u') = ∅ := by
        ext f; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩; exact huu (h1.symm.trans h2)
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  · have h2 := card_eval_two (X := X) x x' hxx u u'
    have : ((univ.filter fun f : X → Fin N => f x = u ∧ f x' = u').card : ℝ) =
        (N : ℝ) ^ Fintype.card X / N ^ 2 := by
      rw [eq_div_iff (by positivity)]; exact_mod_cast h2
    rw [this, if_neg (fun h => hxx h.1), add_zero, div_mul_div_comm, mul_one, sq]

lemma card_eval_one_real (hN : 0 < N) (x : X) (u : Fin N) :
    ((univ.filter fun f : X → Fin N => f x = u).card : ℝ) = (N : ℝ) ^ Fintype.card X / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [eq_div_iff hNr.ne']
  exact_mod_cast card_eval_one (X := X) x u

end Count

section Selection

variable {XR XC ι νR νC : Type*} [Fintype XR] [DecidableEq XR] [Fintype XC] [DecidableEq XC]
  {NR NC : ℕ}

/-- 选取空间：行侧键取 `Fin NR` 中的值，列侧键取 `Fin NC` 中的值。 -/
abbrev Sel (XR XC : Type*) (NR NC : ℕ) := (XR → Fin NR) × (XC → Fin NC)

lemma card_sel_prod (P : (XR → Fin NR) → Prop) (Q : (XC → Fin NC) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (univ.filter fun ω : Sel XR XC NR NC => P ω.1 ∧ Q ω.2).card =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]

lemma card_sel_real :
    (Fintype.card (Sel XR XC NR NC) : ℝ) =
      (NR : ℝ) ^ Fintype.card XR * (NC : ℝ) ^ Fintype.card XC := by
  simp [Sel, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]

/-- 选取的数据：边（含行键、列键及所需的值）和两侧顶点。 -/
structure SelData (XR XC ι νR νC : Type*) (NR NC : ℕ) where
  Ed : Finset ι
  rk : ι → XR
  rv : ι → Fin NR
  ck : ι → XC
  cv : ι → Fin NC
  Vr : Finset νR
  vrk : νR → XR
  vrv : νR → Fin NR
  Vc : Finset νC
  vck : νC → XC
  vcv : νC → Fin NC

namespace SelData

variable (S : SelData XR XC ι νR νC NR NC)

/-- 边 `e` 在取法 `ω` 下保留。 -/
abbrev kept (ω : Sel XR XC NR NC) (e : ι) : Prop := ω.1 (S.rk e) = S.rv e ∧ ω.2 (S.ck e) = S.cv e

/-- 行侧顶点计入。 -/
abbrev rS (ω : Sel XR XC NR NC) (v : νR) : Prop := ω.1 (S.vrk v) = S.vrv v

/-- 列侧顶点计入。 -/
abbrev cS (ω : Sel XR XC NR NC) (w : νC) : Prop := ω.2 (S.vck w) = S.vcv w


/-- 保留的边数。 -/
def Kf (ω : Sel XR XC NR NC) : ℝ := ((S.Ed.filter (S.kept ω)).card : ℝ)

/-- 计入的顶点数。 -/
def Vf (ω : Sel XR XC NR NC) : ℝ :=
  ((S.Vr.filter (S.rS ω)).card + (S.Vc.filter (S.cS ω)).card : ℝ)

/-- 同时保留的相近对数。 -/
def Cf (closeRel : ι → ι → Prop) [DecidableRel closeRel] (ω : Sel XR XC NR NC) : ℝ :=
  (((S.Ed ×ˢ S.Ed).filter fun x => closeRel x.1 x.2 ∧ S.kept ω x.1 ∧ S.kept ω x.2).card : ℝ)

/-- 总取法数。 -/
noncomputable def Mt (_ : SelData XR XC ι νR νC NR NC) : ℝ :=
  (NR : ℝ) ^ Fintype.card XR * (NC : ℝ) ^ Fintype.card XC

lemma card_kept (hNR : 0 < NR) (hNC : 0 < NC) (e : ι) :
    ((univ.filter fun ω : Sel XR XC NR NC => S.kept ω e).card : ℝ) = S.Mt / (NR * NC) := by
  have h := card_sel_prod (XR := XR) (XC := XC) (NR := NR) (NC := NC)
    (fun f => f (S.rk e) = S.rv e) (fun g => g (S.ck e) = S.cv e)
  have hset : (univ.filter fun ω : Sel XR XC NR NC => S.kept ω e) =
      (univ.filter fun ω : Sel XR XC NR NC => ω.1 (S.rk e) = S.rv e ∧ ω.2 (S.ck e) = S.cv e) := by
    apply Finset.filter_congr; intro ω _; simp only [kept]
  rw [hset, h]
  push_cast
  rw [card_eval_one_real hNR, card_eval_one_real hNC, Mt]
  have : (0:ℝ) < NR := by exact_mod_cast hNR
  have : (0:ℝ) < NC := by exact_mod_cast hNC
  field_simp

lemma card_kept_rS (hNR : 0 < NR) (hNC : 0 < NC) (e : ι) (v : νR) :
    ((univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.rS ω v).card : ℝ) ≤
      S.Mt / (NR * NC) * (1 / NR + if S.vrk v = S.rk e ∧ S.vrv v = S.rv e then 1 else 0) := by
  have hset : (univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.rS ω v) =
      (univ.filter fun ω : Sel XR XC NR NC =>
        (ω.1 (S.rk e) = S.rv e ∧ ω.1 (S.vrk v) = S.vrv v) ∧ ω.2 (S.ck e) = S.cv e) := by
    apply Finset.filter_congr; intro ω _; simp only [kept, rS]; tauto
  rw [hset, card_sel_prod (fun f => f (S.rk e) = S.rv e ∧ f (S.vrk v) = S.vrv v)
    (fun g => g (S.ck e) = S.cv e)]
  push_cast
  rw [card_eval_one_real hNC]
  have h1 := card_eval_pair_real hNR (S.rk e) (S.vrk v) (S.rv e) (S.vrv v)
  have hiff : (S.rk e = S.vrk v ∧ S.rv e = S.vrv v) ↔ (S.vrk v = S.rk e ∧ S.vrv v = S.rv e) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  rw [if_congr hiff rfl rfl] at h1
  have hC : (0 : ℝ) ≤ (NC : ℝ) ^ Fintype.card XC / NC := by positivity
  have : (0:ℝ) < NR := by exact_mod_cast hNR
  have : (0:ℝ) < NC := by exact_mod_cast hNC
  calc _ ≤ (NR : ℝ) ^ Fintype.card XR / NR *
          (1 / NR + if S.vrk v = S.rk e ∧ S.vrv v = S.rv e then 1 else 0) *
          ((NC : ℝ) ^ Fintype.card XC / NC) :=
        mul_le_mul_of_nonneg_right h1 hC
    _ = _ := by rw [Mt]; field_simp

lemma card_kept_cS (hNR : 0 < NR) (hNC : 0 < NC) (e : ι) (w : νC) :
    ((univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.cS ω w).card : ℝ) ≤
      S.Mt / (NR * NC) * (1 / NC + if S.vck w = S.ck e ∧ S.vcv w = S.cv e then 1 else 0) := by
  have hset : (univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.cS ω w) =
      (univ.filter fun ω : Sel XR XC NR NC => ω.1 (S.rk e) = S.rv e ∧
        (ω.2 (S.ck e) = S.cv e ∧ ω.2 (S.vck w) = S.vcv w)) := by
    apply Finset.filter_congr; intro ω _; simp only [kept, cS]; tauto
  rw [hset, card_sel_prod (fun f => f (S.rk e) = S.rv e)
    (fun g => g (S.ck e) = S.cv e ∧ g (S.vck w) = S.vcv w)]
  push_cast
  rw [card_eval_one_real hNR]
  have h1 := card_eval_pair_real hNC (S.ck e) (S.vck w) (S.cv e) (S.vcv w)
  have hiff : (S.ck e = S.vck w ∧ S.cv e = S.vcv w) ↔ (S.vck w = S.ck e ∧ S.vcv w = S.cv e) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  rw [if_congr hiff rfl rfl] at h1
  have hR : (0 : ℝ) ≤ (NR : ℝ) ^ Fintype.card XR / NR := by positivity
  have : (0:ℝ) < NR := by exact_mod_cast hNR
  have : (0:ℝ) < NC := by exact_mod_cast hNC
  calc _ ≤ (NR : ℝ) ^ Fintype.card XR / NR * ((NC : ℝ) ^ Fintype.card XC / NC *
          (1 / NC + if S.vck w = S.ck e ∧ S.vcv w = S.cv e then 1 else 0)) :=
        mul_le_mul_of_nonneg_left h1 hR
    _ = _ := by rw [Mt]; field_simp

lemma card_kept_kept (hNR : 0 < NR) (hNC : 0 < NC) (e e' : ι)
    (hck : S.ck e' = S.ck e) (hcv : S.cv e' = S.cv e) (hrk : S.rk e' = S.rk e → S.rv e' ≠ S.rv e) :
    ((univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.kept ω e').card : ℝ) ≤
      S.Mt / (NR * NC) / NR := by
  have hset : (univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.kept ω e') =
      (univ.filter fun ω : Sel XR XC NR NC =>
        (ω.1 (S.rk e) = S.rv e ∧ ω.1 (S.rk e') = S.rv e') ∧ ω.2 (S.ck e) = S.cv e) := by
    apply Finset.filter_congr; intro ω _; simp only [kept, hck, hcv]; tauto
  rw [hset, card_sel_prod (fun f => f (S.rk e) = S.rv e ∧ f (S.rk e') = S.rv e')
    (fun g => g (S.ck e) = S.cv e)]
  push_cast
  rw [card_eval_one_real hNC]
  have h1 := card_eval_pair_real hNR (S.rk e) (S.rk e') (S.rv e) (S.rv e')
  have hnot : ¬ (S.rk e = S.rk e' ∧ S.rv e = S.rv e') := by
    rintro ⟨h1, h2⟩; exact hrk h1.symm h2.symm
  rw [if_neg hnot, add_zero] at h1
  have hC : (0 : ℝ) ≤ (NC : ℝ) ^ Fintype.card XC / NC := by positivity
  have : (0:ℝ) < NR := by exact_mod_cast hNR
  have : (0:ℝ) < NC := by exact_mod_cast hNC
  calc _ ≤ (NR : ℝ) ^ Fintype.card XR / NR * (1 / NR) * ((NC : ℝ) ^ Fintype.card XC / NC) :=
        mul_le_mul_of_nonneg_right h1 hC
    _ = _ := by rw [Mt]; field_simp

lemma sum_Kf (hNR : 0 < NR) (hNC : 0 < NC) :
    ∑ ω : Sel XR XC NR NC, S.Kf ω = S.Mt * (S.Ed.card / (NR * NC)) := by
  simp only [Kf, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_boole]
  rw [Finset.sum_congr rfl (fun e _ => S.card_kept hNR hNC e), Finset.sum_const, nsmul_eq_mul]
  ring

lemma Kf_mul_Vf (ω : Sel XR XC NR NC) :
    S.Kf ω * S.Vf ω = ∑ e ∈ S.Ed, ((∑ v ∈ S.Vr, if S.kept ω e ∧ S.rS ω v then (1:ℝ) else 0) +
        ∑ w ∈ S.Vc, if S.kept ω e ∧ S.cS ω w then (1:ℝ) else 0) := by
  simp only [Kf, Vf, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> rw [ite_zero_mul_ite_zero, mul_one]

lemma sum_KfVf (hNR : 0 < NR) (hNC : 0 < NC) (s1 : ℝ)
    (hsR : ∀ e ∈ S.Ed, ((S.Vr.filter fun v => S.vrk v = S.rk e ∧ S.vrv v = S.rv e).card : ℝ) ≤ s1)
    (hsC : ∀ e ∈ S.Ed, ((S.Vc.filter fun w => S.vck w = S.ck e ∧ S.vcv w = S.cv e).card : ℝ) ≤ s1) :
    ∑ ω : Sel XR XC NR NC, S.Kf ω * S.Vf ω ≤
      S.Mt * (S.Ed.card / (NR * NC)) * (S.Vr.card / NR + S.Vc.card / NC + 2 * s1) := by
  have hMt : 0 ≤ S.Mt / (NR * NC) := by unfold Mt; positivity
  simp_rw [S.Kf_mul_Vf]
  rw [Finset.sum_comm]
  have hbound : ∀ e ∈ S.Ed, ∑ ω : Sel XR XC NR NC,
      ((∑ v ∈ S.Vr, if S.kept ω e ∧ S.rS ω v then (1:ℝ) else 0) +
        ∑ w ∈ S.Vc, if S.kept ω e ∧ S.cS ω w then (1:ℝ) else 0) ≤
      S.Mt / (NR * NC) * (S.Vr.card / NR + S.Vc.card / NC + 2 * s1) := by
    intro e he
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := (univ : Finset _))]
    simp_rw [Finset.sum_boole]
    have hR : ∑ v ∈ S.Vr,
        ((univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.rS ω v).card : ℝ) ≤
        S.Mt / (NR * NC) * (S.Vr.card / NR + s1) := by
      calc _ ≤ ∑ v ∈ S.Vr, S.Mt / (NR * NC) *
              (1 / NR + if S.vrk v = S.rk e ∧ S.vrv v = S.rv e then 1 else 0) :=
            Finset.sum_le_sum (fun v _ => S.card_kept_rS hNR hNC e v)
        _ = S.Mt / (NR * NC) * (S.Vr.card / NR +
              ((S.Vr.filter fun v => S.vrk v = S.rk e ∧ S.vrv v = S.rv e).card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole]
            simp only [nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hMt
            linarith [hsR e he]
    have hC : ∑ w ∈ S.Vc,
        ((univ.filter fun ω : Sel XR XC NR NC => S.kept ω e ∧ S.cS ω w).card : ℝ) ≤
        S.Mt / (NR * NC) * (S.Vc.card / NC + s1) := by
      calc _ ≤ ∑ w ∈ S.Vc, S.Mt / (NR * NC) *
              (1 / NC + if S.vck w = S.ck e ∧ S.vcv w = S.cv e then 1 else 0) :=
            Finset.sum_le_sum (fun w _ => S.card_kept_cS hNR hNC e w)
        _ = S.Mt / (NR * NC) * (S.Vc.card / NC +
              ((S.Vc.filter fun w => S.vck w = S.ck e ∧ S.vcv w = S.cv e).card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole]
            simp only [nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hMt
            linarith [hsC e he]
    calc _ ≤ S.Mt / (NR * NC) * (S.Vr.card / NR + s1) +
          S.Mt / (NR * NC) * (S.Vc.card / NC + s1) := add_le_add hR hC
      _ = _ := by ring
  calc _ ≤ ∑ e ∈ S.Ed, S.Mt / (NR * NC) * (S.Vr.card / NR + S.Vc.card / NC + 2 * s1) :=
        Finset.sum_le_sum hbound
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_Cf (hNR : 0 < NR) (hNC : 0 < NC)
    (closeRel : ι → ι → Prop) [DecidableRel closeRel]
    (hclose : ∀ e ∈ S.Ed, ∀ e' ∈ S.Ed, closeRel e e' →
      S.ck e' = S.ck e ∧ S.cv e' = S.cv e ∧ (S.rk e' = S.rk e → S.rv e' ≠ S.rv e))
    (Cl : ℝ) (hCl : ∀ e ∈ S.Ed, ((S.Ed.filter (closeRel e)).card : ℝ) ≤ Cl) :
    ∑ ω : Sel XR XC NR NC, S.Cf closeRel ω ≤ S.Mt * (S.Ed.card / (NR * NC)) * (Cl / NR) := by
  have hMt : 0 ≤ S.Mt / (NR * NC) / NR := by unfold Mt; positivity
  simp only [Cf, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  have hx : ∀ x ∈ S.Ed ×ˢ S.Ed, ∑ ω : Sel XR XC NR NC,
      (if closeRel x.1 x.2 ∧ S.kept ω x.1 ∧ S.kept ω x.2 then (1:ℝ) else 0) ≤
      if closeRel x.1 x.2 then S.Mt / (NR * NC) / NR else 0 := by
    intro x hx
    rw [Finset.mem_product] at hx
    by_cases hcl : closeRel x.1 x.2
    · rw [if_pos hcl, Finset.sum_boole]
      obtain ⟨hck, hcv, hrk⟩ := hclose x.1 hx.1 x.2 hx.2 hcl
      have hset : (univ.filter fun ω : Sel XR XC NR NC =>
          closeRel x.1 x.2 ∧ S.kept ω x.1 ∧ S.kept ω x.2) =
          (univ.filter fun ω : Sel XR XC NR NC => S.kept ω x.1 ∧ S.kept ω x.2) := by
        apply Finset.filter_congr; intro ω _; simp [hcl]
      rw [hset]
      exact S.card_kept_kept hNR hNC x.1 x.2 hck hcv hrk
    · rw [if_neg hcl]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro ω _
      rw [if_neg]; tauto
  calc _ ≤ ∑ x ∈ S.Ed ×ˢ S.Ed, (if closeRel x.1 x.2 then S.Mt / (NR * NC) / NR else 0) :=
        Finset.sum_le_sum hx
    _ = ∑ e ∈ S.Ed, ∑ e' ∈ S.Ed, (if closeRel e e' then S.Mt / (NR * NC) / NR else 0) :=
        Finset.sum_product _ _ _
    _ = ∑ e ∈ S.Ed, ((S.Ed.filter (closeRel e)).card : ℝ) * (S.Mt / (NR * NC) / NR) := by
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ S.Ed, Cl * (S.Mt / (NR * NC) / NR) := by
        apply Finset.sum_le_sum; intro e he
        exact mul_le_mul_of_nonneg_right (hCl e he) hMt
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- 第 12.1 节的平均选取。 -/
theorem selection (hNR : 0 < NR) (hNC : 0 < NC) (hEd : S.Ed.Nonempty)
    (closeRel : ι → ι → Prop) [DecidableRel closeRel]
    (hclose : ∀ e ∈ S.Ed, ∀ e' ∈ S.Ed, closeRel e e' →
      S.ck e' = S.ck e ∧ S.cv e' = S.cv e ∧ (S.rk e' = S.rk e → S.rv e' ≠ S.rv e))
    (Cl s1 Xb : ℝ) (hX : 0 < Xb)
    (hCl : ∀ e ∈ S.Ed, ((S.Ed.filter (closeRel e)).card : ℝ) ≤ Cl)
    (hsR : ∀ e ∈ S.Ed, ((S.Vr.filter fun v => S.vrk v = S.rk e ∧ S.vrv v = S.rv e).card : ℝ) ≤ s1)
    (hsC : ∀ e ∈ S.Ed, ((S.Vc.filter fun w => S.vck w = S.ck e ∧ S.vcv w = S.cv e).card : ℝ) ≤ s1)
    (hpos : 0 < 1 - ((S.Vr.card / NR + S.Vc.card / NC + 2 * s1) / Xb + Cl / NR)) :
    ∃ ω : Sel XR XC NR NC, S.Vf ω ≤ Xb ∧
      (S.Ed.card : ℝ) / (NR * NC) *
          (1 - ((S.Vr.card / NR + S.Vc.card / NC + 2 * s1) / Xb + Cl / NR)) ≤
        S.Kf ω - S.Cf closeRel ω := by
  set c0 : ℝ := 1 - ((S.Vr.card / NR + S.Vc.card / NC + 2 * s1) / Xb + Cl / NR) with hc0
  set μ : ℝ := (S.Ed.card : ℝ) / (NR * NC) with hμ
  have hNRr : (0:ℝ) < NR := by exact_mod_cast hNR
  have hNCr : (0:ℝ) < NC := by exact_mod_cast hNC
  have hμpos : 0 < μ := by
    rw [hμ]; have : (0 : ℝ) < S.Ed.card := by exact_mod_cast hEd.card_pos
    positivity
  have hMt : 0 < S.Mt := by unfold Mt; positivity
  have hK := S.sum_Kf hNR hNC
  have hKV := S.sum_KfVf hNR hNC s1 hsR hsC
  have hC := S.sum_Cf hNR hNC closeRel hclose Cl hCl
  rw [← hμ] at hK hKV hC
  set Φ : Sel XR XC NR NC → ℝ := fun ω => S.Kf ω - S.Kf ω * S.Vf ω / Xb - S.Cf closeRel ω
    with hΦ
  have hsumΦ : S.Mt * (μ * c0) ≤ ∑ ω, Φ ω := by
    have e1 : ∑ ω, Φ ω = ∑ ω, S.Kf ω - (∑ ω, S.Kf ω * S.Vf ω) / Xb - ∑ ω, S.Cf closeRel ω := by
      simp only [hΦ, Finset.sum_sub_distrib, Finset.sum_div]
    rw [e1, hK]
    have h1 : (∑ ω, S.Kf ω * S.Vf ω) / Xb ≤
        S.Mt * μ * ((S.Vr.card / NR + S.Vc.card / NC + 2 * s1) / Xb) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hKV hX.le
    have h2 : S.Mt * (μ * c0) = S.Mt * μ - S.Mt * μ * ((S.Vr.card / NR + S.Vc.card / NC +
        2 * s1) / Xb) - S.Mt * μ * (Cl / NR) := by rw [hc0]; ring
    rw [h2]
    linarith
  haveI : Nonempty (Sel XR XC NR NC) := ⟨(fun _ => ⟨0, hNR⟩, fun _ => ⟨0, hNC⟩)⟩
  obtain ⟨ω, -, hω⟩ : ∃ ω ∈ (univ : Finset (Sel XR XC NR NC)), μ * c0 ≤ Φ ω := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ ω, Φ ω < ∑ _ω : Sel XR XC NR NC, μ * c0 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hcon
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sel_real] at h1
    have : S.Mt = (NR : ℝ) ^ Fintype.card XR * (NC : ℝ) ^ Fintype.card XC := rfl
    rw [← this] at h1
    linarith
  have hK0 : 0 ≤ S.Kf ω := by unfold Kf; positivity
  have hC0 : 0 ≤ S.Cf closeRel ω := by unfold Cf; positivity
  have hV0 : 0 ≤ S.Vf ω := by unfold Vf; positivity
  have hVle : S.Vf ω ≤ Xb := by
    by_contra hV
    push Not at hV
    have h1 : S.Kf ω ≤ S.Kf ω * S.Vf ω / Xb := by
      rw [le_div_iff₀ hX]; exact mul_le_mul_of_nonneg_left hV.le hK0
    have h2 : Φ ω ≤ 0 := by simp only [hΦ]; linarith
    have : 0 < μ * c0 := mul_pos hμpos hpos
    linarith
  refine ⟨ω, hVle, ?_⟩
  have : 0 ≤ S.Kf ω * S.Vf ω / Xb := by positivity
  simp only [hΦ] at hω
  linarith

end SelData

end Selection

end Scholz.S9_12
