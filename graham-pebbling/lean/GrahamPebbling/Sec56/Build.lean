module

public import Mathlib
public import GrahamPebbling.Sec56.Basic
public import GrahamPebbling.Sec56.RowLemma

@[expose] public section

/-!
# 门的通用构造

A = ((X ∪ V) \ Rem) ∪ Wb，其中 Wb = Extra ∪ (U ∩ {p*})，Extra ⊆ U 为并入的空列，
Rem ⊆ X ∪ V 为去掉的非空列（不含 p*）。把 Good 归结为关于基数的数值条件。
-/

open Finset

namespace Pebbling.Sec56

lemma le_r1 {k : ℕ} (h : (k : ℚ) ≤ 10 ^ 29 + 10 ^ 20 - 21) : k ≤ r - 1 := by
  have hr : ((r - 1 : ℕ) : ℚ) = 10 ^ 29 + 10 ^ 20 - 21 := by norm_num [r, n, b, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma le_half {k : ℕ} (h : (k : ℚ) ≤ 5 * 10 ^ 28 - 11) : k ≤ (n - m - 1) / 2 := by
  have hr : (((n - m - 1) / 2 : ℕ) : ℚ) = 5 * 10 ^ 28 - 11 := by norm_num [n, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma le_c {k : ℕ} (h : (k : ℚ) ≤ 36 * 10 ^ 18) : k ≤ c := by
  rw [← c_q] at h; exact_mod_cast h

lemma le_c' {k : ℕ} (h : (k : ℚ) ≤ 64 * 10 ^ 18 - 21) : k ≤ c' := by
  have hr : ((c' : ℕ) : ℚ) = 64 * 10 ^ 18 - 21 := by norm_num [c', b, c, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma le_n {k : ℕ} (h : (k : ℚ) ≤ 10 ^ 29) : k ≤ n := by
  have hr : ((n : ℕ) : ℚ) = 10 ^ 29 := by norm_num [n, y]
  rw [← hr] at h; exact_mod_cast h

lemma le_bt {k : ℕ} (h : (k : ℚ) ≤ 10 ^ 20 - 10) : k ≤ b + t := by
  have hr : ((b + t : ℕ) : ℚ) = 10 ^ 20 - 10 := by norm_num [b, t, y, m]
  rw [← hr] at h; exact_mod_cast h

lemma ym_le {k : ℕ} (h : 10 ^ 20 + 20 ≤ (k : ℚ)) : y + m ≤ k := by
  have hr : ((y + m : ℕ) : ℚ) = 10 ^ 20 + 20 := by norm_num [y, m]
  rw [← hr] at h; exact_mod_cast h

lemma n_q : (n : ℚ) = 10 ^ 29 := by norm_num [n, y]
lemma m_q : (m : ℚ) = 20 := by norm_num [m]
lemma t_q : (t : ℚ) = 10 := by norm_num [t]

namespace Data

set_option linter.unusedSectionVars false

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)

lemma XV_sub_P : D.Xs ∪ D.Vs ⊆ D.P := union_subset D.Xs_sub D.Vs_sub

lemma Us_sub_P : D.Us ⊆ D.P := sdiff_subset

lemma disj_Us_XV : Disjoint D.Us (D.Xs ∪ D.Vs) := sdiff_disjoint

lemma card_XVU : D.Xs.card + D.Vs.card + D.Us.card = n := by
  have h1 : D.P = (D.Xs ∪ D.Vs) ∪ D.Us := by
    unfold Us; rw [union_sdiff_of_subset D.XV_sub_P]
  rw [← D.card_P, h1, card_union_of_disjoint D.disj_Us_XV.symm, card_union_of_disjoint D.XV_disj]

lemma card_XVU_q : (D.Xs.card : ℚ) + D.Vs.card + D.Us.card = 10 ^ 29 := by
  rw [← n_q]; exact_mod_cast D.card_XVU

lemma mem_P_cases {p : α} (hp : p ∈ D.P) : p ∈ D.Xs ∪ D.Vs ∨ p ∈ D.Us := by
  by_cases h : p ∈ D.Xs ∪ D.Vs
  · exact Or.inl h
  · exact Or.inr (mem_sdiff.2 ⟨hp, h⟩)

lemma card_H2_J : D.H2.card + D.J.card ≤ y := by
  rw [← card_union_of_disjoint D.H2_J, ← D.card_R]
  exact card_le_card (union_subset D.H2_sub D.J_sub)

lemma card_H2_J_q : (D.H2.card : ℚ) + D.J.card ≤ 10 ^ 20 := by
  rw [← y_q]; exact_mod_cast D.card_H2_J

lemma card_le_y {I : Finset β} (h : I ⊆ D.R) : (I.card : ℚ) ≤ 10 ^ 20 := by
  rw [← y_q, ← D.card_R]; exact_mod_cast card_le_card h

lemma Mk_snd_mem {x : β × α} (hx : x ∈ D.Mk) : x.2 ∈ D.P := (mem_product.1 (D.Mk_sub hx)).2
lemma Mk_fst_mem {x : β × α} (hx : x ∈ D.Mk) : x.1 ∈ D.J := (mem_product.1 (D.Mk_sub hx)).1

def Wb (Extra : Finset α) : Finset α := Extra ∪ D.Us.filter (fun p => p = D.pstar)

def buildA (Extra Rem : Finset α) : Finset α := ((D.Xs ∪ D.Vs) \ Rem) ∪ D.Wb Extra

lemma card_Wb_le (Extra : Finset α) : (D.Wb Extra).card ≤ Extra.card + 1 := by
  unfold Wb
  have : (D.Us.filter (fun p => p = D.pstar)).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  exact (card_union_le _ _).trans (by omega)

variable {D}

lemma Wb_sub_Us {Extra : Finset α} (hEx : Extra ⊆ D.Us) : D.Wb Extra ⊆ D.Us :=
  union_subset hEx (filter_subset _ _)

lemma buildA_sub_P {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) : D.buildA Extra Rem ⊆ D.P :=
  union_subset (sdiff_subset.trans D.XV_sub_P) ((Wb_sub_Us hEx).trans D.Us_sub_P)

lemma mem_buildA {Extra Rem : Finset α} {p : α} (hp : p ∈ D.P) (hpR : p ∉ Rem)
    (hpE : p ∈ D.Us → p ∈ Extra) : p ∈ D.buildA Extra Rem := by
  rcases D.mem_P_cases hp with h | h
  · exact mem_union_left _ (mem_sdiff.2 ⟨h, hpR⟩)
  · exact mem_union_right _ (mem_union_left _ (hpE h))

lemma pstar_mem_buildA {Extra Rem : Finset α} (hps : D.pstar ∉ Rem) : D.pstar ∈ D.buildA Extra Rem := by
  rcases D.mem_P_cases D.pstar_mem with h | h
  · exact mem_union_left _ (mem_sdiff.2 ⟨h, hps⟩)
  · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨h, rfl⟩))

lemma disj_XV_Wb {Extra : Finset α} (hEx : Extra ⊆ D.Us) {p : α} (hp : p ∈ D.Xs ∪ D.Vs) :
    p ∉ D.Wb Extra := fun h => (disjoint_left.1 D.disj_Us_XV) (Wb_sub_Us hEx h) hp

lemma Xs_sdiff_buildA {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) :
    D.Xs \ D.buildA Extra Rem = Rem ∩ D.Xs := by
  ext p
  simp only [mem_sdiff, mem_inter, buildA, mem_union]
  constructor
  · rintro ⟨hX, hA⟩
    refine ⟨?_, hX⟩
    by_contra hR
    exact hA (Or.inl ⟨Or.inl hX, hR⟩)
  · rintro ⟨hR, hX⟩
    refine ⟨hX, ?_⟩
    rintro (⟨-, hR'⟩ | hW)
    · exact hR' hR
    · exact disj_XV_Wb hEx (mem_union_left _ hX) hW

lemma Vs_sdiff_buildA {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) :
    D.Vs \ D.buildA Extra Rem = Rem ∩ D.Vs := by
  ext p
  simp only [mem_sdiff, mem_inter, buildA, mem_union]
  constructor
  · rintro ⟨hV, hA⟩
    refine ⟨?_, hV⟩
    by_contra hR
    exact hA (Or.inl ⟨Or.inr hV, hR⟩)
  · rintro ⟨hR, hV⟩
    refine ⟨hV, ?_⟩
    rintro (⟨-, hR'⟩ | hW)
    · exact hR' hR
    · exact disj_XV_Wb hEx (mem_union_right _ hV) hW

lemma buildA_inter_Us {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) :
    D.buildA Extra Rem ∩ D.Us = D.Wb Extra := by
  ext p
  simp only [mem_inter, buildA, mem_union, mem_sdiff]
  constructor
  · rintro ⟨(⟨hXV, -⟩ | hW), hU⟩
    · exact absurd (mem_union.2 hXV) ((disjoint_left.1 D.disj_Us_XV) hU)
    · exact hW
  · intro hW
    exact ⟨Or.inr hW, Wb_sub_Us hEx hW⟩

lemma card_buildA {Extra Rem : Finset α} (hEx : Extra ⊆ D.Us) (hRem : Rem ⊆ D.Xs ∪ D.Vs) :
    (D.buildA Extra Rem).card + Rem.card = D.Xs.card + D.Vs.card + (D.Wb Extra).card := by
  unfold buildA
  have hd : Disjoint ((D.Xs ∪ D.Vs) \ Rem) (D.Wb Extra) :=
    disjoint_left.2 fun p hp => disj_XV_Wb hEx (mem_sdiff.1 hp).1
  rw [card_union_of_disjoint hd, card_sdiff_of_subset hRem, card_union_of_disjoint D.XV_disj]
  have := card_le_card hRem
  rw [card_union_of_disjoint D.XV_disj] at this
  omega

variable (D)

/-- κ = #{(q,p) ∈ Mk : q ∈ I, p ∈ A} -/
def kap (A : Finset α) (I : Finset β) : ℕ := (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ A)).card

/-- I 中的行在列 p 上的标记数 -/
def colcnt (I : Finset β) (p : α) : ℕ := ((D.marksIn I).filter (fun x => x.2 = p)).card

lemma sum_fiber_snd (s : Finset (β × α)) (C : Finset α) :
    ∑ p ∈ C, (s.filter (fun x => x.2 = p)).card = (s.filter (fun x => x.2 ∈ C)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := s.filter (fun x => x.2 ∈ C)) (t := C)
    (by intro x hx; simp only [mem_coe, coe_filter, Set.mem_setOf_eq] at hx ⊢; exact hx.2)]
  refine sum_congr rfl fun p hp => ?_
  congr 1
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hp⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

lemma sum_fiber_fst (s : Finset (β × α)) (C : Finset β) :
    ∑ q ∈ C, (s.filter (fun x => x.1 = q)).card = (s.filter (fun x => x.1 ∈ C)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := s.filter (fun x => x.1 ∈ C)) (t := C)
    (by intro x hx; simp only [mem_coe, coe_filter, Set.mem_setOf_eq] at hx ⊢; exact hx.2)]
  refine sum_congr rfl fun p hp => ?_
  congr 1
  ext x; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hp⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

lemma sum_colcnt_le (I : Finset β) (C : Finset α) : ∑ p ∈ C, D.colcnt I p ≤ D.T I := by
  unfold colcnt T
  rw [sum_fiber_snd]
  exact card_filter_le _ _

lemma T_le_kap {I : Finset β} {Extra Rem : Finset α} (hEx : D.W0 I ⊆ Extra) :
    D.T I ≤ D.kap (D.buildA Extra Rem) I + ∑ p ∈ Rem, D.colcnt I p := by
  unfold T kap colcnt
  rw [sum_fiber_snd]
  calc (D.marksIn I).card ≤ ((D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ D.buildA Extra Rem)) ∪
        (D.marksIn I).filter (fun x => x.2 ∈ Rem)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxM, hxI⟩ := mem_filter.1 hx
        by_cases hR : x.2 ∈ Rem
        · exact mem_union_right _ (mem_filter.2 ⟨hx, hR⟩)
        · refine mem_union_left _ (mem_filter.2 ⟨hxM, hxI, ?_⟩)
          refine mem_buildA (D.Mk_snd_mem hxM) hR (fun hU => hEx ?_)
          exact mem_filter.2 ⟨hU, x.1, hxI, hxM⟩
    _ ≤ _ := card_union_le _ _

lemma kap_mono {A A' : Finset α} {I I' : Finset β} (hA : A ⊆ A') (hI : I ⊆ I') :
    D.kap A I ≤ D.kap A' I' := by
  apply card_le_card
  intro x hx
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h1, hI h2, hA h3⟩

/-- 把 Good 归结为数值条件（(5) 用 ℚ 写）。 -/
lemma good_of_build {I : Finset β} {Extra Rem Don : Finset α} {DR : Finset β}
    (hI : I ⊆ D.R) (hEx : Extra ⊆ D.Us) (hRem : Rem ⊆ D.Xs ∪ D.Vs) (hps : D.pstar ∉ Rem)
    (hDon : Don ⊆ Rem ∩ D.Xs) (hDR : DR ⊆ D.H2 \ I) (hDRc : DR.card = Don.card)
    (h1 : (D.buildA Extra Rem).card + 3 * I.card ≤ r - 1)
    (h2 : 5 * y ≤ D.Z0 ∨ y + m ≤ (D.buildA Extra Rem).card)
    (h3 : (I.card ≤ c ∧ (D.buildA Extra Rem).card + I.card + t ≤ n) ∨
      ((D.buildA Extra Rem).card ≤ (n - m - 1) / 2 ∧
        (I.card ≤ c' ∨ (D.buildA Extra Rem).card + I.card ≤ b + t)))
    (h5 : (D.H2.card : ℚ) + D.E ≤
      (m : ℚ) - 2 + 2 * D.Vs.card + Don.card - ((Rem ∩ D.Xs).card - Don.card)
        - 4 * (Rem ∩ D.Vs).card + 4 * (I ∩ D.H2).card + 4 * D.kap (D.buildA Extra Rem) I
        - 3 * I.card - (D.Wb Extra).card) :
    D.Good (D.buildA Extra Rem) I Don DR := by
  refine ⟨buildA_sub_P hEx, hI, pstar_mem_buildA hps, ?_, hDR, hDRc, h1, h2, h3, ?_⟩
  · rw [Xs_sdiff_buildA hEx]; exact hDon
  · rw [Xs_sdiff_buildA hEx, Vs_sdiff_buildA hEx, buildA_inter_Us hEx]
    have hsd : ((Rem ∩ D.Xs) \ Don).card + Don.card = (Rem ∩ D.Xs).card :=
      card_sdiff_add_card_eq_card hDon
    have h5' : ((D.H2.card : ℤ) : ℚ) + ((D.E : ℤ) : ℚ) ≤
        (((m : ℤ) - 2 + 2 * D.Vs.card + Don.card - ((Rem ∩ D.Xs) \ Don).card
          - 4 * (Rem ∩ D.Vs).card + 4 * (I ∩ D.H2).card
          + 4 * (D.Mk.filter (fun x => x.1 ∈ I ∧ x.2 ∈ D.buildA Extra Rem)).card
          - 3 * I.card - (D.Wb Extra).card : ℤ) : ℚ) := by
      have hsdq : (((Rem ∩ D.Xs) \ Don).card : ℚ) = (Rem ∩ D.Xs).card - Don.card := by
        rw [← hsd]; push_cast; ring
      push_cast
      rw [hsdq]
      unfold kap at h5
      linarith
    exact_mod_cast h5'

end Data
end Pebbling.Sec56
