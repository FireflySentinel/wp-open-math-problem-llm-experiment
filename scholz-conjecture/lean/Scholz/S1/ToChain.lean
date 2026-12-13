module

public import Scholz.Chain
public import Scholz.Defs

@[expose] public section

/-!
# 列表形式的加法链转成 `Chain`

对每个 a_j（j > 0）固定一次分解 a_j = a_s + a_t，取较大父为 bp j，较小父为 sp j。
-/

namespace Scholz

/-- 列表形式的加法链给出一个 `Chain`，项数相同，末项相同。 -/
theorem exists_chain_of_list (ch : List ℕ) (hch : IsAdditionChain ch) {Y : ℕ}
    (hlast : ch.getLast? = some Y) :
    ∃ C : Chain, C.N + 1 = ch.length ∧ C.a C.N = Y ∧ ∀ j, j ≤ C.N → C.a j = ch.getD j 0 := by
  obtain ⟨hhead, hsorted, hsum⟩ := hch
  set L := ch.length with hL
  have hL0 : 0 < L := by
    cases ch with
    | nil => simp at hhead
    | cons _ _ => simp [hL]
  set a : ℕ → ℕ := fun j => ch.getD j 0 with ha
  have ha_get : ∀ j (h : j < L), a j = ch[j] := fun j h => by
    simp [ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have hmono : ∀ i j, i < j → j < L → a i < a j := by
    intro i j hij hj
    rw [ha_get i (by omega), ha_get j hj]
    exact List.pairwise_iff_getElem.mp hsorted i j (by omega) hj hij
  have ha0 : a 0 = 1 := by
    cases ch with
    | nil => simp at hhead
    | cons x t => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [ha, hhead]
  have hpos : ∀ j, j < L → 1 ≤ a j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · have := hmono 0 j hj0 hj; omega
  have hidx : ∀ y ∈ ch, ∃ i, i < L ∧ a i = y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨i, hi, ha_get i hi⟩
  have hlt_of : ∀ i j, i < L → j < L → a i < a j → i < j := by
    intro i j hi hj h
    by_contra hc; push Not at hc
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · have := hmono j i hc hi; omega
    · omega
  have hdec : ∀ j, 0 < j → j < L →
      ∃ i1 i2, i2 ≤ i1 ∧ i1 < j ∧ a j = a i1 + a i2 := by
    intro j hj0 hj
    have hx : a j ∈ ch := by rw [ha_get j hj]; exact List.getElem_mem hj
    have hx1 : a j ≠ 1 := by have := hmono 0 j hj0 hj; omega
    obtain ⟨y, hy, z, hz, hyz⟩ := hsum (a j) hx hx1
    obtain ⟨iy, hiy, rfl⟩ := hidx y hy
    obtain ⟨iz, hiz, rfl⟩ := hidx z hz
    have hy1 := hpos iy hiy
    have hz1 := hpos iz hiz
    have hiyj : iy < j := hlt_of iy j hiy hj (by omega)
    have hizj : iz < j := hlt_of iz j hiz hj (by omega)
    rcases le_total iz iy with h | h
    · exact ⟨iy, iz, h, hiyj, hyz⟩
    · exact ⟨iz, iy, h, hizj, by omega⟩
  choose! bp sp hle hlt heq using hdec
  refine ⟨{
    N := L - 1
    a := a
    bp := bp
    sp := sp
    a_zero := ha0
    a_lt_succ := fun j hj => hmono j (j + 1) (by omega) (by omega)
    bp_lt := fun j h0 hN => hlt j h0 (by omega)
    sp_le_bp := fun j h0 hN => hle j h0 (by omega)
    a_eq := fun j h0 hN => heq j h0 (by omega) }, by simp; omega, ?_, fun j _ => rfl⟩
  show a (L - 1) = Y
  rw [List.getLast?_eq_getElem?] at hlast
  simp only [ha, List.getD_eq_getElem?_getD]
  rw [hL, hlast]
  rfl

end Scholz
