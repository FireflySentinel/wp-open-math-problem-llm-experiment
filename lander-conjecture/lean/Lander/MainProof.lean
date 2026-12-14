import Lander.CellTable
import Lander.Fourier

/-!
# Main Proof: Pointwise `±2` Property, Flat Spectrum, and Difference Set

This module combines:
- the closed-form 256-packet construction `pktFormula` (`Lander.Construction`),
- the kernel-verified 792-atom bijection (`Lander.CellTable`), and
- the Fourier inversion machinery (`Lander.Fourier`)

to define `F : GAdd → ℤ`, prove `∀ x, F x = 2 ∨ F x = -2`, `F̂(0) = 768`, and
`|F̂(ψ)|² = 768²` for every character `ψ`, and deduce that `D = {x | F x = -2}` is a
`(147456, 73536, 36672)` difference set in `G = C₉ × C₈³ × C₂⁵`.
-/

namespace Lander

/-! ### Unpacking the 792-atom bijection -/

/-- Fast radix packet lookup (equal to `pktFormula` on all 256 labels). -/
abbrev pkt (μ : Label) : Packet := pktFast μ.1 (sHi μ.2) (sLo μ.2)

/-- Packet-side atom index (792 elements total). -/
abbrev PacketSlot : Type := Σ μ : Label, Fin (packetArity (pkt μ))

/-- Cell-side atom index (792 elements total). -/
abbrev CellSlot : Type := Σ c : Cell, Fin (cellArity (cellSpec c.1 c.2.1 c.2.2))

private lemma checkPkt_spec (μ : Label) (k : Fin (packetArity (pkt μ))) :
    let res := toCellRaw μ.1 (sHi μ.2) (sLo μ.2) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le _)⟩
    let c := res.1
    let j := res.2
    let d := cellSpec c.1 c.2.1 c.2.2
    ∃ hj : j.val < cellArity d,
      (toPacketRaw c.1 c.2.1 c.2.2 j).1 = μ ∧
      (toPacketRaw c.1 c.2.1 c.2.2 j).2.val = k.val ∧
      packetAtom μ (pkt μ) k = cellAtom c d ⟨j.val, hj⟩ := by
  have hall := checkPktTau_all μ.1
  unfold checkPktTau at hall
  rw [List.all_eq_true] at hall
  have h1 := hall (sHi μ.2) (List.mem_finRange _)
  rw [List.all_eq_true] at h1
  have h2 := h1 (sLo μ.2) (List.mem_finRange _)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_finRange _)
  dsimp only at h3
  set res := toCellRaw μ.1 (sHi μ.2) (sLo μ.2) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le _)⟩
  have hmk : (μ.1, mkS (sHi μ.2) (sLo μ.2)) = μ := Prod.ext rfl (mkS_sHi_sLo μ.2)
  rw [hmk] at h3
  split_ifs at h3 with hj
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨hj, h3.1.1, h3.1.2, h3.2⟩

private lemma checkCell_spec (c : Cell) (j : Fin (cellArity (cellSpec c.1 c.2.1 c.2.2))) :
    let res := toPacketRaw c.1 c.2.1 c.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (cellArity_le _)⟩
    let μ := res.1
    let k := res.2
    ∃ _hk : k.val < packetArity (pkt μ),
      (toCellRaw μ.1 (sHi μ.2) (sLo μ.2) k).1 = c ∧
      (toCellRaw μ.1 (sHi μ.2) (sLo μ.2) k).2.val = j.val := by
  have hall := checkCellRow_all c.1
  unfold checkCellRow at hall
  rw [List.all_eq_true] at hall
  have h1 := hall c.2.1 (List.mem_finRange _)
  rw [List.all_eq_true] at h1
  have h2 := h1 c.2.2 (List.mem_finRange _)
  rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_finRange _)
  dsimp only at h3
  split_ifs at h3 with hk
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨hk, h3.1, h3.2⟩

private lemma sigma_fin_ext {α : Type} {n : α → ℕ} {a₁ a₂ : α} {k₁ : Fin (n a₁)} {k₂ : Fin (n a₂)}
    (ha : a₁ = a₂) (hk : k₁.val = k₂.val) : (⟨a₁, k₁⟩ : Σ a, Fin (n a)) = ⟨a₂, k₂⟩ := by
  subst ha
  congr 1
  exact Fin.ext hk

/-- Explicit bijection between the 792 packet slots and the 792 cell slots. -/
noncomputable def slotEquiv : PacketSlot ≃ CellSlot where
  toFun s :=
    let res := toCellRaw s.1.1 (sHi s.1.2) (sLo s.1.2)
      ⟨s.2.val, Nat.lt_of_lt_of_le s.2.isLt (packetArity_le _)⟩
    ⟨res.1, ⟨res.2.val, (checkPkt_spec s.1 s.2).choose⟩⟩
  invFun t :=
    let res := toPacketRaw t.1.1 t.1.2.1 t.1.2.2
      ⟨t.2.val, Nat.lt_of_lt_of_le t.2.isLt (cellArity_le _)⟩
    ⟨res.1, ⟨res.2.val, (checkCell_spec t.1 t.2).choose⟩⟩
  left_inv := by
    rintro ⟨μ, k⟩
    have h := (checkPkt_spec μ k).choose_spec
    dsimp only
    set res := toCellRaw μ.1 (sHi μ.2) (sLo μ.2)
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le _)⟩
    have hfin : (⟨res.2.val, Nat.lt_of_lt_of_le (checkPkt_spec μ k).choose (cellArity_le _)⟩ : Fin 4) = res.2 :=
      Fin.ext rfl
    refine @sigma_fin_ext Label (fun μ => packetArity (pkt μ)) _ _ _ _ ?_ ?_
    · rw [hfin]; exact h.1
    · dsimp only; rw [hfin]; exact h.2.1
  right_inv := by
    rintro ⟨c, j⟩
    have h := (checkCell_spec c j).choose_spec
    dsimp only
    set res := toPacketRaw c.1 c.2.1 c.2.2
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (cellArity_le _)⟩
    have hfin : (⟨res.2.val, Nat.lt_of_lt_of_le (checkCell_spec c j).choose (packetArity_le _)⟩ : Fin 6) = res.2 :=
      Fin.ext rfl
    refine @sigma_fin_ext Cell (fun c => cellArity (cellSpec c.1 c.2.1 c.2.2)) _ _ _ _ ?_ ?_
    · rw [hfin]; exact h.1
    · dsimp only; rw [hfin]; exact h.2

lemma atom_slotEquiv (s : PacketSlot) :
    packetAtom s.1 (pkt s.1) s.2 =
      cellAtom (slotEquiv s).1 (cellSpec (slotEquiv s).1.1 (slotEquiv s).1.2.1 (slotEquiv s).1.2.2)
        (slotEquiv s).2 :=
  (checkPkt_spec s.1 s.2).choose_spec.2.2

/-! ### Definition of `F : GAdd → ℤ` and pointwise `±2` proof -/

/-- Evaluate a single atomic pulse entry at `x ∈ GAdd`. -/
def evalAtom (a : Atom) (x : GAdd) : ℤ :=
  a.coeff * canonicalPulse a.cell a.label x

/-- Evaluate a packet `p` with label `μ` at `x ∈ GAdd`. -/
def evalPacket (μ : Label) (p : Packet) (x : GAdd) : ℤ :=
  ∑ k : Fin (packetArity p), evalAtom (packetAtom μ p k) x

/-- The constructed `±2`-valued function `F : GAdd → ℤ` (Sections 1–4). -/
def F (x : GAdd) : ℤ :=
  ∑ μ : Label, evalPacket μ (pktFormula μ) x

private lemma cellAtom_cell (c : Cell) (d : CellData) (k : Fin (cellArity d)) :
    (cellAtom c d k).cell = c := by
  cases d <;> cases k <;> simp [cellAtom]
  rename_i v _
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

private lemma packetAtom_label (μ : Label) (p : Packet) (k : Fin (packetArity p)) :
    (packetAtom μ p k).label = μ := by
  cases p with
  | L i j u b => cases k; rfl
  | N i neg b2 =>
    rcases k with ⟨k, hk⟩
    dsimp only [packetAtom]
    split_ifs <;> rfl
  | Q r u b w y =>
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

lemma F_eq_cell (x : GAdd) :
    F x = ∑ k : Fin (cellArity (cellSpec (cellOffsetEquiv.symm x).1.1
      (cellOffsetEquiv.symm x).1.2.1 (cellOffsetEquiv.symm x).1.2.2)),
      evalAtom (cellAtom (cellOffsetEquiv.symm x).1
        (cellSpec (cellOffsetEquiv.symm x).1.1
          (cellOffsetEquiv.symm x).1.2.1 (cellOffsetEquiv.symm x).1.2.2) k) x := by
  have h1 : F x = ∑ μ : Label, evalPacket μ (pkt μ) x := by
    unfold F
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← pkt_eq_formula]
  rw [h1]
  unfold evalPacket
  have hsig1 :
      (∑ s : PacketSlot, evalAtom (packetAtom s.1 (pkt s.1) s.2) x) =
        ∑ μ : Label, ∑ k : Fin (packetArity (pkt μ)), evalAtom (packetAtom μ (pkt μ) k) x :=
    Fintype.sum_sigma _
  have hsig2 :
      (∑ t : CellSlot, evalAtom (cellAtom t.1 (cellSpec t.1.1 t.1.2.1 t.1.2.2) t.2) x) =
        ∑ c : Cell, ∑ k : Fin (cellArity (cellSpec c.1 c.2.1 c.2.2)),
          evalAtom (cellAtom c (cellSpec c.1 c.2.1 c.2.2) k) x :=
    Fintype.sum_sigma _
  rw [← hsig1, Fintype.sum_equiv slotEquiv _
    (fun t => evalAtom (cellAtom t.1 (cellSpec t.1.1 t.1.2.1 t.1.2.2) t.2) x)
    (fun s => by rw [atom_slotEquiv s]), hsig2]
  set c₀ := (cellOffsetEquiv.symm x).1
  rw [Finset.sum_eq_single c₀]
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [evalAtom, cellAtom_cell, canonicalPulse]
    rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hc), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ c₀) hmem

private lemma four_pm1_sum_pm2 {t₀ t₁ t₂ t₃ : ℤ}
    (h0 : t₀ = 1 ∨ t₀ = -1) (h1 : t₁ = 1 ∨ t₁ = -1)
    (h2 : t₂ = 1 ∨ t₂ = -1) (h3 : t₃ = 1 ∨ t₃ = -1)
    (hprod : t₀ * t₁ * t₂ * t₃ = -1) :
    t₀ + t₁ + t₂ + t₃ = 2 ∨ t₀ + t₁ + t₂ + t₃ = -2 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

/-- **Pointwise `±2` Theorem (Section 2)**: `F(x) ∈ {-2, 2}` for all `x ∈ GAdd`. -/
theorem F_pm2 (x : GAdd) : F x = 2 ∨ F x = -2 := by
  rw [F_eq_cell x]
  set c₀ := (cellOffsetEquiv.symm x).1
  set a₀ := (cellOffsetEquiv.symm x).2
  have hv := cellSpec_valid c₀.1 c₀.2.1 c₀.2.2
  generalize hd : cellSpec c₀.1 c₀.2.1 c₀.2.2 = d at hv ⊢
  cases d with
  | one μ neg =>
    have hsum : (∑ k : Fin (cellArity (.one μ neg)), evalAtom (cellAtom c₀ (.one μ neg) k) x) =
        (if neg then -2 else 2) * charA μ a₀ := by
      change (∑ k : Fin 1, evalAtom (cellAtom c₀ (.one μ neg) k) x) = _
      rw [Fin.sum_univ_one]
      simp [evalAtom, cellAtom, canonicalPulse, c₀, a₀]
    rw [hsum]
    rcases charA_eq_one_or_neg_one μ a₀ with h | h <;> cases neg <;> simp [h]
  | four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃ =>
    have hsum :
        (∑ k : Fin (cellArity (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃)),
          evalAtom (cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) k) x) =
        signBool s₀ * charA μ₀ a₀ + signBool s₁ * charA μ₁ a₀ +
        signBool s₂ * charA μ₂ a₀ + signBool s₃ * charA μ₃ a₀ := by
      change (∑ k : Fin 4, evalAtom (cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) k) x) = _
      rw [Fin.sum_univ_four]
      have ha0 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (0 : Fin 4) =
          ⟨c₀, μ₀, signBool s₀⟩ := rfl
      have ha1 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (1 : Fin 4) =
          ⟨c₀, μ₁, signBool s₁⟩ := rfl
      have ha2 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (2 : Fin 4) =
          ⟨c₀, μ₂, signBool s₂⟩ := rfl
      have ha3 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (3 : Fin 4) =
          ⟨c₀, μ₃, signBool s₃⟩ := rfl
      rw [ha0, ha1, ha2, ha3]
      simp only [evalAtom, canonicalPulse, c₀, a₀, ↓reduceIte]
    rw [hsum]
    simp only [cellValid, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨hxor, hsgn⟩
    have hpm : ∀ (s : Bool) (μ : Label),
        signBool s * charA μ a₀ = 1 ∨ signBool s * charA μ a₀ = -1 := by
      intro s μ
      rcases signBool_eq_one_or_neg_one s with hs | hs <;>
      rcases charA_eq_one_or_neg_one μ a₀ with hc | hc <;> simp [hs, hc]
    have hprod :
        (signBool s₀ * charA μ₀ a₀) * (signBool s₁ * charA μ₁ a₀) *
        (signBool s₂ * charA μ₂ a₀) * (signBool s₃ * charA μ₃ a₀) = -1 := by
      have hrearr :
          (signBool s₀ * charA μ₀ a₀) * (signBool s₁ * charA μ₁ a₀) *
          (signBool s₂ * charA μ₂ a₀) * (signBool s₃ * charA μ₃ a₀) =
          (signBool s₀ * signBool s₁ * signBool s₂ * signBool s₃) *
          (charA μ₀ a₀ * charA μ₁ a₀ * charA μ₂ a₀ * charA μ₃ a₀) := by ring
      rw [hrearr]
      have h1 : signBool s₀ * signBool s₁ * signBool s₂ * signBool s₃ = -1 := by
        calc signBool s₀ * signBool s₁ * signBool s₂ * signBool s₃
            = signBool (xor s₀ s₁) * signBool (xor s₂ s₃) := by rw [signBool_xor, signBool_xor]; ring
          _ = signBool (xor (xor s₀ s₁) (xor s₂ s₃)) := (signBool_xor _ _).symm
          _ = signBool true := by rw [hsgn]
          _ = -1 := rfl
      have h2 : charA μ₀ a₀ * charA μ₁ a₀ * charA μ₂ a₀ * charA μ₃ a₀ = 1 := by
        calc charA μ₀ a₀ * charA μ₁ a₀ * charA μ₂ a₀ * charA μ₃ a₀
            = charA (xorLabel μ₀ μ₁) a₀ * charA (xorLabel μ₂ μ₃) a₀ := by
                rw [charA_xor_left, charA_xor_left]; ring
          _ = charA (xorLabel (xorLabel μ₀ μ₁) (xorLabel μ₂ μ₃)) a₀ := (charA_xor_left _ _ _).symm
          _ = charA (0, 0) a₀ := by rw [hxor]
          _ = 1 := charA_zero_left a₀
      rw [h1, h2, mul_one]
    exact four_pm1_sum_pm2 (hpm s₀ μ₀) (hpm s₁ μ₁) (hpm s₂ μ₂) (hpm s₃ μ₃) hprod

/-! ### Flat Fourier Spectrum (Section 2) -/

noncomputable section

private lemma fourier_evalAtom (a : Atom) (ψ : DualG) :
    fourier (fun x => (evalAtom a x : ℂ)) ψ =
      (a.coeff : ℂ) * fourier (fun x => (canonicalPulse a.cell a.label x : ℂ)) ψ := by
  unfold fourier evalAtom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

private lemma fourier_evalPacket (μ : Label) (p : Packet) (ψ : DualG) :
    fourier (fun x => (evalPacket μ p x : ℂ)) ψ =
      ∑ k : Fin (packetArity p), fourier (fun x => (evalAtom (packetAtom μ p k) x : ℂ)) ψ := by
  unfold fourier evalPacket
  simp_rw [Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Only the single packet with label `μ = restrictA ψ` contributes to `F̂(ψ)`. -/
lemma fourier_F_eq_single (ψ : DualG) :
    fourier (fun x => (F x : ℂ)) ψ =
      fourier (fun x => (evalPacket (restrictA ψ) (pktFormula (restrictA ψ)) x : ℂ)) ψ := by
  unfold fourier F
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (restrictA ψ)]
  · intro μ _ hμ
    change fourier (fun x => (evalPacket μ (pktFormula μ) x : ℂ)) ψ = 0
    rw [fourier_evalPacket]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [fourier_evalAtom, fourier_canonicalPulse, packetAtom_label,
      ite_eq_right_iff.mpr (fun h => absurd h.symm hμ), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ (restrictA ψ)) hmem

private lemma charG_shift_three (ψ : DualG) (r₀ : ZMod 9) (v : Fin 3 → ZMod 8) (l : ℕ) :
    charG ψ (r₀ + (3 * l : ℕ), v, 0) =
      charG ψ (r₀, v, 0) * (zmodPow ζ₉ (ψ.1 * 3)) ^ l := by
  have hdecomp : (r₀ + (3 * l : ℕ), v, (0 : Fin 5 → ZMod 2)) =
      (r₀, v, 0) + l • ((3 : ZMod 9), 0, 0) := by
    refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
    simp [nsmul_eq_mul, mul_comm]
  rw [hdecomp, charG_add, charG_nsmul]
  congr 1
  simp [charG, zmodPow_zero]

private lemma theta3_pow_three (ψ : DualG) : (zmodPow ζ₉ (ψ.1 * 3)) ^ 3 = 1 := by
  rw [← zmodPow_nsmul isPrimitiveRoot_ζ₉.pow_eq_one]
  have h9 : (3 : ℕ) • (ψ.1 * (3 : ZMod 9)) = 0 := by
    rw [nsmul_eq_mul]
    have h0 : ((3 : ℕ) : ZMod 9) * 3 = 0 := by decide
    calc ((3 : ℕ) : ZMod 9) * (ψ.1 * 3) = ψ.1 * (((3 : ℕ) : ZMod 9) * 3) := by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [h9, zmodPow_zero]

/-- Each valid packet `L`, `N`, or `Q` at its matching character `restrictA ψ = μ` has
Fourier transform of squared modulus `768² = 256² · 9`. -/
theorem fourier_evalPacket_normSq (ψ : DualG) (p : Packet)
    (hvalid : packetValid (restrictA ψ) p = true) :
    Complex.normSq (fourier (fun x => (evalPacket (restrictA ψ) p x : ℂ)) ψ) = 768 ^ 2 := by
  set μ := restrictA ψ
  rw [fourier_evalPacket]
  cases p with
  | L i j u b =>
    set θ := zmodPow ζ₉ (ψ.1 * 3)
    have hsum :
        (∑ k : Fin (packetArity (.L i j u b)),
          fourier (fun x => (evalAtom (packetAtom μ (.L i j u b) k) x : ℂ)) ψ) =
        256 * charG ψ ((i.val : ZMod 9), liftVec u b, 0) *
          ∑ l : Fin 3, (if l = j then (1 : ℂ) else -2) * θ ^ l.val := by
      change (∑ k : Fin 3, fourier (fun x => (evalAtom (packetAtom μ (.L i j u b) k) x : ℂ)) ψ) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [fourier_evalAtom, fourier_canonicalPulse]
      simp only [packetAtom]
      have hcast : ((i.val + 3 * l.val : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * l.val : ℕ) := by
        push_cast; rfl
      rw [hcast, charG_shift_three]
      have hiff : (l.val = j.val) ↔ (l = j) := Fin.ext_iff.symm
      by_cases hlj : l = j
      · simp only [hlj, ↓reduceIte, Int.cast_one, μ, θ]
        ring
      · have hlv : l.val ≠ j.val := fun h => hlj (hiff.mp h)
        simp only [hlj, hlv, ↓reduceIte, Int.cast_neg, Int.cast_ofNat, μ, θ]
        ring
    rw [hsum, map_mul, map_mul, normSq_charG,
      normSq_L_factor θ (theta3_pow_three ψ) (normSq_zmodPow normSq_ζ₉ _) j]
    norm_num
  | N i neg b2 =>
    set θ := zmodPow ζ₉ (ψ.1 * 3)
    have hsum :
        (∑ k : Fin (packetArity (.N i neg b2)),
          fourier (fun x => (evalAtom (packetAtom μ (.N i neg b2) k) x : ℂ)) ψ) =
        256 * ((signBool neg : ℂ) * charG ψ ((i.val : ZMod 9), 0, 0) * (1 + θ + θ ^ 2) +
          charG ψ ((2 : ZMod 9), liftVec 0 b2, 0) * (-2 + θ + θ ^ 2)) := by
      change (∑ k : Fin 6, fourier (fun x => (evalAtom (packetAtom μ (.N i neg b2) k) x : ℂ)) ψ) = _
      rw [Fin.sum_univ_six]
      have hp0 : packetAtom μ (.N i neg b2) (0 : Fin 6) =
          ⟨(⟨i.val + 3 * 0, by omega⟩, 0, 0), μ, signBool neg⟩ := rfl
      have hp1 : packetAtom μ (.N i neg b2) (1 : Fin 6) =
          ⟨(⟨i.val + 3 * 1, by omega⟩, 0, 0), μ, signBool neg⟩ := rfl
      have hp2 : packetAtom μ (.N i neg b2) (2 : Fin 6) =
          ⟨(⟨i.val + 3 * 2, by omega⟩, 0, 0), μ, signBool neg⟩ := rfl
      have hp3 : packetAtom μ (.N i neg b2) (3 : Fin 6) =
          ⟨(⟨2 + 3 * 0, by omega⟩, 0, b2), μ, -2⟩ := rfl
      have hp4 : packetAtom μ (.N i neg b2) (4 : Fin 6) =
          ⟨(⟨2 + 3 * 1, by omega⟩, 0, b2), μ, 1⟩ := rfl
      have hp5 : packetAtom μ (.N i neg b2) (5 : Fin 6) =
          ⟨(⟨2 + 3 * 2, by omega⟩, 0, b2), μ, 1⟩ := rfl
      rw [hp0, hp1, hp2, hp3, hp4, hp5]
      simp only [fourier_evalAtom, fourier_canonicalPulse, μ, ↓reduceIte, liftVec_zero]
      have h0 : ((i.val + 3 * 0 : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * 0 : ℕ) := by push_cast; rfl
      have h1 : ((i.val + 3 * 1 : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * 1 : ℕ) := by push_cast; rfl
      have h2 : ((i.val + 3 * 2 : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * 2 : ℕ) := by push_cast; rfl
      have h3 : ((2 + 3 * 0 : ℕ) : ZMod 9) = (2 : ZMod 9) + (3 * 0 : ℕ) := by push_cast; rfl
      have h4 : ((2 + 3 * 1 : ℕ) : ZMod 9) = (2 : ZMod 9) + (3 * 1 : ℕ) := by push_cast; rfl
      have h5 : ((2 + 3 * 2 : ℕ) : ZMod 9) = (2 : ZMod 9) + (3 * 2 : ℕ) := by push_cast; rfl
      rw [h0, h1, h2, h3, h4, h5]
      rw [charG_shift_three, charG_shift_three, charG_shift_three,
        charG_shift_three, charG_shift_three, charG_shift_three]
      dsimp only [θ]
      push_cast
      ring
    rw [hsum, map_mul,
      normSq_N_factor θ (charG ψ ((i.val : ZMod 9), 0, 0))
        (charG ψ ((2 : ZMod 9), liftVec 0 b2, 0)) (signBool neg : ℂ)
        (theta3_pow_three ψ) (normSq_charG _ _) (normSq_charG _ _)
        (by cases neg <;> simp [signBool])]
    norm_num
  | Q r u b w y =>
    simp only [packetValid] at hvalid
    set g := liftVec u b
    set e := liftVec w y
    set z := e - g
    set ξ := charG ψ (0, z, 0)
    have hterm1 : charG ψ ((r.val : ZMod 9), e, 0) =
        charG ψ ((r.val : ZMod 9), g, 0) * ξ := by
      have hadd : ((r.val : ZMod 9), e, (0 : Fin 5 → ZMod 2)) =
          ((r.val : ZMod 9), g, 0) + (0, z, 0) := by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simp [z]
      rw [hadd, charG_add]
    have hterm2 :
        (signBool (dot3 μ.1 (highOther u b w y)) : ℂ) *
          charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) =
        charG ψ ((r.val : ZMod 9), g, 0) * ξ ^ 3 := by
      have hoth : liftVec w (xor8 y (xor8 u w)) + offsetVec (highOther u b w y) =
          g + (3 : ℕ) • z := by
        rw [liftVec_other_eq u b w y]
        change (3 : ℕ) • e - (2 : ℕ) • g = g + (3 : ℕ) • (e - g)
        rw [smul_sub]
        abel
      have hadd1 :
          ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)) + offsetVec (highOther u b w y),
            (0 : Fin 5 → ZMod 2)) =
          ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) + (0, offsetVec (highOther u b w y), 0) := by
        simp
      have hadd2 :
          ((r.val : ZMod 9), g + (3 : ℕ) • z, (0 : Fin 5 → ZMod 2)) =
          ((r.val : ZMod 9), g, 0) + (3 : ℕ) • (0, z, 0) := by
        simp
      have hchar :
          charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) *
            (signBool (dot3 μ.1 (highOther u b w y)) : ℂ) =
          charG ψ ((r.val : ZMod 9), g, 0) * ξ ^ 3 := by
        rw [← charG_offsetVec ψ (highOther u b w y), ← charG_add, ← hadd1, hoth, hadd2,
          charG_add, charG_nsmul]
      calc (signBool (dot3 μ.1 (highOther u b w y)) : ℂ) *
              charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0)
          = (charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) *
              (signBool (dot3 μ.1 (highOther u b w y)) : ℂ)) := by ring
        _ = charG ψ ((r.val : ZMod 9), g, 0) * ξ ^ 3 := hchar
    have hξ4 : ξ ^ 4 = -1 := by
      have h4 : (4 : ℕ) • ((0 : ZMod 9), z, (0 : Fin 5 → ZMod 2)) =
          (0, offsetVec (xor8 u w), 0) := by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simpa [z, e, g] using four_nsmul_sub_liftVec u b w y
      rw [show ξ ^ 4 = charG ψ ((4 : ℕ) • ((0 : ZMod 9), z, 0)) from (charG_nsmul _ _ 4).symm,
        h4, charG_offsetVec, hvalid]
      simp [signBool]
    have hsum :
        (∑ k : Fin (packetArity (.Q r u b w y)),
          fourier (fun x => (evalAtom (packetAtom μ (.Q r u b w y) k) x : ℂ)) ψ) =
        256 * charG ψ ((r.val : ZMod 9), g, 0) * (-1 + 2 * ξ + 2 * ξ ^ 3) := by
      change (∑ k : Fin 3, fourier (fun x => (evalAtom (packetAtom μ (.Q r u b w y) k) x : ℂ)) ψ) = _
      rw [Fin.sum_univ_three]
      have hq0 : packetAtom μ (.Q r u b w y) (0 : Fin 3) = ⟨(r, u, b), μ, -1⟩ := rfl
      have hq1 : packetAtom μ (.Q r u b w y) (1 : Fin 3) = ⟨(r, w, y), μ, 2⟩ := rfl
      have hq2 : packetAtom μ (.Q r u b w y) (2 : Fin 3) =
          ⟨(r, w, xor8 y (xor8 u w)), μ, 2 * signBool (dot3 μ.1 (highOther u b w y))⟩ := rfl
      rw [hq0, hq1, hq2]
      simp only [fourier_evalAtom, fourier_canonicalPulse, μ, ↓reduceIte]
      have h1' : ((2 : ℤ) : ℂ) * (256 * charG ψ ((r.val : ZMod 9), e, 0)) =
          256 * charG ψ ((r.val : ZMod 9), g, 0) * (2 * ξ) := by
        rw [hterm1]; push_cast; ring
      have h2' : ((2 * signBool (dot3 (restrictA ψ).1 (highOther u b w y)) : ℤ) : ℂ) *
          (256 * charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0)) =
          256 * charG ψ ((r.val : ZMod 9), g, 0) * (2 * ξ ^ 3) := by
        push_cast
        have := congrArg (fun t : ℂ => 512 * t) hterm2
        linear_combination this
      have h0' : ((-1 : ℤ) : ℂ) * (256 * charG ψ ((r.val : ZMod 9), g, 0)) =
          256 * charG ψ ((r.val : ZMod 9), g, 0) * (-1) := by
        push_cast; ring
      rw [h0', h1', h2']
      ring
    rw [hsum, map_mul, map_mul, normSq_charG, normSq_Q_factor ξ hξ4 (normSq_charG _ _)]
    norm_num

/-- **Flat Spectrum Theorem**: `|F̂(ψ)|² = 768²` for every character `ψ ∈ DualG`. -/
theorem fourier_F_norm (ψ : DualG) :
    Complex.normSq (fourier (fun x => (F x : ℂ)) ψ) = 768 ^ 2 := by
  rw [fourier_F_eq_single]
  exact fourier_evalPacket_normSq ψ (pktFormula (restrictA ψ)) (pktFormula_valid (restrictA ψ))

/-- Principal Fourier coefficient: `F̂(0) = 768`. -/
theorem fourier_F_zero : fourier (fun x => (F x : ℂ)) 0 = 768 := by
  rw [fourier_F_eq_single]
  have hres : restrictA (0 : DualG) = (0, 0) := by
    ext <;> decide
  have hpkt : pktFormula (0, 0) = Packet.N 0 false 0 := by decide
  rw [hres, hpkt, fourier_evalPacket]
  change (∑ k : Fin 6, fourier (fun x => (evalAtom (packetAtom (0, 0) (.N 0 false 0) k) x : ℂ)) 0) = 768
  rw [Fin.sum_univ_six]
  have hp0 : packetAtom (0, 0) (.N 0 false 0) (0 : Fin 6) = ⟨(0, 0, 0), (0, 0), 1⟩ := rfl
  have hp1 : packetAtom (0, 0) (.N 0 false 0) (1 : Fin 6) = ⟨(3, 0, 0), (0, 0), 1⟩ := rfl
  have hp2 : packetAtom (0, 0) (.N 0 false 0) (2 : Fin 6) = ⟨(6, 0, 0), (0, 0), 1⟩ := rfl
  have hp3 : packetAtom (0, 0) (.N 0 false 0) (3 : Fin 6) = ⟨(2, 0, 0), (0, 0), -2⟩ := rfl
  have hp4 : packetAtom (0, 0) (.N 0 false 0) (4 : Fin 6) = ⟨(5, 0, 0), (0, 0), 1⟩ := rfl
  have hp5 : packetAtom (0, 0) (.N 0 false 0) (5 : Fin 6) = ⟨(8, 0, 0), (0, 0), 1⟩ := rfl
  rw [hp0, hp1, hp2, hp3, hp4, hp5]
  simp only [fourier_evalAtom, fourier_canonicalPulse, hres, ↓reduceIte, charG_zero_left, mul_one]
  norm_num

/-! ### The Constructed Difference Set in `GAdd` and `G` -/

/-- The additive difference set `D = {x ∈ GAdd | F(x) = -2}`. -/
def DAdd : Finset GAdd :=
  Finset.univ.filter (fun x : GAdd => F x = -2)

theorem DAdd_isAddDifferenceSet : IsAddDifferenceSet DAdd 73536 36672 :=
  difference_set_of_flat_spectrum F F_pm2 fourier_F_zero fourier_F_norm

/-- The multiplicative difference set `D ⊆ G = C₉ × C₈³ × C₂⁵`. -/
def D : Finset G :=
  DAdd.map Multiplicative.ofAdd.toEmbedding

theorem D_isDifferenceSet : IsDifferenceSet D 73536 36672 :=
  isDifferenceSet_map_ofAdd DAdd_isAddDifferenceSet

end

end Lander
