import SpherePack.SPXBase
import SpherePack.SPAux14

/-!
# The glued lattice of the back segment of Lemma 3 (§2.4 of the proof with explicit constants)

`u` copies of the regular representation of `(ZMod p)^k ≅ 𝔽_{p^k}` in line coordinates, `v` trivial
coordinates. The copy function of copy `κ` is `G_κ(y) = ∑_ℓ x(ℓ, κ, ℓ·y)`. The lattice: every `G_κ` is
integral, the first `k·nG` copies grouped by `k` lie in `J_*` (via an identification
`(ZMod p)^k ≃ 𝔽_{p^k}`), and the trivial coordinates lie in `p^{-s} ℤ^v` with `p^s w ≡ ψ(b)`.
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX Digit

/-- digit data for `(p, k, s)` (the conclusion of `Digit.digit_quotient` without the bounds) -/
structure DQ (p k s : ℕ) [Fact p.Prime] where
  m : ℕ
  J : AddSubgroup (Fin k → Fld p k → ℤ)
  ψ : (Fin k → Fld p k → ℤ) → (Fin m → Fin k → ZMod (p ^ s))
  JB : J ≤ Bk p k
  pJ : ∀ f ∈ Bk p k, (p ^ k : ℤ) • f ∈ J
  pψ : ∀ f ∈ Bk p k, ψ ((p ^ k : ℤ) • f) = 0
  add : ∀ f ∈ J, ∀ g ∈ J, ψ (f + g) = ψ f + ψ g
  surj : ∀ y, ∃ f ∈ J, ψ f = y
  tr : ∀ a f, f ∈ J → transl p k a f ∈ J ∧ ψ (transl p k a f) = ψ f
  mul : ∀ c' f, f ∈ J → mulPerm p k c' f ∈ J
  ker : ∀ (G : Finset (Fin m)) c' f, f ∈ J → (∀ g ∈ G, ψ f g = 0) →
    ∀ g ∈ G, ψ (mulPerm p k c' f) g = 0

lemma mem_Bk {p k : ℕ} [Fact p.Prime] (f : Fin k → Fld p k → ℤ) :
    f ∈ Bk p k ↔ ∀ i, ∑ x, f i x = 0 := Iff.rfl

namespace DQ
variable {p k s : ℕ} [Fact p.Prime] (D : DQ p k s)

/-- `ψ` as an additive map on `J` -/
def ψJ : D.J →+ (Fin D.m → Fin k → ZMod (p ^ s)) where
  toFun f := D.ψ f.1
  map_zero' := by
    have h := D.add 0 D.J.zero_mem 0 D.J.zero_mem
    rw [add_zero] at h
    show D.ψ 0 = 0
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_add' f g := D.add f.1 f.2 g.1 g.2

lemma ψ_zero : D.ψ 0 = 0 := D.ψJ.map_zero

lemma ψ_zsmul (n : ℤ) (f : Fin k → Fld p k → ℤ) (hf : f ∈ D.J) : D.ψ (n • f) = n • D.ψ f :=
  map_zsmul D.ψJ n ⟨f, hf⟩

end DQ

/-- back-segment data: digit data, the number of groups, and the fitting conditions -/
structure BD (p k u v s : ℕ) [Fact p.Prime] where
  D : DQ p k s
  nG : ℕ
  hk : 0 < k
  hs : s ≤ k
  hm : 0 < D.m
  hcap : (v + k - 1) / k ≤ nG * D.m
  hu : k * nG ≤ u
  hkv : k ∣ v

variable {p k : ℕ} [Fact p.Prime]

/-- the copy function `G_κ(y) = ∑_ℓ x(ℓ, κ, ℓ·y)` -/
def Gc {u v : ℕ} (x : FibE p k u v) (κ : Fin u) (y : Fin k → ZMod p) : ℝ :=
  ∑ ℓ : Line p k, x (Sum.inl (ℓ, κ, SPReg.dot p k ℓ.1 y))

lemma Gc_add {u v : ℕ} (x x' : FibE p k u v) (κ : Fin u) (y : Fin k → ZMod p) :
    Gc (x + x') κ y = Gc x κ y + Gc x' κ y := by
  simp [Gc, Finset.sum_add_distrib]

lemma Gc_zsmul {u v : ℕ} (n : ℤ) (x : FibE p k u v) (κ : Fin u) (y : Fin k → ZMod p) :
    Gc (n • x) κ y = n * Gc x κ y := by
  simp [Gc, Finset.mul_sum]

lemma Gc_smul {u v : ℕ} (c : ℝ) (x : FibE p k u v) (κ : Fin u) (y : Fin k → ZMod p) :
    Gc (c • x) κ y = c * Gc x κ y := by
  simp [Gc, Finset.mul_sum]

lemma Gc_zero {u v : ℕ} (κ : Fin u) (y : Fin k → ZMod p) : Gc (0 : FibE p k u v) κ y = 0 := by
  simp [Gc]

lemma Gc_eq_synth {u v : ℕ} (x : FibE p k u v) (κ : Fin u) :
    Gc x κ = SPAux.synth 0 (fun ℓ t => x (Sum.inl (ℓ, κ, t))) := by
  funext y; simp [Gc, SPAux.synth]

/-- line coordinates are recovered from the copy function -/
lemma coord_eq_coefL {u v : ℕ} (x : FibE p k u v) (κ : Fin u)
    (hx : ∀ ℓ, ∑ t, x (Sum.inl (ℓ, κ, t)) = 0) (ℓ : Line p k) (t : ZMod p) :
    x (Sum.inl (ℓ, κ, t)) = SPAux.coefL ℓ (Gc x κ) t := by
  rw [Gc_eq_synth, SPAux.coefL_synth 0 _ hx]

lemma dot_sub_right' (l y a : Fin k → ZMod p) :
    SPReg.dot p k l (y - a) = SPReg.dot p k l y - SPReg.dot p k l a := by
  simp [SPReg.dot, mul_sub, Finset.sum_sub_distrib]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

/-- an identification `(ZMod p)^k ≃ 𝔽_{p^k}` -/
def e : (Fin k → ZMod p) ≃ₗ[ZMod p] Fld p k :=
  LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, GaloisField.finrank p B.hk.ne'])

/-- copy of position `i` in group `j` -/
def cp (j : Fin B.nG) (i : Fin k) : Fin u :=
  ⟨j.1 * k + i.1, by
    have hj := j.2; have hi := i.2; have hu := B.hu
    calc j.1 * k + i.1 < j.1 * k + k := by omega
      _ = (j.1 + 1) * k := by ring
      _ ≤ B.nG * k := Nat.mul_le_mul_right _ hj
      _ = k * B.nG := by ring
      _ ≤ u := hu⟩

lemma cp_val (j : Fin B.nG) (i : Fin k) : (B.cp j i).1 = j.1 * k + i.1 := rfl

lemma oj_lt (m' : Fin v) : m'.1 / k / B.D.m < B.nG := by
  rw [Nat.div_lt_iff_lt_mul B.hm]
  have hv : 1 ≤ v := by have := m'.2; omega
  have h1 : m'.1 / k ≤ (v - 1) / k := Nat.div_le_div_right (by have := m'.2; omega)
  have h2 : (v + k - 1) / k = (v - 1) / k + 1 := by
    rw [show v + k - 1 = v - 1 + k by omega, Nat.add_div_right _ B.hk]
  have h3 := B.hcap
  omega

/-- output index `m' ↦ (group, slot, position)` -/
def oj (m' : Fin v) : Fin B.nG := ⟨m'.1 / k / B.D.m, B.oj_lt m'⟩
def og (m' : Fin v) : Fin B.D.m := ⟨m'.1 / k % B.D.m, Nat.mod_lt _ B.hm⟩
def oi (m' : Fin v) : Fin k := ⟨m'.1 % k, Nat.mod_lt _ B.hk⟩

/-- the total gluing map -/
def ψt (b : Fin B.nG → Fin k → Fld p k → ℤ) (m' : Fin v) : ZMod (p ^ s) :=
  B.D.ψ (b (B.oj m')) (B.og m') (B.oi m')

lemma ψt_add (b b' : Fin B.nG → Fin k → Fld p k → ℤ) (hb : ∀ j, b j ∈ B.D.J)
    (hb' : ∀ j, b' j ∈ B.D.J) : B.ψt (b + b') = B.ψt b + B.ψt b' := by
  funext m'
  simp only [ψt, Pi.add_apply]
  rw [B.D.add _ (hb _) _ (hb' _)]
  rfl

lemma ψt_zsmul (n : ℤ) (b : Fin B.nG → Fin k → Fld p k → ℤ) (hb : ∀ j, b j ∈ B.D.J) :
    B.ψt (n • b) = n • B.ψt b := by
  funext m'
  simp only [ψt, Pi.smul_apply]
  rw [B.D.ψ_zsmul n _ (hb _)]
  rfl

lemma ψt_zero : B.ψt 0 = 0 := by
  funext m'
  simp only [ψt, Pi.zero_apply]
  rw [B.D.ψ_zero]
  rfl

/-- membership in the glued lattice -/
def Mem (x : FibE p k u v) : Prop :=
  (∀ ℓ κ, ∑ t, x (Sum.inl (ℓ, κ, t)) = 0) ∧ (∀ κ y, ∃ n : ℤ, Gc x κ y = n) ∧
    ∃ b : Fin B.nG → Fin k → Fld p k → ℤ, (∀ j, b j ∈ B.D.J) ∧
      (∀ j i z, Gc x (B.cp j i) (B.e.symm z) = b j i z) ∧
      ∃ w : Fin v → ℤ, (∀ m', (p : ℝ) ^ s * x (Sum.inr m') = w m') ∧
        ∀ m', (w m' : ZMod (p ^ s)) = B.ψt b m'

/-- the glued lattice -/
def Γ : Submodule ℤ (FibE p k u v) where
  carrier := {x | B.Mem x}
  add_mem' := by
    rintro x x' ⟨h1, h2, b, hb, hbx, w, hw, hwψ⟩ ⟨h1', h2', b', hb', hbx', w', hw', hwψ'⟩
    refine ⟨fun ℓ κ => ?_, fun κ y => ?_, b + b', fun j => B.D.J.add_mem (hb j) (hb' j),
      fun j i z => ?_, w + w', fun m' => ?_, fun m' => ?_⟩
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, h1 ℓ κ, h1' ℓ κ, add_zero]
    · obtain ⟨n, hn⟩ := h2 κ y
      obtain ⟨n', hn'⟩ := h2' κ y
      exact ⟨n + n', by rw [Gc_add, hn, hn']; push_cast; ring⟩
    · rw [Gc_add, hbx, hbx']; simp
    · simp only [PiLp.add_apply, mul_add, hw, hw', Pi.add_apply]; push_cast; ring
    · rw [B.ψt_add b b' hb hb']
      simp only [Pi.add_apply]; push_cast; rw [hwψ, hwψ']
  zero_mem' := by
    refine ⟨fun ℓ κ => by simp, fun κ y => ⟨0, by simp [Gc_zero]⟩, 0, fun j => B.D.J.zero_mem,
      fun j i z => by simp [Gc_zero], 0, fun m' => by simp, fun m' => ?_⟩
    rw [B.ψt_zero]; simp
  smul_mem' := by
    rintro n x ⟨h1, h2, b, hb, hbx, w, hw, hwψ⟩
    refine ⟨fun ℓ κ => ?_, fun κ y => ?_, n • b, fun j => B.D.J.zsmul_mem (hb j) n,
      fun j i z => ?_, n • w, fun m' => ?_, fun m' => ?_⟩
    · simp only [PiLp.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, h1 ℓ κ, mul_zero]
    · obtain ⟨m, hm⟩ := h2 κ y
      exact ⟨n * m, by rw [Gc_zsmul, hm]; push_cast; ring⟩
    · rw [Gc_zsmul, hbx]; simp
    · simp only [PiLp.smul_apply, zsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
      rw [show (p : ℝ) ^ s * (n * x (Sum.inr m')) = n * ((p : ℝ) ^ s * x (Sum.inr m')) by ring, hw]
      push_cast; ring
    · rw [B.ψt_zsmul n b hb]
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rw [hwψ]; simp

lemma mem_Γ (x : FibE p k u v) : x ∈ B.Γ ↔ B.Mem x := Iff.rfl

/-! ### The sandwich -/

lemma sandwich1 (x : FibE p k u v) (hx : x ∈ fibR p k u v) : ((p : ℝ) ^ k) • x ∈ B.Γ := by
  obtain ⟨hx1, hx2⟩ := hx
  choose mx hmx using hx2
  have hsum0 : ∀ ℓ κ, ∑ t : ZMod p, mx (Sum.inl (ℓ, κ, t)) = 0 := by
    intro ℓ κ
    have := hx1 ℓ κ
    simp only [hmx] at this
    exact_mod_cast this
  have hG : ∀ κ y, Gc x κ y = ((∑ ℓ : Line p k, mx (Sum.inl (ℓ, κ, SPReg.dot p k ℓ.1 y)) : ℤ) : ℝ) := by
    intro κ y; simp [Gc, hmx]
  let bx : Fin B.nG → Fin k → Fld p k → ℤ := fun j i z =>
    ∑ ℓ : Line p k, mx (Sum.inl (ℓ, B.cp j i, SPReg.dot p k ℓ.1 (B.e.symm z)))
  have hbxB : ∀ j, bx j ∈ Bk p k := by
    intro j
    rw [mem_Bk]
    intro i
    have h1 : ∑ z : Fld p k, bx j i z = ∑ y : Fin k → ZMod p, bx j i (B.e y) :=
      (Fintype.sum_equiv B.e.toEquiv (fun y => bx j i (B.e y)) (bx j i) (fun y => rfl)).symm
    rw [h1]
    simp only [bx, LinearEquiv.symm_apply_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [SPAux.sum_dot ℓ (fun t => mx (Sum.inl (ℓ, B.cp j i, t))), hsum0, smul_zero]
  refine ⟨fun ℓ κ => ?_, fun κ y => ?_, fun j => (p ^ k : ℤ) • bx j, fun j => B.D.pJ _ (hbxB j),
    fun j i z => ?_, fun m' => p ^ (s + k) * mx (Sum.inr m'), fun m' => ?_, fun m' => ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx1 ℓ κ, mul_zero]
  · refine ⟨p ^ k * ∑ ℓ : Line p k, mx (Sum.inl (ℓ, κ, SPReg.dot p k ℓ.1 y)), ?_⟩
    rw [Gc_smul, hG]; push_cast; ring
  · rw [Gc_smul, hG]; simp [bx]
  · simp only [PiLp.smul_apply, smul_eq_mul, hmx]; push_cast; ring
  · simp only [ψt]
    rw [B.D.pψ _ (hbxB _)]
    simp only [Pi.zero_apply]
    have h0 : ((p : ZMod (p ^ s))) ^ s = 0 := by
      rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    push_cast
    rw [pow_add, h0]
    simp

lemma sandwich2 (x : FibE p k u v) (hx : x ∈ B.Γ) : ((p : ℝ) ^ k) • x ∈ fibR p k u v := by
  obtain ⟨h1, h2, b, hb, hbx, w, hw, hwψ⟩ := hx
  refine ⟨fun ℓ κ => ?_, fun y => ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1 ℓ κ, mul_zero]
  · rcases y with ⟨ℓ, κ, t⟩ | m'
    · obtain ⟨n, hn⟩ := SPAux.int_mul_coefL (k := k) le_rfl
        (SPAux.one_le_v_of_line ℓ) (Gc x κ) (h2 κ) ℓ t
      refine ⟨n, ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [coord_eq_coefL x κ (h1 · κ) ℓ t, hn]
    · refine ⟨p ^ (k - s) * w m', ?_⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      have h := hw m'
      have hks : (p : ℝ) ^ k = (p : ℝ) ^ (k - s) * (p : ℝ) ^ s := by
        rw [← pow_add]; congr 1; have := B.hs; omega
      rw [hks, mul_assoc, h]; push_cast; ring

/-! ### Translations -/

lemma Gc_transl (a : Fin k → ZMod p) (x : FibE p k u v) (κ : Fin u) (y : Fin k → ZMod p) :
    Gc (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x) κ y = Gc x κ (y - a) := by
  simp only [Gc, SPAux.piLpCongrLeft_apply']
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [dot_sub_right']
  rfl

lemma transl_mem (a : Fin k → ZMod p) (x : FibE p k u v) (hx : x ∈ B.Γ) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (fibTransl p k u v a) x ∈ B.Γ := by
  obtain ⟨h1, h2, b, hb, hbx, w, hw, hwψ⟩ := hx
  refine ⟨fun ℓ κ => ?_, fun κ y => ?_, fun j => transl p k (B.e a) (b j),
    fun j => (B.D.tr _ _ (hb j)).1, fun j i z => ?_, w, fun m' => ?_, fun m' => ?_⟩
  · simp only [SPAux.piLpCongrLeft_apply']
    have := h1 ℓ κ
    rw [← this]
    exact Fintype.sum_equiv (Equiv.subRight (lin ℓ a)) _ _ (fun t => rfl)
  · rw [Gc_transl]; exact h2 κ (y - a)
  · rw [Gc_transl]
    simp only [transl]
    rw [← hbx, map_sub, LinearEquiv.symm_apply_apply]
  · simp only [SPAux.piLpCongrLeft_apply']
    exact hw m'
  · rw [hwψ m']
    simp only [ψt]
    rw [(B.D.tr _ _ (hb _)).2]

end BD
end SPXBAux
end SpherePack
