import SpherePack.SPXBAux5

/-!
# Indices in the `J_*`-part: `[RJ : PJ] = [B^k : J_*]^{nG}` and `[PJ : KJ] = p^{s v}`
-/

open Module Real
noncomputable section
namespace SpherePack
namespace SPXBAux
open SPX LatGen Digit

variable {p k : ℕ} [Fact p.Prime]

namespace BD
variable {u v s : ℕ} (B : BD p k u v s)

lemma covol_RJ (𝓛 : Finset (Line p k)) :
    haveI := (B.RJ_lat 𝓛).1; haveI := (B.RJ_lat 𝓛).2
    haveI := (Rc_lat (p := p) (k := k) 𝓛).1; haveI := (Rc_lat (p := p) (k := k) 𝓛).2
    ZLattice.covolume (B.RJ 𝓛) = ZLattice.covolume (Rc 𝓛) ^ (B.nG * k) := by
  haveI := (B.RJ_lat 𝓛).1; haveI := (B.RJ_lat 𝓛).2
  haveI := (Rc_lat (p := p) (k := k) 𝓛).1; haveI := (Rc_lat (p := p) (k := k) 𝓛).2
  rw [covol_prod_const (Rc 𝓛) (B.RJ 𝓛) (fun f => Iff.rfl)]
  simp [Fintype.card_prod, Fintype.card_fin]

/-- integer group values -/
def bZ (f : B.YJ Finset.univ → ℝ) (j : Fin B.nG) (i : Fin k) (z : Fld p k) : ℤ :=
  ⌊B.bOf Finset.univ f j i z⌋

lemma bZ_eq (f : B.YJ Finset.univ → ℝ) (hf : f ∈ B.RJ Finset.univ) (j i z) :
    (B.bZ f j i z : ℝ) = B.bOf Finset.univ f j i z := by
  obtain ⟨n, hn⟩ := B.bOf_int _ f hf j i z
  rw [bZ, hn, Int.floor_intCast]

lemma bZ_of (f : B.YJ Finset.univ → ℝ) (b : Fin B.nG → Fin k → Fld p k → ℤ)
    (hb : ∀ j i z, B.bOf Finset.univ f j i z = b j i z) : B.bZ f = b := by
  funext j i z; rw [bZ, hb, Int.floor_intCast]

lemma bZ_add (f g : B.YJ Finset.univ → ℝ) (hf : f ∈ B.RJ Finset.univ) (hg : g ∈ B.RJ Finset.univ) :
    B.bZ (f + g) = B.bZ f + B.bZ g := by
  apply B.bZ_of
  intro j i z
  rw [bOf_add, ← B.bZ_eq f hf, ← B.bZ_eq g hg]; simp

lemma bZ_mem_Bk (f : B.YJ Finset.univ → ℝ) (hf : f ∈ B.RJ Finset.univ) (j : Fin B.nG) :
    B.bZ f j ∈ Bk p k := by
  rw [mem_Bk]; intro i
  have h := B.bOf_sum _ f j i
  simp only [← B.bZ_eq f hf] at h
  exact_mod_cast h

/-- Y-coordinates of group data -/
def yOf (b : Fin B.nG → Fin k → Fld p k → ℤ) : B.YJ Finset.univ → ℝ :=
  fun x => cY Finset.univ (fun y => (b x.1.1 x.1.2 (B.e y) : ℝ)) x.2

lemma bOf_yOf (b : Fin B.nG → Fin k → Fld p k → ℤ) (hb : ∀ j, b j ∈ Bk p k) (j i z) :
    B.bOf Finset.univ (B.yOf b) j i z = b j i z := by
  simp only [bOf, yOf]
  have h0 : ∑ y, ((b j i (B.e y) : ℤ) : ℝ) = 0 := by
    have := (mem_Bk (b j)).1 (hb j) i
    have h1 : ∑ y, b j i (B.e y) = ∑ z, b j i z :=
      Fintype.sum_equiv B.e.toEquiv _ _ (fun y => rfl)
    exact_mod_cast h1.trans this
  rw [gf_cY B.hk _ _ h0 (fun ℓ hℓ => absurd (Finset.mem_univ ℓ) hℓ)]
  simp

lemma yOf_mem (b : Fin B.nG → Fin k → Fld p k → ℤ) (hb : ∀ j, b j ∈ Bk p k) :
    B.yOf b ∈ B.RJ Finset.univ := by
  intro a y
  have := B.bOf_yOf b hb a.1 a.2 (B.e y)
  simp only [bOf, LinearEquiv.symm_apply_apply] at this
  exact ⟨_, this⟩

/-- the group values modulo `J_*` -/
def Φq : (B.RJ Finset.univ).toAddSubgroup →+ (Fin B.nG → (Bk p k ⧸ B.D.J.addSubgroupOf (Bk p k))) where
  toFun f := fun j => QuotientAddGroup.mk ⟨B.bZ f.1 j, B.bZ_mem_Bk f.1 f.2 j⟩
  map_zero' := by
    funext j
    have h0 : B.bZ 0 = 0 := B.bZ_of 0 0 (fun j i z => by
      rw [show B.bOf Finset.univ 0 j i z = 0 from gf_zero _ _]; simp)
    simp only [ZeroMemClass.coe_zero, h0, Pi.zero_apply]
    rfl
  map_add' f g := by
    funext j
    simp only [AddSubgroup.coe_add, B.bZ_add f.1 g.1 f.2 g.2, Pi.add_apply]
    rfl

lemma ker_Φq : B.Φq.ker = (B.PJ Finset.univ).toAddSubgroup.addSubgroupOf (B.RJ Finset.univ).toAddSubgroup := by
  ext f
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup]
  constructor
  · intro h
    refine ⟨f.2, B.bZ f.1, fun j => ?_, fun j i z => (B.bZ_eq f.1 f.2 j i z).symm⟩
    have hj := congrFun h j
    simp only [Φq, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hj
    exact hj
  · rintro ⟨_, b, hb, hbf⟩
    funext j
    simp only [Φq, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    rw [B.bZ_of f.1 b hbf]
    exact hb j

lemma Φq_surj : Function.Surjective B.Φq := by
  intro c
  choose r hr using fun j => QuotientAddGroup.mk_surjective (c j)
  let b : Fin B.nG → Fin k → Fld p k → ℤ := fun j => (r j).1
  have hb : ∀ j, b j ∈ Bk p k := fun j => (r j).2
  refine ⟨⟨B.yOf b, B.yOf_mem b hb⟩, ?_⟩
  funext j
  simp only [Φq, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← hr j]
  congr 1
  apply Subtype.ext
  exact congrFun (B.bZ_of _ b (B.bOf_yOf b hb)) j

theorem relIndex_PJ :
    (B.PJ Finset.univ).toAddSubgroup.relIndex (B.RJ Finset.univ).toAddSubgroup =
      (B.D.J.relIndex (Bk p k)) ^ B.nG := by
  rw [AddSubgroup.relIndex, ← B.ker_Φq, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ B.Φq_surj, AddSubgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin B.nG), Fintype.card_fin]
  rfl

/-! ### The kernel of `ψ` -/

lemma bZ_PJ (f : B.YJ Finset.univ → ℝ) (hf : f ∈ B.PJ Finset.univ) (j : Fin B.nG) :
    B.bZ f j ∈ B.D.J := by
  obtain ⟨_, b, hb, hbf⟩ := hf
  rw [B.bZ_of f b hbf]; exact hb j

def Ψq : (B.PJ Finset.univ).toAddSubgroup →+ (Fin v → ZMod (p ^ s)) where
  toFun f := B.ψt (B.bZ f.1)
  map_zero' := by
    have h0 : B.bZ 0 = 0 := B.bZ_of 0 0 (fun j i z => by
      rw [show B.bOf Finset.univ 0 j i z = 0 from gf_zero _ _]; simp)
    simp only [ZeroMemClass.coe_zero, h0, B.ψt_zero]
  map_add' f g := by
    simp only [AddSubgroup.coe_add]
    rw [B.bZ_add f.1 g.1 f.2.1 g.2.1, B.ψt_add _ _ (B.bZ_PJ f.1 f.2) (B.bZ_PJ g.1 g.2)]

lemma ker_Ψq : B.Ψq.ker = (B.KJ Finset.univ).toAddSubgroup.addSubgroupOf (B.PJ Finset.univ).toAddSubgroup := by
  ext f
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup]
  constructor
  · intro h
    exact ⟨f.2.1, B.bZ f.1, B.bZ_PJ f.1 f.2, fun j i z => (B.bZ_eq f.1 f.2.1 j i z).symm, h⟩
  · rintro ⟨_, b, hb, hbf, hψ⟩
    show B.ψt (B.bZ f.1) = 0
    rw [B.bZ_of f.1 b hbf]; exact hψ

lemma o_inj (m1 m2 : Fin v) (h1 : B.oj m1 = B.oj m2) (h2 : B.og m1 = B.og m2) (h3 : B.oi m1 = B.oi m2) :
    m1 = m2 := by
  have e1 : m1.1 / k / B.D.m = m2.1 / k / B.D.m := congrArg Fin.val h1
  have e2 : m1.1 / k % B.D.m = m2.1 / k % B.D.m := congrArg Fin.val h2
  have e3 : m1.1 % k = m2.1 % k := congrArg Fin.val h3
  have e4 : m1.1 / k = m2.1 / k := by
    rw [← Nat.div_add_mod (m1.1 / k) B.D.m, ← Nat.div_add_mod (m2.1 / k) B.D.m, e1, e2]
  apply Fin.ext
  rw [← Nat.div_add_mod m1.1 k, ← Nat.div_add_mod m2.1 k, e3, e4]

lemma Ψq_surj : Function.Surjective B.Ψq := by
  intro y
  classical
  let T : Fin B.nG → Fin B.D.m → Fin k → ZMod (p ^ s) := fun j g i =>
    if h : ∃ m', B.oj m' = j ∧ B.og m' = g ∧ B.oi m' = i then y h.choose else 0
  choose b hbJ hbψ using fun j => B.D.surj (T j)
  have hb : ∀ j, b j ∈ Bk p k := fun j => B.D.JB (hbJ j)
  have hψ : B.ψt b = y := by
    funext m'
    simp only [ψt, hbψ, T]
    have hex : ∃ m'', B.oj m'' = B.oj m' ∧ B.og m'' = B.og m' ∧ B.oi m'' = B.oi m' :=
      ⟨m', rfl, rfl, rfl⟩
    rw [dif_pos hex]
    have hs := hex.choose_spec
    rw [B.o_inj _ _ hs.1 hs.2.1 hs.2.2]
  have hmem : B.yOf b ∈ B.PJ Finset.univ :=
    ⟨B.yOf_mem b hb, b, hbJ, B.bOf_yOf b hb⟩
  refine ⟨⟨B.yOf b, hmem⟩, ?_⟩
  show B.ψt (B.bZ (B.yOf b)) = y
  rw [B.bZ_of _ b (B.bOf_yOf b hb), hψ]

theorem relIndex_KJ :
    (B.KJ Finset.univ).toAddSubgroup.relIndex (B.PJ Finset.univ).toAddSubgroup = (p ^ s) ^ v := by
  rw [AddSubgroup.relIndex, ← B.ker_Ψq, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ B.Ψq_surj, AddSubgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin v), Fintype.card_fin, Nat.card_zmod]

end BD
end SPXBAux
end SpherePack
