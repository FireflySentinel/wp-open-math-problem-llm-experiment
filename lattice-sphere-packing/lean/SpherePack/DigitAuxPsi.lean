import SpherePack.DigitAuxIdeal

/-!
# ψ on 𝔧, the identification with integer functions, J and the index bound
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section
namespace SpherePack
namespace DigitAux

variable {p k : ℕ} [hp : Fact p.Prime] [hk1 : Fact (1 < p ^ k)]

lemma phi_fsum {ι : Type*} (t : Finset ι) (f : ι → GA p k) (v : ℕ) :
    phi p k v (∑ i ∈ t, f i) = ∑ i ∈ t, phi p k v (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [phi_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, phi_add, ih]

lemma coordR_zero (i : Fin k) : coordR p k 0 i = 0 := by simp [coordR]

lemma coordR_fsum {ι : Type*} (t : Finset ι) (z : ι → Rg p k) (i : Fin k) :
    coordR p k (∑ j ∈ t, z j) i = ∑ j ∈ t, coordR p k (z j) i := by
  unfold coordR; rw [map_sum, Finsupp.finset_sum_apply]

/-! ## ψ on 𝔧 -/

lemma Nj_dvd {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv1 : v ∈ U) (x : GA p k)
    (hx : x ∈ Nj p k s Z U) : (p : Rg p k) ^ eU p k Z v ∣ phi p k v x := by
  have hvI := H.hU hv1
  induction hx using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (hg | hg) | hg
    · exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ s))
        (N0_dvd H v hv1 g (Submodule.subset_span (Or.inl hg)))
    · exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ s))
        (N0_dvd H v hv1 g (Submodule.subset_span (Or.inr hg)))
    · obtain ⟨u, hu, rfl⟩ := hg
      rw [phi_smul]
      by_cases h : u = v
      · subst h; rw [phi_E_self, mul_one]
      · rw [phi_E_ne u v (H.hU hu) hvI h, mul_zero]; exact dvd_zero _
  | zero => rw [phi_zero]; exact dvd_zero _
  | add x y _ _ hx hy => rw [phi_add]; exact dvd_add hx hy
  | smul r x _ hx => rw [phi_smul]; exact Dvd.dvd.mul_left hx r

lemma psiV_zero (Z s v : ℕ) : psiV p k Z s v 0 = 0 := by
  funext i
  simp only [psiV, Dv, phi_zero, coordR_zero, ZMod.val_zero, Nat.zero_div, Nat.cast_zero, Pi.zero_apply]

lemma psiV_add {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv : v ∈ U) (x y : GA p k)
    (hx : x ∈ Nj p k s Z U) (hy : y ∈ Nj p k s Z U) :
    psiV p k Z s v (x + y) = psiV p k Z s v x + psiV p k Z s v y := by
  unfold psiV; rw [phi_add]
  exact Dv_add _ _ (H.hk v hv) _ _ (Nj_dvd H v hv x hx) (Nj_dvd H v hv y hy)

lemma psiV_N0 {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv : v ∈ U) (x : GA p k)
    (hx : x ∈ N0 p k s Z U) : psiV p k Z s v x = 0 :=
  Dv_zero_of_dvd _ _ (H.hk v hv) _ (N0_dvd H v hv x hx)

lemma dl_mul_decomp {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (a : Fq p k)
    (x : GA p k) (hx : x ∈ Nj p k s Z U) : ∃ n ∈ N0 p k s Z U, dl a * x = x + n := by
  have haug : aug (dl a - dl 0 : GA p k) = 0 := by
    have h1 := aug_dl (p := p) (k := k) a
    have h2 := aug_dl (p := p) (k := k) 0
    unfold aug at h1 h2 ⊢
    simp only [cf_sub, Finset.sum_sub_distrib]
    rw [h1, h2, sub_self]
  have hexp := expand (dl a - dl 0 : GA p k) haug
  have e : dl a = 1 + ∑ v ∈ Icc 1 (p ^ k - 1), phi p k v (dl a - dl 0) • E p k v := by
    rw [hexp, one_eq_dl0]; ring
  refine ⟨∑ v ∈ Icc 1 (p ^ k - 1), phi p k v (dl a - dl 0) • (E p k v * x), ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun v hv => Submodule.smul_mem _ _ (E_mul_mem H v hv x hx))
  · calc dl a * x = (1 + ∑ v ∈ Icc 1 (p ^ k - 1), phi p k v (dl a - dl 0) • E p k v) * x :=
          congrArg (· * x) e
      _ = _ := by
          rw [add_mul, one_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl (fun v _ => smul_mul_assoc _ _ _)

lemma psiV_dl {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv : v ∈ U) (a : Fq p k)
    (x : GA p k) (hx : x ∈ Nj p k s Z U) : psiV p k Z s v (dl a * x) = psiV p k Z s v x := by
  obtain ⟨n, hn, he⟩ := dl_mul_decomp H a x hx
  rw [he, psiV_add H v hv x n hx (N0_le _ _ _ hn), psiV_N0 H v hv n hn, add_zero]

lemma psiV_sig_zero {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (v : ℕ) (hv : v ∈ U)
    (c : (Fq p k)ˣ) (x : GA p k) (hx : x ∈ Nj p k s Z U) (h0 : psiV p k Z s v x = 0) :
    psiV p k Z s v (sig c x) = 0 := by
  unfold psiV at h0 ⊢
  have h1 := (Dv_eq_zero_iff _ _ (H.hk v hv) _ (Nj_dvd H v hv x hx)).1 h0
  rw [phi_sig]
  exact (Dv_eq_zero_iff _ _ (H.hk v hv) _ (Dvd.dvd.mul_left (Nj_dvd H v hv x hx) _)).2
    (Dvd.dvd.mul_left h1 _)

lemma aug_smul_E (r : Rg p k) (u : ℕ) : aug (r • E p k u) = 0 := by
  have := aug_E (p := p) (k := k) u
  unfold aug at this ⊢
  simp only [cf_smul]; rw [← Finset.mul_sum, this, mul_zero]

lemma psi_surj {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) {m : ℕ} (idx : Fin m → ℕ)
    (hidx : ∀ g, idx g ∈ U) (hinj : Function.Injective idx) (y : Fin m → Fin k → ZMod (p ^ s)) :
    ∃ x ∈ Nj p k s Z U, aug x = 0 ∧ ∀ g, psiV p k Z s (idx g) x = y g := by
  have hsk : ∀ g, s ≤ k := fun g => le_trans (Nat.le_add_left s _) (H.hk (idx g) (hidx g))
  choose r hr using fun g => rhoS_surj (p := p) (k := k) s (hsk g) (y g)
  refine ⟨∑ g, ((p : Rg p k) ^ eU p k Z (idx g) * r g) • E p k (idx g), ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ (fun g _ => ?_)
    rw [mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨idx g, hidx g, rfl⟩))
  · unfold aug
    simp only [cf_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun g _ => ?_)
    have := aug_smul_E (p := p) (k := k) ((p : Rg p k) ^ eU p k Z (idx g) * r g) (idx g)
    unfold aug at this; exact this
  · intro g
    unfold psiV
    rw [phi_fsum, Finset.sum_eq_single g]
    · rw [phi_smul, phi_E_self, mul_one]
      rw [Dv_pow_mul (eU p k Z (idx g)) s (H.hk (idx g) (hidx g)), hr]
    · intro g' _ hg'
      rw [phi_smul, phi_E_ne _ _ (H.hU (hidx g')) (H.hU (hidx g)) (fun h => hg' (hinj h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ g) h

/-! ## the identification Θ -/

variable (p k) in
def Th (f : Fin k → Fq p k → ℤ) : GA p k :=
  ∑ x : Fq p k, (∑ i, ((f i x : ℤ) : Rg p k) * bR p k i) • dl x

lemma cf_dl_smul (r : Rg p k) (x b : Fq p k) : cf (r • dl x) b = if x = b then r else 0 := by
  unfold dl; rw [cf_smul, cf_single]; split_ifs <;> simp

lemma cf_Th (f : Fin k → Fq p k → ℤ) (b : Fq p k) :
    cf (Th p k f) b = ∑ i, ((f i b : ℤ) : Rg p k) * bR p k i := by
  unfold Th; rw [cf_sum]; simp only [cf_dl_smul]; simp

lemma Th_add (f g : Fin k → Fq p k → ℤ) : Th p k (f + g) = Th p k f + Th p k g := by
  apply ext_cf; intro b
  rw [cf_add, cf_Th, cf_Th, cf_Th, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]; push_cast; ring

lemma Th_zero : Th p k 0 = 0 := by
  apply ext_cf; intro b
  rw [cf_Th]; simp

variable (p k) in
def ThH : (Fin k → Fq p k → ℤ) →+ GA p k where
  toFun := Th p k
  map_zero' := Th_zero
  map_add' := Th_add

lemma Th_zsmul (n : ℤ) (f : Fin k → Fq p k → ℤ) : Th p k (n • f) = (n : Rg p k) • Th p k f := by
  apply ext_cf; intro b
  rw [cf_smul, cf_Th, cf_Th, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma Th_pk (f : Fin k → Fq p k → ℤ) : Th p k ((p ^ k : ℤ) • f) = 0 := by
  rw [Th_zsmul]
  have : ((p ^ k : ℤ) : Rg p k) = 0 := by push_cast; exact p_pow_eq_zero (p := p) (k := k)
  rw [this, zero_smul]

lemma aug_Th (f : Fin k → Fq p k → ℤ) :
    aug (Th p k f) = ∑ i, ((∑ x, f i x : ℤ) : Rg p k) * bR p k i := by
  unfold aug; simp only [cf_Th]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast; rw [Finset.sum_mul]

lemma aug_Th_zero (f : Fin k → Fq p k → ℤ) (hf : ∀ i, ∑ x, f i x = 0) : aug (Th p k f) = 0 := by
  rw [aug_Th]; simp [hf]

lemma cf_dl_mul (a : Fq p k) (y : GA p k) (c : Fq p k) : cf (dl a * y) c = cf y (c - a) := by
  rw [cf_mul]; simp only [dl, cf_single, ite_mul, one_mul, zero_mul]; simp

lemma Th_transl (a : Fq p k) (f : Fin k → Fq p k → ℤ) :
    Th p k (fun i x => f i (x - a)) = dl a * Th p k f := by
  apply ext_cf; intro c
  rw [cf_dl_mul, cf_Th, cf_Th]

lemma Th_mulPerm (c : (Fq p k)ˣ) (f : Fin k → Fq p k → ℤ) :
    Th p k (fun i x => f i ((c⁻¹ : (Fq p k)ˣ) * x)) = sig c (Th p k f) := by
  apply ext_cf; intro b
  rw [cf_sig, cf_Th, cf_Th]

/-- integer coordinates -/
def cR (y : Rg p k) (i : Fin k) : ℤ := ((coordR p k y i).val : ℤ)

lemma cast_cR (y : Rg p k) (i : Fin k) :
    ((cR y i : ℤ) : Rg p k) = algebraMap (ZMod (p ^ k)) (Rg p k) (coordR p k y i) := by
  unfold cR
  rw [Int.cast_natCast, ← map_natCast (algebraMap (ZMod (p ^ k)) (Rg p k)), ZMod.natCast_zmod_val]

lemma sum_cR (y : Rg p k) : ∑ i, ((cR y i : ℤ) : Rg p k) * bR p k i = y := by
  simp only [cast_cR, ← Algebra.smul_def]
  exact (bR p k).sum_repr y

lemma Th_surj (g : GA p k) (hg : aug g = 0) :
    ∃ f : Fin k → Fq p k → ℤ, (∀ i, ∑ x, f i x = 0) ∧ Th p k f = g := by
  have hS : ∀ i, ((∑ y, cR (cf g y) i : ℤ) : Rg p k) = 0 := by
    intro i
    rw [Int.cast_sum]
    simp only [cast_cR]
    rw [← map_sum, ← coordR_fsum]
    have : (∑ y, cf g y) = 0 := hg
    rw [this, coordR_zero, map_zero]
  refine ⟨fun i x => cR (cf g x) i - (if x = 0 then ∑ y, cR (cf g y) i else 0), ?_, ?_⟩
  · intro i
    rw [Finset.sum_sub_distrib]
    simp
  · apply ext_cf; intro b
    rw [cf_Th]
    have e : ∀ i, (((cR (cf g b) i - (if b = 0 then ∑ y, cR (cf g y) i else 0) : ℤ)) : Rg p k) =
        ((cR (cf g b) i : ℤ) : Rg p k) := by
      intro i
      split_ifs with hb
      · subst hb; rw [Int.cast_sub, hS, sub_zero]
      · simp
    simp only [e]
    exact sum_cR _

/-! ## the index bound -/

lemma index_bound {s Z : ℕ} {U : Finset ℕ} (B : AddSubgroup (Fin k → Fq p k → ℤ))
    (hB : ∀ f, f ∈ B ↔ ∀ i, ∑ x, f i x = 0) :
    (B ⊓ (Nj p k s Z U).toAddSubgroup.comap (ThH p k)).relIndex B ≤
      p ^ (k * ∑ v ∈ Icc 1 (p ^ k - 1), min (hv p k s Z v) k) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let M := (v : Icc 1 (p ^ k - 1)) → Fin k → ZMod (p ^ min (hv p k s Z v) k)
  let Φ : (Fin k → Fq p k → ℤ) →+ M :=
    { toFun := fun f v i => ZMod.castHom (pow_dvd_pow p (min_le_right _ _))
        (ZMod (p ^ min (hv p k s Z v) k)) (coordR p k (phi p k v (Th p k f)) i)
      map_zero' := by funext v i; simp only [Th_zero, phi_zero, coordR_zero, map_zero]; rfl
      map_add' := fun f g => by
        funext v i; simp only [Th_add, phi_add, coordR_add, map_add]; rfl }
  have hker : Φ.ker ⊓ B ≤ B ⊓ (Nj p k s Z U).toAddSubgroup.comap (ThH p k) := by
    rintro f ⟨hf1, hf2⟩
    refine ⟨hf2, ?_⟩
    show Th p k f ∈ Nj p k s Z U
    have haug := aug_Th_zero f ((hB f).1 hf2)
    rw [← expand (Th p k f) haug]
    refine Submodule.sum_mem _ (fun v hvI => ?_)
    have hf1' : Φ f = 0 := hf1
    have h0 : ∀ i, ZMod.castHom (pow_dvd_pow p (min_le_right _ _)) (ZMod (p ^ min (hv p k s Z v) k))
        (coordR p k (phi p k v (Th p k f)) i) = 0 := fun i => congrFun (congrFun hf1' ⟨v, hvI⟩) i
    have hdvd : (p : Rg p k) ^ min (hv p k s Z v) k ∣ phi p k v (Th p k f) := by
      rw [dvd_iff_coord]
      intro i
      have := h0 i
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at this
      exact (zmod_dvd_iff _ (min_le_right _ _) _).2 this
    have hdvd2 : (p : Rg p k) ^ hv p k s Z v ∣ phi p k v (Th p k f) := by
      rcases le_total (hv p k s Z v) k with hle | hle
      · rwa [min_eq_left hle] at hdvd
      · rw [min_eq_right hle, p_pow_eq_zero (p := p) (k := k), zero_dvd_iff] at hdvd
        rw [hdvd]; exact dvd_zero _
    obtain ⟨r, hr⟩ := hdvd2
    rw [hr, mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨v, hvI, rfl⟩)))
  have hrel : (Φ.ker).relIndex B = Nat.card (Φ.comp B.subtype).range := by
    rw [AddSubgroup.relIndex, ← AddSubgroup.index_ker]; rfl
  haveI : Finite (Φ.comp B.subtype).range := Finite.of_injective _ Subtype.val_injective
  have hpos : (Φ.ker).relIndex B ≠ 0 := by rw [hrel]; exact Nat.card_pos.ne'
  have hcard : Nat.card M = p ^ (k * ∑ v ∈ Icc 1 (p ^ k - 1), min (hv p k s Z v) k) := by
    simp only [M]
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.prod_coe_sort (Icc 1 (p ^ k - 1)) (fun v => (p ^ min (hv p k s Z v) k) ^ k)]
    simp only [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => mul_comm _ _)
  calc (B ⊓ (Nj p k s Z U).toAddSubgroup.comap (ThH p k)).relIndex B
      ≤ (Φ.ker ⊓ B).relIndex B :=
        AddSubgroup.relIndex_le_of_le_left hker (by rw [AddSubgroup.inf_relIndex_right]; exact hpos)
    _ = (Φ.ker).relIndex B := AddSubgroup.inf_relIndex_right _ _
    _ = Nat.card (Φ.comp B.subtype).range := hrel
    _ ≤ Nat.card M := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = _ := hcard

/-! ## the construction -/

theorem construct {s Z : ℕ} {U : Finset ℕ} (H : IHyp p k s Z U) (B : AddSubgroup (Fin k → Fq p k → ℤ))
    (hB : ∀ f, f ∈ B ↔ ∀ i, ∑ x, f i x = 0) :
    ∃ (J : AddSubgroup (Fin k → Fq p k → ℤ))
      (ψ : (Fin k → Fq p k → ℤ) → (Fin U.card → Fin k → ZMod (p ^ s))),
      J ≤ B ∧ (∀ f ∈ B, (p ^ k : ℤ) • f ∈ J) ∧ (∀ f ∈ B, ψ ((p ^ k : ℤ) • f) = 0) ∧
      J.relIndex B ≤ p ^ (k * ∑ v ∈ Icc 1 (p ^ k - 1), min (hv p k s Z v) k) ∧
      (∀ f ∈ J, ∀ g ∈ J, ψ (f + g) = ψ f + ψ g) ∧
      (∀ y, ∃ f ∈ J, ψ f = y) ∧
      (∀ a f, f ∈ J → (fun i x => f i (x - a)) ∈ J ∧ ψ (fun i x => f i (x - a)) = ψ f) ∧
      (∀ (c : (Fq p k)ˣ) f, f ∈ J → (fun i x => f i ((c⁻¹ : (Fq p k)ˣ) * x)) ∈ J) ∧
      (∀ (G : Finset (Fin U.card)) (c : (Fq p k)ˣ) f, f ∈ J → (∀ g ∈ G, ψ f g = 0) →
        ∀ g ∈ G, ψ (fun i x => f i ((c⁻¹ : (Fq p k)ˣ) * x)) g = 0) := by
  let idx : Fin U.card → ℕ := fun g => (U.equivFin.symm g : ℕ)
  have hidx : ∀ g, idx g ∈ U := fun g => (U.equivFin.symm g).2
  have hinj : Function.Injective idx := Subtype.val_injective.comp U.equivFin.symm.injective
  have hmemJ : ∀ f, f ∈ B ⊓ (Nj p k s Z U).toAddSubgroup.comap (ThH p k) ↔
      f ∈ B ∧ Th p k f ∈ Nj p k s Z U := fun f => Iff.rfl
  refine ⟨B ⊓ (Nj p k s Z U).toAddSubgroup.comap (ThH p k),
    fun f g => psiV p k Z s (idx g) (Th p k f), inf_le_left, ?_, ?_, index_bound B hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [hmemJ, Th_pk]
    exact ⟨B.zsmul_mem hf _, Submodule.zero_mem _⟩
  · intro f _
    funext g
    simp only [Th_pk, psiV_zero]; rfl
  · intro f hf g hg
    rw [hmemJ] at hf hg
    funext j
    simp only [Pi.add_apply]
    rw [Th_add, psiV_add H _ (hidx j) _ _ hf.2 hg.2]
  · intro y
    obtain ⟨x, hx, haug, hxy⟩ := psi_surj H idx hidx hinj y
    obtain ⟨f, hf, hfx⟩ := Th_surj x haug
    refine ⟨f, (hmemJ f).2 ⟨(hB f).2 hf, by rw [hfx]; exact hx⟩, ?_⟩
    funext g
    simp only [hfx, hxy]
  · intro a f hf
    rw [hmemJ] at hf
    have hT := Th_transl a f
    refine ⟨(hmemJ _).2 ⟨(hB _).2 (fun i => ?_), ?_⟩, ?_⟩
    · rw [← (hB f).1 hf.1 i]
      exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
    · rw [hT]; exact dl_mul_mem H a _ hf.2
    · funext g
      simp only [hT]
      exact psiV_dl H _ (hidx g) a _ hf.2
  · intro c f hf
    rw [hmemJ] at hf
    refine (hmemJ _).2 ⟨(hB _).2 (fun i => ?_), ?_⟩
    · rw [← (hB f).1 hf.1 i]
      exact Fintype.sum_equiv (Units.mulLeft c⁻¹) _ _ (fun _ => rfl)
    · rw [Th_mulPerm]; exact sig_mem c _ hf.2
  · intro G c f hf h0 g hg
    rw [hmemJ] at hf
    simp only [Th_mulPerm]
    exact psiV_sig_zero H _ (hidx g) c _ hf.2 (h0 g hg)

end DigitAux
end SpherePack
