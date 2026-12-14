import SpherePack.SPRegGram

/-!
# The geometry behind Lemma 1 of the proof

`u : ι → F` is a family of vectors of equal squared length `θ` in a Euclidean space `F`, and `γ` is
a lower bound for the Gram determinant of every subfamily that is a basis.

* `key_bound`: if `I` is a basis and `Y, J, K` (`|Y| = |J| = |K| = a ≥ 1`, `J, K ⊆ I` disjoint,
  `Y ∩ I = ∅`) are such that `I₀ ∪ Y ∪ K` and `I₀ ∪ Y ∪ J` (`I₀ = I \ (J ∪ K)`) are bases, then
  `γ ≤ θ^r e^{-a/4}` (`a ≤ 4D`).
-/

open Module Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace SpherePack
namespace SPRegGeom
open SPRegGram

set_option linter.unusedSectionVars false

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → F)

/-- the subfamily on `T` -/
def sub (T : Finset ι) : T → F := fun x => u x

/-- Gram determinant of the subfamily on `T` -/
def gd (T : Finset ι) : ℝ := (gram ℝ (sub u T)).det

/-- `T` indexes a basis -/
def IsB (T : Finset ι) : Prop := T.card = finrank ℝ F ∧ ⊤ ≤ Submodule.span ℝ (u '' ↑T)

lemma range_sub (T : Finset ι) : Set.range (sub u T) = u '' ↑T := by
  ext y
  simp [sub]

variable {u}

lemma IsB.li {T : Finset ι} (h : IsB u T) : LinearIndependent ℝ (sub u T) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [range_sub]; exact h.2)
    (by rw [Fintype.card_coe]; exact h.1)

lemma IsB.gd_pos {T : Finset ι} (h : IsB u T) : 0 < gd u T :=
  lt_of_le_of_ne (det_gram_nonneg _) (Ne.symm ((det_gram_ne_zero_iff_linearIndependent).2 h.li))

variable (u)

lemma gd_union {A B : Finset ι} (h : Disjoint A B) :
    gd u (A ∪ B) = (gram ℝ (Sum.elim (sub u A) (sub u B))).det := by
  rw [gd, ← det_gram_comp_equiv (sub u (A ∪ B)) (Equiv.Finset.union A B h)]
  congr 2
  funext k
  rcases k with x | x <;> rfl

lemma gd_le {θ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (T : Finset ι) : gd u T ≤ θ ^ T.card := by
  refine (SPRegGram.hadamard _).trans (le_of_eq ?_)
  simp [sub, hθ, Finset.prod_const, Fintype.card_coe]

lemma exists_expansion {T : Finset ι} (hT : ⊤ ≤ Submodule.span ℝ (u '' ↑T)) (y : F) :
    ∃ c : ι → ℝ, y = ∑ z ∈ T, c z • u z := by
  have hy : y ∈ Submodule.span ℝ (u '' ↑T) := hT trivial
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun ℝ).1 hy
  refine ⟨fun z => if h : z ∈ T then c ⟨z, h⟩ else 0, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun z _ => by simp

variable {u}

lemma isB_exchange {T : Finset ι} (hT : IsB u T) {x y : ι} (hx : x ∉ T) (hy : y ∈ T)
    (c : ι → ℝ) (hc : u x = ∑ z ∈ T, c z • u z) (hcy : c y ≠ 0) :
    IsB u (insert x (T.erase y)) := by
  refine ⟨?_, hT.2.trans (span_exchange u T hy c hc hcy)⟩
  rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hy, ← hT.1]
  have := Finset.card_pos.2 ⟨y, hy⟩
  omega

lemma IsB.mono_li {T T' : Finset ι} (h : IsB u T) (hT' : T' ⊆ T) :
    LinearIndependent ℝ (sub u T') := by
  have : sub u T' = sub u T ∘ (fun x : T' => (⟨x.1, hT' x.2⟩ : T)) := rfl
  rw [this]
  exact h.li.comp _ (fun a b hab => Subtype.ext (congrArg (Subtype.val : T → ι) hab))

/-! ### Orthonormal expansions -/

lemma orth_expand {κ : Type*} [Fintype κ] {f : κ → F} (hf : Orthonormal ℝ f) {y : F}
    (hy : y ∈ Submodule.span ℝ (Set.range f)) : y = ∑ i, ⟪f i, y⟫_ℝ • f i := by
  classical
  set P := ∑ i, ⟪f i, y⟫_ℝ • f i
  have hfi : ∀ i i', ⟪f i', f i⟫_ℝ = if i' = i then 1 else 0 := fun i i' =>
    (orthonormal_iff_ite.1 hf) i' i
  have horth : ∀ j, ⟪f j, y - P⟫_ℝ = 0 := by
    intro j
    simp only [P, inner_sub_right, inner_sum, real_inner_smul_right, hfi, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
  have hmem : y - P ∈ Submodule.span ℝ (Set.range f) :=
    Submodule.sub_mem _ hy (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hzero : ⟪y - P, y - P⟫_ℝ = 0 := by
    have hle : Submodule.span ℝ (Set.range f) ≤ (ℝ ∙ (y - P))ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact horth j
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hmem)
  rw [inner_self_eq_zero, sub_eq_zero] at hzero
  exact hzero

/-- change of basis to orthonormal families in two blocks -/
lemma det_gram_two_blocks {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (f : κ → F) (g : μ → F) (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (w : κ → F)
    (w' : μ → F) (hw : ∀ x, w x = ∑ i, ⟪f i, w x⟫_ℝ • f i)
    (hw' : ∀ x, w' x = ∑ i, ⟪g i, w' x⟫_ℝ • g i) :
    (gram ℝ (Sum.elim w w')).det =
      (gram ℝ w).det * (gram ℝ w').det * (gram ℝ (Sum.elim f g)).det := by
  let A : Matrix κ κ ℝ := Matrix.of fun i x => ⟪f i, w x⟫_ℝ
  let A' : Matrix μ μ ℝ := Matrix.of fun i x => ⟪g i, w' x⟫_ℝ
  have h1 : w = fun x => ∑ i, A i x • f i := funext hw
  have h2 : w' = fun x => ∑ i, A' i x • g i := funext hw'
  have hgw : (gram ℝ w).det = A.det ^ 2 := by
    rw [h1, gram_comb, (gram_eq_one_iff_orthonormal).2 hf, Matrix.mul_one, det_mul,
      det_transpose, sq]
  have hgw' : (gram ℝ w').det = A'.det ^ 2 := by
    rw [h2, gram_comb, (gram_eq_one_iff_orthonormal).2 hg, Matrix.mul_one, det_mul,
      det_transpose, sq]
  have hcomb : Sum.elim w w' = fun k => ∑ k', (fromBlocks A 0 0 A' : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ)
      k' k • Sum.elim f g k' := by
    funext k
    rcases k with x | x
    · simp only [Sum.elim_inl, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact hw x
    · simp only [Sum.elim_inr, Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
      exact hw' x
  rw [hcomb, gram_comb, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, hgw, hgw']
  ring

/-! ### The pair estimate -/

/-- the overlap `tr(P_f P_g)` of two orthonormal families -/
def tau {κ μ : Type*} [Fintype κ] [Fintype μ] (f : κ → F) (g : μ → F) : ℝ :=
  ∑ i, ∑ j, ⟪f i, g j⟫_ℝ ^ 2

lemma pair_bound {θ γ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hθ0 : 0 ≤ θ)
    (hγ : ∀ T, IsB u T → γ ≤ gd u T)
    (I0 G G' : Finset ι) (h0G : Disjoint I0 G) (h0G' : Disjoint I0 G') (hGG' : Disjoint G G')
    (hT : IsB u (I0 ∪ (G ∪ G')))
    (f : G → F) (g : G' → F) (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g)
    (hwf : ∀ x : G, resid (Submodule.span ℝ (u '' ↑I0)) (u x) =
      ∑ i, ⟪f i, resid (Submodule.span ℝ (u '' ↑I0)) (u x)⟫_ℝ • f i)
    (hwg : ∀ x : G', resid (Submodule.span ℝ (u '' ↑I0)) (u x) =
      ∑ i, ⟪g i, resid (Submodule.span ℝ (u '' ↑I0)) (u x)⟫_ℝ • g i) :
    γ ≤ θ ^ finrank ℝ F * Real.exp (-tau f g) := by
  set Z := Submodule.span ℝ (u '' ↑I0)
  let w : ι → F := fun x => resid Z (u x)
  have hdisj : Disjoint I0 (G ∪ G') := Finset.disjoint_union_right.2 ⟨h0G, h0G'⟩
  -- splitting off `I₀`
  have hsplit : gd u (I0 ∪ (G ∪ G')) =
      gd u I0 * (gram ℝ (fun k : ↥(G ∪ G') => w k)).det := by
    rw [gd_union u hdisj, gd]
    refine det_gram_sum_elim _ _ _ (fun k => ?_) (fun i k => ?_)
    · rw [range_sub]; exact sub_resid_mem Z (u k)
    · exact inner_resid Z (u k) _ (Submodule.subset_span ⟨i, i.2, rfl⟩)
  have hGG : (gram ℝ (fun k : ↥(G ∪ G') => w k)).det =
      (gram ℝ (Sum.elim (fun x : G => w x) (fun x : G' => w x))).det := by
    rw [← det_gram_comp_equiv (fun k : ↥(G ∪ G') => w k) (Equiv.Finset.union G G' hGG')]
    congr 2
    funext k
    rcases k with x | x <;> rfl
  have hblocks := det_gram_two_blocks f g hf hg (fun x : G => w x) (fun x : G' => w x) hwf hwg
  have hpair := det_gram_orthonormal_pair f g hf hg
  have hwθ : ∀ x, ‖w x‖ ^ 2 ≤ θ := fun x => (norm_resid_sq_le Z (u x)).trans (hθ x).le
  have hHw : ∀ (S : Finset ι), (gram ℝ (fun x : S => w x)).det ≤ θ ^ S.card := by
    intro S
    refine (SPRegGram.hadamard _).trans ?_
    calc ∏ x : S, ‖w x‖ ^ 2 ≤ ∏ _x : S, θ :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun x _ => hwθ x)
      _ = θ ^ S.card := by simp [Finset.prod_const, Fintype.card_coe]
  have hcard : I0.card + G.card + G'.card = finrank ℝ F := by
    rw [← hT.1, Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hGG']
    ring
  have hγT := hγ _ hT
  rw [hsplit, hGG, hblocks] at hγT
  have n1 := det_gram_nonneg (fun x : G => w x)
  have n2 := det_gram_nonneg (fun x : G' => w x)
  have n3 := det_gram_nonneg (Sum.elim f g)
  have n4 : 0 ≤ gd u I0 := det_gram_nonneg _
  have b1 := gd_le u hθ I0
  have b2 := hHw G
  have b3 := hHw G'
  have hexp : 0 ≤ Real.exp (-tau f g) := (Real.exp_pos _).le
  calc γ ≤ gd u I0 * ((gram ℝ fun x : G => w x).det * (gram ℝ fun x : G' => w x).det *
        (gram ℝ (Sum.elim f g)).det) := hγT
    _ ≤ θ ^ I0.card * (θ ^ G.card * θ ^ G'.card * Real.exp (-tau f g)) := by
        refine mul_le_mul b1 ?_ (by positivity) (pow_nonneg hθ0 _)
        refine mul_le_mul (mul_le_mul b2 b3 n2 (pow_nonneg hθ0 _)) hpair n3
          (mul_nonneg (pow_nonneg hθ0 _) (pow_nonneg hθ0 _))
    _ = θ ^ finrank ℝ F * Real.exp (-tau f g) := by
        rw [← hcard, pow_add, pow_add]
        ring

lemma gd_split (I0 S : Finset ι) (hdisj : Disjoint I0 S) :
    gd u (I0 ∪ S) =
      gd u I0 * (gram ℝ (fun k : S => resid (Submodule.span ℝ (u '' ↑I0)) (u k))).det := by
  rw [gd_union u hdisj, gd]
  refine det_gram_sum_elim _ _ _ (fun k => ?_) (fun i k => ?_)
  · rw [range_sub]; exact sub_resid_mem _ (u k)
  · exact inner_resid _ (u k) _ (Submodule.subset_span ⟨i, i.2, rfl⟩)

lemma li_resid_pair (I0 G G' : Finset ι) (h0G : Disjoint I0 G) (h0G' : Disjoint I0 G')
    (hT : IsB u (I0 ∪ (G ∪ G'))) :
    LinearIndependent ℝ (fun x : G => resid (Submodule.span ℝ (u '' ↑I0)) (u x)) ∧
      LinearIndependent ℝ (fun x : G' => resid (Submodule.span ℝ (u '' ↑I0)) (u x)) := by
  set Z := Submodule.span ℝ (u '' ↑I0)
  have hdisj : Disjoint I0 (G ∪ G') := Finset.disjoint_union_right.2 ⟨h0G, h0G'⟩
  have hpos := hT.gd_pos
  rw [gd_split (u := u) I0 (G ∪ G') hdisj] at hpos
  have hne : (gram ℝ (fun k : ↥(G ∪ G') => resid Z (u k))).det ≠ 0 := by
    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hli := (det_gram_ne_zero_iff_linearIndependent).1 hne
  refine ⟨?_, ?_⟩
  · have : (fun x : G => resid Z (u x)) = (fun k : ↥(G ∪ G') => resid Z (u k)) ∘
        (fun x : G => (⟨x.1, Finset.mem_union_left _ x.2⟩ : ↥(G ∪ G'))) := rfl
    rw [this]
    exact hli.comp _ (fun a b hab => Subtype.ext (congrArg (Subtype.val : ↥(G ∪ G') → ι) hab))
  · have : (fun x : G' => resid Z (u x)) = (fun k : ↥(G ∪ G') => resid Z (u k)) ∘
        (fun x : G' => (⟨x.1, Finset.mem_union_right _ x.2⟩ : ↥(G ∪ G'))) := rfl
    rw [this]
    exact hli.comp _ (fun a b hab => Subtype.ext (congrArg (Subtype.val : ↥(G ∪ G') → ι) hab))

lemma exists_onb_group (Z : Submodule ℝ F) (G : Finset ι)
    (hli : LinearIndependent ℝ (fun x : G => resid Z (u x))) :
    ∃ f : G → F, Orthonormal ℝ f ∧ (∀ i, f i ∈ Zᗮ) ∧
      ∀ x : G, resid Z (u x) = ∑ i, ⟪f i, resid Z (u x)⟫_ℝ • f i := by
  set U := Submodule.span ℝ (Set.range (fun x : G => resid Z (u x)))
  have hfin : finrank ℝ U = Fintype.card G := finrank_span_eq_card hli
  let b : OrthonormalBasis G ℝ U :=
    (stdOrthonormalBasis ℝ U).reindex (Fintype.equivFinOfCardEq hfin.symm).symm
  refine ⟨fun i => (b i : F), ?_, ?_, ?_⟩
  · have := b.orthonormal
    classical
    rw [orthonormal_iff_ite] at this ⊢
    intro i j
    rw [← this i j]
    rfl
  · intro i
    have hU : U ≤ Zᗮ := Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact resid_mem_orth Z (u x))
    exact hU (b i).2
  · intro x
    have h := b.sum_repr' ⟨resid Z (u x), Submodule.subset_span ⟨x, rfl⟩⟩
    have h2 := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h2
    exact h2.symm

lemma tau_self {κ : Type*} [Fintype κ] {f : κ → F} (hf : Orthonormal ℝ f) :
    tau f f = Fintype.card κ := by
  classical
  have hfi : ∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0 := fun i j =>
    (orthonormal_iff_ite.1 hf) i j
  simp only [tau, hfi, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

lemma tau_comm {κ μ : Type*} [Fintype κ] [Fintype μ] (f : κ → F) (g : μ → F) :
    tau g f = tau f g := by
  simp only [tau]
  rw [Finset.sum_comm]
  simp only [real_inner_comm]

/-- `a ≤ 4D` -/
theorem key_bound {θ γ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hγ : ∀ T, IsB u T → γ ≤ gd u T)
    (I Y J K : Finset ι) (a : ℕ) (ha : 1 ≤ a) (hJ : J ⊆ I) (hK : K ⊆ I) (hJK : Disjoint J K)
    (hYI : Disjoint Y I) (hYc : Y.card = a) (hJc : J.card = a) (hKc : K.card = a)
    (hI : IsB u I) (h2 : IsB u (I \ (J ∪ K) ∪ (Y ∪ K))) (h3 : IsB u (I \ (J ∪ K) ∪ (Y ∪ J))) :
    γ ≤ θ ^ finrank ℝ F * Real.exp (-(a : ℝ) / 4) := by
  set I0 := I \ (J ∪ K) with hI0
  set Z := Submodule.span ℝ (u '' ↑I0)
  have hI0J : Disjoint I0 J :=
    Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint
  have hI0K : Disjoint I0 K :=
    Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint
  have hI0Y : Disjoint I0 Y := (hYI.mono_right Finset.sdiff_subset).symm
  have hYJ : Disjoint Y J := hYI.mono_right hJ
  have hYK : Disjoint Y K := hYI.mono_right hK
  have hIeq : I0 ∪ (J ∪ K) = I := Finset.sdiff_union_of_subset (Finset.union_subset hJ hK)
  have h1 : IsB u (I0 ∪ (J ∪ K)) := by rw [hIeq]; exact hI
  obtain ⟨x0, hx0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  have hθ0 : 0 ≤ θ := by rw [← hθ x0]; positivity
  -- orthonormal bases of the residual groups
  obtain ⟨liJ, liK⟩ := li_resid_pair I0 J K hI0J hI0K h1
  obtain ⟨liY, -⟩ := li_resid_pair I0 Y K hI0Y hI0K h2
  obtain ⟨fY, oY, mY, eY⟩ := exists_onb_group Z Y liY
  obtain ⟨fJ, oJ, mJ, eJ⟩ := exists_onb_group Z J liJ
  obtain ⟨fK, oK, mK, eK⟩ := exists_onb_group Z K liK
  -- the three pair bounds
  have p1 := pair_bound hθ hθ0 hγ I0 J K hI0J hI0K hJK h1 fJ fK oJ oK eJ eK
  have p2 := pair_bound hθ hθ0 hγ I0 Y K hI0Y hI0K hYK h2 fY fK oY oK eY eK
  have p3 := pair_bound hθ hθ0 hγ I0 Y J hI0Y hI0J hYJ h3 fY fJ oY oJ eY eJ
  -- the frame potential in `Zᗮ`
  have hfinZ : finrank ℝ Z = I0.card := by
    have := finrank_span_eq_card (hI.mono_li (Finset.sdiff_subset : I0 ⊆ I))
    rw [range_sub, Fintype.card_coe] at this
    exact this
  have hcardI : I.card = I0.card + 2 * a := by
    rw [← hIeq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hI0J, hI0K⟩),
      Finset.card_union_of_disjoint hJK, hJc, hKc]
    ring
  have hfinZo : finrank ℝ Zᗮ = 2 * a := by
    have := Submodule.finrank_add_finrank_orthogonal Z
    rw [hfinZ, ← hI.1, hcardI] at this
    omega
  let g : Y ⊕ (J ⊕ K) → F := Sum.elim fY (Sum.elim fJ fK)
  have hg : ∀ s, g s ∈ Zᗮ := by
    rintro (i | i | i)
    · exact mY i
    · exact mJ i
    · exact mK i
  have hfp := frame_potential Zᗮ g hg
  have hnorm : ∑ s, ‖g s‖ ^ 2 = 3 * a := by
    simp only [g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, oY.1, oJ.1, oK.1, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, hYc, hJc, hKc, nsmul_eq_mul, mul_one]
    ring
  have hpot : ∑ s, ∑ t, ⟪g s, g t⟫_ℝ ^ 2 =
      3 * a + 2 * (tau fJ fK + tau fY fK + tau fY fJ) := by
    simp only [g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    have tY := tau_self oY
    have tJ := tau_self oJ
    have tK := tau_self oK
    have cYJ := tau_comm fY fJ
    have cYK := tau_comm fY fK
    have cJK := tau_comm fJ fK
    simp only [tau, Fintype.card_coe, hYc, hJc, hKc] at tY tJ tK cYJ cYK cJK ⊢
    linarith
  rw [hnorm, hpot, hfinZo] at hfp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hsum : 3 * (a : ℝ) / 4 ≤ tau fJ fK + tau fY fK + tau fY fJ := by
    push_cast at hfp
    nlinarith
  have hθr : 0 ≤ θ ^ finrank ℝ F := pow_nonneg hθ0 _
  have mono : ∀ t : ℝ, (a : ℝ) / 4 ≤ t →
      θ ^ finrank ℝ F * Real.exp (-t) ≤ θ ^ finrank ℝ F * Real.exp (-(a : ℝ) / 4) := by
    intro t ht
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hθr
    linarith
  by_cases c1 : (a : ℝ) / 4 ≤ tau fJ fK
  · exact p1.trans (mono _ c1)
  by_cases c2 : (a : ℝ) / 4 ≤ tau fY fK
  · exact p2.trans (mono _ c2)
  have c3 : (a : ℝ) / 4 ≤ tau fY fJ := by linarith
  exact p3.trans (mono _ c3)

/-! ### Lemma 1 (abstract form) -/

lemma resid_add' (M : Submodule ℝ F) (y z : F) : resid M (y + z) = resid M y + resid M z := by
  simp only [resid, map_add]; abel

lemma resid_smul' (M : Submodule ℝ F) (c : ℝ) (y : F) : resid M (c • y) = c • resid M y := by
  simp only [resid, map_smul, smul_sub]

lemma resid_of_mem (M : Submodule ℝ F) {y : F} (hy : y ∈ M) : resid M y = 0 := by
  simp only [resid, (Submodule.starProjection_eq_self_iff).2 hy, sub_self]

variable (u) in
/-- a spanning family contains a basis -/
lemma exists_isB (hsp : ⊤ ≤ Submodule.span ℝ (Set.range u)) : ∃ I : Finset ι, IsB u I := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ u
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let I : Finset ι := Finset.univ.image a
  have himg : u '' ↑I = Set.range (u ∘ a) := by
    ext y; simp [I]
  refine ⟨I, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    have : Submodule.span ℝ (Set.range (u ∘ a)) = ⊤ := by rw [hspan]; exact eq_top_iff.2 hsp
    rw [← finrank_span_eq_card hli, this, finrank_top]
  · rw [himg, hspan]; exact hsp

lemma span_of_frame (hframe : ∀ w : F, ∑ x, ⟪u x, w⟫_ℝ ^ 2 = ‖w‖ ^ 2) :
    ⊤ ≤ Submodule.span ℝ (Set.range u) := by
  have : (Submodule.span ℝ (Set.range u))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have h0 : ∀ x, ⟪u x, w⟫_ℝ = 0 := fun x =>
      (Submodule.mem_orthogonal _ w).1 hw (u x) (Submodule.subset_span ⟨x, rfl⟩)
    have := hframe w
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm)
  rw [Submodule.orthogonal_eq_bot_iff] at this
  rw [this]

/-- Lemma 1, first part (abstract): unless some vector pairs to `1` with all `u x`, `D ≥ 1/4` -/
theorem lemma1a_core {θ γ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hθpos : 0 < θ)
    (hγ : ∀ T, IsB u T → γ ≤ gd u T) (hsp : ⊤ ≤ Submodule.span ℝ (Set.range u))
    (hneg : ∀ x y, ⟪u x, u y⟫_ℝ ≠ -θ) (hno : ¬ ∃ w : F, ∀ x, ⟪u x, w⟫_ℝ = 1) :
    γ ≤ θ ^ finrank ℝ F * Real.exp (-1 / 4) := by
  obtain ⟨I, hI⟩ := exists_isB u hsp
  by_cases h : ∃ x, x ∉ I ∧ ∃ c : ι → ℝ, u x = ∑ z ∈ I, c z • u z ∧
      ∃ y1 ∈ I, ∃ y2 ∈ I, y1 ≠ y2 ∧ c y1 ≠ 0 ∧ c y2 ≠ 0
  · obtain ⟨x, hxI, c, hc, y1, hy1, y2, hy2, hne, hc1, hc2⟩ := h
    have h2 : IsB u (I \ ({y1} ∪ {y2}) ∪ ({x} ∪ {y2})) := by
      have hex := isB_exchange hI hxI hy1 c hc hc1
      convert hex using 1
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro (⟨hz, hz'⟩ | hz | hz)
        · exact Or.inr ⟨fun h => hz' (Or.inl h), hz⟩
        · exact Or.inl hz
        · subst hz; exact Or.inr ⟨fun h => hne h.symm, hy2⟩
      · rintro (hz | ⟨hz1, hz⟩)
        · exact Or.inr (Or.inl hz)
        · by_cases hz2 : z = y2
          · exact Or.inr (Or.inr hz2)
          · exact Or.inl ⟨hz, fun h => h.elim hz1 hz2⟩
    have h3 : IsB u (I \ ({y1} ∪ {y2}) ∪ ({x} ∪ {y1})) := by
      have hex := isB_exchange hI hxI hy2 c hc hc2
      convert hex using 1
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro (⟨hz, hz'⟩ | hz | hz)
        · exact Or.inr ⟨fun h => hz' (Or.inr h), hz⟩
        · exact Or.inl hz
        · subst hz; exact Or.inr ⟨hne, hy1⟩
      · rintro (hz | ⟨hz2, hz⟩)
        · exact Or.inr (Or.inl hz)
        · by_cases hz1 : z = y1
          · exact Or.inr (Or.inr hz1)
          · exact Or.inl ⟨hz, fun h => h.elim hz1 hz2⟩
    have key := key_bound hθ hγ I {x} {y1} {y2} 1 le_rfl
      (Finset.singleton_subset_iff.2 hy1) (Finset.singleton_subset_iff.2 hy2)
      (Finset.disjoint_singleton.2 hne) (Finset.disjoint_singleton_left.2 hxI)
      (Finset.card_singleton _) (Finset.card_singleton _) (Finset.card_singleton _) hI h2 h3
    convert key using 3
    push_cast
    ring
  · push Not at h
    exfalso
    apply hno
    -- a vector pairing to `1` with the basis
    let φ : F →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun w y => ⟪u y, w⟫_ℝ
        map_add' := fun w w' => by funext y; simp [inner_add_right]
        map_smul' := fun c w => by funext y; simp [real_inner_smul_right] }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      rw [LinearMap.mem_ker] at hw
      rw [Submodule.mem_bot]
      have hle : Submodule.span ℝ (u '' ↑I) ≤ (ℝ ∙ w)ᗮ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact congrFun hw ⟨y, hy⟩
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle (hI.2 (Submodule.mem_top (x := w))))
      exact inner_self_eq_zero.1 this
    have hsurj : Function.Surjective φ := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hI.1]
    obtain ⟨w, hw⟩ := hsurj (fun _ => 1)
    have hwI : ∀ y ∈ I, ⟪u y, w⟫_ℝ = 1 := fun y hy => congrFun hw ⟨y, hy⟩
    refine ⟨w, fun x => ?_⟩
    by_cases hxI : x ∈ I
    · exact hwI x hxI
    obtain ⟨c, hc⟩ := exists_expansion u hI.2 (u x)
    have hone := h x hxI c hc
    -- some coefficient is non-zero
    obtain ⟨y, hy, hcy⟩ : ∃ y ∈ I, c y ≠ 0 := by
      by_contra hall
      push Not at hall
      have : u x = 0 := by
        rw [hc]
        exact Finset.sum_eq_zero fun z hz => by rw [hall z hz, zero_smul]
      have := hθ x
      rw [‹u x = 0›, norm_zero] at this
      linarith [hθpos]
    have hux : u x = c y • u y := by
      rw [hc]
      refine Finset.sum_eq_single_of_mem y hy fun z hz hzy => ?_
      have := hone y hy z hz (fun h => hzy h.symm) hcy
      rw [this, zero_smul]
    have hc2 : c y ^ 2 = 1 := by
      have h1 := hθ x
      rw [hux, norm_smul, mul_pow, hθ y, Real.norm_eq_abs, sq_abs] at h1
      have : (c y ^ 2 - 1) * θ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hθpos.ne'
    have hc2' : c y * c y = 1 := by rw [← sq]; exact hc2
    rcases mul_self_eq_one_iff.1 hc2' with h1 | h1
    · rw [hux, h1, one_smul]; exact hwI y hy
    · exfalso
      apply hneg x y
      rw [hux, h1, neg_one_smul, inner_neg_left, real_inner_self_eq_norm_sq, hθ y]

/-- `∑_x ‖P_M u_x‖² = dim M` for a tight frame -/
lemma sum_proj_sq (hframe : ∀ w : F, ∑ x, ⟪u x, w⟫_ℝ ^ 2 = ‖w‖ ^ 2) (M : Submodule ℝ F) :
    ∑ x, ‖u x - resid M (u x)‖ ^ 2 = finrank ℝ M := by
  let e := stdOrthonormalBasis ℝ M
  have h1 : ∀ y : F, ‖y - resid M y‖ ^ 2 = ∑ k, ⟪(e k : F), y⟫_ℝ ^ 2 := by
    intro y
    have hm : y - resid M y ∈ M := sub_resid_mem M y
    have hP := e.sum_inner_mul_inner (⟨y - resid M y, hm⟩ : M) ⟨y - resid M y, hm⟩
    simp only [Submodule.coe_inner] at hP
    rw [← real_inner_self_eq_norm_sq, ← hP]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ⟪(e k : F), y - resid M y⟫_ℝ = ⟪(e k : F), y⟫_ℝ := by
      rw [inner_sub_right, inner_resid M y _ (e k).2, sub_zero]
    rw [real_inner_comm, this, sq]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k, ∑ x, ⟪(e k : F), u x⟫_ℝ ^ 2 = 1 := by
    intro k
    have := hframe (e k)
    simp only [real_inner_comm (e k : F)] at this ⊢
    rw [this, show ‖(e k : F)‖ = ‖e k‖ from rfl, e.orthonormal.1 k, one_pow]
  simp [h2]

/-- Lemma 1, second part (abstract): `D ≥ r/192` -/
theorem lemma1b_core {θ γ : ℝ} (hθ : ∀ x, ‖u x‖ ^ 2 = θ) (hθpos : 0 < θ)
    (hγ : ∀ T, IsB u T → γ ≤ gd u T) (hframe : ∀ w : F, ∑ x, ⟪u x, w⟫_ℝ ^ 2 = ‖w‖ ^ 2)
    (hcorr : ∀ x y, x ≠ y → |⟪u x, u y⟫_ℝ| ≤ θ / 2) (hn : 2 * finrank ℝ F ≤ Fintype.card ι)
    (hr : 1 ≤ finrank ℝ F) :
    γ ≤ θ ^ finrank ℝ F * Real.exp (-(finrank ℝ F : ℝ) / 192) := by
  classical
  set r := finrank ℝ F with hr_def
  set n := Fintype.card ι with hn_def
  have hsp := span_of_frame hframe
  obtain ⟨I, hI⟩ := exists_isB u hsp
  have hθn : θ * n = r := by
    have h0 := sum_proj_sq hframe ⊤
    simp only [resid_of_mem ⊤ Submodule.mem_top, sub_zero, hθ, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, finrank_top] at h0
    rw [← h0]
    ring
  let Feas : ℕ → Prop := fun a => ∃ Y J K : Finset ι, Y.card = a ∧ J.card = a ∧ K.card = a ∧
    J ⊆ I ∧ K ⊆ I ∧ Disjoint J K ∧ Disjoint Y I ∧
    IsB u (I \ (J ∪ K) ∪ (Y ∪ K)) ∧ IsB u (I \ (J ∪ K) ∪ (Y ∪ J))
  have hF0 : Feas 0 := ⟨∅, ∅, ∅, rfl, rfl, rfl, Finset.empty_subset _, Finset.empty_subset _,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, by simpa using hI,
    by simpa using hI⟩
  have hFle : ∀ a, Feas a → a ≤ r := by
    rintro a ⟨Y, J, K, -, hJc, -, hJ, -⟩
    rw [← hJc, hr_def, ← hI.1]
    exact Finset.card_le_card hJ
  set a := Nat.findGreatest Feas r with ha_def
  have hFa : Feas a := Nat.findGreatest_spec (Nat.zero_le r) hF0
  have hmax : ¬ Feas (a + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self a) (hFle _ h) h
  obtain ⟨Y, J, K, hYc, hJc, hKc, hJ, hK, hJK, hYI, h2, h3⟩ := hFa
  set I0 := I \ (J ∪ K) with hI0
  set M := Submodule.span ℝ (u '' ↑(Y ∪ J ∪ K)) with hM
  have hmemM : ∀ z ∈ Y ∪ J ∪ K, u z ∈ M := fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩
  have hYI' : ∀ z ∈ Y, z ∉ I := fun z hz hzI => Finset.disjoint_left.1 hYI hz hzI
  have hd0YK : Disjoint I0 (Y ∪ K) := by
    rw [Finset.disjoint_union_right]
    exact ⟨(hYI.mono_right Finset.sdiff_subset).symm,
      Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint⟩
  have hd0YJ : Disjoint I0 (Y ∪ J) := by
    rw [Finset.disjoint_union_right]
    exact ⟨(hYI.mono_right Finset.sdiff_subset).symm,
      Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint⟩
  -- the key consequence of maximality
  have claim : ∀ x, resid M (u x) = 0 ∨
      ∃ j ∈ I0, ∃ l : ℝ, resid M (u x) = l • resid M (u j) := by
    intro x
    by_cases hxM : x ∈ Y ∪ J ∪ K
    · exact Or.inl (resid_of_mem M (hmemM x hxM))
    by_cases hxI0 : x ∈ I0
    · exact Or.inr ⟨x, hxI0, 1, (one_smul _ _).symm⟩
    have hxY : x ∉ Y := fun h => hxM (by simp [h])
    have hxJ : x ∉ J := fun h => hxM (by simp [h])
    have hxK : x ∉ K := fun h => hxM (by simp [h])
    have hxI : x ∉ I := by
      intro hx
      apply hxI0
      rw [hI0, Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨hx, hxJ, hxK⟩
    obtain ⟨cJ, hcJ⟩ := exists_expansion u h2.2 (u x)
    obtain ⟨cK, hcK⟩ := exists_expansion u h3.2 (u x)
    by_cases hjk : ∃ j ∈ I0, ∃ k ∈ I0, j ≠ k ∧ cJ j ≠ 0 ∧ cK k ≠ 0
    · exfalso
      obtain ⟨j, hj, k, hk, hjk', hcj, hck⟩ := hjk
      apply hmax
      have hj' := hj
      have hk' := hk
      rw [hI0, Finset.mem_sdiff, Finset.mem_union, not_or] at hj' hk'
      obtain ⟨hjI, hjJ, hjK⟩ := hj'
      obtain ⟨hkI, hkJ, hkK⟩ := hk'
      refine ⟨insert x Y, insert j J, insert k K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxY, hYc]
      · rw [Finset.card_insert_of_notMem hjJ, hJc]
      · rw [Finset.card_insert_of_notMem hkK, hKc]
      · exact Finset.insert_subset hjI hJ
      · exact Finset.insert_subset hkI hK
      · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, hkJ, hJK⟩
        rw [Finset.mem_insert, not_or]
        exact ⟨hjk', hjK⟩
      · rw [Finset.disjoint_insert_left]
        exact ⟨hxI, hYI⟩
      · have hT2x : x ∉ I0 ∪ (Y ∪ K) := by simp [hxI0, hxY, hxK]
        have hjT2 : j ∈ I0 ∪ (Y ∪ K) := Finset.mem_union_left _ hj
        have hex := isB_exchange h2 hT2x hjT2 cJ hcJ hcj
        convert hex using 1
        ext z
        have hk1 : z = k → z ∈ I := fun h => h ▸ hkI
        have hk2 : z = k → z ∉ J := fun h => h ▸ hkJ
        have hk3 : z = k → z ∉ K := fun h => h ▸ hkK
        have hk4 : z = k → z ≠ j := fun h h' => hjk' (h' ▸ h)
        have hy1 : z ∈ Y → z ∉ I := hYI' z
        have hj1 : z = j → z ∈ I := fun h => h ▸ hjI
        have hj2 : z = j → z ∉ K := fun h => h ▸ hjK
        have hj3 : z = j → z ∉ J := fun h => h ▸ hjJ
        have hK1 : z ∈ K → z ∈ I := fun h => hK h
        simp only [hI0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        grind
      · have hT3x : x ∉ I0 ∪ (Y ∪ J) := by simp [hxI0, hxY, hxJ]
        have hkT3 : k ∈ I0 ∪ (Y ∪ J) := Finset.mem_union_left _ hk
        have hex := isB_exchange h3 hT3x hkT3 cK hcK hck
        convert hex using 1
        ext z
        have hj1 : z = j → z ∈ I := fun h => h ▸ hjI
        have hj2 : z = j → z ∉ J := fun h => h ▸ hjJ
        have hj3 : z = j → z ∉ K := fun h => h ▸ hjK
        have hj4 : z = j → z ≠ k := fun h h' => hjk' (h ▸ h')
        have hy1 : z ∈ Y → z ∉ I := hYI' z
        have hk1 : z = k → z ∈ I := fun h => h ▸ hkI
        have hk2 : z = k → z ∉ J := fun h => h ▸ hkJ
        have hk3 : z = k → z ∉ K := fun h => h ▸ hkK
        have hJ1 : z ∈ J → z ∈ I := fun h => hJ h
        simp only [hI0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        grind
    · push Not at hjk
      by_cases hall : ∀ j ∈ I0, cJ j = 0
      · left
        apply resid_of_mem
        rw [hcJ, Finset.sum_union hd0YK,
          Finset.sum_eq_zero (fun j hj => by rw [hall j hj, zero_smul]), zero_add]
        refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hmemM z ?_)
        rcases Finset.mem_union.1 hz with h | h <;> simp [h]
      · push Not at hall
        obtain ⟨j, hj, hcj⟩ := hall
        right
        refine ⟨j, hj, cK j, ?_⟩
        have hsum : u x = cK j • u j + ∑ z ∈ Y ∪ J, cK z • u z := by
          rw [hcK, Finset.sum_union hd0YJ]
          congr 1
          refine Finset.sum_eq_single_of_mem j hj fun k hk hkj => ?_
          rw [hjk j hj k hk (fun h => hkj h.symm) hcj, zero_smul]
        have hmem : ∑ z ∈ Y ∪ J, cK z • u z ∈ M := by
          refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hmemM z ?_)
          rcases Finset.mem_union.1 hz with h | h <;> simp [h]
        rw [hsum, resid_add', resid_smul', resid_of_mem M hmem, add_zero]
  -- counting
  have hfinM : (finrank ℝ M : ℝ) ≤ 3 * a := by
    have h1 : finrank ℝ M ≤ (Y ∪ J ∪ K).card := by
      have := finrank_span_finset_le_card (R := ℝ) ((Y ∪ J ∪ K).image u)
      rw [Finset.coe_image] at this
      exact this.trans Finset.card_image_le
    have h2 : (Y ∪ J ∪ K).card ≤ 3 * a := by
      calc (Y ∪ J ∪ K).card ≤ (Y ∪ J).card + K.card := Finset.card_union_le _ _
        _ ≤ Y.card + J.card + K.card := by
            have := Finset.card_union_le Y J
            omega
        _ = 3 * a := by omega
    exact_mod_cast h1.trans h2
  have hsumP := sum_proj_sq hframe M
  have hdec : ∀ x, ‖resid M (u x)‖ ^ 2 = θ - ‖u x - resid M (u x)‖ ^ 2 := by
    intro x
    have := norm_sq_eq_resid M (u x)
    rw [hθ x] at this
    linarith
  let good := Finset.univ.filter (fun x => ‖u x - resid M (u x)‖ ^ 2 ≤ θ / 8)
  let bad := Finset.univ.filter (fun x => ¬ ‖u x - resid M (u x)‖ ^ 2 ≤ θ / 8)
  have hcard : good.card + bad.card = n := Finset.card_filter_add_card_filter_not _
  have hbad : (bad.card : ℝ) * (θ / 8) ≤ 3 * a := by
    have h1 : (bad.card : ℝ) * (θ / 8) ≤ ∑ x ∈ bad, ‖u x - resid M (u x)‖ ^ 2 := by
      have := Finset.card_nsmul_le_sum bad (fun x => ‖u x - resid M (u x)‖ ^ 2) (θ / 8)
        (fun x hx => le_of_lt (not_le.1 (Finset.mem_filter.1 hx).2))
      simpa [nsmul_eq_mul] using this
    calc _ ≤ ∑ x ∈ bad, ‖u x - resid M (u x)‖ ^ 2 := h1
      _ ≤ ∑ x, ‖u x - resid M (u x)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
      _ = finrank ℝ M := hsumP
      _ ≤ 3 * a := hfinM
  have hex : ∀ x ∈ good, ∃ j, j ∈ I0 ∧ ∃ l : ℝ, resid M (u x) = l • resid M (u j) := by
    intro x hx
    rcases claim x with h | h
    · exfalso
      have h1 := hdec x
      have h0 : ‖resid M (u x)‖ = 0 := by rw [h, norm_zero]
      rw [h0] at h1
      have h2 : ‖u x - resid M (u x)‖ ^ 2 ≤ θ / 8 := (Finset.mem_filter.1 hx).2
      nlinarith
    · obtain ⟨j, hj, l, hl⟩ := h
      exact ⟨j, hj, l, hl⟩
  choose! jf hjI0 lf hlf using hex
  have hinj : Set.InjOn jf good := by
    intro x hx x' hx' hjj
    by_contra hne
    have hPx : ‖u x - resid M (u x)‖ ^ 2 ≤ θ / 8 := (Finset.mem_filter.1 hx).2
    have hPx' : ‖u x' - resid M (u x')‖ ^ 2 ≤ θ / 8 := (Finset.mem_filter.1 hx').2
    have e1 := hlf x hx
    have e2 := hlf x' hx'
    rw [← hjj] at e2
    have hsplit : ⟪u x, u x'⟫_ℝ = ⟪resid M (u x), resid M (u x')⟫_ℝ +
        ⟪u x - resid M (u x), u x' - resid M (u x')⟫_ℝ := by
      have o1 : ⟪resid M (u x), u x' - resid M (u x')⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact inner_resid M (u x) _ (sub_resid_mem M (u x'))
      have o2 : ⟪u x - resid M (u x), resid M (u x')⟫_ℝ = 0 :=
        inner_resid M (u x') _ (sub_resid_mem M (u x))
      have ex : u x = resid M (u x) + (u x - resid M (u x)) := by abel
      have ex' : u x' = resid M (u x') + (u x' - resid M (u x')) := by abel
      conv_lhs => rw [ex, ex']
      rw [inner_add_left, inner_add_right, inner_add_right, o1, o2]
      ring
    have hrr : |⟪resid M (u x), resid M (u x')⟫_ℝ| =
        ‖resid M (u x)‖ * ‖resid M (u x')‖ := by
      rw [e1, e2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg ‖resid M (u (jf x))‖)]
      ring
    have hpp := abs_real_inner_le_norm (u x - resid M (u x)) (u x' - resid M (u x'))
    have hA := hdec x
    have hB := hdec x'
    set a1 := ‖resid M (u x)‖
    set a2 := ‖resid M (u x')‖
    set q1 := ‖u x - resid M (u x)‖
    set q2 := ‖u x' - resid M (u x')‖
    have n1 : 0 ≤ a1 := norm_nonneg _
    have n2 : 0 ≤ a2 := norm_nonneg _
    have n3 : 0 ≤ q1 := norm_nonneg _
    have n4 : 0 ≤ q2 := norm_nonneg _
    have ha1 : 7 * θ / 8 ≤ a1 ^ 2 := by linarith
    have ha2 : 7 * θ / 8 ≤ a2 ^ 2 := by linarith
    have hprod1 : 7 * θ / 8 ≤ a1 * a2 := by
      have hc : 0 ≤ 7 * θ / 8 := by linarith
      have hsq : (7 * θ / 8) * (7 * θ / 8) ≤ (a1 * a2) * (a1 * a2) := by
        have := mul_le_mul ha1 ha2 hc (sq_nonneg _)
        nlinarith
      exact (mul_self_le_mul_self_iff hc (mul_nonneg n1 n2)).2 hsq
    have hprod2 : q1 * q2 ≤ θ / 8 := by nlinarith [sq_nonneg (q1 - q2)]
    have hc := hcorr x x' hne
    rw [hsplit] at hc
    have tri : |⟪resid M (u x), resid M (u x')⟫_ℝ| ≤
        |⟪resid M (u x), resid M (u x')⟫_ℝ + ⟪u x - resid M (u x), u x' - resid M (u x')⟫_ℝ| +
          |⟪u x - resid M (u x), u x' - resid M (u x')⟫_ℝ| := by
      have := abs_sub (⟪resid M (u x), resid M (u x')⟫_ℝ +
        ⟪u x - resid M (u x), u x' - resid M (u x')⟫_ℝ)
        ⟪u x - resid M (u x), u x' - resid M (u x')⟫_ℝ
      rwa [add_sub_cancel_right] at this
    rw [hrr] at tri
    linarith
  have hgood : good.card ≤ r := by
    have := Finset.card_le_card_of_injOn jf (fun x hx => hjI0 x hx) hinj
    refine this.trans ?_
    rw [hr_def, ← hI.1]
    exact Finset.card_le_card Finset.sdiff_subset
  -- arithmetic
  have hr48 : (r : ℝ) ≤ 48 * a := by
    have h1 : (n : ℝ) ≤ r + bad.card := by
      have : (n : ℝ) = good.card + bad.card := by exact_mod_cast hcard.symm
      have h' : (good.card : ℝ) ≤ r := by exact_mod_cast hgood
      linarith
    have h2 : (2 : ℝ) * r ≤ n := by exact_mod_cast hn
    nlinarith
  have ha1 : 1 ≤ a := by
    by_contra h
    push Not at h
    have : a = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at hr48
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have key := key_bound hθ hγ I Y J K a ha1 hJ hK hJK hYI hYc hJc hKc hI h2 h3
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (pow_nonneg hθpos.le _))
  linarith

end SPRegGeom
end SpherePack
