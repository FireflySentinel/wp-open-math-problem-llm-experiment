module

public import Scholz.S2_4.Sec4PathC

@[expose] public section

/-!
# 第 4–8 节链上桥接终点：构造 `PathData LS.toTruncData S5.i0`

本文件将 `Sec4PathC` 的分解/拼接定理打包成独立引理，并总装出
`S58.PathData LS.toTruncData S5.i0`，直接对接 `Scholz/S5_8/ToInput912.lean` 的
`TruncData.false_of_PathData`。
-/

namespace Scholz

open Finset Chain

namespace Setting.LongStr

variable {P : Setting} (LS : P.LongStr)

/-! ## 一、`PathData` 各大字段的独立引理 -/

lemma td_hmiss (π : LS.Term) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    (if j ∈ LS.toTruncData.I π then (0 : ℕ) else 1) =
      ∑ g ∈ Finset.univ.filter (fun g : PGate P => g.1 ∈ P.passNonOrdF π.1.1.1 ∩ LS.P_set),
        if j ∈ (Icc 1 LS.r).filter (fun j => P.C.sp g.1 ≤ LS.mkL j ∧ LS.mkR j ≤ g.1) then 1 else 0 := by
  classical
  have hG16 : 16 ≤ LS.Gstar := le_trans LS.sixteen_le_F (by
    rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_mono (Nat.zero_le 20))
  have hmkOrd := LS.mkGate_OrdG hj1 hjr
  have hlt_ab := LS.haIdx_lt_bIdx j hj1 hjr
  by_cases hjI : j ∈ LS.toTruncData.I π
  · rw [if_pos hjI]
    symm; apply Finset.sum_eq_zero; intro g hg
    rw [if_neg]; intro hμ
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hμ
    have hmk_pass : LS.mkGate j ∈ P.passG π.1.1.1 :=
      (LS.mem_ITerm_iff_gate (q := LS.bIdx j - 1) hj1 hjr (by omega) (by omega)).mp hjI
    have htop_in : LS.mkR j ∈ π.1.1.1 := (Finset.mem_filter.mp hmk_pass).2
    have hg_pass := (Finset.mem_inter.mp (Finset.mem_filter.mp hg).2).1
    have hne : LS.mkR j ≠ g.1 := fun h => P.not_IsTop_of_NonOrdF g.2 ⟨LS.mkGate j, hmkOrd, h⟩
    have hmk_lt := LS.mkL_lt_mkR hj1 hjr
    exact passNonOrdF_skips_between (P := P) P.C.N le_rfl P.not_inner_N π.1.1.1 π.1.1.2
      g.1 hg_pass (LS.mkR j) htop_in ⟨by omega, lt_of_le_of_ne h2 hne⟩
  · rw [if_neg hjI]
    have hmk_not : LS.mkGate j ∉ P.passG π.1.1.1 := fun hm =>
      hjI ((LS.mem_ITerm_iff_gate (q := LS.bIdx j - 1) hj1 hjr (by omega) (by omega)).mpr hm)
    have hw_big : 22 < P.wOf (LS.mkGate j) := by
      have h2w := LS.two_mul_wOf_mkGate hj1 hjr
      have hBi : 2 ^ 16 ≤ LS.Bi j := le_trans (Nat.pow_le_pow_right (by norm_num) hG16)
        (le_trans (Nat.le_mul_of_pos_right _ (LS.hAi_pos j hj1 (by omega)))
          (LS.two_pow_Gstar_mul_Ai_le_Bi hj1 hjr))
      omega
    obtain ⟨x, hx, hxt, hxs⟩ := P.jump_over_ord_mem_passNonOrdF hmkOrd hw_big
      P.C.N le_rfl P.not_inner_N (P.top_le_N hmkOrd) π.1.1.1 π.1.1.2 hmk_not
    change P.C.sp x ≤ LS.mkL j at hxs
    change LS.mkR j < x at hxt
    have hxNO : x ∈ P.NonOrdF := P.passNonOrdF_sub_NonOrdF π.1.1.1 hx
    have hxP : x ∈ LS.P_set := LS.cross_mem_P_set hxNO hj1 hjr hxs hxt.le
    let gx : PGate P := ⟨x, hxNO⟩
    have hgx_mem : gx ∈ Finset.univ.filter (fun g : PGate P => g.1 ∈ P.passNonOrdF π.1.1.1 ∩ LS.P_set) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨hx, hxP⟩⟩
    have hgx_μ : j ∈ (Icc 1 LS.r).filter (fun j => P.C.sp gx.1 ≤ LS.mkL j ∧ LS.mkR j ≤ gx.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjr⟩, hxs, hxt.le⟩
    symm
    rw [Finset.sum_eq_single gx]
    · rw [if_pos hgx_μ]
    · intro g hg hne
      rw [if_neg]; intro hμ
      obtain ⟨-, hg1, hg2⟩ := Finset.mem_filter.mp hμ
      have hgp := (Finset.mem_inter.mp (Finset.mem_filter.mp hg).2).1
      have hp_walk : π.1.1.1 ∈ P.SkelWalks P.C.N 0 := by
        rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2
      obtain ⟨-, -, hcp⟩ := (P.mem_SkelWalks_iff le_rfl).mp hp_walk
      have hne' : g.1 ≠ x := fun h => hne (Subtype.ext h)
      have hmk_lt := LS.mkL_lt_mkR hj1 hjr
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have := P.passNonOrdF_skips_between_chain π.1.1.1 hcp x hx g.1
          (List.dropLast_subset _ (P.passNonOrdF_mem_dropLast _ g.1 hgp))
        omega
      · have := P.passNonOrdF_skips_between_chain π.1.1.1 hcp g.1 hgp x
          (List.dropLast_subset _ (P.passNonOrdF_mem_dropLast _ x hx))
        omega
    · intro h; exact absurd hgx_mem h

lemma td_Lfull {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (o : LS.LPath (LS.endOf (i0 - 1)))
    (hos : o.u = ⟨0, LS.zero_mem_KeyNodes⟩) (hot : o.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩) :
    ∃ π ∈ LS.toTruncData.pres (LS.toTruncData.en (i0 - 1)),
      S58.toQ (LS.toTruncData.d π -
        (LS.toTruncData.e Sym.symNH + @id (S58.ZV LS.toTruncData.σ) o.dl)) ∈
        S58.relSpace LS.toTruncData.val (LS.Rs 3) := by
  classical
  have hw : o.w ∈ P.Skel P.C.N := by
    rw [P.Skel_eq_SkelWalks_zero le_rfl]
    have := o.hw; rw [hos, hot] at this; exact this
  have hl : o.w.getLast? = some 0 :=
    ((P.mem_SkelWalks_iff le_rfl).mp (by rwa [← P.Skel_eq_SkelWalks_zero le_rfl])).2.1
  have hSpass : ∀ g ∈ o.S, g.1 ∈ P.passG o.w := fun g hg =>
    (P.passGEdge_eq_passG_of_last_zero hl) ▸ (o.2.2.2.2 g hg).1
  let π : LS.Term := ⟨(⟨o.w, hw⟩, o.S), hSpass⟩
  have hpos_en : LS.trPos (LS.enTr (i0 - 1)) = LS.endOf (i0 - 1) := by
    simp [enTr, show i0 - 1 ≤ LS.r by omega, trPos]
  have hπ : π ∈ LS.presTr (LS.enTr (i0 - 1)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · change P.passNonOrdF o.w ⊆ P.Iset (LS.trPos (LS.enTr (i0 - 1)))
      rw [hpos_en]; exact o.2.2.2.1
    · intro g hg
      change g ∈ o.S at hg
      rw [hpos_en]; exact (o.2.2.2.2 g hg).2
  refine ⟨π, hπ, ?_⟩
  have hz : LS.toTruncData.d π - (LS.toTruncData.e Sym.symNH + @id (S58.ZV LS.toTruncData.σ) o.dl) = 0 := by
    have h1 : ∀ s : Option LS.Sym,
        (((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) + LS.specHVec o.w +
          ∑ g ∈ o.S, (Pi.single (some (Sym.symW g)) 1 : S58.ZV LS.Sym)) -
          ((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) + o.dl)) s = 0 := by
      intro s; unfold LPath.dl
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    exact funext h1
  rw [hz]
  have hzQ : S58.toQ (0 : S58.ZV LS.toTruncData.σ) = 0 := by funext s; simp [S58.toQ]
  rw [hzQ]; exact (S58.relSpace LS.toTruncData.val (LS.Rs 3)).zero_mem

lemma td_os_lp0 (k₀ : ℕ) (π : LS.Term) :
    (LS.termDecomp k₀ π).1.u = ⟨0, LS.zero_mem_KeyNodes⟩ := by
  dsimp only [termDecomp]
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  exact hsp.choose_spec.choose_spec.2.2.2.2.1

lemma td_seg_head (k₀ : ℕ) (π : LS.Term) (hlen : 0 < (LS.termDecomp k₀ π).2.1.length) :
    ((LS.termDecomp k₀ π).2.1[0]'hlen).1.u = (LS.termDecomp k₀ π).1.v := by
  dsimp only [termDecomp] at hlen ⊢
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  set segs := hsp.choose
  have hlast := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1
  have hne : segs ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  rw [List.getElem_reverse, List.getElem_map]
  simp only [List.length_map]
  have hgl : segs[segs.length - 1 - 0]'(by simp at hlen ⊢; omega) = segs.getLast hne := by
    simp [List.getLast_eq_getElem]
  change (segs[segs.length - 1 - 0]'(by simp at hlen ⊢; omega)).2.u = _
  rw [hgl]
  have hgl_opt : segs.getLast? = some (segs.getLast hne) := List.getLast?_eq_some_getLast hne
  have hlast' : (segs.getLast hne).2.u = hsp.choose_spec.choose.v :=
    (congrArg (fun x => (Option.map (fun b : LS.LPath k₀ × LS.Exc k₀ => b.2.u) x).getD
      ⟨P.C.N, LS.N_mem_KeyNodes⟩) hgl_opt).symm.trans hlast
  exact hlast'

lemma td_seg_in (k₀ : ℕ) (π : LS.Term) (b : LS.Exc k₀ × LS.LPath k₀)
    (hb : b ∈ (LS.termDecomp k₀ π).2.1) : b.1.v = b.2.u := by
  dsimp only [termDecomp] at hb
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  exact (hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.1 b' hb').symm

private lemma getElem_reverse_map {α β : Type*} (xs : List α) (f : α → β)
    (j : ℕ) (hj : j < (xs.map f).reverse.length) :
    (xs.map f).reverse[j]'hj =
      f (xs[xs.length - 1 - j]'(by rw [List.length_reverse, List.length_map] at hj; omega)) := by
  rw [List.getElem_reverse, List.getElem_map]
  congr 1
  congr 1
  rw [List.length_map]

lemma td_seg_next (k₀ : ℕ) (π : LS.Term) (k : ℕ) (hk : k + 1 < (LS.termDecomp k₀ π).2.1.length) :
    ((LS.termDecomp k₀ π).2.1[k]'(by omega)).2.v = ((LS.termDecomp k₀ π).2.1[k + 1]'hk).1.u := by
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  have hk' : k + 1 < hsp.choose.length := by
    have := hk; dsimp only [termDecomp] at this; rw [List.length_reverse, List.length_map] at this; exact this
  have hnext := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
  have h1 := hnext (hsp.choose.length - 1 - (k + 1)) (by omega)
  let f : LS.LPath k₀ × LS.Exc k₀ → LS.Exc k₀ × LS.LPath k₀ :=
    fun b => (b.2, b.1.withShort LS k₀ (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
      (fun g hg => (Finset.mem_filter.mp hg).2))
  change ((hsp.choose.map f).reverse[k]'(by rw [List.length_reverse, List.length_map]; omega)).2.v =
    ((hsp.choose.map f).reverse[k + 1]'(by rw [List.length_reverse, List.length_map]; omega)).1.u
  rw [getElem_reverse_map, getElem_reverse_map]
  have hget_eq : hsp.choose[hsp.choose.length - 1 - (k + 1) + 1]'(by omega) =
      hsp.choose[hsp.choose.length - 1 - k]'(by omega) := by
    congr 1; omega
  change (hsp.choose[hsp.choose.length - 1 - k]'(by omega)).1.v =
    (hsp.choose[hsp.choose.length - 1 - (k + 1)]'(by omega)).2.u
  rw [← hget_eq]
  exact h1.symm

lemma td_seg_last (k₀ : ℕ) (π : LS.Term) :
    (((LS.termDecomp k₀ π).2.1.getLast?).map (fun b => b.2.v)).getD (LS.termDecomp k₀ π).1.v =
      ⟨P.C.N, LS.N_mem_KeyNodes⟩ := by
  dsimp only [termDecomp]
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  by_cases hss : hsp.choose = []
  · have hnil := hsp.choose_spec.choose_spec.2.2.2.2.2.1 hss
    have hmap_nil :
        (hsp.choose.map (fun b => (b.2, b.1.withShort LS k₀ (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
          (fun g hg => (Finset.mem_filter.mp hg).2)))).reverse = [] := by
      rw [hss]; rfl
    rw [hmap_nil]
    exact hnil
  · have hpos : 0 < hsp.choose.length := List.length_pos_of_ne_nil hss
    have h0 := hsp.choose_spec.choose_spec.2.2.2.2.2.2.1 hpos
    let f : LS.LPath k₀ × LS.Exc k₀ → LS.Exc k₀ × LS.LPath k₀ :=
      fun b => (b.2, b.1.withShort LS k₀ (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
        (fun g hg => (Finset.mem_filter.mp hg).2))
    let L := (hsp.choose.map f).reverse
    have hlen : L.length = hsp.choose.length := by
      dsimp only [L]; rw [List.length_reverse, List.length_map]
    have hLne : L ≠ [] := by
      intro h; apply hss
      rw [h] at hlen; exact List.eq_nil_of_length_eq_zero hlen.symm
    change (L.getLast?.map (fun b => b.2.v)).getD _ = _
    rw [List.getLast?_eq_some_getLast hLne]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getLast_eq_getElem hLne]
    have hget : L[L.length - 1]'(by rw [hlen]; omega) =
        f (hsp.choose[hsp.choose.length - 1 - (L.length - 1)]'(by rw [hlen]; omega)) :=
      getElem_reverse_map hsp.choose f (L.length - 1) (by rw [hlen]; omega)
    rw [hget]
    have hget0 : hsp.choose[hsp.choose.length - 1 - (L.length - 1)]'(by rw [hlen]; omega) =
        hsp.choose[0]'hpos := by
      congr 1; omega
    change (hsp.choose[hsp.choose.length - 1 - (L.length - 1)]'(by rw [hlen]; omega)).1.v = _
    rw [hget0]
    exact h0

lemma td_d_eq {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r) (π : LS.Term) :
    let k₀ := LS.endOf (i0 - 1)
    let dec := LS.termDecomp k₀ π
    S58.toQ (LS.toTruncData.d π -
      (LS.toTruncData.e Sym.symNH + @id (S58.ZV LS.toTruncData.σ) dec.1.dl +
        @id (S58.ZV LS.toTruncData.σ) (dec.2.1.map (fun b => b.1.dx + b.2.dl)).sum +
        (dec.2.2.map (fun x => (2 ^ x.2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U x.1))).sum)) ∈
      S58.relSpace LS.toTruncData.val (LS.Rs 3) := by
  classical
  dsimp only [termDecomp]
  set k₀ := LS.endOf (i0 - 1)
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  set segs := hsp.choose
  set o0 := hsp.choose_spec.choose
  set S_lo := π.1.2.filter (fun g => g.1 ∈ P.Iset k₀)
  set S_hi := π.1.2.filter (fun g => g.1 ∉ P.Iset k₀)
  have hSlo : ∀ g ∈ S_lo, g.1 ∈ P.Iset k₀ := fun g hg => (Finset.mem_filter.mp hg).2
  have hgE := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.1
  have hspec := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdisj0 := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpw := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hS_split : ∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) =
      (∑ g ∈ S_lo, Pi.single (some (Sym.symW g)) 1) +
      (∑ g ∈ S_hi, Pi.single (some (Sym.symW g)) 1) :=
    (Finset.sum_filter_add_sum_filter_not π.1.2 (fun g => g.1 ∈ P.Iset k₀) _).symm
  have hl_p : π.1.1.1.getLast? = some 0 :=
    ((P.mem_SkelWalks_iff le_rfl).mp (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2)).2.1
  have hSlo_sub : ∀ g ∈ S_lo, g.1 ∈ P.passGEdge π.1.1.1 := fun g hg =>
    (P.passGEdge_eq_passG_of_last_zero hl_p) ▸ π.2 g (Finset.mem_filter.mp hg).1
  have hSlo_sum : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)),
      l.Pairwise (fun b₁ b₂ => Disjoint (P.passGEdge b₁.1.w) (P.passGEdge b₂.1.w)) →
      ∑ g ∈ S_lo.filter (fun g => g.1 ∈ (l.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅),
        (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) =
      (l.map (fun b => ∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge b.1.w),
        (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym))).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ihl =>
      intro hpwl
      obtain ⟨hpa, hpwt⟩ := List.pairwise_cons.mp hpwl
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      have hdisj_at : Disjoint (S_lo.filter (fun g => g.1 ∈ P.passGEdge a.1.w))
          (S_lo.filter (fun g => g.1 ∈ (t.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅)) := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        have hmem_fold : ∀ (l' : List (LS.LPath k₀ × LS.Exc k₀)),
            g.1 ∈ (l'.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅ →
            ∃ b ∈ l', g.1 ∈ P.passGEdge b.1.w := by
          intro l'; induction l' with
          | nil => intro h; simp at h
          | cons x xs ihx =>
            intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
            rcases h with h | h; exact ⟨x, List.mem_cons_self, h⟩
            obtain ⟨b, hb, hgb⟩ := ihx h; exact ⟨b, List.mem_cons_of_mem _ hb, hgb⟩
        obtain ⟨b, hb, hgb⟩ := hmem_fold t hm2
        exact Finset.disjoint_left.mp (hpa b hb) hm1 hgb
      have hunion_at : S_lo.filter (fun g => g.1 ∈ P.passGEdge a.1.w ∪
          (t.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅) =
          S_lo.filter (fun g => g.1 ∈ P.passGEdge a.1.w) ∪
          S_lo.filter (fun g => g.1 ∈ (t.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      rw [hunion_at, Finset.sum_union hdisj_at, ihl hpwt]
  have hdisj_0_segs : Disjoint (S_lo.filter (fun g => g.1 ∈ P.passGEdge o0.w))
      (S_lo.filter (fun g => g.1 ∈ (segs.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅)) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    have hmem_fold : ∀ (l' : List (LS.LPath k₀ × LS.Exc k₀)),
        g.1 ∈ (l'.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅ →
        ∃ b ∈ l', g.1 ∈ P.passGEdge b.1.w := by
      intro l'; induction l' with
      | nil => intro h; simp at h
      | cons x xs ihx =>
        intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
        rcases h with h | h; exact ⟨x, List.mem_cons_self, h⟩
        obtain ⟨b, hb, hgb⟩ := ihx h; exact ⟨b, List.mem_cons_of_mem _ hb, hgb⟩
    obtain ⟨b, hb, hgb⟩ := hmem_fold segs hm2
    exact Finset.disjoint_left.mp (hdisj0 b hb) hgb hm1
  have hSlo_part : ∑ g ∈ S_lo, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym) =
      (∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge o0.w), Pi.single (some (Sym.symW g)) 1) +
      (segs.map (fun b => ∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge b.1.w),
        (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym))).sum := by
    have heq : S_lo = S_lo.filter (fun g => g.1 ∈ P.passGEdge o0.w) ∪
        S_lo.filter (fun g => g.1 ∈ (segs.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅) := by
      ext g; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hg
        have := hSlo_sub g hg
        rw [hgE, Finset.mem_union] at this
        rcases this with h1 | h2; exact Or.inl ⟨hg, h1⟩; exact Or.inr ⟨hg, h2⟩
      · rintro (⟨hg, -⟩ | ⟨hg, -⟩) <;> exact hg
    conv_lhs => rw [heq]
    rw [Finset.sum_union hdisj_0_segs, hSlo_sum segs hpw]
  have hseg_sum :
      ((segs.map (fun b => (b.2, b.1.withShort LS k₀ S_lo hSlo))).reverse.map
        (fun b => b.1.dx + b.2.dl)).sum =
      (segs.map (fun b => LS.specHVec b.1.w + LS.specHVec b.2.w)).sum +
      (segs.map (fun b => ∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge b.1.w),
        (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym))).sum := by
    rw [List.map_reverse, List.sum_reverse, List.map_map]
    have hadd : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)),
        (l.map ((fun b : LS.Exc k₀ × LS.LPath k₀ => b.1.dx + b.2.dl) ∘
          (fun b : LS.LPath k₀ × LS.Exc k₀ => (b.2, b.1.withShort LS k₀ S_lo hSlo)))).sum =
        (l.map (fun b => LS.specHVec b.1.w + LS.specHVec b.2.w)).sum +
        (l.map (fun b => ∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge b.1.w),
          (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ihl =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihl]
        change (LS.specHVec a.2.w + (LS.specHVec a.1.w +
          ∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge a.1.w),
            (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym))) + _ = _
        abel
    exact hadd segs
  have hdiff_eq : LS.toTruncData.d π -
      (LS.toTruncData.e Sym.symNH + @id (S58.ZV LS.toTruncData.σ) (o0.withShort LS k₀ S_lo hSlo).dl +
        @id (S58.ZV LS.toTruncData.σ)
          ((segs.map (fun b => (b.2, b.1.withShort LS k₀ S_lo hSlo))).reverse.map
            (fun b => b.1.dx + b.2.dl)).sum +
        ((S_hi.val.map LS.shPair).map (fun x => (2 ^ x.2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U x.1))).sum) =
      ∑ g ∈ S_hi, (LS.toTruncData.e (Sym.symW g) -
        (2 ^ (LS.shPair g).2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U (LS.shPair g).1)) := by
    have hmset : ((S_hi.val.map LS.shPair).map
        (fun x => (2 ^ x.2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U x.1))).sum =
        ∑ g ∈ S_hi, (2 ^ (LS.shPair g).2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U (LS.shPair g).1) := by
      rw [Multiset.map_map]; rfl
    rw [hmset, Finset.sum_sub_distrib]
    have h1 : ∀ s : Option LS.Sym,
        (((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) + LS.specHVec π.1.1.1 +
            ∑ g ∈ π.1.2, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym)) -
          ((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) + (o0.withShort LS k₀ S_lo hSlo).dl +
            ((segs.map (fun b => (b.2, b.1.withShort LS k₀ S_lo hSlo))).reverse.map
              (fun b => b.1.dx + b.2.dl)).sum +
            ∑ g ∈ S_hi, (2 ^ (LS.shPair g).2 : ℤ) •
              (Pi.single (some (LS.trSym (LS.shPair g).1)) (1 : ℤ) : S58.ZV LS.Sym))) s =
        ((∑ g ∈ S_hi, (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym)) -
          ∑ g ∈ S_hi, (2 ^ (LS.shPair g).2 : ℤ) •
            (Pi.single (some (LS.trSym (LS.shPair g).1)) (1 : ℤ) : S58.ZV LS.Sym)) s := by
      intro s
      rw [hspec, hS_split, hSlo_part, hseg_sum]
      change (((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) + _ + _) -
        ((Pi.single (some Sym.symNH) (1 : ℤ) : S58.ZV LS.Sym) +
          (LS.specHVec o0.w + ∑ g ∈ S_lo.filter (fun g => g.1 ∈ P.passGEdge o0.w),
            (Pi.single (some (Sym.symW g)) (1 : ℤ) : S58.ZV LS.Sym)) + _ + _)) s = _
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    exact funext h1
  rw [hdiff_eq]
  have hsum_toQ : S58.toQ (∑ g ∈ S_hi, (LS.toTruncData.e (Sym.symW g) -
      (2 ^ (LS.shPair g).2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U (LS.shPair g).1))) =
      ∑ g ∈ S_hi, S58.toQ (LS.toTruncData.e (Sym.symW g) -
        (2 ^ (LS.shPair g).2 : ℤ) • LS.toTruncData.e (LS.toTruncData.U (LS.shPair g).1)) := by
    induction S_hi using Finset.induction_on with
    | empty => funext s; simp [S58.toQ]
    | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, S58.toQ_add, ihs]
  rw [hsum_toQ]
  exact Submodule.sum_mem _ (fun g hg =>
    (LS.shPair_spec hi01 hi0r g (Finset.mem_filter.mp hg).2).2.2.2.2)

lemma td_I_eq (S5 : LS.Sec5Out) (π : LS.Term) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ LS.r) :
    j ∈ LS.toTruncData.I π ↔
      ∀ b ∈ (LS.termDecomp (LS.endOf (S5.i0 - 1)) π).2.1,
        ¬ ∃ g ∈ b.1.slots, j ∈ (Icc 1 LS.r).filter (fun j => P.C.sp g.1 ≤ LS.mkL j ∧ LS.mkR j ≤ g.1) := by
  classical
  have hG16 : 16 ≤ LS.Gstar := le_trans LS.sixteen_le_F (by
    rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_mono (Nat.zero_le 20))
  dsimp only [termDecomp]
  set k₀ := LS.endOf (S5.i0 - 1)
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  set segs := hsp.choose
  set o0 := hsp.choose_spec.choose
  have hno_eq := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1
  have hlt_ab := LS.haIdx_lt_bIdx j hj1 hjr
  have hmkOrd := LS.mkGate_OrdG hj1 hjr
  constructor
  · intro hjI b hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
    rintro ⟨g, hg, hμ⟩
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hμ
    have hg_pass : g.1 ∈ P.passNonOrdF π.1.1.1 := by
      rw [hno_eq]; apply Finset.mem_union_right
      have hfold : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)), b' ∈ l →
          g.1 ∈ (l.map (fun x => P.passNonOrdF x.1.w ∪ P.passNonOrdF x.2.w)).foldr (· ∪ ·) ∅ := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons a t ihl =>
          intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl (Or.inr (Finset.mem_filter.mp hg).2)
          · exact Or.inr (ihl h')
      exact hfold segs hb'
    have hmk_pass : LS.mkGate j ∈ P.passG π.1.1.1 :=
      (LS.mem_ITerm_iff_gate (q := LS.bIdx j - 1) hj1 hjr (by omega) (by omega)).mp hjI
    have htop_in : LS.mkR j ∈ π.1.1.1 := (Finset.mem_filter.mp hmk_pass).2
    have hne : LS.mkR j ≠ g.1 := fun h => P.not_IsTop_of_NonOrdF g.2 ⟨LS.mkGate j, hmkOrd, h⟩
    have hmk_lt := LS.mkL_lt_mkR hj1 hjr
    exact passNonOrdF_skips_between (P := P) P.C.N le_rfl P.not_inner_N π.1.1.1 π.1.1.2
      g.1 hg_pass (LS.mkR j) htop_in ⟨by omega, lt_of_le_of_ne h2 hne⟩
  · intro hno_skip
    by_contra hnotI
    have hmk_not : LS.mkGate j ∉ P.passG π.1.1.1 := fun hm =>
      hnotI ((LS.mem_ITerm_iff_gate (q := LS.bIdx j - 1) hj1 hjr (by omega) (by omega)).mpr hm)
    have hw_big : 22 < P.wOf (LS.mkGate j) := by
      have h2w := LS.two_mul_wOf_mkGate hj1 hjr
      have hBi : 2 ^ 16 ≤ LS.Bi j := le_trans (Nat.pow_le_pow_right (by norm_num) hG16)
        (le_trans (Nat.le_mul_of_pos_right _ (LS.hAi_pos j hj1 (by omega)))
          (LS.two_pow_Gstar_mul_Ai_le_Bi hj1 hjr))
      omega
    obtain ⟨x, hx, hxt, hxs⟩ := P.jump_over_ord_mem_passNonOrdF hmkOrd hw_big
      P.C.N le_rfl P.not_inner_N (P.top_le_N hmkOrd) π.1.1.1 π.1.1.2 hmk_not
    change P.C.sp x ≤ LS.mkL j at hxs
    change LS.mkR j < x at hxt
    have hxNO : x ∈ P.NonOrdF := P.passNonOrdF_sub_NonOrdF π.1.1.1 hx
    have hxP : x ∈ LS.P_set := LS.cross_mem_P_set hxNO hj1 hjr hxs hxt.le
    rw [hno_eq, Finset.mem_union] at hx
    rcases hx with h0 | hsegs
    · exact Finset.disjoint_left.mp (LS.LPath_disjoint_P_set S5 o0) h0 hxP
    · have hmem_fold : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)),
          x ∈ (l.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ →
          ∃ b ∈ l, x ∈ P.passNonOrdF b.1.w ∨ x ∈ P.passNonOrdF b.2.w := by
        intro l; induction l with
        | nil => intro h; simp at h
        | cons a t ihl =>
          intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
          rcases h with (h1 | h2) | h3
          · exact ⟨a, List.mem_cons_self, Or.inl h1⟩
          · exact ⟨a, List.mem_cons_self, Or.inr h2⟩
          · obtain ⟨b, hb, hxb⟩ := ihl h3; exact ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
      obtain ⟨b', hb', hxb⟩ := hmem_fold segs hsegs
      rcases hxb with hL | hE
      · exact Finset.disjoint_left.mp (LS.LPath_disjoint_P_set S5 b'.1) hL hxP
      · refine hno_skip (b'.2, b'.1.withShort LS k₀ _ _)
          (List.mem_reverse.mpr (List.mem_map_of_mem hb'))
          ⟨⟨x, hxNO⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjr⟩, hxs, hxt.le⟩⟩

lemma td_exc_high {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r) (π : LS.Term)
    (hne : (LS.termDecomp (LS.endOf (i0 - 1)) π).2.1 ≠ []) :
    π ∉ LS.toTruncData.pres (LS.toTruncData.en (i0 - 1)) := by
  classical
  intro hpres
  dsimp only [termDecomp] at hne
  let k₀ := LS.endOf (i0 - 1)
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  have hsub : P.passNonOrdF π.1.1.1 ⊆ P.Iset k₀ := by
    have h1 : P.passNonOrdF π.1.1.1 ⊆ P.Iset (LS.trPos (LS.enTr (i0 - 1))) :=
      (Finset.mem_filter.mp hpres).2.1
    rwa [show LS.trPos (LS.enTr (i0 - 1)) = k₀ by simp [k₀, enTr, show i0 - 1 ≤ LS.r by omega, trPos]] at h1
  have hne_p : π.1.1.1 ≠ [] := by
    obtain ⟨t, ht⟩ := P.Skel_head P.C.N π.1.1.1 π.1.1.2; rw [ht]; exact List.cons_ne_nil _ _
  have hdp := P.decompDown_pure k₀ hne_p hsub
  have hmap : hsp.choose.map (fun b => (b.1.w, b.2.w)) = [] :=
    hsp.choose_spec.choose_spec.1.trans (congrArg Prod.fst hdp)
  have hnil : hsp.choose = [] := List.map_eq_nil_iff.mp hmap
  have hnil' : (hsp.choose.map (fun b => (b.2, b.1.withShort LS k₀ (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
      (fun g hg => (Finset.mem_filter.mp hg).2)))).reverse = [] := by
    rw [hnil]; rfl
  exact hne hnil'

lemma td_excCol_le_col (k₀ : ℕ) (t : LS.TrIdx) (π : LS.Term)
    (hπ : π ∈ LS.presTr t) (b : LS.Exc k₀ × LS.LPath k₀)
    (hb : b ∈ (LS.termDecomp k₀ π).2.1) : b.1.excCol ≤ LS.trCol t := by
  classical
  dsimp only [termDecomp] at hb
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  have hno_eq := hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1
  have hsub : P.passNonOrdF π.1.1.1 ⊆ P.Iset (LS.trPos t) := (Finset.mem_filter.mp hπ).2.1
  apply Finset.sup_le; intro g hg
  have hg_in : g.1 ∈ P.Iset (LS.trPos t) := by
    apply hsub; rw [hno_eq]; apply Finset.mem_union_right
    have hfold : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)), b' ∈ l →
        g.1 ∈ (l.map (fun x => P.passNonOrdF x.1.w ∪ P.passNonOrdF x.2.w)).foldr (· ∪ ·) ∅ := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons a t' ihl =>
        intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inl (Or.inr (Finset.mem_filter.mp hg).2)
        · exact Or.inr (ihl h')
    exact hfold hsp.choose hb'
  have hle_end : g.1 ∈ P.Iset (LS.endOf (LS.trCol t)) :=
    P.Iset_mono (LS.trPos_col_bounds t).2 hg_in
  exact (LS.gate_mem_Iset_endOf_iff (LS.trCol_le t)).mp hle_end

lemma td_sh_before {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r) (t : LS.TrIdx) (π : LS.Term)
    (hπ : π ∈ LS.presTr t) (x : LS.TrIdx × ℕ) (hx : x ∈ (LS.termDecomp (LS.endOf (i0 - 1)) π).2.2) :
    LS.trCol x.1 ≤ LS.trCol t := by
  dsimp only [termDecomp] at hx
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hg2, hg_hi⟩ := Finset.mem_filter.mp hg
  have hsp := LS.shPair_spec hi01 hi0r g hg_hi
  rcases hpair : LS.shPair g with ⟨t', d⟩
  rw [hpair] at hsp
  dsimp only at hsp ⊢
  rw [hsp.2.1]
  have hg_lt : LS.shIdx g < LS.trPos t :=
    (LS.sh_mem_Iset_iff g (LS.trPos_le_nF t)).mp ((Finset.mem_filter.mp hπ).2.2 g hg2)
  have hbi : LS.bIdx (LS.colOf (LS.shIdx g)) ≤ LS.shIdx g :=
    (LS.NonLong_col_bounds (LS.shIdx_spec g).2.2.1).1 (by have := hsp.1; omega)
  exact (LS.trPos_col_iff t (by have := hsp.1; omega) (LS.colOf_le _)).mp (by omega)

private lemma mem_presTr_iff {t : LS.TrIdx} {π : LS.Term} :
    π ∈ LS.presTr t ↔
      P.passNonOrdF π.1.1.1 ⊆ P.Iset (LS.trPos t) ∧
      ∀ g ∈ π.1.2, g.1 ∈ P.Iset (LS.trPos t) := by
  simp only [presTr, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma exists_term_of_stitchUp (k₀ : ℕ) (o₀ : LS.LPath k₀)
    (segs : List (LS.Exc k₀ × LS.LPath k₀)) (S_hi : Finset {g : ℕ // g ∈ LS.ShortOrdG})
    (h0s : o₀.u = ⟨0, LS.zero_mem_KeyNodes⟩)
    (hhead : ∀ h : 0 < segs.length, (segs[0]'h).1.u = o₀.v)
    (hin : ∀ b ∈ segs, b.1.v = b.2.u)
    (hnext : ∀ k (h : k + 1 < segs.length), (segs[k]'(by omega)).2.v = (segs[k + 1]'h).1.u)
    (hlast : (segs.getLast?.map (fun b => b.2.v)).getD o₀.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩)
    (hShi_hi : ∀ g ∈ S_hi, g.1 ∉ P.Iset k₀)
    (hShi_pass : ∀ g ∈ S_hi, g.1 ∈ P.passG (LS.stitchUp k₀ o₀ segs)) :
    ∃ π' : LS.Term,
      π'.1.1.1 = LS.stitchUp k₀ o₀ segs ∧
      (∀ g ∈ π'.1.2, g ∈ o₀.S ∨ (∃ b ∈ segs, g ∈ b.2.S) ∨ g ∈ S_hi) ∧
      (∀ g ∈ S_hi, g ∈ π'.1.2) ∧
      (LS.termDecomp k₀ π').1 = o₀ ∧
      (LS.termDecomp k₀ π').2.1 = segs ∧
      (LS.termDecomp k₀ π').2.2 = S_hi.val.map LS.shPair := by
  obtain ⟨hp, hSp, hdec⟩ := LS.termDecomp_of_stitchUp k₀ o₀ segs S_hi
    h0s hhead hin hnext hlast hShi_hi hShi_pass
  let S_all := o₀.S ∪ (segs.map (fun b => b.2.S)).foldr (· ∪ ·) ∅ ∪ S_hi
  let π' : LS.Term := ⟨(⟨LS.stitchUp k₀ o₀ segs, hp⟩, S_all), hSp⟩
  have h1 : ∀ g ∈ S_all, g ∈ o₀.S ∨ (∃ b ∈ segs, g ∈ b.2.S) ∨ g ∈ S_hi := by
    intro g hg
    rcases Finset.mem_union.mp hg with hlo | hhi
    · rcases Finset.mem_union.mp hlo with h0 | hseg
      · exact Or.inl h0
      · right; left
        have hmem_fold : ∀ (ls : List (LS.Exc k₀ × LS.LPath k₀)),
            g ∈ (ls.map (fun b => b.2.S)).foldr (· ∪ ·) ∅ → ∃ b ∈ ls, g ∈ b.2.S := by
          intro ls; induction ls with
          | nil => intro h; simp at h
          | cons a r ihl =>
            intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
            rcases h with h | h
            · exact ⟨a, List.mem_cons_self, h⟩
            · obtain ⟨b, hb, hgb⟩ := ihl h; exact ⟨b, List.mem_cons_of_mem _ hb, hgb⟩
        exact hmem_fold segs hseg
    · exact Or.inr (Or.inr hhi)
  have h2 : ∀ g ∈ S_hi, g ∈ S_all := fun g hg => Finset.mem_union_right _ hg
  exact ⟨π', rfl, h1, h2, congrArg Prod.fst hdec, congrArg (fun x => x.2.1) hdec,
    congrArg (fun x => x.2.2) hdec⟩

lemma td_reattach {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (t : LS.TrIdx) (ht : i0 ≤ LS.trCol t) (π : LS.Term) (hπ : π ∈ LS.presTr t)
    (b : LS.Exc (LS.endOf (i0 - 1)) × LS.LPath (LS.endOf (i0 - 1)))
    (hb : b ∈ (LS.termDecomp (LS.endOf (i0 - 1)) π).2.1)
    (o₁ o₂ : LS.LPath (LS.endOf (i0 - 1)))
    (h1s : o₁.u = ⟨0, LS.zero_mem_KeyNodes⟩) (h1t : o₁.v = b.1.u)
    (h2s : o₂.u = b.1.v) (h2t : o₂.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩) :
    ∃ π' ∈ LS.presTr t,
      (LS.termDecomp (LS.endOf (i0 - 1)) π').1 = o₁ ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.1 = [(b.1, o₂)] ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.2 = 0 := by
  let k₀ := LS.endOf (i0 - 1)
  dsimp only [termDecomp] at hb
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  obtain ⟨hp, hSp, hdec⟩ := LS.termDecomp_of_stitchUp k₀ o₁ [(b'.2, o₂)] ∅
    h1s (fun _ => h1t.symm) (by simp [h2s]) (by simp) (by simpa using h2t) (by simp) (by simp)
  obtain ⟨-, -, hno_st, -, -, -⟩ := LS.stitchUp_spec k₀ o₁ [(b'.2, o₂)]
    h1s (fun _ => h1t.symm) (by simp [h2s]) (by simp) (by simpa using h2t)
  let π' : LS.Term := ⟨(⟨LS.stitchUp k₀ o₁ [(b'.2, o₂)], hp⟩,
    o₁.S ∪ ([(b'.2, o₂)].map (fun b => b.2.S)).foldr (· ∪ ·) ∅ ∪ ∅), hSp⟩
  have hk0_le : k₀ ≤ LS.trPos t := by
    have h1 : k₀ = LS.aIdx i0 := by dsimp only [k₀]; unfold endOf; rw [if_neg (by omega)]; congr 1; omega
    have h2 : LS.aIdx i0 < LS.bIdx i0 := LS.haIdx_lt_bIdx i0 hi01 hi0r
    have h3 : LS.bIdx i0 ≤ LS.trPos t := (LS.trPos_col_iff t hi01 hi0r).mpr ht
    omega
  have hξ_sub : P.passNonOrdF b'.2.w ⊆ P.Iset (LS.trPos t) := by
    intro g hg
    apply (LS.mem_presTr_iff.mp hπ).1
    rw [hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1]; apply Finset.mem_union_right
    have hfold : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)), b' ∈ l →
        g ∈ (l.map (fun x => P.passNonOrdF x.1.w ∪ P.passNonOrdF x.2.w)).foldr (· ∪ ·) ∅ := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons a t' ihl =>
        intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp h with rfl | h'; exact Or.inl (Or.inr hg); exact Or.inr (ihl h')
    exact hfold hsp.choose hb'
  have hπ'_pres : π' ∈ LS.presTr t := by
    rw [LS.mem_presTr_iff]
    refine ⟨?_, ?_⟩
    · change P.passNonOrdF (LS.stitchUp k₀ o₁ [(b'.2, o₂)]) ⊆ P.Iset (LS.trPos t)
      rw [hno_st]; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      rw [Finset.union_subset_iff, Finset.union_subset_iff]
      exact ⟨o₁.2.2.2.1.trans (P.Iset_mono hk0_le), hξ_sub, o₂.2.2.2.1.trans (P.Iset_mono hk0_le)⟩
    · intro g hg
      simp only [π', List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        Finset.union_empty, Finset.mem_union] at hg
      rcases hg with h1 | h2
      · exact P.Iset_mono hk0_le (o₁.2.2.2.2 g h1).2
      · exact P.Iset_mono hk0_le (o₂.2.2.2.2 g h2).2
  exact ⟨π', hπ'_pres, congrArg Prod.fst hdec, congrArg (fun x => x.2.1) hdec,
    (congrArg (fun x => x.2.2) hdec).trans (by simp)⟩

lemma td_reattach_new {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (t : LS.TrIdx) (ht : i0 ≤ LS.trCol t) (π : LS.Term) (hπ : π ∈ LS.presTr t)
    (b : LS.Exc (LS.endOf (i0 - 1)) × LS.LPath (LS.endOf (i0 - 1)))
    (hb : b ∈ (LS.termDecomp (LS.endOf (i0 - 1)) π).2.1)
    (hexc : b.1.excCol = LS.trCol t)
    (o₁ o₂ : LS.LPath (LS.endOf (i0 - 1)))
    (h1s : o₁.u = ⟨0, LS.zero_mem_KeyNodes⟩) (h1t : o₁.v = b.1.u)
    (h2s : o₂.u = b.1.v) (h2t : o₂.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩) :
    ∃ π' ∈ LS.toTruncData.newTerms t,
      (LS.termDecomp (LS.endOf (i0 - 1)) π').1 = o₁ ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.1 = [(b.1, o₂)] ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.2 = 0 := by
  classical
  let k₀ := LS.endOf (i0 - 1)
  obtain ⟨π', hπ'_pres, h1, h2, h3⟩ := LS.td_reattach hi01 hi0r t ht π hπ b hb o₁ o₂ h1s h1t h2s h2t
  refine ⟨π', ?_, h1, h2, h3⟩
  unfold S58.TruncData.newTerms
  have hcol0 : LS.toTruncData.col t ≠ 0 := by change LS.trCol t ≠ 0; omega
  rw [if_neg hcol0]
  refine Finset.mem_sdiff.mpr ⟨hπ'_pres, fun hst => ?_⟩
  obtain ⟨g, hg, hgcol⟩ := Finset.exists_mem_eq_sup b.1.slots ⟨b.1.lastGate, b.1.lastGate_mem_slots⟩ LS.gateColOf
  have hge : LS.gateColOf g = LS.trCol t := hgcol.symm.trans hexc
  have hsub : P.passNonOrdF π'.1.1.1 ⊆ P.Iset (LS.trPos (LS.stTr (LS.trCol t))) :=
    (Finset.mem_filter.mp hst).2.1
  have hct_le := LS.trCol_le t
  have hcond : 1 ≤ LS.trCol t ∧ LS.trCol t ≤ LS.r := ⟨by omega, hct_le⟩
  rw [show LS.trPos (LS.stTr (LS.trCol t)) = LS.bIdx (LS.trCol t) by simp [stTr, hcond, trPos]] at hsub
  set hsp' := LS.decompDown_spec k₀ π'.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π'.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π'.1.1.2) P.not_inner_N OnLFull.top
  have hb_in' : (b.1, o₂) ∈ (LS.termDecomp k₀ π').2.1 := by rw [h2]; exact List.mem_cons_self
  dsimp only [termDecomp] at hb_in'
  obtain ⟨b'', hb'', hbeq⟩ := List.mem_map.mp (List.mem_reverse.mp hb_in')
  have hb2 : b''.2 = b.1 := congrArg Prod.fst hbeq
  have hg_pass : g.1 ∈ P.passNonOrdF π'.1.1.1 := by
    rw [hsp'.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1]; apply Finset.mem_union_right
    have hfold : ∀ (l : List (LS.LPath k₀ × LS.Exc k₀)), b'' ∈ l →
        g.1 ∈ (l.map (fun x => P.passNonOrdF x.1.w ∪ P.passNonOrdF x.2.w)).foldr (· ∪ ·) ∅ := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons a r ihl =>
        intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inl (Or.inr (hb2.symm ▸ (Finset.mem_filter.mp hg).2))
        · exact Or.inr (ihl h')
    exact hfold hsp'.choose hb''
  exact LS.gate_not_mem_Iset_bIdx (by omega) hct_le hge (hsub hg_pass)

private lemma mem_newTerms_of_pres {t : LS.TrIdx} (ht : LS.trCol t ≠ 0) {π : LS.Term}
    (h1 : π ∈ LS.presTr t) (h2 : π ∉ LS.presTr (LS.stTr (LS.trCol t))) :
    π ∈ LS.toTruncData.newTerms t := by
  unfold S58.TruncData.newTerms
  have hcol : LS.toTruncData.col t ≠ 0 := ht
  rw [if_neg hcol]
  exact Finset.mem_sdiff.mpr ⟨h1, h2⟩

private lemma mem_presTr_of_newTerms {t : LS.TrIdx} (ht : LS.trCol t ≠ 0) {π : LS.Term}
    (h : π ∈ LS.toTruncData.newTerms t) :
    π ∈ LS.presTr t ∧ π ∉ LS.presTr (LS.stTr (LS.trCol t)) := by
  unfold S58.TruncData.newTerms at h
  have hcol : LS.toTruncData.col t ≠ 0 := ht
  rw [if_neg hcol] at h
  exact Finset.mem_sdiff.mp h

private lemma mem_exc_slots_iff {k₀ : ℕ} {ξ : LS.Exc k₀} {g : PGate P} :
    g ∈ ξ.slots ↔ g.1 ∈ P.passNonOrdF ξ.w := by
  simp only [Exc.slots, Finset.mem_filter, Finset.mem_univ, true_and]

lemma td_reattach_excCol {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (ξ : LS.Exc (LS.endOf (i0 - 1))) (o₁ o₂ : LS.LPath (LS.endOf (i0 - 1)))
    (h1s : o₁.u = ⟨0, LS.zero_mem_KeyNodes⟩) (h1t : o₁.v = ξ.u)
    (h2s : o₂.u = ξ.v) (h2t : o₂.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩) :
    ∃ π' ∈ LS.toTruncData.newTerms (LS.toTruncData.en ξ.excCol),
      (LS.termDecomp (LS.endOf (i0 - 1)) π').1 = o₁ ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.1 = [(ξ, o₂)] ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.2 = 0 := by
  let k₀ := LS.endOf (i0 - 1)
  obtain ⟨i, hi_eq⟩ : ∃ m, m = ξ.excCol := ⟨_, rfl⟩
  have hi0_le : i0 ≤ i := by rw [hi_eq]; exact le_trans (ξ.gateCol_last_ge hi01 hi0r) ξ.gateCol_last_le_excCol
  have hir : i ≤ LS.r := by rw [hi_eq]; exact ξ.excCol_le_r
  obtain ⟨π', hπ'_w, hπ'_S, -, hdec1, hdec2, hdec3⟩ := LS.exists_term_of_stitchUp k₀ o₁ [(ξ, o₂)] ∅
    h1s (fun _ => h1t.symm) (by simp [h2s]) (by simp) (by simpa using h2t) (by simp) (by simp)
  obtain ⟨-, -, hno_st, -, -, -⟩ := LS.stitchUp_spec k₀ o₁ [(ξ, o₂)]
    h1s (fun _ => h1t.symm) (by simp [h2s]) (by simp) (by simpa using h2t)
  have hk0_le : k₀ ≤ LS.endOf i := by
    have h1 : k₀ = LS.aIdx i0 := by dsimp only [k₀]; unfold endOf; rw [if_neg (by omega)]; congr 1; omega
    have h2 : LS.aIdx i0 ≤ LS.aIdx i := by
      rcases eq_or_lt_of_le hi0_le with heq | hlt
      · rw [heq]
      · exact (LS.haIdx_strict i0 i hi01 hlt hir).le
    have h3 := LS.haIdx_lt_bIdx i (by omega) hir
    have h4 := LS.bIdx_le_endOf (by omega) hir
    omega
  have hπ'_pres : π' ∈ LS.presTr (LS.enTr i) := by
    rw [LS.mem_presTr_iff]
    refine ⟨?_, ?_⟩
    · rw [hπ'_w, hno_st, show LS.trPos (LS.enTr i) = LS.endOf i by simp [enTr, hir, trPos]]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
      rw [Finset.union_subset_iff, Finset.union_subset_iff]
      refine ⟨o₁.2.2.2.1.trans (P.Iset_mono hk0_le), ?_, o₂.2.2.2.1.trans (P.Iset_mono hk0_le)⟩
      intro g hg
      have hgNO := P.passNonOrdF_sub_NonOrdF ξ.w hg
      have hgle : LS.gateColOf ⟨g, hgNO⟩ ≤ i := by
        rw [hi_eq]
        exact Finset.le_sup (f := LS.gateColOf) (LS.mem_exc_slots_iff.mpr hg)
      exact (LS.gate_mem_Iset_endOf_iff hir).mpr hgle
    · intro g hg
      rw [show LS.trPos (LS.enTr i) = LS.endOf i by simp [enTr, hir, trPos]]
      rcases hπ'_S g hg with h1 | ⟨b, hb, h2⟩ | h3
      · exact P.Iset_mono hk0_le (o₁.2.2.2.2 g h1).2
      · simp only [List.mem_singleton] at hb; subst hb
        exact P.Iset_mono hk0_le (o₂.2.2.2.2 g h2).2
      · simp at h3
  have hπ'_not_st : π' ∉ LS.presTr (LS.stTr i) := by
    intro hst
    obtain ⟨g, hg, hgcol⟩ := Finset.exists_mem_eq_sup ξ.slots ⟨ξ.lastGate, ξ.lastGate_mem_slots⟩ LS.gateColOf
    have hsub : P.passNonOrdF (LS.stitchUp k₀ o₁ [(ξ, o₂)]) ⊆ P.Iset (LS.trPos (LS.stTr i)) :=
      hπ'_w ▸ (LS.mem_presTr_iff.mp hst).1
    have hcond : 1 ≤ i ∧ i ≤ LS.r := ⟨by omega, hir⟩
    rw [hno_st, show LS.trPos (LS.stTr i) = LS.bIdx i by simp [stTr, hcond, trPos]] at hsub
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty] at hsub
    have hgi : LS.gateColOf g = i := hgcol.symm.trans hi_eq.symm
    exact LS.gate_not_mem_Iset_bIdx (by omega) hir hgi
      (hsub (Finset.mem_union_right _ (Finset.mem_union_left _ (LS.mem_exc_slots_iff.mp hg))))
  have hcol_en : LS.trCol (LS.enTr i) = i := by simp [enTr, hir, trCol]
  have hπ'_new : π' ∈ LS.toTruncData.newTerms (LS.enTr i) :=
    LS.mem_newTerms_of_pres (t := LS.enTr i) (by rw [hcol_en]; omega) hπ'_pres
      (by rw [hcol_en]; exact hπ'_not_st)
  rw [← hi_eq]
  exact ⟨π', hπ'_new, hdec1, hdec2, hdec3.trans (by simp)⟩

lemma td_replace {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (t : LS.TrIdx) (ht : i0 ≤ LS.trCol t) (π : LS.Term) (hπ : π ∈ LS.toTruncData.newTerms t)
    (o₀ : LS.LPath (LS.endOf (i0 - 1))) (l : List (LS.LPath (LS.endOf (i0 - 1))))
    (hl : l.length = (LS.termDecomp (LS.endOf (i0 - 1)) π).2.1.length)
    (h0s : o₀.u = ⟨0, LS.zero_mem_KeyNodes⟩) (h0t : o₀.v = (LS.termDecomp (LS.endOf (i0 - 1)) π).1.v)
    (hlk : ∀ k (h : k < l.length),
      (l[k]'h).u = ((LS.termDecomp (LS.endOf (i0 - 1)) π).2.1[k]'(by omega)).2.u ∧
      (l[k]'h).v = ((LS.termDecomp (LS.endOf (i0 - 1)) π).2.1[k]'(by omega)).2.v) :
    ∃ π' ∈ LS.toTruncData.newTerms t,
      (LS.termDecomp (LS.endOf (i0 - 1)) π').1 = o₀ ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.1 =
        ((LS.termDecomp (LS.endOf (i0 - 1)) π).2.1.map Prod.fst).zip l ∧
      (LS.termDecomp (LS.endOf (i0 - 1)) π').2.2 = (LS.termDecomp (LS.endOf (i0 - 1)) π).2.2 := by
  let k₀ := LS.endOf (i0 - 1)
  set S_hi := π.1.2.filter (fun g => g.1 ∉ P.Iset k₀)
  obtain ⟨seg0, hseg0⟩ : ∃ s, s = (LS.termDecomp k₀ π).2.1 := ⟨_, rfl⟩
  obtain ⟨seg', hseg'⟩ : ∃ s, s = (seg0.map Prod.fst).zip l := ⟨_, rfl⟩
  have hl' : l.length = seg0.length := by rw [hseg0]; exact hl
  have hlk' : ∀ k (h : k < l.length),
      (l[k]'h).u = (seg0[k]'(by omega)).2.u ∧ (l[k]'h).v = (seg0[k]'(by omega)).2.v := by
    cases hseg0; exact hlk
  have hseg0_head : ∀ h : 0 < seg0.length, (seg0[0]'h).1.u = (LS.termDecomp k₀ π).1.v := by
    cases hseg0; exact LS.td_seg_head k₀ π
  have hseg0_in : ∀ b ∈ seg0, b.1.v = b.2.u := by
    cases hseg0; exact LS.td_seg_in k₀ π
  have hseg0_next : ∀ k (hk : k + 1 < seg0.length),
      (seg0[k]'(by omega)).2.v = (seg0[k + 1]'hk).1.u := by
    cases hseg0; exact LS.td_seg_next k₀ π
  have hseg0_last : (seg0.getLast?.map (fun b => b.2.v)).getD (LS.termDecomp k₀ π).1.v =
      ⟨P.C.N, LS.N_mem_KeyNodes⟩ := by
    cases hseg0; exact LS.td_seg_last k₀ π
  have hlen_seg : seg'.length = seg0.length := by
    rw [hseg', List.length_zip, List.length_map, hl', min_self]
  have hget_seg' : ∀ k (hk : k < seg0.length),
      seg'[k]'(by omega) = ((seg0[k]'hk).1, l[k]'(by omega)) := by
    intro k hk
    have h1 : seg'[k]'(by omega) = ((seg0.map Prod.fst).zip l)[k]'(by rw [← hseg']; omega) := by
      cases hseg'; rfl
    rw [h1, List.getElem_zip, List.getElem_map]
  have hhead' : ∀ h : 0 < seg'.length, (seg'[0]'h).1.u = o₀.v := by
    intro h
    have h0 : 0 < seg0.length := by omega
    rw [hget_seg' 0 h0, h0t]
    exact hseg0_head h0
  have hin' : ∀ b ∈ seg', b.1.v = b.2.u := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    have hk' : k < seg0.length := by omega
    rw [hget_seg' k hk']
    dsimp only
    rw [(hlk' k (by omega)).1]
    exact hseg0_in (seg0[k]'hk') (List.getElem_mem hk')
  have hnext' : ∀ k (hk : k + 1 < seg'.length), (seg'[k]'(by omega)).2.v = (seg'[k + 1]'hk).1.u := by
    intro k hk
    have hk1 : k + 1 < seg0.length := by omega
    rw [hget_seg' k (by omega), hget_seg' (k + 1) hk1]
    dsimp only
    rw [(hlk' k (by omega)).2]
    exact hseg0_next k hk1
  have hlast' : (seg'.getLast?.map (fun b => b.2.v)).getD o₀.v = ⟨P.C.N, LS.N_mem_KeyNodes⟩ := by
    by_cases he : seg' = []
    · have hse : seg0 = [] := by
        cases hs : seg0 with
        | nil => rfl
        | cons _ _ => rw [hs] at hlen_seg; rw [he] at hlen_seg; simp at hlen_seg
      rw [he, h0t]
      rw [hse] at hseg0_last; exact hseg0_last
    · have hne' : seg0 ≠ [] := by intro h; apply he; rw [hseg', h]; rfl
      have hpos' : 0 < seg'.length := List.length_pos_of_ne_nil he
      rw [List.getLast?_eq_some_getLast he]
      have hgl : seg'.getLast he = seg'[seg'.length - 1]'(by omega) := List.getLast_eq_getElem he
      rw [hgl, hget_seg' (seg'.length - 1) (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [(hlk' (seg'.length - 1) (by omega)).2]
      have hgl2 : seg0[seg'.length - 1]'(by omega) = seg0.getLast hne' := by
        rw [List.getLast_eq_getElem hne']; congr 1; omega
      rw [hgl2]
      rw [List.getLast?_eq_some_getLast hne'] at hseg0_last
      simp only [Option.map_some, Option.getD_some] at hseg0_last
      exact hseg0_last
  obtain ⟨hp_sk, -, hno_st, hpassG_st, -, -⟩ := LS.stitchUp_spec k₀ o₀ seg' h0s hhead' hin' hnext' hlast'
  set hsp := LS.decompDown_spec k₀ π.1.1.1.length ⟨P.C.N, LS.N_mem_KeyNodes⟩ π.1.1.1 le_rfl
    (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2) P.not_inner_N OnLFull.top
  have hlen0 : seg0.length = hsp.choose.length := by
    rw [hseg0]; dsimp only [termDecomp]; rw [List.length_reverse, List.length_map]
  have hseg0_get : ∀ k (hk : k < seg0.length),
      seg0[k]'hk =
        ((hsp.choose[hsp.choose.length - 1 - k]'(by omega)).2,
          (hsp.choose[hsp.choose.length - 1 - k]'(by omega)).1.withShort LS k₀
            (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
            (fun g hg => (Finset.mem_filter.mp hg).2)) := by
    intro k hk
    have hk' : k < ((hsp.choose.map (fun b => (b.2, b.1.withShort LS k₀
        (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
        (fun g hg => (Finset.mem_filter.mp hg).2)))).reverse).length := by
      rw [List.length_reverse, List.length_map]; omega
    have h1 : seg0[k]'hk = ((hsp.choose.map (fun b => (b.2, b.1.withShort LS k₀
        (π.1.2.filter (fun g => g.1 ∈ P.Iset k₀))
        (fun g hg => (Finset.mem_filter.mp hg).2)))).reverse)[k]'hk' := by
      cases hseg0; rfl
    rw [h1]
    exact getElem_reverse_map hsp.choose _ k hk'
  have hShi_pass : ∀ g ∈ S_hi, g.1 ∈ P.passG (LS.stitchUp k₀ o₀ seg') := by
    intro g hg
    obtain ⟨hgπ, hg_hi⟩ := Finset.mem_filter.mp hg
    have hg_p := π.2 g hgπ
    have hl_p : π.1.1.1.getLast? = some 0 :=
      ((P.mem_SkelWalks_iff le_rfl).mp (by rw [← P.Skel_eq_SkelWalks_zero le_rfl]; exact π.1.1.2)).2.1
    rw [← P.passGEdge_eq_passG_of_last_zero hl_p] at hg_p
    rw [hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.1, Finset.mem_union] at hg_p
    rw [hpassG_st, Finset.mem_union]
    rcases hg_p with h0 | hsegs
    · left
      have hu0 : o₀.u = (LS.termDecomp k₀ π).1.u := by rw [h0s, LS.td_os_lp0 k₀ π]
      have h0' : g.1 ∈ P.passGEdge (LS.termDecomp k₀ π).1.w := h0
      exact LS.high_ShortOrdG_preserved hi01 hi0r hg_hi hu0 h0t h0'
    · right
      have hmem_fold : ∀ (ls : List (LS.LPath k₀ × LS.Exc k₀)),
          g.1 ∈ (ls.map (fun b => P.passGEdge b.1.w)).foldr (· ∪ ·) ∅ →
          ∃ b ∈ ls, g.1 ∈ P.passGEdge b.1.w := by
        intro ls; induction ls with
        | nil => intro h; simp at h
        | cons a r ihl =>
          intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
          rcases h with h | h; exact ⟨a, List.mem_cons_self, h⟩
          obtain ⟨b, hb, hgb⟩ := ihl h; exact ⟨b, List.mem_cons_of_mem _ hb, hgb⟩
      obtain ⟨b', hb', hgb'⟩ := hmem_fold hsp.choose hsegs
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hb'
      set k := hsp.choose.length - 1 - m
      have hk_lt : k < seg0.length := by omega
      have hgb_orig : g.1 ∈ P.passGEdge (seg0[k]'hk_lt).2.w := by
        rw [hseg0_get k hk_lt]
        have hget_eq : hsp.choose[hsp.choose.length - 1 - k]'(by omega) = hsp.choose[m]'hm := by
          congr 1; omega
        change g.1 ∈ P.passGEdge (hsp.choose[hsp.choose.length - 1 - k]'(by omega)).1.w
        rw [hget_eq]
        exact hgb'
      have hgb_new : g.1 ∈ P.passGEdge (l[k]'(by omega)).w :=
        LS.high_ShortOrdG_preserved hi01 hi0r hg_hi (hlk' k (by omega)).1 (hlk' k (by omega)).2 hgb_orig
      have hmem_fold2 : ∀ (ls : List (LS.Exc k₀ × LS.LPath k₀)),
          (∃ b ∈ ls, g.1 ∈ P.passGEdge b.2.w) →
          g.1 ∈ (ls.map (fun b => P.passGEdge b.2.w)).foldr (· ∪ ·) ∅ := by
        intro ls; induction ls with
        | nil => rintro ⟨_, h, _⟩; simp at h
        | cons a r ihl =>
          rintro ⟨b, hb, hgb⟩; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hb with rfl | hb'; exact Or.inl hgb; exact Or.inr (ihl ⟨b, hb', hgb⟩)
      exact hmem_fold2 seg' ⟨seg'[k]'(by omega), List.getElem_mem (by omega),
        by rw [hget_seg' k hk_lt]; exact hgb_new⟩
  obtain ⟨π', hπ'_w, hπ'_S, hπ'_Shi, hdec1, hdec2, hdec3⟩ := LS.exists_term_of_stitchUp k₀ o₀ seg' S_hi
    h0s hhead' hin' hnext' hlast' (fun g hg => (Finset.mem_filter.mp hg).2) hShi_pass
  obtain ⟨hπ_pres, hπ_not_st⟩ := LS.mem_presTr_of_newTerms (by omega) hπ
  have hk0_le_t : k₀ ≤ LS.trPos t := by
    have h1 : k₀ = LS.aIdx i0 := by dsimp only [k₀]; unfold endOf; rw [if_neg (by omega)]; congr 1; omega
    have h2 : LS.aIdx i0 < LS.bIdx i0 := LS.haIdx_lt_bIdx i0 hi01 hi0r
    have h3 : LS.bIdx i0 ≤ LS.trPos t := (LS.trPos_col_iff t hi01 hi0r).mpr ht
    omega
  have hk0_le_st : k₀ ≤ LS.trPos (LS.stTr (LS.trCol t)) := by
    have h1 : k₀ = LS.aIdx i0 := by dsimp only [k₀]; unfold endOf; rw [if_neg (by omega)]; congr 1; omega
    have h2 : LS.aIdx i0 < LS.bIdx i0 := LS.haIdx_lt_bIdx i0 hi01 hi0r
    have hcond : 1 ≤ LS.trCol t ∧ LS.trCol t ≤ LS.r := ⟨by omega, LS.trCol_le t⟩
    have h3 : LS.bIdx i0 ≤ LS.bIdx (LS.trCol t) := by
      rcases eq_or_lt_of_le ht with heq | hlt
      · rw [heq]
      · have ha := LS.hbIdx_le_next i0 hi01 (by omega)
        have hb : LS.aIdx (i0 + 1) ≤ LS.aIdx (LS.trCol t) := by
          rcases eq_or_lt_of_le (show i0 + 1 ≤ LS.trCol t by omega) with heq' | hlt'
          · rw [heq']
          · exact (LS.haIdx_strict (i0 + 1) (LS.trCol t) (by omega) hlt' (LS.trCol_le t)).le
        have hc' := LS.haIdx_lt_bIdx (LS.trCol t) (by omega) (LS.trCol_le t)
        omega
    rw [show LS.trPos (LS.stTr (LS.trCol t)) = LS.bIdx (LS.trCol t) by simp [stTr, hcond, trPos]]
    omega
  have hπ_exc_sub : ∀ b ∈ seg', P.passNonOrdF b.1.w ⊆ P.Iset (LS.trPos t) := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    have hk' : k < seg0.length := by omega
    rw [hget_seg' k hk', hseg0_get k hk']
    dsimp only
    intro g hg
    apply (LS.mem_presTr_iff.mp hπ_pres).1
    rw [hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1]; apply Finset.mem_union_right
    have hfold : ∀ (ls : List (LS.LPath k₀ × LS.Exc k₀)) (b' : LS.LPath k₀ × LS.Exc k₀), b' ∈ ls →
        g ∈ P.passNonOrdF b'.2.w →
        g ∈ (ls.map (fun x => P.passNonOrdF x.1.w ∪ P.passNonOrdF x.2.w)).foldr (· ∪ ·) ∅ := by
      intro ls b'; induction ls with
      | nil => intro h; simp at h
      | cons a r ihl =>
        intro h hg'; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp h with rfl | h'; exact Or.inl (Or.inr hg'); exact Or.inr (ihl h' hg')
    exact hfold hsp.choose _ (List.getElem_mem (by omega)) hg
  have hπ'_pres : π' ∈ LS.presTr t := by
    rw [LS.mem_presTr_iff]
    refine ⟨?_, ?_⟩
    · rw [hπ'_w, hno_st, Finset.union_subset_iff]
      refine ⟨o₀.2.2.2.1.trans (P.Iset_mono hk0_le_t), ?_⟩
      have hfold : ∀ (ls : List (LS.Exc k₀ × LS.LPath k₀)),
          (∀ b ∈ ls, P.passNonOrdF b.1.w ⊆ P.Iset (LS.trPos t)) →
          (ls.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ ⊆ P.Iset (LS.trPos t) := by
        intro ls; induction ls with
        | nil => intro _; exact Finset.empty_subset _
        | cons a r ihl =>
          intro hall; simp only [List.map_cons, List.foldr_cons]
          rw [Finset.union_subset_iff, Finset.union_subset_iff]
          exact ⟨⟨hall a List.mem_cons_self, a.2.2.2.2.1.trans (P.Iset_mono hk0_le_t)⟩,
            ihl (fun b hb => hall b (List.mem_cons_of_mem _ hb))⟩
      exact hfold seg' hπ_exc_sub
    · intro g hg
      rcases hπ'_S g hg with h0 | ⟨b, -, hgb⟩ | hhi
      · exact P.Iset_mono hk0_le_t (o₀.2.2.2.2 g h0).2
      · exact P.Iset_mono hk0_le_t (b.2.2.2.2.2 g hgb).2
      · exact (LS.mem_presTr_iff.mp hπ_pres).2 g (Finset.mem_filter.mp hhi).1
  have hπ'_not_st : π' ∉ LS.presTr (LS.stTr (LS.trCol t)) := by
    intro hst
    apply hπ_not_st
    rw [LS.mem_presTr_iff]
    refine ⟨?_, ?_⟩
    · rw [hsp.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1, Finset.union_subset_iff]
      refine ⟨hsp.choose_spec.choose.2.2.2.1.trans (P.Iset_mono hk0_le_st), ?_⟩
      intro g hg
      have hmem_fold : ∀ (ls : List (LS.LPath k₀ × LS.Exc k₀)),
          g ∈ (ls.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ →
          ∃ b ∈ ls, g ∈ P.passNonOrdF b.1.w ∨ g ∈ P.passNonOrdF b.2.w := by
        intro ls; induction ls with
        | nil => intro h; simp at h
        | cons a r ihl =>
          intro h; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
          rcases h with (h1 | h2) | h3
          · exact ⟨a, List.mem_cons_self, Or.inl h1⟩
          · exact ⟨a, List.mem_cons_self, Or.inr h2⟩
          · obtain ⟨b, hb, hgb⟩ := ihl h3; exact ⟨b, List.mem_cons_of_mem _ hb, hgb⟩
      obtain ⟨b', hb', hgb⟩ := hmem_fold hsp.choose hg
      rcases hgb with hL | hE
      · exact P.Iset_mono hk0_le_st (b'.1.2.2.2.1 hL)
      · apply (LS.mem_presTr_iff.mp hst).1
        rw [hπ'_w, hno_st]; apply Finset.mem_union_right
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hb'
        set k := hsp.choose.length - 1 - m
        have hk_lt : k < seg0.length := by omega
        have hbe : (seg0[k]'hk_lt).1 = (hsp.choose[m]'hm).2 := by
          rw [hseg0_get k hk_lt]
          have hget_eq : hsp.choose[hsp.choose.length - 1 - k]'(by omega) = hsp.choose[m]'hm := by
            congr 1; omega
          change (hsp.choose[hsp.choose.length - 1 - k]'(by omega)).2 = (hsp.choose[m]'hm).2
          rw [hget_eq]
        have hmem_fold2 : ∀ (ls : List (LS.Exc k₀ × LS.LPath k₀)),
            (∃ b ∈ ls, g ∈ P.passNonOrdF b.1.w) →
            g ∈ (ls.map (fun b => P.passNonOrdF b.1.w ∪ P.passNonOrdF b.2.w)).foldr (· ∪ ·) ∅ := by
          intro ls; induction ls with
          | nil => rintro ⟨_, h, _⟩; simp at h
          | cons a r ihl =>
            rintro ⟨b, hb, hgb⟩; simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hb with rfl | hb'; exact Or.inl (Or.inl hgb); exact Or.inr (ihl ⟨b, hb', hgb⟩)
        exact hmem_fold2 seg' ⟨seg'[k]'(by omega), List.getElem_mem (by omega),
          by rw [hget_seg' k hk_lt]; dsimp only; rw [hbe]; exact hE⟩
    · intro g hg
      by_cases hgI : g.1 ∈ P.Iset k₀
      · exact P.Iset_mono hk0_le_st hgI
      · exact (LS.mem_presTr_iff.mp hst).2 g (hπ'_Shi g (Finset.mem_filter.mpr ⟨hg, hgI⟩))
  have hdec2' : (LS.termDecomp k₀ π').2.1 = ((LS.termDecomp k₀ π).2.1.map Prod.fst).zip l := by
    rw [hdec2, hseg', hseg0]
  exact ⟨π', LS.mem_newTerms_of_pres (by omega) hπ'_pres hπ'_not_st, hdec1, hdec2', hdec3⟩

lemma td_sh_run {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (i j : ℕ) (hj : j < LS.nrunFun i) (π : LS.Term) (hπ : π ∈ LS.presTr (LS.runTr i j))
    (x : LS.TrIdx × ℕ) (hx : x ∈ (LS.termDecomp (LS.endOf (i0 - 1)) π).2.2)
    (hcol : LS.trCol x.1 = i) :
    x.1 = LS.stTr i ∨ ∃ j' < j, x.1 = LS.runTr i j' := by
  dsimp only [termDecomp] at hx
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hg2, hg_hi⟩ := Finset.mem_filter.mp hg
  have hsp := LS.shPair_spec hi01 hi0r g hg_hi
  rcases hpair : LS.shPair g with ⟨t', d⟩
  rw [hpair] at hsp hcol
  dsimp only at hsp hcol ⊢
  have hci : LS.colOf (LS.shIdx g) = i := hsp.2.1.symm.trans hcol
  have hq_lt : LS.shIdx g < LS.runPos i j := by
    have := (LS.sh_mem_Iset_iff g (LS.trPos_le_nF (LS.runTr i j))).mp
      ((Finset.mem_filter.mp hπ).2.2 g hg2)
    rwa [LS.trPos_runTr hj] at this
  rcases hsp.2.2.2.1 with hst | ⟨j', hj', hrun⟩
  · left; rwa [hci] at hst
  · right
    rw [hci] at hj' hrun
    refine ⟨j', ?_, hrun⟩
    have hle_q : LS.runPos i j' ≤ LS.shIdx g := by
      have := hsp.2.2.1; rw [hrun, LS.trPos_runTr hj'] at this; exact this
    by_contra hge; push Not at hge
    have := LS.runPos_mono (i := i) hge hj'
    omega

lemma td_sh_en {i0 : ℕ} (hi01 : 1 ≤ i0) (hi0r : i0 ≤ LS.r)
    (i : ℕ) (π : LS.Term)
    (x : LS.TrIdx × ℕ) (hx : x ∈ (LS.termDecomp (LS.endOf (i0 - 1)) π).2.2)
    (hcol : LS.trCol x.1 = i) :
    x.1 = LS.stTr i ∨ ∃ j' < LS.nrunFun i, x.1 = LS.runTr i j' := by
  dsimp only [termDecomp] at hx
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
  have hsp := LS.shPair_spec hi01 hi0r g (Finset.mem_filter.mp hg).2
  have hci : LS.colOf (LS.shIdx g) = i := hsp.2.1.symm.trans hcol
  rw [hci] at hsp
  exact hsp.2.2.2.1

/-! ## 二、总装：`mkPathData : S58.PathData LS.toTruncData S5.i0` -/

/-- 由 `LongStr` 及第 5 节输出 `S5 : LS.Sec5Out` 构造 `PathData LS.toTruncData S5.i0`。 -/
noncomputable def mkPathData (hc : P.c = Scholz.c) (hK : P.K = Scholz.K) (S5 : LS.Sec5Out) :
    S58.PathData LS.toTruncData S5.i0 := by
  classical
  set i0 := S5.i0
  have hi02 : 2 ≤ i0 := S5.hi02
  have hi01 : 1 ≤ i0 := by omega
  have hi0r : i0 ≤ LS.r := S5.hi0r
  have hTr : LS.toTruncData.r = LS.r := rfl
  set k₀ := LS.endOf (i0 - 1) with hk₀_def
  have hF16 := LS.sixteen_le_F
  have hG16 : 16 ≤ LS.Gstar := le_trans hF16 (by
    rw [← LS.Rs_zero, ← LS.Rs_20]; exact LS.Rs_mono (Nat.zero_le 20))
  have hDet_lt_R5 := LS.hiDetBound_lt_R5 hK
  have hDet_pos : (1 : ℤ) ≤ S58.hiDetBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) := by
    unfold S58.hiDetBound S58.hiMatBound
    have h1 : (1 : ℤ) ≤ ((Fintype.card (Option LS.toTruncData.σ)).factorial : ℤ) := by
      exact_mod_cast Nat.factorial_pos _
    have h2 : (1 : ℤ) ≤ (Fintype.card (Option LS.toTruncData.σ) : ℤ) := by
      exact_mod_cast Fintype.card_pos (α := Option LS.toTruncData.σ)
    have h3 : (1 : ℤ) ≤ LS.toTruncData.Hc (LS.Rs 3) := LS.toTruncData.one_le_Hc
    have h4 : (1 : ℤ) ≤ max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ))) := le_max_left _ _
    have h5 : (1 : ℤ) ≤ (Fintype.card (Option LS.toTruncData.σ) : ℤ) * LS.toTruncData.Hc (LS.Rs 3) *
        max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ))) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h3) h4
    have h6 : (1 : ℤ) ≤ ((Fintype.card (Option LS.toTruncData.σ) : ℤ) * LS.toTruncData.Hc (LS.Rs 3) *
        max 1 (max (LS.Rs 3 : ℤ) (4 * (LS.Rs 1 : ℤ)))) ^ Fintype.card (Option LS.toTruncData.σ) :=
      one_le_pow₀ h5
    exact one_le_mul_of_one_le_of_one_le h1 h6
  have hcard_lt_R1 : Fintype.card (Option LS.Sym) + 1 ≤ LS.Rs 1 := by
    have h1 := LS.card_Option_Sym_lt hK
    have h2 : LS.F ^ 3 < LS.Rs 1 := by
      rw [LS.Rs_succ 0, LS.Rs_zero]
      exact lt_trans Nat.lt_two_pow_self (two_pow_lt_E (Nat.pow_lt_pow_right (by omega) (by norm_num : 3 < 20)))
    omega
  have hP_card_eq : (Finset.univ.filter (fun g : PGate P => g.1 ∈ LS.P_set)).card = LS.P_set.card := by
    apply Finset.card_bij (fun g _ => g.1)
    · intro g hg; exact (Finset.mem_filter.mp hg).2
    · intro g₁ _ g₂ _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, LS.P_set_sub_NonOrdF hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hmid_lt : LS.mkL i0 + 1 < LS.mkR i0 := by
    have hsp := LS.mk_span_eq hi01 hi0r
    have hBi : 2 ^ 16 ≤ LS.Bi i0 := le_trans (Nat.pow_le_pow_right (by norm_num) hG16)
      (le_trans (Nat.le_mul_of_pos_right _ (LS.hAi_pos i0 hi01 (by omega)))
        (LS.two_pow_Gstar_mul_Ai_le_Bi hi01 hi0r))
    have hstep : P.C.h 10 (LS.mkL i0 + 1) ≤ P.C.h 10 (LS.mkL i0) + 1 := P.h_succ_le' (LS.mkL i0)
    by_contra hge; push Not at hge
    have hm := P.C.h_mono 10 hge
    omega
  exact
    { Rr := LS.Rs 3
      Rc := LS.Rs 1
      R2 := LS.Rs 2
      R6 := LS.Rs 6
      R7 := LS.Rs 7
      R9 := LS.Rs 8
      R12 := LS.Rs 9
      Rfar := LS.Rs 2
      Gstar := LS.Gstar
      hRr_pos := le_trans (by norm_num) (LS.sixteen_le_Rs 3)
      hRc_pos := le_trans (by norm_num) (LS.sixteen_le_Rs 1)
      hR2_pos := le_trans (by norm_num) (LS.sixteen_le_Rs 2)
      hR6_pos := le_trans (by norm_num) (LS.sixteen_le_Rs 6)
      hR7_pos := le_trans (by norm_num) (LS.sixteen_le_Rs 7)
      hR9_pos := le_trans (by norm_num) (LS.sixteen_le_Rs 8)
      hR12_pos := LS.sixteen_le_Rs 9
      hHi_R6 := by
        have h1 : (Fintype.card (Option LS.Sym) + 1) * LS.Rs 5 * LS.Rs 2 < LS.Rs 6 :=
          LS.Rs_cube_lt_succ (le_trans hcard_lt_R1 (LS.Rs_mono (by norm_num))) le_rfl
            (LS.Rs_mono (by norm_num))
        have h1Z : (((Fintype.card (Option LS.Sym) : ℤ) + 1) * (LS.Rs 5 : ℤ) * (LS.Rs 2 : ℤ)) < (LS.Rs 6 : ℤ) := by
          exact_mod_cast h1
        have h2 : ((Fintype.card (Option LS.Sym) : ℤ) + 1) *
            S58.hiDetBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) * (LS.Rs 2 : ℤ) ≤
            ((Fintype.card (Option LS.Sym) : ℤ) + 1) * (LS.Rs 5 : ℤ) * (LS.Rs 2 : ℤ) := by
          apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
          exact mul_le_mul_of_nonneg_left hDet_lt_R5.le (by linarith [Int.natCast_nonneg (Fintype.card (Option LS.Sym))])
        exact lt_of_le_of_lt h2 h1Z
      hHi_R7 := by
        have h1 : 10 * LS.Rs 5 < LS.Rs 6 := LS.Rs_mul_lt_succ (le_trans (by norm_num) (LS.sixteen_le_Rs 5)) le_rfl
        have h2 : LS.Rs 6 ≤ LS.Rs 7 := LS.Rs_mono (by norm_num)
        have h3 : 10 * (LS.Rs 5 : ℤ) < (LS.Rs 7 : ℤ) := by exact_mod_cast lt_of_lt_of_le h1 h2
        linarith
      hHi_G := by
        have h1 : 4 * (Fintype.card (Option LS.Sym) + 1) ≤ LS.Rs 6 := by
          have ha : 4 * LS.Rs 1 < LS.Rs 2 := LS.Rs_mul_lt_succ (le_trans (by norm_num) (LS.sixteen_le_Rs 1)) le_rfl
          have hb : LS.Rs 2 ≤ LS.Rs 6 := LS.Rs_mono (by norm_num)
          omega
        have h2 : LS.Rs 5 + LS.Rs 6 ≤ LS.Rs 7 := by
          have ha : LS.Rs 5 < LS.Rs 6 := LS.Rs_lt (by norm_num)
          have hb : 2 * LS.Rs 6 < LS.Rs 7 := LS.Rs_mul_lt_succ (le_trans (by norm_num) (LS.sixteen_le_Rs 6)) le_rfl
          omega
        have h3 : (4 * (Fintype.card (Option LS.Sym) + 1)) * LS.Rs 5 * (LS.Rs 5 + LS.Rs 6) < LS.Rs 8 :=
          LS.Rs_cube_lt_succ (le_trans h1 (LS.Rs_mono (by norm_num))) (LS.Rs_mono (by norm_num)) h2
        have h4 : LS.Rs 8 < 2 ^ LS.Gstar :=
          lt_trans (by rw [← LS.Rs_20]; exact LS.Rs_lt (by norm_num)) Nat.lt_two_pow_self
        have h4Z : (4 * ((Fintype.card (Option LS.Sym) : ℤ) + 1) * (LS.Rs 5 : ℤ) *
            ((LS.Rs 5 : ℤ) + (LS.Rs 6 : ℤ))) < (2 : ℤ) ^ LS.Gstar := by
          exact_mod_cast lt_trans h3 h4
        have h5 : 4 * ((Fintype.card (Option LS.Sym) : ℤ) + 1) *
            S58.hiDetBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) *
            (S58.hiDetBound LS.toTruncData (LS.Rs 3) (LS.Rs 1) + (LS.Rs 6 : ℤ)) ≤
            4 * ((Fintype.card (Option LS.Sym) : ℤ) + 1) * (LS.Rs 5 : ℤ) * ((LS.Rs 5 : ℤ) + (LS.Rs 6 : ℤ)) := by
          have hc_nn : (0 : ℤ) ≤ 4 * ((Fintype.card (Option LS.Sym) : ℤ) + 1) := by
            linarith [Int.natCast_nonneg (Fintype.card (Option LS.Sym))]
          apply mul_le_mul _ (by linarith) (by linarith [Int.natCast_nonneg (LS.Rs 6)])
            (mul_nonneg hc_nn (Int.natCast_nonneg _))
          exact mul_le_mul_of_nonneg_left hDet_lt_R5.le hc_nn
        exact lt_of_le_of_lt h5 h4Z
      hR7_R9 := LS.Rs_mul_lt_succ (le_trans (by norm_num) (LS.sixteen_le_Rs 7)) le_rfl
      hR7_R12 := le_trans (LS.Rs_mul_lt_succ (le_trans (by norm_num) (LS.sixteen_le_Rs 7)) le_rfl).le
        (LS.Rs_mono (by norm_num))
      hR6_G := lt_trans (LS.Rs_mul_lt_succ (LS.Rs_mono (by norm_num)) le_rfl)
        (lt_trans (by rw [← LS.Rs_20]; exact LS.Rs_lt (by norm_num)) Nat.lt_two_pow_self)
      hR7_G := lt_trans (LS.Rs_cube_lt_succ (le_trans (by norm_num) (LS.sixteen_le_Rs 8))
          (LS.Rs_mono (by norm_num)) le_rfl)
        (lt_trans (by rw [← LS.Rs_20]; exact LS.Rs_lt (by norm_num)) Nat.lt_two_pow_self)
      hRfar_G := lt_trans (LS.Rs_mul_lt_succ (LS.Rs_mono (by norm_num)) le_rfl)
        (lt_trans (by rw [← LS.Rs_20]; exact LS.Rs_lt (by norm_num)) Nat.lt_two_pow_self)
      hAi0_pos := by
        change 1 ≤ LS.symVal (LS.ASym i0)
        rw [LS.symVal_ASym hi01 (by omega)]
        exact_mod_cast LS.hAi_pos i0 hi01 (by omega)
      hBs_le_Ai0 := fun s hs1 hsi0 => by
        change LS.symVal (LS.BSym s) ≤ LS.symVal (LS.ASym i0)
        rw [LS.symVal_BSym hs1 (by omega), LS.symVal_ASym hi01 (by omega)]
        exact_mod_cast LS.Bi_mono_le_Ai hs1 hsi0 (by omega)
      hBi0_ge := by
        change (2 : ℤ) ^ LS.Gstar * LS.symVal (LS.ASym i0) ≤ LS.symVal (LS.BSym i0)
        rw [LS.symVal_ASym hi01 (by omega), LS.symVal_BSym hi01 hi0r]
        exact_mod_cast LS.two_pow_Gstar_mul_Ai_le_Bi hi01 hi0r
      hB_step := fun j hj0 hjr => by
        rw [hTr] at hjr
        change (2 : ℤ) ^ LS.Gstar * LS.symVal (LS.BSym j) ≤ LS.symVal (LS.BSym (j + 1))
        rw [LS.symVal_BSym (by omega) (by omega), LS.symVal_BSym (by omega) (by omega)]
        exact_mod_cast LS.two_pow_Gstar_mul_Bi_le_Bi_succ (by omega) hjr
      -- 一、节点与层高
      Node := LS.PNode
      pos := Subtype.val
      pos_inj := Subtype.val_injective
      src := ⟨0, LS.zero_mem_KeyNodes⟩
      snk := ⟨P.C.N, LS.N_mem_KeyNodes⟩
      pos_src := fun _ => Nat.zero_le _
      pos_snk := fun x => LS.KeyNodes_le_N x.2
      ht := fun x => (P.C.h 10 x.1 : ℤ)
      ht_mono := fun x y hxy => by exact_mod_cast P.C.h_mono 10 hxy
      hZ := fun x => LS.toTruncData.e (Sym.symH x)
      hZ_val := fun x => by
        unfold S58.TruncData.e; rw [S58.evZ_single]; rfl
      hZ_coef := fun x o => by
        unfold S58.TruncData.e; rw [Pi.single_apply]
        have h1 : (1 : ℤ) ≤ (LS.Rs 1 : ℤ) := by exact_mod_cast le_trans (by norm_num) (LS.sixteen_le_Rs 1)
        split_ifs <;> simp [h1]
      -- 二、标记与中点
      mkL := fun j => (LS.mkInNode j).1
      mkR := fun j => (LS.mkOutNode j).1
      mk_lt := LS.mkInNode_lt_mkOutNode
      mkIn := LS.mkInNode
      mkOut := LS.mkOutNode
      pos_mkIn := fun _ => rfl
      pos_mkOut := fun _ => rfl
      mk_disj := fun j j' hj1 hjr hj1' hjr' hne => by
        rw [hTr] at hjr hjr'
        rw [LS.mkInNode_val hj1 hjr, LS.mkOutNode_val hj1 hjr,
          LS.mkInNode_val hj1' hjr', LS.mkOutNode_val hj1' hjr']
        exact LS.mk_disj hj1 hjr hj1' hjr' hne
      hiMk_span := fun j hji0 hjr x y h1 h2 => by
        rw [hTr] at hjr
        rw [LS.mkInNode_val (by omega) hjr] at h1
        rw [LS.mkOutNode_val (by omega) hjr] at h2
        change LS.symVal (LS.BSym i0) ≤ 2 * ((P.C.h 10 y.1 : ℤ) - (P.C.h 10 x.1 : ℤ)) + 2
        rw [LS.symVal_BSym hi01 hi0r]
        have hsp := LS.mk_span_eq (by omega : 1 ≤ j) hjr
        have hBi_le : LS.Bi i0 ≤ LS.Bi j :=
          le_trans (LS.Bi_mono_le_Ai hi01 hji0 (by omega))
            (by rw [LS.hBi_eq j (by omega) hjr]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
        have hmk_h : P.C.h 10 (LS.mkL j) ≤ P.C.h 10 (LS.mkR j) :=
          P.C.h_mono 10 (LS.mkL_lt_mkR (by omega) hjr).le
        have hm1 := P.C.h_mono 10 h1
        have hm2 := P.C.h_mono 10 h2
        omega
      midPos := LS.mkL i0 + 1
      midHt := (P.C.h 10 (LS.mkL i0 + 1) : ℤ)
      mid_in := by
        rw [LS.mkInNode_val hi01 hi0r, LS.mkOutNode_val hi01 hi0r]
        exact ⟨by omega, hmid_lt⟩
      midHt_between := fun x y hx hy => ⟨by exact_mod_cast P.C.h_mono 10 hx, by exact_mod_cast P.C.h_mono 10 hy⟩
      -- 三、门、小槽、𝒫、𝒟、Xh
      Gate := PGate P
      head := fun g => ⟨g.1, LS.Special_sub_KeyNodes (P.NonOrdF_mem_Special g.2)⟩
      head_inj := fun g₁ g₂ h => Subtype.ext (congrArg (fun x : LS.PNode => x.1) h)
      sparent := fun g => ⟨P.C.sp g.1, LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩
      sparent_lt := fun g => by
        obtain ⟨h0, hN⟩ := ((P.C.mem_Fset).mp ((P.mem_NonOrdF).mp g.2).1).1
        exact P.C.sp_lt h0 hN
      span := fun g =>
        LS.toTruncData.e (Sym.symH ⟨g.1, LS.Special_sub_KeyNodes (P.NonOrdF_mem_Special g.2)⟩) -
        LS.toTruncData.e (Sym.symH ⟨P.C.sp g.1, LS.sp_mem_KeyNodes (P.NonOrdF_mem_Special g.2)⟩)
      span_val := fun g => by
        unfold S58.TruncData.e; rw [S58.evZ_sub, S58.evZ_single, S58.evZ_single]; rfl
      span_coef := fun g o => by
        have h2 : (2 : ℤ) ≤ (LS.Rs 1 : ℤ) := by exact_mod_cast le_trans (by norm_num) (LS.sixteen_le_Rs 1)
        unfold S58.TruncData.e; simp only [Pi.sub_apply, Pi.single_apply]
        split_ifs <;> simp <;> omega
      gateCol := LS.gateColOf
      gateCol_le := LS.gateColOf_le
      μ := fun g => (Icc 1 LS.r).filter (fun j => P.C.sp g.1 ≤ LS.mkL j ∧ LS.mkR j ≤ g.1)
      μ_iff := fun g j => by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rw [LS.mkInNode_val h1 h2, LS.mkOutNode_val h1 h2]
          exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          rw [hTr] at h2
          rw [LS.mkInNode_val h1 h2] at h3
          rw [LS.mkOutNode_val h1 h2] at h4
          exact ⟨⟨h1, h2⟩, h3, h4⟩
      P := Finset.univ.filter (fun g : PGate P => g.1 ∈ LS.P_set)
      D := Finset.univ.filter (fun g : PGate P => g.1 ∈ LS.D_set k₀)
      P_sub_D := fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hg).2)⟩
      μ_P := fun g ⟨j, hj⟩ => by
        obtain ⟨hjI, h1, h2⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hjI
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, LS.cross_mem_P_set g.2 hj1 hjr h1 h2⟩
      head_inj_notD := fun g₁ g₂ h1 h2 hne => by
        have hFR : ∀ g : PGate P, g ∉ Finset.univ.filter (fun g : PGate P => g.1 ∈ LS.D_set k₀) →
            g.1 ∈ LS.FreeRem := by
          intro g hg
          have hnd : g.1 ∉ LS.D_set k₀ := fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          unfold D_set at hnd
          have hnP : g.1 ∉ LS.P_set := fun h => hnd (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hnE : g.1 ∉ LS.ExcFree := fun h => hnd (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨((P.mem_NonOrdF).mp g.2).1, hnP⟩, hnE⟩
        have hne' : g₁.1 ≠ g₂.1 := fun h => hne (Subtype.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl (LS.FreeRem_disj (LS.FreeRem_sub_Free (hFR g₁ h1)) (hFR g₂ h2) hlt)
        · exact Or.inr (LS.FreeRem_disj (LS.FreeRem_sub_Free (hFR g₂ h2)) (hFR g₁ h1) hgt)
      selP := fun π => Finset.univ.filter (fun g : PGate P => g.1 ∈ P.passNonOrdF π.1.1.1 ∩ LS.P_set)
      selP_sub := fun π g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp (Finset.mem_filter.mp hg).2).2⟩
      hmiss := fun π j hj1 hjr => LS.td_hmiss π hj1 hjr
      hD := fun hP22 => by
        rw [hP_card_eq] at hP22
        have hle : (Finset.univ.filter (fun g : PGate P => g.1 ∈ LS.D_set k₀)).card ≤ (LS.D_set k₀).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun g hg => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2)
            (fun _ _ _ _ h => Subtype.ext h)
        exact le_trans (by exact_mod_cast hle) (LS.card_D_set_le hc hK hP22 k₀)
      Xh := Finset.univ.filter (fun x : LS.PNode => x.1 ∈ LS.Xh_set k₀)
      hXh_card := fun hP22 => by
        rw [hP_card_eq] at hP22
        have hle : (Finset.univ.filter (fun x : LS.PNode => x.1 ∈ LS.Xh_set k₀)).card ≤ (LS.Xh_set k₀).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
            (fun _ _ _ _ h => Subtype.ext h)
        exact le_trans (by exact_mod_cast hle) (LS.card_Xh_set_le hc hK hP22 k₀)
      -- 四、𝓛-子路径
      Ω := LS.LPath k₀
      os := LPath.u
      ot := LPath.v
      dl := LPath.dl
      os_le_ot := LPath.u_le_v
      dl_self := LPath.dl_self
      dl_coef := LPath.dl_coef hK
      dl_val := fun o => by
        change |S58.evZ LS.symVal o.dl| ≤ (LS.Rs 2 : ℤ) * LS.symVal (LS.ASym i0)
        rw [LS.symVal_ASym hi01 (by omega)]
        exact o.dl_val hi01 hi0r hK
      os_out := fun o j => LS.not_in_mk_of_not_inner o.u_Lconn.1 j
      ot_out := fun o j => LS.not_in_mk_of_not_inner o.2.1 j
      concat := LPath.concat_exists
      Mand := fun u w v => ∀ o : LS.LPath k₀, o.u = u → o.v = v → w.1 ∈ o.w
      split := fun u w v hM o hu hv => by subst hu; subst hv; exact o.split_at w (hM o rfl rfl)
      mand_mk := fun j hj1 hjr o h1 h2 => by
        rw [hTr] at hjr
        rw [LS.mkInNode_val hj1 hjr] at h1
        rw [LS.mkOutNode_val hj1 hjr] at h2
        constructor
        · intro o' hu hv
          rw [LS.mkInNode_val hj1 hjr]
          exact (LS.LPath_mand_mk S5 hj1 hjr o' (hu.symm ▸ h1) (hv.symm ▸ h2)).1
        · intro o' hu hv
          rw [LS.mkOutNode_val hj1 hjr]
          exact (LS.LPath_mand_mk S5 hj1 hjr o' (hu.symm ▸ h1) (hv.symm ▸ h2)).2
      Lconn := fun x => ¬ P.Inner x.1 ∧ P.OnLFull k₀ x.1
      Lconn_src := ⟨by rintro ⟨g, hg, h1, _⟩; change P.C.sp g < 0 at h1; omega,
        P.mem_BigWalk_OnLFull P.zero_mem_BigWalk⟩
      Lconn_snk := ⟨P.not_inner_N, OnLFull.top⟩
      Lsrc := fun u hu => by
        have hw : P.bigSkel u.1 ∈ P.SkelWalks u.1 0 := by
          rw [← P.Skel_eq_SkelWalks_zero (LS.KeyNodes_le_N u.2)]
          exact P.bigSkel_mem_Skel u.1 (LS.KeyNodes_le_N u.2) hu.1
        refine ⟨⟨⟨⟨0, LS.zero_mem_KeyNodes⟩, u, ⟨P.bigSkel u.1, hw⟩, ∅⟩,
          hu.1, hu.2, by rw [P.bigSkel_passNonOrdF u.1 (LS.KeyNodes_le_N u.2) hu.1]; exact Finset.empty_subset _,
          by simp⟩, rfl, rfl⟩
      Lsnk := fun u hu => by
        obtain ⟨w, hw, hno⟩ := P.exists_Lwalk_of_OnLFull hu.2 hu.1
        exact ⟨⟨⟨u, ⟨P.C.N, LS.N_mem_KeyNodes⟩, ⟨w, hw⟩, ∅⟩, P.not_inner_N, OnLFull.top, hno, by simp⟩, rfl, rfl⟩
      Lpath_far := fun u v hu hv huv hfar => by
        change (LS.Rs 2 : ℤ) * LS.symVal (LS.ASym i0) < (P.C.h 10 v.1 : ℤ) - (P.C.h 10 u.1 : ℤ) at hfar
        rw [LS.symVal_ASym hi01 (by omega)] at hfar
        have hbad : (P.LBadLayers k₀).card ≤ LS.Rs 2 * LS.Ai i0 := LS.LBadLayers_card_le hi01 hi0r hK
        have hbadZ : ((P.LBadLayers k₀).card : ℤ) ≤ (LS.Rs 2 : ℤ) * (LS.Ai i0 : ℤ) := by exact_mod_cast hbad
        have hmono := P.C.h_mono 10 huv
        have hfar' : (P.LBadLayers k₀).card < P.C.h 10 v.1 - P.C.h 10 u.1 := by omega
        obtain ⟨w, hw, hno⟩ := P.exists_Lwalk_of_far hu.2 hv.2 hu.1 hv.1 hfar'
        exact ⟨⟨⟨u, v, ⟨w, hw⟩, ∅⟩, hv.1, hv.2, hno, by simp⟩, rfl, rfl⟩
      os_L := LPath.u_Lconn
      ot_L := fun o => ⟨o.2.1, o.2.2.1⟩
      dc := LS.toTruncData.e Sym.symNH
      Lfull := fun o hos hot => LS.td_Lfull hi01 hi0r o hos hot
      -- 五、外出段
      Ξ := LS.Exc k₀
      xs := Exc.u
      xt := Exc.v
      xs_lt := Exc.u_lt_v
      xs_L := Exc.u_Lconn
      xt_L := fun ξ => ⟨ξ.2.1, ξ.2.2.1⟩
      xs_out := fun ξ j => LS.not_in_mk_of_not_inner ξ.u_Lconn.1 j
      xt_out := fun ξ j => LS.not_in_mk_of_not_inner ξ.2.1 j
      dx := Exc.dx
      dx_coef := Exc.dx_coef hK
      slots := Exc.slots
      last := Exc.lastGate
      last_mem := Exc.lastGate_mem_slots
      head_last := fun _ => rfl
      excCol := Exc.excCol
      excCol_ge := fun ξ => le_trans (ξ.gateCol_last_ge hi01 hi0r) ξ.gateCol_last_le_excCol
      excCol_le_r := Exc.excCol_le_r
      gateCol_last_ge := fun ξ => ξ.gateCol_last_ge hi01 hi0r
      gateCol_last_le := Exc.gateCol_last_le_excCol
      slots_disj := fun ξ g₁ h1 g₂ h2 hne => ξ.slots_disj h1 h2 hne
      slots_in := fun ξ g hg => ξ.slots_in hg
      slots_D := fun ξ g hg hne => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ξ.slots_D hg hne⟩
      slots_no_skip_not_P := fun ξ hnoskip g hg hgP => by
        have hns : ∀ j, 1 ≤ j → j ≤ LS.r → ∀ g' ∈ ξ.slots, ¬ (P.C.sp g'.1 ≤ LS.mkL j ∧ LS.mkR j ≤ g'.1) :=
          fun j hj1 hjr g' hg' ⟨h1, h2⟩ =>
            hnoskip j hj1 hjr g' hg' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjr⟩, h1, h2⟩)
        exact LS.Exc_slots_no_skip_not_P S5 ξ hns g hg (Finset.mem_filter.mp hgP).2
      intNodes := Exc.intNodes
      intNodes_ht := fun ξ u hu => ξ.intNodes_ht hu
      unique_of_no_Xh := fun ξ₁ ξ₂ hlast _ hnoP₁ hnoP₂ hdisj₁ hdisj₂ =>
        Exc.unique_of_no_Xh hlast
          (fun g hg hgP => hnoP₁ g hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgP⟩))
          (fun g hg hgP => hnoP₂ g hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgP⟩))
          hdisj₁ hdisj₂
      dx_Δ := Exc.dx_Delta
      Δ_slots := Exc.Delta_slots
      skip_iff := fun ξ j hj1 hjr => by
        rw [hTr] at hjr
        rw [LS.mkInNode_val hj1 hjr, LS.mkOutNode_val hj1 hjr, LS.Exc_skip_iff hj1 hjr]
        constructor
        · rintro ⟨g, hg, h1, h2⟩
          exact ⟨g, hg, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjr⟩, h1, h2⟩⟩
        · rintro ⟨g, hg, hμ⟩
          exact ⟨g, hg, (Finset.mem_filter.mp hμ).2⟩
      Ends := LS.EndsSet
      ends_card := LS.card_EndsSet_lt hK
      xs_mem := Exc.u_mem_Ends
      xt_mem := Exc.v_mem_Ends
      -- 六、项的分解
      lp0 := fun π => (LS.termDecomp k₀ π).1
      seg := fun π => (LS.termDecomp k₀ π).2.1
      shT := fun π => (LS.termDecomp k₀ π).2.2
      os_lp0 := LS.td_os_lp0 k₀
      seg_head := LS.td_seg_head k₀
      seg_in := LS.td_seg_in k₀
      seg_next := LS.td_seg_next k₀
      seg_last := LS.td_seg_last k₀
      d_eq := LS.td_d_eq hi01 hi0r
      I_eq := fun π j hj1 hjr => LS.td_I_eq S5 π hj1 hjr
      exc_high := LS.td_exc_high hi01 hi0r
      excCol_le_col := LS.td_excCol_le_col k₀
      sh_high := fun π x hx => by
        dsimp only [termDecomp] at hx
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
        exact (LS.shPair_spec hi01 hi0r g (Finset.mem_filter.mp hg).2).1
      sh_before := LS.td_sh_before hi01 hi0r
      -- 七、单独接回、替换与末槽单独接回
      reattach := LS.td_reattach hi01 hi0r
      reattach_new := LS.td_reattach_new hi01 hi0r
      reattach_excCol := LS.td_reattach_excCol hi01 hi0r
      replace := LS.td_replace hi01 hi0r
      endObs := fun ξ o hos hot => Exc.endObs_proof hi01 hi0r ξ o hos hot
      -- 八、各次转移中的段（第 7 节）
      dp := LS.dpFun
      hdp := LS.sum_dpFun_le hK
      card_gateCol_le := fun _ => le_rfl
      nrun := LS.nrunFun
      nrun_le := LS.nrunFun_le_dpFun
      run := LS.runTr
      run_col := fun _ _ hj => LS.trCol_runTr hj
      run_mono := fun _ _ _ hjj hj' => LS.presTr_mono_pos (by
        rw [LS.trPos_runTr (lt_of_le_of_lt hjj hj'), LS.trPos_runTr hj']
        exact LS.runPos_mono hjj hj')
      run_st := fun i j hj => LS.presTr_mono_pos (by
        have hi : 1 ≤ i ∧ i ≤ LS.r := by
          by_contra h; unfold nrunFun RunEnds at hj; rw [if_neg h] at hj; simp at hj
        change LS.trPos (LS.stTr i) ≤ LS.trPos (LS.runTr i j)
        rw [LS.trPos_runTr hj]
        have hpos : LS.trPos (LS.stTr i) = LS.bIdx i := by simp [stTr, hi, trPos]
        rw [hpos]
        exact ((LS.mem_RunEnds hi.1 hi.2).mp (LS.runPos_mem hj)).1.le)
      run_en := fun i j hj => LS.presTr_mono_pos (by
        have hi : 1 ≤ i ∧ i ≤ LS.r := by
          by_contra h; unfold nrunFun RunEnds at hj; rw [if_neg h] at hj; simp at hj
        change LS.trPos (LS.runTr i j) ≤ LS.trPos (LS.enTr i)
        rw [LS.trPos_runTr hj]
        have hpos : LS.trPos (LS.enTr i) = LS.endOf i := by simp [enTr, hi.2, trPos]
        rw [hpos]
        exact ((LS.mem_RunEnds hi.1 hi.2).mp (LS.runPos_mem hj)).2.1)
      en_rel := fun i hi0i hir => LS.en_rel_proof (by omega) hir
      sh_run := LS.td_sh_run hi01 hi0r
      sh_en := fun i π _ x hx hcol => LS.td_sh_en hi01 hi0r i π x hx hcol }

end Setting.LongStr

end Scholz
