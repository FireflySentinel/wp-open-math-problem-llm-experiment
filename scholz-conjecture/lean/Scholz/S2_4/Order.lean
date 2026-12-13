module

public import Scholz.S2_4.Count4
public import Scholz.S2_4.Weighted

@[expose] public section

/-!
# 2.3 节：按跨度排序

阈值固定 10。F 门按 (l_j, j) 的字典序从小到大编号为 gate 0, gate 1, …, gate (b−1)
（正文的第 i+1 个跨度 l_{i+1} 即 l(gate i)）。I i = {gate 0, …, gate (i−1)} 为前 i 个小槽，
S i = 2^{20} K + Σ_{j ∈ I i} (l_j + 1)。
-/

namespace Scholz.Setting

open Finset

variable (P : Setting)

/-- 排序键 (l_j, j)。 -/
noncomputable def key (j : ℕ) : ℕ ×ₗ ℕ := toLex (P.C.l 10 j, j)

lemma key_injective : Function.Injective P.key := by
  intro a b h
  have := congrArg (fun x => (ofLex x).2) h
  simpa [key] using this

/-- F 门的排序键集合。 -/
noncomputable def keys : Finset (ℕ ×ₗ ℕ) := (P.C.Fset 10).image P.key

lemma card_keys : P.keys.card = P.C.nF 10 :=
  Finset.card_image_of_injective _ P.key_injective

/-- 排序嵌入。 -/
noncomputable def emb : Fin (P.C.nF 10) ↪o ℕ ×ₗ ℕ := P.keys.orderEmbOfFin P.card_keys

/-- 第 i 个 F 门（0 起，按跨度从小到大，平局按链序）。 -/
noncomputable def gate (i : ℕ) : ℕ :=
  if h : i < P.C.nF 10 then (ofLex (P.emb ⟨i, h⟩)).2 else 0

lemma emb_spec (i : ℕ) (h : i < P.C.nF 10) :
    P.gate i ∈ P.C.Fset 10 ∧ P.emb ⟨i, h⟩ = P.key (P.gate i) := by
  have hm : P.emb ⟨i, h⟩ ∈ P.keys := Finset.orderEmbOfFin_mem _ _ _
  unfold keys at hm
  rw [Finset.mem_image] at hm
  obtain ⟨j, hj, hjk⟩ := hm
  have hg : P.gate i = j := by
    unfold gate; rw [dif_pos h, ← hjk]; simp [key]
  rw [hg]; exact ⟨hj, hjk.symm⟩

lemma gate_mem {i : ℕ} (h : i < P.C.nF 10) : P.gate i ∈ P.C.Fset 10 := (P.emb_spec i h).1

lemma gate_inj {i i' : ℕ} (h : i < P.C.nF 10) (h' : i' < P.C.nF 10)
    (he : P.gate i = P.gate i') : i = i' := by
  have e1 := (P.emb_spec i h).2
  have e2 := (P.emb_spec i' h').2
  have : P.emb ⟨i, h⟩ = P.emb ⟨i', h'⟩ := by rw [e1, e2, he]
  have := P.emb.injective this
  simpa using this

lemma gate_l_mono {i i' : ℕ} (hii : i ≤ i') (h' : i' < P.C.nF 10) :
    P.C.l 10 (P.gate i) ≤ P.C.l 10 (P.gate i') := by
  have h : i < P.C.nF 10 := lt_of_le_of_lt hii h'
  have hle : P.emb ⟨i, h⟩ ≤ P.emb ⟨i', h'⟩ := P.emb.monotone (by simpa using hii)
  rw [(P.emb_spec i h).2, (P.emb_spec i' h').2] at hle
  unfold key at hle
  rcases (Prod.Lex.toLex_le_toLex).mp hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

lemma gate_surj {j : ℕ} (hj : j ∈ P.C.Fset 10) : ∃ i, i < P.C.nF 10 ∧ P.gate i = j := by
  have hk : P.key j ∈ P.keys := Finset.mem_image_of_mem _ hj
  have hr : P.key j ∈ Set.range P.emb := by
    unfold emb; rw [Finset.range_orderEmbOfFin]; exact hk
  obtain ⟨⟨i, hi⟩, hie⟩ := hr
  refine ⟨i, hi, ?_⟩
  have := (P.emb_spec i hi).2
  rw [hie] at this
  exact (P.key_injective this).symm

/-- 前 i 个小槽 I i。 -/
noncomputable def Iset (i : ℕ) : Finset ℕ := (Finset.range i).image P.gate

lemma Iset_sub (i : ℕ) (hi : i ≤ P.C.nF 10) : P.Iset i ⊆ P.C.Fset 10 := by
  intro j hj
  unfold Iset at hj
  rw [Finset.mem_image] at hj
  obtain ⟨k, hk, rfl⟩ := hj
  exact P.gate_mem (by rw [Finset.mem_range] at hk; omega)

lemma card_Iset (i : ℕ) (hi : i ≤ P.C.nF 10) : (P.Iset i).card = i := by
  unfold Iset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha a' ha' he
  simp only [Finset.coe_range, Set.mem_Iio] at ha ha'
  exact P.gate_inj (by omega) (by omega) he

lemma Iset_full : P.Iset (P.C.nF 10) = P.C.Fset 10 := by
  apply Finset.eq_of_subset_of_card_le (P.Iset_sub _ le_rfl)
  rw [P.card_Iset _ le_rfl]; rfl

lemma Iset_zero : P.Iset 0 = ∅ := by simp [Iset]

lemma gate_not_mem_Iset {i : ℕ} (h : i < P.C.nF 10) : P.gate i ∉ P.Iset i := by
  intro hm
  unfold Iset at hm
  rw [Finset.mem_image] at hm
  obtain ⟨k, hk, he⟩ := hm
  rw [Finset.mem_range] at hk
  have := P.gate_inj (by omega) h he
  omega

lemma Iset_succ (i : ℕ) : P.Iset (i + 1) = insert (P.gate i) (P.Iset i) := by
  unfold Iset
  rw [Finset.range_add_one, Finset.image_insert]

/-- 不在前 i 个中的 F 门的跨度不小于 l(gate i)。 -/
lemma l_ge_of_not_mem {i j : ℕ} (hi : i < P.C.nF 10) (hj : j ∈ P.C.Fset 10)
    (hjI : j ∉ P.Iset i) : P.C.l 10 (P.gate i) ≤ P.C.l 10 j := by
  obtain ⟨k, hk, rfl⟩ := P.gate_surj hj
  have : i ≤ k := by
    by_contra hcon; rw [not_le] at hcon
    exact hjI (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hcon, rfl⟩)
  exact P.gate_l_mono this hk

/-- 前 i+1 个中的 F 门的跨度不超过 l(gate i)。 -/
lemma l_le_of_mem {i j : ℕ} (hi : i < P.C.nF 10) (hjI : j ∈ P.Iset (i + 1)) :
    P.C.l 10 j ≤ P.C.l 10 (P.gate i) := by
  unfold Iset at hjI
  rw [Finset.mem_image] at hjI
  obtain ⟨k, hk, rfl⟩ := hjI
  rw [Finset.mem_range] at hk
  exact P.gate_l_mono (by omega) hi

/-- S_i = 2^{20} K + Σ_{j ∈ I i} (l_j + 1)。 -/
noncomputable def Sval (i : ℕ) : ℕ := 2 ^ 20 * P.K + ∑ j ∈ P.Iset i, (P.C.l 10 j + 1)

lemma Sval_zero : P.Sval 0 = 2 ^ 20 * P.K := by simp [Sval, Iset_zero]

lemma Sval_succ {i : ℕ} (hi : i < P.C.nF 10) :
    P.Sval (i + 1) = P.Sval i + P.C.l 10 (P.gate i) + 1 := by
  unfold Sval
  rw [P.Iset_succ, Finset.sum_insert (P.gate_not_mem_Iset hi)]
  ring

lemma Sval_ge (i : ℕ) : 2 ^ 20 * P.K ≤ P.Sval i := by unfold Sval; omega

lemma Sval_pos (i : ℕ) : 0 < P.Sval i := by
  have := P.Sval_ge i; have := P.hK
  have : 0 < 2 ^ 20 * P.K := by positivity
  omega

end Scholz.Setting
