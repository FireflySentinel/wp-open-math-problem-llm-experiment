import SpherePack.PrimesDim
import SpherePack.PrimesSeq

/-!
# The greedy decomposition (19) and the prefix dimensions `C_b`
-/

open Finset Real
noncomputable section
namespace SpherePack
namespace PrimesAux

/-- remainders of the greedy division by `C_n, C_{n-1}, …` -/
def grem (C : ℕ → ℕ) (d n : ℕ) : ℕ → ℕ
  | 0 => d
  | t + 1 => grem C d n t % C (n - t)

/-- the greedy quotients `R_b` -/
def gR (C : ℕ → ℕ) (d n b : ℕ) : ℕ := grem C d n (n - b) / C b

theorem greedy_sum (C : ℕ → ℕ) (d n : ℕ) : ∀ t, t ≤ n →
    d = (∑ b ∈ Ico (n - t + 1) (n + 1), gR C d n b * C b) + grem C d n t := by
  intro t
  induction t with
  | zero => intro _; simp [grem]
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    have hb1 : n - (t + 1) + 1 = n - t := by omega
    rw [hb1, sum_eq_sum_Ico_succ_bot (show n - t < n + 1 by omega)]
    have hgR : gR C d n (n - t) = grem C d n t / C (n - t) := by
      unfold gR; rw [show n - (n - t) = t by omega]
    have hq := Nat.div_add_mod' (grem C d n t) (C (n - t))
    have hgr : grem C d n (t + 1) = grem C d n t % C (n - t) := rfl
    rw [hgR, hgr]
    omega

theorem greedy_total (C : ℕ → ℕ) (U d n : ℕ) :
    d = (∑ b ∈ Icc 1 n, gR C d n b * C b) + (grem C d n n / U) * U + grem C d n n % U := by
  have h := greedy_sum C d n n le_rfl
  rw [show n - n + 1 = 1 by omega] at h
  have hI : Icc 1 n = Ico 1 (n + 1) := by ext b; simp only [mem_Icc, mem_Ico]; omega
  have hq := Nat.div_add_mod' (grem C d n n) U
  rw [hI]
  omega

lemma gR_mul_lt (C : ℕ → ℕ) (d n b : ℕ) (hbn : b < n) (hC : 0 < C (b + 1)) :
    gR C d n b * C b < C (b + 1) := by
  have h1 : gR C d n b * C b ≤ grem C d n (n - b) := Nat.div_mul_le_self _ _
  have h2 : grem C d n (n - b) = grem C d n (n - (b + 1)) % C (b + 1) := by
    rw [show n - b = (n - (b + 1)) + 1 by omega]
    show grem C d n (n - (b + 1)) % C (n - (n - (b + 1))) = _
    rw [show n - (n - (b + 1)) = b + 1 by omega]
  have h3 : grem C d n (n - b) < C (b + 1) := by rw [h2]; exact Nat.mod_lt _ hC
  omega

lemma R0_mul_lt (C : ℕ → ℕ) (U d n : ℕ) (hn : 1 ≤ n) (hC : 0 < C 1) :
    grem C d n n / U * U < C 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : grem C d (m + 1) (m + 1) / U * U ≤ grem C d (m + 1) (m + 1) := Nat.div_mul_le_self _ _
  have h2 : grem C d (m + 1) (m + 1) = grem C d (m + 1) m % C 1 := by
    show grem C d (m + 1) m % C (m + 1 - m) = _
    rw [show m + 1 - m = 1 by omega]
  have h3 : grem C d (m + 1) (m + 1) < C 1 := by rw [h2]; exact Nat.mod_lt _ hC
  omega

/-! ### Layers -/

lemma u_succ (Ly : Layers) (l : ℕ) : Ly.u (l + 1) = Ly.u l * Ly.g (l + 1) := by
  unfold Layers.u; rw [prod_Icc_succ_top (by omega : 1 ≤ l + 1)]; ring

lemma u_zero (Ly : Layers) : Ly.u 0 = Ly.U := by simp [Layers.u]

lemma u_le (Ly : Layers) (G : ℝ) (hG : 1 ≤ G) (hg1 : Ly.g 1 = 1)
    (hg : ∀ l, 2 ≤ l → (Ly.g l : ℝ) ≤ G) : ∀ l, 1 ≤ l → (Ly.u l : ℝ) ≤ Ly.U * G ^ (l - 1) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => rw [show (1 : ℕ) = 0 + 1 from rfl, u_succ, u_zero, hg1]; simp
  | succ l hl ih =>
    rw [u_succ]; push_cast
    have hpow : G ^ (l + 1 - 1) = G ^ (l - 1) * G := by
      rw [← pow_succ]; congr 1; omega
    simp only [Nat.add_sub_cancel] at hpow
    rw [hpow]
    have hgl := hg (l + 1) (by omega)
    have hu0 : (0 : ℝ) ≤ Ly.u l := by positivity
    calc (Ly.u l : ℝ) * Ly.g (l + 1) ≤ (Ly.U * G ^ (l - 1)) * G :=
          mul_le_mul ih hgl (by positivity) (by positivity)
      _ = Ly.U * (G ^ (l - 1) * G) := by ring

lemma one_le_u (Ly : Layers) (hU : 1 ≤ Ly.U) (hg : ∀ l, 1 ≤ Ly.g l) (l : ℕ) : 1 ≤ Ly.u l := by
  unfold Layers.u
  have : 1 ≤ ∏ h ∈ Icc 1 l, Ly.g h := Finset.one_le_prod' (fun h _ => hg h)
  calc 1 = 1 * 1 := rfl
    _ ≤ Ly.U * ∏ h ∈ Icc 1 l, Ly.g h := Nat.mul_le_mul hU this

/-! ### Prefix dimensions -/

/-- `∏_{j < b} (p_j^k - 1)` -/
def Apre (c : Config) (b : ℕ) (hb : b ≤ c.n) : ℝ := ∏ j : Fin b, (((c.p (Fin.castLE hb j)) : ℝ) ^ c.k - 1)

lemma Apre_zero (c : Config) : Apre c 0 (Nat.zero_le _) = 1 := by simp [Apre]

lemma Apre_succ (c : Config) (b : ℕ) (hb : b + 1 ≤ c.n) :
    Apre c (b + 1) hb = Apre c b (by omega) * (((c.p ⟨b, by omega⟩ : ℕ) : ℝ) ^ c.k - 1) := by
  unfold Apre; rw [Fin.prod_univ_castSucc]; rfl

lemma Apre_nonneg (c : Config) (b : ℕ) (hb : b ≤ c.n) : 0 ≤ Apre c b hb := by
  unfold Apre; apply prod_nonneg; intro j _
  have h1 : (1 : ℝ) ≤ c.p (Fin.castLE hb j) := by exact_mod_cast (c.prime _).one_lt.le
  have : (1 : ℝ) ≤ ((c.p (Fin.castLE hb j)) : ℝ) ^ c.k := one_le_pow₀ h1
  linarith

lemma Apre_le_M (c : Config) : Apre c c.n le_rfl ≤ (c.M : ℝ) := by
  unfold Apre Config.M; push_cast
  apply prod_le_prod₀
  · intro j _
    have h1 : (1 : ℝ) ≤ c.p (Fin.castLE le_rfl j) := by exact_mod_cast (c.prime _).one_lt.le
    have : (1 : ℝ) ≤ ((c.p (Fin.castLE le_rfl j)) : ℝ) ^ c.k := one_le_pow₀ h1
    linarith
  · intro j _; simp

lemma one_add_inv_pow_le (k : ℕ) : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := Real.add_one_le_exp (1 / (k : ℝ))
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- `C_b` is `U ∏_{j<b} (p_j^k-1)` up to a factor `1 + 2n/(P^k-1)` -/
theorem Cb_bounds (c : Config) (Ly : Layers) (P : ℝ) (hP : 2 ≤ P) (hk2 : 2 ≤ c.k)
    (hp : ∀ j, P ≤ c.p j) (hg1 : Ly.g 1 = 1) (hg : ∀ l, 2 ≤ l → (Ly.g l : ℝ) ≤ P ^ (c.k - 2))
    (hr : (c.n : ℝ) * P ^ (c.k - 2) / (P ^ c.k - 1) ≤ 1 / 2) (b : ℕ) (hb : b ≤ c.n) :
    Ly.U * Apre c b hb ≤ (c.pre b hb).dimL Ly ∧
      ((c.pre b hb).dimL Ly : ℝ) ≤ Ly.U * Apre c b hb * (1 + 2 * c.n / (P ^ c.k - 1)) := by
  have hG : (1 : ℝ) ≤ P ^ (c.k - 2) := one_le_pow₀ (by linarith)
  have hPk : P ≤ P ^ c.k := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ c.k := pow_le_pow_right₀ (by linarith) (by omega)
  have ha : 0 < P ^ c.k - 1 := by linarith
  have hu := u_le Ly (P ^ (c.k - 2)) hG hg1 hg
  have hbR : (b : ℝ) ≤ c.n := by exact_mod_cast hb
  have hr' : ((c.pre b hb).n : ℝ) * P ^ ((c.pre b hb).k - 2) / (P ^ (c.pre b hb).k - 1) ≤ 1 / 2 := by
    show (b : ℝ) * P ^ (c.k - 2) / (P ^ c.k - 1) ≤ 1 / 2
    refine le_trans ?_ hr
    apply div_le_div_of_nonneg_right _ ha.le
    exact mul_le_mul_of_nonneg_right hbR (by positivity)
  obtain ⟨h1, h2⟩ := dimL_bounds (c.pre b hb) Ly P (P ^ (c.k - 2)) hP hG (fun j => hp _)
    (fun l hl1 hl2 => hu l hl1) hr'
  refine ⟨h1, h2.trans ?_⟩
  have hA := Apre_nonneg c b hb
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hA)
  have : 2 * (b : ℝ) / (P ^ c.k - 1) ≤ 2 * c.n / (P ^ c.k - 1) :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  show 1 + 2 * (b : ℝ) / (P ^ c.k - 1) ≤ _
  linarith

/-- `C_{b+1} ≤ 3 P^k U ∏_{j<b}(p_j^k-1)` -/
theorem Cb_succ_le (c : Config) (Ly : Layers) (P : ℝ) (hP : 2 ≤ P) (hk2 : 2 ≤ c.k)
    (hp : ∀ j, P ≤ c.p j) (hpu : ∀ j, (c.p j : ℝ) ≤ P * (1 + 1 / c.k))
    (hg1 : Ly.g 1 = 1) (hg : ∀ l, 2 ≤ l → (Ly.g l : ℝ) ≤ P ^ (c.k - 2))
    (hr : (c.n : ℝ) * P ^ (c.k - 2) / (P ^ c.k - 1) ≤ 1 / 2)
    (hδ : 2 * (c.n : ℝ) / (P ^ c.k - 1) ≤ 1 / 10) (b : ℕ) (hb : b + 1 ≤ c.n) :
    ((c.pre (b + 1) hb).dimL Ly : ℝ) ≤ 3 * P ^ c.k * (Ly.U * Apre c b (by omega)) := by
  have h := (Cb_bounds c Ly P hP hk2 hp hg1 hg hr (b + 1) hb).2
  rw [Apre_succ] at h
  have hA := Apre_nonneg c b (by omega)
  set pb := ((c.p ⟨b, by omega⟩ : ℕ) : ℝ) with hpbdef
  have hpb1 : 0 ≤ pb ^ c.k - 1 := by
    have : (1 : ℝ) ≤ pb := by
      have := (c.prime ⟨b, by omega⟩).one_lt.le; rw [hpbdef]; exact_mod_cast this
    have := one_le_pow₀ (n := c.k) this; linarith
  have hpb : pb ^ c.k - 1 ≤ Real.exp 1 * P ^ c.k := by
    have h1 : pb ^ c.k ≤ (P * (1 + 1 / c.k)) ^ c.k :=
      pow_le_pow_left₀ (by have := hp ⟨b, by omega⟩; linarith) (hpu _) c.k
    rw [mul_pow] at h1
    have h2 := one_add_inv_pow_le c.k
    have h3 : P ^ c.k * (1 + 1 / (c.k : ℝ)) ^ c.k ≤ P ^ c.k * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have he := Real.exp_one_lt_d9
  have hU : (0 : ℝ) ≤ Ly.U := by positivity
  calc ((c.pre (b + 1) hb).dimL Ly : ℝ)
      ≤ Ly.U * (Apre c b (by omega) * (pb ^ c.k - 1)) * (1 + 2 * c.n / (P ^ c.k - 1)) := h
    _ ≤ Ly.U * (Apre c b (by omega) * (Real.exp 1 * P ^ c.k)) * (1 + 1 / 10) := by
        have hδ0 : 0 ≤ 2 * (c.n : ℝ) / (P ^ c.k - 1) := by
          apply div_nonneg (by positivity)
          have : P ≤ P ^ c.k := by
            calc P = P ^ 1 := (pow_one P).symm
              _ ≤ P ^ c.k := pow_le_pow_right₀ (by linarith) (by omega)
          linarith
        apply mul_le_mul _ (by linarith) (by linarith)
          (mul_nonneg hU (mul_nonneg hA (by positivity)))
        apply mul_le_mul_of_nonneg_left _ hU
        exact mul_le_mul_of_nonneg_left hpb hA
    _ ≤ 3 * P ^ c.k * (Ly.U * Apre c b (by omega)) := by
        have hPk : 0 ≤ P ^ c.k := by positivity
        have : Real.exp 1 * (1 + 1 / 10) ≤ 3 := by linarith
        have hX : 0 ≤ (Ly.U : ℝ) * Apre c b (by omega) * P ^ c.k := by positivity
        nlinarith only [this, hX]

end PrimesAux
end SpherePack
