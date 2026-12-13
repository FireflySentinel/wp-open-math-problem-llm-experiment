module

public import Mathlib

@[expose] public section

namespace GNW.TorusInterval

/-- 整数区间 `[a,b]` 的某个 `N` 平移落在 `[x,y]` 内（模 `N` 包含）。 -/
def InMod (N a b x y : ℤ) : Prop := ∃ j : ℤ, x ≤ a + j * N ∧ b + j * N ≤ y

/-- 在平移 `±N` 下不变的二元关系，在任意整数倍 `j * N` 的平移下不变。 -/
theorem shift_mul (N : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (j : ℤ) :
    ∀ u v, P u v → P (u + j * N) (v + j * N) := by
  refine Int.induction_on j ?_ ?_ ?_
  · intro u v h
    simpa using h
  · intro k ih u v h
    have h' := hadd _ _ (ih u v h)
    have e1 : u + ((k : ℤ) + 1) * N = u + (k : ℤ) * N + N := by ring
    have e2 : v + ((k : ℤ) + 1) * N = v + (k : ℤ) * N + N := by ring
    rw [e1, e2]
    exact h'
  · intro k ih u v h
    have h' := hsub _ _ (ih u v h)
    have e1 : u + (-(k : ℤ) - 1) * N = u + -(k : ℤ) * N - N := by ring
    have e2 : v + (-(k : ℤ) - 1) * N = v + -(k : ℤ) * N - N := by ring
    rw [e1, e2]
    exact h'

/-- 模 `N` 包含改写成显式位置：某个平移后的区间直接落在 `[x,y]` 内。 -/
theorem explicit_of_inMod (N x y : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N))
    (h : ∃ u v, P u v ∧ InMod N u v x y) :
    ∃ u v, P u v ∧ x ≤ u ∧ v ≤ y := by
  obtain ⟨u, v, hp, j, h1, h2⟩ := h
  exact ⟨u + j * N, v + j * N, shift_mul N P hadd hsub j u v hp, h1, h2⟩

/-- 把区间平移成左端点落在 `[x, x+N)` 内，长度不变。 -/
theorem normalize (N x : ℤ) (hN : 0 < N) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (r s : ℤ) (h : P r s) :
    ∃ r' s', P r' s' ∧ s' - r' = s - r ∧ x ≤ r' ∧ r' < x + N := by
  have h1 := Int.mul_ediv_add_emod (r - x) N
  have h2 := Int.emod_nonneg (r - x) (ne_of_gt hN)
  have h3 := Int.emod_lt_of_pos (r - x) hN
  have hs := shift_mul N P hadd hsub (-((r - x) / N)) r s h
  have e1 : r + -((r - x) / N) * N = r - N * ((r - x) / N) := by ring
  have e2 : s + -((r - x) / N) * N = s - N * ((r - x) / N) := by ring
  rw [e1, e2] at hs
  generalize N * ((r - x) / N) = Q at h1 hs
  generalize (r - x) % N = t at h1 h2 h3
  exact ⟨_, _, hs, by omega, by omega, by omega⟩

theorem red_blue_everywhere (N m n : ℤ) (Red Blue : ℤ → ℤ → Prop)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 2 * (m + n) ≤ N)
    (hRed_le : ∀ u v, Red u v → u ≤ v)
    (hRed_add : ∀ u v, Red u v → Red (u + N) (v + N))
    (hRed_sub : ∀ u v, Red u v → Red (u - N) (v - N))
    (hBlue_add : ∀ a b, Blue a b → Blue (a + N) (b + N))
    (hBlue_sub : ∀ a b, Blue a b → Blue (a - N) (b - N))
    -- 事实 1：蓝区间避开 X 加右邻一格（落在补弧 [x+m+1, x+N-1] 内）⇒ X 内（模 N）有红区间
    (fact1 : ∀ x a b, Blue a b → x + m < a → b < x + N →
        ∃ u v, Red u v ∧ InMod N u v x (x + m - 1))
    -- 事实 2：红区间避开 Y 加左邻一格（落在补弧 [y+n, y+N-2] 内）⇒ Y 内（模 N）有蓝区间
    (fact2 : ∀ y u v, Red u v → y + n - 1 < u → v < y - 1 + N →
        ∃ a b, Blue a b ∧ InMod N a b y (y + n - 1))
    (R₀ : ∃ u v, Red u v ∧ v - u + 1 ≤ m) :
    (∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1) ∧
    (∀ y, ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1) := by
  have hN0 : 0 < N := by omega
  have redIn : ∀ x, (∃ u v, Red u v ∧ InMod N u v x (x + m - 1)) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 :=
    fun x h => explicit_of_inMod N x (x + m - 1) Red hRed_add hRed_sub h
  have blueIn : ∀ y, (∃ a b, Blue a b ∧ InMod N a b y (y + n - 1)) →
      ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1 :=
    fun y h => explicit_of_inMod N y (y + n - 1) Blue hBlue_add hBlue_sub h
  -- Y=[y,y+n-1] 落在 [x+m+1, x+N-1] 内，红区间 [u,v] 落在 [y+n, y+N-2] 内 ⇒ X 内有红区间
  have fromY : ∀ x y u v, x + m + 1 ≤ y → y + n ≤ x + N → Red u v →
      y + n - 1 < u → v < y - 1 + N →
      ∃ u' v', Red u' v' ∧ x ≤ u' ∧ v' ≤ x + m - 1 := by
    intro x y u v hy1 hy2 hr hu hv
    obtain ⟨a, b, hb, ha1, hb1⟩ := blueIn y (fact2 y u v hr hu hv)
    exact redIn x (fact1 x a b hb (by omega) (by omega))
  -- 关键一步：红区间 [r,s]，x ≤ r < x+N，长 ≤ m，偏移 t = r - x 不是例外
  have step : ∀ x r s, Red r s → s - r + 1 ≤ m → x ≤ r → r < x + N →
      (r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x r s hr hc hx1 hx2 hcase
    rcases hcase with h | h
    · by_cases hmt : s - x ≤ m - 1
      · exact fromY x (x + m + 1) (r + N) (s + N) le_rfl (by omega) (hRed_add r s hr)
          (by omega) (by omega)
      · exact fromY x (s + 2) (r + N) (s + N) (by omega) (by omega) (hRed_add r s hr)
          (by omega) (by omega)
    · exact fromY x (x + m + 1) r s le_rfl (by omega) hr (by omega) (by omega)
  have redAll : ∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x
    obtain ⟨r0, s0, hr0, hc0⟩ := R₀
    obtain ⟨r, s, hr, hrs, hx1, hx2⟩ := normalize N x hN0 Red hRed_add hRed_sub r0 s0 hr0
    by_cases hcase : r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x
    · exact step x r s hr (by omega) hx1 hx2 hcase
    · -- 例外情形：N = 2(m+n)，长 = m，偏移 = m+n；先对 x+1 做，再用得到的红区间对 x 做
      obtain ⟨u1, v1, hr1, hu1, hv1⟩ :=
        step (x + 1) r s hr (by omega) (by omega) (by omega) (Or.inl (by omega))
      have hle := hRed_le u1 v1 hr1
      exact step x u1 v1 hr1 (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine ⟨redAll, fun y => ?_⟩
  obtain ⟨u, v, hr, hu, hv⟩ := redAll (y + n)
  exact blueIn y (fact2 y u v hr (by omega) (by omega))

end GNW.TorusInterval
