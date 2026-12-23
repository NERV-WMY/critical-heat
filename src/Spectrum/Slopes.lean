import IsingPort.HankelMap

/-! Use one-based annulus indices. Logarithmic ratios are first
differences. The limiting slope is their least upper bound. -/
noncomputable section
namespace Cubic.Spatial
open Filter Topology

def slope (c : ℕ → ℝ) (j : ℕ) := c (j+2) - c (j+1)

def residual (c : ℕ → ℝ) (W : ℝ) (j : ℕ) := c (j+1) - W * ((j:ℝ)+1)

variable {S : Moments} {A W : ℝ} {c : ℕ → ℝ}

theorem ConvexProfile.slopes (h : ConvexProfile S W c) : Monotone (slope c) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold slope
  linarith only [h.2.1 (j+1) (by omega)]

theorem slope_support (h : Monotone (slope c)) (i n : ℕ) (hn : i+1 ≤ n) :
    slope c i * n + (c (i+1) - slope c i * ((i:ℝ)+1)) ≤ c n := by
  induction n, hn using Nat.le_induction with
  | base => push_cast; linarith
  | succ k hk ih =>
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1, by omega⟩
    have hs : slope c i ≤ c (j+2)-c (j+1) := h (by omega : i ≤ j)
    rw [Nat.cast_add_one]
    linarith only [ih,hs]

theorem ConvexProfile.bound (h : ConvexProfile S W c) (hr : CriticalRates S A W c)
    (i : ℕ) : slope c i ≤ W := by
  let b := c (i+1) - slope c i * ((i:ℝ)+1)
  have ht := (tendsto_const_div_atTop_nhds_zero_nat b).const_add (slope c i)
  rw [add_zero] at ht
  refine le_of_tendsto_of_tendsto ht hr.2.2.2 ?_
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
  exact slope_support h.slopes i n hn

theorem residual_drop (c : ℕ → ℝ) (W : ℝ) (j : ℕ) :
    residual c W j - residual c W (j+1) = W - slope c j := by
  unfold residual slope
  push_cast
  ring

theorem ConvexProfile.decay (h : ConvexProfile S W c) (hr : CriticalRates S A W c) :
    Antitone (residual c W) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [← sub_nonneg, residual_drop]
  exact sub_nonneg.mpr (h.bound hr j)

theorem ConvexProfile.finite_limit (h : ConvexProfile S W c) (hr : CriticalRates S A W c) :
    ∃ d : ℝ, Tendsto (residual c W) atTop (𝓝 d) := by
  obtain ⟨L,hL⟩ := h.2.2
  obtain ⟨N,hN⟩ := eventually_atTop.mp hL
  refine ⟨_,tendsto_atTop_ciInf (h.decay hr) ⟨L,?_⟩⟩
  rintro _ ⟨j,rfl⟩
  apply le_trans _ (h.decay hr (le_max_right N j))
  rw [residual,← Nat.cast_add_one,le_sub_iff_add_le']
  exact hN (max N j + 1) (by omega)

#print axioms ConvexProfile.finite_limit
end Cubic.Spatial
