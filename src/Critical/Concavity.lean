import Mathlib

namespace Cubic
open Filter Topology

/-- Interpolate from `1` to `1 + c * u` with weight `t / u`.
This also covers a vanishing coefficient. -/
private theorem log_gain_div {c t u : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (htu : t ≤ u) :
    Real.log (1 + c * u) / u ≤ Real.log (1 + c * t) / t := by
  have hu := ht.trans_le htu
  have hp := div_nonneg ht.le hu.le
  have hq := sub_nonneg.mpr ((div_le_one hu).mpr htu)
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (show 0 < 1 + c * u by positivity)) (Set.mem_Ioi.mpr zero_lt_one)
    hp hq (by ring)
  have hm : t / u * (1 + c * u) + (1 - t / u) * 1 = 1 + c * t := by
    field_simp
    ring
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, hm] at h
  rw [le_div_iff₀ ht, div_mul_eq_mul_div, mul_comm _ t, ← div_mul_eq_mul_div]
  exact h

/-- The logarithmic gain per unit of squared hyperbolic sine decreases
with the positive field. -/
theorem log_gain_antitone {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun h : ℝ => Real.log (1 + c * Real.sinh h ^ 2) / Real.sinh h ^ 2)
      (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hp := Real.sinh_pos_iff.mpr hx
  exact log_gain_div hc (pow_pos hp 2)
    (pow_le_pow_left₀ hp.le (Real.sinh_le_sinh.mpr hxy) 2)

/-- The field and its hyperbolic sine have the same quadratic scale at zero. -/
theorem sinh_square_limit :
    Tendsto (fun h : ℝ => Real.sinh h ^ 2 / h^2) (𝓝[>] 0) (𝓝 1) := by
  simpa [smul_eq_mul, inv_mul_eq_div, div_pow] using
    (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right.pow 2

end Cubic
