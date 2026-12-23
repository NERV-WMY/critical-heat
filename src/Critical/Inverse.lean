import Critical.Responses
import Critical.Concavity

noncomputable section
namespace Cubic
open Filter Topology

/-- The reciprocal of the pressure gain normalized by half the squared
hyperbolic sine of the field. -/
def invGain (K h : ℝ) : ℝ :=
  (Real.sinh h)^2 / (2 * (fieldPressure K h - fieldPressure K 0))

/-- A positive quadratic response and its reciprocal describe the same
limit. Only positivity in a punctured right neighborhood is needed. -/
theorem invGain_limit_iff {K c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < fieldPressure K h - fieldPressure K 0) :
    Tendsto (fun h => 2 * (fieldPressure K h - fieldPressure K 0) / h^2)
      (𝓝[>] 0) (𝓝 c) ↔ Tendsto (invGain K) (𝓝[>] 0) (𝓝 c⁻¹) := by
  constructor
  · intro hl
    have ht := sinh_square_limit.div hl hc.ne'
    rw [one_div] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, hg] with h hh hpos
    change 0 < h at hh
    rw [Pi.div_apply, invGain]
    field_simp
  · intro hl
    have ht := sinh_square_limit.div hl (inv_ne_zero hc.ne')
    rw [one_div, inv_inv] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, hg] with h hh hpos
    change 0 < h at hh
    have hs := Real.sinh_pos_iff.mpr hh
    rw [Pi.div_apply, invGain]
    field_simp

/-- The probe limit follows from `curvature_limit` in `susceptibility_limit`.
Its vanishing error gives the same limit for the exact pressure quotient. -/
theorem invGain_susceptibility {K : ℝ} (hK : 0 ≤ K)
    (hf : ContDiffAt ℝ 2 (fieldPressure K) 0) (hp : 0 < fieldSusceptibility K) :
    Tendsto (invGain K) (𝓝[>] 0) (𝓝 (fieldSusceptibility K)⁻¹) := by
  have hl : Tendsto (fun h => 2 * (fieldPressure K h - fieldPressure K 0) / h^2)
      (𝓝[>] 0) (𝓝 (fieldSusceptibility K)) := by
    refine (vanishing_error_iff ?_).mp (susceptibility_limit hK hf)
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact susceptibility_error hK hh
  refine (invGain_limit_iff hp ?_).mp hl
  filter_upwards [self_mem_nhdsWithin, hl.eventually (lt_mem_nhds hp)] with h hh hpos
  change 0 < h at hh
  exact (mul_pos_iff_of_pos_left zero_lt_two).mp
    ((div_pos_iff_of_pos_right (sq_pos_of_pos hh)).mp hpos)

end Cubic
