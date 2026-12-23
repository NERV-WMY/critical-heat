import Critical.Resolution
import Critical.Curvature

/-! Recovery of the two pressure curvatures from finite angular sums. -/
noncomputable section
namespace Cubic
open Filter Topology Set

def fieldSusceptibility (K : ℝ) := deriv (deriv (fieldPressure K)) 0

def thermalPressure (K : ℝ) := fieldPressure K 0
def thermalCurvature (K : ℝ) := deriv (deriv thermalPressure) K

def susceptibilityProbe (K h : ℝ) : ℝ :=
  (evalP K h (h^3) + evalP K (-h) (h^3) - 2 * evalP K 0 (h^3)) / h^2

def thermalProbe (K t : ℝ) : ℝ :=
  (evalP (K+t) 0 (t^3) + evalP (K-t) 0 (t^3) - 2 * evalP K 0 (t^3)) / t^2

private lemma central_error {a b c u v w h : ℝ} (hh : 0 < h)
    (ha : |a - u| ≤ h^3 / 4) (hb : |b - v| ≤ h^3 / 4) (hc : |c - w| ≤ h^3 / 4) :
    |(a + b - 2*c)/h^2 - (u + v - 2*w)/h^2| ≤ h := by
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh), abs_le]
  rw [abs_le] at ha hb hc
  constructor <;> linarith

theorem pressure_even (K h : ℝ) : fieldPressure K (-h) = fieldPressure K h := by
  simp [fieldPressure, fieldTerm, fieldCoefficient, fieldActivity]

theorem susceptibility_error {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    |susceptibilityProbe K h - 2 * (fieldPressure K h - fieldPressure K 0) / h^2| ≤ h := by
  have hp := pow_pos hh 3
  have e := central_error hh (evalP_error hK h hp) (evalP_error hK (-h) hp) (evalP_error hK 0 hp)
  rw [pressure_even, ← two_mul, ← mul_sub] at e
  exact e

theorem thermal_error {K t : ℝ} (ht : 0 < t) (hu : t ≤ K) :
    |thermalProbe K t -
      (thermalPressure (K+t) + thermalPressure (K-t) - 2*thermalPressure K) / t^2| ≤ t := by
  have hp := pow_pos ht 3
  exact central_error ht (evalP_error (K := K+t) (by linarith) 0 hp)
    (evalP_error (K := K-t) (by linarith) 0 hp) (evalP_error (K := K) (by linarith) 0 hp)

theorem vanishing_error_iff {f g : ℝ → ℝ} {a : ℝ}
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), |f h - g h| ≤ h) :
    Tendsto f (𝓝[>] 0) (𝓝 a) ↔ Tendsto g (𝓝[>] 0) (𝓝 a) := by
  apply same_limit_iff
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (Eventually.of_forall fun _ => abs_nonneg _) he

theorem susceptibility_limit {K : ℝ} (hK : 0 ≤ K) (hf : ContDiffAt ℝ 2 (fieldPressure K) 0) :
    Tendsto (susceptibilityProbe K) (𝓝[>] 0) (𝓝 (fieldSusceptibility K)) := by
  have hl := curvature_limit hf
  refine (vanishing_error_iff (g := fun h => 2 * (fieldPressure K h - fieldPressure K 0) / h^2)
    ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact susceptibility_error hK hh
  · simp only [zero_add, zero_sub, pressure_even, ← two_mul, ← mul_sub] at hl
    exact hl

theorem thermal_limit {K : ℝ} (hK : 0 < K) (hf : ContDiffAt ℝ 2 thermalPressure K) :
    Tendsto (thermalProbe K) (𝓝[>] 0) (𝓝 (thermalCurvature K)) := by
  refine (vanishing_error_iff ?_).mpr (curvature_limit hf)
  filter_upwards [Ioo_mem_nhdsGT hK] with t ht
  exact thermal_error ht.1 ht.2.le

end Cubic
