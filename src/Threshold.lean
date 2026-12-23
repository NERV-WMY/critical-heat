import Critical
import Threshold.Barrier
import Threshold.Beta
import Threshold.Domination
import Threshold.Flow
import Threshold.Gradient
import Threshold.Hot
import Threshold.Order
import Threshold.SignalBeta

/-!
Zero-field identification of the magnetic onset and conditional criteria for β.
The order bound and the nested limits use no additional phase input.
-/

noncomputable section
namespace Cubic
open Filter Topology Set

/-- Every labelled gradient on the even cubic torus at K = 1. -/
theorem gradient_bound (N : ℕ) [NeZero N] (hN : Even N) : UnitGradientBound N :=
  gradient_variance (Reflection.gaussian_domination hN)

/-- The dyadic second moment gives a positive right derivative after infinite volume. -/
theorem spontaneous_one_lower : 1 / 8 ≤ spontaneous 1 := by
  apply spontaneous_of_moments
  filter_upwards [eventually_ge_atTop 1] with l hl
  have he : Even (2^l : ℕ) := Even.pow_of_ne_zero even_two (by omega : l ≠ 0)
  exact dyadic_spin_bound rfl (dyadicBounds_of_gradient rfl (gradient_bound _ he))

theorem spontaneous_one_pos : 0 < spontaneous 1 :=
  lt_of_lt_of_le (by norm_num) spontaneous_one_lower

theorem ordered_nonempty : orderedCouplings.Nonempty := (order_at_one spontaneous_one_pos).1

theorem onset_mem : onset ∈ Icc (0:ℝ) 1 := (order_at_one spontaneous_one_pos).2

/-- A quantitative interval that contains the actual onset, independent of
the differential inequality and of any exponent hypothesis. -/
theorem onset_bounds : onset ∈ Icc (1/6 : ℝ) 1 := by
  refine ⟨le_csInf ordered_nonempty ?_, onset_mem.2⟩
  intro K hK
  by_contra! h
  have hm := disordered_zero hK.1 (inverseResponse_hot hK.1 (by linarith))
  have hp := hK.2
  rw [magSeries_eq hK.1, hm] at hp
  exact (lt_irrefl (0:ℝ)) hp

/-- An unconditional grid formula using an inner lower limit of S differences. -/
theorem critical_nested_grid :
    Tendsto (fun n => (∑ j ∈ Finset.range n,
      Real.exp (-((n:ℝ) * tailSignal (((j:ℝ)+1)/n)))) / n) atTop (𝓝 onset) := by
  have h := nested_grid zero_lt_one
  rw [cappedOnset_eq ordered_nonempty onset_mem.2] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [one_mul,nestedCut]
  apply congrArg (fun x : ℝ => x / (n:ℝ))
  exact Finset.sum_congr rfl (fun j _ => by rw [max_eq_right (by positivity : 0 ≤ ((j:ℝ)+1)/n)])

theorem critical_nested_integral :
    Tendsto (fun n : ℕ => ∫ K in (0:ℝ)..1, Real.exp (-((n:ℝ) * tailSignal K)))
      atTop (𝓝 onset) := by
  have h := nested_integral zero_lt_one
  rw [cappedOnset_eq ordered_nonempty onset_mem.2] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [one_mul]
  apply intervalIntegral.integral_congr
  intro K hK
  rw [uIcc_of_le zero_le_one] at hK
  simp only [nestedCut,one_mul,max_eq_right hK.1]

/-- The single-index grid formula follows from the finite torus inequality. -/
theorem critical_grid (hi : TorusDifferential) :
    Tendsto (fun n => (∑ j ∈ Finset.range n, pressureCut n (((j:ℝ)+1)/n)) / n)
      atTop (𝓝 onset) :=
  onset_grid spontaneous_one_pos (hot_of_torus_differential hi)

/-- The single-index integral formula has the same finite input. -/
theorem critical_integral (hi : TorusDifferential) :
    Tendsto (fun n => ∫ K in (0:ℝ)..1, pressureCut n K) atTop (𝓝 onset) :=
  onset_integral spontaneous_one_pos (hot_of_torus_differential hi)

/-- Sufficient finite-sum comparison for existence of the logarithmic exponent. -/
theorem critical_beta (hp : coefficientProduct) :
    ∃ b : ℝ, 0 ≤ b ∧ HasPower (fun t => spontaneous (onset+t)) b :=
  beta_of_coefficientProduct ordered_nonempty hp

end Cubic
