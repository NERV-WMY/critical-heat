import RationalBand.Division

/-!
The finite rational formula recovers the angular band used to read two
consecutive partial sums of the zero-field pressure.
-/

namespace Cubic
open Finset RationalData

theorem rationalBand_eq (z : ℚ) (hz : 0 < z) (hu : z ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    (rationalBand z n : ℝ) = fromPartial n (-Real.log (z : ℝ) / 2) := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hu' : (z : ℝ) ≤ 1 := by exact_mod_cast hu
  have he : Real.exp (-2 * (-Real.log (z : ℝ) / 2)) = z := by
    rw [show -2 * (-Real.log (z : ℝ) / 2) = Real.log (z : ℝ) by ring, Real.exp_log hz']
  obtain ⟨s⟩ := has_spectrum (n+1) hz' hu'
  rw [fromPartial_eq hn, fieldCoefficient, he, ratio_eq (n+1) hz' hu',
    fieldOuter_eq s.expansion s.moments_le hn, B, rationalBand, mul_sum]
  simp only [Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_mul, kernel_cast,
    fieldActivity, abs_zero, mul_zero, Real.exp_zero, one_pow, mul_one]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk₁, hkn⟩ := mem_Ico.mp hk
  have hq := divide_eq hz'.le hu' s.expansion hkn
  have hq' : (divide (plain (n+1) z) (signedMass (n+1) z) n k : ℝ) =
      2 * s.moments k := by
    apply Complex.ofReal_injective
    simpa [mode, show k ≠ 0 by omega] using hq
  rw [hq', mul_left_comm]

end Cubic
