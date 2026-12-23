import Threshold.Scale
import Threshold.Kernel

/-!
The pressure difference is divided by two in the Lee–Yang identity.
The comparison below includes this factor and all N³ zeros with multiplicity.
-/

noncomputable section
namespace Cubic
open Filter Topology Set

private theorem one_root_comparison {z : ℂ} (hz : ‖z‖ = 1) (hz' : 1 - z ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ) / 1200 * logBand n (‖1-z‖^2) ≤ B n (fun k => (z^k).re) ∧
    B n (fun k => (z^k).re) ≤ 200 * (n:ℝ) * logBand n (‖1-z‖^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl, hu⟩ := logBand_bounds hp (sq_pos_of_pos (norm_pos_iff.mpr hz'))
  obtain ⟨ha, hb⟩ := root_B_bounds hn hz
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) (le_trans ?_ ha)
    exact le_of_eq (by ring)
  · refine le_trans hb (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
    exact le_of_eq (by field_simp; ring)

variable {K : ℝ} {n : ℕ}

private theorem finite_band {N : ℕ} [NeZero N]
    (s : Spectrum N (Real.exp (-2*K))) (n : ℕ) :
    fieldPeriodicPressure K (Real.arsinh (2 / n)) N -
    fieldPeriodicPressure K (Real.arsinh (1 / n)) N =
    (∑ i : Fin s.n, logBand n (‖1-s.f i‖^2)) / 2 / (N:ℝ)^3 := by
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div, logBand,
    Finset.sum_sub_distrib]
  rw [sub_div _ _ 2, ← s.log_field_gain, ← s.log_field_gain]
  ring

/-- The two-sided comparison at fixed n survives the volume limit. -/
theorem coefficient_band (hK : 0 ≤ K) (hn : 2 ≤ n) :
    (n:ℝ) / 600 * band n K ≤ fieldCoefficient K 0 n ∧
    fieldCoefficient K 0 n ≤ 400 * n * band n K := by
  let g := fun N => fieldPeriodicPressure K (Real.arsinh (2 / n)) N -
    fieldPeriodicPressure K (Real.arsinh (1 / n)) N
  have ht : Tendsto g atTop (𝓝 (band n K)) :=
    (field_pressure_limit _ hK).sub (field_pressure_limit _ hK)
  have he : ∀ᶠ N in atTop, (n:ℝ) / 600 * g N ≤ fieldCoefficient K 0 n ∧
      fieldCoefficient K 0 n ≤ 400 * n * g N := by
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 3] with N hnN hN
    have : NeZero N := ⟨by omega⟩
    obtain ⟨s⟩ := has_spectrum N (Real.exp_pos _) (coupling_le_one hK)
    have hstab := field_stabilized hN 0 hK s hn hnN
    simp only [fieldActivity, abs_zero, mul_zero, Real.exp_zero, one_pow, mul_one] at hstab
    have hh (i : Fin s.n) := one_root_comparison (s.norm_eq_one i) (s.one_sub_ne_zero i) hn
    dsimp only [g]
    rw [finite_band s, hstab, s.B_moments]
    constructor
    · have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hh i).1)
      rw [← Finset.mul_sum] at hl
      refine le_trans ?_ (div_le_div_of_nonneg_right hl (show 0 ≤ (N:ℝ)^3 by positivity))
      exact le_of_eq (by ring)
    · have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hh i).2)
      rw [← Finset.mul_sum] at hu
      refine le_trans (div_le_div_of_nonneg_right hu (show 0 ≤ (N:ℝ)^3 by positivity)) ?_
      exact le_of_eq (by ring)
  exact ⟨le_of_tendsto (ht.const_mul _) (he.mono fun _ h => h.1),
    ge_of_tendsto (ht.const_mul _) (he.mono fun _ h => h.2)⟩

/-- No rate of convergence of the pressure series is assumed. -/
theorem coefficient_hot (hK : 0 ≤ K) (hp : 0 < inverseResponse K) (hn : 2 ≤ n) :
    fieldCoefficient K 0 n ≤ 800 / ((n:ℝ) * inverseResponse K) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine le_trans (coefficient_band hK hn).2 (le_trans
    (mul_le_mul_of_nonneg_left (hot_band_le hK hp hn) (by positivity)) ?_)
  exact le_of_eq (by field_simp; ring)

/-- Exact test for absence of order, without a hypothesis on susceptibility. -/
theorem coefficient_zero_iff (hK : 0 ≤ K) :
    Tendsto (fun n => fromPartial n K) atTop (𝓝 0) ↔ spontaneous K = 0 := by
  constructor
  · intro h
    have hl := le_of_tendsto_of_tendsto ((scaledBand_limit hK).div_const 600) h
      (by
        filter_upwards [eventually_ge_atTop 2] with n hn
        rw [fromPartial_eq hn, mul_div_right_comm]
        exact (coefficient_band hK hn).1)
    exact le_antisymm (by linarith) (spontaneous_mem hK).1
  · intro h
    have hu := (scaledBand_limit hK).const_mul 400
    rw [h, mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [fromPartial_eq hn]
      exact (fieldCoefficient_bound 0 hK hn).1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [fromPartial_eq hn, ← mul_assoc]
      exact (coefficient_band hK hn).2

/-- Exact zero-field threshold using only consecutive finite sums. It does
not require sharpness or an upper bound on the location of the transition. -/
theorem onset_fromPartial :
    onset = sInf {K : ℝ | 0 ≤ K ∧ ¬ Tendsto (fun n => fromPartial n K) atTop (𝓝 0)} := by
  unfold onset
  congr 1
  ext K
  change (0 ≤ K ∧ 0 < magSeries K) ↔ _
  by_cases hK : 0 ≤ K
  · simp only [Set.mem_ofPred, hK, true_and, coefficient_zero_iff hK, magSeries_eq hK]
    exact (spontaneous_mem hK).1.lt_iff_ne.trans (by rw [ne_comm])
  · simp [hK]

end Cubic
