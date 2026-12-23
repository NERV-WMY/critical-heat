import Threshold
import Switch.Bound
import Switch.Torus

/-! The two single-index expressions of the magnetic threshold. The
finite differential inequality and order at coupling one are both proved. -/
noncomputable section
namespace Cubic
open Filter Topology Set

theorem finite_magnetic_inequality : TorusDifferential :=
  Switch.torus_differential Switch.differential

theorem subcritical_response {K : ℝ} (hK : 0 ≤ K) (h : K < onset) :
    0 < inverseResponse K :=
  hot_of_torus_differential finite_magnetic_inequality K hK h

theorem onset_pressure_grid :
    Tendsto (fun n => (∑ j ∈ Finset.range n, pressureCut n (((j:ℝ)+1)/n)) / n)
      atTop (𝓝 onset) := critical_grid finite_magnetic_inequality

theorem onset_pressure_integral :
    Tendsto (fun n => ∫ K in (0:ℝ)..1, pressureCut n K) atTop (𝓝 onset) :=
  critical_integral finite_magnetic_inequality

/-- Expanded statements in the adjacent pressure sums. -/
theorem onset_adjacent_sums :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
        Real.exp (-Real.sqrt n + 2 * Real.sqrt n * ((n:ℝ)-1) * (n+2) / 3 *
          (fieldApprox (((j:ℝ)+1)/n) 0 n - fieldApprox (((j:ℝ)+1)/n) 0 (n-1)))) / n)
      atTop (𝓝 onset) ∧
    Tendsto (fun n : ℕ => ∫ K in (0:ℝ)..1,
        Real.exp (-Real.sqrt n + 2 * Real.sqrt n * ((n:ℝ)-1) * (n+2) / 3 *
          (fieldApprox K 0 n - fieldApprox K 0 (n-1))))
      atTop (𝓝 onset) :=
  ⟨onset_pressure_grid, onset_pressure_integral⟩

/-- Let the auxiliary ordered coupling decrease to the infimum. -/
theorem spontaneous_above {K : ℝ} (h : onset < K) :
    (K - onset) / (2*K) ≤ spontaneous K := by
  have hp := onset_mem.1.trans_lt h
  rw [div_le_iff₀ (by positivity)]
  by_contra! hc
  obtain ⟨a,ha,ha'⟩ := exists_between (show onset < min K (K-spontaneous K*(2*K)) from
    lt_min h (by linarith))
  have hb := (lt_min_iff.mp ha')
  have hl := ordered_lower finite_magnetic_inequality (onset_mem.1.trans_lt ha)
    hb.1 (above_onset ordered_nonempty ha)
  rw [div_le_iff₀ (by positivity)] at hl
  linarith [hb.2]

theorem ordered_linear (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    t / 8 ≤ spontaneous (onset + t) := by
  have hp := add_pos_of_nonneg_of_pos onset_mem.1 ht
  refine le_trans ?_ (spontaneous_above (lt_add_of_pos_right onset ht))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left onset_mem.2 ht.le]

end Cubic
