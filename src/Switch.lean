import Switch.Point
import Switch.Cluster
import Switch.StrongBarrier

/-!
Public conclusions for the uniform cubic ferromagnet.
The theorem onset_adjacent_sums in Switch.Point contains both expanded
pressure formulas. The endpoints of the ordered logarithmic slopes are
finite. Their equality is a separate question.
-/
noncomputable section
namespace Cubic
open Filter Topology Set

theorem finite_strong_inequality : StrongDifferential :=
  Switch.torus_square_differential Switch.square_differential

/-- The mean-field lower bound holds with the magnetic onset as threshold. -/
theorem spontaneous_square_above {K : ℝ} (h : onset < K) :
    (K - onset) / K ≤ spontaneous K ^ 2 := by
  have hp := onset_mem.1.trans_lt h
  rw [div_le_iff₀ hp]
  by_contra! hc
  obtain ⟨a,ha,ha'⟩ := exists_between (show onset < min K (K-spontaneous K^2*K) from
    lt_min h (by linarith))
  have hb := lt_min_iff.mp ha'
  have hl := square_lower finite_strong_inequality (onset_mem.1.trans_lt ha)
    hb.1 (above_onset ordered_nonempty ha)
  rw [div_le_iff₀ hp] at hl
  linarith [hb.2]

theorem ordered_square (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    t / 2 ≤ spontaneous (onset + t) ^ 2 := by
  have hp := add_pos_of_nonneg_of_pos onset_mem.1 ht
  refine le_trans ?_ (spontaneous_square_above (lt_add_of_pos_right onset ht))
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left onset_mem.2 ht.le]

theorem beta_bounds :
    0 ≤ betaLower ∧ betaLower ≤ betaUpper ∧ betaUpper ≤ 1 / 2 :=
  beta_endpoint_bounds ordered_square

theorem beta_mesh_bound (n : ℕ) :
    betaSamples onset n ≤ 1 / 2 + (Real.log 2 / 2) / ((n:ℝ) + 1) :=
  beta_sample_upper ordered_square n

/-- All real sequential limit values on the physical ordered side, without
requiring the sequence of positive offsets to decrease monotonically. -/
theorem beta_cluster_interval {b : ℝ} :
    (∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[>] 0) ∧
      Tendsto (fun j => Real.log (spontaneous (onset + t j)) / Real.log (t j))
        atTop (𝓝 b)) ↔ b ∈ Icc betaLower betaUpper := by
  constructor
  · rintro ⟨t,ht,hb⟩
    exact beta_limit_in_interval ordered_square ht hb
  · intro hb
    obtain ⟨t,_,_,ht,hl⟩ := beta_offset_limit ordered_square hb
    exact ⟨t,ht,hl⟩

/-- This is an existence criterion. Neither side of the equivalence is
assumed in any of the bounds or the cluster interval theorem. -/
theorem beta_existence :
    (∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b) ↔
      betaLower = betaUpper :=
  beta_exists_iff ordered_square

theorem beta_if_exists {b : ℝ} (hb : HasPower (fun t => spontaneous (onset+t)) b) :
    b ∈ Icc (0:ℝ) (1/2) := by
  obtain ⟨hl,hu⟩ := (beta_power_iff_endpoints ordered_square).mp hb
  exact ⟨beta_bounds.1.trans_eq hl, hu.symm.trans_le beta_bounds.2.2⟩

end Cubic
