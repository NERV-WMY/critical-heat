import Cubic.FieldPartition
import Cubic.FieldDisplay

/-!
The physical partition function is fieldSpinSum. The finite formulas are
fieldSpinSum_eq_expanded and fieldSpinSum_eq_grid. The thermodynamic
formula is field_display_limit. Throughout, H is the reduced field h.
-/

noncomputable section
namespace Cubic
open Filter Topology Finset

/-- Natural logarithm per spin. The value at side zero is immaterial to the limit. -/
def fieldPeriodicPressure (K H : ℝ) (N : ℕ) : ℝ :=
  if h : N = 0 then 0 else
    have : NeZero N := ⟨h⟩
    Real.log (fieldSpinSum N K H) / (N:ℝ)^3

theorem fieldSpinSum_abs (N : ℕ) [NeZero N] (K H : ℝ) :
    fieldSpinSum N K |H| = fieldSpinSum N K H := by
  rcases le_total 0 H with hh | hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_nonpos hh, fieldSpinSum_even]

theorem fieldSpinSum_pos (N : ℕ) [NeZero N] (K H : ℝ) :
    0 < fieldSpinSum N K H := by
  rw [fieldSpinSum_eq]
  exact mul_pos (Real.exp_pos _) (partition_pos N _ (Real.exp_pos _).le _ (Real.exp_pos _).le)

theorem fieldSpinSum_zero (N : ℕ) [NeZero N] (K : ℝ) :
    fieldSpinSum N K 0 = spinSum N K := by
  simp [fieldSpinSum_eq, spinSum_eq]

theorem fieldPeriodic_eq (N : ℕ) [NeZero N] (K H : ℝ) :
    fieldPeriodicPressure K H N = 3*K + |H| +
      Real.log (partition N (Real.exp (-2*K)) (fieldActivity H)) / (N:ℝ)^3 := by
  have hp := partition_pos N _ (Real.exp_pos (-2*K)).le _ (fieldActivity_pos H).le
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  change Real.log (fieldSpinSum N K H) / (N:ℝ)^3 = _
  rw [← fieldSpinSum_abs, fieldSpinSum_eq]
  unfold fieldActivity at *
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

variable {K : ℝ}

theorem field_torus_truncation (H : ℝ) (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |fieldPeriodicPressure K H N - fieldApprox K H N| ≤ tail N := by
  have : NeZero N := ⟨by omega⟩
  rw [fieldPeriodic_eq]
  exact field_log_truncation H hK hN

theorem field_torus_error (H : ℝ) (hK : 0 ≤ K) {N : ℕ} (hN : 3 ≤ N) :
    |fieldPeriodicPressure K H N - fieldPressure K H| ≤ 2 * tail N := by
  rw [two_mul]
  refine (abs_sub_le _ (fieldApprox K H N) _).trans
    (add_le_add (field_torus_truncation H hK hN) ?_)
  rw [abs_sub_comm]
  exact field_truncation H hK (by omega)

theorem field_pressure_limit (H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure K H) atTop (𝓝 (fieldPressure K H)) := by
  have ht : Tendsto (fun N => 2 * tail N) atTop (𝓝 0) := by
    simpa using tendsto_tail.const_mul (2:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, ht.eventually (gt_mem_nhds hε)] with N hN hε'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (field_torus_error H hK hN) hε'

/-- The pressure with the printed two-angle coefficient. Put n = j + 2. -/
theorem field_display_limit (H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure K H) atTop
      (𝓝 (3*K + |H| + ∑' j : ℕ,
        3 / (2 * (((j+2:ℕ):ℝ) - 1) * (((j+2:ℕ):ℝ) + 2)) *
        (1 - displayedCoefficient K H (j+2)))) := by
  simp_rw [← fieldCoefficient_display]
  exact field_pressure_limit H hK

theorem field_pressure_formula (H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fieldPeriodicPressure K H) atTop (𝓝 (fieldPressure K H)) ∧
    Summable (fun j => |fieldTerm K H j|) ∧
    (∀ M, 1 ≤ M → |fieldPressure K H - fieldApprox K H M| ≤ tail M) ∧
    (∀ N, 3 ≤ N → |fieldPeriodicPressure K H N - fieldPressure K H| ≤ 2 * tail N) := by
  exact ⟨field_pressure_limit H hK, (fieldSummable H hK).abs,
    fun _ hM => field_truncation H hK hM, fun _ hN => field_torus_error H hK hN⟩

end Cubic
