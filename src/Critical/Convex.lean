import Cubic

/-!
Convexity and a one-sided bound in the reduced field. Both estimates hold on
every torus of positive side length before taking the thermodynamic limit.
-/

noncomputable section
namespace Cubic
open Filter Finset

/-- Apply convexity of the exponential to the log probabilities at two fields.
The probabilities at either endpoint sum to one. -/
private theorem log_fieldSpinSum_convex (N : ℕ) [NeZero N] (K : ℝ) :
    ConvexOn ℝ Set.univ (fun h => Real.log (fieldSpinSum N K h)) := by
  let J (σ : Config N) :=
    K * ∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))
  let M (σ : Config N) := ∑ v : Site N, sign (σ v)
  have normalize (t c : ℝ) :
      (∑ σ : Config N, Real.exp (J σ + t * M σ - c)) = fieldSpinSum N K t / Real.exp c := by
    simp only [Real.exp_sub, ← sum_div]
    rfl
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [Real.log_le_iff_le_exp (fieldSpinSum_pos N K _), ← div_le_one (Real.exp_pos _),
    ← normalize]
  calc
    _ ≤ ∑ σ : Config N, (a * Real.exp (J σ + x * M σ - Real.log (fieldSpinSum N K x)) +
        b * Real.exp (J σ + y * M σ - Real.log (fieldSpinSum N K y))) := by
      apply sum_le_sum
      intro σ _
      rw [show J σ + (a * x + b * y) * M σ -
            (a * Real.log (fieldSpinSum N K x) + b * Real.log (fieldSpinSum N K y)) =
          a * (J σ + x * M σ - Real.log (fieldSpinSum N K x)) +
            b * (J σ + y * M σ - Real.log (fieldSpinSum N K y)) by
          linear_combination -J σ * hab]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = 1 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, normalize, normalize,
        Real.exp_log (fieldSpinSum_pos N K x), Real.exp_log (fieldSpinSum_pos N K y),
        div_self (fieldSpinSum_pos N K x).ne', div_self (fieldSpinSum_pos N K y).ne',
        mul_one, mul_one, hab]

/-- Convexity in the physical reduced field survives division by the volume
and pointwise passage to the infinite-volume pressure. -/
theorem field_convex {K : ℝ} (hK : 0 ≤ K) : ConvexOn ℝ Set.univ (fieldPressure K) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto (field_pressure_limit _ hK)
    (((field_pressure_limit x hK).const_mul a).add ((field_pressure_limit y hK).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right
    ((log_fieldSpinSum_convex N K).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
    (by positivity)

private theorem fieldSpinSum_upper (N : ℕ) [NeZero N] (K : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    fieldSpinSum N K h ≤ fieldSpinSum N K 0 * Real.exp (h * (N : ℝ)^3) := by
  unfold fieldSpinSum
  rw [sum_mul]
  apply sum_le_sum
  intro σ _
  rw [← Real.exp_add, zero_mul, add_zero]
  refine Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hh))
  calc
    _ ≤ ∑ _v : Site N, (1 : ℝ) := by
      apply sum_le_sum
      intro v _
      cases σ v <;> norm_num [sign]
    _ = _ := by rw [sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow, mul_one]

/-- For a nonnegative field the pressure gain per site is at most the field. -/
theorem field_upper {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : 0 ≤ h) :
    fieldPressure K h - fieldPressure K 0 ≤ h := by
  apply le_of_tendsto ((field_pressure_limit h hK).sub (field_pressure_limit 0 hK))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N)]
  rw [← sub_div, div_le_iff₀ (by positivity : 0 < (N : ℝ)^3), sub_le_iff_le_add']
  have hs := Real.log_le_log (fieldSpinSum_pos N K h) (fieldSpinSum_upper N K hh)
  rwa [Real.log_mul (fieldSpinSum_pos N K 0).ne' (Real.exp_pos _).ne', Real.log_exp] at hs

end Cubic
