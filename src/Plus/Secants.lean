import Plus.Pin

/-! One logarithmic tangent inequality at a fixed set of pins yields both
comparisons after applying it in opposite directions. -/
noncomputable section
namespace Cubic.Plus
open Finset

variable {N : ℕ} [NeZero N]

theorem log_tangent (A : Finset (T N)) (K x y : ℝ) :
    (y - x) * (∑ v, mean A K x v) ≤ Real.log (Z A K y) - Real.log (Z A K x) := by
  let d := Real.log (Z A K y) - Real.log (Z A K x)
  have hx := Z_pos A K x
  have hy := Z_pos A K y
  have hs (σ : Spins N) :
      (y - x) * (total σ * w A K x σ) + (1 - d) * w A K x σ ≤
        w A K y σ * Real.exp (-d) := by
    have hw : w A K x σ * Real.exp ((y-x)*total σ - d) = w A K y σ * Real.exp (-d) := by
      by_cases hp : pinned A σ
      · simp only [w, ite_eq_left hp, W, ← Real.exp_add]
        congr 1
        ring
      · simp [w, hp]
    rw [← hw, show (y - x) * (total σ * w A K x σ) + (1 - d) * w A K x σ =
      w A K x σ * ((y-x)*total σ - d + 1) by ring]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (w_nn _ _ _ _)
  have hi := sum_le_sum (s := univ) fun σ _ => hs σ
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul] at hi
  have he : Z A K y * Real.exp (-d) = Z A K x := by
    rw [show -d = Real.log (Z A K x) - Real.log (Z A K y) by unfold d; ring,
      Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    exact mul_div_cancel₀ _ hy.ne'
  change (y - x) * (∑ σ, total σ * w A K x σ) + (1 - d) * Z A K x ≤
    Z A K y * Real.exp (-d) at hi
  rw [he] at hi
  simp only [mean, ← sum_div]
  rw [sum_comm, ← mul_div_assoc, div_le_iff₀ hx]
  simp only [total, sum_mul] at hi
  change _ ≤ d * Z A K x
  linarith only [hi]

theorem pressure_upper {h c K : ℝ} (hh : 0 < h)
    (hu : ∀ v : T N, mean ∅ K h v ≤ c) :
    fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N ≤ c * h := by
  have ht := log_tangent (∅ : Finset (T N)) K h 0
  rw [Z_empty, Z_empty] at ht
  have hs := sum_le_sum (s := univ) fun v _ => hu v
  rw [sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow] at hs
  have hn : 0 < (N:ℝ)^3 := by have := NeZero.pos N; positivity
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div]
  rw [div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hs hh.le, ht]

theorem pressure_lower {h c K : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (A : Finset (T N))
    (hl : ∀ v : T N, c ≤ mean A K 0 v) :
    c * h ≤ fieldPeriodicPressure K h N - fieldPeriodicPressure K 0 N +
      (A.card : ℝ) / (N:ℝ)^3 * Real.log 2 := by
  have ht := log_tangent A K 0 h
  have hs := sum_le_sum (s := univ) fun v _ => hl v
  rw [sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow] at hs
  have hn : 0 < (N:ℝ)^3 := by have := NeZero.pos N; positivity
  simp only [fieldPeriodicPressure, dite_eq_right (NeZero.ne N), ← sub_div]
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left hs hh.le, ht, pin_cost hK A,
    Real.log_le_log (Z_pos _ _ _) (Z_le A K h)]

end Cubic.Plus
