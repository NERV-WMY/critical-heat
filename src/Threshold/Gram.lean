import Mathlib

/-!
Reflection across a matching of boundary bonds. At one bond the Gaussian
factor is expanded in powers of the product of the boundary values. For
each power its two factors are absorbed into the two configuration weights.
The weights may be signed.
-/
noncomputable section
namespace Cubic
open Finset

variable {α ι : Type*} [Fintype ι]

private def onBonds (s : Finset α) (f : ι → ℝ) (u : ι → α → ℝ)
    (g : ι → ℝ) (v : ι → α → ℝ) : ℝ :=
  ∑ i, ∑ j, f i * g j * ∏ a ∈ s, Real.exp (-(u i a - v j a)^2 / 2)

private def weightedPower (a : α) (n : ℕ) (f : ι → ℝ) (u : ι → α → ℝ) (i : ι) : ℝ :=
  f i * Real.exp (-(u i a)^2 / 2) * u i a ^ n

private theorem gaussian_term (c d x y w : ℝ) :
    HasSum (fun n : ℕ =>
      (c * Real.exp (-x^2 / 2) * x^n) * (d * Real.exp (-y^2 / 2) * y^n) * w / n.factorial)
      (c * d * (Real.exp (-(x-y)^2 / 2) * w)) := by
  have hs : HasSum (fun n : ℕ => (x * y)^n / n.factorial) (Real.exp (x * y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  rw [show -(x-y)^2 / 2 = -x^2 / 2 + -y^2 / 2 + x*y by ring, Real.exp_add, Real.exp_add]
  convert! hs.mul_left (c * d * Real.exp (-x^2 / 2) * Real.exp (-y^2 / 2) * w) using 1
  · funext n
    rw [mul_pow]
    ring
  · ring

private theorem gaussian_insert [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (f : ι → ℝ) (u : ι → α → ℝ) (g : ι → ℝ) (v : ι → α → ℝ) :
    HasSum (fun n : ℕ =>
      onBonds s (weightedPower a n f u) u (weightedPower a n g v) v / n.factorial)
      (onBonds (insert a s) f u g v) := by
  simp_rw [onBonds, sum_div, prod_insert ha]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  exact gaussian_term (f i) (g j) (u i a) (v j a) _

private theorem onBonds_le (s : Finset α) (f : ι → ℝ) (u : ι → α → ℝ)
    (g : ι → ℝ) (v : ι → α → ℝ) :
    2 * onBonds s f u g v ≤ onBonds s f u f u + onBonds s g v g v := by
  classical
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    simp only [onBonds, prod_empty, mul_one, ← mul_sum, ← sum_mul]
    linarith only [sq_nonneg ((∑ i, f i) - ∑ j, g j)]
  | @insert a s ha ih =>
    refine hasSum_le ?_ ((gaussian_insert ha f u g v).mul_left 2)
      ((gaussian_insert ha f u f u).add (gaussian_insert ha g v g v))
    intro n
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (ih _ _) (Nat.cast_nonneg _)

/-- Interaction of two halves through the Gaussian boundary factors. -/
def gaussianPair [Fintype α] (f : ι → ℝ) (u : ι → α → ℝ)
    (g : ι → ℝ) (v : ι → α → ℝ) : ℝ :=
  ∑ i, ∑ j, f i * g j * ∏ a, Real.exp (-(u i a - v j a)^2 / 2)

/-- Twice the original sum is bounded by the sum of the two reflections. -/
theorem gaussianPair_le [Fintype α] (f : ι → ℝ) (u : ι → α → ℝ)
    (g : ι → ℝ) (v : ι → α → ℝ) :
    2 * gaussianPair f u g v ≤ gaussianPair f u f u + gaussianPair g v g v :=
  onBonds_le univ f u g v

end Cubic
