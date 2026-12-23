import HankelRate.Rates

/-! The scalar alternatives use nonnegative magnitudes throughout.
The local propagation steps divide by neither endpoint. -/
noncomputable section
namespace CubicInput.Range.Hankel
open Filter
open scoped Topology

theorem lower_step {x y z a d : ℝ} (hy : 0 < y) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hd : 0 ≤ d) (hxy : a*x ≤ y)
    (he : |x*z - y^2| ≤ d*y^2) : (a-d)*y ≤ z := by
  apply le_of_mul_le_mul_right _ hy
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp he).1 ha
  have hu := mul_le_mul_of_nonneg_right hxy hz
  have hv := mul_nonneg (sub_nonneg.mpr ha') (mul_nonneg hd (sq_nonneg y))
  linarith only [ht,hu,hv]

theorem upper_step {x y z a d : ℝ} (hy : 0 < y) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hd : 0 ≤ d) (hxy : y ≤ a*x)
    (he : |x*z - y^2| ≤ d*y^2) : z ≤ (a+d)*y := by
  apply le_of_mul_le_mul_right _ hy
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp he).2 ha
  have hu := mul_le_mul_of_nonneg_right hxy hz
  have hv := mul_nonneg (sub_nonneg.mpr ha') (mul_nonneg hd (sq_nonneg y))
  linarith only [ht,hu,hv]

variable {x : ℕ → ℝ} {a : ℝ}

theorem record_step (hx : ∀ n, 0 ≤ x n) (hbad : ¬ Decay x) (ha : 0 < a)
    (ha' : a < 1) (N : ℕ) :
    ∃ n ≥ N, a*x n < x (n+1) ∧ a^(n+1) ≤ x (n+1) := by
  by_contra! he
  let M := max 1 (x N / a^N)
  have hm : 1 ≤ M := le_max_left _ _
  apply hbad
  apply from_tail (N := N) (one_pos.trans_le hm) ha ha'
  intro n hn
  rw [abs_of_nonneg (hx _)]
  induction n, hn using Nat.le_induction with
  | base => exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  | succ n hn ih =>
    by_cases h : a*x n < x (n+1)
    · exact (he n hn h).le.trans (le_mul_of_one_le_left (by positivity) hm)
    · exact (le_of_not_gt h).trans
        ((mul_le_mul_of_nonneg_left ih ha.le).trans_eq (by rw [pow_succ]; ring))

end CubicInput.Range.Hankel
