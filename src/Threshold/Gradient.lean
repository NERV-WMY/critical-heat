import Cubic

/-!
Gaussian domination at coupling one controls the second moment of every
linear combination of spin differences. Expanding the squares removes
one unit in the exponent per positive coordinate bond. The resulting
common factor cancels before the small-shift limit.
-/
noncomputable section
namespace Cubic
open Filter Topology Finset

private theorem exp_pair_lower (x : ℝ) :
    2 + x^2 ≤ Real.exp x + Real.exp (-x) := by
  have hx : 0 ≤ |x| / 2 := by positivity
  have hs := pow_le_pow_left₀ hx (Real.self_le_sinh_iff.mpr hx) 2
  have he := Real.cosh_two_mul (|x| / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_abs,
    Real.cosh_sq, Real.cosh_eq] at he
  rw [div_pow, sq_abs] at hs
  linarith only [he, hs]

private theorem variance_from_exp {ι : Type*} [Fintype ι]
    (w g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    (h : ∀ t : ℝ, (∑ i, w i * Real.exp (t * g i)) ≤
      Real.exp (t^2 * C / 2) * ∑ i, w i) :
    (∑ i, w i * g i ^ 2) ≤ (∑ i, w i) * C := by
  have hb (t : ℝ) : 2 * (∑ i, w i) + t^2 * (∑ i, w i * g i ^ 2) ≤
      2 * (Real.exp (t^2 * C / 2) * ∑ i, w i) := by
    have hm := h (-t)
    rw [neg_sq] at hm
    rw [two_mul (Real.exp _ * _)]
    refine le_trans ?_ (add_le_add (h t) hm)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [neg_mul]
    linarith only [mul_le_mul_of_nonneg_left (exp_pair_lower (t * g i)) (hw i)]
  have hl : Tendsto (fun s : ℝ => (Real.exp (s * C / 2) - 1) / s)
      (𝓝[>] 0) (𝓝 (C / 2)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const C).div_const 2).exp.tendsto_slope_zero_right
  have hl' := hl.mul_const (2 * ∑ i, w i)
  rw [show C / 2 * (2 * ∑ i, w i) = (∑ i, w i) * C by ring] at hl'
  refine ge_of_tendsto hl' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hq := hb (Real.sqrt s)
  rw [Real.sq_sqrt hs.le] at hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [hq]

variable {N : ℕ} [NeZero N]

private def gradientWeight (σ : Config N) : ℝ :=
  Real.exp (1 * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
    0 * (∑ v, sign (σ v)))

private def gradientSum (b : Site N × Fin 3 → ℝ) (σ : Config N) : ℝ :=
  ∑ e : Site N × Fin 3, b e * (sign (σ e.1) - sign (σ (e.1 + step N e.2)))

private theorem gradient_product (b : Site N × Fin 3 → ℝ) (t : ℝ) (σ : Config N) :
    (∏ e : Site N × Fin 3,
      Real.exp (-(sign (σ e.1) - sign (σ (e.1 + step N e.2)) - t * b e)^2 / 2)) =
    Real.exp (-(∑ _ : Site N × Fin 3, (1 : ℝ)) - t^2 * (∑ e, b e ^ 2) / 2) *
      (gradientWeight σ * Real.exp (t * gradientSum b σ)) := by
  have he : (∑ e : Site N × Fin 3, sign (σ e.1) * sign (σ (e.1 + step N e.2))) =
      ∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d)) := by
    rw [Fintype.sum_prod_type]
  rw [gradientWeight, gradientSum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← he,
    one_mul, zero_mul, add_zero]
  congr 1
  simp only [← sum_neg_distrib, mul_sum, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  have hs (v : Site N) : sign (σ v)^2 = 1 := by cases h : σ v <;> norm_num [sign, h]
  linear_combination -hs e.1 / 2 - hs (e.1 + step N e.2) / 2

/-- The second moment bound at K = 1, in the physical zero-field weights.
The premise is Gaussian domination for all real shifts of the labelled bonds. -/
theorem gradient_variance
    (h : ∀ b : Site N × Fin 3 → ℝ,
      (∑ σ : Config N, ∏ e : Site N × Fin 3,
        Real.exp (-(sign (σ e.1) - sign (σ (e.1 + step N e.2)) - b e)^2 / 2)) ≤
        ∑ σ : Config N, ∏ e : Site N × Fin 3,
          Real.exp (-(sign (σ e.1) - sign (σ (e.1 + step N e.2)) - 0)^2 / 2))
    (b : Site N × Fin 3 → ℝ) :
    (∑ σ : Config N,
      Real.exp (1 * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
        0 * (∑ v, sign (σ v))) *
        (∑ e : Site N × Fin 3, b e * (sign (σ e.1) - sign (σ (e.1 + step N e.2))))^2) ≤
    fieldSpinSum N 1 0 * ∑ e, (b e)^2 := by
  refine variance_from_exp gradientWeight (gradientSum b) (fun _ => (Real.exp_pos _).le)
    (∑ e, (b e)^2) ?_
  intro t
  let c := -(∑ _ : Site N × Fin 3, (1 : ℝ))
  let D := ∑ e, b e ^ 2
  have hu (u : ℝ) :
      (∑ σ : Config N, ∏ e : Site N × Fin 3,
        Real.exp (-(sign (σ e.1) - sign (σ (e.1 + step N e.2)) - u * b e)^2 / 2)) =
      Real.exp (c - u^2 * D / 2) *
        ∑ σ : Config N, gradientWeight σ * Real.exp (u * gradientSum b σ) := by
    rw [mul_sum]
    exact sum_congr rfl (fun σ _ => gradient_product b u σ)
  have hz := hu 0
  simp only [zero_mul, show (0 : ℝ)^2 = 0 by norm_num, zero_div,
    sub_zero, Real.exp_zero, mul_one] at hz
  have ht := h (fun e => t * b e)
  rw [hu t] at ht
  simp only [sub_zero] at ht
  rw [hz] at ht
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (c - t^2 * D / 2))).mp
  rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]
  exact ht

end Cubic
