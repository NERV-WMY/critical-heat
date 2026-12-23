import Cubic

/-!
Spin reversal makes the finite fugacity polynomial reciprocal. Together with
the disk bound this places all inverse roots on the unit circle and fixes
their number, including multiplicities. Pairing a factor with its complex
conjugate gives the change in log partition sum at real reduced field `h`.
-/

namespace Cubic
open Finset

variable {N : ℕ} [NeZero N] {q : ℝ}

/-- Each reversed site interchanges the factors `1` and `z`, with all bonds unchanged. -/
private theorem phi_reciprocal (N : ℕ) [NeZero N] (q : ℝ) {z : ℂ} (hz : z ≠ 0) :
    phi N q z = z ^ (N ^ 3) * phi N q z⁻¹ := by
  let flip : Equiv.Perm (Config N) := (Equiv.refl (Site N)).arrowCongr Equiv.boolNot
  unfold phi
  rw [mul_sum]
  apply Fintype.sum_equiv flip
  intro σ
  have he (v : Site N) : flip σ v = !(σ v) := rfl
  have hw : weight q (flip σ) = weight q σ := by simp [weight, he, bond]
  have hm : mono z σ = z ^ (N ^ 3) * mono z⁻¹ (flip σ) := by
    have hp : z ^ (N ^ 3) = ∏ _ : Site N, z := by simp
    unfold mono
    rw [hp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    cases hσ : σ v <;> simp [he, hσ, hz]
  rw [hw, hm, mul_left_comm]

namespace Spectrum
variable (s : Spectrum N q)

/-- Reversing every factor leaves a possible power of `z` for the missing degree. -/
private theorem reversed_factors :
    (fun z : ℂ => ∏ i, (1 - s.f i * z)) =
      fun z => z ^ (N ^ 3 - s.n) * ∏ i, (z - s.f i) := by
  apply Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (by fun_prop) (by fun_prop)
  intro z hz
  change z ≠ 0 at hz
  have hp : z ^ (N ^ 3) = z ^ (N ^ 3 - s.n) * ∏ _ : Fin s.n, z := by
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel s.count]
  dsimp only
  rw [← s.factor, phi_reciprocal N q hz, s.factor, hp, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hz, mul_one]

/-- The polynomial has degree equal to the number of spins. -/
theorem count_eq : s.n = N ^ 3 := by
  by_contra h
  have hd : N ^ 3 - s.n ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne s.count h)
  have he := congrFun s.reversed_factors 0
  simp [hd] at he

/-- Each inverse root has norm one since the product of their norms is one. -/
theorem norm_eq_one (i : Fin s.n) : ‖s.f i‖ = 1 := by
  have he := congrArg norm (congrFun s.reversed_factors 0)
  have hp : 1 = ∏ j, ‖s.f j‖ := by simpa [s.count_eq, norm_prod] using he
  refine le_antisymm (s.small i) ?_
  rw [hp, ← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => s.small j))

variable {K : ℝ} (s : Spectrum N (Real.exp (-2 * K)))

/-- At zero field the physical partition sum is strictly positive. -/
theorem one_sub_ne_zero (i : Fin s.n) : 1 - s.f i ≠ 0 := by
  have hp : 0 < ‖phi N (Real.exp (-2 * K)) 1‖ := by
    rw [norm_phi_one N _ (Real.exp_pos _)]
    exact partition_pos _ _ (Real.exp_pos _).le _ zero_le_one
  have hn := norm_pos_iff.mp hp
  rw [s.factor] at hn
  simpa using prod_ne_zero_iff.mp hn i (mem_univ i)

/-- Distribute the field prefactor over all roots, once per spin. -/
private theorem field_product (h : ℝ) :
    fieldSpinSum N K h = Real.exp (3 * K * (N : ℝ) ^ 3) *
      ∏ i, ‖(Real.exp h : ℂ) - s.f i * (Real.exp (-h) : ℂ)‖ := by
  have hphi : partition N (Real.exp (-2 * K)) (Real.exp (-2 * h)) =
      ∏ i, ‖1 - s.f i * (Real.exp (-2 * h) : ℂ)‖ := by
    rw [← norm_prod, ← s.factor, phi_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (partition_pos _ _ (Real.exp_pos _).le _ (Real.exp_pos _).le)]
  have he : Real.exp (h * (N : ℝ) ^ 3) = ∏ _ : Fin s.n, Real.exp h := by
    rw [prod_const, card_univ, Fintype.card_fin, s.count_eq, ← Real.exp_natCast_mul,
      Nat.cast_pow, mul_comm]
  rw [fieldSpinSum_eq, add_mul, Real.exp_add, mul_assoc, he, hphi, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  have hn : Real.exp h = ‖(Real.exp h : ℂ)‖ := by simp
  conv_lhs => lhs; rw [hn]
  rw [← norm_mul, mul_sub, mul_one, mul_left_comm, ← Complex.ofReal_mul,
    ← Real.exp_add, show h + -2 * h = -h by ring]

private theorem shifted_norm_sq (z : ℂ) (hz : ‖z‖ = 1) (h : ℝ) :
    ‖(Real.exp h : ℂ) - z * (Real.exp (-h) : ℂ)‖ ^ 2 =
      ‖1 - z‖ ^ 2 + 4 * Real.sinh h ^ 2 := by
  have hz' : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have he : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Real.sinh_eq]
  linear_combination (Real.exp (-h) ^ 2 - 1) * hz' + 2 * (1 - z.re) * he

/-- The change in the unnormalized log partition sum at any real field. -/
theorem log_field_gain (h : ℝ) :
    Real.log (fieldSpinSum N K h) - Real.log (fieldSpinSum N K 0) =
      (∑ i : Fin s.n, Real.log (1 + (4 / ‖1 - s.f i‖ ^ 2) * Real.sinh h ^ 2)) / 2 := by
  have hr : (fieldSpinSum N K h / fieldSpinSum N K 0) ^ 2 =
      ∏ i, (1 + (4 / ‖1 - s.f i‖ ^ 2) * Real.sinh h ^ 2) := by
    rw [s.field_product h, s.field_product 0, mul_div_mul_left _ _ (Real.exp_pos _).ne',
      ← prod_div_distrib, ← prod_pow]
    apply prod_congr rfl
    intro i _
    simp only [Real.exp_zero, neg_zero, Complex.ofReal_one, mul_one]
    rw [div_pow, shifted_norm_sq _ (s.norm_eq_one i) h]
    have hn := norm_ne_zero_iff.mpr (s.one_sub_ne_zero i)
    field_simp
  have hp (i : Fin s.n) (_ : i ∈ univ) :
      1 + (4 / ‖1 - s.f i‖ ^ 2) * Real.sinh h ^ 2 ≠ 0 := by positivity
  rw [← Real.log_div (fieldSpinSum_pos N K h).ne' (fieldSpinSum_pos N K 0).ne',
    ← Real.log_prod hp, ← hr, Real.log_pow]
  push_cast
  ring

end Spectrum
end Cubic
