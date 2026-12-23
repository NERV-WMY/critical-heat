import Cubic.Partition
import Cubic.Grid

/-!
A real uniform field contributes one Boltzmann factor at every site. The
interaction still uses each positive coordinate bond, including the seams.
The integral and the finite grid below use the same six factors per site.
-/

noncomputable section
namespace Cubic

/-- Physical partition sum on the periodic cube in a uniform reduced field. -/
def fieldSpinSum (N : ℕ) [NeZero N] (K h : ℝ) : ℝ :=
  ∑ σ : Config N, Real.exp
    (K * (∑ v : Site N, ∑ d : Fin 3, sign (σ v) * sign (σ (v + step N d))) +
      h * ∑ v : Site N, sign (σ v))

/-- Relative to all spins up, each disagreeing bond costs `2*K` and each down
spin costs `2*h`. This factorization works for either sign of both parameters. -/
theorem fieldSpinSum_eq (N : ℕ) [NeZero N] (K h : ℝ) :
    fieldSpinSum N K h = Real.exp ((3*K+h)*(N : ℝ)^3) *
      partition N (Real.exp (-2*K)) (Real.exp (-2*h)) := by
  have hb (a b : Bool) :
      Real.exp (K * (sign a * sign b)) = Real.exp K * bond (Real.exp (-2*K)) a b := by
    cases a <;> cases b <;> simp [sign, bond, ← Real.exp_add] <;> ring_nf
  have hs (a : Bool) :
      Real.exp (h * sign a) = Real.exp h * (if a then Real.exp (-2*h) else 1) := by
    cases a <;> simp [sign, ← Real.exp_add]
    ring_nf
  rw [fieldSpinSum, partition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Real.exp_add, add_mul, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum, hb, hs, Finset.prod_mul_distrib,
    ← Finset.prod_filter, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_site, weight, downCount]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- Simultaneously reversing all spins negates the field term and preserves
each bond term. -/
theorem fieldSpinSum_even (N : ℕ) [NeZero N] (K h : ℝ) :
    fieldSpinSum N K (-h) = fieldSpinSum N K h := by
  let flip : Equiv.Perm (Config N) := (Equiv.refl (Site N)).arrowCongr Equiv.boolNot
  unfold fieldSpinSum
  apply Fintype.sum_equiv flip
  intro σ
  have hf (v : Site N) : sign (flip σ v) = -sign (σ v) := by
    change sign (!(σ v)) = -sign (σ v)
    cases σ v <;> norm_num [sign]
  simp only [hf, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg]

/-- The integrand and the grid samples share this explicit coordinate product.
The floor in each incoming index implements periodic wraparound at zero. -/
def fieldExpandedIntegrand (N : ℕ) (K h θ : ℝ) : ℂ :=
  ∏ x ∈ Finset.range N, ∏ y ∈ Finset.range N, ∏ z ∈ Finset.range N,
    ((Real.exp h : ℂ) + (Real.exp (-h) : ℂ) * (
      ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y + (N : ℤ)^2*z)))) *
      ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (-Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - x) / N⌋ +
            (N : ℤ)*y + (N : ℤ)^2*z)))) *
      (((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y + (N : ℤ)^2*z) + 1))) *
       ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (-Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*((y : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - y) / N⌋) +
            (N : ℤ)^2*z) + 1)))) *
      (((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y + (N : ℤ)^2*z) + 2))) *
       ((Real.exp (-2*K) : ℂ) + (Real.sqrt (1 - Real.exp (-4*K)) : ℂ) *
        Complex.exp (-Complex.I * θ * (2 : ℂ) ^
          (3 * ((x : ℤ) + (N : ℤ)*y +
            (N : ℤ)^2*((z : ℤ) - 1 + (N : ℤ)*⌊((N : ℝ) - z) / N⌋)) + 2))))))

/-- Extract one factor `exp h` per site to recover the channel product with
fugacity `exp (-2*h)`. The identity holds at every angle before averaging. -/
theorem fieldExpandedIntegrand_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K h θ : ℝ) :
    fieldExpandedIntegrand N K h θ =
      (Real.exp (h*(N : ℝ)^3) : ℂ) *
        ∏ v : Site N, (1 + (Real.exp (-2*h) : ℂ) * channel (Real.exp (-2*K)) v θ) := by
  have hq : (Real.exp (-2*K))^2 = Real.exp (-4*K) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hv : (Real.exp (h*(N : ℝ)^3) : ℂ) = ∏ _v : Site N, (Real.exp h : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, card_site, ← Complex.ofReal_pow,
      ← Real.exp_natCast_mul, Nat.cast_pow, mul_comm]
  have hs (x : ℂ) : (Real.exp h : ℂ) * (1 + (Real.exp (-2*h) : ℂ) * x) =
      (Real.exp h : ℂ) + (Real.exp (-h) : ℂ) * x := by
    rw [mul_add, mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show h + -2*h = -h by ring]
  unfold fieldExpandedIntegrand
  rw [Expanded.coordinates, hv, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [hs, channel, Fin.prod_univ_three, hq]
  simp only [Expanded.out_wave, freq, Pi.sub_apply, step]
  simp [Expanded.predecessor hN]

/-- The expanded product is continuous even at zero coupling. -/
theorem fieldExpanded_integrable (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K h : ℝ) :
    IntervalIntegrable (fieldExpandedIntegrand N K h) MeasureTheory.volume 0 (2 * Real.pi) := by
  rw [funext (fieldExpandedIntegrand_eq N hN K h)]
  apply Continuous.intervalIntegrable
  unfold channel wave
  fun_prop

private lemma fieldSpinSum_of_mean (N : ℕ) [NeZero N] (K h : ℝ) {C S : ℂ} (hC : C ≠ 0)
    (hS : S = (Real.exp (h*(N : ℝ)^3) : ℂ) *
      (C * phi N (Real.exp (-2*K)) (Real.exp (-2*h) : ℂ))) :
    (fieldSpinSum N K h : ℂ) = (Real.exp (3*K*(N : ℝ)^3) : ℂ) / C * S := by
  rw [hS, phi_real, fieldSpinSum_eq, add_mul, Real.exp_add, Complex.ofReal_mul,
    Complex.ofReal_mul, mul_left_comm _ C, ← mul_assoc _ C, div_mul_cancel₀ _ hC, mul_assoc]

/-- One angular integral for the physical partition sum in any real field. -/
theorem fieldSpinSum_eq_expanded (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K h : ℝ) (hK : 0 ≤ K) :
    (fieldSpinSum N K h : ℂ) =
      (Real.exp (3*K*(N : ℝ)^3) : ℂ) / (2 * Real.pi : ℂ) *
        (∫ θ in (0 : ℝ)..2*Real.pi, fieldExpandedIntegrand N K h θ) := by
  have hq : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hI := inner_eq N (Real.exp_pos (-2*K)) hq (Real.exp (-2*h) : ℂ) false
  simp only [innerAngle, Bool.false_eq_true, false_and, ite_false, one_mul] at hI
  apply fieldSpinSum_of_mean
  · exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  · simp_rw [fieldExpandedIntegrand_eq N hN]
    rw [intervalIntegral.integral_const_mul, hI]

/-- The same physical sum by exactly `2^(3*N^3)` equally spaced angles. -/
theorem fieldSpinSum_eq_grid (N : ℕ) [NeZero N] (hN : 3 ≤ N) (K h : ℝ) (hK : 0 ≤ K) :
    (fieldSpinSum N K h : ℂ) =
      (Real.exp (3*K*(N : ℝ)^3) : ℂ) / (2 : ℂ)^(3*N^3) *
        ∑ m ∈ Finset.range (2^(3*N^3)),
          fieldExpandedIntegrand N K h (2 * Real.pi * m / (2 : ℝ)^(3*N^3)) := by
  have hq : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply fieldSpinSum_of_mean
  · norm_num
  · simp_rw [fieldExpandedIntegrand_eq N hN]
    rw [← Finset.mul_sum, grid_sum_fugacity N (Real.exp_pos (-2*K)) hq]

end Cubic
