import Cubic.Physical

/-!
The generating polynomial and the marked spin at zero. Translation of the
entire spin configuration identifies the mark with the spatial average.
The undivided derivative identity is valid also at fugacity zero and at
roots of the polynomial.
-/

noncomputable section

namespace Cubic
open Finset Polynomial

variable {N : ℕ} [NeZero N]

def Q (N : ℕ) [NeZero N] (q : ℝ) : Polynomial ℂ :=
  ∑ σ : Config N, C (weight q σ : ℂ) * X ^ downCount σ

theorem eval_Q (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) :
    (Q N q).eval z = phi N q z := by
  simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, phi, mono_eq_pow]

theorem degree_Q (N : ℕ) [NeZero N] (q : ℝ) : (Q N q).natDegree ≤ N^3 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_C_mul_X_pow_le _ _).trans
  unfold downCount
  exact (card_filter_le _ _).trans (by rw [card_univ, card_site])

private lemma eval_deriv_term (a z : ℂ) (m : ℕ) :
    z * (derivative (C a * X ^ m)).eval z = (m : ℂ) * (a * z ^ m) := by
  rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]
  cases m with
  | zero => simp
  | succ m =>
      rw [Nat.succ_sub_one, pow_succ]
      ring

lemma eval_deriv_Q (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) :
    z * (Q N q).derivative.eval z =
      ∑ σ : Config N, (downCount σ : ℂ) * ((weight q σ : ℂ) * mono z σ) := by
  unfold Q
  rw [derivative_sum, eval_finsetSum, Finset.mul_sum]
  simp only [eval_deriv_term, mono_eq_pow]

private def shift (v : Site N) : Equiv.Perm (Config N) :=
  (Equiv.addLeft v).symm.arrowCongr (Equiv.refl Bool)

omit [NeZero N] in
private lemma shift_apply (v : Site N) (σ : Config N) (w : Site N) :
    shift v σ w = σ (v + w) := rfl

private lemma weight_shift (q : ℝ) (v : Site N) (σ : Config N) :
    weight q (shift v σ) = weight q σ := by
  let f (w : Site N) := ∏ d : Fin 3, bond q (σ w) (σ (w + step N d))
  have he : (∏ w, f (v+w)) = ∏ w, f w := Equiv.prod_comp (Equiv.addLeft v) f
  simpa only [f, weight, shift_apply, add_assoc] using he

private lemma mono_shift (z : ℂ) (v : Site N) (σ : Config N) :
    mono z (shift v σ) = mono z σ :=
  Equiv.prod_comp (Equiv.addLeft v) (fun w => if σ w then z else 1)

private lemma marked_shift (q : ℝ) (z : ℂ) (v : Site N) :
    (∑ σ : Config N, (sign (σ v) : ℂ) * ((weight q σ : ℂ) * mono z σ)) = marked N q z := by
  unfold marked
  rw [← Equiv.sum_comp (shift v) (fun σ : Config N =>
    (sign (σ 0) : ℂ) * ((weight q σ : ℂ) * mono z σ))]
  simp only [weight_shift, mono_shift, shift_apply, add_zero]

private lemma sum_sign (σ : Config N) :
    (∑ v : Site N, (sign (σ v) : ℂ)) = (N : ℂ)^3 - 2 * downCount σ := by
  have hs (b : Bool) : (sign b : ℂ) = 1 - 2 * (if b then 1 else 0) := by
    cases b <;> norm_num [sign]
  simp only [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul, Nat.cast_pow, mul_one, downCount]

theorem marked_deriv (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) :
    (N : ℂ)^3 * marked N q z = (N : ℂ)^3 * phi N q z - 2 * (z * (Q N q).derivative.eval z) := by
  calc
    _ = ∑ _v : Site N, marked N q z := by
      rw [sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow]
    _ = ∑ v : Site N, ∑ σ : Config N,
        (sign (σ v) : ℂ) * ((weight q σ : ℂ) * mono z σ) :=
      sum_congr rfl fun v _ => (marked_shift q z v).symm
    _ = _ := by
      rw [sum_comm, eval_deriv_Q, phi, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro σ _
      rw [← Finset.sum_mul, sum_sign]
      ring

theorem mag_deriv (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) (hz : phi N q z ≠ 0) :
    (mag N q z - 1)/2 = -z * ((Q N q).derivative.eval z / (Q N q).eval z) / (N : ℂ)^3 := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mag, eval_Q]
  field_simp
  linear_combination marked_deriv N q z

end Cubic
