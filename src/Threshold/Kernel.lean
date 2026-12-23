import Critical.Lee

/-!
At one point of the unit circle the physical coefficient is an average
of squared geometric sums. Its scale is uniform even at the point 1.
For a finite spectrum the average over roots counts multiplicities and
uses the physical spin count as denominator.
-/

noncomputable section
namespace Cubic
open Finset FilterProof

/-- Averaging the single-root coefficients recovers the physical coefficient. -/
theorem Spectrum.B_moments {N : ℕ} [NeZero N] {q : ℝ} (s : Spectrum N q) (n : ℕ) :
    B n s.moments = (∑ i, B n (fun k => (s.f i ^ k).re)) / (N : ℝ) ^ 3 := by
  have hN := NeZero.pos N
  have hc : (∑ _ : Fin s.n, (1 : ℝ)) = (N : ℝ)^3 := by simp [s.count_eq]
  unfold B Spectrum.moments
  rw [sum_add_distrib, hc, add_div, div_self (by positivity), ← mul_sum,
    sum_comm (s := univ) (t := Ico 1 n), mul_div_assoc, sum_div]
  simp_rw [← mul_sum, mul_div_assoc]

private def geomBlock (z : ℂ) (j : ℕ) := ∑ i ∈ range j, z ^ i

private lemma geomBlock_gram {z : ℂ} (hz : ‖z‖ = 1) :
    unitPt z.arg = z ∧ ∀ j, gram j z.arg = ‖geomBlock z j‖ ^ 2 := by
  have he : unitPt z.arg = z := by
    simpa [hz, unitPt, mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨he, fun j => ?_⟩
  rw [gram, he, Complex.normSq_eq_norm_sq, geomBlock]

private lemma scaled_triangles {n : ℕ} (hn : 1 ≤ n) (μ : ℕ → ℝ) :
    (n : ℝ) * (n + 1) * B n μ = 2 * ∑ j ∈ range (n + 1), triangle j μ := by
  have expand : (n : ℝ) * (n + 1) * B n μ = (n : ℝ) * (n + 1) +
      2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * (n + 1 - (k : ℝ)) * μ k := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [B, mul_add _ 1, mul_one, mul_left_comm _ 2, mul_sum _ _ ((n : ℝ) * (n + 1))]
    congr 2
    exact sum_congr rfl (fun k _ => by rw [h]; field_simp)
  rw [expand]
  clear expand
  induction n, hn using Nat.le_induction with
  | base => norm_num [triangle, sum_range_succ]
  | succ n hn ih =>
    have hd : (∑ k ∈ Ico 1 (n + 1), ((n : ℝ) + 1 - k) * (n + 1 + 1 - (k : ℝ)) * μ k) =
        (∑ k ∈ Ico 1 n, ((n : ℝ) - k) * (n + 1 - (k : ℝ)) * μ k) +
        2 * ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) + 1 - k) * μ k := by
      have extend : (∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * (n + 1 - (k : ℝ)) * μ k) =
          ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * (n + 1 - (k : ℝ)) * μ k := by
        rw [sum_Ico_succ_top hn]
        simp
      rw [← extend, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    rw [sum_range_succ _ (n + 1), mul_add 2 (∑ j ∈ range (n + 1), triangle j μ),
      ← ih, triangle, Nat.cast_succ, hd]
    ring

/-- The zero-length block is zero, so it may be included in the sum. -/
private lemma root_B_sum {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    (n : ℝ) * (n + 1) * B n (fun k => (z ^ k).re) =
      2 * ∑ j ∈ range (n + 1), ‖geomBlock z j‖ ^ 2 := by
  rw [scaled_triangles hn]
  congr 1
  apply sum_congr rfl
  intro j _
  obtain ⟨he, hg⟩ := geomBlock_gram hz
  rcases j with _ | j
  · simp [triangle, geomBlock]
  · rw [← hg, gram_triangle (by omega)]
    simp_rw [← unitPt_pow_re, he]

private lemma geomBlock_count (z : ℂ) (j : ℕ) :
    (j : ℂ) = geomBlock z j + (∑ i ∈ range j, geomBlock z i) * (1 - z) := by
  rw [sum_mul]
  simp_rw [geomBlock, geom_sum_mul_neg]
  rw [sum_sub_distrib]
  simp

private lemma cauchy_blocks (z : ℂ) (j : ℕ) :
    ‖∑ i ∈ range j, geomBlock z i‖ ^ 2 ≤ (j : ℝ) * ∑ i ∈ range j, ‖geomBlock z i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range j) (fun _ => (1 : ℝ)) (fun i => ‖geomBlock z i‖)

private lemma sum_squares_lower (n : ℕ) :
    (n : ℝ) ^ 2 * (n + 1) ≤ 4 * ∑ j ∈ range (n + 1), (j : ℝ) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ _ (n + 1)]
    push_cast
    nlinarith [sq_nonneg (n : ℝ)]

private lemma blocks_lower {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (n : ℝ) ^ 2 * (n + 1) ≤ 16 * (1 + (n : ℝ)^2 * ‖1-z‖^2) *
      ∑ j ∈ range (n + 1), ‖geomBlock z j‖ ^ 2 := by
  let E := ∑ j ∈ range (n + 1), ‖geomBlock z j‖ ^ 2
  have hE : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hj (j : ℕ) (hj : j ∈ range (n + 1)) :
      (j : ℝ)^2 ≤ 2 * (‖geomBlock z j‖ ^ 2 + (n : ℝ) * E * ‖1-z‖^2) := by
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    have ht : ‖∑ i ∈ range j, geomBlock z i‖ ^ 2 ≤ (n : ℝ) * E :=
      (cauchy_blocks z j).trans (mul_le_mul (by exact_mod_cast hjn)
        (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
          (fun _ _ _ => sq_nonneg _)) (by positivity) (by positivity))
    rw [← Complex.norm_natCast, geomBlock_count]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (sq_nonneg _))) (by norm_num)
  have hs := sum_le_sum hj
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) * (n + 1) ≤ 2 * (n : ℝ)^2 := by nlinarith
  have he := mul_le_mul_of_nonneg_right hd (mul_nonneg hE (sq_nonneg ‖1-z‖))
  exact (sum_squares_lower n).trans (by linarith only [hs, he, hE])

private lemma blocks_upper (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (∑ j ∈ range (n + 1), ‖geomBlock z j‖ ^ 2) * (1 + (n : ℝ)^2 * ‖1-z‖^2) ≤
      5 * (n : ℝ) ^ 2 * (n + 1) := by
  obtain ⟨he, hg⟩ := geomBlock_gram hz
  have hj (j : ℕ) (hj : j ∈ range (n + 1)) :
      ‖geomBlock z j‖ ^ 2 * (1 + (n : ℝ)^2 * ‖1-z‖^2) ≤ 5 * (n : ℝ)^2 := by
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have ht := (gram_size j z.arg).trans (pow_le_pow_left₀ (by positivity) hjn 2)
    have hw := gram_weighted j z.arg
    rw [hg] at ht
    rw [hg, he, Complex.normSq_eq_norm_sq] at hw
    linarith only [ht, mul_le_mul_of_nonneg_left hw (sq_nonneg (n : ℝ))]
  have hs := sum_le_sum hj
  rw [← sum_mul, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hs
  linarith only [hs]

/-- Uniform comparison at every point on the unit circle, including 1. -/
theorem root_B_bounds {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    1 / 100 * ((n : ℝ) / (1 + (n : ℝ)^2 * ‖1-z‖^2)) ≤ B n (fun k => (z ^ k).re) ∧
    B n (fun k => (z ^ k).re) ≤ 100 * ((n : ℝ) / (1 + (n : ℝ)^2 * ‖1-z‖^2)) := by
  have hn' : 1 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn'
  have hp : 0 < (n : ℝ) * (n + 1) := by positivity
  have hd : 0 < 1 + (n : ℝ)^2 * ‖1-z‖^2 := by positivity
  have hn2 : 0 ≤ (n : ℝ)^2 * (n + 1) := by positivity
  have hs := congrArg (fun x : ℝ => x * (1 + (n : ℝ)^2 * ‖1-z‖^2)) (root_B_sum hn' hz)
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hd]
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hs, hn2, blocks_lower hn' z]
  · rw [← mul_div_assoc, le_div_iff₀ hd]
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hs, hn2, blocks_upper n hz]

end Cubic
