import Cubic.Filter
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
The scaled B polynomial is twice the cumulative sum of the unnormalized
Fejér averages. Its first differences have an explicit generating series.
-/

noncomputable section
namespace Cubic.TailProof
open FilterProof

-- The next three local definitions and proofs are from Cubic.Filter.
private def scaled (n : ℕ) (μ : ℕ → ℝ) : ℝ :=
  (n:ℝ) * (n+1) + 2 * ∑ k ∈ Finset.Ico 1 n,
    ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k

private lemma scaled_B {n : ℕ} (hn : 1 ≤ n) (μ : ℕ → ℝ) :
    scaled n μ = (n:ℝ) * (n+1) * B n μ := by
  rw [scaled, B, mul_add _ 1 _, mul_one, mul_left_comm _ 2,
    Finset.mul_sum _ _ ((n:ℝ) * (n+1))]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [h]
  field_simp

/-- The difference of two successive scaled polynomials is twice the
unnormalized Fejér average at the new index. -/
private lemma scaled_step {n : ℕ} (hn : 1 ≤ n) (μ : ℕ → ℝ) :
    scaled (n+1) μ = scaled n μ + 2 * triangle (n+1) μ := by
  have extend : (∑ k ∈ Finset.Ico 1 (n+1), ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k) =
      ∑ k ∈ Finset.Ico 1 n, ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k := by
    rw [Finset.sum_Ico_succ_top hn]
    simp
  have delta : (∑ k ∈ Finset.Ico 1 (n+1),
        ((n:ℝ) + 1 - k) * (n+1+1 - (k:ℝ)) * μ k) =
      (∑ k ∈ Finset.Ico 1 n, ((n:ℝ) - k) * (n+1 - (k:ℝ)) * μ k) +
      2 * ∑ k ∈ Finset.Ico 1 (n+1), ((n:ℝ) + 1 - k) * μ k := by
    rw [← extend, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [scaled, scaled, triangle, Nat.cast_add, Nat.cast_one, delta]
  ring

theorem triangle_sum (μ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ j ∈ Finset.range n, triangle (j+1) μ = (n:ℝ) * (n+1) * B n μ := by
  rw [← scaled_B hn]
  induction n, hn using Nat.le_induction with
  | base => norm_num [triangle, scaled]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, mul_add, ih, scaled_step hn]

theorem linear_sum (n : ℕ) :
    2 * (∑ j ∈ Finset.range n, ((j:ℝ)+1)) = (n:ℝ) * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma cauchy {f g : ℕ → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun j => ∑ k ∈ Finset.range (j+1), f k * g (j-k)) (x * y) := by
  simpa only [hf.tsum_eq, hg.tsum_eq] using
    hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm

theorem linear_series {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun j : ℕ => ((j:ℝ)+1) * r^j) ((1-r)⁻¹ ^ 2) := by
  have he := hasSum_geometric_of_lt_one hr hr'
  rw [sq]
  refine (cauchy he he).congr_fun ?_
  intro j
  have h (k : ℕ) (hk : k ∈ Finset.range (j+1)) : r^k * r^(j-k) = r^j := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl h]
  simp

private lemma moment_series {M : ℂ → ℂ} {μ : ℕ → ℝ} (he : Expansion M μ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun k : ℕ => (if k = 0 then 1 else 2 * μ k) * r^k) (M r).re := by
  apply (hasSum_nat_add_iff' 1).mp
  have hm := (radial_series he hr hr' 0).mul_left 2
  simp [radial, unitPt, mode, ← mul_assoc] at hm
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
  simpa [← mul_assoc] using hm

theorem triangle_series {M : ℂ → ℂ} {μ : ℕ → ℝ} (he : Expansion M μ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun j : ℕ => triangle (j+1) μ * r^j) ((M r).re * (1-r)⁻¹ ^ 2) := by
  refine (cauchy (moment_series he hr hr') (linear_series hr hr')).congr_fun ?_
  intro j
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos j), triangle]
  simp only [ite_true, pow_zero, mul_one, Nat.sub_zero, one_mul, Nat.cast_succ,
    add_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
  have hk0 : k ≠ 0 := by omega
  have hkj : k ≤ j := by omega
  rw [ite_eq_right hk0, Nat.cast_sub hkj]
  have hp : r^k * r^(j-k) = r^j := by rw [← pow_add, Nat.add_sub_of_le hkj]
  rw [← hp]
  ring

end Cubic.TailProof
