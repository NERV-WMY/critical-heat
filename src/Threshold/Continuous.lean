import Cubic.Finite
import Threshold.PolynomialSeries
import Cubic.FieldSeries

/-! The degree estimate for the actual angular coefficient in (3). -/

noncomputable section
namespace Cubic
open Finset Polynomial

/-- At each order the same polynomial works for every physical coupling. -/
theorem coefficient_polynomial (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K →
        P.eval (Real.exp (-4*K)) = fieldCoefficient K 0 n := by
  choose P hd he using Coefficient.full_polynomial (n+1)
  refine ⟨1 + ∑ k ∈ Finset.Ico 1 n, C (h n k) * P k, ?_, ?_⟩
  · apply natDegree_add_le_of_degree_le (by simp)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2
    exact (natDegree_C_mul_le ..).trans ((hd k).trans (by omega))
  · intro K hK
    have hq := Real.exp_pos (-2*K)
    have hu : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have huq : Real.exp (-4*K) = (Real.exp (-2*K))^2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    obtain ⟨s⟩ := has_spectrum (n+1) hq hu
    rw [huq, fieldCoefficient_eq 0 hK hn s,
      eval_add, eval_one, eval_finsetSum, B, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    rw [eval_mul, eval_C, he k _ hq hu s.moments s.expansion, Coefficient.full, ite_eq_right hk']
    simp only [fieldActivity, abs_zero, mul_zero, Real.exp_zero, one_pow, mul_one]
    ring

theorem coefficient_continuous {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (fun K => fieldCoefficient K 0 n) (Set.Ici 0) := by
  obtain ⟨P, -, he⟩ := coefficient_polynomial n hn
  exact (P.continuous.comp (show Continuous (fun K : ℝ => Real.exp (-4*K)) by
    fun_prop)).continuousOn.congr (fun K hK => (he K hK).symm)

end Cubic
