import Lower.Stage

/-! Average on the good event without changing the coefficient of the field sum. -/
noncomputable section
namespace Cubic.Lower.Stage
open Finset
open scoped Classical
variable {N : ℕ} [NeZero N] (X : Stage N) (L : Layout N)

def bad (S : Region N) :=
  (∑ A ∈ L.near, if miss A S then X.prob S else 0) +
  (∑ z ∈ L.nearField, if X.ghost z S then X.prob S else 0)

def charge (S : Region N) :=
  (∑ p ∈ L.clean, if miss p.test S then X.mu p.anchor S else 0) +
  (∑ w ∈ L.dirty, if X.ghost w.2 S then X.mu w.1 S else 0)

theorem prob_le_bad (S : Region N) (hs : ¬ X.Clear L S) : X.prob S ≤ X.bad L S := by
  have ha (A) : 0 ≤ if miss A S then X.prob S else 0 := by split; exact X.prob_nn _; exact le_rfl
  have hz (z) : 0 ≤ if X.ghost z S then X.prob S else 0 := by split; exact X.prob_nn _; exact le_rfl
  unfold Clear at hs
  rw [not_and_or] at hs
  unfold bad
  rcases hs with h|h
  · push Not at h
    obtain ⟨A,hA,hm⟩ := h
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun z _ => hz z)
    simpa only [ite_eq_left hm] using single_le_sum (fun A _ => ha A) hA
  · push Not at h
    obtain ⟨z,hz',hm⟩ := h
    refine le_add_of_nonneg_of_le (sum_nonneg fun A _ => ha A) ?_
    simpa only [ite_eq_left hm] using single_le_sum (fun z _ => hz z) hz'

theorem bad_nn (S : Region N) : 0 ≤ X.bad L S := by
  apply add_nonneg <;> apply sum_nonneg <;> intro _ _ <;> split
  all_goals first | exact X.prob_nn _ | exact le_rfl

theorem charge_nn (S : Region N) : 0 ≤ X.charge L S := by
  apply add_nonneg <;> apply sum_nonneg <;> intro _ _ <;> split
  all_goals first | exact X.mu_nn _ _ | exact le_rfl

variable {X L} {a g : ℝ}

theorem Separator.weighted (h : X.Separator L a g)
    (ha : 0 ≤ a) (hg : 0 < g) (S : Region N) :
    X.prob S * X.m ≤
      X.h * (∑ z ∈ X.P.field, X.mu z S) + (a*X.m/g) * X.charge L S +
      X.bad L S * X.m := by
  have hm := X.m_nn
  have hc : 0 ≤ X.h * (∑ z ∈ X.P.field, X.mu z S) + (a*X.m/g) * X.charge L S :=
    add_nonneg (mul_nonneg X.hh (sum_nonneg fun z _ => X.mu_nn z S))
      (mul_nonneg (by positivity) (X.charge_nn L S))
  by_cases hp : X.prob S = 0
  · rw [hp,zero_mul]
    exact add_nonneg hc (mul_nonneg (X.bad_nn L S) hm)
  by_cases hs : X.Clear L S
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (X.bad_nn L S) hm)
    have hw := mul_le_mul_of_nonneg_left (h S hp hs) (X.prob_nn S)
    rw [mul_add, mul_left_comm (X.prob S) X.h, mul_left_comm (X.prob S) (a*X.m/g),
      mul_add (X.prob S)] at hw
    simp only [mul_sum,mul_ite,mul_zero,X.mu_eq] at hw
    simpa only [charge,mul_add,mul_sum,mul_ite,mul_zero] using hw
  · exact le_add_of_nonneg_of_le hc (mul_le_mul_of_nonneg_right (X.prob_le_bad L S hs) hm)

theorem Separator.average (h : X.Separator L a g) (ha : 0 ≤ a) (hg : 0 < g) :
    (1-X.m^2) * X.m ≤ X.h * (∑ z ∈ X.P.field, X.resp z) +
      (a*X.m/g) * (∑ S, X.charge L S) + (∑ S, X.bad L S) * X.m := by
  have hw := sum_le_sum (s := univ) fun S _ => h.weighted ha hg S
  rw [← sum_mul,X.prob_total,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,
    sum_comm] at hw
  simpa only [X.mu_total] using hw

end Cubic.Lower.Stage
