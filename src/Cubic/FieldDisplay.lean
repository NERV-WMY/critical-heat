import Cubic.FieldSeries

/-! The two inner integrals and the finite cosine polynomial as printed. -/

noncomputable section
namespace Cubic
open Finset

def displayedCoefficient (K H : ℝ) (n : ℕ) : ℝ :=
  let q := Real.exp (-2*K)
  let z := fun t : ℝ => (radius n : ℂ) * Complex.exp (Complex.I * (t:ℂ))
  (∫ t in (0:ℝ)..2*Real.pi,
    (1 + 2 * ∑ k ∈ Ico 1 n,
      (((n:ℝ) - k) * (n + 1 - (k:ℝ)) / ((n:ℝ) * (n + 1))) *
        (Real.exp (-2*|H|) / radius n)^k * Real.cos (k*t)) *
    ((∫ θ in (0:ℝ)..2*Real.pi, (1 - z t * channel q (0 : Site (n+1)) θ) *
        ∏ v ∈ (univ : Finset (Site (n+1))).erase 0, (1 + z t * channel q v θ)) /
      (∫ θ in (0:ℝ)..2*Real.pi, ∏ v : Site (n+1), (1 + z t * channel q v θ))).re) /
        (2*Real.pi)

theorem field_marked (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) :
    innerAngle N q z true =
      ∫ θ in (0:ℝ)..2*Real.pi, (1 - z * channel q (0 : Site N) θ) *
        ∏ v ∈ (univ : Finset (Site N)).erase 0, (1 + z * channel q v θ) := by
  unfold innerAngle
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (mem_univ (0 : Site N))]
  congr 1
  · simp [sub_eq_add_neg]
  · refine prod_congr rfl fun x hx => ?_
    simp [(mem_erase.mp hx).1]

theorem field_plain (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) :
    innerAngle N q z false =
      ∫ θ in (0:ℝ)..2*Real.pi, ∏ v : Site N, (1 + z * channel q v θ) := by
  simp [innerAngle]

theorem fieldCoefficient_display (K H : ℝ) (n : ℕ) :
    fieldCoefficient K H n = displayedCoefficient K H n := by
  unfold fieldCoefficient fieldOuter ratio
  simp_rw [field_marked, field_plain]
  rfl

/-- The two inner integrals are well defined even away from the contour. -/
theorem field_inner_integrable (N : ℕ) [NeZero N] (q : ℝ) (z : ℂ) (b : Bool) :
    IntervalIntegrable (fun θ : ℝ => ∏ v : Site N,
      (1 + (if b ∧ v = 0 then (-1:ℂ) else 1) * z * channel q v θ))
      MeasureTheory.volume 0 (2*Real.pi) := by
  apply Continuous.intervalIntegrable
  unfold channel wave
  fun_prop

theorem field_denominator {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (∫ θ in (0:ℝ)..2*Real.pi, ∏ v : Site (n+1),
      (1 + (radius n : ℂ) * Complex.exp (Complex.I * (t:ℂ)) *
        channel (Real.exp (-2*K)) v θ)) ≠ 0 := by
  rw [← field_plain]
  exact denominator (n+1) (Real.exp_pos _) (coupling_le_one hK) hn t

theorem field_integrable {K : ℝ} (H : ℝ) (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    IntervalIntegrable (fun t : ℝ => fieldKernel n (fieldActivity H) t *
      (ratio (n+1) (Real.exp (-2*K))
        ((radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ)))).re)
      MeasureTheory.volume 0 (2*Real.pi) := by
  obtain ⟨s⟩ := has_spectrum (n+1) (Real.exp_pos _) (coupling_le_one hK)
  rw [ratio_eq (n+1) (Real.exp_pos _) (coupling_le_one hK)]
  exact fieldOuter_integrable s.expansion s.moments_le hn _

end Cubic
