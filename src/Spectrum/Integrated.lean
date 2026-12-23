import Spectrum
import Spectrum.Relative
import Grid.Products

/-! Both evaluations have the same unique bulk right-derivative exponent. -/
namespace Cubic
open Filter Topology Spatial

theorem beta_critical_formulas :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b ∧
      betaLower = b ∧ betaUpper = b ∧ 1/4 < b ∧ b ≤ 1/2 ∧
      Tendsto (fun k : ℕ => (rationalBeta k:ℝ)) atTop (𝓝 b) ∧
      ∃ S : Moments, FreeLimits S ∧ Antitone (boundAt S) ∧
        b = ⨅ j, boundAt S j ∧ Summable (fun j => boundAt S j - b) := by
  obtain ⟨S,hS,_⟩ := beta_spectrum
  have h := beta_monotone hS
  exact ⟨_,beta_hasPower,rfl,beta_endpoints_equal.symm,beta_strict_lower.1,
    beta_strict_lower.2,beta_rational,S,hS,h.1,beta_infimum hS,h.2.2.2.1⟩

#print axioms beta_critical_formulas
end Cubic
