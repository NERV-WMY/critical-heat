import Grid.Count
import Grid.Confirmed
import Exponent.Averages
import TailProof.Result

/-! A single sequence of finite rational computations for the exponent.
Neither a transition point nor a normalization learned from other data
is an argument of the sequence. -/
namespace Cubic
open Filter Topology

theorem coefficient_resolution : Grid.Resolved :=
  Grid.real_resolution Grid.confirmed

theorem onset_rational_grid :
    ∀ᶠ q : ℕ in atTop, 1 - Real.exp (-2*onset) + 1/q ≤ (estimateIndex q:ℝ) / q ∧
      (estimateIndex q:ℝ)/q < 1 - Real.exp (-2*onset) + 3/q :=
  Grid.locate beta_hasPower beta_strict_lower.1 coefficient_resolution

theorem beta_grid :
    (∀ᶠ q : ℕ in atTop, 0 < (bandSample q:ℝ)) ∧
    Tendsto (fun q : ℕ => -Real.log (bandSample q:ℝ) / Real.log q) atTop (𝓝 betaLower) :=
  Grid.sample_rate beta_hasPower beta_strict_lower.1 coefficient_resolution

theorem beta_rational :
    Tendsto (fun k : ℕ => (rationalBeta k:ℝ)) atTop (𝓝 betaLower) :=
  Grid.rational_rate beta_hasPower beta_strict_lower.1 beta_strict_lower.2 coefficient_resolution

theorem beta_finite_formula :
    ∃ b : ℝ, Tendsto (fun k : ℕ => (rationalBeta k:ℝ)) atTop (𝓝 b) ∧
      HasPower (fun t => spontaneous (onset+t)) b :=
  ⟨_, beta_rational, beta_hasPower⟩

theorem tailSignal_eq_spontaneous {K : ℝ} (hK : 0 ≤ K) :
    tailSignal K = spontaneous K :=
  (fromPartial_limit hK).liminf_eq

#print axioms coefficient_resolution
#print axioms onset_rational_grid
#print axioms beta_grid
#print axioms beta_rational
#print axioms beta_finite_formula
#print axioms tailSignal_eq_spontaneous
end Cubic
