import Exponent
import IsingPort.Value
import IsingPort.Linear
import CubicArchive.Ratio

/-!
The value is determined by two logarithmic rates of critical, free,
zero-field spin sums. The inner radius tends to infinity at a fixed
ratio before the limit in that ratio. There is no amplitude hypothesis.
-/
namespace Cubic
open Spatial

theorem beta_strict_lower : 1 / 4 < betaLower ∧ betaLower ≤ 1 / 2 :=
  ⟨(value_of_reading CLMX437.CubicInput.Port.evaluation).1,
    beta_bounds.2.1.trans beta_bounds.2.2⟩

theorem beta_evaluation :
    ∃ S : Moments, FreeLimits S ∧ DiagonalLimits S ∧
      ∃ A W c, CriticalRates S A W c ∧ betaLower = -A / (2*W) ∧
        HasPower (fun t => spontaneous (onset + t)) (-A / (2*W)) := by
  obtain ⟨S,hS,hs,A,W,c,h,he⟩ := (value_of_reading CLMX437.CubicInput.Port.evaluation).2
  exact ⟨S,hS,hs,A,W,c,h,he,he ▸ beta_hasPower⟩

theorem beta_formula {S : Moments} {A W : ℝ} {c : ℕ → ℝ}
    (hS : FreeLimits S) (h : CriticalRates S A W c) :
    betaLower = -A / (2*W) := by
  obtain ⟨T,hT,_,B,V,d,h',he,_⟩ := beta_evaluation
  obtain rfl := Spatial.unique hS hT
  obtain ⟨rfl,rfl⟩ := h.unique h'
  exact he

#print axioms beta_strict_lower
#print axioms beta_evaluation
#print axioms beta_formula
end Cubic
