import IsingPort.Conclude
import CubicArchive.Power

/-!
Logarithmic spontaneous magnetization exponent of the uniform simple-cubic
Ising model. The two premises of the transfer have different roles. The
checked archive supplies a theorem on the central plus spins. The native
proof identifies their limits with the right derivative of the pressure
and passes from the exponential mesh to all positive offsets.
-/

namespace Cubic
open Filter Topology

theorem beta_exists :
    ∃ b : ℝ, HasPower (fun t => spontaneous (onset + t)) b :=
  realize_order CLMX437.CubicInput.Port.full

theorem beta_endpoints_equal : betaLower = betaUpper :=
  beta_existence.mp beta_exists

theorem beta_hasPower :
    HasPower (fun t => spontaneous (onset + t)) betaLower :=
  (beta_power_iff_endpoints ordered_square).mpr ⟨rfl, beta_endpoints_equal.symm⟩

theorem beta_log_limit :
    Tendsto (fun t => Real.log (spontaneous (onset + t)) / Real.log t)
      (𝓝[>] (0 : ℝ)) (𝓝 betaLower) :=
  beta_hasPower.2

theorem beta_unique : ∃! b : ℝ, HasPower (fun t => spontaneous (onset + t)) b := by
  refine ⟨betaLower, beta_hasPower, ?_⟩
  intro b hb
  exact ((beta_power_iff_endpoints ordered_square).mp hb).1.symm

#print axioms beta_exists
#print axioms beta_endpoints_equal
#print axioms beta_hasPower
#print axioms beta_log_limit
#print axioms beta_unique
end Cubic
