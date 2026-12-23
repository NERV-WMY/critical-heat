import Exponent.Formula
import IsingPort.Costs
import IsingPort.Short

/-!
Unconditional averaged increments starting at any mesh index.
All product statements allow a loss sublinear in the shorter index.
-/
namespace Cubic
open Filter Topology IsingPort

theorem beta_uniform_increments : UniformIncrements orderedLog betaLower :=
  increments_of_reading CLMX437.CubicInput.Port.increments

theorem beta_long_increments (j : ℕ → ℕ) :
    Tendsto (fun k : ℕ => (orderedLog (j k+k)-orderedLog (j k))/k) atTop (𝓝 betaLower) :=
  long_increment beta_uniform_increments j

theorem beta_short_defect {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ i j : ℕ,
      |orderedLog (i+j)-orderedLog i-orderedLog j| ≤ ε * (min i j:ℕ)+D :=
  defect_of_uniform beta_uniform_increments hε

theorem beta_short_error : ShortError orderedLog := by
  intro ε hε
  obtain ⟨D,_,h⟩ := beta_short_defect hε
  exact ⟨D,fun i j _ _ => by linarith only [(abs_le.mp (h i j)).2]⟩

theorem beta_increment_formula : betaLower = upperIncrementRate orderedLog :=
  tendsto_nhds_unique (beta_iff_orderedLog.mp beta_hasPower)
    (beta_iff_orderedLog.mp (beta_of_short_errors beta_short_error))

theorem beta_mesh_product
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ i j : ℕ,
      let M := C*Real.exp (-ε*(min i j:ℕ))
      let a := spontaneous (onset + mesh i)
      let b := spontaneous (onset + mesh j)
      let c := spontaneous (onset + mesh (i+j))
      M*a*b ≤ c ∧ M*c ≤ a*b :=
  product_defect beta_uniform_increments hε

theorem beta_finite_product
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ i j : ℕ, ∀ᶠ n in atTop,
      let M := C*Real.exp (-ε*(min i j:ℕ))
      let a := fromPartial n (onset + mesh i)
      let b := fromPartial n (onset + mesh j)
      let c := fromPartial n (onset + mesh (i+j))
      M*a*b ≤ c ∧ M*c ≤ a*b :=
  coefficient_defect beta_uniform_increments hε

theorem beta_coefficient_signal :
    HasPower (fun t => tailSignal (onset + t)) betaLower :=
  beta_signal_iff.mp beta_hasPower

#print axioms beta_uniform_increments
#print axioms beta_long_increments
#print axioms beta_short_defect
#print axioms beta_short_error
#print axioms beta_increment_formula
#print axioms beta_mesh_product
#print axioms beta_finite_product
#print axioms beta_coefficient_signal
end Cubic
