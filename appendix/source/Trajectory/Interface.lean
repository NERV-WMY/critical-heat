import UniqueCFT.Lattice.Report.Orbit
import UniqueCFT.Lattice.Report.Radial.Read

/-! A uniform tail estimate for one actual block orbit, at all exterior tables. -/

noncomputable section
namespace CubicInput.Trajectory
open Filter QFTModel.Ising3D UniqueCFT.Report

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s B : ℕ}

def RootControl (O : Orbit P s B) (a : P.menu.A) (C α : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, j ≤ k → ∀ x : Site → P.menu.A,
    dist ((O.state j).q a x) ((O.state k).q a x) ≤ C * (j : ℝ) ^ (-α)

end CubicInput.Trajectory
