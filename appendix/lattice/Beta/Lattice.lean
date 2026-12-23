import IsingPort.Uniqueness
import CubicArchive.Lattice

/-! The free-box input, interpreted using the native pinned Gibbs weights. -/
namespace Cubic.Spatial

theorem free_diagonal : ∃ S : Moments, FreeLimits S ∧ DiagonalLimits S :=
  IsingPort.interpret CLMX437.CubicInput.Port.witnesses

#print axioms free_diagonal
end Cubic.Spatial
