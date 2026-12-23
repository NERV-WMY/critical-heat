import Grid.Uniform
import FieldPatch.Result
import IsingPort.Linear
import CubicArchive.Patch

/-! A uniform resolution in terms of the logarithmic offset index. -/
namespace Cubic.Grid

theorem confirmed : UniformUpper :=
  uniform_upper Cubic.field_patch (control_of_reading CLMX437.CubicInput.Port.boxes)

#print axioms confirmed
end Cubic.Grid
