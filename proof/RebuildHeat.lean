import Extend

/-! The spatial covariance estimates extend the checked spectrum archive. -/
open Lean Clone

def extendEnergy (env : Environment) (src : Array ConstantInfo) (out : String) : IO Unit :=
  Supplement.extend `HeatArchive
    [.theoremRoot `CubicInput.Collar.Contact.spatial_input none] env src out
