import Extend

/-! The consecutive-ratio proof extends the power and rate archives. -/
open Lean Clone

def extendShape (env : Environment) (src : Array ConstantInfo) (out : String) : IO Unit :=
  Supplement.extend `CubicArchive.Spectrum
    [.theoremRoot `CubicInput.Port.spectrum (some `IsingPort.Spectrum)] env src out
