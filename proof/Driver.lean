import Shape
import RebuildHeat

open Lean Clone Transport

def main (args : List String) : IO Unit := do
  let [variant, file, output] := args |
    throw <| IO.userError "Expected variant, freshly parsed cache and output"
  let scalar := Target.theoremRoot `UniqueCFT.Entropy.Planar.Correction.scalar_window_factored none
  let (imports, build) : List Name × Reconstruct ← match variant with
    | "power" => pure ([`IsingPort.Order], base `CubicArchive.Power
        [scalar, .theoremRoot `Cubic.beta_exists none,
         .theoremRoot `CubicInput.Port.full (some `IsingPort.Existence)])
    | "lattice" => pure ([`IsingPort.Model], base `CubicArchive.Lattice
        [.theoremRoot `CubicInput.Port.witnesses (some `IsingPort.LatticeInput), scalar])
    | "formulas" => pure ([`IsingPort.Model], base `CubicArchive.Formulas
        [.definitionRoot `CubicInput.DiagonalLimits, .definitionRoot `CubicInput.FreeLimits])
    | "ratio" => pure ([`CubicArchive.Power, `IsingPort.Ratio, `IsingPort.Linear],
        Supplement.extend `CubicArchive.Ratio
          [.theoremRoot `CubicInput.Port.evaluation (some `IsingPort.Evaluation),
           .theoremRoot `CubicInput.Port.increments (some `IsingPort.Increments)])
    | "patch" => pure ([`CubicArchive.Ratio, `IsingPort.Patch],
        Supplement.extend `CubicArchive.Patch
          [.theoremRoot `CubicInput.Port.boxes (some `IsingPort.BoxSelection)])
    | "spectrum" => pure ([`CubicArchive.Ratio, `IsingPort.Hankel], extendShape)
    | "heat" => pure ([`CubicArchive.Spectrum, `IsingPort.Hankel], extendEnergy)
    | _ => throw <| IO.userError "Unknown reconstruction target"
  run imports build file output
