import Reader
import Lean.Environment

/-!
Store the parsed declaration data in a local binary cache without importing
it. The kernel still receives all untrusted declarations during replay.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw <| IO.userError "Expected input and output paths"
  let src ← IO.FS.withFile input .read fun h => LeanExport.parseStream (.ofHandle h)
  IO.println s!"Parsed {src.constMap.size} declarations"
  (← IO.getStdout).flush
  let data : ModuleData :=
    { constNames := src.constOrder
      constants := src.constOrder.map fun n => src.constMap[n]!
      isModule := false
      imports := #[]
      extraConstNames := #[]
      entries := #[] }
  saveModuleData output `TransportScratch data
