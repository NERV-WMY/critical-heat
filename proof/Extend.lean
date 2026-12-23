import Rebuild

/-! Recheck every declaration in the supplement against the current kernel.
Only shared core constants, the native interface and checked dependencies are reused. -/
open Lean Clone

namespace Supplement

def available (env : Environment) : Names × NameSet := Id.run do
  let mut m : Names := {}
  let mut also : NameSet := {}
  for (n,ci) in env.constants do
    if Name.isPrefixOf `CLMX437 n then
      let x := n.replacePrefix `CLMX437 .anonymous
      m := m.insert x n
    else if reuse ci || (Name.isPrefixOf `IsingPort n && n != `IsingPort.axis._proof_1) then
      also := also.insert n
  return (m,also)

def extend (mod : Name) (targets : List Target) (env : Environment)
    (src : Array ConstantInfo) (out : String) : IO Unit := do
  if targets.isEmpty then throw <| IO.userError "Missing extension targets"
  let (old,core) := available env
  let mut m := old
  for ci in src do
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then
      throw <| IO.userError s!"Forbidden new declaration: {ci.name}"
    if core.contains ci.name || old.contains ci.name then
      throw <| IO.userError s!"Dependency redefined: {ci.name}"
    let n := `CLMX437 ++ ci.name
    if env.contains n || m.contains ci.name then
      throw <| IO.userError s!"Name collision: {ci.name}"
    m := m.insert ci.name n
  let mut payload : Map := {}
  for ci in src do
    for d in ci.getUsedConstantsAsSet do
      if !(core.contains d || m.contains d) then
        throw <| IO.userError s!"Missing declaration {d} in {ci.name}"
    let term := change m ci
    payload := payload.insert term.name term
  IO.println s!"New declarations: {payload.size}"
  let result ← verify (env.setMainModule mod) m src payload
  for target in targets do checkTarget payload result target
  Lean.writeModule result out
  IO.println s!"Saved {result.mainModule}"

end Supplement
