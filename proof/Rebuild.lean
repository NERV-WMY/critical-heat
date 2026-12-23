import Lean.CoreM
import Lean.Replay

/-!
Rebuild a separate proof library from a closed proof export. The only
interface shared with the target beyond core definitions consists of the
finite model and, for the exponent, the mesh assertion in IsingPort.Order.
No source-version generated recursor is installed as a declaration.
All declarations go through addDeclCore with the ordinary kernel checks. Input is data, never installed in the
environment before the kernel has checked the corresponding declarations.
Only an explicit set of pre-existing core declarations is reused.
-/
open Lean
namespace Clone

abbrev Map := Std.HashMap Name ConstantInfo
abbrev Names := Std.HashMap Name Name

def shared : NameSet := Id.run do
  let mut s : NameSet := {}
  for n in [`propext, `eagerReduce, `Classical.choice, `Quot.sound,
      `Eq, `HEq, `Not, `And, `Or, `Iff, `True, `False, `Exists, `Nonempty,
      `Nat, `Bool, `Unit, `PUnit, `Fin, `Subtype, `Int, `Prod, `Option, `List,
      `String, `Char, `String.ofList, `Char.ofNat, `ByteArray.IsValidUTF8, `Char.isValidChar, `UInt32, `UInt8, `BitVec, `ByteArray, `Array, `Nat.le, `Nat.lt,
      `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow,
      `Nat.beq, `Nat.ble, 
      `Nat.mod, `Nat.div, `Nat.mod_lt, `Nat.gcd, `Nat.gcd_rec, `Nat.gcd_succ, `Nat.div_add_mod, `Nat.mod_zero, `Nat.mod_add_div, `Nat.mod_eq_sub_mod, `Nat.mod_eq_of_lt,
      `Nat.div_le_self, `Nat.div_lt_self, `Nat.div_zero, `Nat.div_eq_sub_div, `Nat.zero_div, `Nat.le_div_iff_mul_le, `Nat.div_eq_of_lt, `Nat.succ_div_of_dvd, `Nat.log2,
      `Nat.le_log2, `Nat.log2_zero, `Nat.mul_add_div,
      `Nat.shiftLeft, `Nat.shiftRight, `Nat.lor, `Nat.land, `Nat.xor,
      `Nat.one_and_eq_mod_two, `Nat.shiftLeft_eq, `Nat.shiftRight_eq_div_pow,
      `Int.NonNeg, `Int.le, `Int.negOfNat, `Int.subNatNat, `Int.neg, `Int.add, `Int.sub,
      `Nat.gcd_zero_left] do
    s := s.insert n
  return s

def reuse (d : ConstantInfo) : Bool :=
  match d with
  | .quotInfo _ => true
  | .ctorInfo v => shared.contains v.induct
  | .recInfo v => v.all.all shared.contains
  | _ => shared.contains d.name

def nm (m : Names) (n : Name) : Name := m.getD n n

partial def expr (m : Names) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us => (m[n]?).map fun y => mkConst y us
    | .proj n i a => some <| mkProj (nm m n) i (expr m a)
    | _ => none

def change (m : Names) (d : ConstantInfo) : ConstantInfo :=
  let t := expr m
  let n := nm m
  match d with
  | .defnInfo v => .defnInfo { v with name := n v.name, type := t v.type, value := t v.value, all := v.all.map n }
  | .thmInfo v => .thmInfo { v with name := n v.name, type := t v.type, value := t v.value, all := v.all.map n }
  | .opaqueInfo v => .opaqueInfo { v with name := n v.name, type := t v.type, value := t v.value, all := v.all.map n }
  | .inductInfo v => .inductInfo { v with name := n v.name, type := t v.type, all := v.all.map n, ctors := v.ctors.map n }
  | .ctorInfo v => .ctorInfo { v with name := n v.name, type := t v.type, induct := n v.induct }
  | .recInfo v => .recInfo { v with name := n v.name, type := t v.type, all := v.all.map n, rules := v.rules.map fun r => {r with ctor := n r.ctor, rhs := t r.rhs} }
  | _ => d

def submission (src : Map) (d : ConstantInfo) : Option Declaration := Id.run do
  match d with
  | .thmInfo v => return some (.thmDecl v)
  | .defnInfo v => return some (.defnDecl v)
  | .opaqueInfo v => return some (.opaqueDecl v)
  | .inductInfo v =>
    if v.all.head? != some v.name then return none
    let types := v.all.map fun n =>
      let ci := src[n]!
      let ctors := ci.inductiveVal!.ctors.map fun a =>
        ({ name := a, type := src[a]!.type } : Constructor)
      ({ name := n, type := ci.type, ctors := ctors } : InductiveType)
    return some (.inductDecl v.levelParams v.numParams types false)
  | _ => return none

def verify (initial : Environment) (m : Names) (src : Array ConstantInfo) (payload : Map) :
    IO Environment := do
  let mut env := initial
  let mut count := 0
  for ci in src do
    let some n := m[ci.name]? | continue
    let some decl := submission payload payload[n]! | continue
    count := count + 1
    if count % 2000 == 0 then
      IO.println s!"At declaration {count} ({n}), cumulative heartbeats {← IO.getNumHeartbeats}"
      (← IO.getStdout).flush
    let start ← IO.monoMsNow
    match env.addDeclCore 0 0 decl none (doCheck := true) with
    | .ok next => env := next
    | .error e =>
      IO.println s!"Stopped at {count} ({n})"
      (← IO.getStdout).flush
      throw <| IO.userError s!"While checking {n}: {← (e.toMessageData {}).toString}"
    let elapsed := (← IO.monoMsNow) - start
    if elapsed > 1000 then IO.println s!"Long check {n}, {elapsed} ms"
  let mut regenerated := 0
  for (n,ci) in payload do
    let some fresh := env.toKernelEnv.find? n | throw <| IO.userError s!"Missing after replay: {n}"
    unless ci.levelParams == fresh.levelParams && ci.type == fresh.type &&
        ci.value? (allowOpaque := true) == fresh.value? (allowOpaque := true) do
      match ci, fresh with
      | .recInfo _, .recInfo _ =>
        -- Recursors are synthesized solely by the pinned kernel. The
        -- exported recursor is never submitted as a statement or proof.
        regenerated := regenerated + 1
      | _, _ => throw <| IO.userError s!"Changed declaration: {n}"
  IO.println s!"Non-identical recursors regenerated by the pinned kernel: {regenerated}"
  return env

/-- The upstream window proof is prohibitively slow on fresh replay.
Replace its proof term by a reference to our proof of the very same type.
Require syntactic type equality and check both proofs used in the new
dependency graph with the kernel. The exported long proof is discarded. -/
def factor (src : Array ConstantInfo) : IO (Array ConstantInfo) := do
  let n := `UniqueCFT.Entropy.Planar.Correction.scalar_window
  let alt := `UniqueCFT.Entropy.Planar.Correction.scalar_window_factored
  let some i := src.findIdx? (fun ci => ci.name == n) | return src
  let some j := src.findIdx? (fun ci => ci.name == alt) |
    throw <| IO.userError "Export the short proof together with the lattice theorem"
  let .thmInfo v := src[i]! | throw <| IO.userError "Missing scalar theorem"
  let .thmInfo w := src[j]! | throw <| IO.userError "Missing factored proof"
  unless w.type == v.type && w.levelParams == v.levelParams do
    throw <| IO.userError "Changed scalar theorem"
  IO.println s!"Factoring {n} at {i} via {alt} at {j}, identical type"
  let ci := ConstantInfo.thmInfo {v with value := mkConst alt (v.levelParams.map mkLevelParam)}
  let src := src.set! i ci
  if j < i then return src
  -- Stable partition so the shorter proof and its dependencies precede
  -- its new use even when the exporter visited the other root first.
  let m : Map := src.foldl (fun m d => m.insert d.name d) {}
  let mut todo := #[alt]
  let mut s : NameSet := {}
  while !todo.isEmpty do
    let a := todo.back!
    todo := todo.pop
    if s.contains a then continue
    if a == n then throw <| IO.userError "Recursive scalar proof"
    let some d := m[a]? | throw <| IO.userError s!"Missing dependency {a}"
    s := s.insert a
    for b in d.getUsedConstantsAsSet do todo := todo.push b
    if let .inductInfo v := d then todo := todo ++ v.all.toArray
  return (src.filter fun d => s.contains d.name) ++ (src.filter fun d => !s.contains d.name)

/-- Expected declaration kind and, where applicable, the shared interface statement. -/
inductive Target where
  | theoremRoot (name : Name) (statement : Option Name)
  | definitionRoot (name : Name)

def Target.root : Target → Name
  | .theoremRoot n _ | .definitionRoot n => n

def checkTarget (payload : Map) (env : Environment) (target : Target) : IO Unit := do
  let n := `CLMX437 ++ target.root
  unless payload.contains n do throw <| IO.userError s!"Missing root in payload: {n}"
  let some ci := env.toKernelEnv.find? n | throw <| IO.userError s!"Missing after checking: {n}"
  match target, ci with
  | .theoremRoot _ goal, .thmInfo thm =>
    if let some statement := goal then
      unless thm.levelParams.isEmpty && thm.type == mkConst statement do
        throw <| IO.userError s!"The checked theorem {n} does not state {statement}"
      IO.println s!"Pinned kernel accepted {n} : {statement}"
    else IO.println s!"Pinned kernel accepted {n}"
  | .definitionRoot _, .defnInfo _ => IO.println s!"Pinned kernel accepted definition {n}"
  | _, _ => throw <| IO.userError s!"Unexpected kind of root: {n}"

def check (output : System.FilePath) (src : Array ConstantInfo) (env : Environment)
    (targets : List Target) : IO Unit := do
  if targets.isEmpty then throw <| IO.userError "Missing roots"
  let roots := targets.map Target.root
  let src ← factor src
  let common := fun (d : ConstantInfo) =>
    reuse d || ((`IsingPort).isPrefixOf d.name && env.contains d.name &&
      d.name != `IsingPort.axis._proof_1)
  let lookup : Map := src.foldl (fun m d => m.insert d.name d) {}
  let mut seen : NameSet := {}
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := lookup[n]? | throw <| IO.userError s!"Missing exported dependency {n}"
    if common d then continue
    for dep in d.getUsedConstantsAsSet do todo := todo.push dep
    if let .inductInfo v := d then todo := todo ++ v.all.toArray
  let src := src.filter fun d => seen.contains d.name
  let mut m : Names := {}
  let mut used : NameSet := {}
  for d in src do
    if d.isUnsafe || d.isPartial then throw <| IO.userError s!"Non-total: {d.name}"
    if common d then
      unless env.contains d.name do throw <| IO.userError s!"Missing primitive: {d.name}"
      used := used.insert d.name
    else
      if d.isAxiom then throw <| IO.userError s!"Unexpected axiom: {d.name}"
      let a := `CLMX437 ++ d.name
      if env.contains a then throw <| IO.userError s!"Collision: {a}"
      m := m.insert d.name a
  IO.println s!"Reused {used.toList}"
  IO.println s!"Renaming {m.size} declarations."
  (← IO.getStdout).flush
  let mut payload : Map := {}
  for d in src do
    unless m.contains d.name do continue
    let v := change m d
    payload := payload.insert v.name v
  IO.println s!"Starting pinned kernel replay of {payload.size} declarations."
  (← IO.getStdout).flush
  let checked ← verify env m src payload
  for target in targets do
    unless m.contains target.root do throw <| IO.userError s!"Invalid root: {target.root}"
    checkTarget payload checked target
  (← IO.getStdout).flush
  Lean.writeModule checked output
  IO.println s!"Saved {checked.mainModule}"

end Clone

/-! Only modules generated by this receiving toolchain enter the import path.
The data cache is read separately. No declarations are imported from it. -/
open Clone

namespace Transport

abbrev Reconstruct := Environment → Array ConstantInfo → String → IO Unit

def base (mod : Name) (targets : List Target) : Reconstruct := fun env src out =>
  Clone.check out src (env.setMainModule mod) targets

def run (imports : List Name) (restore : Reconstruct) (file output : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (data,_) ← readModuleData file
  unless data.imports.isEmpty && data.extraConstNames.isEmpty && data.entries.isEmpty &&
      !data.isModule && data.constNames == data.constants.map (·.name) do
    throw <| IO.userError "Unexpected cache fields"
  IO.println s!"Receiving imports: {imports}"
  let env ← Lean.importModules (imports.toArray.map fun n => {module := n}) {} (trustLevel := 0)
  restore env data.constants output

end Transport
