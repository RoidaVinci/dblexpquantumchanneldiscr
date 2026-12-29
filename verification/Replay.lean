import Lean.CoreM
import Lean.Replay

/-! Replay the complete project into one environment containing only external
imports. This uses the same kernel replay routine as Lean's leanchecker. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := [`Challenge]
  let mut seen : NameSet := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  repeat
    let m :: rest := todo | break
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    let path ← findOLean m
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw (IO.userError s!"Unreadable module {m}")
    if data.isModule then throw (IO.userError s!"Expected regular project module at {m}")
    for im in data.imports do
      if im.module == `Challenge || (`Quantum).isPrefixOf im.module then
        todo := im.module :: todo
      else if !imports.any (fun i => i.module == im.module) then
        imports := imports.push im
    IO.println s!"replaying {m}"
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw (IO.userError s!"Unexpected excluded declaration {c.name}")
        IO.println s!"Compiler auxiliary excluded from kernel replay {c.name}"
        continue
      if let some prev := constants[c.name]? then
        unless prev.type == c.type && prev.levelParams == c.levelParams &&
            prev.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throw (IO.userError s!"Conflicting declarations {c.name}")
      constants := constants.insert c.name c
  if constants.isEmpty then throw (IO.userError "Empty project")
  let env ← importModules imports {} 0
  for (n, _) in constants.toList do
    if (env.toKernelEnv.find? n).isSome then throw (IO.userError s!"Base already contains {n}")
  let checked ← env.replay constants
  for (n, _) in constants.toList do
    unless (checked.toKernelEnv.find? n).isSome do throw (IO.userError s!"Missing after replay {n}")
  IO.println s!"PASS. Kernel replay of {constants.size} project declarations succeeded."

