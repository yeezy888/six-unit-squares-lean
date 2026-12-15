import Lean.Replay

/-! Replay the entire proof library as one collection. Only the upstream
imports are present in the environment that receives the declarations.
This standalone audit program is not imported by the proof library. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `SixCover}] {}
  let mut upstream : Array Import := #[]
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  for m in src.header.modules, data in src.header.moduleData do
    if (`SixCover).isPrefixOf m.module then
      modules := modules + 1
      IO.println s!"reading {m.module}"
      for dep in data.imports do
        unless (`SixCover).isPrefixOf dep.module || upstream.any (·.module == dep.module) do
          upstream := upstream.push dep
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw (IO.userError s!"unexpected declaration {ci.name}")
        project := project.insert ci.name ci
  unless modules == 74 && project.contains `SixCover.S6_eq_two do
    throw (IO.userError "incomplete input")
  let base ← importModules upstream {}
  for m in base.header.modules do
    if (`SixCover).isPrefixOf m.module then throw (IO.userError s!"already imported {m.module}")
  for (n,_) in project do
    if (base.toKernelEnv.find? n).isSome then throw (IO.userError s!"name already present {n}")
  IO.println s!"Replaying {project.size} distinct declarations from {modules} modules"
  let checked ← base.replay project
  -- Newly replayed declarations live in the second stage of the kernel map.
  for (n,_) in project do
    unless (checked.toKernelEnv.find? n).isSome do throw (IO.userError s!"missing declaration {n}")
  IO.println "All project declarations present after kernel replay."
