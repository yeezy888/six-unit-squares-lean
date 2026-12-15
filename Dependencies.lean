import SixCover
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Read-only checks on the actual elaborated proof terms, outside the proof library.
We follow all constants defined in this project's modules, including private names. -/
open Lean

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`SixCover).isPrefixOf env.header.modules[i.toNat]!.module
  | none => false

private partial def visit (env : Environment) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n || !inProject env n then seen else
    let acc := seen.insert n
    match env.find? n with
    | none => acc
    | some ci => ci.getUsedConstantsAsSet.foldl (fun s k => visit env k s) acc

private def verifyUses (env : Environment) (root : Name) (yes no : List Name) :
    Elab.Command.CommandElabM Unit := do
  let names := visit env root {}
  for n in yes ++ no do
    unless (env.find? n).isSome do throwError "unknown declaration {n}"
  for n in yes do
    unless names.contains n do throwError "{root} does not reach {n}"
    logInfo m!"{root} uses {n}"
  for n in no do
    if names.contains n then throwError "unexpected dependency of {root} on {n}"
    logInfo m!"{root} independent of {n} within the project"

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  verifyUses env `SixCover.three_oriented
    [`SixCover.frame_reindexed, `SixCover.Three.Base.joined, `SixCover.Three.center_exclusion,
     `SixCover.Three.top_join, `SixCover.Three.upper_join, `SixCover.Three.Base.lower_join,
     `SixCover.Three.Joined.lower_case, `SixCover.Three.Joined.upper_case]
    [`SixCover.five_point, `SixCover.no_upper, `SixCover.no_lower, `SixCover.no_oriented,
     `SixCover.three_std, `SixCover.normalized_impossible, `SixCover.S6_eq_two]
  verifyUses env `SixCover.S6_eq_two
    [`SixCover.reduction, `SixCover.cyclic_impossible, `SixCover.adjacent_impossible,
     `SixCover.opposite_impossible, `SixCover.three_oriented, `SixCover.five_point,
     `SixCover.no_upper, `SixCover.no_lower, `SixCover.two_coverable, `SixCover.at_iff] []

-- Inspect the complete set of declarations exported by the proof modules.
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut thms := 0
  let mut modules := 0
  for m in env.header.modules, data in env.header.moduleData do
    if (`SixCover).isPrefixOf m.module then
      modules := modules + 1
      for ci in data.constants do
        count := count + 1
        if ci.isTheorem then thms := thms + 1
        if ci.isAxiom then throwError "new axiom: {ci.name}"
        let used ← collectAxioms ci.name
        for a in used do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unexpected axiom {a} in {ci.name}"
  unless modules == 74 && thms > 0 do throwError "unexpected module or theorem count"
  logInfo m!"Checked {count} declarations ({thms} theorem declarations) in {modules} project modules"
  logInfo "No project axioms. All axiom dependencies lie in [propext, Classical.choice, Quot.sound]."
