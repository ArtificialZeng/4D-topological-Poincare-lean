import R3CAudit
import R3CB4B5Pipeline
import R3CB4PatchMove
import R3CB4DualModel
import R3CB4ModelNegligible
import R3CB5CrossPatch
import Lean

set_option autoImplicit false
namespace Poincare4D.Row34R3

example : SimplePointChartsTarget := simplePointChartsTarget_holds
example : DualPointChartsTarget := dualPointChartsTarget_holds
example : DoublePointChartsTarget := doublePointChartsTarget_holds
example : geometricDualNegligibleTarget := geometricDualNegligibleTarget_holds
example : Nonempty (MovedCores B4Model.geometry) := B4Model.movedCores_nonempty
example : B4Model.movedCores.Negligible := B4Model.zeroMovedCores_negligible
example : B4InitialConfigurationTarget → B4WeakWhitneyStepTarget → lemma31MovesTarget :=
  lemma31MovesTarget_of_descent
example (F : B5NeighbourhoodFamily) :
    B5NeighbourhoodSmoothTarget F → B5ExteriorCollarTarget F → towerNeighbourhoodTarget :=
  towerNeighbourhoodTarget_of_collar geometricDualNegligibleTarget_holds F
example (F : B5NeighbourhoodFamily) :
    a9Target → B4InitialConfigurationTarget → B4WeakWhitneyStepTarget →
      B5NeighbourhoodSmoothTarget F → B5ExteriorCollarTarget F → theorem41Strong :=
  fun hA9 hi hs hsm hext => theorem41Strong_of_B4B5 hA9 hi hs F hsm hext

end Poincare4D.Row34R3

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3"
  for manifest in #["STATEMENT_FREEZE_R3.sha256","STATEMENT_FREEZE_B4_B5.sha256"] do
    let check ← IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root
    }
    unless check.exitCode == 0 do
      throwError "Statement freeze mismatch {manifest}: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  unless (env.getModuleIdx? `R3CAudit).isSome do
    throwError "Missing first accepted R3 audit"
  let mut roots : Array Name := #[]
  for moduleName in #[`R3CB4StageInterior, `R3CB4LocalBase, `R3CB4SimpleDualChart,
      `R3CB4DoubleChart, `R3CB4b, `R3CB4PairSelection, `R3CB4Moves, `R3CB4WhitneyLoop,
      `R3CB4SupportedMove, `R3CB4PatchMove, `R3CB4Model, `R3CB4DualModel,
      `R3CB4ModelNegligible, `R3CB5CrossingTree, `R3CB5Neighbourhood,
      `R3CB5CrossPatch, `R3CB4B5Pipeline] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    if data.constNames.isEmpty then
      throwError "Empty module {moduleName}"
    for name in data.constNames do
      let owner := (env.getModuleIdxFor? name).map ModuleIdx.toNat
      let isOwned := owner == some idx.toNat
      unless isOwned do
        let expectedOwner := (env.getModuleIdx? `R3CB4SimpleDualChart).map ModuleIdx.toNat
        unless moduleName == `R3CB4DoubleChart &&
            name == `Poincare4D.Thm51Rows34.R2.sheetCoordinates.eq_1 &&
            expectedOwner.isSome && owner == expectedOwner do
          throwError "Unexpected owned origin {moduleName} {name} {owner}"
        logInfo m!"Shared Lean-generated equation {name}, audited under R3CB4SimpleDualChart"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned constant {name}"
      if isOwned then
        roots := roots.push name
    logInfo m!"OWNED_MODULE {moduleName} {data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          pending := pending.push dependency
  logInfo m!"R3C_AUDIT2_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
