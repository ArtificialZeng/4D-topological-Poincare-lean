import VAXRow3
import VAXCollars
import VAXTerminal

open Lean Elab Command
open Poincare4D Poincare4D.VAX
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.PlacementContractR3 Poincare4D.Row4Design

#check (not_a9Target : ¬ Row4Design.a9Target)
#check (not_torusTransverseOnceTarget : ¬ Thm51Rows34.R2.torusTransverseOnceTarget)
#check (not_row3AlgebraicDualTarget : ¬ Thm51Rows34.R2.row3AlgebraicDualTarget)
#check (not_cleanCollarStrong : ¬ Row4Design.cleanCollarStrong)
#check (not_cleanCollarTargetR2 : ¬ Thm51Rows34.R2.cleanCollarTarget)
#check (not_collarChainTarget : ¬ Row4Design.collarChainTarget)
#check (vacuous_collarChainStep : Row4Design.collarChainStepTarget)
#check (vacuous_triangularStage : Row4Design.triangularStageTarget)
#check (vacuous_torusCompressionBridge : Thm51Rows34.R2.torusCompressionBridgeTarget)
#check (row3Geometry_nonempty_iff : ∀ Q : LevelTree,
  Nonempty (Row3Geometry Q) ↔ IsEmpty (PortIndex Q 1) ∧ Nonempty (Complement Q))

run_cmd do
  let env ← getEnv
  let modules := #[`VAXPinned, `VAXRow3, `VAXRimResident, `VAXRimChart, `VAXCollars, `VAXTerminal]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {mod}"
    if data.constNames.isEmpty then throwError "Empty module {mod}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected origin for {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned constant {name}"
      pending := pending.push name
    logInfo m!"VAX module {mod}: {data.constNames.size} owned constants"
  let owned := pending.size
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing dependency {name}"
      if info.isUnsafe || info.isPartial then throwError "Unaccepted closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do throwError "Unaccepted closure axiom {name}"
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
        unless seen.contains dependency do pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do pending := pending.push dependency
  logInfo m!"VAX exact types and closure passed: {owned} owned constants, {seen.size} closure constants, axioms {axioms.toArray}"
