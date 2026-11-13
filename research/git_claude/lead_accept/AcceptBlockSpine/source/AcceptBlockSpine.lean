import ActualCoreMembership
import ActualLocalCylinder
import BlockSpineInstances
import CylinderInjective
import CylinderPieces
import CylinderSurjective
import LocalCylinder
import LocalCylinderCover
import LocalCylinderInjective
import PositiveGeometry
import SpineCandidate
import SpineRelative
import ZeroBijective
import ZeroCoordinates
import ZeroGeometry
import ZeroRelative
import Lean

/-! The lead's acceptance gate for the worker scope `codex-4/research/git_codex/lead_block_spine`: the instance
`Poincare4D.BlockSpineInstances.blockSpine` has exactly the type `∀ {n} (s : Fin n → Bool), PlacementContract.BlockSpine s`
with `BlockSpine` from the frozen revision-1 module `PlacementGeometry`; every worker constant is safe and on the
three standard axioms. THROWS otherwise. -/

open Lean Elab Command Meta in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[`ActualCoreMembership, `ActualLocalCylinder, `BlockSpineInstances, `CylinderInjective, `CylinderPieces, `CylinderSurjective, `LocalCylinder, `LocalCylinderCover, `LocalCylinderInjective, `PositiveGeometry, `SpineCandidate, `SpineRelative, `ZeroBijective, `ZeroCoordinates, `ZeroGeometry, `ZeroRelative]
  let mut names : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      names := names ++ env.header.moduleData[i]!.constNames
  let mut count := 0
  for n in names do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let BS := `Poincare4D.PlacementContract.BlockSpine
  let some idx := env.getModuleIdxFor? BS | throwError "Missing {BS}"
  unless env.header.moduleNames[idx.toNat]! == `PlacementGeometry do
    throwError "BlockSpine not from the frozen module PlacementGeometry"
  for p in #[`Poincare4D.BlockSpineInstances.blockSpine, `Poincare4D.BlockSpineInstances.blockSpineZero,
      `Poincare4D.BlockSpineInstances.blockSpineOne] do
    let some ci := env.find? p | throwError "Missing {p}"
    unless names.contains p do throwError "{p} not in the worker modules"
    let ok ← liftTermElabM <| forallTelescope ci.type fun _ body => pure (body.getAppFn.constName? == some BS)
    unless ok do throwError "{p} does not end in PlacementContract.BlockSpine"
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := #[p]
    let mut visited := 0
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      visited := visited + 1
      let some info := env.find? c | throwError "UNKNOWN CONSTANT {c} in the closure of {p}"
      let mut next := info.type.getUsedConstants
      match info with
      | .thmInfo v => next := next ++ v.value.getUsedConstants
      | .defnInfo v => next := next ++ v.value.getUsedConstants
      | .opaqueInfo v => next := next ++ v.value.getUsedConstants
      | _ => pure ()
      for d in next do
        unless seen.contains d do todo := todo.push d
    liftIO <| IO.println s!"ACCEPT\t{p} : {ci.type}\tCLOSURE_OK {visited}"
  -- the general instance must quantify over every n and every sign family
  let some ci := env.find? `Poincare4D.BlockSpineInstances.blockSpine | throwError "Missing"
  let same ← liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm (← `(∀ {n : ℕ} (s : Fin n → Bool), Poincare4D.PlacementContract.BlockSpine s)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    isDefEq e ci.type
  unless same do throwError "blockSpine does not have the expected universally quantified BlockSpine type"
  liftIO <| IO.println s!"WORKER_CONSTANTS\t{count}"
  liftIO <| IO.println "LEAD_ACCEPT_BLOCK_SPINE_PASS"
