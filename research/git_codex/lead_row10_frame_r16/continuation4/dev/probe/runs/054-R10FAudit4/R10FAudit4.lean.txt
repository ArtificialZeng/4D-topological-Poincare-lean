import R10FFourthSpine
import R10FNamedFrame
import R10FReturnR41
import R10FFirstSiblingMark
import R10FThreeSpineNullity
import R10FNonVacuity4
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10F.Audit4

open Lean Elab Command
open R41

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Wrong Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let scope := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let hashes ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE.sha256"],
    cwd := some (scope / "..") }
  unless hashes.exitCode == 0 do throwError "Accepted statement freeze failed {hashes.stdout}"

  let env := (← getEnv).setExporting false
  for m in #[`R3CAssembly, `R3CStatements, `A9XNegativeA93] do
    if (env.getModuleIdx? m).isSome then throwError "Unexpected Row 8 import {m}"

  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing or wrong origin for {n}, expected {m}"

  for (n,m) in #[(``R41.SourcePlacement,`R10FStatementsR41), (``R41.hasMarkedLift_iff,`R10FLiftR41),
      (``R41.row10Target_of_leaves,`R10FFrameR41), (``R41.threading_of_leaves,`R10FThreadingR41),
      (``R41.ReturnedRequest.produced,`R10FReturnR41), (``R41.placedUpperSix_has_protected_nullity,`R10FThreeSpineNullity),
      (``R41.sourceChoice_of_placements,`R10FSourceFromPlacements),
      (``R41.FiniteBallControl.toIterationControl,`R10FFiniteBallControl),
      (``R41.associationChoice_of_siblings_and_forks,`R10FAssociationAssembly),
      (``R41.firstSibling_marking_of_source,`R10FFirstSiblingMark),
      (``R41.repeated_unary_first_fork_empty,`R10FNonVacuity4),
      (``R41.row10Target_of_named_leaves,`R10FNamedFrame)] do
    origin n m

  let some terminal := env.find? ``R41.row10Target_of_named_leaves |
    throwError "Missing terminal theorem"
  let typeRefs := terminal.type.getUsedConstants
  for n in #[``R41.PlacementFamilyLeaf, ``R41.RelativeEngulfingLeaf, ``R41.FiniteBallIterationLeaf,
      ``R41.FrontierControlLeaf, ``R41.RegularChartLeaf, ``R41.MarkedLiftLeaf, ``JointAssociation.OrderedAssociation,
      ``R41.MarkedSiblingFamily, ``R41.BranchChartFamily, ``R41.ForkExtensionFamily, ``R10F.MeetingChoice,
      ``R41.BranchBinding, ``JointAssociationR4.MeetingR4.upperDiagonalControlTarget,
      ``R41.FullCollarBinding, ``ActualBetaDesignR4.betaCollarSeparationTargetR4, ``IsProperMap,
      ``R10F.SphereChoice, ``R41.row10Target] do
    unless typeRefs.contains n do throwError "Missing named terminal hypothesis or conclusion {n}"
  for n in #[``R41.IterationControl, ``R41.Leaves, ``R41.AssociationChoice] do
    if typeRefs.contains n then throwError "Terminal telescope hides a named hypothesis behind {n}"

  let owned := #[`R10FStatementsR41, `R10FLiftR41, `R10FAssociationR41, `R10FFrameR41,
    `R10FThreadingR41, `R10FReturnR41, `R10FShrinkingRead, `R10FPlacementFamily,
    `R10FIteration, `R10FFiniteBallControl, `R10FSourceFromPlacements, `R10FThreeSpineNullity,
    `R10FForkFamilies, `R10FAssociationAssembly, `R10FFirstSiblingMark, `R10FNamedInputs,
    `R10FNamedFrame, `R10FNonVacuity4]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data for {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      origin n m
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
    roots := roots ++ data.constNames

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let excluded := #[`Poincare4D.PlacementContract.SBRetainedGeometry,
    `Poincare4D.PlacementContractR2.RetainedGeometry, `Poincare4D.PlacementContractR3.RawStageComparison,
    `Poincare4D.R10F.MarkedStageChoice, `Poincare4D.ThreadingContract.FramedTower,
    `Poincare4D.ThreadingContract.OpenCassonPlacement, `Poincare4D.H2R5PortBridge.PlacementInput,
    `Poincare4D.R10F.frontierIdentitySpecification, `Poincare4D.R10F.compactExtensionSpecification,
    `Poincare4D.Row34R3.a9Target, `Poincare4D.Row34R3.theorem44Strong_of]
  let mut work := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    unless seen.contains n do
      seen := seen.insert n
      if excluded.contains n then throwError "Forbidden legacy or undecided dependency {n}"
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Disallowed transitive declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do work := work.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do work := work.push d

  for n in [``ActualAlphaDesign.actualAlphaRecognition_holds,
      ``R10F.betaRecognitionR4_of_sphereControl, ``Corrected.TowerTube.returned,
      ``ActualMitosis.placedUpperSix_killsPi1_in_branch, ``ActualStableStage.definingData] do
    unless seen.contains n do throwError "Missing intended dependency {n}"
  logInfo m!"R10F_AUDIT4_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.R10F.Audit4
