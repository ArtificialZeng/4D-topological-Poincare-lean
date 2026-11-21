import R10FFrameR42
import R10FClosedEmbeddingR42
import R10FPortFrontierR42
import R10FBetaWitnessR42
import R10FMeetingResiduesR42
import R10FGapBoundaryR42
import R10FRelativeEngulfingR42
import R10FSourceControlR42
import R10FNonVacuity5
import R10FUpperNeighborhoodsR42
import R10FFiniteInteriorR42
import R10FBetaCountableR42
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10F.Audit5

open Lean Elab Command
open R42

private def explicitBinders : Expr → List Name
  | .forallE n _ b .default => n :: explicitBinders b
  | .forallE _ _ b _ => explicitBinders b
  | .letE _ _ _ b _ => explicitBinders b
  | .mdata _ b => explicitBinders b
  | _ => []

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Wrong Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let scope := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  for dir in #[scope / "..", scope] do
    let hashes ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE.sha256"],
      cwd := some dir }
    unless hashes.exitCode == 0 do throwError "Statement freeze failed {dir}: {hashes.stdout}"

  let finalHash ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "FINAL_FRAME_FREEZE.sha256"],
    cwd := some scope }
  unless finalHash.exitCode == 0 do throwError "Final frame freeze failed {finalHash.stdout}"

  let env := (← getEnv).setExporting false
  for m in #[`R3CAssembly, `R3CStatements, `A9XNegativeA93] do
    if (env.getModuleIdx? m).isSome then throwError "Unexpected Row 8 import {m}"

  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing or wrong origin for {n}, expected {m}"

  for (n,m) in #[(``closedDesignWhGen,`R10FClosedDesignR42), (``closedProjection_rim_saturated,`R10FClosedRimR42),
      (``branchBinding_top_empty,`R10FClosedDesignR42), (``finite_positive_iff_norm,`R10FFrontierReadR42),
      (``includeDesign_openEmbedding,`R10FClosedEmbeddingR42),
      (``next_ports_disjoint_positive,`R10FPortFrontierR42),
      (``explicit_beta_not_sep,`R10FBetaWitnessR42),
      (``attaching_range_eq_negative,`R10FMarkedRangeR42), (``alphaSphereTarget,`R10FSphereTargetR42),
      (``SphereSourceLeaf,`R10FStatementsR42), (``b6_target_on_placement,`R10FStatementsR42),
      (``sep_of_meeting,`R10FBetaSepR42), (``meeting_descent_of_fibers,`R10FMeetingResiduesR42),
      (``proper_of_actual_compact_gapPlus,`R10FProperR42), (``proper_iff_avoids_positive,`R10FGapBoundaryR42),
      (``relativeStandard_of_sphere,`R10FFrameCoreR42), (``row10Target_of_named_leaves,`R10FFrameR42),
      (``relativeEngulfing_of_protected_charts,`R10FRelativeEngulfingR42),
      (``initial_image_boundary,`R10FSourceControlR42), (``regularChart_of_regular_read,`R10FSourceControlR42),
      (``b8_protected_of_meeting,`R10FSphereProtectedR42),
      (``sphereControl_of_residue,`R10FResidualLeavesR42),
      (``four_dimensional_dilation_moves,`R10FNonVacuity5),
      (``unary_next_ports_nonempty,`R10FNonVacuity5),
      (``unary_closed_design_embedding,`R10FNonVacuity5),
      (``exists_protected_upper_neighborhoods,`R10FUpperNeighborhoodsR42),
      (``regular_chunk_germ,`R10FRegularGermsR42),
      (``retained_interior_away_from_negative,`R10FFiniteInteriorR42),
      (``beta_sphere_singular_countable,`R10FBetaCountableR42)] do
    origin n m

  let some terminal := env.find? ``row10Target_of_named_leaves |
    throwError "Missing terminal theorem"
  let binders := explicitBinders terminal.type
  unless binders == [`F, `P, `E, `J, `Bdry, `Charts, `L, `O, `S, `B, `Fork,
      `M, `_Frontier, `Bind, `Gaps, `SphereSource, `B8] do
    throwError "Unexpected explicit terminal telescope {binders}"
  let refs := terminal.type.getUsedConstants
  for n in #[``R41.PlacementFamilyLeaf, ``R41.RelativeEngulfingLeaf, ``R41.FiniteBallIterationLeaf,
      ``R41.FrontierControlLeaf, ``RegularReadLeaf, ``R41.MarkedLiftLeaf, ``JointAssociation.OrderedAssociation,
      ``R41.MarkedSiblingFamily, ``R41.BranchChartFamily, ``R41.ForkExtensionFamily, ``R10F.MeetingChoice,
      ``R41.BranchBinding, ``R41.FullCollarBinding, ``GapAvoidsPositiveLeaf,
      ``SphereSourceLeaf, ``SphereResidualOn, ``targetOnPlacement,
      ``sep_of_meeting, ``proper_iff_avoids_positive, ``R41.row10Target] do
    unless refs.contains n do throwError "Missing named terminal type dependency {n}"
  for n in #[``R41.IterationControl, ``R41.Leaves, ``R41.AssociationChoice, ``R10F.SphereChoice,
      ``JointAssociationR4.MeetingR4.upperDiagonalControlTarget, ``ActualBetaDesignR4.betaCollarSeparationTargetR4,
      ``R41.RegularChartLeaf, ``R10F.SphereControlOn] do
    if refs.contains n then throwError "Unexpected terminal hypothesis {n}"

  let owned := #[`R10FClosedDesignR42, `R10FClosedRimR42, `R10FFrontierReadR42,
    `R10FTorusInteriorR42, `R10FMarkedRangeR42, `R10FSphereTargetR42, `R10FStatementsR42,
    `R10FDesignSupportR42, `R10FComponentsR42, `R10FBetaSepR42, `R10FProperR42,
    `R10FMeetingResiduesR42, `R10FGapBoundaryR42, `R10FFrameCoreR42, `R10FFrameR42,
    `R10FChartShrinkR42, `R10FAmbientShrinkR42, `R10FDisjointMotionR42,
    `R10FRelativeEngulfingR42, `R10FSourceControlR42, `R10FClosedEmbeddingR42,
    `R10FPortFrontierR42, `R10FBetaWitnessR42, `R10FProtectedDesignR42,
    `R10FSphereProtectedR42, `R10FResidualLeavesR42, `R10FNonVacuity5,
    `R10FUpperNeighborhoodsR42, `R10FRegularGermsR42, `R10FInteriorRangeR42,
    `R10FFiniteInteriorR42, `R10FBetaCountableR42]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data for {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      origin n m
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if m == `R10FBetaWitnessR42 && !ci.isTheorem then continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
      roots := roots.push n

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let excluded := #[`Poincare4D.PlacementContract.SBRetainedGeometry,
    `Poincare4D.PlacementContractR2.RetainedGeometry, `Poincare4D.PlacementContractR3.RawStageComparison,
    `Poincare4D.R10F.MarkedStageChoice, `Poincare4D.ThreadingContract.FramedTower,
    `Poincare4D.ThreadingContract.OpenCassonPlacement, `Poincare4D.H2R5PortBridge.PlacementInput,
    `Poincare4D.R10F.frontierIdentitySpecification, `Poincare4D.R10F.compactExtensionSpecification, `Poincare4D.R10F.ClosedDesignModel,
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

  for n in [``ActualAlphaDesign.actualAlphaRecognition_holds, ``R10F.betaRecognitionR4_of_sphereControl,
      ``ActualStableStage.definingData, ``closedDesignWhGen, ``sep_of_meeting,
      ``exists_supported_dilation, ``R41.sourceOfLeaves, ``b8_protected_of_meeting] do
    unless seen.contains n do throwError "Missing intended dependency {n}"
  logInfo m!"R10F_AUDIT5_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.R10F.Audit5
