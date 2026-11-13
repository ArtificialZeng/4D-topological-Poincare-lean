import PlacementSanityR3
import Lean
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3"
  let expectedFreeze : String := "82fb28ad8c600690669ced0cbb2470f0d87300e2de49f998b423356d518819cf  source/CorrectedStageR3.lean\n850179ad1ad5e453447f48c7deb6e1dbe425a23952f2697801313daffb856f09  source/PlacementGeometryR3.lean\nb4cce49fd3fcfac33f0aee59db0f0ec86a3bc1dfd17f387396a6d14ffd1cf75a  source/ControlledSBPlacementTargetR3.lean\nf7c8ae77b09268c47f02da78a24f972d1321976f936c2ae2f424f47854a50850  source/RawComparisonTargetR3.lean\n"
  let actualFreeze ← liftIO <| IO.FS.readFile (root ++ "/TARGET_FREEZE.sha256")
  unless actualFreeze == expectedFreeze do throwError "Target freeze manifest changed"
  for manifest in #["TARGET_FREEZE.sha256", "PROOF_FREEZE.sha256"] do
    let check ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "/" ++ manifest], cwd := some root }
    unless check.exitCode == 0 do throwError "Frozen bytes changed: {check.stdout} {check.stderr}"
  let proofManifest ← liftIO <| IO.FS.readFile (root ++ "/PROOF_FREEZE.sha256")
  unless proofManifest == "ac19ab80efcb2c663bb0d45ad145ef0506dd2580ba99cfbd4488f63edb37eb02  source/PlacementSuppliersR3.lean\n6ef115b2a98a12f397d7ee32a0bad90fdbf180df6aab2401a23867e6ac3d7ccf  source/PlacementProjectionR3.lean\nf78806efae18c39d25a68c2877f79c404f608a07c0ef803f11770d07c1aa57be  source/PlacementSanityR3.lean\n1bbd023754616bce8350f7330cd9c1d75587e3d77b20b3ad304550d1465d9e83  FROZEN_TYPES.txt\n" do throwError "Proof/type manifest changed"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CorrectedStageR3, `PlacementGeometryR3,
    `ControlledSBPlacementTargetR3, `RawComparisonTargetR3,
    `PlacementSuppliersR3, `PlacementProjectionR3, `PlacementSanityR3]
  let mut owned : Array Name := #[]
  let mut rows : Array String := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        for n in env.header.moduleData[i]!.constNames do
          owned := owned.push n
          let some ci := env.find? n | throwError "Missing {n}"
          rows := rows.push s!"{n}\t{reprStr ci.type}\n"
    unless found do throwError "Missing owned module {m}"
  let frozenTypes ← liftIO <| IO.FS.readFile (root ++ "/FROZEN_TYPES.txt")
  unless frozenTypes == String.join rows.toList do throwError "Declaration types changed"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theoremCount := 0
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
    if ci.isTheorem then theoremCount := theoremCount + 1
  let ns := `Poincare4D.PlacementContractR3
  let openTargets : Array Name := #[`sourceTheorem51TargetR3, `admissibleCollarTarget,
    `collarLiftTarget, `controlledSBPlacementTargetR3, `rawStageComparisonTarget,
    `rawCassonComparisonTarget]
  for short in openTargets do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Open target changed declaration kind {n}"
    if env.contains (ns ++ Name.mkSimple (short.getString! ++ "_holds")) then
      throwError "Unexpected existence producer {n}"
    logInfo m!"OPEN_TARGET_DEF {n}"
  let raw : Array Name := #[`Poincare4D.FiniteBranchingPlumbingTower.Stage,
    `Poincare4D.InfiniteBranchingPlumbingTower.Limit,
    `Poincare4D.PlacementContract.ZeroFramingCalibration,
    `Poincare4D.PlacementContract.EdgeFilled,
    `Poincare4D.CoreCassonTarget.FilledParent,
    `Poincare4D.CoreCassonTarget.CandidateCassonSpace,
    `Poincare4D.FiniteKinkActualChildren.attachMap,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist,
    ns ++ `RawStageComparison, ns ++ `RawCassonComparison,
    `Poincare4D.ThreadingContract.FramedTower]
  let mut pending : Array Name := #[ns ++ `SourcePlacement.mk, ns ++ `GeometricTower.mk,
    ns ++ `SBDefiningData.mk, ns ++ `RetainedGeometry.mk, ns ++ `correctedCalibration]
  let mut seen : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.push n
      let some ci := env.find? n | throwError "Missing source dependency {n}"
      let mut uses := ci.type.getUsedConstants
      match ci with
      | .defnInfo v => uses := uses ++ v.value.getUsedConstants
      | .thmInfo v => uses := uses ++ v.value.getUsedConstants
      | _ => pure ()
      for u in uses do
        if raw.contains u then throwError "Raw carrier/adapter reached from corrected source {n}: {u}"
        if owned.contains u && !seen.contains u then pending := pending.push u
  for field in #[`RetainedGeometry.source_eq, `RetainedGeometry.value_eq,
      `RetainedGeometry.atlas_eq, `RetainedGeometry.regular_chart_eq,
      `AdmissibleCollar.boundary_contact] do
    unless env.contains (ns ++ field) do throwError "Missing repaired field {field}"
  for (short, dependencies) in #[
      (`RetainedGeometry.mk, #[`SBDefiningData.stableFinitePoint, `SBDefiningData.finitePoint]),
      (`SourcePlacement.mk, #[`SmoothEmbedding4, `physicalBoundary, `lowerSpine]),
      (`spinesOfEdges, #[`Poincare4D.BlockSpineInstances.blockSpine]),
      (`ControlledSBPlacement.toPlacement, #[`FrameAgreement, `RawStageComparison]) ] do
    let n := ns ++ short
    let some ci := env.find? n | throwError "Missing check declaration {n}"
    let uses := ci.type.getUsedConstants
    for dep in dependencies do
      let dep := if env.contains (ns ++ dep) then ns ++ dep else dep
      if short == `spinesOfEdges then
        match ci with
        | .defnInfo v =>
          unless v.value.getUsedConstants.contains dep do throwError "Missing accepted block supplier {dep}"
        | _ => throwError "Missing spine constructor"
      else
        unless uses.contains dep do throwError "Missing type dependency {n}: {dep}"
  let some smooth := env.find? `Poincare4D.PlacementContractR2.SmoothEmbedding4
    | throwError "Missing reused full-rank predicate"
  match smooth with
  | .defnInfo v =>
    for dep in #[`ContMDiff, `mfderiv, `Function.Injective, `Topology.IsEmbedding] do
      unless v.value.getUsedConstants.contains dep do throwError "Full-rank predicate lost {dep}"
  | _ => throwError "Smooth predicate is no longer a definition"
  liftIO <| IO.println s!"R3_ALL_OWNED_COUNT {owned.size}; THEOREM_COUNT {theoremCount}"
  liftIO <| IO.println "R3_FROZEN_TYPES_FREEZE_SAFE_STD3_PASS"
  liftIO <| IO.println "CORRECTED_CALIBRATION_SUPPLIED; CONDITIONAL_PROJECTION; SIX_OPEN_TARGET_DEFS"
  liftIO <| IO.println "SOURCE_EXISTENCE_OPEN; ORIGINAL_POINCARE_THEOREM_INCOMPLETE"
#print axioms Poincare4D.PlacementContractR3.correctedCalibrationTarget_holds
#print axioms Poincare4D.PlacementContractR3.ControlledSBPlacement.toPlacement
#print axioms Poincare4D.PlacementContractR3.AdmissibleCollar.no_extra_boundary_contact
