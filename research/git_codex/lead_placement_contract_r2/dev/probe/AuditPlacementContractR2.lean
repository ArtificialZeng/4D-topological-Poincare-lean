import PlacementSanityR2
import Lean
open Lean Elab Command in
run_cmd do
  let scopeRoot := "/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2"
  let expectedFreeze : String := "830d27e2d558062cea79e4b815a25ce75e594ba16d6b1611389acb4309048ec4  source/PlacementGeometryR2.lean\n0e7313d617c5dd9d8cdeff1eae8a4075dc1ae8915479312f019419feaeb63150  source/ControlledSBPlacementTargetR2.lean\nb045c8e532b03e82cf1684e08fdf4b91eb2e971ae12cf3cd3d8c8988e46fce24  source/Theorem51DecompositionR2.lean\n"
  let frozen ← liftIO <| IO.FS.readFile (scopeRoot ++ "/TARGET_FREEZE.sha256")
  unless frozen == expectedFreeze do throwError "Frozen manifest changed"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum"
    args := #["-a", "256", "-c", scopeRoot ++ "/TARGET_FREEZE.sha256"]
    cwd := some scopeRoot }
  unless check.exitCode == 0 do throwError "Frozen statement bytes changed: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PlacementGeometryR2, `ControlledSBPlacementTargetR2,
    `Theorem51DecompositionR2, `PlacementProjectionR2, `PlacementSanityR2]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        owned := owned ++ env.header.moduleData[i]!.constNames
    unless found do throwError "Missing R2 owned module {m}"
  let ns := `Poincare4D.PlacementContractR2
  let targets : Array Name := #[`sourceTheorem51Target, `rawModelComparisonTarget,
    `collarLiftTarget, `controlledSBPlacementTargetR2, `edgeCalibrationTarget,
    `blockSpineTarget, `compatibleStageTarget, `signedPresentationTarget, `retainedPresentationTarget]
      |>.map (ns ++ ·)
  let outputs : Array Name := #[`SourcePlacement, `RawModelComparison, `CollarLift,
    `ControlledSBPlacement] |>.map (ns ++ ·)
  let mut theoremCount := 0
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
    if ci.isTheorem then
      theoremCount := theoremCount + 1
      let mut type := ci.type
      let mut conditional := false
      while type.isForall do
        match type with
        | .forallE _ domain body _ =>
          if domain.getUsedConstants.any (fun c => targets.contains c || outputs.contains c) then
            conditional := true
          type := body
        | _ => pure ()
      let head := type.getAppFn.constName?.getD Name.anonymous
      let mut geometricClaim := targets.contains head
      if head == `Nonempty || head == `Exists then
        let args := type.getAppArgs
        if !args.isEmpty then
          geometricClaim := geometricClaim ||
            outputs.contains (args[0]!.getAppFn.constName?.getD Name.anonymous)
      if geometricClaim && !conditional then
        throwError "Hypothesis-free geometric target theorem {n}"
  for t in targets do
    match env.find? t with
    | some (.defnInfo _) => logInfo m!"UNPROVED_DEF {t}"
    | _ => throwError "Unproved target no longer a def: {t}"
    if env.contains (Name.str t "holds") || env.contains (Name.str ns (t.getString! ++ "_holds")) then
      throwError "Unexpected target producer {t}"
  for forbidden in #[`frontier_eq, `frontier_boundary] do
    if env.contains (ns ++ `SourcePlacement ++ forbidden) then
      throwError "R1 ambient frontier field survived"
  let some smooth := env.find? (ns ++ `SmoothEmbedding4) | throwError "Missing smooth embedding predicate"
  match smooth with
  | .defnInfo v =>
    for dep in #[`ContMDiff, `mfderiv, `Function.Injective, `Topology.IsEmbedding] do
      unless v.value.getUsedConstants.contains dep do throwError "Smooth predicate lost {dep}"
  | _ => throwError "SmoothEmbedding4 is not a definition"
  for ctor in #[`SourcePlacement.mk, `GeometricTower.mk] do
    let some ci := env.find? (ns ++ ctor) | throwError "Missing constructor {ctor}"
    let uses := ci.type.getUsedConstants
    for bad in #[ns ++ `RawModelComparison, ns ++ `CollarLift,
        `Poincare4D.PlacementContract.RootCoordinates, `Poincare4D.ThreadingContract.FramedTower] do
      if uses.contains bad then throwError "Source theorem has adapter input/output {ctor}: {bad}"
  for ctor in #[`SourcePlacement.mk, `SixStageGeometry.mk] do
    let some ci := env.find? (ns ++ ctor) | throwError "Missing {ctor}"
    unless ci.type.getUsedConstants.contains (ns ++ `SmoothEmbedding4) do
      throwError "Missing full-rank predicate in {ctor}"
  let some atlas := env.find? (ns ++ `SmoothStage.mk) | throwError "Missing compatible stage"
  for dep in #[`Poincare4D.FiniteOrientationTransitions.chartMap,
      `Poincare4D.ThreeStageSmoothAtlas.blockMap] do
    unless atlas.type.getUsedConstants.contains dep do throwError "Canonical interior chart lost {dep}"
  for (short, dep) in #[
      (`ControlledSBPlacement.toPlacement, `ControlledSBPlacement.source),
      (`ControlledSBPlacement.toPlacement, `ControlledSBPlacement.lift),
      (`controlledSBPlacement_of_three, `assemblePlacement),
      (`SourcePlacement.retained_interior, `SourcePlacement.stage_frontier),
      (`SourcePlacement.root_not_stage_frontier, `SourcePlacement.openAttaching_interior)] do
    let n := ns ++ short
    let expected := ns ++ dep
    let mut pending := #[n]
    let mut seen : Array Name := #[]
    let mut found := false
    while !pending.isEmpty && !found do
      let c := pending.back!
      pending := pending.pop
      unless seen.contains c do
        seen := seen.push c
        let value ← match env.find? c with
          | some (.defnInfo v) => pure v.value
          | some (.thmInfo v) => pure v.value
          | _ => throwError "Missing theorem/definition {c}"
        for u in value.getUsedConstants do
          if u == expected then found := true
          if owned.contains u && !seen.contains u then
            match env.find? u with
            | some (.defnInfo _) | some (.thmInfo _) => pending := pending.push u
            | _ => pure ()
    unless found do throwError "Expected conditional supplier missing: {n}: {expected}"
  liftIO <| IO.println s!"R2_ALL_OWNED_COUNT {owned.size}; THEOREM_COUNT {theoremCount}"
  liftIO <| IO.println "PLACEMENT_R2_FREEZE_SAFE_STD3_PASS"
  liftIO <| IO.println "NINE_UNPROVED_TARGET_DEFS; NO_GEOMETRIC_EXISTENCE_PROVED; ORIGINAL_THEOREM_INCOMPLETE"
#print axioms Poincare4D.PlacementContractR2.controlledSBPlacement_of_three
#print axioms Poincare4D.PlacementContractR2.SourcePlacement.root_not_stage_frontier
#print axioms Poincare4D.PlacementContractR2.SourcePlacement.ambient_frontier_subset
