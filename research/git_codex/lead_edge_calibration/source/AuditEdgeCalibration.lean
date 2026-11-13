import EdgeCalibrationFrozenTypes
import Lean

/-! Throwing all-owned/type/provenance audit. It certifies outcome C only. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`EdgeCalibrationTarget, `EdgeCalibrationSpecialization,
    `EdgeCalibrationPartialTarget, `EdgeCalibrationCorrected, `EdgeCalibrationTwist,
    `EdgeCalibrationFrozenTypes]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        owned := owned ++ env.header.moduleData[i]!.constNames
    unless found do throwError "Missing owned module {m}"
  if owned.isEmpty then throwError "Empty owned audit"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/axiom/implementedBy declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  let ns := `Poincare4D.EdgeCalibration
  let theoremNames : Array Name := #[
    `erase_relation,
    `unerase_relation,
    `eraseQuotient_parent,
    `calibrated_of_native,
    `native_of_calibration,
    `specialization_holds,
    `normalization_holds,
    `calibration_at_one_one_node,
    `unary_nodeData,
    `target_of_all_calibrations,
    `correctedEvaluation_continuous,
    `correctedEvaluation_relation,
    `correctedDescend_continuous,
    `correctedDescend_surjective,
    `corrected_mixed,
    `correctedDescend_injective,
    `correctedHomeomorph_outer,
    `edgeCalibrationOneOneCorrected_holds,
    `rawFromComparison_holds,
    `oneKinkCorrection_holds,
    `oneKinkCorrectionNonzero_holds,
    `normalLoopObstruction_holds,
    `normalWinding_refl,
    `diskExtensionObstruction_holds]
  for short in theoremNames do
    let n := ns ++ short
    let expected := ns ++ Name.mkSimple ("expected_" ++ short.toString)
    let some (.thmInfo th) := env.find? n | throwError "Missing theorem {n}"
    let some (.defnInfo ex) := env.find? expected | throwError "Missing frozen type {expected}"
    unless ex.type == mkSort Level.zero do throwError "Frozen type is not Prop: {expected}"
    liftTermElabM do
      unless ← Lean.Meta.isDefEq th.type ex.value do
        throwError "Frozen theorem type mismatch {n}"
  -- Exact serialized Lean Expr snapshots additionally cover every generated/private
  -- theorem, including the compiler's sizeOf and proof helpers.
  let frozenText ← liftIO <| IO.FS.readFile
    "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_edge_calibration/FROZEN_THEOREM_TYPES.json"
  let frozen ← match Json.parse frozenText with
    | .ok j => pure j
    | .error e => throwError "Invalid frozen type snapshot: {e}"
  let mut allTheorems := 0
  for n in owned do
    match env.find? n with
    | some (.thmInfo th) =>
      allTheorems := allTheorems + 1
      match frozen.getObjValAs? String n.toString with
      | .ok value => unless value == reprStr th.type do throwError "Exact frozen Expr mismatch {n}"
      | .error e => throwError "Theorem absent from frozen ledger {n}: {e}"
    | _ => pure ()
  for (short, statement) in #[
    (`specialization_holds, `specializationStatement),
    (`normalization_holds, `normalizationStatement),
    (`edgeCalibrationOneOneCorrected_holds, `edgeCalibrationOneOneCorrectedTarget),
    (`oneKinkCorrection_holds, `oneKinkCorrectionStatement),
    (`oneKinkCorrectionNonzero_holds, `oneKinkCorrectionNonzeroStatement),
    (`normalLoopObstruction_holds, `normalLoopObstructionStatement),
    (`diskExtensionObstruction_holds, `diskExtensionObstructionStatement),
    (`rawFromComparison_holds, `rawFromComparisonStatement)] do
    let some (.thmInfo th) := env.find? (ns ++ short) | throwError "Missing delivered theorem {short}"
    unless th.type == mkConst (ns ++ statement) do throwError "Literal frozen statement mismatch {short}"
  for short in #[`edgeCalibrationOneOneTarget, `Calibrated, `oneRelation, `RawCorrectedComparison] do
    match env.find? (ns ++ short) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Target must remain definition {short}"
  for short in #[`edgeCalibrationOneOne_holds, `not_edgeCalibrationOneOneTarget] do
    if env.contains (ns ++ short) then throwError "Unexpected raw decision claim {short}"
  let some (.defnInfo raw) := env.find? (ns ++ `rawAttach) | throwError "Missing raw attachment"
  unless raw.value.getUsedConstants.contains `Poincare4D.FiniteKinkActualChildren.attachMap &&
    raw.value.getUsedConstants.contains `Poincare4D.FiniteCorrectedOuterMark.markingTwist do
    throwError "Raw target lost original tube or twist"
  let some (.defnInfo corr) := env.find? (ns ++ `correctedAttach) | throwError "Missing corrected attachment"
  unless corr.value.getUsedConstants.contains `Poincare4D.CoreFramedTubeBridge.explicitAttachMap do
    throwError "Corrected attachment lost actual explicit tube"
  for (n,m) in #[
    (`Poincare4D.PlacementContract.edgeFillRel, `PlacementGeometry),
    (`Poincare4D.PlacementContract.ZeroFramingCalibration, `PlacementGeometry),
    (`Poincare4D.CoreCassonTarget.raw_attachment_on_corrected_mark, `CandidateTargets),
    (`Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair,
      `Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing upstream {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Upstream rebound {n}"
  liftIO <| IO.println s!"EDGE_CALIBRATION_ALL_OWNED {owned.size}; DELIVERED_THEOREMS {theoremNames.size}; ALL_FROZEN_THEOREMS {allTheorems}"
  liftIO <| IO.println "EDGE_CALIBRATION_SAFE_STD3_PASS"
  liftIO <| IO.println "DECISION_C_HONEST_PARTIAL; RAW_FOUR_CASES_UNRESOLVED; CORRECTED_FOUR_CASES_PROVED"

#print axioms Poincare4D.EdgeCalibration.specialization_holds
#print axioms Poincare4D.EdgeCalibration.target_of_all_calibrations
#print axioms Poincare4D.EdgeCalibration.edgeCalibrationOneOneCorrected_holds
#print axioms Poincare4D.EdgeCalibration.diskExtensionObstruction_holds
