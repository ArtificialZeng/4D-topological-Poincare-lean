import ActualMeridianCharacter
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

/- This gate owns exactly the eight frozen mathematical modules, including
private and generated declarations. It is not an independent semantic review. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualPuncturedBoundary, `ActualOutsideDetector,
    `ActualLocalDetector, `ActualDetectorSeam, `ActualDetectorPortCompatibilityProof,
    `ActualWholeDetector, `ActualMeridianDetector, `ActualMeridianCharacter]
  let excluded : Array Name := #[`ActualLongitudePhaseHomotopy, `ActualLongitudeCharacter]
  let moduleNames := env.header.moduleNames
  for m in excluded do
    if moduleNames.contains m then throwError "Excluded longitude module imported: {m}"
  for m in owned do
    let mut hits : Nat := 0
    for i in [:moduleNames.size] do
      if moduleNames[i]! == m then
        hits := hits + 1
        liftIO <| IO.println s!"MODULE_INDEX\t{m}\t{i}"
    unless hits == 1 do throwError "Owned module identity not unique: {m}: {hits}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard transitive axiom: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{idx.toNat}\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty owned coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"
  liftIO <| IO.println "OWNED_SAFETY\tPASS no axiom/unsafe/partial/implementedBy"
  liftIO <| IO.println "LONGITUDE_EXCLUDED\tPASS"

/- Full explicit terminal types: no pretty-printer depth or notation truncation. -/
set_option pp.all true
set_option pp.maxSteps 1000000

#check @Poincare4D.PreferredFramingTraceObligation.Exterior
#check @Poincare4D.PreferredFramingTraceObligation.outerPunctured_original
#check @Poincare4D.PreferredFramingTraceObligation.meridianLoop_original
#check @Poincare4D.PreferredFramingTraceObligation.actual_port_seam
#check @Poincare4D.PreferredFramingTraceObligation.actual_detector_port_compatibility
#check @Poincare4D.PreferredFramingTraceObligation.wholeDetector
#check @Poincare4D.PreferredFramingTraceObligation.wholeDetector_outside
#check @Poincare4D.PreferredFramingTraceObligation.wholeDetector_local
#check @Poincare4D.PreferredFramingTraceObligation.actual_whole_detector_exists
#check @Poincare4D.PreferredFramingTraceObligation.wholeDetector_meridianLoop
#check @Poincare4D.PreferredFramingTraceObligation.basedDetectorCircle
#check @Poincare4D.PreferredFramingTraceObligation.basedDetectorCircle_base
#check @Poincare4D.PreferredFramingTraceObligation.basedDetectorCircle_meridianLoop
#check @Poincare4D.PreferredFramingTraceObligation.meridianDetectedLoop_eq_standard
#check @Poincare4D.PreferredFramingTraceObligation.meridianCharacter
#check @Poincare4D.PreferredFramingTraceObligation.meridianCharacter_meridian
#check @Poincare4D.PreferredFramingTraceObligation.meridianCharacter_zpow
#check @Poincare4D.PreferredFramingTraceObligation.meridian_zpow_injective
#check @Poincare4D.PreferredFramingTraceObligation.meridian_zpow_eq_one_iff

set_option pp.all false
#print axioms Poincare4D.PreferredFramingTraceObligation.actual_detector_port_compatibility
#print axioms Poincare4D.PreferredFramingTraceObligation.wholeDetector
#print axioms Poincare4D.PreferredFramingTraceObligation.actual_whole_detector_exists
#print axioms Poincare4D.PreferredFramingTraceObligation.wholeDetector_meridianLoop
#print axioms Poincare4D.PreferredFramingTraceObligation.meridianDetectedLoop_eq_standard
#print axioms Poincare4D.PreferredFramingTraceObligation.meridianCharacter
#print axioms Poincare4D.PreferredFramingTraceObligation.meridianCharacter_meridian
#print axioms Poincare4D.PreferredFramingTraceObligation.meridian_zpow_injective
#print axioms Poincare4D.PreferredFramingTraceObligation.meridian_zpow_eq_one_iff
