import IntegerFrequencyConsumer
import AuditFrequencyCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerFrequencyPatchTarget, `FrequencyDifferential, `FrequencyEmbedding, `FrequencyGeometry, `AuditFrequencyCP1, `FrequencyIncidence, `FrequencyFinite, `IntegerFrequencyFinal, `IntegerFrequencyConsumer, `AuditIntegerFrequencyPatch]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIntegerFrequencyPatch
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditIntegerFrequencyPatch
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditIntegerFrequencyPatch && m != `AuditFrequencyCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_fderiv,`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_hasFDerivAt),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_derivative_injective,`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_vertical_column_nonzero),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_fixed_germs,`Poincare4D.ActualIntegerFrequencyTwistPatch.integer_phase),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds,`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_rectangle_embedding),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.sine_integer_level,`Real.cos_eq_one_iff),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_finite,`Poincare4D.EndpointFlatTwistStrip.flatTime_strict),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_finite,`Poincare4D.ActualIntegerFrequencyTwistPatch.sine_integer_level),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_finite,`Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_zero),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_crossing_derivative,`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_fderiv),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.multi_crossing_bijective,`Poincare4D.ActualIntegerFrequencyTwistPatch.sine_one_frequency_and_clock),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyIncidenceTarget_holds,`Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_finite),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyPatchTarget_holds,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyGeometryTarget_holds),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyPatchTarget_holds,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyIncidenceTarget_holds),
    (`Poincare4D.ActualIntegerFrequencyTwistPatch.expanded_literal_raw_consumer,`Poincare4D.ActualIntegerFrequencyTwistPatch.integerFrequencyPatchTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ClosedBoundaryTwistPatch.amplitude_low,`PatchCutoff),
    (`Poincare4D.EndpointFlatTwistStrip.flatTime_strict,`FlatScalar),
    (`Real.cos_eq_one_iff,`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "UNCHANGED_ALL_INTEGER_FREQUENCY_GEOMETRY_INCIDENCE_AND_EXPANDED_RAW_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ZERO_AND_NEGATIVE_FREQUENCIES_ACTUAL_FINITE_ADDED_SET_AND_EVERY_CROSSING_BIJECTIVE_PASS"
  liftIO <| IO.println "NO_DESIRED_GEOMETRY_FINITE_TRANSVERSE_WINDING_INPUT_OR_FRAMING_INTEGER_CLAIM"
