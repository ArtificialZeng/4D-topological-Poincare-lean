import StripRawConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`BoundaryTwistStripTarget, `StripDifferential, `StripIncidence,
    `StripBoundaryGeometry, `StripRawConsumer, `AuditStripCP1]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditStripCP1
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditStripCP1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditStripCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualBoundaryTwistStrip.strip_fderiv, `Poincare4D.ActualBoundaryTwistStrip.strip_hasFDerivAt),
    (`Poincare4D.ActualBoundaryTwistStrip.strip_injective, `Poincare4D.ActualBoundaryTwistStrip.recover_v),
    (`Poincare4D.ActualBoundaryTwistStrip.strip_derivative_injective, `Poincare4D.ActualBoundaryTwistStrip.derivative_recover_v),
    (`Poincare4D.ActualBoundaryTwistStrip.closed_square_incidence, `Poincare4D.ActualBoundaryTwistStrip.cosine_zero_in_unit),
    (`Poincare4D.ActualBoundaryTwistStrip.crossing_normal_bijective, `Poincare4D.ActualBoundaryTwistStrip.crossing_normal_derivative),
    (`Poincare4D.ActualBoundaryTwistStrip.exact_raw_consumer, `Poincare4D.ActualBoundaryTwistStrip.stripRawTarget_holds),
    (`Poincare4D.ActualBoundaryTwistStrip.vertical_no_germ, `Poincare4D.ActualBoundaryTwistStrip.vertical_derivative_mismatch)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual theorem: {n}"
    unless info.value.getUsedConstants.contains c do throwError "Required producer absent: {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "BOUNDARY_TWIST_STRIP_CP1_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_GLOBAL_STRIP_CLOSED_SQUARE_UNIQUE_TRANSVERSE_RAW_CONSUMER_PASS"
