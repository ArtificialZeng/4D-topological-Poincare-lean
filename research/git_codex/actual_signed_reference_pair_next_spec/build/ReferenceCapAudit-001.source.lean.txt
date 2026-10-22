import OriginalReferenceRawTarget
import ReferenceCapConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`OriginalReferenceCapsTarget,`OriginalReferenceRawTarget,`ReferenceWholeFace,`ReferenceCapConsumer,`ReferenceCapAudit]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `ReferenceCapAudit
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      counts := counts.insert m ((counts.find? m).getD 0 + 1)
      total := total+1
      liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.ActualSignedReferencePairNextSpec.reference_whole_face,
      `Poincare4D.ActualSignedReferencePairNextSpec.signed_whole_reference_incidence] do
    unless env.contains n do throwError "Missing actual produced leaf {n}"
  for n in #[`Poincare4D.ActualSignedReferencePairNextSpec.originalChartReferenceCapsTarget_holds,
      `Poincare4D.ActualSignedReferencePairNextSpec.actualSignedReferenceCapsTarget_holds,
      `Poincare4D.ActualSignedReferencePairRaw.signedReferencePairRawTarget_holds] do
    if env.contains n then throwError "Unexpected alleged raw producer; specification not complete {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "REFERENCE_CAP_PARTIAL_ACTUAL_LEAVES_STD3_SAFETY_PASS"
  liftIO <| IO.println "THREE_NEW_CAP_TRANSFER_TARGETS_REMAIN_UNPROVED"
