import ActualBufferedFiniteAttachment
import RegularCollarNonvacuity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[ `ProtectedScalarCutoff, `ProtectedSlabField, `ActualProtectedRegularTransport, `ProtectedCommonCrossing, `ProtectedFiniteSequence, `ProtectedFiniteTraceGeometry, `ProtectedFiniteOriginalData, `RegularCollarSource, `RegularCollarGluing, `RegularCollarNonvacuity, `ActualNativeRegularCollar, `BufferedCollarSeed, `BufferedFiniteIteration, `BufferedFiniteTraceGeometry, `ActualBufferedFiniteAttachment ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing module in all-owned audit"
  if count < 210 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ProtectedRegularTransport.exists_actual_protected_regular_transport
#check @Poincare4D.ProtectedFiniteCriticalAttachments.exists_actual_protected_finite_critical_attachments
#check @Poincare4D.RegularCollarAttachment.exists_actual_regular_collar_attachment
#check @Poincare4D.BufferedFiniteCriticalAttachments.BufferedFiniteData.transition_point
#check @Poincare4D.BufferedFiniteCriticalAttachments.BufferedFiniteData.model_of_no_values
#check @Poincare4D.BufferedFiniteCriticalAttachments.exists_actual_buffered_finite_attachment
#check @Poincare4D.BufferedFiniteCriticalAttachments.exists_actual_buffered_original_attachment
#print axioms Poincare4D.ProtectedRegularTransport.exists_actual_protected_regular_transport
#print axioms Poincare4D.RegularCollarAttachment.exists_actual_regular_collar_attachment
#print axioms Poincare4D.BufferedFiniteCriticalAttachments.exists_actual_buffered_finite_attachment
#print axioms Poincare4D.BufferedFiniteCriticalAttachments.exists_actual_buffered_original_attachment

#check @Poincare4D.BufferedFiniteCriticalAttachments.BufferedFiniteData.new_point
#check @Poincare4D.BufferedFiniteCriticalAttachments.BufferedFiniteData.transition_closedEmbedding
