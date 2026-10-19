import ActualCommonFiniteData
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`CommonRealizedStage, `CommonCrossingProducer, `CommonStageAttachment,
    `CommonFiniteSequence, `CommonFiniteIteration, `AllCommonValueOrder, `AllCommonValueBuffers,
    `CommonFiniteGapGeometry, `ActualCommonFiniteData, `ActualStaticSlabField, `ActualNativeSlabProductsSupplier]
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
  if count < 220 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.stages_succ_carrier
#check @Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.stages_succ_cell
#check @Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.stages_succ_bottomTrace
#check @Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.stages_succ_topTrace
#check @Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.homeomorph
#check @Poincare4D.FiniteCommonCriticalAttachments.actualCommonFiniteData
#check @Poincare4D.FiniteCommonCriticalAttachments.exists_actual_finite_common_critical_attachments
#print axioms Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.stages_succ_bottomTrace
#print axioms Poincare4D.FiniteCommonCriticalAttachments.CommonFiniteData.stages_succ_topTrace
#print axioms Poincare4D.FiniteCommonCriticalAttachments.chosen_gap_regular
#print axioms Poincare4D.FiniteCommonCriticalAttachments.exists_actual_finite_common_critical_attachments

#check @Poincare4D.ActualNativeRegularSlabProducts.has_all_actual_native_regular_slab_products
#print axioms Poincare4D.ActualNativeRegularSlabProducts.has_all_actual_native_regular_slab_products
