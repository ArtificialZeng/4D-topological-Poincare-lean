import OriginalSignedNormalizationConsumer
import OriginalSignedGlobalConsumer
import Lean

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (mainName,targetName,rawName) in [
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.compatiblePrescribedSignedNormalizationAssemblyTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.compatiblePrescribedSignedNormalizationAssemblyTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_compatiblePrescribedSignedNormalizationAssemblyTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.nativeSignedPrescribedSignedNormalizationAssemblyTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.nativeSignedPrescribedSignedNormalizationAssemblyTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_nativeSignedPrescribedSignedNormalizationAssemblyTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelCompatibleSignedNormalizationTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelCompatibleSignedNormalizationTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_originalLevelCompatibleSignedNormalizationTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelNativeSignedNormalizationTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelNativeSignedNormalizationTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_originalLevelNativeSignedNormalizationTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.compatiblePrescribedSignedGlobalAssemblyTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.compatiblePrescribedSignedGlobalAssemblyTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_compatiblePrescribedSignedGlobalAssemblyTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.nativeSignedPrescribedSignedGlobalAssemblyTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.nativeSignedPrescribedSignedGlobalAssemblyTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_nativeSignedPrescribedSignedGlobalAssemblyTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelCompatibleSignedGlobalTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelCompatibleSignedGlobalTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_originalLevelCompatibleSignedGlobalTarget_raw),
      (`Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelNativeSignedGlobalTarget_holds,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.originalLevelNativeSignedGlobalTarget,
       `Poincare4D.ActualOriginalSignedNormalizationAssembly.exact_originalLevelNativeSignedGlobalTarget_raw)] do
      let main ← getConstInfo mainName
      let raw ← getConstInfo rawName
      unless main.type == mkConst targetName do
        throwError "Main is not the exact frozen target: {mainName}"
      unless ← Meta.isDefEq main.type raw.type do
        throwError "Expanded raw type mismatch: {rawName}"
  liftIO <| IO.println "EIGHT_EXACT_FROZEN_MAIN_AND_EXPANDED_RAW_TYPES_PASS"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let required : Array Name := #[`OriginalSignedNormalizationTarget,
    `OriginalSignedNormalizationCore,
    `OriginalSignedNormalizationConsumer,
    `OriginalLevelSignedTarget,
    `OriginalLevelSignedCore,
    `OriginalSignedGlobalTarget,
    `OriginalSignedGlobalCore,
    `OriginalLevelSignedGlobalTarget,
    `OriginalLevelSignedGlobalCore,
    `OriginalSignedGlobalConsumer]
  let owned := required ++ #[`AuditOriginalSignedNormalization]
  let mut count := 0
  let mut privateCount := 0
  let mut internalCount := 0
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count+1
        if isPrivateName n then privateCount := privateCount+1
        if n.isInternalDetail then internalCount := internalCount+1
        counts := counts.insert m (counts.getD m 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in required do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}\tPRIVATE\t{privateCount}\tINTERNAL\t{internalCount}"
  liftIO <| IO.println "ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
