import OriginalPrescribedMarkedConsumer
import Lean

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    for (mainName,targetName,rawName) in [
      (`Poincare4D.ActualOriginalPrescribedMarkedAssembly.compatiblePrescribedMarkedAssemblyTarget_holds,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.compatiblePrescribedMarkedAssemblyTarget,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.exact_compatiblePrescribedMarkedAssemblyTarget_raw),
      (`Poincare4D.ActualOriginalPrescribedMarkedAssembly.nativeSignedPrescribedMarkedAssemblyTarget_holds,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.nativeSignedPrescribedMarkedAssemblyTarget,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.exact_nativeSignedPrescribedMarkedAssemblyTarget_raw),
      (`Poincare4D.ActualOriginalPrescribedMarkedAssembly.originalLevelCompatibleMarkedTarget_holds,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.originalLevelCompatibleMarkedTarget,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.exact_originalLevelCompatibleMarkedTarget_raw),
      (`Poincare4D.ActualOriginalPrescribedMarkedAssembly.originalLevelNativeMarkedTarget_holds,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.originalLevelNativeMarkedTarget,
       `Poincare4D.ActualOriginalPrescribedMarkedAssembly.exact_originalLevelNativeMarkedTarget_raw)] do
      let main ← getConstInfo mainName
      let raw ← getConstInfo rawName
      unless main.type == mkConst targetName do
        throwError "Main is not the exact frozen target: {mainName}"
      unless ← Meta.isDefEq main.type raw.type do
        throwError "Expanded raw type mismatch: {rawName}"
  liftIO <| IO.println "FOUR_EXACT_FROZEN_MAIN_AND_EXPANDED_RAW_TYPES_PASS"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let required : Array Name := #[`OriginalPrescribedMarkedTarget,`OriginalPrescribedMarkedCore,
    `OriginalLevelMarkedTarget,`OriginalLevelMarkedCore,`OriginalPrescribedMarkedConsumer]
  let owned := required ++ #[`AuditOriginalPrescribedMarked]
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
