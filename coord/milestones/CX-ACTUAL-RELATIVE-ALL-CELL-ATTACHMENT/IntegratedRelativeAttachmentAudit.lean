import ActualRelativeAllCellAttachment
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ControlledCompactScales, `ControlledEndModelPair, `ControlledNativeEndPair, `ControlledGlobalDeepPair, `ControlledInteriorFace, `ControlledInteriorLiteralPair, `ControlledEndSeams, `ControlledAllLocalPairs, `ControlledAllPasting, `ActualRelativeAllCellAttachment]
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
  if count != 129 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ControlledAllStrataAttachment.controlledInteriorFaceHomeomorph
#check @Poincare4D.ControlledAllStrataAttachment.controlledInteriorLiteralPair_deep_fixed
#check @Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph
#check @Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph_deep_fixed
#check @Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph_symm_deep_fixed
#check @Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph_ends_iff
#check @Poincare4D.ControlledAllStrataAttachment.exists_actual_relative_all_cell_attachment
#print axioms Poincare4D.ControlledAllStrataAttachment.controlledInteriorLiteralPair_deep_fixed
#print axioms Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph
#print axioms Poincare4D.ControlledAllStrataAttachment.controlledAllStrataPastingHomeomorph_symm_deep_fixed
#print axioms Poincare4D.ControlledAllStrataAttachment.exists_actual_relative_all_cell_attachment
